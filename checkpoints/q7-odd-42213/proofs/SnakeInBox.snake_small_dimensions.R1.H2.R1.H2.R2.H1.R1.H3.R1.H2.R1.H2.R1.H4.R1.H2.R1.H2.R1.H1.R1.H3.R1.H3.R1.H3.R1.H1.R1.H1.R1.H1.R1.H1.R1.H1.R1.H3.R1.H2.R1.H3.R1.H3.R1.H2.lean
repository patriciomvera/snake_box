import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2720462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (lf 7315234853) (lf 14966989007) (lf 140203773255855)) (node (lf 918820095555379332) (lf 1532083) (lf 51682885648406) (lf 141304224522429)) (node (lf 14429642899) (lf 1564735) (lf 6376087639) (lf 3211569)) (node (lf 319523) (lf 56630687883271) (lf 9076870068535266164902) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 17047249022) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 15101206735) (lf 141303419363505)) (node (lf 7674566190327676371080) (lf 103366241058964) (lf 14967087323) (lf 141304358756543)) (node (lf 102265051635858) (lf 1581121) (lf 1144037465621446862) (lf 3162443)) (node (lf 810742502202318980) (lf 14027382921) (lf 16175145129) (lf 15301640227))) (node (node (node (lf 10134560903) (lf 16913186902) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 5839167571) (lf 811059)) (node (lf 46731190509587) (lf 16845873339) (lf 123709890978005) (lf 141303419248833)) (node (lf 8117288054694580748428) (lf 869299194305052832) (lf 9445746397716005126304) (lf 3285391)) (node (lf 1035923583082487942) (lf 1794255) (lf 139104396091621) (lf 1376363))) (node (node (node (lf 9731907717) (lf 15772467302) (lf 9731907717) (lf 9731907717)) (lf 132504104607917) (lf 50583239802948) (lf 2089207)) (node (lf 12147925125) (lf 139100906021045) (lf 8265136760400524181660) (lf 3277083)) (node (lf 35736342732817) (lf 55531042086981) (lf 1062977070778040516) (lf 123154966773776)) (node (lf 876591) (lf 14832738501) (lf 69826572574799) (lf 16912908340)))) (node (node (node (node (lf 286739) (lf 15301640259) (lf 286739) (lf 286739)) (lf 11879686285) (lf 16040714439) (lf 9372022478413690945710)) (node (lf 1140973575) (lf 33538661834773) (lf 118211661586583) (lf 1153060609606779068)) (node (lf 10805747849) (lf 69823350956079) (lf 8523604055) (lf 3244349)) (node (lf 55528894341157) (lf 15503843527) (lf 7047274597) (lf 15771861020))) (node (node (node (lf 10000375941) (lf 126458065109076) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 123709085573265) (lf 141303419314353)) (node (lf 7674638256168252833928) (lf 104465551376534) (lf 14698569883) (lf 9445881521099197104318)) (node (lf 1286173) (lf 35738289143840) (lf 53332622934096) (lf 3293515)) (node (lf 1368103) (lf 114362498449544) (lf 909419) (lf 16107044899))) (node (node (node (lf 11208351879) (lf 15033262176) (lf 11208351879) (lf 11208351879)) (lf 62126769446929) (lf 5839151123) (lf 2023651)) (node (lf 46732801187861) (lf 35738222026805) (lf 121510733455517) (lf 1157563658807279808)) (node (lf 4228128791) (lf 1153027620231053472) (lf 6913040483) (lf 3187075)) (node (lf 97318121824393) (lf 1053962173398220994) (lf 139104396091565) (lf 17047027838))) (node (node (node (lf 11342520453) (lf 16107044971) (lf 11342520453) (lf 11342520453)) (lf 132503030800529) (lf 50583239688212) (lf 2056315)) (node (lf 117108525670533) (lf 139101174472885) (lf 9298167940976408625308) (lf 3309861)) (node (lf 10805813393) (lf 14295867589) (lf 1062977070777794724) (lf 15771762704)) (node (lf 1433773) (lf 14832738445) (lf 69826438094895) (lf 116561118134336)))) (node (node (node (node (lf 1597573) (lf 1925187) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 16040714383) (lf 62129722499121)) (node (lf 113261375783055) (lf 29140413874196) (lf 1108003719927611542) (lf 69827243663423)) (node (lf 10067542152) (lf 12953575611) (lf 123710025162959) (lf 3227973)) (node (lf 99517413531813) (lf 15503777927) (lf 15638257893) (lf 1376291))) (node (node (node (lf 13221666949) (lf 16913170516) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 132506252353741) (lf 8892402629997261095088)) (node (lf 10403094675) (lf 135252682260630) (lf 53332555816989) (lf 141304359002337)) (node (lf 3394471143134332092428) (lf 106115691421873) (lf 53332622835744) (lf 3178845)) (node (lf 127005338443943) (lf 127557309071496) (lf 1958123) (lf 12886278208))) (node (node (node (lf 13356032135) (lf 139653010145376) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 14698602707) (lf 2056403)) (node (lf 10537312403) (lf 35738221977629) (lf 123709890928797) (lf 3227907)) (node (lf 423372451980984334) (lf 581699) (lf 59930162520133) (lf 85771570872336)) (node (lf 792726454291169416) (lf 7315529805) (lf 139104127393965) (lf 116560312827956))) (node (node (node (lf 1384585) (lf 17046683755) (lf 1384585) (lf 1384585)) (lf 8855301943827497320592) (lf 120960574963860) (lf 17114833147)) (node (lf 1237015) (lf 103915996946589) (lf 6510338139) (lf 3309863)) (node (lf 123705863938193) (lf 14295801989) (lf 495453140528414758) (lf 10469269532)) (node (lf 1925295) (lf 5436465223) (lf 132507192058063) (lf 126456722931776)))) (node (node (node (node (lf 106662426886276) (lf 16107724912) (lf 106662426886276) (lf 106662426886276)) (lf 8707709976289488437388) (lf 62128917192781) (lf 508966138500743216)) (node (lf 2951623176328392572936) (lf 103366241173668) (lf 6376104027) (lf 69826371108926)) (node (lf 6107144219) (lf 140200686117039) (lf 140202699579599) (lf 3227975)) (node (lf 125906229469349) (lf 127008023044231) (lf 15638257833) (lf 1597475))) (node (node (node (lf 4764803079) (lf 126458199326806) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 16174948497) (lf 1007715)) (node (lf 14161207443) (lf 4228341811) (lf 53332555702301) (lf 141304358772929)) (node (lf 121506840682645) (lf 141300197744801) (lf 141302345490593) (lf 3178861)) (node (lf 11745419399) (lf 1679555) (lf 62129722662989) (lf 14362673238))) (node (node (node (lf 9731907719) (lf 131956697071716) (lf 9731907719) (lf 9731907719)) (lf 106114751766697) (lf 1744981) (lf 1728691)) (node (lf 117110136283283) (lf 106115557187765) (lf 139103053717709) (lf 3350935)) (node (lf 6509830173) (lf 1630403) (lf 486445941139456068) (lf 105562780467216)) (node (lf 1044931881915957384) (lf 6241755149) (lf 1957999) (lf 126455917625396))) (node (node (node (lf 95118293082253) (lf 17047715966) (lf 95118293082253) (lf 95118293082253)) (lf 11289668610479358230546) (lf 1761367) (lf 17114816699)) (node (lf 14429642899) (lf 7084401006900703232156) (lf 69825498701903) (lf 3244331)) (node (lf 15101075617) (lf 125908377182341) (lf 9076870068535266394310) (lf 10469531676)) (node (lf 3288703013) (lf 7449731143) (lf 132507191861423) (lf 16913006656))))) (node (node (node (node (node (lf 155653) (lf 14362894422) (lf 155653) (lf 155653)) (lf 7315365933) (lf 16040730831) (lf 9372026984762366017742)) (node (lf 918828891648401540) (lf 1466515) (lf 47834259308566) (lf 139104127525053)) (node (lf 14429642887) (lf 4362592315) (lf 8523604059) (lf 3326257)) (node (lf 417827) (lf 12027664488512300269574) (lf 9076870067985174806694) (lf 125354795368476))) (node (node (node (lf 10000343173) (lf 117661971955796) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 16174948559) (lf 132507191877809)) (node (lf 7674638247921714299016) (lf 12819259543) (lf 14832853147) (lf 9445881521099734106334)) (node (lf 119857237680274) (lf 35738356260913) (lf 1144036915530088654) (lf 3195211)) (node (lf 1026915284316102788) (lf 14027366537) (lf 1080992019110461608) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 139652339056726) (lf 11208302727) (lf 11208302727)) (lf 62126769446959) (lf 6107603027) (lf 679987)) (node (lf 46732801122323) (lf 12819325083) (lf 139103322218715) (lf 1157564759124345056)) (node (lf 8117414157133615939732) (lf 1153027620231151792) (lf 1153045214564843680) (lf 3342703)) (node (lf 97318121824421) (lf 1925327) (lf 132507057823949) (lf 1925288))) (node (node (node (lf 9731907717) (lf 131956831289446) (lf 9731907717) (lf 9731907717)) (lf 132503030833297) (lf 50583239802900) (lf 16577781975)) (node (lf 14295408773) (lf 139100906021021) (lf 9298167940976811344028) (lf 3326235)) (node (lf 53328528777233) (lf 55531042021381) (lf 1062977070778040484) (lf 125353990062096)) (node (lf 483363) (lf 15906480325) (lf 69826572574767) (lf 139650057355316)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302418532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 13893165199) (lf 1974385)) (node (lf 113809185431687) (lf 33538661720085) (lf 1108007568553951430) (lf 1139548160517701820)) (node (lf 87970997764232) (lf 8523358271) (lf 8523604047) (lf 3277117)) (node (lf 55528357404677) (lf 13893165191) (lf 7584161895) (lf 131951865233436))) (node (node (node (lf 11074117765) (lf 14227955796) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 15101206733) (lf 141303419117745)) (node (lf 1543675923) (lf 135252682358950) (lf 9224371956933029675162) (lf 9445881518900173848766)) (node (lf 33537319477269) (lf 292768064666468384) (lf 436900847076114464) (lf 3342667)) (node (lf 1324083581831888902) (lf 1044949476048404616) (lf 876643) (lf 2064419))) (node (node (node (lf 13355835527) (lf 15772418144) (lf 13355835527) (lf 13355835527)) (lf 11215908654132681342992) (lf 14430150867) (lf 2023635)) (node (lf 46732801122309) (lf 35738222026781) (lf 139103053766813) (lf 3162371)) (node (lf 6375612439) (lf 1153027620096835744) (lf 15504023779) (lf 3219847)) (node (lf 128104984289447) (lf 1679437) (lf 132507057627309) (lf 105565196386356))) (node (node (node (lf 11342585993) (lf 16108052592) (lf 11342585993) (lf 11342585993)) (lf 7084346957107568115856) (lf 117112149942421) (lf 8523833435)) (node (lf 117110136348821) (lf 106115557073053) (lf 1826911) (lf 3211559)) (node (lf 12953329821) (lf 15369609413) (lf 1892455) (lf 131951059927056)) (node (lf 1532077) (lf 15906480269) (lf 110620845065368920025317422) (lf 117660629778496)))) (node (node (node (node (lf 1204359) (lf 1597547) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 1712209) (lf 508967238281003088)) (node (lf 113261375774854) (lf 270245118056103956) (lf 1108007568553853078) (lf 69827176546398)) (node (lf 10738647176) (lf 140200686117051) (lf 140202833862871) (lf 3260741)) (node (lf 95119098552453) (lf 127008023109831) (lf 128108608659625) (lf 12080021539))) (node (node (node (lf 13221798021) (lf 139652204838996) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 123709085556881) (lf 9445818464107209818288)) (node (lf 12013707411) (lf 1107989973884518550) (lf 51133398294557) (lf 141304359002305)) (node (lf 88521223397525) (lf 106115691421857) (lf 53332488618016) (lf 3277149)) (node (lf 11342766215) (lf 876623) (lf 1925347) (lf 1376323))) (node (node (node (lf 7305658333200028598407) (lf 126459138850916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783057) (lf 14430134419) (lf 2056371)) (node (lf 12147925139) (lf 35738221912093) (lf 139103322218701) (lf 3252619)) (node (lf 1318945) (lf 680003) (lf 55531981545509) (lf 9663963152)) (node (lf 1044931881915957412) (lf 6241755205) (lf 8855504637150434525356) (lf 117659824472116))) (node (node (node (lf 24740957921293) (lf 17047576702) (lf 24740957921293) (lf 24740957921293)) (lf 1466419) (lf 117112082825364) (lf 16980599003)) (node (lf 5838659603) (lf 139100905971885) (lf 53332690001999) (lf 3326247)) (node (lf 123708011454621) (lf 15369543813) (lf 468430992672604198) (lf 11275567132)) (node (lf 1925307) (lf 6376005711) (lf 132507192058031) (lf 12885778496)))) (node (node (node (node (lf 1089541) (lf 2064451) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 62128917192721) (lf 141303419363565)) (node (lf 2951695242168969052168) (lf 103366241173652) (lf 6241869907) (lf 572024230268092478)) (node (lf 10404369013426366930962) (lf 17114325179) (lf 1008928926708973774) (lf 3260743)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 16175145189) (lf 14227767331))) (node (node (node (lf 2617434119) (lf 14362173526) (lf 2617434119) (lf 2617434119)) (lf 16040452239) (lf 132506252353681) (lf 1007699)) (node (lf 14161240211) (lf 12819341499) (lf 51132995575837) (lf 141304224686305)) (node (lf 121506840682637) (lf 106115557105825) (lf 1153045214564942032) (lf 3309933)) (node (lf 15503581351) (lf 1794253) (lf 62129722662957) (lf 15033761888))) (node (node (node (lf 11342520455) (lf 16913301604) (lf 11342520455) (lf 11342520455)) (lf 97318390276241) (lf 51132995624981) (lf 1126035161941164210)) (node (lf 10537312389) (lf 106115557187741) (lf 121510330736797) (lf 3211529)) (node (lf 4362346513) (lf 1728707) (lf 486445941139456036) (lf 13087408144)) (node (lf 1044931881915941000) (lf 14027432133) (lf 69826572574823) (lf 12080472116))) (node (node (lf 112710479126669) (lf 1482931) (lf 47834326425623) (lf 139105067180221)) (node (lf 1237127) (lf 9298023808194401697964) (lf 6510338127) (lf 3260715)) (node (lf 123708011454609) (lf 8412670172895966150788) (lf 9076870068535266394278) (lf 13087506460)) (node (lf 4094042157) (lf 5302181903) (lf 140203773452495) (lf 139650862661696))))) (node (node (node (node (node (lf 286725) (lf 15033172035) (lf 286725) (lf 286725)) (lf 11879686309) (lf 14027448463) (lf 8855513644349823500462)) (node (lf 918828892453732493) (lf 12550824083) (lf 51682885550102) (lf 1153060609606910172)) (node (lf 10805764245) (lf 69823350956091) (lf 69825364418639) (lf 3277107)) (node (lf 811043) (lf 12027736546106338197510) (lf 1908841) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 123159530176596) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 14027448465) (lf 141303419347153)) (node (lf 7674638256168252850316) (lf 12013854871) (lf 14967070931) (lf 9445881521099734106302)) (node (lf 119859250954395) (lf 35738356260897) (lf 1843297) (lf 3244363)) (node (lf 1026919682362613892) (lf 15637979273) (lf 1925227) (lf 876579))) (node (node (node (lf 13355786375) (lf 125359358771296) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 5704933395) (lf 67076786634802)) (node (lf 29139004465157) (lf 9224227824150620029082) (lf 123709890977949) (lf 1157564759124213952)) (node (lf 8117414155484147122316) (lf 1153027620231151776) (lf 1153045214430625952) (lf 3252619)) (node (lf 92919941079177) (lf 1794243) (lf 132507057823917) (lf 16107503728))) (node (node (node (lf 11342520453) (lf 16913317990) (lf 11342520453) (lf 11342520453)) (lf 106114751733905) (lf 46734747664404) (lf 2023655)) (node (lf 14295670933) (lf 106115557138605) (lf 9298167940976811278492) (lf 3227941)) (node (lf 53330676293661) (lf 11953868503918561476612) (lf 1044961022799544484) (lf 126453501706256)) (node (lf 876603) (lf 13758931085) (lf 69826438291535) (lf 12885450816)))) (node (node (node (node (lf 1106053) (lf 15435874371) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 16040845519) (lf 62129856946257)) (node (lf 113811198713999) (lf 32988906012708) (lf 999917328870719638) (lf 1153060608667254972)) (node (lf 87970997764232) (lf 8523341883) (lf 123710025195735) (lf 3350935)) (node (lf 55528894275589) (lf 15503909063) (lf 7584161893) (lf 16912711708))) (node (node (node (lf 13221601413) (lf 15772319828) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 16174948557) (lf 9445818464107210014928)) (node (lf 3422724115) (lf 135252682358934) (lf 1810525) (lf 9408965512754617893054)) (node (lf 51131384569877) (lf 35738289045536) (lf 53332622934048) (lf 3178833)) (node (lf 11745435815) (lf 127556637982856) (lf 1007723) (lf 17046683683))) (node (node (node (lf 11208417415) (lf 131956428636256) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 14698586323) (lf 2023603)) (node (lf 10182836931262867980292) (lf 33539064504349) (lf 123709890928845) (lf 3187075)) (node (lf 6375858199) (lf 1597507) (lf 1053968771944571074) (lf 3309947)) (node (lf 97318121808009) (lf 5436448837) (lf 139104127590605) (lf 12080144436))) (node (node (node (lf 1187977) (lf 2064491) (lf 1187977) (lf 1187977)) (lf 8855301943827497320616) (lf 121510330671253) (lf 8523833403)) (node (lf 117110136283269) (lf 139101174472877) (lf 53332690034775) (lf 3227943)) (node (lf 15100813469) (lf 13758931077) (lf 61029942616135) (lf 16912613392)) (node (lf 1925293) (lf 8707854109071898083468) (lf 110621361578709332567638062) (lf 123158187999296)))) (node (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 62128917192783) (lf 508967238281003056)) (node (lf 1187857) (lf 32988905898004) (lf 9076798001593970114710) (lf 69827176546366)) (node (lf 10738630792) (lf 12953575599) (lf 140202833862863) (lf 3342661)) (node (lf 125905692598437) (lf 118211393151111) (lf 16175145191) (lf 12885426211))) (node (node (node (lf 7231862348606289805445) (lf 123159664394326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 16175079633) (lf 9445818464106941382832)) (node (lf 14161191059) (lf 4228358203) (lf 53332555767885) (lf 141304358904033)) (node (lf 103914654638235) (lf 106115691323553) (lf 123710025212065) (lf 3293533)) (node (lf 15503532199) (lf 12175328519692063703106) (lf 2056427) (lf 1597608))) (node (node (node (lf 145136138895364) (lf 15301697636) (lf 145136138895364) (lf 145136138895364)) (lf 132504104607919) (lf 14698569875) (lf 1859795)) (node (lf 14295408787) (lf 33538661785629) (lf 123709890863261) (lf 3293443)) (node (lf 2214830097) (lf 811075) (lf 57731139018789) (lf 11275468816)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 9298240007368015970476) (lf 123157382692916))) (node (node (node (lf 42333143965709) (lf 16913399920) (lf 42333143965709) (lf 42333143965709)) (lf 3959857203) (lf 990909030104334484) (lf 16980598971)) (node (lf 5838659591) (lf 139100905971869) (lf 69825498701911) (lf 3162411)) (node (lf 12953329809) (lf 125908377247941) (lf 495453140528185382) (lf 98966515908636)) (node (lf 128655344124076) (lf 7449747535) (lf 140203907735759) (lf 15772155968)))) (node (node (node (node (lf 4630683653) (lf 2064579) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 12396644407632502292496) (lf 132507192107217)) (node (lf 114910844690577) (lf 99517749035156) (lf 8255152219) (lf 141304358887647)) (node (lf 120407060603027) (lf 17114325167) (lf 1144037465621479638) (lf 3293511)) (node (lf 125906229502117) (lf 14027382981) (lf 132506789388457) (lf 14362001443))) (node (node (node (lf 4764917767) (lf 15772336214) (lf 4764917767) (lf 4764917767)) (lf 8781505959783715618958) (lf 8855446076609906966672) (lf 1007667)) (node (lf 7748434236364146507923) (lf 12685107379) (lf 12839366271999406604316) (lf 141304224686273)) (node (lf 121506572181645) (lf 141300197728433) (lf 1013431976714698912) (lf 3342701)) (node (lf 127005338427527) (lf 1925325) (lf 13429734148749316948012) (lf 15302197348))) (node (node (node (lf 1122439) (lf 139653278580836) (lf 1122439) (lf 1122439)) (lf 132503030833321) (lf 46734814781461) (lf 17114783975)) (node (lf 12147990677) (lf 139101174472891) (lf 139103053717661) (lf 3178773)) (node (lf 6509830161) (lf 1859779) (lf 468429893160960036) (lf 116557896908816)) (node (lf 368675) (lf 14832771277) (lf 62129856897103) (lf 15772057652))) (node (node (lf 112710479093893) (lf 12550840499) (lf 52232641372183) (lf 141304224653533)) (node (lf 14429642887) (lf 9298023808194401632412) (lf 8523620447) (lf 3309867)) (node (lf 1008911880453062800) (lf 1630279) (lf 8781695141208057757862) (lf 116558702215196)) (node (lf 7315267629) (lf 7449862223) (lf 140203773452463) (lf 14227767363))))) (node (node (node (node (node (lf 155655) (lf 15033983072) (lf 155655) (lf 155655)) (lf 12685025453) (lf 14966972615) (lf 9372026984762365821102)) (node (lf 918828892453707908) (lf 1482805) (lf 122609976631495) (lf 1153060609606910140)) (node (lf 10805764233) (lf 4362592303) (lf 6376054863) (lf 3309875)) (node (lf 1351717) (lf 14430101703) (lf 62129454243941) (lf 10469859356))) (node (node (node (lf 13221568645) (lf 125358553464916) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 132506252353743) (lf 132507057660081)) (node (lf 7674638256168252850312) (lf 12819161239) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 119859250946194) (lf 35738289143856) (lf 53332690051153) (lf 3260747)) (node (lf 1026919682631049348) (lf 127557309087940) (lf 893035) (lf 1925155))) (node (node (node (lf 10134610055) (lf 126458870415456) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 6107619411) (lf 2056439)) (node (lf 46731190509573) (lf 1548349) (lf 139103053766869) (lf 1157564758318907584)) (node (lf 8117414157133615890572) (lf 9445602264933595480224) (lf 1859683) (lf 3162491)) (node (lf 128104447402149) (lf 1925339) (lf 139104396091597) (lf 2064552))) (node (node (node (lf 1122437) (lf 139653412798566) (lf 1122437) (lf 1122437)) (lf 132504104607913) (lf 414377900465750036) (lf 2023639)) (node (lf 99516339626117) (lf 106115557138589) (lf 9298154428528259072156) (lf 3260709)) (node (lf 53330676293649) (lf 11953940561512599404548) (lf 1062975421309026468) (lf 9664552976)) (node (lf 10994736881380318609442) (lf 15906611405) (lf 69826438291503) (lf 13087801408)))) (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 14966972559) (lf 62129856716849)) (node (lf 113259362508934) (lf 32988906012692) (lf 1108007568553951382) (lf 2089087)) (node (lf 10738647188) (lf 8523341871) (lf 140202833862875) (lf 3178821)) (node (lf 10773132750418740527108) (lf 14430036103) (lf 132506789404901) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 131955623329876) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 14027432081) (lf 9445818464107210014896)) (node (lf 10134659219) (lf 135251876954262) (lf 53332555817045) (lf 141304359002353)) (node (lf 3394471143134332141588) (lf 35738154827808) (lf 436900847076114464) (lf 3211601)) (node (lf 96218610196615) (lf 127557309087880) (lf 1941739) (lf 12080971828))) (node (node (node (lf 13355901063) (lf 16913268832) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 14295916691) (lf 2056419)) (node (lf 10182981046450943836164) (lf 35738221977645) (lf 139103322218709) (lf 3195139)) (node (lf 423355958903881742) (lf 565315) (lf 1876069) (lf 3342715)) (node (lf 128104447385737) (lf 6241787981) (lf 139104127590573) (lf 13087703092))) (node (node (node (lf 11342585993) (lf 2064619) (lf 11342585993) (lf 11342585993)) (lf 8855234388183685070992) (lf 120960574963908) (lf 13946306040904549089338)) (node (lf 7822230220957683957892) (lf 139101174472861) (lf 69825498701915) (lf 3260711)) (node (lf 106113677893777) (lf 15369674949) (lf 495453140528414790) (lf 139647641436176)) (node (lf 1532079) (lf 1695823) (lf 140203907735783) (lf 125357211287616)))) (node (node (node (node (lf 1597587) (lf 16107044931) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 53331750412305) (lf 508967238012370992)) (node (lf 44533509398543) (lf 103915996881045) (lf 1794139) (lf 69827176415294)) (node (lf 3959660571) (lf 17114341567) (lf 140202699612375) (lf 3211591)) (node (lf 99517145063557) (lf 127007486173319) (lf 132506789404841) (lf 548899))) (node (node (node (lf 1105927) (lf 125358687682646) (lf 1105927) (lf 1105927)) (lf 12819226767) (lf 15101206673) (lf 9445818463007429755056)) (node (lf 10403111059) (lf 8254890043) (lf 53332555767837) (lf 141304358904001)) (node (lf 103914654638229) (lf 141300197744817) (lf 123710025113761) (lf 3318163)) (node (lf 127004935774343) (lf 1695949) (lf 1941613) (lf 14228455508))) (node (node (node (lf 9731907719) (lf 15772450916) (lf 9731907719) (lf 9731907719)) (lf 132503030849681) (lf 8043744303020015894674) (lf 1859763)) (node (lf 99516339626131) (lf 11658630518499585654812) (lf 139103322218653) (lf 3326211)) (node (lf 4362346525) (lf 1614019) (lf 59930162274341) (lf 98965710602256)) (node (lf 1044928033423917192) (lf 7315628109) (lf 9298226494919463764140) (lf 125356405981236))) (node (node (node (lf 86321394720901) (lf 139654083887216) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 120960574849172) (lf 17114816731)) (node (lf 1237139) (lf 139100905906333) (lf 6510338135) (lf 3195179)) (node (lf 15100813457) (lf 125907840311429) (lf 131407277777063) (lf 105563585773596)) (node (lf 1417261) (lf 6375989319) (lf 140203907735727) (lf 131954281152576)))) (node (node (node (node (lf 4630814725) (lf 17046683715) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 12396716465226540220432) (lf 132507192107185)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 8255168603) (lf 141304358887615)) (node (lf 120409073885339) (lf 1144019871287689390) (lf 1144037465621479630) (lf 3342663)) (node (lf 125906229436549) (lf 13356277897) (lf 15638241449) (lf 15033172003))) (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 1728595) (lf 811091)) (node (lf 1220629) (lf 12685107355) (lf 12839352759550854397980) (lf 141304224555201)) (node (lf 6936696433977169445004) (lf 141300197728417) (lf 1153045214564941984) (lf 3211631)) (node (lf 15503515783) (lf 1695939) (lf 13429720636300764741676) (lf 15436415078))) (node (node (node (lf 11342520455) (lf 15435915366) (lf 11342520455) (lf 11342520455)) (lf 106114751766673) (lf 51132995510293) (lf 17114783959)) (node (lf 14295474325) (lf 103916399665309) (lf 139103053652125) (lf 3227925)) (node (lf 6510092321) (lf 1613893) (lf 130307766132933) (lf 117657408552976)) (node (lf 876589) (lf 15906513101) (lf 62129856897071) (lf 131953475846196))) (node (node (lf 774704907479523460) (lf 12148170899) (lf 51682885648454) (lf 141304224653501)) (node (lf 1761431) (lf 9298010295745849426076) (lf 69825364451415) (lf 3326251)) (node (lf 303139) (lf 56630687948871) (lf 9076843046387410583718) (lf 117658213859356)) (node (lf 4094009381) (lf 14027448519) (lf 131407143362735) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa337c5ad0cdd 0xac243dc37f09e6 0xab2154c2a90c9a 0x110424042b184f6) (w 0xc4c18c81f490fb 0x21fe31d86968627 0x1512440c5990755 0xb9c14d48838d72)) (q (w 0x197c28c848a910b 0x193432b857a910f 0x222e2ed86949113 0x1a8a446c6610d45) (w 0x482447c64b0ca2 0x4ce09988918162 0x5040a382bf024d 0x5063218480824f))) (q (q (w 0x224e342865108e1 0x123a44ac6710d09 0x142424048978cbe 0x123432584929133) (w 0x124e2888387091b 0x3b444dc37108e5 0x1bbe3a086ee913b 0x1f7c3f085c10fad)) (q (w 0x22863238684913f 0x1a22451c5490add 0x11c2452c6710d66 0x170444a48a781ca) (w 0x22ae3fb87ef1153 0x1a22456c1790f75 0xba445248af8ce2 0x19c417986889163)))) (q (q (q (w 0x162c30b48b38d62 0x22de1c78052916b 0x1fba45cc63f08fd 0x158245dc7b10b3e) (w 0x6d42bf48bd8b3e 0x15fa45fc38d0cc6 0xe3424848c1871a 0x231631d86929187)) (q (w 0x1192463c36908dd 0x19c434348c98882 0x66442b81f49197 0xe3c24648cd8322) (w 0x234635888ae919f 0x1df2469c5891089 0xa6a46ac77501ca 0x9640fa48d78c9a))) (q (q (w 0x236e1b4847691b3 0x151246ec2670695 0xc0419648df886a 0x12b42db868a91c3) (w 0x1edc07287ae91c7 0x239e275852e91cb 0x20ca474c5c10d19 0x20ba475c7e301ca)) (q (w 0x1ca2476c7df01ca 0x79c1da86fd0e6e 0x23c62fb81f491df 0xa6a479c1b3055d) (w 0x23de06c88f584fe 0x6247cc2670685 0x64415048fb871e 0x23fe163868891fb))))) (q (q (q (q (w 0x1bfe0f386d90dfd 0xab2480c44b08e1 0x241618b89038cc2 0xaa2483c05103ad) (w 0xc4c1a149098366 0xab2485c2e90322 0x6cc029490d8506 0x244617a8688921f)) (q (w 0x1f42489c67503e9 0x235646a80dd01be 0x11c248ac5db0d31 0x9ec14d491789ba) (w 0xeb41ed83ae9233 0x247610281f49237 0x137c48fc5c70d19 0x248e14180189243))) (q (q (w 0xaa2492c2f50535 0xc6c0fa4927835a 0x1f540bc87ca9253 0x23ee1ac88fa9257) (w 0x24b641281790fd1 0x24be41a81790fd5 0x1fb2498c26703b5 0x1a22499c16d02d6)) (q (w 0x143446749358a72 0x24de0bc87b0919f 0xaba49cc66b0d2d 0x12aa49dc64b0cb2) (w 0x134c344493d8ce6 0x2506269853a927f 0x11924a1c661055d 0x1bf40f349458c86)))) (q (q (q (w 0x251e26788d08dfb 0x25262cc81b703b1 0x18b24a5c4090c11 0x814138494d87c6) (w 0xe4449182ae929f 0xf22491c1b50cca 0x151420384a107c2 0xc744a749518a86)) (q (w 0x253e15481d903ae 0x47622a811d0955 0x76a4a9c25d03b5 0x18da4aac2590322) (w 0x12024abc5c904ba 0x37408a495990fe 0x199c157495b82d6 0x76c108862e92bb))) (q (q (w 0x9ec492495f8b42 0x3ec07b8018924b 0x168413381d892c3 0x2586410896092c7) (w 0x25960b582ef0695 0x44a4b3c06d0219 0x2fc088496980da 0x25b606d811492d7)) (q (w 0xa3a4b7c36f0ac9 0x13dc23f49718c86 0x25d6185832c92e7 0x19c4351497782be) (w 0x25ee3a286d092f3 0x76a4bec00b0df2 0x17562ea820b0422 0x25fe17082f303e9)))))) (q (q (q (q (q (w 0xed4005897b0e49 0x26063a2872492f7 0x11fa4c1c27b0539 0x13f4298498589ea) (w 0x26262e68560930f 0x196a4c5c2c70655 0x7d24c6c2850cea 0x24a4c7c2e305ee)) (q (w 0x1b6436b40938466 0x118431f85588467 0x1b66140865a8daf 0x2646230835f0ac1) (w 0x249247ac0d711e9 0x19a434b40d781ae 0xa040fa49938602 0x39e0738924932b))) (q (q (w 0x12dc4cbc0c908c5 0x266e0c382909333 0x18b24cec3110689 0x18b42eb86350416) (w 0x268633c81f4933f 0x14ca4d1c41b0a61 0x1b4400549a58826 0x110423146d18da6)) (q (w 0x8c411583428da7 0xa443218462934f 0x18d41ef85d69353 0x1bfc3a149ab8c5e) (w 0x6ec4ca82ac935b 0x26c613d8298935f 0x79a4d9c1b103e9 0x1be40f3497d92fa)))) (q (q (q (w 0x1c9639283b48df3 0x7d24dac2d903e9 0x263216fc2f105be 0x12dc23442f188a6) (w 0x26de106829a931b 0x51a4dcc23f03b5 0x173c2b149bb80ee 0x26fe31e8696937b)) (q (w 0x1b2e36686cb0015 0x14b2366c4b708c5 0xc5c35249c1896e 0x271607884849387) (w 0x14b24d0c5b51341 0xd7c23049c789d6 0x272e0da87b09393 0x14ca4e6c2810589))) (q (q (w 0x1a924e7c32d0c1e 0xc144d649d18ce2 0x1a4c34b82290bd6 0x274e27b8842935b) (w 0x2a24eac3790ac9 0x14c24ebc07904b6 0x9cc15649d989ee 0x1ee427a87c893b7)) (q (w 0x277e141865a93bb 0x12dc36949e1889e 0x18405049e38192 0x279e225848e93cb) (w 0x45203bc07713c9 0x3c424149e580e2 0x27ae0af852c93d3 0x14b24dac2e51369))))) (q (q (q (q (w 0x2e422b49ed89fa 0x27be0da87ba8173 0x1a5a4f8c1530651 0x27d628489f38616) (w 0x18ba4fbc6410ab5 0x1f4a4fcc63507be 0x2e432d49fb8916 0x16d41e385b3102a)) (q (w 0x27f631f856e8173 0x1a1c1a285cf0625 0xa624ffc67105d2 0x82c3438653040a) (w 0x280e2ed86929403 0x45e08b811911dd 0x4660f481eb063d 0x122a502c5fd03e9))) (q (q (w 0x14342454a078a22 0x114c2484a0988a2 0x199c506c1011417 0xd2c10282a0941f) (w 0xc5c28986a69423 0x21bc4da4a138cce 0xbac0fa49b585d2 0x68c14c4a1585b6)) (q (w 0xaba0f5c1eb04fa 0x181a50bc04f00a2 0x179c4774a198812 0x12b429d4a1b8bca) (w 0x287e2a5857a943b 0xab4510c2310381 0x15c2511c6591276 0x10c0894a258352)))) (q (q (q (w 0xab450b8a20944f 0x288607f8491055e 0x38408a80250539 0xd2c18a8a149453) (w 0x28544ce4a2b8692 0x28ac130825503ea 0x28b631c856e933b 0x134c517c42b0a89)) (q (w 0x109c28885429463 0x28d6033896c9467 0x21e251bc37d0b05 0x43a51cc8410a12) (w 0xd2251dc1130046 0x194c14d4a3d8456 0xc5413081f4947f 0x29061a2834b0622))) (q (q (w 0x7d2521c1bb0555 0xc5c1554a458622 0x941504a478cc2 0x17642bc4a498046) (w 0x284e35c8a129497 0x21ba526c5c10d0d 0x8b448e4a4f8d0e 0x2946022857e923b)) (q (w 0xa6c150827d1239 0x3942394a538696 0x295e284887c94ab 0x15fa52cc6570531) (w 0x8bc1a44a5b8cba 0x297e2258a5494bb 0xc4c1a4822f0d49 0x298e1ef854494c3))))))) (q (q (q (q (q (q (w 0x45a119c2330015 0x554097813100e6 0x45e289848c80e7 0x4be18a8a3d0555) (w 0x3c407f8a571079 0x299e0df82ae94cb 0x3fc51c887d1081 0xaec18f4a3981e2)) (q (w 0x24a618e892894d3 0x1a92535c19f0539 0x8d41554a6d8bb2 0x19c418e86a514df) (w 0x8c41574a718cc2 0x7d4539c27b0562 0x15c253ac6470cea 0x19945214a778a92))) (q (q (w 0xac45398a689487 0x29e61c883ae94d3 0x225a4dbc9b70539 0xc041544a7b8a26) (w 0x29fe34c8a7d8352 0x1ab2540c5db0c29 0xaa2541c3010bb2 0x24a41584a858456)) (q (w 0x2a260158146950f 0x1a2a545c5490ae5 0xa6a546c5b70cd2 0x2a1a534c27b14d2) (w 0x19841584a878cc2 0x29c44bf4a8f862e 0x26843524a9184f6 0x2a561b781a29527)))) (q (q (q (w 0xeba54bc29d08e6 0x11c254cc4350b2a 0xb740fa4a9b899e 0xdf45254a9d85da) (w 0x7a40f782fe9497 0x2a7411789d0953f 0x2a8e2a585789543 0x2a1618a8a850691)) (q (w 0xea2552c02708e5 0x2682553c48306fa 0x2aa635586a70bee 0x26061da89810e21) (w 0x193c2b34aab86ce 0x16bc3434aad8d0a 0xd1414d8a530ca6 0x191c3554a5385d2))) (q (q (w 0x12404946a98d52 0x24e2d886088093 0xe6a301c5b10c05 0x16c4302439b86b2) (w 0x15361ae854c8c0b 0xdea22bc35b08ad 0x16c4303437b86ae 0x174e2d785d28c0f)) (q (w 0x252a2ebc5af0bad 0x16c450c46098b62 0x221606e88848d57 0x16f22dfc5a70b7d) (w 0x6040d545bd8b4e 0x9e60c182788357 0xe0a1b3c34f06cd 0xd441c2438386a2))))) (q (q (q (q (w 0x63e0bf818e870b 0xd922f6c5a90bd9 0x16a42f54365869e 0x252602f89488bd7) (w 0x280203bc16900ed 0x9744af494b85e6 0x25461ab895092bf 0x17524d7c665135d)) (q (w 0x192c51145d58b5e 0x248e1ac89229403 0x286a19ec33d1541 0x1b540054a198b52) (w 0x2e367800a8dab 0x79a367c6f503cd 0x1bec0f346f58dee 0x1bde382827883cf))) (q (q (w 0xed213cc70704f1 0x1c8c1da46fb8e42 0x1c1e39383b48e0b 0xed2390c7290769) (w 0x1d3c33743b58e56 0x1c9e3a6866e8e47 0x1b3a337c7470cdd 0x1d2437d46cf8e92)) (q (w 0x19be3a4866e8df7 0x1bd2005c74b0015 0x1d2c38246f58e96 0x1b7e3a286de8e0b) (w 0x1bb2372c7450dc9 0x1d1438846ed8e8a 0x1c663a287188e23 0x1c4a373c7410dcd)))) (q (q (q (w 0x1d0438d47138e82 0x79e3a081e68e37 0x1c72383c7410e0d 0x1cdc39a471d8e6e) (w 0x1b5639b86d48e53 0x1b8a390c7370e41 0x1c3437946e38e1a 0x1c0e38687028de7)) (q (w 0x62386c8150031 0xd6c00c43bf877e 0xd5e1ab801886b7 0x62395c7990031) (w 0xd3400c47359026 0xd661ac8018869b 0x621aec35d0031 0xf1400c43b98772))) (q (q (w 0x1cde3da8018878b 0x623a0c80b0031 0x1f9c00c47458ffe 0x1d2640e80188e8f) (w 0x623a5c8210031 0x200c00c474d9032 0x1e6640780188e9f 0x623dac8070031)) (q (w 0x1d6c00c47cf8f9e 0x663bd80188eb7 0xf2200bc0170791 0x541e440118022) (w 0xf264d782a8802b 0x27fa19ec3310679 0x199c510477b8d66 0x1ffe32082908fcf)))))) (q (q (q (q (q (w 0x200e00a801106b5 0x201e227888f0bea 0x202e07d80f70e8d 0x171c40385151005) (w 0x224c227844d0b5e 0xd6a401c4cf08e2 0x11c423b844f06e2 0xb443c64807899e)) (q (w 0x9dc13a897c901f 0x166c1b783b09027 0x940d14815886a 0xec240cc29d136e) (w 0x20762cd843506e6 0x208607d80f706ad 0x6d44bec6650afd 0x19d412e82f8935f))) (q (q (w 0x170434686850c6e 0x145400a49ff8b3a 0x29fc53b4a1b8a1e 0x8543444a218bb6) (w 0x194453fc5d31447 0x224c238847707c6 0x8b41384aa1899e 0x75c10281a6955f)) (q (w 0x2ac60db85991292 0x19e44db82fd0535 0x24a448142fd8ca6 0x2ace18583288cf3) (w 0x119255ac2d1065d 0x16841d74ab78192 0x2aca55dc4351573 0x14043904abd85a2)))) (q (q (q (w 0x176c3ec4abf8a0e 0x9241964ac18fbe 0x20841ac83ac9587 0xa72562c0f701f6) (w 0x2b2613d8ac7832e 0x2b2e3ef858d0fad 0x2b3642e858d10ed 0x2b3e42d858d10e9)) (q (w 0x2b462c4858d10c5 0x2b4e49d81b306b5 0x14ea53fca7f0d09 0xd5a56ac515084e) (w 0x11dc4538ad7889e 0x11bc1f18a7e95b3 0x133c44a867115b7 0xaac18d891c95bb))) (q (q (w 0x165c44481d903ae 0x2b7e0da86610bde 0x2b8607d80f70e6d 0x2b8e07d80f70f9d) (w 0x2a7419e83190691 0x94c12f8a44867b 0xd22522c34b068a 0x2a741298ae5862a)) (q (w 0xcf41a24ae7948a 0x2ba60178298867b 0x7d40f5c1eb04fa 0xd2c1a2894b045a) (w 0x1c3c1b24aeb94a6 0x1114221897a95db 0x25ee0c3855c888b 0xf9c577c2110ba5))))) (q (q (q (q (w 0x1a1c344829915e3 0xa3a579c6470c9a 0x82c4894945928a 0x1a9a489c68d0d12) (w 0xba45754af58ce2 0xbc10881a295d7 0x1a2432982990536 0x7ac14d4af78d1a)) (q (w 0x94c0fa41eb84fa 0x13bc49c425f84be 0x105420c83b49273 0x2bee2dc861295f3) (w 0x186257ec6510921 0x14b2471c53311c6 0x1cec2df44f189e2 0x2fc23245bf8e42))) (q (q (w 0x2bfe25784608e77 0x12bc580c4ef0a59 0x2c1632f8af49607 0x174a278c4af09e1) (w 0x176430b4b0787ce 0x2c2e33a86889613 0x1a5a580c4b11601 0xe2c1d44b0d89d6)) (q (w 0x2c461c38886961f 0x15ba589c4d9118d 0x1d1a58ac5490bb6 0x2c5e0088015002e) (w 0x2a363098a8d0d25 0x21cc00880150e95 0x2c6e3598af49633 0x2c7634584ad08c5)))) (q (q (q (w 0x2a258fc5b70c25 0x106429940a9884a 0xc3618686969643 0x5fc0c2855b0f41) (w 0x2c9618b86ac9647 0x1a52593c0bf08e1 0x1182594c21f0442 0x1a62595c353069e)) (q (w 0x232a596c21f0442 0x1ce42de4b2f8d66 0x1cb2598c5a70df6 0x107e20f872d8df6) (w 0x2cce331838d0915 0x1c5259ac1fd0b79 0xd3c00e83650466 0x2cde35789788e2b))) (q (q (w 0x2c1259cc5ab0ab5 0x8d44bf4b3b8d5e 0xf42b94b3d8b62 0x88410e8a76967f) (w 0x2d062a4855a8443 0x118c23483610889 0xff42b744459656 0xba448c4b4387ee)) (q (w 0xee01d8b3e968b 0x18d259fc3cd06c9 0x15242ac4b478bde 0x2d2e17489b09693) (w 0x1cf25a6c3d71661 0x1cf62d38b350dfe 0x2cd62d685a90d25 0x2d3e182866d0d2d)))))))) (q (q (q (q (q (q (q (w 0x2d4635786b30fed 0x2d443fd86bd10ed 0x1fe435b887896a7 0x15625a9cb5310ea) (w 0xe342bc4b5587ae 0x2d662f7859516af 0x2d6e18082c70651 0x13e429883f50d25)) (q (w 0x2ce62d38b3896bb 0x1d025afc03306ad 0x2d860088017002a 0xac25b1c44b1185) (w 0x17bc2c04b658cce 0x6fc1594b678cbe 0x2dae180869696d3 0x1b5a58bc7f5162d))) (q (q (w 0xcb25b6c3cd07a2 0x16ac2ac4b6f860e 0x19b434a4b718b4e 0x11cc1f084e496e7) (w 0x2dde2fa897896eb 0xbcc5bcc5c91195 0x2df635788ae96f7 0xd625bfc1a90565)) (q (w 0x1d0c2f54b81802e 0x2e0e38c87248bd7 0x2e162f981bb0af5 0x1d3a5c3c6af16f5) (w 0x20f400b8011002a 0x125432a85789713 0x2e2e2ca838d0bde 0x15e4153864f0d59)))) (q (q (q (w 0x198c2f78b671716 0x26dc54b4b8b871a 0x2a5e44e827f01b2 0x199c1c781030921) (w 0x2dec49486a6971b 0x11825c7c6710d5e 0xc4c5494b918886 0x2a4e35b826104aa)) (q (w 0x27e25c5c5951715 0x17bc54985950bde 0x112c59949f98d6e 0x2e4e1be848c9667) (w 0xeba5cac61f0d0d 0x2e662ca8b97871a 0x16025cdc6750d0d 0x545af4b9d8be6))) (q (q (w 0x13e42778724973f 0x110e2218afe89df 0x2bfe43980171631 0x7d258cc4ad0a59) (w 0x21ca5d0c26104aa 0x2e8e2d885b50d46 0x2e025bdcb7b0625 0x1d325c0c387071e)) (q (w 0x2e964358017002a 0xeba5d3c36d0761 0xdec1d64ba980b2 0x246c21e4bab9236) (w 0x16cc2a64bad875e 0xebc01383a68a9b 0x2ec61bd83a6975f 0x1812574cae90535))))) (q (q (q (q (w 0x2c144bc8bb38472 0xdb421783a8976b 0x176453b4bb780c6 0xe3c081848c9773) (w 0x2ef61bd83a89777 0x2efe2e384d91129 0xcb25b7c24116dd 0x2cac3fe4bc18442)) (q (w 0x2d0e5a185309657 0xd6a5e1c03f0705 0xfc42b74bc5871e 0x2d0e5a18bc787ea) (w 0x2f025e4c1870539 0x13ec2984bc1860e 0x2f360d682aa9797 0x16841c681b516cd))) (q (q (w 0x2f3e28b848a96cf 0x2d625e8c201031d 0xeec2714b598cbe 0x8404344e389d2) (w 0x2702010c0a5014e 0x3c415440a582ca 0x2f4e210854289d3 0xa41f4813d010d)) (q (w 0x4f605080a70412 0x1cda104c4070735 0x44c0698bd580ba 0x38408a4bd7821e) (w 0xb945084bd980ce 0x2742508c6b90626 0x14d449a4bdb8cc2 0x2f7635d8684926b)))) (q (q (q (w 0x133c23b4bdf8b82 0x2f8e2e0868497c3 0xcf618b86610679 0xb7454e8ba115c9) (w 0x19945334be59482 0x2f9e07f810e94cf 0x2a4e32e85ef1525 0x18da528c04314a1)) (q (w 0x10c0884be98b86 0x3fc2474beb855e 0x1ef42c687c497db 0xd0c30f8b2e97df) (w 0x187e4e885f7153a 0xcf20dcc1b90551 0x1acc4e8433d8d66 0x2f9635e8be497e3))) (q (q (w 0x12425f9c0610229 0x18625fac0ff1276 0x298450a4bf78836 0x1741ad4a6185d6) (w 0x2fee13f873697f3 0x2ff618584fd1229 0x4525ffc4f710f9 0x2a52600c10f0082)) (q (w 0x104c1d54a9586e2 0x1b2c38783669807 0x30164db81a286cf 0x1efc603c58b0f89) (w 0x302e17787729813 0xd02606c2830e6d 0x36c39b4c0f85d6 0x57c4ec4c1181a2)))))) (q (q (q (q (q (w 0x30562a585629827 0x1242537c23914dd 0x2a5423b4c178896 0x30660b78754952b) (w 0x229260dc04d0381 0x2cc260ec2ef09ba 0x30862ae8c1f8402 0x11ba611c20b0685)) (q (w 0x29bc4d04c258896 0x309e49486a90d4e 0x11ba614c4fd0f91 0x2a5414e4c2b86de) (w 0xaa411581c0985b 0x30c6267868c985f 0x2b9a619c4350c6d 0xbd43b9417b82f6))) (q (q (w 0x30d605f89b695cf 0x305a61bc6950f91 0x161c2ad4c398206 0x10d42a14c3b8a92) (w 0x11bc0188470987b 0x25b6032896c987f 0xa8414d827f16bd 0x310e23287fc9883)) (q (w 0x268a622c4f50149 0x5642964c4782ba 0x14ea625c4f71893 0xdc423b4c4d886a) (w 0x2022074c0e9189f 0x10dc29e4c5186de 0xd4c1a889e898a7 0x315e1c4857898ab)))) (q (q (q (w 0x1a8a62cc65d0bf6 0x49a62dc65d0bde 0x198c5ab407d80fa 0x317603887b2824f) (w 0x317e2fa85150d51 0x318600b80110699 0x442631c0c9051d 0x5ac0914c6598ba)) (q (w 0x31a6331849098cf 0x2032635c2110341 0xbbc3464c6d8ade 0x31c6038811098df) (w 0x11ca461c6631185 0x6643d94c7386de 0x31de545880c98eb 0x2ec263cc4dd0d15))) (q (q (w 0xbb43434bb1975e 0x150a63dc5cf0ce2 0x101c2484c7d8852 0xf842394c7f891e) (w 0x2dd42384c8188e2 0x11dc013811496eb 0x8fc18083489907 0x122c027848e990b)) (q (w 0x32261f185d2990f 0xcb21cac3950919 0x1342484c8b82be 0x323e1b78560991b) (w 0x2c4a648c2d1051d 0x37c48b4c938896 0xec264ac44b122f 0x1740864c978846))))) (q (q (q (q (w 0x326e32886889933 0xe442a581b714b5 0x3276531868c94b7 0x327e35f81790a7d) (w 0x3286215836b0751 0x2cae25684d11655 0x394651c36f08ed 0x9fc22980bc994b)) (q (w 0x52653c0f901a6 0x14ea467c493119e 0x1c41d84ca98a26 0x318600a8c609957) (w 0x31825cdc5c11735 0x8b43194c619022 0xe5607e8394995b 0x3f41c78ca1119d))) (q (q (w 0x167c3d948cf80ba 0x31d663a829c9943 0x1592657c44f18e5 0x2a6c40d4cb18a96) (w 0x32d6286893c9967 0x318265bc51518c1 0x12aa65cc50d0a22 0x1aa265dc50f0cee)) (q (w 0x1a1265ec4010806 0xf6c1ef846f0ca2 0x330603383a8997f 0xd32661c451190d) (w 0x8144de4cc581aa 0x332622988c2998f 0x2062662c0e31989 0xbd4526481980e2)))) (q (q (q (w 0x108c31a4ccb8ce2 0x18dc201862e999b 0x1b7e36f8708999f 0x108c2cd836f074d) (w 0x17e43174709870e 0x334e0b2832899a3 0x17466ac4010751 0xefa66bc0fd091a)) (q (w 0x1741a64cd980ba 0x337627b852c99b7 0x75a65eccbd0c65 0x57c1944cdf836e) (w 0x338e072890099c3 0x336a612c36f1849 0x33641d64cdb80ce 0x20445c08c61141e))) (q (q (w 0x1ff425b846699b3 0x2fc06880d50ef2 0xd344028283017a 0x123c5c684a71972) (w 0xd3c1a98cd908a2 0x147a05ec0ff0cce 0x20443f381950cf2 0x199c24783bb076e)) (q (w 0xd34141845301fe 0xf7c1c7838d0ad2 0x2f41d883ad0856 0x114424740bd98ba) (w 0x10ac6308cb908cf 0x26343fe44a78cce 0x2fc06d80e30ef2 0xffc25388050222))))))) (q (q (q (q (q (q (w 0x2f403383b1075a 0x310a05ec0ff069e 0x941a644a781ca 0x195c14180430aca) (w 0x15821a6c2ad0552 0x263632a856518d6 0x25ca621c4350761 0x2004635c35306a2)) (q (w 0x336a65cc805017a 0xb441944cd981aa 0x11943fe80e50f9a 0x1de4241847f029a) (w 0x5e40b680bf0fca 0x3154089811102a6 0x20041a7835306a2 0x23420a6ccb9017a))) (q (q (w 0xb4440d87791656 0xc040a58329058e 0x1ff20a5c661069a 0x43c05f846519b2) (w 0x52c284881e869b 0xd4423f84831972 0x5341a980bd1002 0xd4c05f84a6817b)) (q (w 0x9ec63a814b869e 0xd3205ec0bd0f9a 0xd4c05e87e502f2 0x2f60a68cb9069e) (w 0x53405e80f719b5 0x5360da81d6817b 0x44a1a6c0d5195d 0x2cae07d84a780ba)))) (q (q (q (w 0x2f25f5c0fb17d5 0x6d43d940bd9942 0x3286284847e98eb 0x23a2657c35306a2) (w 0x1abc3424cb98d76 0x31da66cc6710b82 0x11ca63bc1a9036a 0x20042258b8d198a)) (q (w 0xc5c1544cdb98d6 0x119405f8c6499cb 0x1ff407f834f06a6 0x162463a880c99cf) (w 0x200466d8ce698eb 0x10d46554c6b98d6 0x20242c688170f66 0x336e6358805017a))) (q (q (w 0x318426985d10d09 0x2c144bc89290812 0x194433388110d62 0x14ea673c48708a2) (w 0x33a6328868507be 0x2c5440681b51275 0x1aec40b858d0f66 0x2f4404835119d2)) (q (w 0x205e63588051036 0x205c674c49318c1 0x207c243845101fe 0x31ac402881b19ce) (w 0x20142698ce8902f 0x114407f881b18d6 0x1a1429c8a3a99cf 0x15643d985b715a6))))) (q (q (q (q (w 0x31ac4028355069e 0x194440d80bd1012 0x336e2c28cda99d3 0x339c40b8ce90919) (w 0x205e07f8cdb08a6 0x5b43f28abd0ef1 0x31ac402815302f2 0x339c62e811299cf)) (q (w 0x205c07f8a7b103e 0x11ba40bcc6b100a 0x1ac444a4ce9899e 0x207c676c4cf19d7) (w 0x2fc4648ce70ffa 0x15642db81130222 0x20141aa834f18ba 0x206c05e880918d6))) (q (q (w 0x315440b880119b6 0x157240bc8171002 0xd541a7814b1792 0x1f3413d80bd1012) (w 0x6d415740bd902e 0x205e072829c8297 0x32ca05eccdb0179 0x2a1c0bc8a690c96)) (q (w 0x26dc0198821021e 0x2f440880e5102e 0xc40884bc984f6 0x1145fa4c55804e) (w 0x147a62ec6670086 0xd4463b4c6b8776 0xc0411f832698ef 0xf8c2878cb69967)))) (q (q (q (w 0x19c435888950d4e 0x55c55e4cb7899e 0x3254650880099b7 0xd4c1a88cdb0ef2) (w 0x32da673c81b1943 0x225410a89290cc2 0x339c40f86b111a2 0x20442678bc90f9a)) (q (w 0xaa25e4c81b017a 0xdbc40487b318ee 0x15644044c77817a 0xb1c34585b70b9e) (w 0xc04494815f0652 0xd541a7881118ee 0x206c3388bc9100a 0x17642fd8c6c98ef))) (q (q (w 0xca427583010d5a 0x1de40b282d10a5a 0x136426384dd18c2 0x19843388c77095a) (w 0x2f24402835506a2 0x328440f43559036 0x20021aac81b06aa 0x207c53489850cce)) (q (w 0x9ec07289b7150e 0x2f2440283550f9a 0xc841a9881106a2 0x1de60728b4486ab) (w 0x320420384c718c1 0x112c247849108e2 0x33125e4c81b0cce 0x112c2488bc9071e)))))) (q (q (q (q (q (w 0x2f2665788010cce 0x2a740fa8c231195 0xab41548281046a 0x198418b8bf10d66) (w 0xd543f28bc9103e 0x15fa1aac81b1022 0x20343d986571246 0x202463a8589055e)) (q (w 0x161405e836f06e2 0x1624628480986aa 0x2f44048665101a 0xdc4410435586aa) (w 0x1a2a05ec0bd06aa 0x120c4004355895a 0x2fc63280f101fe 0xd3c1a9835108ca))) (q (q (w 0xa7205ec0bd0ffa 0x44a404c19901a6 0x2064088481b80e2 0x2f2628986a29033) (w 0x6825bbc51516ed 0x6644c14c23841e 0x4400b874498a3 0x1d12630c82d002a)) (q (w 0x1d12632c0d301c2 0x181a636c0d101b6 0x9f414c4c75845e 0x93446c4c778332) (w 0x6c412881d891b3 0x32be33282aa9943 0xe6a65bc4410905 0xe9c1d88409008a)))) (q (q (q (w 0xc4236837a998b 0x33be32e857899cf 0x1b625b1c66316c5 0x19742c046d98cca) (w 0xcc0d04cf18bde 0x33d62b0820d19e7 0x6aa67bc2f50eed 0x33e62b78573044e)) (q (w 0x8ca67dc54b135d 0x32d267ec0c30196 0x5265ac4c308a2 0x2f6a67fc4210856) (w 0xaec0fa4bdb9252 0x34063448685042a 0x2e9643580111749 0x2f3a409c813051d))) (q (q (w 0x26da5e7c65f08a2 0x3fc2464d0381c2 0x33ee2c98cfa9a0b 0x1812463c4cd118d) (w 0x4ba11dc23b0822 0xd1450a8a610ca6 0x4be33083170d72 0x1c9a530c3f10709)) (q (w 0x1b43a94d078e42 0x25c0a84d098492 0x1d4c4ba830b0236 0x1c1c0b487270dc2) (w 0xfc41e787710e42 0x304c29689c109e2 0x60c220864508fe 0x1e5c0f181850012))))) (q (q (q (q (w 0x245a04bc4f70f4a 0x5f43958753889e 0x444036806700ba 0xc8429280970f36) (w 0x34244ba4d0b8f56 0x1aec3d681110f52 0x1eac685879f0d62 0x142418589589a13)) (q (w 0x342e0708a6a92b3 0x118a686c20703a1 0x3fc2484c35986a 0x1e8c2ed85709a1f) (w 0x344e0768ac69a23 0xaaa479c10311e5 0xa744db81c71252 0x3456330827b0f4e))) (q (q (w 0x344268bc5131a09 0x16140c281810b32 0x3ec15741818f5a 0x34c070872b0366) (w 0x60413d86611a2a 0x6063c885a10f52 0x1caa688c0e11591 0x2c8a68ac0fb01ee)) (q (w 0x1eac256868b0b6e 0x6643d085890da6 0x6cc02d81d7052e 0x34c070879b0e56) (w 0x191c0c080bf01ca 0x19943d186670f3a 0x314413d88188303 0x2b1a0c0c1810f43)))) (q (q (q (w 0x9ec0c08d1501c2 0x1e8e6888d148303 0x2a1c0fa831114d1 0x29cc3d389830322) (w 0x2b1e0c087a30562 0x2b1c06980e10e55 0x6043d182af0366 0x55c194418184f6)) (q (w 0x1ab427584808f47 0x287e0dd8a1e958f 0x12020c0c1810f21 0x14d408748c5918a) (w 0x2c8e62e81128a6b 0x1a1a68cc6590539 0x26f268dc4d30ba6 0x112c6394d1d833a))) (q (q (w 0x17bc32e89d09a3f 0x16dc163868a9a43 0x14cc30c832f095a 0x348e124841b02ce) (w 0x268a5abc54b16ad 0x13ac5014d2582c6 0x2e760d88b9c9a4f 0x2a5a694c0e513c9)) (q (w 0xb6463b4a97889e 0x3ec02d810a9a57 0x33362fa8ccc9a5b 0xaaa697c19303b5) (w 0x12b44e44d318502 0x1dc4168828c9393 0x5e40b687951a67 0x6043c9817f0306))))))))) (q (q (q (q (q (q (q (q (w 0x34de35d88df1a6b 0x135c23180c90ee1 0x34e60c08793095a 0x60c0bf80c90521) (w 0xd1269dc1810f26 0xc2c3ca86bf05de 0x178428286990602 0x12f4398866f0df6)) (q (w 0x118c232849d07a6 0x14943d2879703c6 0x34e469b87a91a6a 0x11040c281830c8a) (w 0x61669d87710f56 0x19be1f582170ba5 0x61405f89e50f21 0x3c45ff41859a6a))) (q (q (w 0x1e96038810b0f2f 0x1e7a3d4c0710215 0x2c823d2c7910f4a 0x6143d24b21896a) (w 0x5ac04b87948f4b 0x60c148409782a6 0x2ffe0c0879302fe 0x1dc404b87a5017e)) (q (w 0x11040c2879f1332 0x14a204bc1810f26 0x13743b8418589ee 0x1e9616382d10d12) (w 0x1e4a69ac1750691 0x2a723d2c1810f4a 0x326c54d4d378bee 0x194448b4c9b899e)))) (q (q (q (w 0xb443d287711a73 0x1e4c04b879b0f56 0x1b7c06747a58302 0x774004800505ae) (w 0x4ac66e400583c6 0x25c3d28005025a 0x5fc0c1828d0522 0x1512004c1810f26)) (q (w 0x5e464f80cf8802 0xb441f18795002a 0x19cc395877119d2 0x38c06f80d50ca2) (w 0xb1c64d8c310d12 0x133c0c087930f4e 0x60c004879f051a 0x25c3cd87ab02fe))) (q (q (w 0x3452004c1810f26 0x2fc08a810f00ca 0x5b469941dd97fe 0x1afc3ca879103ba) (w 0x1e4c3d5817f0306 0x34520eec0090302 0x2fc0a98d09189e 0xb443b884dd17fe)) (q (w 0x6043c98009051a 0x25c3cd818302fe 0x2ffc05f89e50f56 0x1b7e27a852c83c7) (w 0x1acc096812b0f5a 0x25c3d58795000a 0x25e1e784be800b 0xa3400281e30f21))))) (q (q (q (q (w 0x240ee879f17fe 0x6043c9817f0306 0xfc431d8984800b 0x199450f400996ba) (w 0x198418b8bf08257 0x5fe1be83ac825b 0x33220c0c54b117d 0x3fc3ce418381f2)) (q (w 0x100c0494005800a 0x18da0eec62f0c6e 0x32720f1c5c70862 0xbbc490472b89a6) (w 0x1e4e07f8c7e8ee3 0x2ffc05f800518e1 0xf8467340058f22 0x1e563598c7a8f23))) (q (q (w 0x31923cdc6af1a41 0x1af43b8479d81ca 0x1e7e35a8ad48ee3 0x29da3d2c5891515) (w 0xf7465f47a78b12 0x1eb63338c388f57 0x332a45fc66711e5 0x165c65048f38d5e)) (q (w 0x2a2e2cb8b9c943f 0x2c520c0c5930301 0x19c417e45878b0e 0x2b562c48b4085fb) (w 0x2dba58ac66717e9 0x1acc4854b4182b6 0x200e35a88029217 0x2b72558c00d1561)))) (q (q (q (w 0x39456c4add8d62 0x16fe2d385be95b3 0x27e25aec661171d 0x197c5da49f98cba) (w 0x2dee35b8b7a96df 0x4ba0bdc6bf02f5 0x1984613412f82d6 0x187e359861e971f)) (q (w 0x14825cec9b71859 0x160228ec51d0782 0x2022290c57d0c92 0x17c558457d84fe) (w 0x20261de89f88b03 0x2eaa4fcc3cf16d9 0x282a558c3ad0062 0x2b4c2484a0b815e))) (q (q (w 0x2d2a5b6ca0f0cce 0x12d41da4bb58322 0x5c5cf4bf5895e 0xbd451f8910973f) (w 0x51a488c4dd01d6 0x28fe346866f8cde 0xd9a5ffc18d0521 0x1ac44bc4367800a)) (q (w 0x30b626b8776984f 0x1a32618c54d0cb5 0x215c5b04c3987c6 0x19c4330865a96c3) (w 0x1724179868c989f 0x31ee3598c6e98cb 0x326e02d81b303ad 0x1d2a64ec3df0ba5)))))) (q (q (q (q (q (w 0x3ba650c0fd01f2 0x125265fc013001a 0x332664c65f08a2 0x33600286cb0dba) (w 0x43a365c0e117e5 0x205a36ec0f901a6 0x213a5f9c0e5180a 0x5e408a4c0585d2)) (q (w 0x344c32c889c9997 0x339e0b18532913b 0xf141ab84e508e9 0x13f44e94d098772) (w 0x345635e886e93a7 0x742690c549108d 0x15242ae4d33835e 0x301407289189a77))) (q (q (w 0xcec0e68114980b 0x34fe03881d89a7b 0x2eb269ec0e51a7a 0x34cc0fa4bad8736) (w 0x34241e3805b11b2 0xb9c32c827f16ea 0xa7417282e905b2 0xb9644e80e50542)) (q (w 0x2eb2684c35b1a11 0x7d411a81b11356 0x3e45ba83c70782 0xb6419f8d09089e) (w 0x6440cc889d05d2 0x5d44ad81c70386 0x714088804d022a 0x39448c80e505ca)))) (q (q (q (w 0x26ae66e8840838f 0x54c45384ad180a 0x16c08880fd1802 0x9fc32c847306ae) (w 0x2dd6072889d0536 0x2cbc5d6c9d30a59 0x4442e980fd16ea 0x300402d896302a6)) (q (w 0x11cc4538357095a 0xa6c32c827f1902 0x664602889d01ca 0x2dd60e382e50322) (w 0x192c27586a713a5 0x12044204d338ca2 0x12b4453843f1a66 0xba460280fd1356))) (q (q (w 0x45419f833302a6 0x34f40e7811101e2 0x39417281c716ea 0x12b407c89aa867f) (w 0x54c19f8ad91a12 0x34f40e781150222 0x71c5ba82e905ce 0x39444e8c0505ca)) (q (w 0x5640ae8750838f 0xb962d88a04839f 0x5400880170eb5 0x33c29f433f8ed2) (w 0x26ae26b868a819f 0x87610e82270c2d 0x184c30b81fd0b7d 0x134028848c940b))))) (q (q (q (q (w 0x104022848c96eb 0xf542dd88ee980b 0x3426002855d0ab6 0x2826331838d1411) (w 0x2ef600680591779 0x13fe33584ff0d25 0x1a12699c71f0709 0x14b269eca7f0b9e)) (q (w 0x26b26a0c531079e 0x1403949ad800a 0x28660028a1880e7 0x8ca005c0050015) (w 0x143684233800a 0x1b5600286d48da3 0x1bfa37ec0050df9 0x1437c46ff800a))) (q (q (w 0x1b3e00286ce8df3 0x79a37ac0050de9 0x1422241e7800a 0x23be00288ee888b) (w 0x1cf238ac0050e29 0x14409473d800a 0x160028cfc9027 0x76267ec4a10a35)) (q (w 0x351602d8d438366 0x351e2f085e510c5 0x12026a4c1891431 0x1c1c3994d4b81e2) (w 0x2d5a6a7c0971a9b 0xc2c6704b578b22 0x107c12288ee99c3 0x354e2988d411aa3)))) (q (q (q (w 0xaba6aac0f50901 0x164c2bd4d579112 0x7d26acc54b036a 0x194c33a82af035a) (w 0x8143184d5b8c8e 0x1bb40d54d5d8422 0x12746834d5f8df2 0x1ed2222c645088a)) (q (w 0x212c00b8011002a 0x171c216862c9a0f 0x358e11983b49ac3 0x123a6b2c16f068d) (w 0x114c3338d678202 0x10d42e086369ad3 0x30e61f08c389ad7 0x1a1c346867309c1))) (q (q (w 0x34de69b8bf09adb 0x8c6b7c3dd0751 0x35c61b48c81187e 0x35ce0ec802503a5) (w 0x15ea6bac6530d09 0x193632b864d0b32 0x85e10b8215028d 0x22da6bbc9b30a41)) (q (w 0x22de07e8b75180a 0x196432580ff0559 0x7a40f782f896eb 0x6dc1cc857e9af3) (w 0x2ac0664d7b8cc6 0x19e40d689949afb 0x24a435649958552 0x318e1688c629aff))))))) (q (q (q (q (q (q (w 0x52a6c0c0310229 0x38c23b414b8cca 0x8c1d44d8386e2 0x160a6c2c37108ee) (w 0x20c09f4d87836a 0x43c386806d016e 0x1e2451a8c01022a 0xef40f680bf0192)) (q (w 0x16c421a862c8107 0x16d4343413f8b5e 0xcc44378d898b5e 0xc5c4394d8b866e) (w 0x363e3328d589b1b 0x1f0a6c8c1cb0f85 0x2d43864d938b32 0x16d4574829b0cb6))) (q (q (w 0x1c641c240b58b66 0x3fc1574d958e4a 0x162446687c29b2f 0x2e8a6ccc1f303e2) (w 0x2e8e1e383c30a36 0x366e089805b0f85 0x367608980af0229 0x367e07b80fb0e19)) (q (w 0x323a6d0c41b0a65 0x14ca647c5b30b5e 0x36960b18da3896e 0x367408980fd0e19) (w 0xf44396841c9b4f 0x185c27f84f50a0a 0x16942ed8a81118a 0x2e4c2ba45059022)))) (q (q (q (w 0x1cb633086a48aeb 0xab25c9c0d50e19 0x362260dc2ab1836 0x36260f8886f136a) (w 0x2fc26d4c0e31995 0x21bc2d88d8b0cc2 0x36ae28d86ac9b17 0x1afc683841b1169)) (q (w 0x36be07181149b5b 0x1c44168a650225 0x22d420d884b099e 0x8fc34386850676) (w 0x99419f85af0b6a 0x176c1de83c70786 0x1f0c133886b10de 0x8fc6d68d8b10e6))) (q (q (w 0xf1c1e18265067e 0x362c43985db077a 0x21bc3e1826710d6 0x34ce1198d32867f) (w 0x2716159837d1389 0x1e226c5c6650b06 0x1a126d6c86f18f2 0x15826d8c5af0b6a)) (q (w 0x158a679c56319e6 0x19942bd4db38386 0x36d60da85b10b66 0x1f0c19f8db790c2) (w 0x36ee06d810a9b73 0x24363868d9f1219 0x14ca6dec65d17e1 0x364c6dc4dbf895a))))) (q (q (q (q (w 0x1c3219fc33f10c2 0xd626c9c0d301c2 0x5d40894db981aa 0x12b4345886e9b83) (w 0x1afc270868a9b87 0xef42da886f1b12 0x289a6e2c5af078e 0x1664136404d809a)) (q (w 0xcfc0f881ed0b2a 0x371e0ab8974944f 0x372607c80d50221 0x372e1d7843704e1) (w 0xd626e6c0ff0225 0xd62058c0310162 0x5a408680db01a2 0x374613d8bf29b9f))) (q (q (w 0x158a6e9c15f0fe9 0x7cc0f88857119a 0x1e22466c5b30b5e 0x26ac3c44dd581ba) (w 0x1f741688dd790de 0x376e49d848e9bb3 0x289e3e18a271b69 0x16cc2d886651b0d)) (q (w 0x2e4e0718b929b0f 0x293a6e5cabb1b95 0x59c3b482690d8e 0x1fd42d785b51096) (w 0x375a6eec68f067e 0xb1c2d785b502c2 0x15bc23e85049baf 0x176c44586990c72)))) (q (q (q (w 0x1da4134886b0b16 0x11f65138861047e 0x1fd411f8dd70659 0x370c2964dd7867e) (w 0x375c4258ddd09ea 0x20f42d785b5058e 0x8fc23e83270cce 0x199c41e833f0fea)) (q (w 0x162c11f85049b87 0x370a282ca2710c2 0x370e19f87f50616 0x20b443784411639) (w 0x16d414d80bf01ca 0x36b26ebc2c70b5e 0x16bc2da82c705a2 0x377e25684609b5b))) (q (q (w 0x370e6e1866110e5 0x11042b089c90d15 0xb1c6d6886f105a 0x37862d985af0b6a) (w 0x61c14682730555 0x378e19383010ac6 0x8fc2d985af1bc2 0x378619f87f51b86)) (q (w 0x8fc2d985af1bc5 0x1c326f1c33f0fea 0x4446f2c0fd01f2 0xd7c2568469017e) (w 0x158434581cd0336 0x36b4437882d0ac6 0x378441e8de3058e 0x370c2d985af0b6a)))))) (q (q (q (q (q (w 0x34226f0c33f0fea 0x21ac2ee85df093e 0x104c315856f0a52 0x1c41d683b106fa) (w 0xa24145845d0c8a 0x21842a488110b4a 0x36b441682c9144e 0x212c34584ad0d0e)) (q (w 0xb1c2d7886f1356 0x1fd416887890b6a 0x21aa144c35f067e 0x8fc209862b0c32) (w 0xa244d485571956 0x289c430858906be 0x12b43438dad105a 0xb1c2d7886f0d16))) (q (q (w 0xa2619f87f50b6a 0xa242ae828b08d1 0x16bc2da868b095a 0x218442b85490b12) (w 0x20b443782c7144e 0xa2619f87f51b5a 0x144c356428b9bc2 0x21ca24fc5b10b6a)) (q (w 0x57c425849f0616 0xa2c193832f0602 0xcfc3fa8dc3047e 0xcfc18587f48517) (w 0x18ae358886e893f 0xc0424f88730d4a 0x11f24d4c5b10b6a 0x1aec4398271012a)))) (q (q (q (w 0x21bc26b868d0d62 0xc9c16382d10f12 0x16bc0f881ed1352 0x26a619f87f5047e) (w 0xcfc3fa823f1915 0x21ca645c9a91096 0x322c180849f1b56 0x16d4145883d1352)) (q (w 0x370c1e383c30b62 0x127e07982328517 0x26a619f8cb30fe9 0x370c4d4827b0555) (w 0xeb24d4c28b0fba 0x73405c8a1708d6 0x26c415780b50cb6 0x16cc2da827b1232))) (q (q (w 0x1f746e189a9058e 0x80c2ad40b58516 0x9ec6cb41ff83fe 0x370c14587dd016a) (w 0xa2e07f82a8816b 0x11ae2c48c8f10ad 0x16c42da865f1791 0x2f2611488ee9353)) (q (w 0x322e16482cf0dfd 0xeba647c31f0555 0x8cc38f4cab80da 0xef42b1837a9967) (w 0x146a6e1c5b30b5e 0x37861e383c301fe 0x16c421d86b50c59 0x2d43e14de38b5e))))) (q (q (q (q (w 0x37560b28dd4816b 0xcb26f3c0d10e19 0x37a619f87f5047e 0x19841548de10d59) (w 0xc0429285b10b6a 0x374e19f8dd31bd2 0x18ae6e9862b1095 0x16c42da83010e59)) (q (w 0xc9c16386868e5b 0x1cb411f85af0b6a 0x21bc315833f0fea 0x293e1638a4e8c57) (w 0x16d413d8dd91bb9 0x21cc19f87f50b5e 0xc9c64782c70c56 0x7c43e1830b065a))) (q (q (w 0xcfc3fa823f03e6 0x323e333862b10e6 0x20f26e9c30b064d 0x2541368c8f08fa) (w 0xcfc0f681f104e2 0xcba23ec62b10e6 0xcfc3fa823f02b6 0x293c3e182690ed2)) (q (w 0x2d42d785b50c52 0xc042748504816b 0x21ac138847d012a 0xcfc0f881ed016a) (w 0x323c41e862b10e6 0x10c0e481c0816b 0x11f60288c8c8393 0x16cc2d781cb1b65)))) (q (q (q (w 0x14163e184e9816a 0xdf46e5462990ae 0x6a419f81ed0f4a 0x2d40e581f10392) (w 0x13a442b8a2710c2 0x1bfc3a1462b8f86 0xad40ff82290bda 0x59c305832f065a)) (q (w 0x7c40f6876904e2 0xfe42a4823f0b4a 0x18ac42587a514ee 0x72c235833f0fea) (w 0x21843e184e910ae 0x8a605a81a9144e 0xb1c47783030655 0x14cc29888e30932))) (q (q (w 0x8fc40885a50b6a 0x104c53b85df07f2 0x15642dc85bb075e 0x7241d6835f10de) (w 0x212c3d2837d03e2 0x11ac19f87f50c56 0x21ac05a81a90396 0x215c2a4822904d2)) (q (w 0x289c43087c309d2 0x1fd4315884b02be 0x12645a64229867e 0x156429985310402) (w 0xebc1af84130aba 0x7244088167075a 0xdf42f2854903e2 0x21ac13487690f4a)))))))) (q (q (q (q (q (q (q (w 0xcfc3fa8a770bb6 0x2d40d481cb08d6 0x218411484e910ae 0x212a2f2c7c3144e) (w 0xdf443585e51576 0x8a453b87a50bb6 0x72c274846b10ae 0x2d40e481a90f86)) (q (w 0x8a6513886103e2 0x2aec1358bbd0381 0x7b42a787a506fa 0x6a4430833f077a) (w 0x7c451380b50392 0x20a2f2c4350452 0x11943ee82fb0a72 0x1c3431f88cd1ad2))) (q (q (w 0x1442b981c10736 0xebc35d835f06fa 0x166c40e813f1886 0x7b421a85e510ae) (w 0x6a419f83c303e6 0x21840f880b50392 0x20e114882d144e 0x4fe0e581c30ad1)) (q (w 0x176c53b84e910ad 0x7b4041886b04da 0x218405a81a903e2 0x18a2041c33f144e) (w 0x289c43080830b12 0x4fc1b98dc28107 0x72c1d7413f8386 0x1794138826d086e)))) (q (q (q (w 0x7c40e4833f03da 0x289c43087a506fa 0x4fa0e0c0b50352 0x4fe11480b50b5e) (w 0x4fc1358de304d9 0x21cc19f81f103da 0x70442540838106 0x215c041884a827f)) (q (w 0x20e05a8d91027e 0x23ba09fc1870519 0x57c19741c18bbe 0xcfc3fa8083047e) (w 0x1f0c0e585050512 0x57c041426b816a 0x2ac2041c33f0fea 0xdf411481f10392))) (q (q (w 0x218428288570f4a 0xa840e581a9144e 0x2d40e1826b0fba 0xb1c041832e816b) (w 0xcfc3fa823f016a 0x135c3c440838f86 0x726072829a816b 0x369a0e5c1870529)) (q (w 0x1b74365870d00ae 0xb9c3c4422982ea 0x9b6185869884d7 0x23ba138c0df021d) (w 0x270a144c5bb0b72 0xbee2d885b50cc2 0x68219fc4350c65 0x6a43d344e9805e))))) (q (q (q (q (w 0x15745e885588a0b 0x18a636787388bcb 0x26aa315c30516e5 0x20762d785b505ea) (w 0x36c2396c6b10e59 0x1ac44d449ab899e 0xbee35c82fa9353 0x16142c5812710c1)) (q (w 0x23224e1c5b30b62 0x19845d14a2786be 0x1ac44464a4f90e6 0x21ca5a6c5b10b6a) (w 0xf3c30c4ba389fa 0x2f461808328977b 0x1bf209fc13f03a1 0x2c92182c309060a))) (q (q (w 0x2c962d885b50cc2 0x2aca445ca2d1115 0x20743c481571bae 0xc7c158481d84f6) (w 0x207441e866701fe 0x1a3c0f981f10fea 0x21bc35f8d88903b 0x323440e886e991b)) (q (w 0x1b4c17c8354903b 0x16d40f680bf01a2 0x35441685af03e6 0x207451d810f0e1a) (w 0xcfe35d833e86ab 0x21bc04185af0b62 0xd566cd8354991b 0x20b426780e31905)))) (q (q (q (w 0x21bc1aa8a651b3e 0x9244ba43559096 0x320e0a981770ed2 0x1fd4646886b06aa) (w 0xc7c48643559096 0x320c0898a3b18ba 0x1fd434781f303e2 0x21aa18fc0ff0cce)) (q (w 0x16bc2d8831f067e 0x21bc1aa883d0106 0xfe41da431f9096 0xf4c259869b0466) (w 0x118c23f863d003e 0x3d4079828f052a 0x1424220887d128a 0xcfe06488110b4a))) (q (q (w 0x43c077845313bd 0x20f433380ff1476 0xc043c482c7067e 0x16d41a489650696) (w 0x20743ee80830b66 0x1afc4d5882d02f2 0x1afc26b8c6e867f 0xc7c19f886e86ab)) (q (w 0x344c416431f9096 0xcfe13d8a651b3e 0x19845a680b90a69 0x16d42d7868504f6) (w 0x118c05f86b11356 0x26ac256882d0882 0x16bc2da86b10d0a 0x21cc425886f08f2)))))) (q (q (q (q (q (w 0x2d434640b9863e 0x2d62d782c705a2 0x1f0c03889f10225 0x20b443e80f1016a) (w 0x1cb45a689ab09d6 0x1f743fa886f0d62 0x2e418f88731096 0xc7c439884b05f6)) (q (w 0x20f44d4886e816b 0x212c18f8873016a 0x14c40b38768816b 0x2e605a84130872) (w 0x18c217dcbfd0169 0x2d0c6a940b98172 0x57c49c8639165a 0x169418589f512ee))) (q (q (w 0x2d427a8b4f1022 0xcfc0a5886105f6 0xbee3e1887304f6 0x5ac18fc0dd0f51) (w 0x21f407889b51b8a 0xbec3fa81c7105a 0x13d429281f10f86 0x15c217dc0b510e6)) (q (w 0x176c501833f8c72 0x16c42d080b88a6b 0x23ba05cc0830b5e 0x2cb46a0869b87ea) (w 0x304c34c8939059e 0xc2c670897702be 0x13d440885a5169e 0xbec3ee80b510e6)))) (q (q (q (w 0x1cb64e0882c85f7 0x1a043c48d8302b2 0xd041a486c305de 0x1a0605a85250106) (w 0x54c0ba89a30ed1 0x843b4481d816a 0x56429889a30826 0xbbc15487890092)) (q (w 0xd2434086c31b3e 0x7b4305881d0682 0x149404183c3077a 0x34541a441ed816a) (w 0x345431943bd8106 0x54c29884130d03 0x16c40f6886b077a 0x13d405a80830b5e))) (q (q (w 0xbec3fa8873016a 0x168435e862e83db 0x361c430891510d6 0x21fc437898506fa) (w 0x1fd43e181ed0602 0x20c2d785b105f6 0x7b605a887309ea 0x16c42da83011b55)) (q (w 0x11e433083c70786 0xbee05a852503da 0x113c1dec72d0f11 0x367c32d8ad301ae) (w 0x19842d985b51a22 0x9ec05a81ed09ee 0x1cb405c86c88e5b 0x11e452784f702be))))) (q (q (q (q (w 0x2d429281ed0d1e 0x20b205cc7c30fea 0x36b416488ef09e2 0x350420a81fb0486) (w 0x57c609832d0652 0x20442d286af10d6 0x1a3c23c8a4f09ee 0x1f7417d852503da)) (q (w 0x21bc3fa80b50172 0xbee0328dba8173 0xf0c05c851b1649 0x2d423c8525078e) (w 0x57c05a40b983da 0x1b26492886e83db 0xc040f6c1ed0651 0x20f433380ff0562))) (q (q (w 0x194088472d8172 0x6cc147870d017e 0xab415482730506 0x199c07f87c3103b) (w 0x1cb43ee80b9107a 0x38c088472d8602 0x7b439687f49097 0x9ac1a041ed8fea)) (q (w 0x2d4041815302c6 0x106c340886a84d7 0x16c413585310826 0x9ae05a80830b5e) (w 0x1da40ba89b50681 0xc0404181f104d6 0x25ac147426b83da 0x3fc333881c8d03)))) (q (q (q (w 0x1f0c05c883d0602 0x31c2135c26b0fba 0xdf43d2472d817e 0x1e962cf849110ae) (w 0x5ac3868125194d 0x444087805d00ce 0x27020f9c3c703e6 0x374416878902c6)) (q (w 0x8a43b481f301ca 0x27043c441f3816a 0x8a605a815302d6 0x7ce05c81f31079) (w 0x364c38680650229 0x8a40f980fd01f2 0x14943e181c7105a 0x7b405c883d016a))) (q (q (w 0x26fc6c682ac83e7 0x1e940ed481d84e6 0x6d4486886100ca 0xaa45ba81a90366) (w 0x20b23d2c6670106 0x1c44f381130452 0xf0c3d283170a3e 0x199c05a8525078e)) (q (w 0x20743968293030e 0x9ac05c883d0cce 0x7b43e181f30fba 0x7b605c883d01fe) (w 0xef20f9c18703a1 0x2d407280dd1baa 0x59c4b3876884d7 0x31c2149c0b502a6))))))) (q (q (q (q (q (q (w 0x9ac15081971bca 0x7b416380b9107a 0x2c72135c7dd0f86 0xef62d785b5087e) (w 0x22fc0e882731335 0x16d602d80830366 0x3441de8b8d0e19 0x2e441e80bf01b6)) (q (w 0xb443c4886f058e 0xef63fa8dad105a 0x1da45a0841711dd 0x14c46a08169095e) (w 0x1c4149810d0a5a 0xef405a88110b4a 0xb443c482c9059e 0x9ac0f68dad105a))) (q (q (w 0x20f407f87c30fea 0x8a440d41ed8172 0x147a114c1ed0f86 0xe3c45b84910cbe) (w 0x206c5c981750122 0xf1c1e181f118e2 0x7c622580b50a4a 0x20b2135c16b04e1)) (q (w 0x2e441e822903e2 0x20f407f81ed0f86 0x36c6f341ed8172 0x318c321899883e3) (w 0x9c606e86c88453 0x31c405f85b503e1 0x1f743e180b9107a 0xe3c1d4427184e2)))) (q (q (q (w 0x364c234805b06be 0x31c405c883d017e 0x5943e185330826 0x9c43c484b70fea) (w 0x8a43ee4293816a 0x1fd413887890526 0x2c945d14271816a 0x9c405a81ed09d6)) (q (w 0x112c44b8ba284e3 0x20f405a8271105a 0x3fc0f684eb0172 0x31c205cc0b9107a) (w 0x8a4386878901a2 0x1f7403881db0336 0x21842c48857119a 0x16140418db51a8a))) (q (q (w 0x7b63e180b50172 0x16140418d4503e1 0x1f0c0b587a90172 0x9c60f687f503e3) (w 0x16344358d150c5d 0x20c2d785b1119a 0x1fd43e180b90b0a 0x26643ee429383da)) (q (w 0xa4c05a84410f12 0x35a2138c83d04e2 0x366435b80ef0a3e 0x76c430862f005e) (w 0x1c40938c7110d6 0xf1c1e185b11386 0x149404185b30b5e 0x1f0c05c8585016a))))) (q (q (q (q (w 0x7b43fa827103e2 0x13dc240408388b2 0x2d4220808301e2 0x2d407f883c816b) (w 0x11ac6db40838106 0x20b43e180b90b0a 0xfcc30b40838106 0xf46be40b587fa)) (q (w 0x49e6598a608173 0x11820f6c6b115e9 0x19120f8c36116aa 0x7962d681e50dee) (w 0x9c638387330979 0x792149ca6108fd 0x12bc39241e58b56 0x11fc6a0852d07e2))) (q (q (w 0x33da1dec4410a62 0x2a3c3bb43c385d2 0x2d143e343c78f1e 0x1a2c334869287fb) (w 0x11ae309886888d3 0x1c2a25ec7270c89 0xa520f3c2d703ce 0x237a16bc2cf0312)) (q (w 0x10d41d345a58d76 0x166c31b45af8b2a 0x37449245b18b82 0xba435f834a8b67) (w 0x1fe42d987768b6b 0x1bde2d9878e8d93 0x2452385c3170559 0x21e2386c53514fa)))) (q (q (q (w 0x20c53a4727951e 0x1e260df857e8ed3 0x1e9634489930689 0x191c3348b6b0559) (w 0xc4418a81f48f87 0x250a3eec083055a 0x204643c87f584f6 0x184a40ec59519e1)) (q (w 0x16d2416c3f107f2 0x19b4186483d82f2 0xfe433583b4861b 0x9c242bc6990d2e) (w 0x1a5c34c866b07f2 0x21ae2f1869890c3 0x1f2a437c1591381 0x52429846c98d92))) (q (q (w 0x1a5a439c85707e2 0x2fd215ac66d056a 0x21ce59a84b510e6 0x5260a483cd10ad) (w 0xaca45bc16d11bd 0x20c5ed48cd8cc2 0x25ae0418928921b 0x264e42284d70f05)) (q (w 0x266e2e0859b0ad1 0x1be24d4cc2d0fd9 0x5424d5c303060e 0xd9a0a8c223044a) (w 0x896231846507a6 0xade24e82b70e45 0x1fe224eccd910d1 0x33643ef47239156)))))) (q (q (q (q (q (w 0x22ae3f187d70fc2 0x2e21e3c3c70ee9 0x21f4230847f003a 0x2e643780bd0882) (w 0x173c330892915e9 0x24a604186710d0a 0x26fe35886af1099 0x23a416381cb1559)) (q (w 0x263c34649c38b82 0x309c2a085f70c3a 0x1e0c4c9866102da 0x20c4df884510b2) (w 0x25e415d88f08c3b 0x158410686491552 0x29342e0859b1336 0x22da478c0830ce2))) (q (q (w 0x24a430e48b789ae 0x1aec35e87ec8c3b 0xf341ea86189253 0x140406580b51556) (w 0x9c41eb8bbc87ab 0x14041ea84611327 0xf5606480b50882 0x277e2b3802b1845)) (q (w 0x2d605a84991325 0x264e33083171635 0x14fa4f8c6bf10a1 0x4bc3c64a4f89ae) (w 0x20c43c87f9109e 0x1acc35887ec825f 0x29944f887fa94cb 0x198418b86a693e3)))) (q (q (q (w 0x1428383b494eb 0x3ec3da4a7d817a 0x1f5435d87de9637 0x18764df861c963b) (w 0x3dc592c0fb0e91 0x29ac4db8a87169b 0x1f8442d887904f6 0x193c2b04a6b8106)) (q (w 0x1fec0bc8a5296ab 0xd125b5c9f110a2 0x2e4e04181791422 0x1f8a5d1c5cf0341) (w 0x20c1894b6b96d6 0x7d604181f48627 0x242a4a8c08312a1 0x20c1e4490b8106))) (q (q (w 0x263e041898e8793 0x285216fc08305bd 0x20c3bd4a158106 0x267e041899e8ef7) (w 0x2472515c0831455 0x20c520491d8106 0x2a760418a9c9483 0x2a424bfc08312fd)) (q (w 0x20c5434a918106 0x19e60418678950f 0x4256fc08315bd 0x20c57540118106) (w 0x29160418a4495d7 0x97a489c0831225 0x20c00a425f8106 0x5e0418016802b))))) (q (q (q (q (w 0x2d7250dc0831435 0x20c5084b5d8106 0x187e041861e9423 0x2dea5d0c0831741) (w 0x20c5494b7b8106 0x2ef60418be49527 0x267219ec0830679 0x20c5c0499d8106)) (q (w 0x2e3e0418b8e9703 0x5ea467c083119d 0x20c680417b8106 0x236604188d897b7) (w 0x2e7a5f2c08319fd 0x20c6bf4b9f8106 0x308e0418d7697fb 0x34da4d9c0831365))) (q (q (w 0x20c4ca4c2d8106 0x20e0418d5a932b 0x26d262ec0f71635 0x5e45c98349045e) (w 0x5e43c04b938d72 0x2e4c3544c8382d6 0x8fc1a04a119422 0x323600887ce9727)) (q (w 0x174a647ca6f17f9 0xfae34583eb042e 0x25fa659c14716fa 0x26dc14d8bfd14de) (w 0x214413d86610ce2 0x19844b586a699ef 0x33fe35886711166 0x51a680c0f70e91)))) (q (q (q (w 0x19c465943eb87d6 0x543cc4cb385ea 0xe9a689c011002e 0x6a45dc4d158b32) (w 0x28561268a149773 0x310a69bc0bf0da5 0x27a26a9c0710b42 0x1c455d811106fa)) (q (w 0x5c00a8c8c93d3 0xd2c12c8312991b 0x5e45084d5b868a 0x13dc4274a118d72) (w 0x284627580bf1422 0x35de49580c91905 0x2fc50884f713ca 0x1fe436988790f8e))) (q (q (w 0x242c13e88d89423 0x242e17482a10536 0x1cda6becb7b11f1 0x2f946bfc011002e) (w 0x28c42a184c30842 0x361e3dd8179193e 0x362618988d90691 0x1acc6ad82ed05ba)) (q (w 0x2fc4858d771b1b 0xba43598d7c9aef 0x18142bb81d09afb 0x7a412c819112aa) (w 0x35f457985d30d46 0x5e408484e10782 0x2cbc06e8d5b07ce 0x19c417488b11216)))))))))) (q (q (q (q (q (w 0x5e46c645778d66 0x361c6bb846292ab 0x2844359844109ee 0xc4c1a14af389d6) (w 0x15dc695879511b2 0x23622bbc6b305d2 0x25941a281430586 0x3243c782ef09ae)) (q (w 0x5e44f880bf16d6 0x19d468d414390a2 0x252c46c89131a56 0xba42da88dd049a) (w 0xd1418888d88b6b 0x236457248dd8696 0x2b9646e82dd153a 0x1f2427b814308c5))) (q (q (w 0x50e508844115e6 0x2fc579ca911231 0x26a4499853e96d7 0x2dac3e580c90eee) (w 0x1fec36987ed09d6 0x50c27b8a1113e2 0xee01d8cf88287 0x1bf2508c5931961)) (q (w 0x27925b5c2c9059e 0x6d43024cb182da 0xaac35a8a6f076e 0x25ac5c78bfd010a) (w 0x65c01a82a10426 0x5b407b82fd0e92 0x27945f5811102ee 0x34dc038827b0cc2)))) (q (q (q (w 0xd63e3832106be 0x1182042c0711575 0x50c2758441006a 0xd627b884f10f2) (w 0x2fc0648cb10f19 0x213c01a87e108c6 0xd622084f70f8e 0x346e2ce85c10ad1)) (q (w 0x323e3388661191d 0xa6c4db897f13a6 0x13ac23c86d3017e 0x30d45c74d7784f6) (w 0x11043e487bb0d62 0x1ac45794b8f84f6 0x1e82579cd3719ee 0x344457989611a6e))) (q (q (w 0xd42758d77171e 0x23c635788f0971f 0x1a2c03c807b0ba5 0x5b45274c35828e) (w 0x1d5a527c7bb0d62 0x263c4574cf79b42 0x34de2d08c32915f 0x1f7c4b585c904ba)) (q (w 0x35de4df87af0faa 0x5b43b989e90f15 0x211428281d893d3 0x23c42d0825d108e) (w 0x21344b585ef00e2 0x2bd422089e90f76 0x13ac4df89790bb2 0xd7c06480bf0cc2))))) (q (q (q (w 0x1a342658d0693d3 0x17d44c785c91242 0x26fc426878112d6 0x27943e24d87863a) (w 0x27a46c38c3d1b23 0x118c23080bf0192 0x26fc4bc8af51aee 0x2e3c27b86610882)) (q (w 0x12f24f4c4eb006a 0x15441658abf04f2 0x185419583cd0b7e 0x1d5c06082490c2e) (w 0x54c0b681770eea 0x27a423086d3017a 0x176428085070882 0x25ac0fb8301184e))) (q (q (w 0x13dc3ea86b115ea 0x13ac01a86610286 0x2e3c3d789e5171e 0x23ba060c6d3017e) (w 0xf541978361059e 0x2b0c1248b410606 0x2f40a981690ec2 0x140428380c90f02)) (w 0x104c11f8b0884f3 0x16644408d730a42 0x4bd836a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,4685909891720273322016),(5,1769950938648330244),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(16,515044718053547161499015979150),(26,9297726518935639744597),(29,10847153946333888954391),(36,13825794191),(38,11208491143),(57,17614137118975289423986906532432478225),(59,936835043887792261),(62,544759511306622050728527675525),(65,1139548705978130582),(66,132506252263593),(73,1144045712428351662),(75,12839352759550854438940),(82,436900846606229533),(84,7637744768020833730696),(88,896324638145159302),(90,2292174759936580771259925106393116),(92,29319919527919615060901909),(94,67),(96,5172326441861447444383376347930676),(102,19949194611137382822494212),(103,1153045214430617760),(107,139100368904339),(115,139100368904325),(116,120960574529669),(139,1148541614467629206),(140,139650863194285),(142,9224371956933029240979),(147,30830597092504843537399812),(149,1071984270167023791),(150,140204713033921),(151,1134976381772890140),(153,102265387180181),(158,66800826099900788803485832),(159,53198971810212906476675122),(160,51682885394454),(161,4649007399122781249600),(164,67793203913522074354191896891502108695),(165,127005539770518),(166,1044962118485704840),(168,423364206113587226),(189,139103321989265),(191,127556503273543),(192,127008962699433),(193,15503909011),(194,53332488675408),(199,1315079681447600132),(213,161631296610310),(220,104465349918855),(224,18777597050402363529304283675741339692),(227,1008923427472842921),(228,117110606307506),(229,90713736257556),(231,85771571437601),(238,633902075796053850299794063534),(241,77380587593332632860598448),(242,1801498680323637266),(243,32038895677780574146494492),(245,1026924081684324520),(246,9408979023552627589310),(248,3837377684775725842509),(249,792726454290939941),(250,12483674284),(255,468429893160902701),(260,1035950524204638342),(267,8744747577974843482260),(270,508963937866604583),(272,468430992873758767),(274,247613700556306142509884555268),(276,436895897461628957),(281,1842008532686258180),(285,131957436235919),(303,106115355779217),(309,117110941655190),(310,69826371108929),(312,262472305979671133941301526556),(316,20462818286446366798831128886625057734461200179221),(324,2292182188181463838263381710028846),(325,14429962406),(329,98531217857769513719308294),(340,12752044182),(344,135252682383510),(346,69825297096763),(347,1837537925454864445),(363,454899300049461268),(367,103915996954781),(370,1148549312122667180),(376,9335160511064610136211),(381,761196308493156485),(382,9408969986663605567636),(386,14905541226988472623148),(390,8523595835),(393,140200686117036),(399,815244452025311382),(414,140204712665248),(415,554003234286264358),(422,15369674899),(426,1139540463197888669),(427,108311694327940),(428,109411205955716),(429,116008275722372),(430,124804368744580),(434,1459212463857246212),(435,30225949706249592599789572),(445,1026937276964839556),(449,1468220762757849094),(450,1468229558850871302),(458,122060220784775),(461,1035945575865442438),(474,15053020595190753755202),(476,112709740839044),(478,980480551227332701892322541600),(479,113809252466820),(481,1139514621720789020),(482,120406322233476),(483,5756059760215013621788),(484,127006345101462),(490,1260136400722547109282750809155241308343107605),(501,5132068672287477190466749028606100),(510,106115020161172),(527,277330608654923736974124138512),(545,53332421550148),(546,94294077202159563629329497809289752055072775804600324),(555,981902380739747986),(563,1108007568822427798),(564,76473265944723366846775390),(565,8854932610720404930640),(574,1108003719927357575),(582,122060220711062),(585,123709488226454),(590,9408979014206442307691),(591,15089828501747421724676),(595,10738647175),(606,571988147209801471154430287976),(625,1135030266232471708),(628,810742502202318997),(631,119688342092277903713206338),(632,53332421550112),(639,69826371084375),(642,91816603738213),(654,139653010940118),(656,1071984270166769830),(666,4685981958661636603942),(678,15436906723),(698,67103315764164038528655398),(699,77078356052849585382924457),(702,125906229469331),(704,1040456870329131143),(707,572019281996062790),(722,1139543211977179296),(727,1085494518890414276),(728,9445872508951535943856),(729,16980025501),(730,77380587521253595392843936),(734,1639371844329504812),(735,32946918338680239438708780),(745,1080994217999302828),(746,76171182140357687318487176),(747,1135037413527748780),(754,88255422209552704338296836),(757,15053047628335000698926),(758,13503584177088541343790),(769,1144046262788341966),(770,1080995317645164718),(771,1144046262788145326),(772,1144045712428294318),(782,631425892784979787718278774812),(783,9408979023553701093566),(788,1643872141999194156),(789,69826370871355),(806,1071983716921057446),(823,594282856124500891624589729940),(828,140199679328406),(832,675614714923229234),(845,2251609936497483573855380341899308),(852,1153061708313116862),(853,1144046262788087982),(868,105557411659804),(869,99516540919941),(870,436895898602283028),(871,1751958533056086060),(872,1787965337157812228),(873,50583374045204),(874,1823994134176776196),(875,3984965149814021595204),(876,1126026915603955899),(878,118209648001171),(879,572010485164728352),(881,3350811),(882,3252517),(883,3285285),(886,3252519),(887,3285287),(889,3350823),(890,1769972931565568044),(891,1144053405720756252),(892,1783483730447679532),(893,14352044320389790793794),(894,1819512527466643500),(895,1842030525603495980),(897,3350833),(898,14499618272979467206722),(899,14794766178158820032578),(900,1085493418707820751),(901,1148553157863162006),(902,5534595241394928672862),(904,3252549),(905,3285317),(906,3099395315889445421062),(908,3252551),(909,3285319),(910,3318087),(912,14942340130748496445506),(913,77380661285711337707307072),(914,14610298737421724516418),(915,1135013221117378686),(916,3318109),(917,9445872500153832145056),(918,11342626837),(922,80273342496875),(923,92368775725188),(925,81919321194564),(926,33853944681723146380099628),(928,1026900988382969956),(930,954843394345042004),(931,864771401797632064),(932,138548264091780),(933,1143994578694602878),(934,1080944183911415920),(935,963850593599782998),(937,139102516387987),(941,657604719426961424),(948,1139548706582134934),(952,1139543210634780829),(956,139102516682933),(957,9408979014204630933664),(964,9076843046387410583687),(968,125359158239381),(969,135254360342735),(970,1148557008569901229),(971,83019638169685),(972,1035908187637710950),(973,1148557009375518910),(974,99515802632276),(975,1148550411231920335),(976,99517144940692),(977,35738289143837),(978,633901772789642016568768454750),(979,60480052568102),(980,92919471194260),(981,1153060607123661005),(982,118211795796103),(986,1008886589873487968),(993,1130501373072236638),(999,810728206269186100),(1006,1107991623152009366),(1011,1035946125889519784),(1018,140199880605846),(1023,54429382639636),(1025,9408979020803848446100),(1027,1139534415078260870),(1028,1148550411634450625),(1029,105563250786368),(1031,1134992872366907445),(1032,1135006623040979070),(1033,2150098844208105591415719610859524),(1034,1085493419378909320),(1035,117110136520868),(1036,1026920232789393556),(1037,11342708886),(1038,1148550411634393254),(1040,13221683332),(1046,508966138500735047),(1054,1139534413736353968),(1061,117108055801989),(1067,1010197459362776192571587182654),(1072,21103644606216427290403542375573471260),(1077,572019281391763503),(1079,53332622876701),(1081,8275537584379779551982417139482647),(1085,463924093772251215),(1086,51682885672982),(1087,69825297276990),(1088,8523332619641111781512),(1089,9408852908468268966048),(1090,106115020243101),(1091,1148536116574019782),(1092,1071984270166614182),(1093,38387564232378275183771710),(1094,1153061709118554334),(1095,1153061708313116883),(1096,102265051635861),(1097,9445872506202152935572),(1098,1153061709319864540),(1099,1148539965200285846),(1100,69824827506710),(1101,117112082432133),(1102,117110136447109),(1103,1067452075250319412),(1104,1153060609405583580),(1105,495453140528439366),(1106,1148557007965921468),(1107,120960574963893),(1108,9445881522748665929948),(1109,8117378109641878962228),(1110,106114147688544),(1111,9445881522747256193181),(1112,1148557007965921461),(1113,9408979012007419617453),(1114,508967237945262128),(1115,1153060609002840221),(1116,54432134520902),(1117,128105990357056),(1118,1062975421309026473),(1119,118209446748295),(1120,9076843046387410722982),(1121,127008023134358),(1122,572017632124526614),(1123,123709354033357),(1124,47834460618772),(1125,1153061709319864508),(1126,1148522370530853014),(1127,125909182636167),(1128,1148557008301686972),(1129,1026943867390058592),(1130,81919253839900),(1131,135802303979668),(1132,106115355779241),(1133,120960574922900),(1134,1153027620096778400),(1135,1153054010859290784),(1136,105007722922016),(1137,5132068656567198261872026636910624),(1138,92368976642100),(1139,1004356049392238624),(1140,9445872508951536042172),(1141,1143996227424780340),(1142,1080945831702069300),(1143,262470492037476332793191841836),(1144,9408979020804116955332),(1145,9408979020804116619421),(1146,103366241001619),(1147,117110606307475),(1148,9445818439365111021737),(1149,118210855846020),(1150,846776247359185044),(1151,1153060609606778941),(1152,120960709206164),(1153,140200484683926),(1154,140200686010518),(1155,8560185559446818193543),(1156,104464947265671),(1157,9408978994412616229012),(1158,1153061709319880876),(1159,7305671843998910709895),(1160,1153060607123431581),(1161,9445872497403912134830),(1162,572019281996005438),(1163,139102516822173),(1164,12617949332),(1165,127557107761288),(1166,105015844151461),(1167,9445872508950931939516),(1168,9445872508949925167261),(1169,1040440926672175236),(1170,139100368904340),(1171,104465350074518),(1172,1157564208629153856),(1173,810736450055700532),(1174,954851638131720256),(1175,963858837386477632),(1176,8892375584755768656008),(1177,88521222914112),(1178,9335178524913900683425),(1179,123706333732928),(1180,69825498669118),(1181,14161330326),(1182,9335052421375286984858),(1183,9445872513899069808828),(1184,9445872500154973159629),(1185,140199679279254),(1186,382843355748802580),(1187,1148557008301629628),(1188,127005405552775),(1189,1153060604975915181),(1190,77380144857964063808397509),(1191,5172608730274814789210903816568968),(1192,9445746390018014355616),(1193,8892375573760652378248),(1194,1148557008301465769),(1195,77380587593332631719485609),(1196,69824827367446),(1197,106115020071048),(1198,118209446723734),(1199,9445818464102981640328),(1200,139648111247486),(1201,1085473624411127944),(1202,1153060605781213341),(1203,87970997764241),(1204,10738647185),(1205,17114325164),(1206,92919471251589),(1207,1044961022799683748),(1208,45633759518740),(1209,53332153090118),(1210,69823350833184),(1211,69825498456112),(1212,9445881522749001547998),(1213,743151119899574340),(1214,1044962122311188646),(1215,139100905971886),(1216,11990861078954968186946),(1217,12148048020),(1218,572010484829143110),(1219,69825498578976),(1220,9335097462319832735940),(1221,851216067862069280),(1222,70126147096801536703266948),(1223,139100905914525),(1224,71335183677961888196108370),(1225,140204712902849),(1226,1148522370128224406),(1227,414377900465627165),(1228,436895898602479645),(1229,1139543212245418148),(1230,1153054008711315613),(1231,633901471333153050184327495884),(1232,140204578291884),(1233,508960090515308561),(1234,114905475416096),(1235,1153027620096827559),(1236,9335047902374241239068),(1237,1783483730917580844),(1238,2576168110887181895000463889670188),(1239,1044962122311188649),(1240,12617949348),(1241,1040433780048076967),(1242,106115557138606),(1243,99517749108884),(1244,1044928033289470001),(1245,66497856775238581375606917),(1246,9335097462319832473764),(1247,1157565308946219104),(1248,436900846605959197),(1249,633901773564567414845756317716),(1250,74356280566222827522080855),(1251,122602056810528),(1252,121509256011858),(1253,127006479278144),(1254,1126004373065261210),(1255,34156250018197383458308128),(1256,9445881522749001547966),(1257,139652338819167),(1258,8560320698775009263749),(1259,62870525954606529082695816),(1260,53332153073696),(1261,135252682129459),(1262,1144031964371361887),(1263,71335072983970160288530573),(1264,1126035161941188755),(1265,436896998315434013),(1266,11342708884),(1267,1108007568553975958),(1268,77073670084394575937069141),(1269,53332622934081),(1270,69825498677280),(1271,127008626761824),(1272,1157564200911634496),(1273,69827176415297),(1274,69827176357953),(1275,486445941139071012),(1276,468429892288651341),(1277,74357129206533206764601396),(1278,495453140528291910),(1279,42540427911503349861769561325069213852),(1280,1035943924047462534),(1281,572024230469492830),(1282,2292184663457042605729569818902594),(1283,9076811512392852299974),(1284,127008694296791),(1285,1108003719121903763),(1286,135254360244371),(1287,14430027923),(1288,1040457421158686884),(1289,1148555359034204353),(1290,869298643810984093),(1291,135253286338695),(1292,314470321470415540720478142508),(1293,1148541615004549255),(1294,1153045214564843613),(1295,1085494515534733448),(1296,45339404217507255688142942),(1297,9445872513899875238061),(1298,752161617890566242),(1299,108307734503444),(1300,99517749002373),(1301,1153027619291398301),(1302,554003234286264390),(1303,1153045214430601376),(1304,1153060607928934560),(1305,9445818456958974943392),(1306,10738704517),(1307,9076870067985174544455),(1308,139654889398357),(1309,10738647173),(1310,9445602264932722991264),(1311,5192923328738667914020240177209492),(1312,1153054008711544992),(1313,127006345150639),(1314,1153027620096704657),(1315,140200686010534),(1316,103366240837765),(1317,9076843046387409870919),(1318,9445872513900143747260),(1319,9408979010354662318176),(1320,9076843046387410083975),(1321,9445872482560035258516),(1322,117112082825397),(1323,69824827531286),(1324,124807187701924),(1325,9408884439714383601799),(1326,9445809432165856174240),(1327,118211795779765),(1328,1468229559052197894),(1329,9445800442560800989344),(1330,1157565308946088000),(1331,127005539614855),(1332,9372053980518049562772),(1333,1134988478414356532),(1334,9445881521099733713007),(1335,135255970693295),(1336,1153061709319389359),(1337,135252078354582),(1338,1153061709118423233),(1339,495453140528439334),(1340,1044962121102721159),(1341,1148541614467727510),(1342,2150170653798582344836374688079878),(1343,77380587633869427754893516),(1344,4685981960860727042096),(1345,9408965512753543241791),(1346,1153027619224289430),(1347,140199880654998),(1348,66497856797758229383905413),(1349,9076883578782177681577),(1350,5131994380165357688429141639807056),(1351,140200686035094),(1352,1153061709319479477),(1353,1148550411634352305),(1354,8117526753722108256404),(1355,117110136438931),(1356,1085494518890414216),(1357,1139534415078768788),(1358,139101174472878),(1359,1135011022027219100),(1360,77380587588826834210037908),(1361,9076870068535266418886),(1362,959382179284066437),(1363,7674728314962767921174),(1364,77380661402831873436532908),(1365,262473514794756239832709087236),(1366,77380587570812985120686244),(1367,8855301951524280041616),(1368,8560316187477793742984),(1369,69823350931488),(1370,292763116058705949),(1371,382851052867067933),(1372,1085481872694517896),(1373,1085491218543353992),(1374,571992890360987677),(1375,14942340133497879494722),(1376,8855473082259450224692),(1377,508942496181780497),(1378,127553483374724),(1379,631424986976139899957829845014),(1380,99517144924293),(1381,1080989266974941236),(1382,1144046262049292393),(1383,138554573095017),(1384,131956831232101),(1385,950352440175247492),(1386,59380540940324),(1387,959382732328190084),(1388,990909028157669508),(1389,5192923331761425261497770068058322),(1390,77078356133923176916361426),(1391,1148550411634155656),(1392,11275526276),(1393,98966181019700),(1394,1153060605781156000),(1395,1139514621721640988),(1396,103366241173637),(1397,77380587534764394274947232),(1398,1747442840008957956),(1399,1080994217999302821),(1400,1080994217999442085),(1401,5172640913693115637998585870213205),(1402,9445881522749001416894),(1403,77380587534779238151790760),(1404,123314603042287727034376258),(1405,4169459613798752714829),(1406,1130538760830238870),(1407,1144034165945630846),(1408,572010485097168925),(1409,572010485097603104),(1410,9445881522747390746814),(1411,1080994217999442092),(1413,1153060607593251003),(1414,122604070322238),(1415,936862535100989575),(1416,140202162667727),(1417,139102516822221),(1418,14430027942),(1419,981897982156210240),(1420,121502545199136),(1421,1008889339457863776),(1422,9482765963555997745204),(1423,1067415241476603984),(1424,508960089911697440),(1425,118208238633095),(1426,138548599734404),(1427,120960574963733),(1428,69827176046639),(1429,1310855),(1430,69825296998447),(1431,1148557009039663292),(1432,33853944744784538091667500),(1433,127008492937429),(1434,8523702366),(1435,9408979023553701462238),(1436,58830852235300),(1437,9408979020803647135934),(1438,1139542110049312935),(1439,1459212464192790532),(1440,4362461201),(1441,3837386691975785865248),(1442,139101174407316),(1443,77380661380308928101482672),(1444,486445941273698372),(1445,139101174407332),(1446,16912670852),(1447,69825297129531),(1448,1157565308946219072),(1449,141295700803648),(1450,1130533264413204676),(1451,1108016365720871127),(1452,1148550411634622679),(1453,105016044560416),(1454,1148557009375445173),(1455,108312969494662),(1456,1026940575633997924),(1457,127008023158934),(1458,118210252152982),(1459,1148550411634532521),(1460,9076838520244573225095),(1461,14905446628856040955950),(1462,968382782878433412),(1463,633902378470248625024578281678),(1464,58830852235332),(1465,69826370846779),(1466,14430134462),(1467,77380661434359820882550991),(1468,9445881522748665594029),(1469,9408979020801700782261),(1470,1148557009375428796),(1471,1107989973884387367),(1472,981902929958592644),(1473,12064648055249806393410),(1474,9076883579334148505775),(1475,1148557009375109293),(1476,981902380337037398),(1477,1148550411634589911),(1478,14430126215),(1479,6678288860468883415125),(1480,50583642480708),(1481,869299194304921649),(1482,77380587633869978248642737),(1483,1044962121573073032),(1484,1085494518219407496),(1485,9445872508951535780027),(1486,8117526758670581694612),(1487,981897982156251301),(1488,132504104681649),(1489,76473302878739515617616004),(1490,1080983771162443888),(1491,1044949476517675141),(1492,1044949476047986823),(1493,8560316187477793636484),(1494,1144031959606591520),(1495,127557309087877),(1496,8560316187478465282246),(1497,1080995317645164735),(1498,1139516820744937641),(1499,112713230590085),(1500,1076452127142633573),(1501,14899929223),(1502,139104395731104),(1503,9445881522748665798861),(1504,3837386693622905561120),(1505,1468220762757849127),(1506,968389931717247108),(1507,468430992672694351),(1508,2251609936497372893390938420232236),(1509,53331683303456),(1510,1107989973884592297),(1511,140202431144134),(1512,105007723020320),(1513,1153045214564835488),(1514,92368775749764),(1515,815243902269440132),(1516,12148015237),(1517,9445872513898734149806),(1518,9335178533710866424028),(1519,9335178533710396661980),(1520,1139534415078654100),(1521,9445872513900143747292),(1522,123709689569415),(1523,14429716628),(1524,77380144830940816776732848),(1525,135251876806791),(1526,135254830145746),(1527,131956697530473),(1528,9408979023553499766974),(1529,8412674663849934520452),(1530,123314344747336099095494722),(1531,4169450606599229276177),(1532,116008275746948),(1533,815249950120132740),(1534,9408965512754617893036),(1535,454892702778163205),(1536,10738630791),(1537,1044943978355556433),(1538,122060220211335),(1539,131952670482535),(1540,131956831748201),(1541,1139516821281767452),(1542,98417566072964),(1543,7121298993149721706653),(1544,92369514045574),(1545,53332153073729),(1546,1062977070912282788),(1547,1108003720128938134),(1548,869287097865052176),(1549,9076834016644946051240),(1550,1148557007496159389),(1551,33853944744784538091667493),(1552,18611402981157677417001080959583944770),(1553,71939646596761015184359593),(1554,125908847091925),(1555,9408979023553500029150),(1556,139649251811423),(1557,125908847075538),(1558,77078356160951919358492861),(1559,8486358055153648713862),(1560,9224480048822248685746),(1561,9445818463007429894320),(1562,42041906563379013144303608042341171345),(1563,1144006672517021758),(1564,1153060606586691772),(1565,508966138433806372),(1566,1153054010859307168),(1567,120960574963845),(1568,887312492832915590),(1569,1085495068646211720),(1570,4685909891720541642781),(1571,62128917299217),(1572,53332622934045),(1573,53332488675357),(1574,1153054010859307228),(1575,1148557008368713906),(1576,125906229469332),(1577,1013431976714305681),(1578,13221675141),(1579,9076870068535266394319),(1580,1148545463832297679),(1581,9445881521099398504670),(1582,123155436830816),(1583,9445881516150522241214),(1584,981901280825409620),(1585,382841706011574301),(1586,9445872508950931742893),(1587,981890832444645522),(1588,1040449725517054102),(1589,1144037465621381325),(1590,954849442665644116),(1591,9445872506202152771741),(1592,11342626964),(1593,125908377288852),(1594,1144046262788145329),(1595,1031427681311695017),(1596,9335178530960543547549),(1597,9408979018054733668509),(1598,9445746397715132317841),(1599,1108003719927685270),(1600,117112082899092),(1601,106113677393948),(1602,1153027618216861745),(1603,1108007568553951367),(1604,1080994217999245484),(1605,15089914069593136472110),(1606,981897982156111924),(1607,9408979010355333554348),(1608,292763116192899092),(1609,139102651064525),(1610,139102651064477),(1611,1085495067438252168),(1612,87970997764231),(1613,127554691563655),(1614,1080994217999343788),(1615,1139534415682830529),(1616,1144032512986611838),(1617,125908847075476),(1618,125908847075509),(1619,118209647952019),(1620,9445881507354093740240),(1621,127557309087889),(1622,77380144857966262831538351),(1623,127006345150630),(1624,123706400809108),(1625,631425893006340754539971584148),(1626,1139534415481462938),(1627,47834460635158),(1628,9335137994716412084412),(1629,9408852908469007302810),(1630,633902378027517763353822347440),(1631,954862087519248519),(1632,114362498449541),(1633,1108007568822427783),(1634,8818588628804915822788),(1635,9335097462319832506541),(1636,9408839397120100843670),(1637,123708011348104),(1638,9445881516150992003248),(1639,9445818463007429746864),(1640,77380144848956864486310063),(1641,436884902144081949),(1642,1004416529646256264),(1643,968387732627292295),(1644,1148557009375502556),(1645,69823350874141),(1646,53332488675360),(1647,8560329674634894049415),(1648,69825498456124),(1649,120960709206197),(1650,140200685912214),(1651,436899746758762513),(1652,1139534415078768836),(1653,1148557009039925468),(1654,1148557009039925461),(1655,9408911461862038323398),(1656,9408924972660920205478),(1657,71335183677961894102401192),(1658,584377824689863841435209760933),(1659,54406975053911631593898016),(1660,10847153946333888954374),(1661,127008962560169),(1662,1008928926910300366),(1663,9408979012007554154677),(1664,138548599636100),(1665,99517749108869),(1666,14899929286),(1667,1008926177124515936),(1668,153825244228829027910474014717492913881124),(1669,125906229543045),(1670,6973648475517619568776),(1671,135254360342726),(1672,12148088965),(1673,1035947774888738918),(1674,1040445876421034153),(1675,140202833797318),(1676,116010624778388),(1677,9335137994714465509540),(1678,9335097462319832539309),(1679,125908511531156),(1680,1035951066376331360),(1681,76473781971626089083576337),(1682,508960090515283985),(1683,1004372544080191591),(1684,117110136447136),(1685,1031430430090764457),(1686,92919471177863),(1687,8560081978854747472005),(1688,135252682432678),(1689,30830486412040401280090116),(1690,1153027620231053457),(1691,9445818463006959730857),(1692,139105066983581),(1693,468430992873914404),(1694,77380587633869427217891501),(1695,127555161366694),(1696,53332622811168),(1697,1044931881915711623),(1698,127555161366663),(1699,1080990362929848399),(1700,21103746035597721608254844369900052517),(1701,83019436843090),(1702,12876304794493026664514),(1703,2150165702038314504837535380291612),(1704,152464114477142015958780054190553332850734),(1705,132506252247209),(1706,51682885648391),(1707,9076870068535265902742),(1708,1108016365720871081),(1709,9445881489759759835296),(1710,8892402627796626940069),(1711,3910970977696532979718),(1712,9445872508952140120269),(1713,262470492037476332790507159556),(1714,77378373754336014173970577),(1715,1108007568553951379),(1716,14899929235),(1717,77380587593332633129197744),(1718,633901773380077451713015414940),(1719,995408230879887496),(1720,959382183109771397),(1721,1044931881915957381),(1722,1153060608667254963),(1724,864795044384989340),(1725,8560329705974398263431),(1726,9408979020801700700329),(1727,981897982156013702),(1728,108312633868421),(1729,14765695109),(1730,990909029970133125),(1732,77380661164110853260517536),(1733,589329282504707858800415850583),(1734,1148557006153785504),(1735,130857387729065),(1736,131952133963888),(1738,262474119257666047147430658054),(1739,135254360080550),(1742,10738622600),(1744,508960090381090833),(1745,436895898468089885),(1746,436895898468065297),(1748,1013427027099844741),(1751,117108726890629),(1756,959376132037197956),(1757,720662262109503621),(1758,9408979019154983493822),(1759,121502545084448),(1760,106112939597960),(1763,69823350833181),(1764,118211795378312),(1766,14429716616),(1767,7342511288951002693766),(1768,1026937825176912004),(1769,69823350931504),(1773,1108007568553590934),(1775,121501739794500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720462,get4 s2720462 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720462 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf542cf819b1371 0xe0453e8361108a 0x1ed41be84bd108e 0x42c07880f70906) (w 0x140403882791a5a 0x2fc05e84410f76 0x2b0c3a8427986be 0xf560a9816d02ee)) (q (w 0x279425eca4f0ee5 0x1ac457a830107aa 0x118406080c904f2 0x13dc4f486d3017e) (w 0x50c27584410cc2 0x32c44284035806a 0x2fc064878f13a6 0xd43e487e308c6))) (q (q (w 0xd62208479171e 0xaaa060cc8f12fd 0x174c4b583b90366 0x26c434581910332) (w 0xbd406b80e716fa 0x35e338866104f6 0x1cda073c9e50f8d 0x16840ec414380ce)) (q (w 0x167c0eb427984d2 0x1ac429f45018332 0x65c62e8a868aa3 0xbcc06049b98322) (w 0x1eec4dc884f1362 0x30613d84f709d6 0x27a65ec8ae1021d 0x2f32527c0f1196d)))) (q (q (q (w 0xb7c47e4a7d92d6 0xa8247ec31d12d6 0x41c4b581911a1a 0x198413d89430556) (w 0x250e0d989429613 0x33fc3e34b8f81f6 0x2b1c2ec87a6979b 0x6a433080f1054e)) (q (w 0x2c240da886518e2 0x5e40b682fd0882 0x250c3a442fd94d6 0xbf406980e1020a) (w 0x30467f8bcd04f6 0xbf62758035095a 0x34c0708b8f0e91 0x2f3467f82fd01ce))) (q (q (w 0x12b4275827b0182 0xbac6c440c1806a 0x22ba073cd5b05b6 0x16c08942db8d62) (w 0xbf618e8bda85d7 0x1ac4457c6710d4e 0x1f82535c6611287 0x198427b87d51286)) (q (w 0xd425684eb0182 0x2b1e18188ee8183 0x1ed2484c0fb1211 0x7d2584c0d101b6) (w 0x7545c7c25104ba 0xb242224bcd8b42 0x15243688277051e 0xcf2222c46506c6))))) (q (q (q (q (w 0x262647c7ed1266 0x3d404484830072 0x29dc62d88468073 0x213430e89bf0bda) (w 0x92405a40998ce2 0x1d0c37581ab0132 0x2d0401c80050016 0x12b40a981690ec2)) (q (w 0x1e0464783cf07b2 0x110423280c30196 0x213c283827107a6 0x2f427b849909d6) (w 0x348201cc0c1006a 0x18744df81f118b6 0x51a04cc671109a 0x1d845fe807905ee))) (q (q (w 0x2d430982490bb2 0x119405f80390132 0x198433884ad0882 0x9c41e983cf07ae) (w 0x2f424c84eb0a0e 0x213c3c08c8f006a 0xc1c477403989ee 0xcbc194827503f2)) (q (w 0xb440648c63052a 0x264c3f6807982ae 0x13ac28380390976 0x2f406080350932) (w 0xb6a01cc4f7109e 0x2663588af5063a 0x2d60bc816d0eed 0xd2454f82591341)))) (q (q (q (w 0x1ae418b88dd14ea 0x19844a1878c85b7 0x12b4275816d07af 0x198404c87c687b3) (w 0xf4c23280bf13ca 0x13ac220850704e2 0x2f42928499095a 0xf5c01a803907b2)) (q (w 0xe401a84ad09d6 0x13ac53587f88133 0xe40bc8035095a 0xf66283807887af) (w 0xf641eb461d817a 0x12ec06080bd0932 0x1ec21ebc0350132 0x1fe21ecc7c71326))) (q (q (w 0xf64330894305b6 0xe414384ad09d6 0xd404c80c10252 0x26425d861d07ae) (w 0xe606080350932 0x44a04cc1991361 0x3064b6807112c2 0x21444f8817915c9)) (q (w 0x24216dc7fb09ee 0xea40298421046e 0x1524280885c8123 0x2424048837d19f2) (w 0x34c3a580370366 0x11941af807118e2 0x52c43388510882 0xde3e4827b12c2)))))) (q (q (q (q (q (w 0x1f2468889610e5a 0x214455f86f102ee 0x21e437b84bb09ee 0xf5e01c881f006a) (w 0x1bb44288c53006d 0x12b427587250e5a 0x12ec27b881f0932 0x34444b080350dee)) (q (w 0xf5c01c87c910f2 0x12ec03c43d78a0e 0x5b43c7850700f3 0x13dc428881f0932) (w 0x21e416d83d70fc6 0x140601a80390f92 0x1f2428080c10f1d 0x207c24c80790072))) (q (q (w 0x21e416d83d70fc6 0x141c01a80390f92 0xe6078887c806b 0x2a3a03cc259181d) (w 0x1ebc3d8887d01e2 0x99c61683428183 0x1b4a16dc661062e 0x5ac1e340b98172)) (q (w 0x1c9c3f043c78d92 0x21f407883c71b1a 0x30405c84b70d92 0x1e3416d878a8183) (w 0xf1e2d083aa85b7 0x104c1af837d00e2 0x101c20486a287af 0x10c0a144998736)))) (q (q (q (w 0x2fc3b9816b0216 0xaa414184631332 0x1ec433083170e16 0x54c3d441438882) (w 0x140636980bf0a5a 0x2bd44e8840d0a35 0x18764b589948a0f 0x50a351c4cb162d)) (q (w 0x50e43e80f10a02 0x1dcc364c16b0679 0x1e2375c7b10f8e 0x1e3418b861d02d6) (w 0xb6c20d875080f3 0x54c0b581750a62 0x3c403c86b31b1a 0x225203cc6eb10fa))) (q (q (w 0x2d443fb82db8b92 0x14c420d87588e17 0x742393c15302d2 0x6cc34582110416) (w 0x42c06d80d10e8e 0x1c2c393807105ee 0x19c443e80f10c3a 0x250e2d083ac8e17)) (q (w 0x1e43fc870b0eed 0x50c25684b70dd6 0x140203cc0350182 0x1912060c87d01e2) (w 0x50e1198553056e 0x25fa15bc5d91145 0x35843438637045e 0x18ca280c5c7085a))))) (q (q (q (q (w 0xb844bf8b8f0bee 0x171c342868707ba 0x2ffc0a145538ce2 0x50e2328291051e) (w 0x198406e88fd0561 0x1c2e3e3878d0fc2 0x1dcc47ec5b30f5d 0x1abc2d08956932b)) (q (w 0x1d5c209841b0fbe 0x2a3e0a981690a62 0x1f5a16dc6af05b5 0xef436885cf06c6) (w 0x11940af80f30d16 0xbdc54787a9017e 0x3c405e80d70c3a 0x19c4220847f007a))) (q (q (w 0xbcc0c889b081af 0x265406b8775150e 0x6206bc0f10e16 0x1c2e0088017002a) (w 0x12dc25680d710f9 0x35e01a807913d6 0x6545988ad510b5 0x21940ed887b030e)) (q (w 0x21d456f85a104ba 0x5a44eb499583ee 0x304c209841b0eda 0x1c405e861d132a) (w 0x12bc07887c70f1a 0x110443e84b5096e 0x265601a807913d6 0x7d453b828116fd)))) (q (q (q (w 0x1e6c2ec85f70f7e 0xb6c3de896b121a 0x22a633086af1152 0x15c2547c1671345) (w 0x23bc08d81510bbe 0x1ffc14a8275059e 0x14232801f0522 0x2be43688d950dc6)) (q (w 0x304c07983bd07e2 0x2f445487c502be 0x110423f803d01e2 0x12d425784ad10fa) (w 0x1e406b89eb096e 0xef20a8c995006a 0x2ac06586d102be 0x110423f803d017a))) (q (q (w 0x167c22288588dc7 0x104c1f883ab1b2a 0x11fc1be8531077a 0x57c220846506be) (w 0x2f4038861d05b6 0x11fc01e80f10dc6 0x12d425784ad0882 0x1e44f580d710fa)) (q (w 0x1ffe0a88995006a 0x1d8c0b489d70c39 0xdf403883ab0b3e 0x1114209846506be) (w 0x14c41f883bd1b2a 0x57c22080bd08fe 0x12d425780f10dc6 0x110423f887d007a))))))) (q (q (q (q (q (q (w 0x2a3c0a889eb01ae 0x1ffe01a80790ffe 0x17240ed820d0d19 0x265635785a104ba) (w 0x36542cf84450f05 0xef420983f10756 0x11941af815f0a62 0x12d4257837d0dc6)) (q (w 0xf425b87ff00e2 0x35c220847f10fa 0x2f401a807913d6 0x1cb4369407982a2) (w 0x54643e80d781e2 0x1d6a1dec0390c39 0x1ac03287630afa 0x8fc47046e380b6))) (q (q (w 0x26e417982988fff 0x3c4470c27b150e 0x275e3dd884f10fa 0x134c06980150e6d) (w 0x26dc68185150a1e 0x9ec5438af31166 0x3c463848b38f8e 0x3c406b88b2950f)) (q (w 0xd403c89d710fa 0x35c0a887ae81af 0x2bc58d40d7806a 0x26e44708d11053a) (w 0x2f6c158415184f6 0x19c435880f114e6 0x22ce3e3887d0cc2 0x10d4470c5a10c69)))) (q (q (q (w 0x2a3e0d987489373 0x3c42568c711165 0x1e406b89d710fa 0x2a3c4084abf806a) (w 0x2a3e1be847e9023 0x20443588a9111a1 0x3c455f80d301c2 0x275c25688b310fa)) (q (w 0x204601a807901ae 0xeb41d4859f1939 0x1c44ca48b380e2 0x1084302888c93af) (w 0xeb41d485990a6e 0x2fc089846506be 0x11fc1be807118e2 0x1ebc30e81e90882))) (q (q (w 0x19c43d7861d13ae 0x3c43ea87e10d62 0x35c256881110fa 0x89206bc03500f2) (w 0x168421e4811803e 0xd0a446c3ad0752 0x96442786b305da 0x1eec3f683170c3a)) (q (w 0x168466649d78072 0x97449084cb1a0e 0x2b0c42689bf05b6 0x54c0b482f70ec2) (w 0x1ea43c086d11356 0x2fc05580c90196 0x3c430e81f7100a 0x7c14842db8f76))))) (q (q (q (q (w 0x26ac48186d104e6 0x50c4084abf8602 0x50e23284630522 0xa462e782f70d15) (w 0x111425988450f02 0x15c42ef86f911de 0xabc42381a906fe 0x9cc32082750296)) (q (w 0x1c44ca884d0286 0x7dc3308671100a 0xf4c25680f10c3a 0xb6c231846501e6) (w 0x110423f803d109e 0x1e44eb887d0f76 0xa320a1c03501ae 0x52a16dc2cf0312))) (q (q (w 0x1f440545df8506 0x85c30e480581ee 0x143c58b8805112a 0x26a43bb8a6b0a2a) (w 0x1bac097833d14ca 0x2fc0648805816a 0x26560a180d700f2 0x2c5c44a85d10c39)) (q (w 0x36c28a850f1016 0x29944d4877714d6 0x2014375812f067a 0x5e419e40b5816a) (w 0x25e2097c7b10f8e 0x166421085370c0a 0x119229bc3ad0752 0x198455d853706be)))) (q (q (q (w 0x14de038861d03d2 0x272c56f8599129d 0x31c465f85370932 0x110423c845900e2) (w 0x19c40bc866102ee 0x5e43fc8a650072 0x3c440d4537825e 0x14dc402c87d0dd7)) (q (w 0x265405a8129025e 0x35c1438079006a 0x9144d540b58286 0x4be0ad832f0652) (w 0x1dcc3aa816d12cd 0x5b40bb87508a6f 0x18541248536929f 0x85c3e2890d0bb2))) (q (q (w 0x5b444a88a90b6e 0x1f1c3b986b109ae 0x2d045b5812e842f 0x3c46388216825f) (w 0x18ba10bc0c9017e 0x26562cb85ef04ba 0x2d401a821710f9 0x26a10bc0d70286)) (q (w 0xfc41fd86fd0482 0x1b6c39282d700aa 0x2c36a86d1044a 0x12cc13a8295003e) (w 0x1d540798c6305a2 0xf4c01e80bd0ee6 0x2e220846508c6 0x2afc1ea8d530f15)))))) (q (q (q (q (q (w 0x2f4079861d03ee 0x1104232835f01e2 0x26ac194405582da 0x7c368822505ae) (w 0x318c1688277052a 0x5b40bb800b00aa 0x119401e80bd02a6 0x546bf401f8882)) (q (w 0x12f428a8a3100ab 0x20b413884970d62 0x22a444a87c50b6e 0xf4c25680f1017a) (w 0x1ac410b846508c6 0x21f4220847f0f8e 0x1e60a18079006a 0x2c03684370751))) (q (q (w 0xdf403c812902ae 0x85c00f846506be 0xd443e844108fe 0x1bac06b8143016a) (w 0xd443e847f003e 0x2d422082170286 0xc440fa400b81ae 0x1bdc25b80b8803f)) (q (w 0x12dc3c740798fc6 0x214403c88788137 0x201203cc00b006a 0xd403c80b582f2) (w 0x1e600587fb0f92 0x11040b589990f1d 0xd8c6b140b98ff6 0x167c433885d10f6)))) (q (q (q (w 0xcdc0798d451292 0x23743a5803d1212 0x36c068846508fe 0x12dc25a878f05de) (w 0x207c22086d3095e 0x2e43d480bf10f2 0x1e4428887d01e2 0x2c3fd87c9006a)) (q (w 0x23745428a9c80f3 0x1fec05a80788173 0x1e600587c9006a 0x1e8205ac27b0295) (w 0x1f246888961017e 0x50e36980d78016 0x85e25b86f710f1 0xdfc39086f1006d))) (q (q (w 0x35c40f844108fe 0x3840bb80b510ce 0x1e3c25d84b318e2 0x1f2401c881b02da) (w 0x2c01a821710a2 0x1cb43e440378286 0xd4005887d01e2 0x167c6018c1281af)) (q (w 0x1c94222885d0287 0xf41be881f06fe 0x12bc23283d306be 0x26ba10bc44108c6) (w 0x1664112c14b0cae 0x1c406b82168483 0x11fc1be824110ce 0x1f8c43e80f10882))))) (q (q (q (q (w 0x1f2401a8079006e 0x92455a40d78016 0x21dc3c7876f042f 0x2140a9816d02ee) (w 0x1f2406b88511036 0x11fc1be887d01e2 0x110403c80370fc6 0x1eba005c00b006a)) (q (w 0x2fea01ac0bf07fa 0x42c442806700ba 0x1dcc07880dd02d6 0x118c27a84b710fa) (w 0x327c3e340378882 0x1e62208463095a 0x13ac43e80f117ad 0x1eec0bc8bd900f2))) (q (q (w 0xd63d78035006e 0x1ec201bc5090015 0x156a01ac00b006a 0x26ba03cc1870b6e) (w 0x16d206bc7990b32 0x2d1442742778d7e 0x168466289b887f7 0x2d143c643fd84ce)) (q (w 0x167c46c81da888b 0x111225ec1991a56 0xfec0b580c1096e 0x6cc4b143fb82f2) (w 0x1d4400c89a30f16 0x5d40a980c1096e 0xc5400f444582d6 0x16d65da8909003f)))) (q (q (q (w 0x42422287b5109e 0x5e41fd80d301c2 0x621fdc037006a 0x1e3406980e10b6a) (w 0x12dc078831f0f52 0x1f7218fc0c110fa 0x2d1413d8d2d1a02 0xa840cb819111ae)) (q (w 0xc5451c8926888b 0x1a3c22282e9136a 0x111601a83fb0016 0x213c18f85b50f69) (w 0xbac3a4431f863e 0xc7c13b887d01e2 0x6bc02d81d085d7 0x34c07082ea863f))) (q (q (w 0xdc01a83fb088a 0x30625b80c085d7 0x2421fdca8710f9 0x24240d9835f06fa) (w 0x5dc220846508fe 0x1ddc3a380c10fda 0x34c0708109020a 0xd41fd80bf01ba)) (q (w 0xd440282eb006e 0x3043ba4091806e 0xbae3e5892b02d6 0xdc17580390f51) (w 0x69a222c091006a 0x16d60e881d90b3a 0x1f5c44f859d0c5d 0x24543ec46db8fbe)))))))) (q (q (q (q (q (q (q (w 0x242412087df0602 0x1f3c4c2837d177a 0x1dd407880db01a2 0x11043ea80c110fa) (w 0x2c01a82eb0f96 0x24401b84450fc2 0x295c07880b88183 0xbac3f080c10d7e)) (q (w 0xd401b80910f96 0x54c55940358016 0xa6c16389e90123 0xb4c50c40b984f6) (w 0x1a6419483f91b2a 0x12cc1e9830b02ae 0x37436984650ee6 0x11fc01e80b9017e))) (q (q (w 0x1ecc01b8b4f10fa 0x2e600580350882 0x742060c35d01ad 0x75a06bc97f045a) (w 0x2e2175c1b70b26 0xdc43e80f118e2 0x7fe0ff832a888b 0x35121fdc03707f5)) (q (w 0x1bae42287b50b3e 0x44c0bb80850ed5 0x91437586e306fa 0x2864169832b047e) (w 0x8cc6ca8363122a 0x218442b83f902ae 0xc2c079866b0d32 0xd440788b4f13ea)))) (q (q (q (w 0x21f4220847f007a 0xf1a195c3d30016 0x2f6c3c5868b0c4a 0xc0411b891512fe) (w 0x242448787850f86 0x64038824104f6 0xd7c1958c450f1a 0x3843698465095a)) (q (w 0x111405f80dd01a6 0xdf443e80f10172 0xd4220803708fe 0x15240f840b98016) (w 0x33ec3558d5883e3 0x31c43d7432b8cca 0x11941e3c0bf01e2 0x2e401b844110fa))) (q (q (w 0xf1e1e3887c888b 0x288427f84131409 0x2143ef8ac10752 0x9043ec80710f9a) (w 0xf41b1849e8c4b 0xf4c31287d517ea 0x9043ec837f06be 0x1f3443e80f106fa)) (q (w 0x110423f83c70da6 0x2e401b84450f5e 0x50c3eb43638016 0xf4c31287d506c6) (w 0x1f641bf83c70da6 0xdf407880710482 0x110423f835f10fa 0x2e43d7800b006a))))) (q (q (q (q (w 0x150201ac037088a 0x267205cc6bb084e 0xc0448441438d82 0xf1e2f1861486c7) (w 0x21f4078872d08c9 0x892222c0370882 0x2143fb42258b2e 0xf41198872893f)) (q (w 0x119423f80c30196 0x2c22080bd10fa 0x2182312c037006a 0xd3c371ccdb0616) (w 0x110423f852507a6 0x1fc451088ba8dd7 0x21412083ad0fee 0x1bac40d817900e2))) (q (q (w 0x21f4078847f06fa 0xdc01a800b0882 0x2d52375c44506be 0x1bc65f1859d0b82) (w 0x90237bcd530fed 0x14c4423476b9246 0xc1450c86988f43 0x20141678ce0900b)) (q (w 0xf4c1a782710e42 0x215e33589f4900b 0x1e82402c37f1009 0xa3c1548325036a) (w 0x1a4c34c863d0602 0x20146ca83f107f2 0xd3c5a78cdb10ae 0xf407883d308be)))) (q (q (q (w 0x1e140b58bbc864b 0x9043f8886510c6 0x10e40ae875888bf 0xf5c2d085310756) (w 0xdf41af87ed0fee 0x3443a447a180e2 0x1ea45de802f0f1a 0xeac209853102a6)) (q (w 0x99c2d081db1a8a 0x7dc50c486180e2 0xc54186869903ea 0x1d3448483010622) (w 0x5ac3d480db01a2 0x9c613888610f16 0x213c6418bbd1099 0xdfc3d08271095e))) (q (q (w 0xf4c1a7835f08be 0x6c0d3427186fa 0x2a74119895f11d2 0x108c0d683b50126) (w 0x211c1d581d906fe 0x8942d0807103b6 0x213449480f304ce 0x2664259884f0fda)) (q (w 0xa1c347844104e2 0xf4c1a7835f095a 0x8ce01e837d01e2 0x34434c83630f31) (w 0x36543d483f901b6 0x211c3c284af02d6 0x9c61be82410fe2 0x9c44cc8241108d)))))) (q (q (q (q (q (w 0xf419282330e1a 0x21f4078847f06fa 0xdc01a800b0882 0x1bac22283d3069e) (w 0x9c61f88c128467 0xd3c5a788051b2a 0xf425b84af07a6 0x185c6428698864b)) (q (w 0x1fc21b1c3f107f2 0xfea222c7f7044a 0x8cc2208463017e 0x1b4436a812e8467) (w 0x2fc06180cb0a6e 0x3c43d98465156e 0x30c1e986e28187 0xf43d980350016))) (q (q (w 0xdc43e844108fe 0x3652061c2330a4a 0x16943e2870d06c6 0xf4c25987c70d7e) (w 0x2fc06884650ee6 0x2cac0878a3b0e6e 0x12b406187b102f2 0xf407887b30016)) (q (w 0x8cc43e844108fe 0x5b408740c3806e 0x118c05f80c90ee6 0x110407880350186) (w 0x30e01b823310fa 0x1a6430b83011725 0x36541f883f90197 0xbbc5de87c50e1a)))) (q (q (q (w 0x1f1c19287b102d6 0x2c25a84af0c4a 0x11fc01e80f10f66 0x26643b9803710fa) (w 0xd422080c30f76 0x140a4412f8466 0x1184231852d0a52 0x2c06187bb025e)) (q (w 0x11fc01e87b3006a 0xdc119887d0882 0x215467d885e8017 0x120c59c837d0702) (w 0x16b42848692806b 0x217a01bc00b0b52 0x16a40d481b50ae2 0x15c41c240c38b56))) (q (q (w 0x4be377871b0356 0x1b4c2568cff10d9 0x212409781e5015a 0xabc078848309ee) (w 0x16b422086450186 0x16ac2d481e10766 0xdc43886610f82 0x13ac00587db04f6)) (q (w 0x63c0788034815b 0x79406186e7055e 0x110405680070002 0x21c433087c103be) (w 0x2c3ed827b006e 0x3c406182ae806b 0x2b600587c110fa 0x1f6c330827b006a))))) (q (q (q (q (w 0xd6005803710e2 0x13dc3c38cb11091 0xd43e080bf0192 0x1ac429d40358016) (w 0x184c284841310e2 0x16a42d38d5310d2 0xd7c27b884909d6 0xd43698465095a)) (q (w 0x2c22087c110da 0x2b43308870806b 0x9cc2d480350d26 0x16ac22085ad0c8a) (w 0x2854515400b8016 0xde0b5803591ba 0x1aaa056c6ab0af5 0x52c32682a90472))) (q (q (w 0x29a2097c1b50482 0x52613d89b70fba 0xeaa06bc29701ad 0x6544de418f8736) (w 0x786037827883bf 0x7962d0825103b5 0x762119c4f713d5 0x15120d7c251035e)) (q (w 0x18ca120c6bb0876 0x1a0c12883258bf2 0x176c516436392fe 0x17042ce8562870b) (w 0xfee2e781f48767 0x241a21dc9bd03e9 0x117e03880850b42 0x9da241c59919bd)))) (q (q (q (w 0xeec291453782f2 0x10d429d837b080e 0x189635d8d53010a 0x354c31284d306f5) (w 0x31dc52c843a8c4b 0x75c0ed822b12fe 0x664038859f0457 0x19360a9852c8877)) (q (w 0x1aae032805b0e91 0xb7e06e82df0541 0xeec1ef85230a75 0x1b4653f8685076e) (w 0x120a115c1990455 0x6440fa405f80be 0x9f614d82a104fa 0x25241c886210a41))) (q (q (w 0x5dc3ab4483836e 0x1dd417787ca8da7 0x1b8e11c8bda8dab 0xd8a01ac1730069) (w 0x16c1ae4363884e 0x167411583b300ca 0x309a373c1990afa 0x15a2375c5fb0cba)) (q (w 0x13822e1c5c306d6 0x1c6e1f386ef8942 0x263c5c785f70db5 0x323236dc60b05c6) (w 0xf1a3d0c4c309a6 0xffc1cd43c78486 0x1e2a402c3ad0762 0x218605f8d9102da))))))) (q (q (q (q (q (q (w 0x167c0cd83730ad1 0x221650b835890e7 0xea2454c5e111dd 0xcdc698440b8816) (w 0x25446a948bb91b2 0x14a2483c435010a 0x10c42a242938526 0x249e2168636921f)) (q (w 0x44c6ce80fb0e81 0x257e0c488ee92a3 0x358a073c16b01cd 0x35124cec38106fe) (w 0x222219bc909066e 0xb96657828105ca 0x296a4d4c1671585 0x22ec0ec49ab8b3e))) (q (q (w 0x26d62568bda9177 0x2fda4ebc5990299 0x193c1d949e98492 0xc2c48a4a1597be) (w 0xbbc1268912942f 0x2e3c6684a2192ca 0x2e7a515c2e3131e 0x1bc433984270862)) (q (w 0x27fe5ef8a1513fe 0x20464a288110529 0x17341b58b550d09 0x172400f8342928b) (w 0x18344514a2d84ce 0x295e4c786889473 0x1a8a52cc0c90f1d 0x8b448946a389be)))) (q (q (q (w 0x1204078870c94b7 0x1e563ca831294cb 0xbbc4524a6b8d4e 0x1a942068af4956f) (w 0xba43d74abb8ce2 0xaac4d38c1a957f 0x2c6e11a860495e7 0xc4a5a8c5f10a41)) (q (w 0x8340d04b7f8b92 0x2f5e2f886349727 0x1584015867d028d 0x331c00f41478aca) (w 0x5ac06e8a5297eb 0xd145fa834a94a7 0x7c52e812a97eb 0x152c5fa82ed153a))) (q (q (w 0x2fd60338dba94bb 0x51e1b980db028d 0x2e8e2b08ba30ac9 0x22ee33281b51175) (w 0x17bc3cd8b7f0c5d 0x67c2b24bf79526 0x1438f4bfb86e6 0x1622084630526)) (q (w 0xfe434986690d11 0x12b425a84af1b2a 0x261443e803d000a 0x2e7a149c44109ea) (w 0x19cc5d0836b199e 0x1eea38fc5630ac2 0x300e2c28635086a 0x303e3dd81791779))))) (q (q (q (q (w 0x303a456c8ad0695 0x300a607c0bd0526 0x2e842f98c0b1332 0x110460782dd153a) (w 0x5e452e4c038016 0x2f41498c0f8f76 0x2c6018bef0b0a 0xd7c0e5856498ef)) (q (w 0xbbc3b980c91192 0x2fbc2a58c77058e 0x300e00585851806 0x99c63bc1b51a7d) (w 0x32161408cae9907 0x6d40ec88d9066a 0x2b12647c58511ba 0x3276097814d0336))) (q (q (w 0x5e4426858d108a 0x1a3c2c2807111ba 0x300c64180bd0526 0x762149c00b0b0a) (w 0x26cc0388cc591b2 0x333617682dd198f 0x2c2c28c030526 0x2e6c327871e8527)) (q (w 0x211a38fc5c1149a 0x300e0bc87851332 0xa4c3df8ae5006e 0x2fdc3e442938882) (w 0xd5c5d14bf78b0a 0x128400a80170022 0xf9c3ca8af51576 0x1f2432e88a51196)))) (q (q (q (w 0x16145fb8bef0a96 0x337e2fe8dbc999f 0x2fbc3e48795153a 0x1e2a667cccf17ee) (w 0x1e0a67cc4411332 0x110467c858d1332 0x21342c6884499f3 0x36340bc8cf919ff)) (q (w 0x1e3a67ccacd01ce 0x34062208999006e 0x229457a84a10a0d 0x3404681c65d0f2a) (w 0x2132680c4790a4a 0x23724aac87712aa 0x340a686c85102f2 0x3434681cd8d02f2))) (q (q (w 0x320c23c8cf91a02 0x17f42bd4cf98b0a 0x333c6668cf89a03 0x363267cc2870b0a) (w 0x219c3df80e71806 0x2c220829319f2 0x12b436f88ac8527 0x7ac57b81531742)) (q (w 0x161438f87af15d6 0x2972456c2930016 0x161425b84f50c9a 0x303c529877317de) (w 0x22b43d78bef0b0a 0xa4c55f82930016 0x22b625b8c4a8c9b 0x31da52ec0d30535)))))) (q (q (q (q (q (w 0x1934133800b0b0a 0x244c0ae8b18957f 0x300e132824d0eae 0x300c4b288ad0ee9) (w 0x22b449588dc915b 0x26cc0e948ad8a12 0x34ac0cc81df11b2 0x21bc3c548dd8a96)) (q (w 0x163443787829257 0x294c67f84f51256 0x161445688dd0a6e 0x2c3268293157e) (w 0x2c2c2864d199a 0x12dc0ac86de8c9b 0x1efc29b88470dbf 0x19343ec8a530f0a))) (q (q (w 0x5e467e464d8526 0x22c43bd8af51576 0x2fbc3e487950cba 0x1dee3df8ccf17ee) (w 0x22b63f18d031595 0x22c42bb871b1195 0x14dc52988dd159a 0x11e422c8c83115a)) (q (w 0x2b4442945778b0a 0x219c3ec843b1afa 0x1c6c66685768e37 0x11e4149864d0ef6) (w 0xf22149c00b0b0a 0x43a2bbc01f01ee 0x51c5d1835f0e76 0x21f43b980f102d6)))) (q (q (q (w 0xa1c3dd84f51332 0x2fbc35f85850882 0x51e35986bd0f92 0x2ac063803d024d) (w 0x118c4c2887d0a52 0x31e25b84f50882 0x23d40788c990e6d 0x1dcc43e816b01ba)) (q (w 0x2fec3dd84f5018e 0x16142a581470f5e 0x2fbc35987c90d7e 0x19fc67941278d7a) (w 0x152c09382ed05d2 0x161405e8bef0f7e 0x49e14986bd0016 0x51e1b9819b1421))) (q (q (w 0x193606880f70f51 0x1d3401cc03905f5 0x22ea33fc16b0c9a 0x49c149858500e2) (w 0xe43cc471b8016 0x1e140b583370c9a 0x13d425e87d913c6 0x211c433807110a6)) (q (w 0x49c38d858515a2 0x1acc35f86bd0016 0x6d44b140398526 0x1c4647412780e2) (w 0xe4005885f0f82 0x21c427a8b348527 0xa4c35f86b31092 0x331c3e042938072))))) (q (q (q (q (w 0x217c14982ed05ba 0xe601c800b0b0a 0x1ef2149c22f0c09 0x18da326c7c50e3e) (w 0x17044748d6d07ba 0x1e0c4e088448e37 0x54c0bc85090e36 0x116413389650696)) (q (w 0x213239dc00b0b0a 0x5e43c5877b9332 0x10ec3ef8ae5006e 0x1cee220873b10b2) (w 0x5e438d831710b9 0x99c4b2834b0686 0x128453a48ad88b2 0x232c45283e709c2))) (q (q (w 0x255433880e70a4a 0x193439d88ad10ee 0x1936005858508b2 0xcdc4cc867f0f15) (w 0x213421d84f50fbe 0x1afc5a987c510b2 0x162c2c4864d0d7a 0xe4220800b0b0a)) (q (w 0x331411a862e866f 0x1c454e85c10c9b 0x1dcc3c5878311b2 0x1eea33fc2ef05ba) (w 0x211239dc7bd1ad6 0x8d44dc862f0b82 0x278c39d8071198a 0x1cee00585851742)))) (q (q (q (w 0x1f1403881ad1989 0x161416e8a9d0e76 0x161419b867f0016 0xe400585890b16) (w 0x4c403a80728cff 0x2a7446c864c80e7 0x1ebc3ef889f00e2 0xcdc17482dd0cfe)) (q (w 0x2c2c4858b0b0a 0x1dec3ef40758072 0x1d435e86bf0f16 0xbbc174800b0b16) (w 0xe601c8441066e 0x2934256864f1321 0x15fa03ac5c111d2 0xe2429040ad815a))) (q (q (w 0xbb41898cde8263 0x166c38f4337953a 0x19fe5da801e8c9b 0x1dd22d8c4350b61) (w 0x16243df416f82de 0x21642c588528e3f 0x1dee25689c28e77 0x51244fcb9b1741)) (q (w 0x5743bb852d095a 0x142416187ed1332 0xbc0198caf0dee 0x1d640d382810056) (w 0x76413c825d171e 0x16243f881b5029a 0x2c2c284410a9e 0x5163fb80710f96))))))))) (q (q (q (q (q (q (q (q (w 0x18dc38d84230d45 0x17044748b8f0b62 0x1fdc0a287ef1736 0x2c3d8858508b2) (w 0x32743f842798072 0x182c2c6858b0fde 0x1ec42c2807104f2 0x9e601c868f0016)) (q (w 0x32ba37bc38916a1 0x1c6e5c782bd0576 0x161403889cb03b2 0x16343fb82790f62) (w 0xe400585890fe2 0x15562aa8294915b 0x11163f889230889 0xbdc12881ad0b69))) (q (q (w 0x182431645b5931e 0x127e305849f086a 0x35e424f89990fd9 0x11142b585b50eee) (w 0x182c2e088731016 0x1a3c3e585850882 0x1c445687ef04f2 0x9e601c800b0f62)) (q (w 0x1fc40a3880b025d 0x1ec413c87f70b16 0x22b43f7868f0016 0x2b7c3fd42798072) (w 0xe43d8807104f2 0x127e51586a2888b 0x12b424f89970eed 0x1fbc39185c1149a)))) (q (q (q (w 0x110422287f10b12 0x19c43d887cb0b0a 0xe400582790ff6 0x17244ca44458c16) (w 0x7d44d98d00893f 0xdac4c446a38cba 0x196c22a8b170e47 0x31643518285850a)) (q (w 0x152c0a3874703be 0x1fbc3f889ab0cba 0x11143fb858d0b16 0x1ec413c87fb0ce2) (w 0x9e601c800b0b0a 0x188c48987911101 0xe440db89490a42 0x9f407080d30e8e))) (q (q (w 0x11163d88071143e 0x18da22ac42317ad 0x1112311c42d0b8e 0x16142c487f10a9e) (w 0x111601c800b04f2 0x9444dc80c70fd9 0x11144bf83c30be6 0x1fc43d882790fca)) (q (w 0x111601c800b0b12 0x14ae25b81590a55 0x1fec5c385ef1219 0x2c2c487f1088a) (w 0x2f32222c2790072 0x18bc31b8b3d0746 0x29344bf82e104a2 0x66468d85630c9e))))) (q (q (q (q (w 0x11143f785c10f62 0x9e401c800b0b0a 0x26cc2ff857a8747 0x19cc33a8b1703ea) (w 0x10ec3d844458c8e 0x1fdc2c687ef115b 0x2c13c83a31177 0x16340a242798072)) (q (w 0x1dda0a2c00b0f62 0x1c450f898f1332 0x2d4c3f88929028a 0x16342c487b10fee) (w 0x1f2c13c800b0882 0x110423041458072 0x18c41ce8c228747 0x263c17185f304a2))) (q (q (w 0x12b425b868b0eee 0xd7c1b584450746 0x16142a581df0ac2 0x1fbc2e089290016) (w 0xb8e01c87b104f2 0x12b423083d70a51 0x11044c2856d08d2 0x2d4c49484f50016)) (q (w 0x20a1cec2790c16 0xe72041c64f03be 0x1fc43d887ef0b82 0xb8e01c814505c6) (w 0xb8c2da89e30eed 0x17043e5887300e2 0x9e449481450fde 0xaca171c0390f62)))) (q (q (q (w 0x1d1c141839d949e 0x19941be83910472 0x272c67d8d8f0656 0x162c3f881470d1e) (w 0xe8e00587f70f62 0x316435182850e8d 0x1fec338865d1356 0x152c0a381df0746)) (q (w 0x1fdc2c587b10fe2 0x16140a287ef05c6 0x1d1a0a2c0390016 0x9f407080d30906) (w 0x16143d88071143e 0x2c3f785890fe2 0xa1406383c2850b 0x2c3f287ef0b12))) (q (q (w 0x182c5a98929028a 0x514456803904f2 0x2c0a288bb0072 0x132c34440398072) (w 0x5162e481f4818f 0x193c33a8b850d1a 0x19946ab42798d12 0xb8e2f88c56850b)) (q (w 0x263c17b85f71219 0x19cc265868a85ef 0xf5e25284568747 0x193c33a8b8503e9) (w 0x120e0a98bd0888b 0x24323f2c58f1829 0x18144e848ad8bfa 0x1a145318a7e9177)))))) (q (q (q (q (q (w 0x2376570811291b3 0x16fa1fdc67507f5 0x9d447743d187a2 0x23d61ef8a7e8b7f) (w 0x263c34483fb0d19 0x22ee55d88ba87f7 0x34f4491c2bb05f1 0x1a12495c67111a2)) (q (w 0x19a447f48f591ea 0x25561218b6a9293 0x4aa4c4c4d707f5 0x17740e049918bfa) (w 0x10bc03d83ec8383 0x1ee2e6836b09be 0x115a4cac0db1375 0x1b6416280bb0952))) (q (q (w 0x37c63640bb8502 0x115e28b8cc8858b 0x342a254c66316ad 0x166c2e149ab84f6) (w 0x1bde2ca86f68b87 0x78a4ddc6b116ed 0x1aec45b41e38d76 0x16c635d85b0916f)) (q (w 0xb8a4e5c6651709 0x7f439e42e38b2a 0x33605e80cc8e7b 0xd9a508c58b1501) (w 0x19845fe4367869e 0x294e3338dda9457 0x50a531c3511a65 0x1abc2a9414382e6)))) (q (q (q (w 0x154e27e8c4682e7 0x2aaa17bc6af05ed 0xd446ca4a81869e 0x22ce04288b29557) (w 0x2672144c5a70511 0x1af4516499d86a2 0x7062d481c0945b 0x1b6a3e1c6530f85)) (q (w 0x1aec1b146db8d5e 0x1c9e393893286c7 0x3422499cb351359 0x196423849ad9672) (w 0xbd407584dd0536 0xbd617a86da81d7 0x1e1236dc16b0e4d 0x512393c847188a))) (q (q (w 0x516344868d0cea 0x2afe21185f90c69 0x1b4256fc509142d 0x1a1259ec6730986) (w 0x2d543454b5187c2 0xeba5aac4ad06be 0x10840084b5780ba 0x20840894b778856)) (q (w 0x26f42b383a506e6 0x24742e786870c9e 0xd2c1a28311003e 0x292e5258698874b) (w 0x26425c2c2e103d5 0x152c05d81f50b22 0x128435440bb92d6 0x140431784e1045a))))) (q (q (q (q (w 0x23cc5f185c10b36 0x19c4526897f0bee 0x29643f145018d5e 0x1f64064878491e7) (w 0x2e3c0d681d894b3 0x246648c82e112fe 0x2e6e12382430dfd 0x1ef213ec97f04f9)) (q (w 0x2d54231471f8e3e 0x2c2c284411192 0x1eec622877296ab 0x26444bf80ba976b) (w 0x152c68e87c90ce2 0x16145f78c070f7e 0x2e1c4b5879a979b 0xdf4116839c97a3))) (q (q (w 0x6ec2f985210c6a 0xe76332800b0b0a 0x9c622082711309 0x1425a84af1555) (w 0x2f5e2208481007a 0x110427a898504e2 0x22dc66d878284e3 0x2f442a82710f76)) (q (w 0x2c3d7871f0ad6 0x15544644bf78072 0x1522aac0c905a2 0xfe44994bfd8a1e) (w 0x110427a898508d2 0x24ce34586690072 0x300e2e08ddf0d15 0x13d44c2856d04d9)))) (q (q (q (w 0x30560058c0f8882 0x10d44bf85f70c59 0x19c43578501149a 0xe8c5cf45018b82) (w 0x2ec2e789bd0ac2 0x2644338854b131e 0x130c4958af48177 0x1eec35880550a1e)) (q (w 0x316405d877313c6 0xe4190845908f2 0x2fbc2c2854b0e46 0x1ebc60387bf0cca) (w 0x2cd413840bb8016 0x2a3c677492b89ea 0x594066499189d6 0x14296801d0156))) (q (q (w 0x2f6c256846108c6 0xdf401e881d0462 0x1104240847f06a2 0x13ac3cd856b0072) (w 0x1c7c33886af18b6 0x26ec5fe40058016 0x19746b080050f76 0x19c435785ef18b6)) (q (w 0x16005871f0b0a 0x2cd41a8827111f9 0x1eec5da84f5130a 0x2c38f856b0882) (w 0x15543b940cd8072 0xe43d788b717ee 0x2c00287c9019a 0x17244a5863684e3))))))) (q (q (q (q (q (q (w 0x2e1413d839d03ea 0x1aec38f858504e2 0x143e480cd086a 0x111460140058016) (w 0x15841af8d1d12fe 0x152c4e586650b82 0xf41e68366819b 0x120423f85290156)) (q (w 0x741af88f109d6 0x3364256846308c2 0x153c22087bb0f92 0x24cc3dd4271800a) (w 0x15ac30581f7041a 0xd7c23084ad0fca 0x142e0854b0ac2 0x9c4220800b0b0a))) (q (q (w 0x1614066800486cf 0xd9c67984410016 0x170400585850a96 0x2f5c3ec40cd800a) (w 0xd4400583f90ada 0x192432b82ac86cf 0xd7c1068c02873b 0xe742b0856319e6)) (q (w 0x1a6418085c10f86 0x2614002858506ce 0x13d424080f1166a 0x9c400580cd0f76) (w 0xa5c5aa40cd8882 0x15843248149017e 0x142e085851336 0x13d424080f10d1e)))) (q (q (q (w 0x1104138800b0f76 0x2b9c601420d819a 0x143e1820d06be 0x13d424080f1188a) (w 0x110401c82710f76 0x17d402a40cd819a 0x336431684c309a6 0x17042c287c9086a)) (q (w 0x334002800b0d76 0x152c67a87e4841b 0x16c411f8dd284e3 0x1aec1068075058e) (w 0x16142208005019a 0x2ec002c00b0072 0xdf452783c880eb 0x6ec095857f0472))) (q (q (w 0x152c00585850cca 0x1424525847e8177 0x110433280cd8616 0x1d43e485850257) (w 0x2fbc60387bf0a96 0x1d6002800b0072 0x1d2106c39106b1 0x1423c8459179a)) (q (w 0x152c09540758016 0x145f78c070f7e 0xe403a800b0b0a 0x11fc1f88bd6800b) (w 0x207c3f189d31826 0x1d6220847910e2 0x1abc3cd849f12d5 0x1d603a88508257))))) (q (q (q (q (w 0x1abc2f7899118b5 0xe422080750ce2 0x8e62b5800b0b0a 0x2ac00e83ef14c5) (w 0x128423184610a36 0xf45458bdb095a 0x13ac240847f06fa 0x1d4357879b18b6)) (q (w 0x11e411c86490c9e 0x15ac00280390882 0x3c41be8cb680eb 0x8e645b88f28157) (w 0x23241e6c35f1aa5 0x33c211cc0050472 0x13ac23f837d036a 0x1aec11c867118b6))) (q (q (w 0x2c2c2844100ea 0x16244334075800a 0x16243ec423990ba 0xfc4555449f8fae) (w 0x13c423f8d551a82 0x211c27b815f1826 0x2c220858910be 0x3c44ab861c8aab)) (q (w 0x13dc60984810826 0x16142208555108a 0x1d411c86af000a 0x211a2b1c0390016) (w 0x3c430e47c391a6 0x25ac55484eb0902 0x1104330843512ae 0x8e435780050b0a)))) (q (q (q (w 0x1d62b180750016 0x176415983010d31 0x3c42bf85210cae 0x19944c2848106fa) (w 0x3c40a5456389ea 0x142406684810cae 0x2c33285850882 0x33601c8075000a)) (q (w 0x11fc23084eb1439 0x2146a9837d06be 0x1aec0028441086a 0x214c60a8844903f) (w 0xe403a80cd0aaa 0x20843b54075903e 0x143f2819b019b 0x1d42e0854b0ac2))) (q (q (w 0x1a2a2aac00b0b0a 0x1c404184ad0b6a 0x57c078852d10e6 0x11e44e9878f10fa) (w 0x170400585850072 0x8ca041c00500ea 0x1f9666c85b5895a 0xe403a89e30106)) (q (w 0x207e03889528107 0xbdc25689970f01 0x21443578cd91196 0x1d42e084410106) (w 0x8fc4d286368107 0x1dd40b288d3865e 0x232c17a84ad058e 0x1f8c45587d50d5e)))))) (q (q (q (q (q (w 0x2c2c280390106 0x182c03a85c10a9e 0xd9c34c4083800a 0x13d44c28b350616) (w 0x346a17ac0390882 0xb1c1af8295030e 0x142208b5508ca 0x15b423f43678b82)) (q (w 0x211c18585090d32 0xe4005844105ea 0x1e12041c0830aaa 0x31c217ac86705ee) (w 0x16144398071158a 0x2c1b380bf0b82 0x2121b3c075000a 0x27fc3d085558812))) (q (q (w 0x16c431682511312 0x20c35d8367086a 0x2c2c280750b82 0x1d600280390642) (w 0x4ac041cd1112c1 0x12946894367816a 0x2d740b9890d081a 0x2d822b6cb870d5e)) (q (w 0x5cc486840d094a 0x2e1c2b6858916ba 0x153411c8c4f0d5e 0x9f20b9c27b06ce) (w 0x2a1b3c071143e 0x5ce03a800502e6 0x2c2c284410ac5 0x22ae002856d836a)))) (q (q (q (w 0x5cc4558d1118b9 0x22ae03a8005016a 0x16cc39385890f05 0x2c3e18039188a) (w 0x1b9c455817300ea 0x7d2373c075000a 0x1892393c97f1616 0x11e40b9868f1a22)) (q (w 0x1b9c03a800508b2 0x5c008835c82e7 0x29341b18625802a 0xecc26184d30c9e) (w 0x1aec0b98199142a 0x1d600280750dce 0x1a220b9cad10e75 0x2ac1d643638c9e))) (q (q (w 0x69c017803318e2 0x16140a681d9040a 0x1d40b981b500e2 0x302055c0050016) (w 0x344407b80fb06b2 0x15ac00280ab016a 0x2ae005807502e6 0x232465b835f02fd)) (q (w 0x1a8a060c00b0b0a 0x25ac65786570502 0x11044b9417f836a 0x2ac0028cfb06fa) (w 0x1a8e49588668767 0x1a8c2c58c1510ed 0x1e5c30e46a38016 0x20441638b550b9e))))) (q (q (q (q (w 0x21ec54080030002 0xf4c002886910c6 0x110423184af1192 0x2ac2a780bd0d46) (w 0x1872000c03900ea 0x13dc43e80f10522 0x19c4000858b0f0a 0x2c05e80ab0d46)) (q (w 0x118c25b84ad000a 0x6220803900ea 0xe3ef858b0fb1 0x1d400583b30002) (w 0x2ec0bf832a8003 0x152c0ef800b0b0a 0x2ac03a800b0b0a 0x1ffc0ed40bb800a))) (q (q (w 0x77c0ca8153073a 0x1c43cb861d0f52 0x2c2c280390156 0x405f86a3000a) (w 0x2c05d8003017a 0x2132000c03900ea 0x2ec00088470b16 0x32fa000c0750016)) (q (w 0xe6c638881b02da 0xeb4060842101e2 0x23241af80710762 0x142c2845908f2) (w 0xe600580bb0002 0x21842c58cb114b1 0xc01c80bf0192 0x1d4002800b0176)))) (q (q (q (w 0x10ec00240018002 0x204a000c0010156 0x1616b8295031a 0x1c84530849b08fd) (w 0xbc5f040398e3a 0x16441b7896f1746 0x136402a40758a96 0xc5c55d40ab898e)) (q (w 0x30626e8c6e8177 0x2a22148c3371149 0xdbc4b78ba3005e 0xb5e2a584dd0b22) (w 0x244a195c02f08ed 0x22521d9c34704a6 0x276a1e9c6711446 0x1106194828f0602))) (q (q (w 0xaca24dc0090a61 0xfe45e446a384e6 0x1214462844710fe 0x13d45a78d410902) (w 0x7c0dd86a28dcf 0xb1c1768a9d051e 0x183423446a38cca 0x1abc42844698b6e)) (q (w 0x2554196473b8d76 0x134c63047978652 0xd942ae47ff8986 0x16444b746418c82) (w 0x296c1a548118a96 0x8440d34813868a 0x7d2430c1d31ae6 0x28b431b487b845a)))))))) (q (q (q (q (q (q (w 0x1bc66248ab84ce 0x131c26c870a91e3 0x91c18248f389ba 0x152c0cd89d491fb) (w 0x148444489c49227 0x21fc34983010bb2 0x199427a85630c76 0x133c26b877c8ac7)) (q (w 0xd741ac89ae9257 0x196456d8d749267 0xb4c37e49538ca6 0x23f419742d38596) (w 0xb5437e48fd8652 0x19445ee42cd859a 0x2aca16ac5c71626 0x16642b146fd858e))) (q (q (w 0x195c6574955836a 0xdf42ec83010b06 0x120424288c510fe 0x28dc23f496f8cca) (w 0x25ce34c887f0bb2 0x8fc19181cb03a5 0xa540fc832e8397 0x137452b41d3859e)) (q (w 0x6ec078896e8647 0x5400b83569313 0x158a1bac37906ea 0x14244b74379836a) (w 0xd441a989848ac7 0x133c6518aa086a3 0xd4e3c787810d62 0x13741e988ad0645)))) (q (q (q (w 0x146a456c7810ce2 0x32324c8c3b70776 0x2824cbc4c709b2 0x1202016c02d004e) (w 0xc041ea499b888e 0x3ec02d89090226 0x3c44ac896087ab 0x52e14782730296)) (q (w 0xc0439b8ae116d1 0xa3c13981570652 0x4bc3b949a58cca 0x1e8a4dec01901f6) (w 0x27160df82b30602 0xb440a582d11349 0x35407180df137a 0x3c44ac414b817e))) (q (q (w 0x19940da82af134b 0x1d2c0788562937b 0x6d44b68d2d055e 0x1d522b1c16d0cca) (w 0x2ad43e289d58492 0x177a4edc15302ee 0x2b0c3b045df81ee 0x24240a981690602)) (q (w 0x26f41a949e39a5a 0x2a6c22786590ac6 0x14c208870a86a7 0xe441b481bf0b06) (w 0x14e332801900ba 0x14c39b816d1931 0x1134227865517c2 0x14e2678d831536))))) (q (q (q (q (w 0x3ec6c189590e95 0xd4c02981bf81e2 0x52c54d844f099e 0x19944e2873680a7) (w 0x360c168844f0cb2 0x113c26781bf025e 0x14e0a580531536 0x21444d2812f0f75)) (q (w 0x2a743d2405380a6 0x327c35f84eb150a 0x52e3a5874702f2 0x6fe35f86a31025) (w 0x1afc06783c50a45 0x41407d880b193e 0x6fc3d8435388f2 0x2fc0978937099e))) (q (q (w 0x14c06a80e306a6 0x19945f541bf899e 0xd4c62a814a86a7 0x2a6c2278659099e) (w 0x14243fd414b97c2 0x3c424084eb193e 0x6fc54d843f0296 0x25ca029c053099e)) (q (w 0xaa432b83010a12 0x1ed20a5c665055e 0x52a0dfc0d501c6 0x27bc4b7414b93de) (w 0x21440a580f10a12 0x4bc3d7405380a6 0x22620a5c053025f 0x3c45718c3f087e)))) (q (q (q (w 0x1f8c3ea84cf0296 0x464557405380a6 0xd4e35d89068297 0x8fc19782c704f1) (w 0x165c1a9815318ee 0xd4e33286bb099e 0x104635d84cf11bd 0x27d22b1ccdb0ee5)) (q (w 0x1a8e16386890cd2 0x10440b685630f91 0x31da1a9c05306a6 0x165c0da82790e36) (w 0x9e633286bb099e 0x5e446f471b8f62 0x1aec26783530e36 0x28ec3b5435380a6))) (q (q (w 0x1e964d287bb0e37 0x2cb41fc86ff0bd5 0x25d434c887f08fe 0xb24167830b0a12) (w 0x1e940a98ab302a6 0xfe6424860b0ad6 0xbb454e89890791 0x49c3dd45eb8666)) (q (w 0xd4c42883f90fda 0x9e43d7412780a6 0x49e02981270faa 0x20cc4d2871b0f6d) (w 0x2b921fcc001024e 0xfe43f487b70d7e 0xfe60008127104a 0x24b40b68cdb0ef9)))))) (q (q (q (q (w 0x209441987d107f2 0x28fa1fcc001024e 0x187a37fc0df09ba 0x11c238dc661062e) (w 0xccc0dc47a581aa 0xcec19241b9953a 0x2ea192ca9d0d06 0x3145ff40bb8cc2)) (q (w 0x241e2638a7e9133 0x264c18b89910a0e 0x11ba49bc6710cc2 0x18ca4acc4c7089a) (w 0x2dfc1a149898802 0x32f428d4991965e 0x146e35484c70d06 0x11c40d3810903c9))) (q (q (w 0x192c28d8cd9187e 0xbb454e8c2d0bee 0x99c6c689910666 0x30fc410861c8667) (w 0x131c226895907a6 0x1a0c10389888a37 0x17d45ed896b12f2 0x19843388b170a0e)) (q (w 0x262628d87b08d07 0xc742e486831195 0x11e44c4850712d6 0x1c6c3308bbf0a4a) (w 0x1c6e03889628d07 0x1134255889108e1 0x163c13848918ce6 0x196415542718b82)))) (q (q (w 0x22aa155c4730c96 0x2c9a455c5a10846 0x504240828f087e 0x18bc2e088608283) (w 0x30b2430c5971366 0x196a4c4c2ed0626 0xaf432d4991889a 0x33641e9854d05f2)) (w 0x1e6c28384c7089a 0x81c31949bd8ce2 0x9c58b92 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1080990366486569012),(2,2150185501824687082370019671310342),(4,4685909891720273322016),(5,6980034645),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(15,12953575596),(16,515044718053547161499015979150),(22,7674732831760427630725),(26,1153045212618367133),(27,140750441750685),(28,551275048751903001356574278560723528859654),(29,10847153946333888954391),(36,13825794191),(38,11208491143),(41,628950013370541408948631371863),(42,119860593524904),(47,127004935749767),(57,17614137118972266888013882983616512017),(58,76473081517835373134643368),(59,936835043887792261),(60,1067443828376248418),(61,1139536613564719249),(62,544759511306622050728527675525),(65,1144013822497054846),(66,132506252263593),(72,88519209394236),(73,1144045712428351662),(75,12839352759550854438940),(76,125906699329705),(77,9371648620262064889941),(82,436900846606229533),(84,7637744768020833730696),(85,1139532216055480488),(86,628947897750361596845895303334),(88,896324638145159302),(90,127005741097110),(92,76473450434700800018735264),(93,1153061709319626945),(94,67),(96,9445872506201683009693),(97,92919940604008),(99,9445872513898667016349),(101,3914970567321262461352308795752528),(102,127006814838916),(103,1153045214430617760),(107,626455393059973521956687487112),(115,1153061705292783773),(116,120960574529669),(117,139102516584605),(139,1148541614467629206),(140,139650863194285),(142,9224371956933029240979),(147,76776124638478873618284631),(149,1148557009375518889),(150,140204713033921),(151,9372026980360694972468),(152,1071984270166843558),(153,102265387180181),(158,66800826099900788803485832),(159,53198971810212906476675122),(160,66498778815166202633429014),(161,132506252222621),(162,9445872508950931800238),(163,127008962322565),(164,1144049557430255764),(165,9372026958920956649616),(166,1044962118485704840),(168,9408979011455046459488),(183,7121253948905230860316),(185,131956832239721),(189,139103321989265),(191,1148545463831855273),(192,127008962699433),(193,15503909011),(194,53332488675408),(199,574473699359187614263772512390),(213,161631296610310),(215,8892375574860163776647),(220,9334921799939770204295),(223,1008923424519667808),(224,279808000370424893023302664236),(227,1008923427472842921),(228,117110606307506),(229,574455261468906966721348640788),(231,85771571437601),(233,292763115857379348),(238,633902075796053850299794063534),(239,9335097462319832473769),(240,132502493905041),(241,9335137996365679403184),(242,1085463728806461576),(243,32038895677780574146494492),(245,1026924081684324520),(246,9408979023552627589310),(248,3837386693624248025165),(249,792726454290939941),(250,12483674284),(255,257522057164158973076612423712),(260,1035950524204638342),(262,127006948868228),(267,4169256923773343604753),(270,508963937866604583),(272,468430992873758767),(274,1085494517078237334),(276,436895897461628957),(277,9335097462316812542088),(281,53332488675393),(284,1144040764491153513),(285,131957436235919),(288,9335137992517052792977),(303,106115355779217),(309,117110941655190),(310,69826371108929),(312,76473450461726243993059496),(315,9335065917328211648672),(316,9335137995815923654825),(318,1139510223205376148),(322,1071984270166507670),(324,279807395833728110513388732462),(325,14429962406),(328,1148557008704340161),(329,1080995317645164721),(340,12752044182),(341,959374485521481876),(344,135252682383510),(346,69825297096763),(347,1076417492459233350),(354,86321663098964),(358,14905446626656480772125),(361,14905446628856040898589),(362,9335137992517053227213),(363,5132021627240884795634275759423645),(365,454899300049502253),(367,99517480599709),(369,1108018014988288207),(370,9408884439711766380710),(373,8523427179288220205191),(376,9335160511064610136211),(378,76473450457200649904635932),(379,1148557009375174813),(381,761196308493156485),(382,9445881522749269835967),(386,14905541226988472623148),(390,8523595835),(393,140200686117036),(399,792729753027379335),(401,9445872513898264248477),(402,5192923329040641060474117584036001),(405,990909029164556421),(409,42540468506036745033019365437860118697),(411,1148557008704118973),(414,140204712665248),(415,554003234286264358),(422,15369674899),(424,69825498636355),(425,5152358506811170767045388040593461),(426,1139540463197888669),(427,108311694327940),(428,109411205955716),(429,116008275722372),(430,124804368744580),(433,1153060608063275196),(434,1459212463857246212),(435,9335137995812970504340),(442,1031444175731146949),(444,8560329674632410701911),(445,1026937276964839556),(449,1468220762757849094),(450,4686026999605779816518),(458,122060220784775),(461,1035945575865442438),(462,15235268758),(465,1139540462795194525),(466,9445872502352050094240),(473,633901772789642017670159401105),(474,15053020595190753755202),(476,112709740839044),(478,9408614189642820542549),(479,113809252466820),(481,1139514621720789020),(482,120406322233476),(483,4685981960860726730799),(484,127006345101462),(486,132506252025925),(488,32946918338681888840368172),(489,1153061709319733421),(490,8301796015730942550044),(491,1004420378876600466),(492,140202632085568),(501,5132068672287477190466749028606100),(508,9372085527155850346583),(509,9445872502353861918877),(510,5192893615155299808382027172421801),(517,936862535101046920),(520,1139543211977121952),(527,277330608654923736974124138512),(541,139103590326441),(544,74354472222288771794862100),(545,53332421550148),(546,76473819464168312550514860),(554,9445818460808339382448),(555,1148538315932745878),(559,1085491216597155975),(563,1108007568822427798),(564,626464157735029014700755763281),(565,8854932610720404930640),(574,1108003719927357575),(577,105014165512252),(582,122060220711062),(585,123709488226454),(588,633902378359595182179548192902),(589,4685909895568966672416),(590,9408979014206442307691),(591,1035953270701236276),(595,10738647175),(596,130857387729111),(606,1031430429688012936),(625,1135030266232471708),(628,810742502202318997),(631,119688342092277903713206338),(632,53332421550112),(639,69826371084375),(640,77078356138428975835414709),(642,91816603738213),(643,633902378470275643323539177662),(653,9445881522747189403817),(654,139653010940118),(656,1071984270166769830),(661,436900846606352413),(666,4685981958661636603942),(667,1139534413736353961),(678,15436906723),(680,9408979012007554154656),(681,69826572460049),(682,1085498916936999081),(689,756690507828568117),(694,8523156940216337096789),(698,67103315764164038528655398),(699,127006546428051),(702,125906229469331),(704,1040456870329131143),(707,572019281996062790),(722,1139543211977179296),(727,1085494518890414276),(728,1139543212245655728),(729,16980025501),(730,121502545141825),(734,1639371844329504812),(735,2150158270771006118239079124811820),(737,132506520756388),(745,1080994217999302828),(746,76171182140357687318487176),(747,1135037413527748780),(751,15503532179),(754,88255422209552704338296836),(757,626467482465779645234465718359),(758,13503584177088541343790),(769,1144046262788341966),(770,1080995317645164718),(771,1144046262788145326),(772,1144045712428294318),(782,140199276650646),(783,9408979023553701093566),(785,9445872508951737245872),(786,124809201172684),(788,1643872141999194156),(789,69826370871355),(800,802216581254857045536068108292),(806,9445872508951535820988),(823,594282856124500891624589729940),(828,140199679328406),(831,1139516821416091817),(832,675614714923229234),(833,633902378470253119269967159360),(845,2251609936497483573855380341899308),(849,77380587498699307063189565),(852,1153061708313116862),(853,138549807693961),(868,140204712665245),(869,99516540919941),(870,436895898602283028),(871,1751958533056086060),(872,5192925808548567145361565156081878),(873,1013408883009814544),(874,9334903780586948034588),(875,3984965149814021595204),(876,1126026915603955899),(877,725165859253502016),(878,118209648001171),(879,572010484829167645),(881,9445872513900009455807),(882,3252517),(883,2576128492271751800856474963673110),(885,9408979015306290381007),(886,3252519),(887,8265145769249046364316),(888,77380587593330983257538729),(889,3350823),(890,1769972931565568044),(891,132506654990502),(892,1783483730447679532),(893,14352044320389790793794),(894,103912372183072),(895,633901773527669419249883152541),(897,3350833),(898,14499618272979467206722),(899,14794766178158820032578),(900,1085493418707820751),(901,981897982155915292),(902,5534595241394928672862),(904,3252549),(905,3285317),(906,3099395315889445421062),(908,3252551),(909,132504104542374),(910,3318087),(911,126459139391593),(912,14942340130748496445506),(913,1139538264443338957),(914,14610298737421724516418),(915,9445872497403442348204),(916,3318109),(917,9445872500153832145056),(918,11342626837),(922,80273342496875),(923,92368775725188),(925,1157564208629399648),(926,4132561606655657517102),(928,1026900988382969956),(930,954843394345042004),(931,864771401797632064),(932,138548264091780),(933,1143994578694602878),(934,1080944183911415920),(935,963850593599782998),(937,139102516387987),(941,657604719426961424),(948,1139548706582134934),(949,127004935635076),(952,1139543210634780829),(956,139102516682933),(957,633901773564567401644704571412),(964,9076843046387410583687),(968,125359158239381),(969,135254360342735),(970,1148557008569901247),(971,122105677222655503794348064),(972,1035908187637710950),(973,1148557009375518910),(974,99515802632276),(975,1148550411231920335),(976,9335065932723052249140),(977,35738289143837),(978,120960574963859),(979,60480052568102),(980,92919471194260),(981,1153060607123661005),(982,118211795796103),(986,1008886589873487968),(993,1035953273654026336),(999,810728206269186100),(1006,1107991623152009366),(1010,77078356138427317708578881),(1011,1035946125889519784),(1018,140199880605846),(1023,9335065932723455115348),(1025,9408979020803848446100),(1026,8560325195776425787526),(1027,1139534415078260870),(1028,1148550411634450625),(1029,105563250786368),(1031,1134992872366907445),(1032,127008962683044),(1033,9445872497404247769248),(1034,1085493419378909320),(1035,117110136520868),(1036,1026920232789393556),(1037,11342708886),(1038,1148550411634393254),(1039,1085495065156329636),(1040,13221683332),(1046,508966138500735047),(1054,1139534413736353968),(1061,117108055801989),(1067,69825095983169),(1072,42540427911506070350592978073182109865),(1077,572019281391763503),(1079,53332622876701),(1081,129757741392005),(1085,105015844151468),(1086,51682885672982),(1087,69825297276990),(1088,8523332619641111781512),(1089,9408852908468268966048),(1090,1107994921686679684),(1091,1148536116574019782),(1092,1071984270166614182),(1093,38387564232378275183771710),(1094,554659404806723919120503537800),(1095,1153061708313116883),(1096,76472749435906351181545628),(1097,9445872506202152935572),(1098,1153061709319864540),(1099,1148539965200285846),(1100,454892702778236933),(1101,117112082432133),(1102,117110136447109),(1103,77380587593330981445533873),(1104,1153060609405583580),(1105,495453140528439366),(1106,1148557007965921468),(1107,120960574963893),(1108,21103786620225480697436294949256937516),(1109,77380587593318886817628329),(1110,633902378470208089328792109084),(1111,9445881522749001416924),(1112,1148557007965921461),(1113,8744770109719291723945),(1114,508967237945262128),(1115,139104395993245),(1116,54432134520902),(1117,633902378470275652120437309614),(1118,1062975421309026473),(1119,118209446748295),(1120,9076843046387410722982),(1121,127008023134358),(1122,572017632124526614),(1123,123709354033357),(1124,47834460618772),(1125,1153061709319864508),(1126,1148522370530853014),(1127,125909182636167),(1128,1148557008301686972),(1129,5192893616968946265236065999093792),(1130,81919253839900),(1131,135802303979668),(1132,633901773896658352168423358624),(1133,120960574922900),(1134,92369715265668),(1135,1153054010859290784),(1136,9445818464105330507945),(1137,5132068656567198261872026636910624),(1138,92368976642100),(1139,1004356049392238624),(1140,9445872508951536042172),(1141,1143996227424780340),(1142,1080945831702069300),(1143,262470492037476332793191841836),(1144,8560158547195238596753),(1145,1139532216055480348),(1146,77380587633869427754893521),(1147,117110606307475),(1148,9445818439365111021737),(1149,118210855846020),(1150,122106193763037305243140128),(1151,1153060609606778941),(1152,120960709206164),(1153,140200484683926),(1154,140200686010518),(1155,633901773896658352168020648140),(1156,12752068743),(1157,9408978994412616229012),(1158,1153061709319880876),(1159,9445818456959310471328),(1160,1153060607123431581),(1161,8560329707623531487365),(1162,572019281996005438),(1163,139102516822173),(1164,76473450466203453998923912),(1165,127557107761288),(1166,105015844151461),(1167,9445872508950931939516),(1168,9445872508949925167261),(1169,7084410015749225414812),(1170,139100368904340),(1171,9445818463007429730480),(1172,1157564208629153856),(1173,1139534415614607388),(1174,954851638131720256),(1175,963858837386477632),(1176,8892375584755768656008),(1177,8560329674633686073476),(1178,9335178524913900683425),(1179,5192928284428276727195245473341633),(1180,69825498669118),(1181,14161330326),(1182,9335052421375286984858),(1183,9445872513899069808828),(1184,9445872500154973159629),(1185,1085476375002161288),(1186,9445872504003733717197),(1187,1148557008301629628),(1188,1153060607592718397),(1189,1153060604975915181),(1190,77380144857964063808397509),(1191,123705862881296),(1192,1026908685098582116),(1193,77380587588826833874493619),(1194,1040424431178752087),(1195,77380587593332631719485609),(1196,139102919499972),(1197,106115020071048),(1198,118209446723734),(1199,17614319690372888063741565640496234533),(1200,139648111247486),(1201,1085473624411127944),(1202,1153060605781213341),(1203,87970997764241),(1204,10738647185),(1205,17114325164),(1206,92919471251589),(1207,8523143429417253658646),(1208,45633759518740),(1209,609136323133165828765366542398),(1210,69823350833184),(1211,69825498456112),(1212,9445881522749001547998),(1213,743151119899574340),(1214,1044962122311188646),(1215,139100905971886),(1216,11990861078954968186946),(1217,12148048020),(1218,572010484829143110),(1219,69825498578976),(1220,9408979023553701093565),(1221,851216067862069280),(1222,70126147096801536703266948),(1223,139100905914525),(1224,9224480046622621474994),(1225,140204712902849),(1226,8117414157133615865989),(1227,9335047913926496256052),(1228,436895898602479645),(1229,51683154124822),(1230,262474421489161483201370275844),(1231,633901471333153050184327495884),(1232,140204578291884),(1233,508960090515308561),(1234,83021651435585),(1235,1153027620096827559),(1236,508960088569397265),(1237,15369412741),(1238,18777455061154226417482989511427604516),(1239,1044962122311188649),(1240,12617949348),(1241,1040433780048076967),(1242,9445872513896787853405),(1243,99517749108884),(1244,9445818464106471358633),(1245,9408979023553701355727),(1246,23386869886713893319184990618610135456738211954844),(1247,1157565308946219104),(1248,436900846605959197),(1249,633901773564567414845756317716),(1250,77380587593335930254500013),(1251,122602056810528),(1252,121509256011858),(1253,1085495069049110703),(1254,1126004373065261210),(1255,34156250018197383458308128),(1256,9445881522749001547966),(1257,139652338819167),(1258,756683909819277361),(1259,127004935749768),(1260,53332153073696),(1261,72543850968404172227387421),(1262,1144031964371361887),(1263,71335072983970160288530573),(1264,1126035161941188755),(1265,554648220508673327351707992129),(1266,11342708884),(1267,1108007568553975958),(1268,4169450606599229415441),(1269,53332622934081),(1270,69825498677280),(1272,1157564200911634496),(1273,69827176415297),(1274,69827176357953),(1275,486445941139071012),(1276,468429892288651341),(1277,74357129206533206764601396),(1278,495453140528291910),(1280,1035943924047462534),(1281,572024230469492830),(1282,2292184663457042605729569818902594),(1283,9076811512392852299974),(1284,127008694296791),(1285,1108003719121903763),(1286,135254360244371),(1287,14430027923),(1288,572019282331623472),(1289,1148555359034204353),(1291,572019281996005441),(1292,314470321470415540720478142508),(1293,1148541615004549255),(1296,9445872497404247613597),(1298,752161617890566242),(1299,108307734503444),(1300,99517749002373),(1301,1148555359906676908),(1302,9335137999112310849705),(1303,1153045214430601376),(1304,1153060607928934560),(1305,9445818456958974943392),(1306,10738704517),(1308,34156176262752335741722694),(1309,10738647173),(1310,9445602264932722991264),(1312,1153054008711544992),(1313,127006345150639),(1314,1153027620096704657),(1315,140200686010534),(1316,103366240837765),(1318,9445872513900143747260),(1320,9076843046387410083975),(1321,122060220448918),(1322,117112082825397),(1326,103366241173651),(1327,118211795779765),(1330,38387564205356127059894354),(1331,127005539614855),(1332,9372053980518049562772),(1333,633902378470293669817414828225),(1334,9445881521099733713007),(1335,135255970693295),(1336,1153061709319389359),(1337,135252078354582),(1338,1153061709118423233),(1339,495453140528439334),(1340,1044962121102721159),(1341,1148541614467727510),(1342,9408947460968484798633),(1343,77380587633869427754893516),(1344,32040223973969267557703684),(1345,9408965512753543241791),(1346,1153027619224289430),(1347,11342610455),(1349,9076883578782177681577),(1350,5131994380165357688429141639807056),(1351,109407715909714),(1352,1153061709319479477),(1353,1148550411634352305),(1354,8117526753722108256404),(1355,117110136438931),(1356,1085494518890414216),(1357,1139534415078768788),(1358,139101174472878),(1359,1135011022027219100),(1360,77380587588826834210037908),(1361,9076870068535266418886),(1362,959382179284066437),(1363,7674728314962767921174),(1364,77380661402831873436532908),(1365,32040297760945562395926534),(1366,77380587570812985120686244),(1367,8855301951524280041616),(1368,8560316187477793742984),(1369,69823350931488),(1370,292763116058705949),(1371,1148557007965921437),(1372,1085481872694517896),(1373,9445881522749001294014),(1374,571992890360987677),(1375,9445818460806728515759),(1376,8855473082259450224692),(1377,508942496181780497),(1378,127553483374724),(1379,2150158270771006118245676999884844),(1380,99517144924293),(1381,1080989266974941236),(1382,1144046262049292393),(1383,138554573095017),(1385,950352440175247492),(1386,59380540940324),(1387,959382732328190084),(1388,990909028157669508),(1390,77078356133923176916361426),(1391,572019281995948097),(1392,11275526276),(1394,1153060605781156000),(1396,103366241173637),(1397,77380587534764394274947232),(1398,1747442840008957956),(1399,1080994217999302821),(1400,1080994217999442085),(1401,633899657538392573543294845096),(1402,9445881522749001416894),(1403,77380587534779238151790760),(1404,123314603042287727034376258),(1405,4169459613798752714829),(1406,1130538760830238870),(1407,1144034165945630846),(1408,572010485097168925),(1409,572010485097603104),(1410,9445881522747390746814),(1411,1080994217999442092),(1412,1008892638194090080),(1414,122604070322238),(1415,936862535100989575),(1416,140202162667727),(1417,139102516822221),(1418,14430027942),(1419,981897982156210240),(1420,121502545199136),(1421,1080995317645164711),(1422,9482765963555997745204),(1423,1067415241476603984),(1424,508960089911697440),(1425,118208238633095),(1426,138548599734404),(1428,69827176046639),(1429,1310855),(1430,69825296998447),(1431,1148557009039663292),(1432,33853944744784538091667500),(1433,127008492937429),(1434,8523702366),(1435,9408979023553701462238),(1436,58830852235300),(1437,9408979020803647135934),(1438,633902076238793720267974336726),(1439,1459212464192790532),(1440,4362461201),(1441,3837386691975785865248),(1442,139101174407316),(1443,77380661380308928101482672),(1444,486445941273698372),(1445,139101174407332),(1446,16912670852),(1447,69825297129531),(1448,9445872513899808006341),(1449,141295700803648),(1451,127557309087879),(1452,1148550411634622679),(1453,105016044560416),(1454,1148557009375445173),(1455,108312969494662),(1457,127008023158934),(1458,118210252152982),(1459,1148550411634532521),(1461,14905446628856040955950),(1462,968382782878433412),(1463,633902378470248625024578281678),(1464,58830852235332),(1465,69826370846779),(1466,14430134462),(1467,123709689569413),(1468,9445881522748665594029),(1469,9408979020801700782261),(1470,1148557009375428796),(1472,981902929958592644),(1473,12064648055249806393410),(1475,1148557009375109293),(1476,981902380337037398),(1477,1148550411634589911),(1478,14430126215),(1479,132503634845865),(1480,50583642480708),(1481,851279296895164548),(1482,77380587633869978248642737),(1483,1044962121573073032),(1484,1085494518219407496),(1485,15089945617330784911409),(1486,8117526758670581694612),(1487,981897982156251301),(1488,132504104681649),(1489,626467786025566774630070681732),(1490,1080983771162443888),(1491,1044949476517675141),(1492,1044949476047986823),(1493,8560316187477793636484),(1494,1144031959606591520),(1495,127557309087877),(1496,8560316187478465282246),(1497,1080995317645164735),(1499,112713230590085),(1500,1076452127142633573),(1501,14899929223),(1502,139104395731104),(1503,9445881522748665798861),(1504,3837386693622905561120),(1505,1468220762757849127),(1506,968389931717247108),(1507,468430992672694351),(1509,53331683303456),(1511,140202431144134),(1512,1148557009375518901),(1513,1153045214564835488),(1514,92368775749764),(1516,12148015237),(1517,9445872513898734149806),(1519,9335178533710396661980),(1520,1139534415078654100),(1521,9445872513900143747292),(1522,123709689569415),(1523,14429716628),(1524,77380144830940816776732848),(1526,135254830145746),(1527,131956697530473),(1528,9408979023553499766974),(1529,8412674663849934520452),(1530,87971467542661),(1532,116008275746948),(1533,1044961022799421573),(1536,10738630791),(1538,122060220211335),(1539,131952670482535),(1540,131956831748201),(1541,1139516821281767452),(1542,98417566072964),(1543,38387269052944049075036225),(1544,92369514045574),(1545,53332153073729),(1547,1108003720128938134),(1548,869287097865052176),(1549,9076834016644946051240),(1550,1148557007496159389),(1551,33853944744784538091667493),(1552,18611402981157677417001080959583944770),(1554,125908847091925),(1555,9408979023553500029150),(1556,139649251811423),(1557,125908847075538),(1559,8486358055153648713862),(1560,9224480048822248685746),(1561,9445818463007429894320),(1562,42041906563379013144303608042341171345),(1563,1144006672517021758),(1564,1153060606586691772),(1565,508966138433806372),(1566,1153054010859307168),(1568,887312492832915590),(1569,1085495068646211720),(1571,62128917299217),(1572,53332622934045),(1573,53332488675357),(1574,1153054010859307228),(1575,1148557008368713906),(1576,125906229469332),(1577,1013431976714305681),(1580,1148545463832297679),(1581,9445881521099398504670),(1583,9445881516150522241214),(1584,981901280825409620),(1585,382841706011574301),(1586,9445872508950931742893),(1587,981890832444645522),(1588,1040449725517054102),(1589,1144037465621381325),(1592,11342626964),(1593,125908377288852),(1594,1144046262788145329),(1596,9335178530960543547549),(1597,9408979018054733668509),(1598,9445746397715132317841),(1599,1108003719927685270),(1600,117112082899092),(1602,127006345224358),(1603,1108007568553951367),(1604,1080994217999245484),(1605,15089914069593136472110),(1606,981897982156111924),(1608,292763116192899092),(1609,139102651064525),(1610,139102651064477),(1611,1085495067438252168),(1613,127554691563655),(1615,1139534415682830529),(1616,1144032512986611838),(1617,125908847075476),(1618,125908847075509),(1619,118209647952019),(1620,9445881507354093740240),(1621,127557309087889),(1622,77380144857966262831538351),(1623,127006345150630),(1625,631425893006340754539971584148),(1626,1139534415481462938),(1627,47834460635158),(1628,9335137994716412084412),(1629,9408852908469007302810),(1631,954862087519248519),(1632,114362498449541),(1633,1108007568822427783),(1634,8560158547195238596744),(1637,123708011348104),(1640,77380144848956864486310063),(1641,436884902144081949),(1642,1004416529646256264),(1643,968387732627292295),(1644,1148557009375502556),(1645,69823350874141),(1646,53332488675360),(1648,69825498456124),(1649,120960709206197),(1650,140200685912214),(1651,436899746758762513),(1652,1139534415078768836),(1653,1148557009039925468),(1654,1148557009039925461),(1655,9408911461862038323398),(1657,71335183677961894102401192),(1659,54406975053911631593898016),(1666,14899929286),(1667,1008926177124515936),(1671,135254360342726),(1673,1035947774888738918),(1674,1040445876421034153),(1675,140202833797318),(1676,116010624778388),(1679,125908511531156),(1681,76473781971626089083576337),(1682,508960090515283985),(1683,1004372544080191591),(1684,117110136447136),(1687,8560081978854747472005),(1688,135252682432678),(1690,1153027620231053457),(1691,9445818463006959730857),(1692,139105066983581),(1693,468430992873914404),(1694,77380587633869427217891501),(1696,53332622811168),(1697,1044931881915711623),(1698,127555161366663),(1699,1080990362929848399),(1700,21103746035597721608254844369900052517),(1701,83019436843090),(1702,12876304794493026664514),(1703,2150165702038314504837535380291612),(1704,152464114477142015958780054190553332850734),(1705,132506252247209),(1710,8892402627796626940069),(1711,3910970977696532979718),(1712,9445872508952140120269),(1714,77378373754336014173970577),(1715,1108007568553951379),(1716,14899929235),(1718,633901773380077451713015414940),(1719,995408230879887496),(1720,959382183109771397),(1722,1153060608667254963),(1724,864795044384989340),(1725,8560329705974398263431),(1726,9408979020801700700329),(1728,108312633868421),(1729,14765695109),(1730,990909029970133125),(1733,589329282504707858800415850583),(1734,1148557006153785504),(1735,130857387729065),(1739,135254360080550),(1742,10738622600),(1744,508960090381090833),(1745,436895898468089885),(1746,436895898468065297),(1748,1013427027099844741),(1751,117108726890629),(1756,959376132037197956),(1757,720662262109503621),(1759,121502545084448),(1760,106112939597960),(1763,69823350833181),(1764,118211795378312),(1766,14429716616),(1767,7342511288951002693766),(1768,1026937825176912004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720462 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17dc34483231379 0x19c428389d1098e 0x271620089c4937b 0x2f8c378867306e9) (w 0x27be3398be28de3 0x225453f83e308ed 0x5e420849ff8ce2 0x2876328846e942b)) (q (w 0x270e23a80bf1385 0x2e450fc40d0c65 0x13a423a40b9884e 0x25ac4de44e98ace) (w 0x27144bc4a238cc2 0x27162fa8661121a 0x32ec15f82f705f1 0x28de22684cf0f92))) (q (q (w 0x28da51fc50f18b5 0x133c3cf4a378b92 0x171c51b80550f92 0x133c44a87c88f3f) (w 0x19645ce479f8f3e 0xcca51bc4cf1536 0x1f0c5a4433388f2 0x341c2fc8861108e)) (q (w 0x22442db85c706be 0x99c422889308ee 0x14740f781e91442 0x512199c33308f2) (w 0x69c18f4145953a 0x99c19981bf01c6 0xc7e0e3814503d2 0x23e411e84050649)))) (q (q (q (w 0x99c57281ad003e 0x131c68385f903d2 0x2a74455432589b2 0x13642638d07064a) (w 0xf4c23c8a22864b 0x27145bc433382a2 0x108c1d744059446 0x214423c84048a3b)) (q (w 0xccc2638d0702a2 0x341a199c851177e 0x7d2202c4c709b2 0x19d40ef8b8f19a2) (w 0x21862ce85c10c9e 0x22464018a1b1b71 0x69c13c8c9b0735 0x16840428d8312ae))) (q (q (w 0x9e62678479086a 0x17dc57f844d114d 0x9442d089b903c6 0x78e2678c650e4e) (w 0x11c406a845f06b1 0x360c29181a7089a 0x101c042445f810a 0x1bc2449c4cf189a)) (q (w 0x192c58946f190c2 0xf4c1dd83130a0e 0x2144338847914fe 0x5e444149b98fda) (w 0x133c07289fe938b 0x5c1ad8ce89443 0x143c50d83750022 0x33b42e684cf193e))))) (q (q (q (q (w 0x541ab846e9437 0x194407180d50f56 0x1b445508545167a 0x33a368c4cf02f2) (w 0xe5c2c147ab82f2 0x23d20dec5ff037a 0x19c426789c51436 0x4144918902872f)) (q (w 0x254c4ff854501be 0xf4c4688a210bff 0x254e267867111ea 0x1b424e2c4210a75) (w 0x14ea50dc4cf0f56 0x28543f84a4b8856 0x295e0498632949f 0x4dc4918d791175))) (q (q (w 0x296626788d107a6 0x1c9a375c5150dd5 0x1a0c3dd472798ca 0x17244864a5b8642) (w 0x2ef2530c2c71196 0x5d43b74a6382ea 0x2a6e25c85329513 0x9ec55982c70391)) (q (w 0x2b4634187c88393 0x11c4086844f17f1 0x28043d2873695b7 0xd0c57085eb0372) (w 0xc5412a8bbd1b06 0x14b425687b1028a 0x2ef22f5cad109ea 0x17ae3d885eb02a6)))) (q (q (q (w 0x37423d2cd8315b5 0x17ac3dd4a019b06 0xc744da852c8bd7 0x11e44de815f09ee) (w 0x1f2433086710642 0x15344c88506936b 0x198413d8bd112d6 0x1f244da8671170e)) (q (w 0x25224c8c5eb08f2 0x158c67089f509ba 0x2b545a1895e8ac7 0x12b450049498a92) (w 0x24443b981650a5a 0x26442b184f50f5e 0x19844de45638bd6 0x20622f5c32108f2))) (q (q (w 0x11524afc27b134a 0x3944af44558b2a 0x158e2b187ba92bf 0x26463d88a5b0f91) (w 0xbb4174836f09d1 0x2f8c474864f0ca2 0x12b462444e98b82 0x264427a84e9136b)) (q (w 0x17043d880c10ee6 0xdbc4e144e98ac6 0x11d24c8cbe30ca2 0x1ebc1b78aad052e) (w 0x23a45f186510b82 0x158c27485b51322 0x95e12b81f4852f 0x260214bc2970f75)))))) (q (q (q (q (q (w 0x14b42988b3f0962 0x15640c683d909d6 0x1efc2a48ad51686 0x1ebc17782910ee6) (w 0x1ef43e087b10f92 0x16dc5f780010f66 0x13a610a85d30796 0xbbc2b1c1590ee5)) (q (w 0x13a627485d38f62 0x26063d8801f1a69 0x268c16e875504be 0x85427a87c50f62) (w 0x152274c5d309d2 0x1a1432886731626 0x39423b44e989d2 0x13a417487b09323))) (q (q (w 0x5d401044e9852e 0x1d54209825f011a 0x270e1db89a30a62 0x97c04684250041) (w 0x270c0a981630eaa 0x3041768a9d0ee6 0x13d41db87c50f62 0x19ec33886750f92)) (q (w 0xa5c27483b714fe 0x1aa42758c488183 0x8218cc3190c02 0x104c3aa825f011a) (w 0x14b4294815302c6 0xbb454e831913ba 0x1ec4055877305ba 0x136426e84ad08f2)))) (q (q (q (w 0x312a046c0c10043 0x30744528773095a 0x97e0ba83b28183 0x58c18cc6ff0ee5) (w 0x97c3aa89a302a6 0x19a434b83010f8a 0x3044ee87c90d12 0x158c296425f88f2)) (q (w 0x277412f84ad09ba 0x23423c87b10182 0x2a3c1d4408d852e 0x97e589806d087e) (w 0x19c444a8a7f07c6 0xcbc3e287c913aa 0x1a9a1d9c5310826 0xecc33884eb0cc2))) (q (q (w 0xece19483010f92 0x13a620a84b1158d 0xa5c04682c70765 0x2342da808d02be) (w 0x183c27f87208767 0x243e2832f11fa 0x2cd41a885311a82 0xb1c1d9815f09ea)) (q (w 0x1a221a8c297011a 0x26121d9c6710b6a 0x23bc01c8447007a 0x7d40fb86e7060a) (w 0x17643df8d8b0376 0x1a5c3498a030602 0xf1c32986690cea 0x11a4004868906c6))))) (q (q (q (q (w 0x14b42988d41095a 0xe65a787c10f66 0xe40a981650631 0x1f141d987c913ba) (w 0x2341a88bef08f2 0x2fc14a408d852e 0x92c22681f908ea 0x1764300861500aa)) (q (w 0x2be41b78703121a 0x14b429884b10836 0x16dc10d87c10f66 0xf6218cc8950b9a) (w 0x301c010831909d6 0xcdc3b987af0f7e 0x2a7417782ed05d2 0xb1c3e287b10f92))) (q (q (w 0xc661e186d48043 0x174c04682970041 0x1ec406087c88043 0xd4603683a88183) (w 0x3021b1c1590f1d 0x1b41d840218042 0x1d5412989808183 0xbb454e84f51346)) (q (w 0xbbc3b981590f62 0x1e2a129c7c50f62 0x18ec53243c382b2 0x10fc6a543d99406) (w 0x8414b825288d3 0x12b450e868884a7 0x11d627a836f0a5a 0x861298021011a)))) (q (q (q (w 0x73a2b1c7790fbd 0x54c4098a4509ba 0x6f60de80148ba7 0x1ec401082530ba5) (w 0x94e14b87c48043 0x1cdc1d4838b00a9 0x360c036825f12b2 0x12b4209836f069a)) (q (w 0x13dc12fc52d0a62 0x84046832f13aa 0x840af8253058e 0xb5e48882d68ba7) (w 0x174c01083b30f91 0x57c27a80388767 0x59416b87728073 0x301c3df847502a6))) (q (q (w 0x174c12983b30072 0x1eec14b808d0042 0x299423d88c48043 0x237201cc5db0b0e) (w 0x1d540ba806d1b06 0x564298408d8836 0x11e44ee87b1011a 0x11e435989dd136a)) (q (w 0x843d886bd0f8a 0x34e463c408d8a4a 0x137406f816b0cde 0x2343b9825385de) (w 0x149401087b10d7a 0x14b42748530811b 0x1f043d982d79a82 0x90c12384f702ca))))))) (q (q (q (q (q (q (w 0x1ebc1688ab50652 0x8435787c502ca 0x2343e48a010a4a 0x11d637e829a8767) (w 0x11ee3d788e504f6 0xca41828245083d 0x1c8423d82d1065e 0x3504298860b0012)) (q (w 0x1a3c27a8b010d8e 0x149401080010766 0x59419087c10f66 0x91604685b5011a) (w 0x353a182c4191535 0x14b4298800910ae 0x1f043d980011a82 0x8435789dd0f92))) (q (q (w 0x2340af84790a4a 0x3c40a04009848a 0x1ebc16384f70f4a 0x37c0b48cb3186a) (w 0x1d54122877309ba 0xc8436386711a46 0x2343e285250042 0x12fa004c00917de)) (q (w 0x11a43d2408d9a9a 0x94c3c1414188e2 0x12e429442458fde 0xdfc45143b38832) (w 0x2cd4438447b8bba 0x12fe0b481408973 0x37c60984170ede 0x1d52274c78f09ba)))) (q (q (q (w 0x277400489a304be 0x1af43e284790d66 0x97e29280210f62 0xdbc6528d831745) (w 0x120401e8aaa8b6b 0x1acc438403d88fe 0x37c23b45d38fe6 0x137406f81408d4f)) (q (w 0x10bc21280548283 0x5640a087728dab 0x11e43d886b313ba 0x97c0a985250042) (w 0x13b4258852c8283 0x1d6c20d874c84bf 0xdf41d4806d00ba 0x10fc4c6847f0b36))) (q (q (w 0x104c6c18c2b194a 0xdbc2968531095a 0x57c00484f7069a 0x37c65140098282) (w 0x12c63bc87d88283 0x1b9e35e83210d05 0xd8e0a98d8d06c5 0xa5414680c50c81)) (q (w 0x23bc38882cd0312 0x31658087250e42 0x514166c1ad0e35 0x298c0e7852d095a) (w 0x2435e826712ca 0x1bfe49b88768c83 0x106c57289371511 0x370237fc5250dfe))))) (q (q (q (q (w 0x1c46c1876f12c2 0x1bfc3598b530836 0x11e4298852d095a 0x241b180090642) (w 0xc3c34c436384a6 0x218c06285e7061f 0x2cd442c8955061a 0x8dc54e40c59a82)) (q (w 0x5d4053834b0692 0x1d9211bc26500d6 0x268c3b189550072 0x2f4062878a8dff) (w 0x1c0e6c18950818b 0x1a4c1b2860d0ab1 0x190c31d863f1132 0x2c0437d870f007a))) (q (q (w 0xf66a08531166a 0xf41b2c9550f09 0x1ac0ba87030072 0x14b425680c50dfe) (w 0xd9201ec0bd0936 0xf0c0ac82450072 0x241908001007a 0xf6320836304a6)) (q (w 0x1f5c01c89550961 0x19041b1803d0ac6 0xf60048525038e 0x1a0a062c0d50e95) (w 0x91630587fb16a6 0x61c03885a103b5 0x1abc2f5425395aa 0x217a1b1c52510ba)))) (q (q (q (w 0x15621b2c8710f36 0x3d431f80050e2a 0xfc4242847f01e6 0xd8c12983651aa2) (w 0x2400083030e7a 0x14c4143860b017a 0x87c11f825f1a82 0xb441948301156a)) (q (w 0x2cfa002c03d048a 0x1bec59c8b71031a 0x25aa079c5491686 0x21741b186af07a6) (w 0x1ccc38980f281eb 0x2ae2079c0970e62 0x11fc1be818d80e2 0x2400080f3088e))) (q (q (w 0x104c6a0852d017a 0x7f44fb40f38a62 0x1b3c19782db0312 0xc1c181836516d6) (w 0x94e39487310602 0x2df425c84e91a9d 0x25c1298329058e 0x350429880bd0002)) (q (w 0x14b425680f501e6 0xf41228005050e 0x219c17a8b7c812f 0x11fc078837d044a) (w 0x3cc04b84470902 0xf4122800901ea 0x1429684ad050e 0x1601e824502be)))))) (q (q (q (q (q (w 0x1f8c35783d31445 0x1abc2fb88e0812f 0x20c40c40f384a2 0x39413e80f304f6) (w 0x14b420984ad012e 0x57c29284790a62 0xf40048245000a 0x15742238d48800b)) (q (w 0xd7c2a4847f1146 0xebc1d887f106fa 0x1fbc03885a112aa 0x14c42098d41017a) (w 0xc2c49c808c812f 0x2f4186809719b6 0x3504296849b166a 0x3ce0728918812f))) (q (q (w 0x3d63e580710b42 0x25dc49c8b2d1aa1 0x3d459a830d0616 0x126c2988d41012e) (w 0xf405e80090002 0x1d1a002c0050c16 0x27945958d9d01c6 0x25e0a9815f00e2)) (q (w 0x1601e8009000a 0xd7c12d81f30ab9 0x242423787fb12d6 0x2b4c01c85490366) (w 0x1dac06a87f10e8e 0x106c40587590222 0x1fbc3fb80711b06 0x1d342ef88628073)))) (q (q (q (w 0x1cf44848d831292 0x3d605e885910d2 0x2ce4061807103e5 0x105412388ef10aa) (w 0x87c180830301ea 0xb4455a8329047e 0x3ec08840f5817a 0x1f7c4768d8315b2)) (q (w 0x11a408841f380e2 0x14b4256807108e2 0x88416942258012 0xc043ec8329065a) (w 0x1f3c39089090b02 0x38c06a87d70fb6 0x7cc20a822501ca 0x350405e825f01ea))) (q (q (w 0x14c429684ad0072 0x4004803d000a 0x11dc410811081eb 0x1e2c6c180df0443) (w 0x12fc3b3422580e2 0x2a1c24042458f0e 0x2f4122808d088e 0x2d243c2408d895a)) (q (w 0x23543c182870b02 0x11bc196835f0c22 0x242407d8ad30602 0x38c06a80df0032) (w 0x89420a841b011a 0x14b42568d410a62 0x14b4256803901ea 0xf400480010a62))))) (q (q (q (q (w 0x2401e8097000a 0xdbc2cf83b0800b 0xf6209803980e2 0x14a2046c0090a62) (w 0x1c2a01ec4ad007a 0xe42178959084a 0x1204bc75106de 0x50404b408d811a)) (q (w 0x2340ac803d02ba 0x62002c009000a 0x38c06f8b2b02b2 0x54c03889e51b3a) (w 0x169c2d4846a807b 0x1627b8004811b 0x1c8a04bc4d9162d 0x167c11540f58caa))) (q (q (w 0xbcc53e897e8283 0x32ba115c66104f6 0xc044de424592d6 0x19fc35e88f884a7) (w 0x64412242d385d2 0xdbc10683ac848b 0x8364898071069a 0xb6e2c2858d0fde)) (q (w 0x293425682c711a5 0xbd633885c119b2 0xf6c2b043638d5e 0x3941b3436587be) (w 0xb6e16d87f686cf 0x6c40ec824f02f9 0x1c44f280eb04fa 0x16243f741b181ca)))) (q (q (q (w 0x3d4589424f8fe2 0xeb41ff839b002a 0xdbc038803912b2 0x2423c817301eb) (w 0x18ba1e1c0050b0a 0x2a7451688ab0126 0x99c35e86e7035a 0x1614127807112c6)) (q (w 0x11e407a8009000a 0xf6e00285850012 0x2d7c6c18959012d 0x1c6c4eb85810e8e) (w 0x177c03883670dee 0x25e00483db036a 0x152c48980cd0ac1 0xf6c04b80cd8b82))) (q (q (w 0x25e00285850012 0xc8423c82530651 0x23ca129c6af0cc2 0xb4453086890bea) (w 0x19c43578253058e 0x326c12e81a684a7 0x3541ab83679a8a 0x104c6c182210762)) (q (w 0x13d42968531095a 0x149424f82530472 0xf403880970b0a 0x1c40798009000a) (w 0xf600285850012 0xa52079c01106b5 0x11e407a425385a2 0x2401e80050b0a)))))))) (q (q (q (q (q (q (q (w 0x279426e817c807b 0x78449980e31b06 0x161429285df0b02 0x6d404b8321000a) (w 0x2e520f0c009007a 0x246406b84450c42 0x10408c852103b2 0x4ac3328933009e)) (q (w 0x6d413d8caf016a 0x2a2c1cf8472816b 0x113c06c891904fa 0x78444e8665016a) (w 0x25c19080050b0a 0xf40668009007a 0xf600285850012 0x25e3fb858b0fe1))) (q (q (w 0x321205ac03d0785 0x1c4066ccc50622 0x240da858505b6 0x35e01e8005016a) (w 0x64c0bf83791599 0x1c42c0814d1266 0x2429285df0362 0xf400280b50b0a)) (q (w 0x2d410680d70642 0x1600480050b0a 0x1f22004ca150f61 0x1eea01ec79f11a2) (w 0x2414b40b5800a 0x148a06bc0051252 0x200c2268b570716 0x10d407288a7100e)))) (q (q (q (w 0x46635d84cf189a 0xf20a6c0e5146d 0x2aca01ec6bb099e 0xf40a9817f8d46) (w 0xc8426786bb11be 0x6c626782d4807b 0x2d406b814d0079 0x1b441b78958807b)) (q (w 0x1eac518839700aa 0x35e26786bf02f2 0x23d43258a590a89 0x1ac456e89ff1442) (w 0x1f220a6c4cf0ce2 0x1ec43e2814d15be 0xf400287bb01ae 0xc0448a41e188f2))) (q (q (w 0x13ac35882b30f92 0x14f42a2804f00a2 0x1dcc02e89db0752 0x192c32c835b17ca) (w 0xd344ac86a70f5e 0x7841b78ca51856 0x11e46c180d70f62 0x1eec267803d0f8a)) (q (w 0xc7a01ec7bf000a 0x143f68929064a 0xc0448481be81af 0x78628489150442) (w 0x1406b884d1372 0xa5c0f089f0852f 0x360c00280d7109a 0x6244d641e180e2))))) (q (q (q (q (w 0xc341c082231abe 0x161c53b84ff122a 0x6262a485db0a12 0x21240c480bb10a1) (w 0x1f541f7884d108a 0x88e0028405038e 0xfbc111818913e1 0x35c42681e1080a)) (q (w 0x21143f681c70faa 0xf400288490f86 0x224422f41e1817a 0x360c08c8957080e) (w 0x10d40d88c4d010a 0x24a426784790b42 0x78401e81b1800a 0x1eac1cb8a1a8447))) (q (q (w 0x62214bc4cf0d7e 0x1fbc3fb87f308f6 0x62623c82970ff6 0x19641af897b102d) (w 0x6243e588a71322 0xa5c3f7814d0a92 0x78426780bd08f2 0xca20c4c22302e6)) (q (w 0x1a8c0d9832f0396 0x44c05f81bf02a6 0x16840388d830442 0x1e020e5c005134a) (w 0x72c26e81e199b6 0x65c56c41cb800a 0x2afc0d781e5080a 0x9f412885a100e2)))) (q (q (q (w 0x140e587d501ca 0x8841b381be835f 0x72e03885a11b06 0x1419081af0665) (w 0x10142368c96835f 0x168403881cb0222 0x6bc39d89a5050e 0x257c3ea41cb800a)) (q (w 0x140d7873b0396 0x72e16887a2835f 0xc7419181e58f02 0x1f5428d85070602) (w 0x11e433881510cc2 0x2b7c4284223800a 0x6240d7884d0446 0x2a9a111c005007a))) (q (q (w 0x11cc0be843f084a 0xdc407884dd080a 0x1ed44f281111b06 0x6fe0388005037e) (w 0x2b4c180891703c9 0x6fc006890901f6 0x54433087d513c2 0x153411186c70ce2)) (q (w 0x62400281af0642 0x224c13c4151807a 0x224c0f141af8d76 0x2120d7c1af0d76) (w 0x5fa0dfcc4d0412 0x10440a986bb099e 0x46422f417f8312 0x2140df89570716)))))) (q (q (q (q (q (w 0x133c2d08435189a 0x5fc0d741198d76 0x201a0bfc151007a 0x133c4848d83018a) (w 0x1d4c4b6874a837f 0x72c3c783d502da 0x20c325814883c7 0x133c3f188eb114e)) (q (w 0x78c18081be8107 0x40a688770106 0x5440c48321007a 0x336c112408382fe) (w 0x133c0008adf03e6 0x62401e817f0106 0x10b4008408382a2 0x1bc45ef414d8846))) (q (q (w 0x167c07a4151899e 0xf4041847902ff 0x54635d81508107 0x1fc4527817f052d) (w 0x14423803d08f2 0x1ac44a941898106 0x219c0d7c1af037f 0x20c0028847007a)) (q (w 0x1e620f1c1890642 0xf540b6875312da 0x218c0c48cdb0f0a 0x211c0f1868f0232) (w 0x20c23c803d000a 0x19640a984748233 0x1f6407288a71a52 0x133c01e81e30232)))) (q (q (q (w 0x6240028083108e 0xf623c803d02fe 0x11e442889f1126d 0x1405a87ed01ae) (w 0x46618889cc8107 0x71c041868f00a5 0x143f6803d01ae 0x55c0e44053816a)) (q (w 0x9cc032813e8107 0x2424657823f0f6a 0x72c0ab8301156a 0x14c16881b50bbe) (w 0x143ea803d016a 0x278c6c187b481af 0x37c45685df137e 0x214406b878109ba))) (q (q (w 0xf400280b500a6 0x35c34783f881af 0xa6206bc005007a 0x6d413d822b048a) (w 0x2d4002803d10a2 0x35c029808301ae 0x14c075878080a7 0x1ec2029c00501ae)) (q (w 0x14c23c8009052e 0x1ac4347879e8013 0x20e02984cf11a2 0x85404188f50bfd) (w 0x19c467686b111a2 0xf42678005024e 0x26004832100a6 0xa5c3e581bf06a5))))) (q (q (q (q (w 0xf400284790362 0x6ba041c00900a6 0x141fc80530d1e 0x20c1908009007a) (w 0xb8c4018522800b 0x2626786bb189a 0x20e3458aef053d 0x20c40381bd12fd)) (q (w 0x195422683690012 0x2f8432586510cb2 0xf423c80e5114e 0x160298005099e) (w 0x1d42da867d0041 0x8342a5836f0ac2 0x26002803d0b22 0xf42c8820d0169))) (q (q (w 0xe441d34021800a 0x256406c835b17ca 0x842678a951856 0x8342e78009033e) (w 0x20441b785910ac2 0x1601e80050a96 0x20ea004c2d119c1 0x21c442f886916ce)) (q (w 0x3fc46140218f82 0x1944289848a807b 0x21b2029c6671426 0x217c33385ef184e) (w 0x15fa03ac8710a26 0x1f02041c38d0b32 0x20ec42f88550302 0x104c1c68d14816b)))) (q (q (q (w 0xd7c42f8075011a 0x1bc440407596e2 0x104c20d8767071a 0x21b40958869011a) (w 0x2dc41af80751092 0x2d441d88710f82 0x1634010407590be 0x212a010c075016a)) (q (w 0x187c58d407580ce 0xc5c5f880bb0552 0x23643887f30ba6 0x134c00a80110e69) (w 0x199c6b4846717b6 0xc742898b050ce2 0x309c3588b050812 0x2d608b85130cce))) (q (q (w 0x2de206bc44b0915 0xaa2075c329058e 0x215208bc67105fa 0x15c43d3858b093a) (w 0x16ac2d481170352 0x57c19e87f2822f 0x2c6408b412782a6 0x45e09384eb01fe)) (q (w 0x21a4154858b1449 0x16a408b86af0d42 0x2c5208bc0ff0b56 0x1f042b780c306fa) (w 0x16ac2d488690b16 0x25ac09380ea8187 0x30c3578b3b0602 0x15ac07f808d022e))))))) (q (q (q (q (q (q (w 0x2122046c8710cce 0x3fc438808d016a 0x8641d802110da 0xab432c84eb091d) (w 0x1a3c25c80ff0cce 0x2341808694811b 0x1a62046c5a90b5a 0xaa4529830109d6)) (q (w 0x30e2f88aa2816b 0x8641d808d0041 0x118a046cbaf06ad 0x205442d40eb92e2) (w 0x22e208bc84f1062 0x28f2093cbc707e6 0x1ac45b7412b8462 0xafc09a8120827f))) (q (q (w 0x23d205bc689016e 0x130c33984351856 0xb1c1974135889a 0xafc099811082ff) (w 0x2dc24683a10d12 0x14fc29d8673196a 0x15f43dc40b78986 0x34f415f812105f2)) (q (w 0xeec190868911ea 0x40b684c30ce6 0x25d44214121886a 0x4ce00082bb15ea) (w 0x4cc17c843b0f71 0x192c34488f51a7a 0x20fc12481210956 0xeec190816d016e)))) (q (q (q (w 0x429f81530ce6 0x486261853b086a 0x14fc29280b7125d 0x48600081210986) (w 0x10dc09080b70ebd 0x2de00084c30a76 0x4863f480050fd5 0x1f42099c43b0f6d)) (q (w 0x924099877d156a 0x19cc47a816d125a 0x1d7429f81530a4a 0x10d421b8135105e) (w 0x2de05b84c30a76 0x4d635f81338a1a 0x6263e880010fa5 0x40d7c0050f6d))) (q (q (w 0x29d20dec7b90363 0x43a241bf8a1e 0x2b943dc41c9800a 0x78e0bc81350d7e) (w 0x5e40f18ae50361 0x7c1a241b18d7e 0x6765a582e9033a 0x27120f1c3870915)) (q (w 0xcfc34a41e58a22 0x43dc41f38bb6 0x78e28881e28447 0xb1c54e821b00e5) (w 0x35a45d7835a80e7 0x10841c381e31776 0x2f4a10dc5110cce 0x28c402a82258a22))))) (q (q (q (q (w 0xd5c5c085ae8457 0x5c0088ba51a26 0x3240394231802a 0x1f4c3af83ef02aa) (w 0x2a1407f8b890efe 0x6c40bd83a5153a 0x5e435f8a31017a 0x401084d7095a)) (q (w 0x1cc26787b680e7 0x1ce0bc86bf033a 0x43c51d801701dd 0x5560bc80ff044a) (w 0x5540bdc2230f6d 0x133c0d88a3109ae 0x5e435f807315d6 0x1ce0bc86bf15ca))) (q (q (w 0x2e240aac6671a1d 0xd6c6748c610002 0x5c008835706b2 0x2cac5188073019e) (w 0x1ce0bc81b10d7e 0x33e5c4800118c1 0x198c24586550b05 0x6c632f8c26833b)) (q (w 0x742111c51118f9 0x4ac02a8071049a 0x5e411281331462 0x4cc115412b8d7e) (w 0xd52115c1790d7e 0x9dc12c80ef1166 0x2a741a5822b13ca 0xd6c1ab8ce91702)))) (q (q (q (w 0x28c40088015002e 0x1afc0bc82250266 0x9344b280ee8457 0x5e435f89e504ee) (w 0xba448e8344848b 0x4ac12281a1107a 0x33a411581e903de 0x5400b835b06ae)) (q (w 0x28c411281330022 0x2bf2095c1790d7e 0x129428f41a18c8e 0x1a620f7c48d0922) (w 0x2e02115c4f90bc2 0x91650589e70942 0x9e62fd839319dd 0x9f6081810106ad))) (q (q (w 0x7b632f851303d9 0x1a3434586710d8d 0xa660368756852f 0xa7e1ba84cd08dd) (w 0x19443348b0d091d 0xd6c24542bf8c8e 0x2c3f542d586b2 0x2bea17cc12105b7)) (q (w 0xa045d042fd8832 0xc7e60d8349063b 0x75c64d80651265 0x2092191c5df036a) (w 0x3232192c001000a 0x232199c5190a2e 0x198c0c183a708fa 0x140c4408d871a)))))) (q (q (q (q (q (w 0x144c0d843538fa6 0xd562d087368363 0x29321b3c5cd0acd 0x28ba1bcc6710d5e) (w 0x144c2a14381899a 0x1c0412543978d72 0x2f0c2b7424b8dea 0x134423b439f8ae2)) (q (w 0xd6c1ac8d0e8743 0x1e621e1c65f074b 0x13ac1d28663122a 0xb521d2c3c30e96) (w 0x1d2c18583a50cce 0x8d430342d58786 0xe7a1d2c57f0af2 0xf5639283c38e32))) (q (q (w 0x2c5a1edc51f0929 0xf141df82d50256 0xf6a1f9c7490772 0x1a3c1ad835901fe) (w 0x199c1f983c5077e 0x106c1a8875a87b7 0xd461ac83570826 0x1c2c35980e70e6d)) (q (w 0x2c5c29484b70e92 0x341c1a884eb05aa 0xefc1ed874b0a26 0x1c2a073c3c50772) (w 0x12b40ac8477058a 0x13ac1ab85290a62 0x1d2c2898d0706a2 0xf141dc83bf07b6)))) (q (q (q (w 0xd6424580e70e8a 0xf6c3a5865f06b6 0x2e240e4874881cf 0xee41df83c501ce) (w 0x7262868c8681cf 0x11ca05bc6b1016d 0x3843a742c581c6 0x3ec3a7435181a6)) (q (w 0x15c3a743db81ee 0x1943a7405780c2 0x4407343f380b6 0x2f9400b8405974a) (w 0xe4c06144078856 0x81410881dc8187 0xcc195441183d2 0x10ee1ee843c8657))) (q (q (w 0x111e3ee828103e9 0x1d2a227ccd50919 0xbc225834d171a 0x21e222fc8331a3e) (w 0x1d2c057824509b2 0x9162258667171a 0x11a6204840d0919 0x11ae26d84c90021)) (q (w 0x11d63318393140d 0x8e643382391a75 0x11ee42e84a11666 0x11f642e81870471) (w 0x10341d781c50a41 0x11f459985990802 0x11c423d8b81173e 0xd7c225818706d2))))) (q (q (q (q (w 0xe6406241c58066 0xcc22586630922 0x21740c38239038a 0x20cc22f87c906be) (w 0x11ca062c0331942 0x11ba0e2c44b005e 0x112c0e28473048a 0x14ca062c833018a)) (q (w 0x152c4be41c582b2 0x91600288788473 0x31641980c51086 0x1194231835f0ef5) (w 0x1196286846688bf 0xb1223dc38d0b5d 0x37c1d042c586e2 0xec421585d48743))) (q (q (w 0xd6223ec37310e6 0x1f1a059c02f0166 0x9c56b449b8d56 0xe84600811508e2) (w 0x2d1a013c16d09a2 0x172c49343a18d6a 0xedc1e084e4893b 0x2e041c38010894b)) (q (w 0x1f3c17889b28963 0x35ec33181df0106 0x1ebc001854b028e 0x624041c5851596) (w 0x2ccc00141898c16 0xf7464641df8c16 0x3232178c4a10802 0x10a464644b98982)))) (q (q (q (w 0x135403e44bf8866 0x3e43e7407d8776 0x102c03b44d181fa 0x280a205c067084a) (w 0x1c6438284ef0cd6 0x2d0c1ea44db8e2e 0xf0c37c43d59642 0x1e844878c8c8787)) (q (w 0x12fa274c1331466 0x12fe29f85450a1a 0x131411184d51919 0x3232111c171097e) (w 0x7e461d44bf83ca 0x1eb2262c5bb1422 0x30141ad44d58732 0xe342c387d889df))) (q (q (w 0xa4c1a144ff86fa 0xc741a142938d4a 0x13ac27a89fa863b 0x14260ac87748a0f) (w 0x2fa228dc4db073d 0x2a7444f4521885a 0x56c4ba456184aa 0x28241b48c8c8ac7)) (q (w 0x1606225847508f6 0x309438488c70971 0x12e62258581093e 0x30a14fc29f1919) (w 0xbc41d340c38cc6 0x3092178cb33071a 0x13243ba81631b7e 0x10e42168757191a))))))))) (q (q (q (q (q (q (q (q (w 0xe461287090826 0x309417880030f5e 0x2e62178c58506de 0x57429844c980e2) (w 0x132420984390eae 0x127c3d78b3309d6 0xa7a178c2f11596 0x2b2c0ef84750a1a)) (q (w 0x1f5425c87df0006 0x225a001c44b05e2 0x5746df41df8666 0x108421287d50eae) (w 0x57c299429f8826 0x12b420981c485e3 0xf7464684cb0eea 0xa7e14f87a10faa))) (q (q (w 0x221a23ac66717d9 0xa7c3f044b9911e 0x100c1ff84b8853f 0x132612485628973) (w 0x307a2c0c5db1115 0xd7c2ac855d0c1a 0x35041fa84ad08de 0x1dd40ac85310a5a)) (q (w 0x1f3464a844b0006 0x160e3f083530fae 0x2cc42de85e90c51 0x8ac2f182888b4f) (w 0x15642ae82010b4e 0x8ae2d087ae8403 0x157635789870fc5 0x19322d3c33318b5)))) (q (q (q (w 0x169a2d4c6bd153a 0x19c435785ef1ac2 0x169e1a980830b0a 0x10e43ab815d130d) (w 0x1c41d787d50826 0x1ebc0418585010a 0x169c3f18353071a 0x27bc646449f893e)) (q (w 0x18dc55f829f0b4f 0x15842d5c5a90a42 0x127c2e085850d7a 0x169a2d6c3530106) (w 0x148431b829f0846 0x20c24f85c10b0a 0x59c2ae45a786a6 0x1f2c20984390eae))) (q (q (w 0x20c2d887d50b5a 0x15762d38353093e 0x1f542dac4fd04d9 0x1f8c2d687cb0b62) (w 0x18c42ec85a70d5e 0x20c24f85c10aba 0x4ca2aec58506a6 0x169e1a987d5163a)) (q (w 0x2122e9c3630fc5 0x169c5ef84d30962 0x19d400181890faa 0x20c24f87af171e) (w 0xec2001c55d06a6 0x10b42e1836b039a 0x7364ba85d28313 0x174e258851d1919))))) (q (q (q (q (w 0x1d5c00181670399 0x157411f87af04d2 0x20c24f85ad0f96 0x5f2001c3530b0a) (w 0x174c3e780d108ca 0x62445f881b18e2 0x9a42cd86670502 0x13440388267171e)) (q (w 0x20e2e0835310e6 0x265a0c4c6bd0ac1 0x127e1a98c250e12 0x732041c0830f5d) (w 0x20c2d887d50b36 0x16c40af87d4839b 0xfd42da455d8106 0x35042988b2d1aa2))) (q (q (w 0x182c3ed87cd169e 0xd8c3f18b03039a 0x16c43ea855d0b36 0x73624f87d10106) (w 0xe7a00ec01d1501 0x13f40e643f58bb2 0x1f542ae83630fc6 0x7362cd80830b62)) (q (w 0x7343e586bd0b55 0x20e2e0859b0106 0x1f540e2c4b70389 0x1a2c34283190d7e) (w 0xa7c20987cb0ce6 0x281456087e2839b 0x12dc3ba8c7b06c7 0x57429984b5095e)))) (q (q (q (w 0x108425487570faa 0x32341f78403084a 0x1f7c2a780030f9a 0x30943e884130106) (w 0xc6224fc353053e 0x1f543ab868b1b4a 0x1c8c215842f0c9e 0x104c3e581cd093e)) (q (w 0xd4c14f8c250fa2 0x1dd455b8362839b 0x14cc25a84af096e 0x12a43ab87d502ba) (w 0xfbc20184250842 0x153c00187cd191a 0x1f4420980830fbe 0xd8e1a9829f184a))) (q (q (w 0x127e2ec84a91581 0x2adc3f184fd151a 0x1f2c00187750632 0x71404187df06a6) (w 0x7161a98c250fa2 0xd8c0e281350fa9 0x104c14f81cd07be 0x12fa09ac7cb06a6)) (q (w 0xd4c35f8133128a 0x197c3ca8aba839b 0x1944283852a86c7 0x1a3434288a10632) (w 0x106c14c44bf963e 0x1f7c09a83af097e 0xc3e881cd0faa 0x20c24f87cb184a)))))) (q (q (q (q (q (w 0xd4c1b187e306a6 0x154c3ef43638f96 0x6043d744bf8106 0x32ac3ab41818fb2) (w 0x1acc3f184bf897e 0x4d464684b106c6 0x1f2c1a981cd0faa 0x1fc0d488f086c7)) (q (w 0xbbc16e85db0ae2 0x1f645c981950fc6 0x15a4359802b0d16 0xfb432785470a96) (w 0x1734391836b128a 0xae00180830fbe 0x1f8c03fc4fd1891 0x2dba283c6b305bb))) (q (q (w 0x13ac27e87e30522 0x12dc28381591382 0x30943e880830632 0x602148c7cb06a6) (w 0x13f43498639073e 0x1f6c382871708f2 0x71420c84150f9a 0xa4445287e3093e)) (q (w 0x1f2c00180830fbe 0xd8c1a984970782 0x1f2c0e687d50056 0x197c535402b826a) (w 0x1dd416e81818d66 0xd4c33984cb0942 0x71601584ad0f96 0x151c2a5851b0fb1)))) (q (q (q (w 0x1f3422c84e10e46 0x149400184790fb6 0x105420c8353093e 0xe9a0e6c0830fbe) (w 0xa46649836f0962 0x14cc0b180c10ead 0x4a427081cd06d6 0xa443e88525095a)) (q (w 0x12c425f40c186a6 0xd4c060877509be 0x118400e84628183 0x137c4378774803b) (w 0x19c40c084eb0666 0xa443e880c10fc6 0x4d43e58353038a 0x4ac3ea402b8056))) (q (q (w 0x1f2c1a9802b0183 0x4d62cf87ae8057 0x149c00e402b8056 0x2c841ea8a050c7e) (w 0x115c152865a803b 0x17ec3918c8d08a2 0x12a42a585910afe 0x19c41a9865f071a)) (q (w 0x60634f890282c7 0x17342e783331455 0x176424f87e30ce2 0x1a2a0e2c08306a6) (w 0x13ac25686ad16b6 0x73633885310a66 0xa5c35684ad138d 0xcbc19682c70602))))) (q (q (q (q (w 0xc840e281cd0c1e 0x6c43ea86710cbe 0xd4c2ec849f0fc6 0x57c04187df0056) (w 0x127c3f181b10faa 0x20c01583530bb2 0x30945888996838b 0x720e6c3530896)) (q (w 0x5944e08533082a 0x1f3424b84cb0eea 0x153c1a984790fb6 0xac0e687d1038a) (w 0x58c3ec80830fbe 0x72148c4ad0006 0x2704299841509e2 0x323403d877502ca))) (q (q (w 0x1f6c3e684ad0522 0x1f440e2854f08f2 0x7343388d230eae 0x1f6404187df0056) (w 0xd4c588800302c6 0x13ac49186ac803b 0xfb40b289c10426 0x1ec217868b0eea)) (q (w 0x197c19085cd06d6 0x7343e8867106a6 0xa8c32d42138056 0x122c1be856f0a8e) (w 0x84c19981df0d5a 0xd4c32f81c5003a 0xac3388d230eae 0x58c3ec80830fbe)))) (q (q (q (w 0x4d465542138006 0x1d5c64684b1084a 0x1f7c01586711a46 0x84c22880030106) (w 0x22f43d742a386a6 0x195415185cd06d6 0xa6405142138426 0xedc1f48605045e)) (q (w 0x20c0b1823b0eae 0x18c277422f853e 0x8bc19984b10752 0x10fc229846106be) (w 0x12b414f8291003a 0x348c3ab87d106a6 0x1f7c01581cd0ce2 0x7610980030106))) (q (q (w 0xac3388d230531 0x8be00180830fbe 0x4d611781350761 0xd7c09a841305e1) (w 0xac0e687d108c2 0x122c1be856e845f 0x11d211dc43f0c7e 0xccc258829188a2)) (q (w 0x157c14b42a386a6 0x180409a8cab131e 0xa8c5e78c8d084a 0x8ec11784b70eea) (w 0x197c0e283210666 0x1d5c29287d106a6 0xac0e686711a46 0x58c3ec80830fbe))))))) (q (q (q (q (q (q (w 0x4d600e82130006 0x1ec3028d790d15 0x7409a83b70b9a 0xc8469187570426) (w 0x20c3ef802b0ce2 0x1b4a00ec00302c6 0x2ecc11281531586 0x6c40f686b10602)) (q (w 0xac1a9801d0faa 0x760b180830fbe 0x152c2c882350afd 0x180c3038663071a) (w 0x58e02e83a8826b 0xe343ec830b0b01 0x9b42758d0506fa 0xac0e2801d0fc6))) (q (q (w 0xc1a980830fbe 0x13ac6828352803b 0x743eb835309fe 0xfc6af402b84da) (w 0xac0978ac08107 0xd4c07f860b0d1e 0x1d5c35882228057 0x55c0ad87d50eea)) (q (w 0xd4a097c35302be 0x324c0ef41c581fe 0x4fa0e6c3530896 0x12bc563413f8a26) (w 0x13ac298852d082a 0x77e59087db0f9a 0x2d42109c8a30fb1 0x88e24383a907c6)))) (q (q (q (w 0x12443ec837d1145 0x743eb80031186 0x1f8c0e283530cbe 0xa7c47a422f8056) (w 0xa8e0338bf884db 0xd4c34e826d0445 0x84a111c671003a 0x88c246837d071a)) (q (w 0x114c2288c8d0546 0xc2ec8469045e 0xd4c305801d0fae 0x84e01587e3038a) (w 0x106c124898b11c5 0x1dd425b89ce8447 0x228c11187571b9e 0xe341c782a30fb2))) (q (q (w 0x1234229830106fa 0x1f5c001848f0d5a 0xd4c338865f003a 0x1f8c0e281cd0fa2) (w 0x77a109c2130056 0xca41978307048e 0xf8c1f08297058e 0x1494190860b0752)) (q (w 0xccc0e281cd0fa2 0x84c243802b0fc6 0x77e1a984530546 0x1d5c14b824902fd) (w 0x77c14f842f07be 0xccc29283210c16 0xac3f183530426 0x1d5c14c8dce82ff))))) (q (q (q (q (w 0x14c44e0841b0eea 0x13ac0bf8491071e 0x7343e8865f0426 0xd4c01587e3038a) (w 0x124c3d086e282ff 0x1f540d881ed0d62 0x1f8c338835302fe 0x1f8c09781c50056)) (q (w 0xa8c089402b8056 0x4be0a9835308a6 0xc6420589c91329 0x2edc0ac8c8d0eea) (w 0x12240ae875709a2 0x10fc0158153025e 0xd4c22587d108a2 0xea451a837a825f))) (q (q (w 0xfaa0bfc16b084a 0x716328801d1b7e 0x36c1bd84d1089d 0x5fc3ab841b038a) (w 0x182c00e8c8d0962 0xa8c097844b08a2 0x5ac177835308a6 0xea20bfc02b0f96)) (q (w 0xf8c1ef80db178a 0x5fc26f868b0cde 0x182c00e82ef02d6 0xa8c328802b0f96) (w 0x44a0bfc35308a6 0x2fc36641c589a2 0x36041d4410d821a 0x43424485330826)))) (q (q (q (w 0xa8c097843f038a 0x5fc3ba84b708a6 0x4361a9844b0fa2 0x12dc086817519ed) (w 0xac3e5817f0eea 0x4bc1a9844b0fa2 0x4be27e87e2821b 0x1f2c1a9810d0181)) (q (w 0x4ac1a940c18056 0x5fe01587cb021b 0xea44e0816f0059 0x1d5c6c280630fa2) (w 0x103c29689a3095a 0x13f424580e70802 0x1f2c3338b8d141e 0x12c40bf87d50056))) (q (q (w 0xd4c6468b110fc6 0x103c245402d8182 0x168c1bd866300ee 0x32ac11b83a9192a) (w 0x1d5c14c8775084a 0x12c4016815d02b2 0x182c00e8353191a 0x1f54060802b0f96)) (q (w 0xc64063402d82fe 0xac0ac80638eea 0x1de339817f0faa 0x1f42031c67300c5) (w 0x4ba0b7c673120e 0x2dbc3f1412f979e 0x4bc1c684ff038b 0x743eb835309d6)))))) (q (q (q (q (q (w 0xf040bf87d50c16 0x18c03b89c0825f 0xb40b7802b025e 0x5fc3ea801d0c16) (w 0x137c284852c805b 0xbb42e8868d095a 0x27445b7831309d6 0x228c3f185d90cbe)) (q (w 0xdf41c687d909fe 0x182c00e87d70006 0xd4c1db802b0f96 0x712031c17f0faa) (w 0x1de1a984eb09fa 0xe9c1d480710b45 0x137c61c868d07be 0x1dc43787750632))) (q (q (w 0x18c1db802b0c16 0xb464987d1003a 0x1de0bf87d506a6 0x106c11f8d650ead) (w 0x2fc42ec86130c2a 0x1a342db85d10626 0x21bc19b877509be 0x198c24584eb0a3e)) (q (w 0xac3e5800300ee 0x1f441dd83b70182 0x5fc3ea83531926 0x552016c02d00c6) (w 0x743eb835309fe 0xb435987e30182 0x31aa015c02b0f96 0x197c59b402d876e)))) (q (q (q (w 0x10d43d0853a80c7 0xac3ef87d5163a 0x12c4058893c80ef 0x1f442258c9308de) (w 0x12b44808353071e 0x3064e0852d0fa2 0x1dd44e085830fa1 0x125c3eb87d90a92)) (q (w 0x22408d814e825f 0x15cc0d5803b000e 0x1b84376812f0252 0x35042f387070e4a) (w 0x125c4518b43061a 0x1f34292815d0a3e 0xe1c1be80030fb6 0x1f5c1c687d90a92))) (q (q (w 0xd4c2758757003a 0x1bf43e540078d1e 0x171c08680898d1a 0x1e842a284b102a6) (w 0x1f5458e85a7086a 0xe1c01587df000e 0xadc6b0400786a6 0x743eb80030b42)) (q (w 0xd4c1c687d906fa 0x1abc3d7802b0fbe 0xccc01587df0fc6 0x1e1a980070fc6) (w 0x24e450c8d5103fd 0xc2c1868d410a62 0x89c03187e309fa 0x228c5a185730bb2))))) (q (q (q (q (w 0x1f7c00187db0f9a 0x1f642a4837d0056 0x57400e87d7071a 0xd4c1c3800700ee) (w 0x19cc063411b8eae 0x4a418c87710962 0x46c3e586bd06a6 0x302063c02b0fbe)) (q (w 0x176403187e309fa 0x743eb80031146 0x1f641be802b0fbe 0x1c03b815d071a) (w 0x1dd43ab8353070e 0x1e40ea4007818e 0x1684134806f0c62 0x15cc2ec81a90f5e))) (q (q (w 0x15241be80031146 0x1f5c1a9838d0fb2 0x1f7c0038439003a 0x134c04440078056) (w 0x13a40a985c7021a 0x1f5401587df163a 0x8ac5d8406f86a6 0x1bc64681e5099e)) (q (w 0x10d42d38007003a 0x1f5401587df163a 0x144c03b406f86a6 0x1bc3f1865f1376) (w 0xac3ef83530faa 0x10b40c687ae80df 0x1de003802b0fbe 0xd4c228800702a9)))) (q (q (q (w 0x1e4a03bc077191a 0x22603b83530cce 0x18a060cc211691 0x302063c5f50a32) (w 0xa8c1d4835f0886 0x1f443ec854903e2 0x1954229844b05c6 0x108c044864b087e)) (q (w 0x1c037807707de 0x743eb802b0fbe 0xe1a987cd0006 0x1f82003c58f0185) (w 0xe6463440038006 0xa0c08082ae803b 0x1af40a2402b8cce 0x1de0718aa480df))) (q (q (w 0x22623780b10955 0x2efa058c1fb0659 0x5a404340c18d5e 0x1f2053c0a3014e) (w 0x3e0b6800f01b6 0x1d1203ec3f1024d 0x21ea061c0fb01ee 0xfb2086c2bb040e)) (q (w 0x18fc01d411b93be 0x1e2201dc48508fe 0x1d32093c6650722 0xe643c4412f81ce) (w 0xddc1b341458cca 0x159a0a7c19f0022 0x1ee20aac19f06ee 0x3ec533416f800a)))))))) (q (q (q (q (q (q (w 0x26dc33c8a6882ff 0x56c3b0418d84f6 0x7164b58d30833f 0x73606a80e3077d) (w 0x75626084cd00a9 0xeb20efc2811239 0xd641ab812f0b2a 0x7fe21683b083e3)) (q (w 0x1acc05d420786d2 0x84e26787fe8177 0x2da111c0ff07b5 0x133452540b78a1e) (w 0x8362cf820c844f 0x6fa115c179072d 0x11440e441bf8cee 0x8be2cd85208393))) (q (q (w 0x193211bc5190971 0x3ec591426d8d7a 0xa7e32384448533 0x2e215dc59b0a01) (w 0x83407a40b98d76 0x8361e78d4e81eb 0x7c216ec06908f9 0x162442d4147828e)) (q (w 0x17c0a342f190ca 0x13c51383ac80bf 0x2fc0058585025e 0x51c16e8ace828f) (w 0x1c40898d9d022a 0x5e400585850002 0x1f1a0a3c0010f8e 0x162c43242dd8002)))) (q (q (q (w 0x279416e431390ea 0xeb41c883128633 0x36c464812f06be 0x161418c80bf01a2) (w 0xb7403880010016 0x4189800a8633 0x2fec17580e68667 0x1f8443a81990afa)) (q (w 0x1c400585850002 0x39e199854b05ba 0x32414a81870645 0xa563fc878d101e) (w 0x51c005858501ce 0xccc18c82dd0002 0x39e000800b159e 0x1f840cc857d00bd))) (q (q (w 0x5b45678313052a 0x2c2c2807101ce 0x17e16e8001028e 0x39e36081791879) (w 0x51e35a8677147d 0x5e407384a111bd 0xb764b58aa8852b 0xb72175c15b0659)) (q (w 0x3c439642dd8cc2 0xdf41af8cb71192 0x1f1c02f80851aa6 0x25344cf405f8002) (w 0xc6654983a0810b 0x1c504836b0461 0x8c6305856b08f6 0x156a199c001104d))))) (q (q (q (q (w 0x17c3f541f983f2 0x164446043378fd2 0x15421a9c6630a96 0x10cc68943638a26) (w 0x4002882886cf 0x20e464a882886ef 0x1434629439786ee 0x5c4000883909ae)) (q (w 0xd9e21483668743 0x1cbc123841d0c31 0x351c38288ef0512 0x1a5c34c866b0bc6) (w 0x149442f880d169e 0x219c1858863012a 0x1fc403d885302e6 0x144468983cb0d7e))) (q (q (w 0xd9c29e854509d6 0x135c12083630742 0xe5c000883902e2 0x5c61bb8838812b) (w 0x2aca120c16d0e55 0xb1c17787f102b6 0x1d9428988670482 0x14fa120c171012a)) (q (w 0x90626b824102da 0x4cc12081e51a25 0x219a120c17109ae 0x218c12486b10ac6) (w 0x90435f87f10d76 0x45204ac0950eca 0x2762120c06d01ca 0x1f1a0aec41b02ba)))) (q (q (q (w 0x8dc2a141af835e 0x11342608c2a86c7 0xdde0348d2e86cf 0x1f1c02f856d109d) (w 0x303c427439790f2 0xe5c432800b00be 0x21bc3c6439790f2 0xe5c3fc87c7006e)) (q (w 0x17c427887909ea 0x213c36f8878806f 0x1d221cbc78d00be 0x1ea406886ab1a86) (w 0x5ac43e80f105f6 0x1b0c3e38267072e 0x21e427a80370d8a 0x2c2c2805f109e))) (q (q (w 0x3514102861c806f 0xbee3a48b251936 0x1614191881f0625 0xbec2ef82f08627) (w 0x16141898193032a 0x17c42784f7077a 0x76a01bc0370016 0x2a7c4d342fb8336)) (q (w 0xde01b87c68627 0x1d22191cac91699 0x126a1cbc0fd01f2 0x3940888c71152e) (w 0x39419187c68743 0x9468c43238742 0x22121d0c0e500ee 0xef613d80e101a6)))))) (q (q (q (q (w 0xdc42080ff18e1 0x2db21e5c3231062 0xe5c0698749071e 0x20c401b884101c2) (w 0x2572191c3cb0646 0x114c53d439784f6 0xc8c3e343cb81f2 0xf0e31583c2879f)) (q (w 0x2eb21eac5891691 0x3321edcbbd02a6 0x37c08a40cd836a 0xfae0ba896887d3) (w 0x2ea21f6c6fb15d9 0x29bc60d43918722 0x95e131825687e3 0x373a131c069174d))) (q (q (w 0x1006246838f00da 0xe4c205c5111a09 0x7d44d086d88727 0x10760af8530881f) (w 0x2161be82b70109 0x11d2219c0ff0801 0x1a417d444396ea 0x185c0fe824a85f7)) (q (w 0x274c437424b8c26 0x113e13f8a5c888b 0x10a404580570141 0x8b45c4808704de) (w 0xd144a584d30986 0x1afc41e881304ee 0x37430583cf05d2 0x5e406980e10e9e)))) (q (q (w 0x6240f58ba080af 0xba441e8277010f 0x20fc1e7808b82f2 0xba4043405780ae) (w 0x23a457b408784ce 0x71c4e088228143 0x2dec0a989d30f72 0x25941a1834b0efe)) (w 0x1af40458087106a 0x8b85d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1474612),(2,16980287575),(3,1085494519158989007),(4,572010483352510493),(5,6980034645),(7,123708816728197),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,1040449725516660871),(15,12953575596),(16,876630),(19,123709353599124),(21,14429765779),(22,139653010940109),(26,1153045212618367133),(27,16912146517),(28,125908377272489),(29,10847153946333620658246),(30,15503909074),(36,13825794191),(38,11208491143),(41,1148541614467629249),(42,119860593524904),(43,8301998709604575518806),(47,15100207189),(49,9408979020804720935127),(55,1139543211641413806),(57,16980385985),(58,14295416965),(59,117112082342021),(60,1067443828376248418),(61,1139536613564719249),(62,468430991934496847),(63,69825498677277),(65,3911029531088892821543),(66,348491019297543399011219516444531086909541),(67,1139543209829376177),(68,5071152112789361026919940131823750),(69,9335137986467927072854),(70,8560329699926749085863),(72,88519209394236),(73,1144045712428351662),(74,1139537164662710374),(75,1080990367291875392),(76,125906699329705),(77,9371648620262064889941),(80,77380587593326033307607208),(82,436900846606229533),(83,515044718053547153251739172996),(84,7637744768020833730696),(85,1139532216055480488),(86,628947897750361596845895303334),(88,292768064733552672),(89,896314743211597958),(90,968365189417132142),(91,140204712927451),(92,626470506366910834173971660960),(93,140204712779969),(94,67),(96,1148557009375371469),(97,116558367064148),(98,139649050722388),(99,1148557009375387855),(101,3914970567321262461352308795752528),(102,1044962120096358536),(103,9335034403677772824780),(107,1108007568553976006),(115,132506252460225),(116,120960574529669),(117,414377898989232148),(121,8043730788922128744582),(122,9335097462319027495081),(134,12819341489),(139,9298244455433312665684),(140,1126006022332702874),(141,4787215711312213236697871265726632),(142,9224371956933029240979),(144,1139528366354497600),(147,127558852821127),(149,139103322169537),(150,140204713033921),(151,131951194325124),(152,1071984270166843558),(153,1153060607929049303),(154,9372026984762030350542),(158,66800826099900788803485832),(159,77078356133924276428005582),(160,1139536611954204808),(161,132506252222621),(162,1044962122311327879),(163,1148550411634614491),(164,1144049557430255764),(165,9372026958920956649616),(166,132505782591621),(167,76473007717344430653874309),(168,9335137994716412027049),(170,8707894651364148945029),(174,62128917241873),(177,114362498449543),(183,139102583955624),(184,139103657705574),(185,131956832239721),(189,139102583947432),(191,15503605895),(192,1157565308007235734),(193,15503909011),(194,53332488675408),(198,1107991073597341844),(199,574473699359187614263772512390),(206,8781690632659889864870),(207,1008885487811174433),(208,138003139313814),(213,161631296610310),(215,11275001940),(216,1148557009174143191),(220,9334921799939770204295),(222,16980295848),(223,1153061707440677057),(224,279808000370424893023302664236),(226,1148553157460459686),(227,1008923427472842921),(228,1108009218089869447),(229,35738289086493),(230,117111881113734),(231,85771571437601),(233,292763115857379348),(234,1013431426489106600),(238,633902075796053850299794063534),(239,105015374389413),(240,8264843976389180268597),(241,1108009217821393103),(242,1153045214430683343),(243,32038895677780574146494492),(246,1148557008301646014),(247,76775866352537745550262422),(248,1040411787399315588),(249,4685981958661636341798),(250,12483674284),(252,3984965149814423953453),(255,1085495067304034440),(256,11601907081969565950015251543158740746973231956026),(259,1085495067840979080),(260,1035950524204638342),(262,262471399174598938578800623644),(265,1139534415615606868),(267,4169256923773343604753),(269,127558450077903),(270,508963937866604583),(272,990909025943093380),(273,10134519894),(274,1153045214095073440),(275,1153045214564884685),(276,436895897461628957),(277,1148541614467711169),(279,1153054011127603376),(280,1085494519159070935),(281,53332488675393),(283,1153061706769506511),(284,1044962122512515238),(285,74357129229002821289697363),(288,117110136373393),(290,139652271947863),(293,2292184664061653044444680373518352),(295,1035953271506542656),(297,292763115253374996),(299,132503634845841),(303,436899197472735261),(305,1044949476517945477),(309,117110941655190),(310,1139543212245393596),(312,76473450461726243993059496),(316,9408884439714182652111),(318,118210721669252),(322,1071984270166507670),(324,279807395833728110513388732462),(325,14429962406),(328,14899962071),(329,42540468498610616544949466179386720444),(330,1153054010859282625),(331,76473413590753348012212412),(332,14429716615),(335,9335183037310225408172),(337,14161166473),(340,12752044182),(341,959374485521481876),(344,135252682383510),(346,69825297096763),(347,1076417492459233350),(349,9408979020804116873397),(351,1130521714037350462),(354,14295908485),(358,132504104591529),(361,1139543209829376169),(362,7932757550916841644097),(363,153825244086834819852033364740304225435677),(365,963875880353570880),(366,1153061708514443436),(367,99517480599709),(369,1108018014988288207),(370,9408884439711766380710),(373,35738289045521),(376,138553902006377),(378,5192928284428313638700532328046624),(379,1148557009375174813),(380,1139528366354661440),(381,1044961019443880069),(382,4169459613798752854093),(386,508960089374457885),(390,8523595835),(391,69826371108911),(393,77380550483643112669634716),(396,77077913376038260135559361),(398,9445818439365111021747),(399,5192905997880423038980254233591968),(401,16912916649),(402,139103254085719),(405,120960574595205),(409,1139536064278200407),(411,1013427578131185728),(414,140204712665248),(415,554003234286264358),(422,15369674899),(424,963869836059918422),(425,127008962699430),(426,1085495613099917444),(427,108311694327940),(428,109411205955716),(429,116008275722372),(430,124804368744580),(433,77380661308245835431665824),(434,1044961022799651021),(435,125909182669013),(442,1031444175731146949),(443,1044931882184417413),(444,1148557009375502524),(445,1026937276964839556),(448,1153045213960839328),(449,1468220762757849094),(450,4686026999605779816518),(456,1044962121102794887),(457,127008694264015),(458,122060220784775),(459,118209648050326),(461,1035945575865442438),(462,15235268758),(463,98531513050719486512644174),(464,117110136184965),(465,1139540462795194525),(466,628947897750361596845895565510),(473,508960090515677213),(474,15053020595190753755202),(476,112709740839044),(478,135253286363285),(479,113809252466820),(481,172881721430971722681350956225606350913580),(482,120406322233476),(483,4685981960860726730799),(484,127006345101462),(485,140202833797267),(486,132506252025925),(487,2064565),(488,32946918338681888840368172),(489,1153061709319733421),(490,59380540940356),(491,1004420378876600466),(492,4685981958661636603991),(493,76776124683515420520226908),(500,117108727062664),(501,12953239697),(502,262470492258846274375257702404),(504,9076874571032630280360),(505,963863238788849750),(506,98536272310690503576961102),(508,9372085527155850346583),(509,9445872502353861918877),(510,5192893615155299808382027172421801),(512,999917325313556625),(514,8855419053362740609158),(515,1080987620258488526),(517,123709488226502),(519,9408879933364702134444),(520,77380624486820780614983845),(526,53332622835777),(527,277330608654923736974124138512),(537,122060220375185),(541,8855446083207178076304),(544,74354472222288771794862100),(545,14899929278),(546,1144031959606534173),(547,1107991622883573910),(551,12617949331),(554,1153054011261837488),(559,633901773564567340621071032340),(562,1108009218089869462),(563,1108007568822427798),(565,995412629462950021),(570,14899929298),(577,105014165512252),(582,122060220711062),(585,123709488226454),(588,633902378359595182179548192902),(590,9445818460806594298029),(594,1135030266232430748),(595,10738647175),(596,130857387729111),(600,119861197504711),(606,1031430429688012936),(610,572019281996062765),(612,69826572197905),(618,127008023158919),(621,6632662411320140293001569326694466),(625,1135030266232471708),(632,53332421550112),(642,91816603738213),(653,1416251146015577968656245512340924377781076034),(654,1085495067438268552),(666,4685981958661636603942),(667,1139534413736353961),(678,15436906723),(681,69826572460049),(682,1085498916936999081),(689,69823350833169),(698,67103315764164038528655398),(699,127006546428051),(702,125906229469331),(704,4685981958661636407358),(707,572019281996062790),(722,1139543211977179296),(724,1139543212245393582),(727,1085494518890414276),(729,16980025501),(730,69826371133505),(734,1639371844329504812),(735,2150158270771006118239079124811820),(737,132506520756388),(747,1135037413527748780),(754,88255422209552704338296836),(758,13503584177088541343790),(770,1080995317645164718),(772,1144045712428294318),(785,9445872508951737245872),(786,124809201172684),(789,69826370871355),(828,140199679328406),(831,1139516821416091817),(832,675614714923229234),(845,2251609936497483573855380341899308),(852,1153061708313116862),(868,140204712665245),(869,99516540919941),(874,119860794556561),(875,3984965149814021595204),(877,725165859253502016),(878,118209648001171),(882,3252517),(885,1148557008704381135),(886,3252519),(887,8265145769249046364316),(889,3350823),(890,1769972931565568044),(893,14352044320389790793794),(898,14499618272979467206722),(902,5534595241394928672862),(908,3252551),(910,3318087),(911,126459139391593),(912,14942340130748496445506),(913,1139538264443338957),(914,14610298737421724516418),(915,9445872508950931742894),(923,92368775725188),(928,1026900988382969956),(935,963850593599782998),(948,1139548706582134934),(956,139102516682933),(968,125359158239381),(971,122105677222655503794348064),(973,1148557009375518910),(974,99515802632276),(979,60480052568102),(986,1008886589873487968),(1010,77078356138427317708578881),(1011,1035946125889519784),(1018,140199880605846),(1026,8560325195776425787526),(1028,1148550411634450625),(1029,105563250786368),(1031,1134992872366907445),(1035,117110136520868),(1037,11342708886),(1038,1148550411634393254),(1040,13221683332),(1046,508966138500735047),(1072,77380587638373577205080233),(1077,572019281391763503),(1087,69825297276990),(1089,9408852908468268966048),(1091,1148536116574019782),(1092,1071984270166614182),(1094,554659404806723919120503537800),(1098,1153061709319864540),(1101,117112082432133),(1105,495453140528439366),(1107,120960574963893),(1108,21103786620225480697436294949256937516),(1111,9445881522749001416924),(1112,1148557007965921461),(1114,508967237945262128),(1115,139104395993245),(1117,633902378470275652120437309614),(1118,1062975421309026473),(1119,118209446748295),(1123,123709354033357),(1125,1153061709319864508),(1126,1148522370530853014),(1127,125909182636167),(1128,1148557008301686972),(1130,81919253839900),(1131,135802303979668),(1132,633901773896658352168423358624),(1133,120960574922900),(1139,1004356049392238624),(1143,262470492037476332793191841836),(1147,117110606307475),(1148,9445818439365111021737),(1149,118210855846020),(1151,1153060609606778941),(1153,140200484683926),(1154,140200686010518),(1157,9408978994412616229012),(1159,9445818456959310471328),(1165,127557107761288),(1167,9445872508950931939516),(1168,9445872508949925167261),(1169,7084410015749225414812),(1170,139100368904340),(1171,9445818463007429730480),(1172,1157564208629153856),(1173,1139534415614607388),(1175,963858837386477632),(1176,8892375584755768656008),(1178,9335178524913900683425),(1180,69825498669118),(1181,14161330326),(1182,9335052421375286984858),(1183,9445872513899069808828),(1184,9445872500154973159629),(1185,1085476375002161288),(1187,1148557008301629628),(1191,123705862881296),(1196,139102919499972),(1197,106115020071048),(1203,87970997764241),(1204,10738647185),(1205,17114325164),(1207,8523143429417253658646),(1209,609136323133165828765366542398),(1210,69823350833184),(1212,9445881522749001547998),(1215,139100905971886),(1217,12148048020),(1220,9408979023553701093565),(1223,139100905914525),(1225,140204712902849),(1228,436895898602479645),(1229,51683154124822),(1230,262474421489161483201370275844),(1231,633901471333153050184327495884),(1234,83021651435585),(1236,508960088569397265),(1237,15369412741),(1239,1044962122311188649),(1240,12617949348),(1243,99517749108884),(1248,436900846605959197),(1253,1085495069049110703),(1256,9445881522749001547966),(1257,139652338819167),(1258,756683909819277361),(1268,4169450606599229415441),(1269,53332622934081),(1270,69825498677280),(1273,69827176415297),(1274,69827176357953),(1276,468429892288651341),(1278,495453140528291910),(1281,572024230469492830),(1284,127008694296791),(1285,1108003719121903763),(1286,135254360244371),(1287,14430027923),(1289,1148555359034204353),(1291,572019281996005441),(1295,77380144848951916751347888),(1300,99517749002373),(1301,1148555359906676908),(1304,1153060607928934560),(1305,9445818456958974943392),(1306,10738704517),(1308,34156176262752335741722694),(1309,10738647173),(1312,1153054008711544992),(1313,127006345150639),(1315,140200686010534),(1316,103366240837765),(1318,9445872513900143747260),(1320,9076843046387410083975),(1322,117112082825397),(1323,5192925804921273132636621099106478),(1327,118211795779765),(1334,9445881521099733713007),(1335,135255970693295),(1336,1153061709319389359),(1337,135252078354582),(1339,495453140528439334),(1340,1044962121102721159),(1345,9408965512753543241791),(1352,1153061709319479477),(1356,1085494518890414216),(1358,139101174472878),(1359,1135011022027219100),(1360,77380587588826834210037908),(1367,8855301951524280041616),(1368,8560316187477793742984),(1369,69823350931488),(1370,292763116058705949),(1373,9445881522749001294014),(1374,571992890360987677),(1377,508942496181780497),(1378,127553483374724),(1379,2150158270771006118245676999884844),(1380,99517144924293),(1390,77078356133923176916361426),(1396,103366241173637),(1400,1080994217999442085),(1401,633899657538392573543294845096),(1404,123314603042287727034376258),(1411,1080994217999442092),(1412,1008892638194090080),(1415,936862535100989575),(1416,140202162667727),(1417,139102516822221),(1418,14430027942),(1419,981897982156210240),(1424,508960089911697440),(1428,69827176046639),(1429,1310855),(1430,69825296998447),(1431,1148557009039663292),(1440,4362461201),(1441,3837386691975785865248),(1442,139101174407316),(1444,486445941273698372),(1445,139101174407332),(1446,16912670852),(1447,69825297129531),(1452,1148550411634622679),(1454,1148557009375445173),(1457,127008023158934),(1458,118210252152982),(1461,14905446628856040955950),(1465,69826370846779),(1466,14430134462),(1467,123709689569413),(1470,1148557009375428796),(1473,12064648055249806393410),(1475,1148557009375109293),(1476,981902380337037398),(1477,1148550411634589911),(1478,14430126215),(1480,50583642480708),(1483,1044962121573073032),(1485,15089945617330784911409),(1488,132504104681649),(1489,626467786025566774630070681732),(1493,8560316187477793636484),(1495,127557309087877),(1496,8560316187478465282246),(1500,1076452127142633573),(1501,14899929223),(1502,139104395731104),(1504,3837386693622905561120),(1507,468430992672694351),(1509,53331683303456),(1511,140202431144134),(1514,92368775749764),(1516,12148015237),(1519,9335178533710396661980),(1521,9445872513900143747292),(1522,123709689569415),(1523,14429716628),(1527,131956697530473),(1528,9408979023553499766974),(1529,8412674663849934520452),(1530,87971467542661),(1536,10738630791),(1538,122060220211335),(1540,131956831748201),(1541,1139516821281767452),(1542,98417566072964),(1544,92369514045574),(1545,53332153073729),(1547,1108003720128938134),(1548,869287097865052176),(1549,9076834016644946051240),(1550,1148557007496159389),(1556,139649251811423),(1557,125908847075538),(1559,8486358055153648713862),(1560,9224480048822248685746),(1561,9445818463007429894320),(1563,1144006672517021758),(1568,887312492832915590),(1569,1085495068646211720),(1571,62128917299217),(1572,53332622934045),(1573,53332488675357),(1574,1153054010859307228),(1575,1148557008368713906),(1576,125906229469332),(1580,1148545463832297679),(1583,9445881516150522241214),(1584,981901280825409620),(1585,382841706011574301),(1587,981890832444645522),(1592,11342626964),(1593,125908377288852),(1594,1144046262788145329),(1599,1108003719927685270),(1600,117112082899092),(1604,1080994217999245484),(1605,15089914069593136472110),(1608,292763116192899092),(1609,139102651064525),(1619,118209647952019),(1620,9445881507354093740240),(1621,127557309087889),(1622,77380144857966262831538351),(1623,127006345150630),(1628,9335137994716412084412),(1631,954862087519248519),(1632,114362498449541),(1633,1108007568822427783),(1637,123708011348104),(1641,436884902144081949),(1643,968387732627292295),(1644,1148557009375502556),(1645,69823350874141),(1646,53332488675360),(1649,120960709206197),(1650,140200685912214),(1651,436899746758762513),(1653,1148557009039925468),(1654,1148557009039925461),(1657,71335183677961894102401192),(1666,14899929286),(1675,140202833797318),(1681,76473781971626089083576337),(1682,508960090515283985),(1683,1004372544080191591),(1684,117110136447136),(1691,9445818463006959730857),(1693,468430992873914404),(1696,53332622811168),(1710,8892402627796626940069),(1715,1108007568553951379),(1716,14899929235),(1718,633901773380077451713015414940),(1719,995408230879887496),(1720,959382183109771397),(1722,1153060608667254963),(1724,864795044384989340),(1726,9408979020801700700329),(1729,14765695109),(1730,990909029970133125),(1734,1148557006153785504),(1735,130857387729065),(1739,135254360080550),(1742,10738622600),(1744,508960090381090833),(1745,436895898468089885),(1748,1013427027099844741),(1751,117108726890629),(1757,720662262109503621),(1763,69823350833181),(1764,118211795378312),(1766,14429716616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720462 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x350429881fb0d35 0x16d45968939061a 0xc2c0af832d1566 0x21046c687b88313) (w 0x1aa4086863283d7 0x2e2428a85f5084e 0x170452684c309a6 0xc62086c67117be)) (q (w 0xff20fdc4350b2a 0x134c5c4426f886a 0xba400142778986 0x143c28a8b888633) (w 0xc8e0028322868b 0x25021fec4b71061 0x192c0c644298d76 0xcce002833288af))) (q (q (w 0x4ba160c2c103e9 0xe14501401d803a 0x11a613d8816870b 0x20c223dc001006d) (w 0xd2a01bc841006e 0x20fa1a5c2e9010e 0x5ec01b447d88f6 0x14000882e890f)) (q (w 0xe340b1812e8913 0x145c23341638306 0x4ac43a448f8cbe 0x126e2448874892f) (w 0x133446d449f907e 0x1b7414c812e8957 0x300409744b997b2 0x34c07c8c70897f)))) (q (q (q (w 0x13a627589c089a3 0x2cbc4588af10541 0x1c425e44ef85d2 0x1406141812e89ff) (w 0x2d8c03a87e7171a 0x11d2283c0ff0896 0x1e2c426815309d2 0x27b443b44e982d6)) (q (w 0x3fc2748659120a 0x1e2c42684b702a6 0x4ba274c47d02d6 0x112c6e48075171a) (w 0x13a4417849f01fe 0x1f9a274c7c500e2 0x4bc141818308a6 0x3fc14c881b1476))) (q (q (w 0x127e274849f0a13 0x4ba274cc090015 0x21d2290c1030202 0x1664066452780e6) (w 0x127e293849e8a57 0xbec13183770bad 0x1cc13385a11866 0x111a131c4350d82)) (q (w 0x199c5b282a90626 0xaf460d4313803e 0x2bca15eca9f05fe 0x3fc18942ff863a) (w 0xc7603986c10286 0x16541f8827b0579 0x1cc19d8c330c66 0x2eba15ec4350d82))))) (q (q (q (q (w 0x139a293c595071a 0xf0428881e501ae 0x35e0498609076e 0x79636081791481) (w 0xcc410a80d70c65 0x1b04039801f062a 0xc7a198c667086a 0x35a18fc2550676)) (q (w 0x1cc31982bd03d2 0x1b041a48667086a 0xaf610a831c81af 0x1b04198831f01ad) (w 0xfc206bc1430cce 0x144c50986a90ca6 0x35a18ec667062e 0xc7433382ff057a))) (q (q (w 0x1b0413184350a4e 0x35c19881e481af 0x98c3608143063a 0x127206bc4350a4e) (w 0x17c3db41e584c2 0x14ac0c742638f72 0xedc00685a100d2 0x35c21a826306da)) (q (w 0x148c404839a80d3 0x1a411384cd1b0a 0x10d436083b70776 0x310a034c0d7001a) (w 0x11dc1cd80230b2a 0x10d400884c11b0a 0x16ba0c7c371001a 0xcd461742278712)))) (q (q (q (w 0x3410480e6857b 0x33041b8818f044e 0x20ca0c7c43506e2 0x175a104c84300be) (w 0x168469b837705f6 0x98c360807304ce 0x127c06b8069031e 0x1dfc02f877c80d3)) (q (w 0x63e039803681af 0x89e5c4805f18c1 0x7ec1ab826f00a9 0x6fc62f8015002e) (w 0x39a0dfc6c1062e 0xaa2073c1bf0a46 0x43a021c0430082 0x5e45a68b2b039a))) (q (q (w 0xa540c780e700e6 0x39e034849f0d82 0x40413e8359074d 0xd5c1d341bf8206) (w 0x11942588015002e 0x736333821b037e 0x40450784650961 0x124c00a41fb8cce)) (q (w 0x72633381030392 0x10d40e681fb06a9 0x1a424f80e70392 0x2e842e58a5681cf) (w 0xedc188801f062a 0x7940df8312839b 0x1b0403985a1006a 0xc740494035886a)))))) (q (q (q (q (q (w 0x12742e585950c66 0x50c18981e904c2 0xedc21a86c100e6 0x4041dc4035806a) (w 0x20a201ac0350206 0xe020a1c83900be 0x1cc01b86c102f2 0x127c03480e7006a)) (q (w 0x1a6224899c806b 0x282073c2d30005 0x28635e82d305d2 0x210401b83230f8d) (w 0x86e1e78002837f 0x10b424e85950399 0x1de46b641cd862e 0x4e40d185c9039a))) (q (q (w 0x284574826d0686 0x2d2c5a2834b010e 0x86c35e82d305d2 0xd424f800304f6) (w 0xbc0198472810f 0xa42394033834a 0x5d4040402986e2 0x73401982190052)) (q (w 0x19441888ba1003e 0x1a1c18a85a9177a 0x7c2e4868d09ba 0x108c50f40298d7a) (w 0x12c424a40338a3e 0x18cc2ec8c368103 0x4ec10c81a5029a 0x19cc0148d6d177a)))) (q (q (q (w 0x16a418086870cd2 0xc445d081cd062a 0x1af400f85c90d1a 0x127c0438287006a) (w 0x77403880cc8053 0x2e842e480290b42 0xc4424f86bd003e 0xa618a8a9d062a)) (q (w 0x20d2011c023077d 0x3dc15e40a1864a 0x1bc2518c670026 0xbfc5d086470232) (w 0xa447c8bbd0686 0x208a037c49f0d7a 0x12141ed877f096e 0x274c3138bb106fa))) (q (q (w 0x128c0508d830d1a 0x3fc0838ac50776 0xf2408c812301e2 0xd0c1308ba10aee) (w 0x1af41368bbd02d6 0x79402a40cd8b2a 0x193c339829f05c6 0x1bc2ca8665019a)) (q (w 0x1af401488f9006a 0x10e4047406f893e 0x8f431a82b3008e 0x17cc0dd84550cae) (w 0x11e2ca86651396 0x1af403782550685 0x11a037c029093e 0x1a02023c2550d7a))))) (q (q (q (q (w 0xa0c25883c500ce 0x171c33d865b04e6 0x3fc248854d058e 0x12846ba40678cce) (w 0x6e40338033055a 0x199c2218b7501fe 0x95435e8bbd037a 0x20da019ca9d008e)) (q (w 0xd401940478666 0x21c24f806f0052 0x192432b83f08067 0x17041388cf30c5e) (w 0x21c14380330b36 0x95417680290d7a 0xb3424f806f153a 0xa624f806f153a))) (q (q (w 0x43bf40338f8e 0x148400e40358efa 0x19e276899a803b 0x33a037c0fd025d) (w 0x4400a801705aa 0x12fa043c4d3099e 0x37417386dd1492 0x121a047c16b12b6)) (q (w 0x294453c40cd88b2 0x41e14d8002819f 0x101208ccb77175d 0x1faa091c017002a) (w 0x3ca09cc7e90002 0x136409140f3802a 0xdc4402413b898e 0x3a626e80e8829b)))) (q (q (q (w 0x14fc215850d00a9 0x11c20d1c2250a8a 0x22633984c70112 0xa0d2c0ab0d11) (w 0x145c02a41b985ce 0x12dc605868c8377 0x10244bc41cd895a 0x77632f8519110e)) (q (w 0x262428b83751911 0x225445783d308de 0x112c0ee80ab034a 0x19c400287b90cbe) (w 0xd1a055c7c70d66 0x184c11f841b1832 0x6ec0bd41dd8c2a 0x262434681a50b8e))) (q (q (w 0x7720d2c6710d66 0x16dc2e682ef17de 0x1edc25b81cd0ee6 0x1acc28b80551926) (w 0x17640d281bd0f8a 0x198405d899317e2 0x6963e384ad062e 0x2fd20ddc2831209)) (q (w 0x30320dec16b01fe 0x5ac07f89050532 0x324c3db41bd837a 0x145c02a81591382) (w 0x1f1c05d899309d6 0x146402a41598ee6 0x5660de8158839b 0x312a0decae90005))))))) (q (q (q (q (q (q (w 0x6960ac87b9034a 0x1dcc3e38c1d02f5 0x5663e48159034a 0x1f2428a81d51105) (w 0x1f1a0d2c1590f76 0x1ae40d28541099e 0x6963e481590f76 0x1edc02f822b0f71)) (q (w 0x1f240ac87bb034a 0x15426187c6834b 0x69435c83dd046e 0x5643dd805f0f72) (w 0x17c3dc81a30f92 0x1f240ac87bb0d72 0x68c05587b68347 0x5643dd81790f92))) (q (q (w 0x56623d81ae8157 0x1a3c01941a38f72 0x141c019c0ab0c16 0x69622c81af0f72) (w 0x1cda0eec38719ad 0x2ebc290808108a6 0x100c1db83c1028a 0x152c09a8081881a)) (q (w 0x30241c686630952 0xcc347858517de 0x2042bc41358156 0x2ac019868f074a) (w 0xf2040c38d0cce 0x1eda040c0810caa 0x86622e81e5834a 0x18340f2845b0a51)))) (q (q (q (w 0xc14782190ab2 0x19140398b4b0f76 0xad434b82b90f8e 0xa340c380ab0cda) (w 0x12bc14482b504ea 0x178c2f0860d0a52 0x2ac2c687b30d26 0x19ac34882008433)) (q (w 0xa342ab80cb0cda 0x18f42dc87c10f66 0x18ec4cc877305de 0x14c40a987c70432) (w 0x185a065c0ab0b1a 0x32c0f385e3165a 0x19b42dd83210f82 0x163410c863b1332))) (q (q (w 0xc3c14440cb8156 0x19b406584150c1a 0x2ac3d982190cd6 0x32c09587ba8197) (w 0x7943e3845902f6 0x62627e81888197 0x1cda0d7c00b035d 0x112c6408d711416)) (q (w 0x11bc0208d6e83cb 0x15460b836903ca 0x2f3c2258b110cbe 0x154269890e8083) (w 0x10c421441e59466 0x79e28980c700aa 0x8062fb8cad0d49 0xa10cc15f0f61))))) (q (q (q (q (w 0x9fc00140dd81ba 0x74c2df828e844b 0x74e194832f043e 0x87e2f18b290c2d) (w 0x8ae43680051055 0xa11bc58b07b1 0xa7400141918322 0x9561588002847b)) (q (w 0xa130c2d90005 0xa8400140e581ca 0x3be14380ee84c7 0xa069c0d30005) (w 0x38400140d981b2 0x3b6076800281c3 0xa0cbc1970005 0xb84001426d84f6))) (q (q (w 0x6660cc800284df 0xa0d3c287034d 0x2494001427185e6 0x9ee4d8800284eb) (w 0xa13ec9830005 0x297c001427f94aa 0xa3e4db8002851b 0xa14ac97f0005)) (q (w 0x29cc001429b9522 0xa7e5148002853b 0xa150cac90005 0x2d7400142b1968a) (w 0xad65c380028567 0xa15cc8b10005 0x229c00142bd9882 0xb4e6538002859b)))) (q (q (q (w 0xa16ac79d0005 0x338c00142d998a2 0xb8e2be800285c3 0xa173c8d70005) (w 0x1b2c00141c7838e 0xbb65f9800285d3 0xa179c287197d 0x26ac00142fb9a52)) (q (w 0xc4e1438d788623 0xa18ec7690005 0x1fd4001431f8b66 0x5260a480028647) (w 0xa192c4bd0005 0x242c00140998132 0xcd66be80028663 0xa19dc5370005))) (q (q (w 0xa1c5d142df85be 0xd2633f8002868f 0x248a15dc2bb0005 0xa1c1fc434b850e) (w 0x5060a0800286ab 0xa1b4c7270005 0x634001437591ee 0x5560aa8002831b)) (q (w 0x46a0a7c14f0005 0x904001411b850e 0xa1e1cb80028483 0xa1bbc3bd0005) (w 0x11a400143818742 0xe8625c8002872f 0xa02bc0570005 0xd44001408b8116)))))) (q (q (q (q (q (w 0x6fe0df800286a3 0xa1d2c4570005 0x134400143b9889e 0xef627f80028777) (w 0xa1e4c4ef0005 0x10842034003811e 0xf3e5378604811f 0x58a092c4a30249)) (q (w 0x1ab20b1c38d1982 0x12342fd819d054e 0xe34331848b0ca2 0xa9e22588c6833b) (w 0xd5a1e9c50b0511 0x360c06a846f0392 0x112c23882a70896 0x5c07c84928393))) (q (q (w 0xa9e0e484cd0982 0x11b41d48c050045 0x48c33381e28047 0x72426684c10896) (w 0x8c44d83be83c7 0x14441ca83870896 0x78c21a82a70392 0xe9c2d081d48047)) (q (w 0x54008835906ae 0xa9c0f184350046 0x8e0e484c1099a 0x72626184d30961) (w 0x7e20eac319020d 0x57441741e383fa 0x5d41a4834083f3 0x7e43ae82650632)))) (q (q (q (w 0xcec41241f99046 0xba2073c0e703f2 0x144c1b141f982ee 0x12c428e8b1683fb) (w 0x210c6c6884084cb 0x2643dc42a78f72 0x3743bf42e9858e 0x42e0a981570216)) (q (w 0x210c180826d1205 0xba40858ab30652 0x9f2085c2e307e6 0x66408580fb06a2) (w 0xef43dc410b8f72 0x2102085c10b0fd6 0x210213ec3170f36 0x1fac41f86611312))) (q (q (w 0xb8c47c82fe85c7 0x1adc18b866104fa 0x31ca13ec7eb107e 0x6bc3dc42e381be) (w 0xe41b783b10b0a 0x6be225834d0546 0x213a174c3dd09c9 0x210443a876d02ba)) (q (w 0xf7c1ff80f285ff 0xdbc2cf88bd075a 0xd34151844d0caa 0x112c0b741af835e) (w 0x12920d7c1af0f8e 0x5be1ee843d02de 0x1e34151c41b19cd 0x4ec3dd88750eda))))) (q (q (q (q (w 0x12b40b783a90716 0x2f94587812282df 0x30ac1b78367099a 0xb141a6812f00ba) (w 0x1094587433b835e 0xd260a98cdc8683 0x12e1d4804b0279 0xd2402584130309)) (q (w 0xd0409d88410f76 0x12e02e84ad02de 0xea409d84a105d1 0x3f41c781dd091a) (w 0x12e025813d80ba 0x10f4089809d03b1 0x12941ee804f00a2 0x167c07a8039075a))) (q (q (w 0x4f402e8c730096 0xb141a6812f0676 0xdbc0d782e31856 0xe9c02e83588073) (w 0x73c299404b8762 0xb8c22c854f022e 0x131c21c8413095a 0x12c21183dd002a)) (q (w 0x6bc615834d058a 0xdbc02e80390b36 0x13940388346809f 0xd641e2835d075a) (w 0x12c1ee8435009e 0x30ac16280390b36 0xd340d7827f05c6 0x133c050403986de)))) (q (q (q (w 0x13e050884e8097 0x11fa028c0590681 0x13cc2ee837f13fa 0x276139890280b3) (w 0x68a07ac6b518bd 0x13f418641178046 0x5be0c487b0827b 0xe3c25885170111)) (q (w 0x112c3e38b130082 0x622020c1590f72 0x1eec044c7b30f82 0x6943d88117030b) (w 0x14ea020c0410f92 0x136c1c14117811e 0x176c309882d0832 0x26643b941a58b16))) (q (q (w 0x16dc345831905de 0xfc09587bb034a 0x280c1c286690c76 0x1ecc3e0858b0a6a) (w 0x6963dc80410f6e 0x1f1c0d28a170f61 0x69602087b708f6 0x91c30a8203064d)) (q (w 0xb1c04881e4835f 0x1eec35d8cb90266 0x11ec3e387b90112 0x6943e280410f6e) (w 0x9fe01987b08407 0x6960d287c50406 0x6943e48cd90f8d 0x69405582188407)))))))) (q (q (q (q (q (q (q (w 0x100424781cc8433 0x1f1c3aa807b01fe 0x1f2410c85310836 0x2ac3d880a50ee6) (w 0x13a43dc87c5034a 0x1043db856b0406 0x197c28988ae80f7 0x1f1c020817b0d62)) (q (w 0x6943e4807b0f76 0x696184886a80f7 0x15020e6c12b0f8d 0x2040bd42038d76) (w 0x8663e380410b22 0x7d4228811f1279 0x316434e85cf00aa 0x152c39186c7052e))) (q (q (w 0x12a411a898f07f6 0x164410c81a306a6 0x15208fc07b0f7e 0x47c003861b0746) (w 0x2943b983fb131e 0x1ec402087b70f76 0x68c1a984a9046a 0x152c2c887230432)) (q (w 0x7ea003c07b0f7e 0x33c1d3873706d6 0x2824118808f0232 0xe3433185910a96) (w 0x33c00387c6819f 0x1e03d87bf0346 0x13f43e486770cb5 0x13ac2288495054a)))) (q (q (q (w 0xe341a986630a96 0x30a203dc0cf0f76 0x152c391805504f2 0x1ec06787bb0b22) (w 0xcfa03dc7c7000e 0x33e2ed821f043a 0x117a058c0b10651 0x4660648c630c86)) (q (w 0x1bd431c8717073d 0x313208fcb730d2a 0xf441e341a38d76 0xc2c0d7811f019e) (w 0x7343d840cf8bb6 0x1eec0d187c5019e 0x1f1c27e85030a16 0x13ac2a787b30f82))) (q (q (w 0x1ec3df8479000e 0x1eec0d187c6819f 0x302400384eb09fa 0x12c2067c0cf00f6) (w 0x941d683b106ca 0xdcc22886550aca 0x22d4541832c804b 0x1d544ea87bb02ce)) (q (w 0x1f1420986d5011e 0x173408d814e823f 0x19541c384b10f8e 0x942cd811f06e6) (w 0x2ac3d8865108a2 0x1efc06787c90cbe 0x330400384eb00f6 0xdcc012859b023e))))) (q (q (q (q (w 0x1f2432f800709d6 0x114432880ab0f62 0x9603d87bf019e 0x114c0128bbb06b5) (w 0x13ac23a800709d6 0x1e0208487000e 0x159c064818704a5 0x1cdc1f383e102aa)) (q (w 0x2eec6b4865509c2 0x1edc07f8475091e 0x1c271817b0ee6 0x1f244e084eb0082) (w 0x10429287b70112 0x27aa012c77302ca 0x1ee00384ad09d6 0x1f1420d84330ea9))) (q (q (w 0x132c26f8055018e 0x1c25685330f8e 0x1f24012807b02be 0x8cc3dc40258112) (w 0x9600384ad004a 0x176c31d8d270475 0x2fc0b58be680f7 0x1ec4cc84630ee6)) (q (w 0xcc3e28007095a 0x4d402087b70156 0x20203dc0250f62 0x1fc3b940818b22) (w 0x2043df807b0006 0xcc0558007095a 0x1ee433380250f62 0xc10c84e88007)))) (q (q (q (w 0x1edc01287b10066 0xdcc66040038082 0x108424980f90e6e 0x134c26181c900aa) (w 0xc3dd88cf000e 0xe3e381590f72 0x5b407c8a350e6d 0xa640b68c11021e)) (q (w 0xa6439b400782da 0x232012c183146a 0x146432a8625085a 0x2e2c5e7881d16b2) (w 0x5ba03dc595071a 0x1eec3d987c10066 0x32c1d04081800e 0x13e44168a170f62))) (q (q (w 0x176c2c382fd0a36 0x1ecc3e080810f8a 0x1efc3de854908f2 0x1eec00180250e3e) (w 0x2f545d54081800e 0x2260018041141a 0xdf4451860d0839 0x1efc3de8a350112)) (q (w 0x197c00387bb0e3e 0x20405587b10f92 0x9400185a30f8a 0xe3c6088114811b) (w 0xd7c3aa806d075a 0xc3de83d513d2 0x3263d880070f76 0xe3c39b84531acd)))))) (q (q (q (q (q (w 0x2342758a350112 0x2ac38f87bf0192 0x1f1404087c90cbe 0x9601280030b46) (w 0x145c661811d0e6d 0x8044c740898cbe 0x15421685c71242 0x19c40638a350112)) (q (w 0x197c01287c70d5e 0xa22040c0810f92 0x311c4f4830309f6 0x14cc25789a91682) (w 0x1ecc3e28bef0836 0x1043db80030f7a 0x18c38b83f48113 0x12d427587c70e0a))) (q (q (w 0x1ecc3e085330a62 0x1043db8b4308f2 0x18e00187bd0a92 0x1cfc046c5ed073d) (w 0x27e4064c7050e2e 0x2d042788b4300c6 0x1ec3df871f0a92 0x6243e480890c16)) (q (w 0x5ac0b487b10eaa 0x1ecc3e0808102a6 0xc3de80410f6e 0x18e00387bb08f2) (w 0x105c5a084f10191 0x1c7c2a4853313f2 0x6243e4807b0f7e 0x1043db87b30f82)))) (q (q (q (w 0x182c23c80030f7a 0x1ec43aa80890103 0x1eec0a9816b02d2 0x9403184ad000e) (w 0x2f1c278841e804b 0x1f0438f853313f2 0x152402087b70f66 0x22600187bd0f7e)) (q (w 0x624044807b0f91 0x1ecc3e0815f0102 0x1ee01987b10c16 0x1eec03184ad004a) (w 0x168c5d84007800e 0xedc0018041033a 0xc5f74025870e 0x20609981e480c7))) (q (q (w 0x1043db80070199 0xafc49f8054800f 0x5643dc81330926 0x54c55982c701fe) (w 0x2040ac87b90616 0x5643dc80330f62 0x4cc0f340338f8e 0x1ee401987c90f8e)) (q (w 0x1ec3dc403382b2 0x1043db84b702b2 0xcc3dd80070ee6 0xcc35d87c68067) (w 0x1f1a02ac27f030a 0xcc02a87c90d5e 0xdf451c86d68067 0x168c1d88cab06be))))) (q (q (q (q (w 0x1ef402087b70f7e 0x18c20987c50006 0x341202ac06d0066 0x2942758055071a) (w 0x594299841b0eaa 0x1dcc02087b7096e 0x1f140ac87b9000e 0xfdc1e140558066)) (q (w 0x13145e085870bb6 0x1ef43e08549142e 0x18c3e281590006 0x90c1e9406d8066) (w 0x2e4436b887f0596 0xc2c5598dc708c2 0x2824047816306be 0x1ef43d9806d0f7e))) (q (q (w 0x1dcc02087b70006 0x1543dd87c5000e 0xcc03181590f72 0xe003877302ae) (w 0x5643dc84030049 0x21c29d40258066 0x1ac405b8025011e 0x1f2428987c70362)) (q (w 0x1543dd87c50006 0xe01981590f72 0x144c35880b7022d 0x58403687be804b) (w 0x10dc04787551412 0x1dcc3e380250f92 0x1eec00184ad000e 0x5643dc803300aa)))) (q (q (q (w 0x1dcc4ea8dc680c7 0x1f2401987c5000e 0x1f1c012853d02ee 0x1543dd8003095a) (w 0x18c0ac87b90066 0x2c4454869880c7 0x2d3c0d281570616 0x943e4806309d6)) (q (w 0x12b425984bb0f8e 0x1edc3d987c10006 0x1ee400387730082 0x1eec01987c502b2) (w 0x12dc03f400380aa 0x1043db812b0f76 0x2ac3e381590f72 0x1c3b980030f62))) (q (q (w 0x1e269891e8007 0x752019c24d0005 0x65c1314041844a 0x11dc41083a480ab) (w 0xe5c07282cd0656 0x22ec189868880c7 0x2c1c344406d8ce2 0xb64001407b8d0e)) (q (w 0x2060ca800280ff 0xa043c59d0005 0x6d400140898132 0x2961fe878c8133) (w 0x2ae41980011085 0x1d7a035c06b0005 0x1382058c75d0002 0x1dfa064c3b70782))))))) (q (q (q (q (q (q (w 0x363c00140cb82ae 0x2f8c33489f2819b 0x1fac35d810d1086 0x135c06540cf80e6) (w 0x1cc3f580cf0197 0x17e414a40f989d6 0xcbc11f86330232 0x135c13b877f084e)) (q (w 0x1aec2e080730fd6 0x8fc4ba4117858e 0x1cc3f580b90233 0x1aec08688430b82) (w 0x80c27580ce8237 0x19cc08d8b890862 0x1aec411811717c6 0x33c0a88002819f))) (q (q (w 0x10c407c8202819f 0x56c3af40f9819e 0x3e45c480b904ae 0x1aec5f186730cea) (w 0x33c2e080730fd6 0x1cc3f580cf0196 0x1cc55987ea8173 0xb1c35d810d1086)) (q (w 0xa05cc0b902a6 0x32e4526827710c2 0x1d7a05cc6bb0172 0x8fc3dc82690ac6) (w 0x5c2065c0730fd6 0x16142c486350be2 0x3e62cb8002819f 0x109c06585f10c6a)))) (q (q (q (w 0x1684001410d8d76 0xe7c1b08b82822f 0x16dc34a83d50cd6 0x45c31a86370bb2) (w 0x33c08681710a92 0x200441d830b0196 0x20dc03987eb0d76 0x32e21383ef0172)) (q (w 0x109c35d85550c59 0xf342ac40cf8b42 0x2e441b80cf0b6e 0x5c41c489ae819f) (w 0x168406785470a92 0x33aa067c0b9106e 0x2dc13b8b890b8e 0x16240678002821b))) (q (q (w 0x20dc08686eb02e2 0x2442d240b98172 0x19cc47f80b91086 0x1aec13b853b0a46) (w 0x18a048c0b9086a 0x55c411804b157a 0x2e442180910196 0xc8429288b70efe)) (q (w 0x2460e3800280c7 0x106c0488da31045 0x5ac0ba877f0ebe 0x9f40a98179125e) (w 0x1faa05cc7eb1086 0x2e642180b903d6 0x1dfc4e98d250ebd 0x32e347816b02ea))))) (q (q (q (q (w 0x1a3c22282411045 0x20fc2a9875f0196 0xc8405c88410116 0x22c18f877e8117) (w 0xbec176408b9082 0x63c665838104da 0x22c41a892f00ae 0xb4a02bc3210216)) (q (w 0xd5c0dc8261024a 0x39414682e1057a 0xb9c18c84e48117 0x1146028c170942) (w 0x3004088826b02f2 0xa341f080e501fa 0x332c048404585c2 0x112c022808b00ee))) (q (q (w 0x86a022c05701ca 0x1de07082630632 0x1dc045c1970005 0x2460ed800280ef) (w 0x86a05cc0550005 0x64400140cb8256 0x8940ea821a819f 0x15c06587b501a6)) (q (w 0x16c001407780ee 0x32e0db800280b7 0x5041bd81dd1119 0x17602e838f001a) (w 0xe3c246802d0006 0x5d407e868f0436 0xae41f38b2e821b 0x3cc10d811b8632)))) (q (q (q (w 0x197c24684910a32 0x3f40868851091e 0x15c03b838f0026 0x6640014013808a) (w 0x1dc0098298808b 0x5e4253401380ae 0x15c03b80fd0026 0x34c112823c8027)) (q (w 0x106069804080ef 0x32409186ef08cd 0xae408d86c9020a 0x197c0e383311b1a) (w 0x2eaa064c5250436 0x24c4192819711f6 0x3ce1dd80710b42 0x15c06483350435))) (q (q (w 0x3ca064c0130006 0x4c02b8525038e 0x1bc63840f38006 0xb4246405580aa) (w 0x41409788fb00ba 0xe840ba805501c2 0x14940208319038e 0xc06480f30436)) (q (w 0xa72009c01300ae 0x744001402d81fe 0x15607080b88083 0x209202bc653020d) (w 0xac410d405d89ee 0x2e6039821a80df 0x39c02e80a51891 0x4c23c88d5104a)))))) (q (q (q (q (q (w 0x1bc05c80e501ba 0x4e009847b0006 0x5fa037c58b0015 0x37c01340b984da) (w 0x3260eb8002804f 0x250a073c18303e1 0x3ce097835706b2 0x3f625083e71711)) (q (w 0x38406981570031 0x4760ab80d6821b 0x56c00c80610ea1 0x300408a80f702ae) (w 0x47200cc153021e 0x43407d804d050e 0x660a9801901ca 0x1863af805f0eb9))) (q (q (w 0x6600c831f0435 0x67a072c15f0f69 0xa843dd410d82be 0x3dc07280e102be) (w 0xa072c01901f6 0x3744b34115917e 0x55c0af810d0f02 0x660a9801901ca)) (q (w 0xa072c26d0229 0x33c13d41158366 0x3f208fc295023b 0x1abc15988cb1576) (w 0x3f6330896b16fa 0x2f2a003c6bb000d 0xb3c64588ef15f2 0x1c4079412382be)))) (q (q (q (w 0x49635a8ca881e7 0x2df2079c0f30005 0x11ec115412f895a 0x23e21a808e8267) (w 0xaea09ac5130689 0xd3c1f641418072 0x5461368678829f 0x194c14782c100ad)) (q (w 0x55612c800280af 0xa0acc25b0005 0x64c001415b84ba 0x59e133800282c7) (w 0xa0b7c5930005 0x1664001417b8b3e 0x60e134800282ff 0xa0c2c1c30005))) (q (q (w 0x1c4001418784a2 0x196032800280e3 0xa0c8c1ad0005 0x76400141938336) (w 0xeb20cac1670007 0x424048419780e2 0x53e0a785e48213 0x666032802b01e5)) (q (w 0x2e5a0cdc0710191 0x58c00f419d886a 0x365a00fc0c9195e 0x454079419f8cce) (w 0x56c0c381f48347 0x64411682a8834b 0x6be08a8b14835b 0xeba006c00d0299))))) (q (q (q (q (w 0x291a0a6c071022e 0x35408741b18132 0x6d60328da88367 0x367408980fb01e5) (w 0x6ce07b81b2836f 0x6e60db805b01e5 0x10e0db804301e5 0x6ce0d981b50371)) (q (w 0xabc180865712e5 0x2644b780f10552 0x5c443241c38cca 0x7360b18040838f) (w 0x40e08a81030551 0x74607f80710221 0x6a43298a6d0f4d 0xc5c3308ce5120a))) (q (q (w 0x43c035817c83ab 0xf9405141d78222 0x60c00183b10092 0x28e21783b7022e) (w 0xc04156827318c5 0x188a0ecc65f0652 0x28c0be41db822e 0x3ec08a8ce48147)) (q (w 0x13ac0d4857483bb 0x2d62ed870d016a 0x69c0fa8281003d 0xc06481550066) (w 0x24ea00fc17f0132 0xf607f803d0132 0x67c00182810349 0x6be47d81ae834f)))) (q (q (q (w 0x7961b5859b03fd 0x6620f3cdaf036d 0x77c00141998132 0x7d20efc2a9055e) (w 0x25ac14082a90322 0x56c04841eb8cf2 0x7ee23c804e83e3 0x7fe04c80f90005)) (q (w 0x3cc0aa80650399 0x195c32c8283081e 0x7360d881dd0132 0x17f432b817f0af5) (w 0x19740e681b10132 0x6ee07b81ba8363 0x8e20e2c6610389 0x3220e6c09902de))) (q (q (w 0x45402d820183be 0xc5c0b383428407 0x87628b82908433 0x40a075c4b701d5) (w 0x4540ca421f862e 0xbc2112c05b022e 0x45c493422b8072 0x5400b80f2845b)) (q (w 0x134c26180118022 0x18b40c38092802b 0x1fa200bc117045a 0x72468b409380e6) (w 0x56c31b422d804a 0x139a118c0870b8a 0x23ec621836d043a 0x10d408b814d00e2))))))))) (q (q (q (q (q (q (q (q (w 0x10a11ac16d0796 0xc5c0bc81b50376 0x6ce0bc81b28087 0x1aa41c68653079d) (w 0x144c18b80531426 0x2c243c041b58cbe 0x9241808ab50206 0x40e3b0810d1586)) (q (w 0x6a424a837d0ae5 0x151c1ce819f0d42 0x3fc32f86570caa 0xa0c2298c4e821b) (w 0x16c03280f28473 0x82c10880908477 0x2a4024809e8417 0x5640488003041e))) (q (q (w 0x58c0d1409f80d6 0xa0c11d40a983be 0x276180809c82c7 0x3fc14e811f02a1) (w 0x34c0c6411f8cbe 0xa7c0dc415181ee 0x3840d141b984da 0x19840a8818d0646)) (q (w 0x476138811c8347 0x1ea0efc2db0fd1 0x19c414d811d0112 0x83e5cd83b480f7) (w 0x3f2108c2c90245 0x1abc15a811f0536 0x54408281b881fb 0x1fe330807f0346)))) (q (q (q (w 0x6e6357808705e9 0x5b4180880f0651 0x1964089890302a6 0x8ec289847501fe) (w 0x120c0fe42418796 0x4fe358813f03da 0x7b602f8063006d 0x3fc079823b1b75)) (q (w 0x7f60b5821f0376 0x19c405d82ef0525 0x24210fc3170d66 0x20c2126c1eb0152) (w 0x13ac5dd40938126 0x34406d86db01e6 0x10fc275847484a3 0x9443bb89991382))) (q (q (w 0x9460a987ed0fee 0x34406d81af01e5 0xb240e940db83a2 0x1e0c53b85dd0382) (w 0x424020817b0352 0x1d44017815909e2 0x43411c8d2301de 0x7ac0fb81d1017e)) (q (w 0x1e343388b2101fe 0x37340a980bd01b6 0x842017c22900e2 0x13c419683290486) (w 0x2c8401788bb0602 0x36c3c5878d0f0a 0x54c05e865f0452 0x7ac0f480711b9a))))) (q (q (q (q (w 0x5a4081402f81fe 0x1e0416881d881df 0x944017884d01de 0x37340a981d101fe) (w 0x28c258402f80e2 0x2040548ab101a2 0xbc08b815b0212 0x37340e881eb091e)) (q (w 0x84038865f01fe 0x2834079402f88f2 0x15a41b583730962 0x3572051c65f0102) (w 0x10b424e80b30302 0x2ac40ad84b10122 0x123c10580a302e6 0x3fc10181d103d6))) (q (q (w 0x1c432f802f0b0a 0x28e20a8bca805f 0xc0c091820f065d 0x28c3908797060e) (w 0x3be27880bd1642 0x12c2081c22d0481 0x31340a683e1043a 0x10d408b86b51886)) (q (w 0x40e03885130206 0x150c0a681c90469 0x43621a86b5189a 0x52081c103005d) (w 0x8b43fc40c7818e 0x40c0178513021a 0x324404e8cd2805f 0x7443be80bf05a2)))) (q (q (q (w 0x1fa441280ff01b6 0x4fc418409d805e 0x40e01787e9013a 0xb44418892b0049) (w 0x27401787e90206 0x4940638830804b 0xbc04e8025086a 0x20ec0af80ee804b)) (q (w 0x2c41a883f0016 0x11f42c581c6805f 0x20da017c02f013b 0x6e400189d11772) (w 0xdc11f83010d5e 0x19840af832f0652 0x31e038800b022e 0x322c38e87430119))) (q (q (w 0x15245e08b4316d6 0xdc1bc883702be 0x182c34780c7058e 0x20d441d8839005e) (w 0xbdc1bc408d8016 0x11ec41b877f006e 0x13c0e385890452 0xbe012802f011a)) (q (w 0x2360388a35036d 0x29c445d40c782da 0x318c0e582730602 0x1ac433080c701ae) (w 0x9401781ed006e 0xbc09c8036805f 0x3c4033402f804a 0x8cc04f820d03d6)))))) (q (q (q (q (q (w 0x20ac0b481291826 0x7aa04fc17b0ffa 0x2040c980ef8186 0xb44197823f0122) (w 0x1c404f877d02ca 0x1d74414805902f6 0x20c4338882f1a46 0x57c0dc409f904e)) (q (w 0x27e4188827013e 0x5743ae81690119 0x20ac02e82d6811b 0x91c41281650ffa) (w 0xb44669832f1782 0x2094046877d02ca 0xbdc0978232811b 0x1412081c8310efa))) (q (q (w 0x8fc4e880030bb2 0xb446698ab50602 0x1abc330810302ca 0x23441781171062) (w 0x1c44128829013e 0xbc01287e91046 0x9240ed882e811b 0x89c2a281770162)) (q (w 0xc0411f8abb0426 0xb440ab81cb065e 0x23c33080c701ae 0x1fa441886b1016e) (w 0x2360468025005e 0x208c41887e51049 0x27e413882f0fd2 0x170c0d281850389)))) (q (q (q (w 0x3d42878227045e 0x1ad4118896b05ba 0x20bc413809f086a 0x20a4046858b0b12) (w 0x47c012c025005e 0x7c2017c0250436 0xf5c515408d819e 0x19c408e8c4f02a2)) (q (w 0x176401b826d0cc2 0x28c3928719073e 0x153441b854909e2 0x200441d88390216) (w 0x20d401280191642 0x27e017800b03be 0x9401b800b01f9 0x2c017809f107e))) (q (q (w 0x1ee358807a813f 0xada051c60b006e 0x2141d740b186fa 0x10d435a80631886) (w 0x20dc051883f022e 0x2c0ef80710216 0x2c04f802f1072 0xbc04e800b804a)) (q (w 0x5042c48836810b 0x21401b800102e2 0x6017800b004a 0x9406e82751061) (w 0x9403f400b8002 0x2160b2825e80ff 0x53c00d80c30345 0xc1404287210dd2))))) (q (q (q (q (w 0x1fc413854900b2 0x1fa4012882502ca 0xbc41187fd1056 0x1df4414882f0b16) (w 0x3ba005c0010016 0x20c202cc0cf0116 0x4012800b00f6 0x1ee052852c8017)) (q (w 0x176411882500ba 0x10d435a84990299 0xb7c02b826f00ba 0x61c0d282d500aa) (w 0x7ac04880fb0186 0x234330801900b2 0x43f4802500e2 0x60058117005e))) (q (q (w 0x2e423806f1069 0x7ac05481550211 0x6ec07f850903a2 0x213a012c66100e2) (w 0x13ac302812d00f6 0x110c63f819102a6 0x2dd414580ff0a12 0x418b866103fa)) (q (w 0x14c1c381b4805f 0xbe000802f0d72 0xcf427581531381 0xdc3648993006a) (w 0x424f802f0016 0x14e1b988048017 0x4017818f0015 0x198410f88308017)))) (q (q (q (w 0x3ca017c0010016 0x6ec0ee802500a6 0x96000817b00e2 0xfac2758c470eb9) (w 0x1a2029c0ff0886 0xecc242848100ce 0x264c0ea84eb01e2 0x14c41188310d66)) (q (w 0xbc3be83171056 0x6ec0ee80f30036 0x209c4148001093e 0x24c0058825004a) (w 0x2e000800b0642 0x1c40dd80ff0499 0xdc0b381170cc2 0x1adc33082191312))) (q (q (w 0x802000c0010016 0x51404c80ff0332 0x39a005c16f0a96 0x5fc038819706e6) (w 0x6e1a980cb071a 0xc102896b05c9 0x2640bf80710336 0x6940ff40258002)) (q (w 0x32bc07b831b0476 0x3e404c8889050a 0x55c55a402f8bde 0x23c09a854280a7) (w 0x15e35880b71462 0x23ea02cc0ff04a9 0x1c403a84911b92 0x197c02ec44b01fe))))))) (q (q (q (q (q (q (w 0x64c0484067804a 0x1be032817b00d3 0x81a03ac0e301e5 0x20ca03dc11700e2) (w 0xac11d407f8136 0x23607c8099034e 0x211a040c0810121 0x5dc4b44095812a)) (q (w 0x124c23280108137 0x27e06a823a813b 0x102040c17b0101 0x52c1cc81110166) (w 0x34411d40a38476 0x532052c113021e 0x20a054c423070e 0x1bc28040d18c56))) (q (q (w 0x2b418a80331486 0x2640bf854b024e 0x58c10040338cca 0x199407c8099055e) (w 0x1d606a807480df 0x137406f80e90441 0xaa408a8074815b 0x80c03a40d583ae)) (q (w 0x17ec09840dd8222 0x3a607b823a81c7 0x79a077c03910b5 0x42035c17700d6) (w 0x1dfa028c95900a2 0x1faa078c78d000a 0x1faa07ac841183a 0x20c2b840fb80e6)))) (q (q (q (w 0x3ec42040838ade 0x11e4122820881f7 0x40e13e884281fb 0x42643380671071) (w 0x4363fd80670fd5 0x47e41a806710a1 0x25643280950f09 0x20d2091c4fd061d)) (q (w 0x24c412412581f6 0x4a60478b96824f 0x4b642e8067106d 0x21da097c0290fd5) (w 0x82098c83f00ce 0x2f40c4413f8266 0x516099883a8283 0x24a0a5c0250155))) (q (q (w 0x284092805f000a 0x214401188328127 0xd2c036402380ce 0x12ac46381370c96) (w 0x23c29d81350182 0x2dc3588057042a 0x12c4218ceb11a2 0x8c0a580a1000a)) (q (w 0x1e3c033877e8047 0x1b6012883280af 0x1f6279807d0a61 0x1c40128c750005) (w 0x2c204804f0676 0x199404c80cd039a 0x210403181248017 0x672031c83f009e))))) (q (q (q (q (w 0x1e2a05bc0f900e2 0x7400881cb001e 0xaa401584650602 0xe4c04c80ff1276) (w 0x5fc094400f8cc6 0x6646e6401d80e2 0x125c3fb40c18532 0x3e03180b7001e)) (q (w 0x2560848cdb0129 0x2de3f8812b10c9 0x18c00780cd812a 0x211c046884c801f) (w 0x88a046c063001e 0x1dfa052c0a5146a 0x13c0928cdb018e 0x32c08288cc8253))) (q (q (w 0x37c03a88d90696 0x2a840258659042a 0x1ac43388add128e 0x182c190884119da) (w 0x13c0948843004a 0x1fac49782a68097 0x23441c81290096 0x2c5405182a88097)) (q (w 0x3fc015809b033e 0x72046c0670132 0x12c04a801d9412 0x2340bc80c0812b) (w 0x2dc00e804a811b 0x12a04ac04b012a 0x12e04a8847007a 0x182c41c816f0015)))) (q (q (q (w 0x232005c04b001e 0x334005800f0c16 0x6c423400b8016 0x2e025800b009e) (w 0x21d400589a500dd 0x182007c00b000a 0xc2c11f818305d6 0x1bc061806503fe)) (q (w 0x17c23c800f105e 0x1fe2007c00b03f6 0x6e0fd80050366 0x26403780e90329) (w 0x6c417833701f2 0x7ec02f8479001e 0xd5401b400f8016 0x6e347800b08f2))) (q (q (w 0x1403584c90ed9 0xaaa025c00b03f6 0x202c0828aaf06e2 0x79c1008003040a) (w 0x2640d9806b0336 0x7ec0bf80710cca 0x3c005804b0c16 0x8ec064400f8036)) (q (w 0xbc03780c501ee 0x3f200dc0f90132 0x1ec1c48011028e 0x17c03680711532) (w 0x21d400581fb001e 0x17c007806d000a 0x3c2008c00b03f6 0x1db41248053004e)))))) (q (q (q (q (q (w 0x1b4002847900d6 0x7ec007801100be 0x3f40fd40118016 0xbe00287f8804f) (w 0x2c0fd80430016 0x3c0368011004e 0x3e00581fb00be 0x46087809f0225)) (q (w 0x2c23c800f038d 0xc0a98118801f 0x5fc038809903ce 0x65c1b880e6804f) (w 0x5fc038838d09aa 0x88c09d8d828097 0x6c421820101c6 0x210401386650132))) (q (q (w 0x1164038817f0096 0xcbc235880e8037 0x31411f8d8301c6 0x66c0018153158a) (w 0x26433281e70402 0x1c400d800508b2 0x14436818902fe 0x15ac00780bd0036)) (q (w 0x6e0b583e88007 0x1443c81b10ff1 0xf442140278006 0xc013810d0362) (w 0x3c27a81c2804f 0x1faa013c0270ad6 0x1c400f404b8096 0xc013804b0072)))) (q (q (q (w 0x4e40c480aa8007 0x9405e8037028a 0x3e001856b001e 0x26400f81950065) (w 0x5fc0388003004a 0x5ac0524003801e 0xe01e8002801f 0x460f380e90021)) (q (w 0x37200fc0750221 0x9e038800d158a 0x2b1a019c16905fd 0x2ad4669830503c6) (w 0xcc3c6880f010a 0x152405e852500fa 0x8ac0e381531782 0xce00288750006))) (q (q (w 0x1ac3c682170ed9 0x21d4019804f018e 0x19840a98027022e 0x4fc43c80ef0022) (w 0xf60028003005e 0x5d4013811705fd 0x21e40d980110cc2 0xf60018005007a)) (q (w 0x183c25688e70d59 0x88c0418d830bb2 0x91c18080d50606 0x1dfc1688ab519a6) (w 0x8c3388525015a 0x15240988bc11082 0x4b42c2811702a6 0xe403880270022))))) (q (q (q (q (w 0x42441d84590fd6 0xf442186610006 0xe6c21d83a88047 0x9c05d84a4804f) (w 0xdc46c1801102ea 0x1d3c11d860b0036 0x77402181bb0206 0xf442180230642)) (q (w 0x2b1400f401b8006 0x3608b8225001a 0x1ec0a680b1133d 0xcc3628413022e) (w 0x1a3c29284f50a62 0x8ac0a281c70036 0x54c07780390006 0x7e00287f90022))) (q (q (w 0x13c0638cdb0f19 0x1400d87f9003e 0x21d4038800c803f 0x6cc02784f5046e) (w 0xc00281c7003e 0x20ec0a0400d8036 0x1dfc66d801a803f 0x340388841015a)) (q (w 0x360c256852e8047 0x1d7c20d870d0446 0x494097817513a6 0x54c2c480230fd6) (w 0x210401c8011106e 0x6c347800d1072 0x11ec419400d8006 0x46001800d0002)))) (q (q (q (w 0xdc09c81450282 0x336c06b401b801a 0x6c0508023818e 0x4400680370272) (w 0x13d411b80288037 0xdc0e3847b024e 0x4008801b0642 0x210a008c003001a)) (q (w 0x340008011003e 0x8c41a401b8006 0x400888430036 0x2be200dc003001a) (w 0x19ac01f81ab0de6 0xe1429a81230496 0x4bc2ed8c471406 0x210c05e89d3027a))) (q (q (w 0xc41c883b0002 0x4400d8125006e 0x162c014401f801a 0xdc00d8139003e) (w 0x3400080111072 0xf8c00b40018006 0x45c05483b104ca 0x1dda006c071086a)) (q (w 0x1fa2008c0bd0312 0x13f400880091382 0x199c02e84790042 0x40388dcd02a6) (w 0xb1c003878a802f 0x2744ba8ab30492 0x1e043bb878d129e 0x37340a980ff0cce)))))))) (q (q (q (q (q (q (w 0x406d801700e2 0x1fb4494800c800f 0x3405a87f6801b 0x336c3fc87ed08ca) (w 0x3fc0338003000e 0x36c00b800b0cce 0x1a2003c00108f2 0x2fc220400d810e)) (q (w 0x199c6e6811102a6 0x200bc00101fe 0x8ec00b401b81b6 0x1dba00bc2d10506) (w 0x334c0b0811f0136 0x5c15683010652 0x43400d805705a2 0x199c0338479000e))) (q (q (w 0x29a003c00101fe 0x10e4024800d0102 0x25c0f280a90306 0x440be8009049e) (w 0x6c23c80210006 0x3fc03882011b9a 0x1c2c280010cce 0x240f087ec8013)) (q (w 0x14e46b440098036 0xf8c0b987410c5a 0x644304836b0062 0x804088891b0762) (w 0x274101808f1b9a 0x1614033800300e2 0x162433380ff08ca 0x423c85250016)))) (q (q (q (w 0x260038009001b 0x20cc42880bf01d5 0x17400682d10222 0x24086805700e2) (w 0x19c23c80070036 0x1e00080ff0cce 0x111c15683390821 0x2440f781910166)) (q (w 0x59c08b80a9034e 0x1c40888dcd0cce 0x2d43c2400981fe 0x270405a8828801b) (w 0xfac0e784fd001a 0x4441798009093e 0x199c02e80ff00e2 0x40338479001e))) (q (q (w 0x22006c0070006 0x2d44268009844a 0x19c23c800d0016 0x1c00080ff0006) (w 0x5e40388dcc8017 0x4c2006c0070002 0x1fc3b781cf1b42 0xc02e83eb0012)) (q (w 0x11e400780ff0cce 0x340058851000e 0x202005c00100ce 0x5cc0c8844702aa) (w 0xc03880090402 0x407f866700ce 0x340058585000e 0x86a001c10b0003))))) (q (q (q (q (w 0x411e40078002 0x2e00081068013 0x34a006c00104c5 0x406c400f8002) (w 0x5e00080e08023 0x9b200dc00101d9 0x418c401f8002 0x9e000827a8047)) (q (w 0xae2014c0010529 0x40de40318002 0xf600082d28067 0xc7201fc0010621) (w 0x418f40438002 0x12e00083228093 0xda2027c0010291 0x41ba40538002))) (q (q (w 0x186000818c80bb 0xa1a032c0010bc9 0x41bb40698002 0x1be00081be80d7) (w 0xb5203ac0010791 0x40fc407b8002 0x116000804480ff 0x46a009c0010025)) (q (w 0x41dc40818002 0x23600080b8810f 0x62045c0010115 0x406740198002) (w 0xb6000802c811f 0x22203bc00100ed 0x402a40898002 0x246000815080ab)))) (q (q (q (w 0x39204ac0010239 0x402c40978002 0x1660fd811e8003 0x176c2c080d103e5) (w 0xfc03b80f28137 0x27604b8077808a 0x30c02d81ad0081 0x11401c803f00ee)) (q (w 0x20c404480290322 0x11ec00140398072 0xda001c039013a 0x22c00440398296) (w 0x404030403f8036 0x25c01f80f30022 0x20d2008c667003e 0x5c07940418312))) (q (q (w 0x3fc0388111001e 0x23c0fa4045812e 0x3c01e800d0586 0x102007c05501e6) (w 0x1143f588011076 0x6c045800c807b 0x4c01e400d81e6 0x3602e800c8037)) (q (w 0x40168029001d 0x3fc0274001812e 0x2d240c585bc801f 0xeac1af80651a76) (w 0x1bb439c803b06fa 0x1c9437d84130dca 0x3504298811700e2 0x16242a4807d010a)))))) (q (q (q (q (q (w 0x64244813f09ea 0x1402480350666 0x30a01ac00308f2 0xabc004803b8116) (w 0x23404c866500f6 0x1400f8035038e 0x11ec05e84790242 0x32004c01b000e)) (q (w 0xd60c881150052 0x1a004c0130011 0x11c42d403d800a 0x70c0e340418006) (w 0x1ba023c479046e 0x13d40234049800a 0x6a004c0090036 0x52004c00903f6))) (q (q (w 0x3c029806b0816 0x2435d868f005a 0x216442d88370cce 0x11e402040158006) (w 0x199c0004015802a 0x24292800700c6 0x10c04c8c308003 0x3cc22981010056)) (q (w 0x199c04b80950066 0xa200dc003003e 0x1e4013402b8322 0x18e416386bb0d0e) (w 0x27d455980370cd2 0x2423c8019007a 0x1a013c001002a 0x9c23c801305f2)))) (q (q (q (w 0xec0cd40278002 0x199404c801f055e 0x17c23c803d0286 0x9c2c485850012) (w 0x1ba00ac001002a 0x9e23c85250126 0x600a849b0001 0x740bb8ac30ec9)) (q (w 0x430580090a12 0x21c1c880f2802b 0x1d7c163807f086e 0x20e45618ab302fe) (w 0x241858001002a 0x13145e0809a802b 0x8400c830b002a 0xc41b80010b1a))) (q (q (w 0x24d40264015808a 0x1ac0798d050342 0x2440348029002e 0x199c07f802d001e) (w 0x20a007c0090d1e 0x15245e084c50c56 0x3a00bc0010bb6 0x3ec004800700e6)) (q (w 0x5a007c0150012 0x1042c681330032 0x9c00784790002 0x3ca000c00f0012) (w 0x2c01980af011a 0x641808329058e 0x2640138caf055e 0x71c332801f0012))))) (q (q (q (w 0x600784790002 0xfc42182230095 0x400f8011006a 0x6c015819e8013) (w 0x1c00f80090072 0x140a540098002 0x4003800908f2 0x4c3fd40058642)) (q (w 0x40a003c001000a 0x1b400380670092 0x1faa004c001000a 0x19c0368005005e) (w 0x1d7a005c001000e 0x12b43c882a300a2 0x2040188057001a 0x1bc07a802300ea))) (q (q (w 0x1c033860b000a 0x2403680010006 0x19c02480010016 0xe000806d000e) (w 0x6001800100b1 0x1400080270249 0x600380670006 0x1c00084590049)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h60 h62 h64 h76 h79 h81 h91 h92 h100 h108 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4083,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R u101 Z1986 101),Z2852⟩,⟨(R Z295 u69 69),(R u121 (R u91 Z1274 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3200⟩,⟨(R u91 Z554 91),Z1553,(R u15 Z2395 15),Z3546⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,Z2645,Z3952⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R u100 Z2042 100),Z2894⟩,⟨Z401,(R (R Z1340 u92 92) u122 122),(R u101 Z2304 101),Z3247⟩,⟨(R (R Z665 u69 69) u79 79),Z1606,(R Z2433 u79 79),Z3661⟩,⟨(R Z930 u81 81),(R u100 Z1851 100),(R u100 Z2692 100),Z4001⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4131 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨Z466,(R u85 Z1482 85),Z2356,Z3310⟩,⟨Z719,(R Z1653 u92 92),Z2485,Z3823⟩,⟨(R Z985 u81 81),(R u101 Z1895 101),Z2790,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4149,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1223,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u76 Z499 76),Z1533,Z2377,Z3446⟩,⟨Z791,Z1729,(R Z2588 u122 122),Z3909⟩,⟨(R u21 Z1052 21),(R u101 Z1936 101),Z2814,(R Z4048 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4087,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1105 85),(R u101 Z1996 101),Z2858⟩,⟨(R u15 Z305 15),Z1294,Z2211,(R Z3207 u122 122)⟩,⟨(R u76 Z602 76),Z1562,(R u15 Z2401 15),Z3601⟩,⟨Z901,(R u100 Z1797 100),(R u60 Z2649 60),Z3956⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4117,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),Z2046,Z2903⟩,⟨Z405,(R (R u91 Z1388 91) u92 92),(R u101 Z2320 101),Z3261⟩,⟨Z671,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨Z936,(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2716 21) 37),Z4009⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4135,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1202,(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨Z478,Z1501,Z2362,(R Z3316 u124 124)⟩,⟨(R u15 Z730 15),(R Z1657 u92 92),(R u57 Z2490 57),Z3866⟩,⟨Z1021,(R u101 (R Z1904 u69 69) 101),Z2794,(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4154,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1227,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3105⟩,⟨Z503,Z1539,Z2381,Z3495⟩,⟨(R u76 Z814 76),(R u100 Z1749 100),(R Z2593 u122 122),Z3913⟩,⟨(R u85 Z1060 85),(R u101 Z1940 101),Z2826,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R u101 Z2000 101),Z2875⟩,⟨(R (R Z350 u69 69) u79 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2220 u108 108),Z3226⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u91 Z1580 91),Z2413,Z3635⟩,⟨Z920,(R u100 Z1801 100),(R u100 Z2676 100),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4122 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),Z2051,Z2908⟩,⟨(R u65 Z437 65),(R (R u91 Z1392 91) u92 92),Z2333,Z3293⟩,⟨(R Z697 u142 142),Z1634,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨Z969,(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2742 85) 101),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4140,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨(R u76 Z486 76),Z1512,Z2368,Z3321⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 (R u1 Z1672 1) 37),Z2547,Z3896⟩,⟨(R Z1036 u92 92),(R u37 Z1908 37),Z2799,Z4039⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4160,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1232,(R (R Z2166 u108 108) u122 122),(R u121 Z3132 121)⟩,⟨Z512,Z1543,(R u15 Z2386 15),Z3505⟩,⟨Z818,(R u100 Z1753 100),(R (R Z2616 u59 59) u179 179),Z3941⟩,⟨(R u85 Z1068 85),(R u37 Z1959 37),Z2838,Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4096,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1128,Z2025,(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z375 u136 136),(R (R Z1336 u92 92) u122 122),(R u37 Z2278 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z622 15),Z1588,Z2425,Z3645⟩,⟨Z924,Z1811,(R u100 Z2683 100),Z3990⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4126,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),(R u100 Z2056 100),(R u57 Z2923 57)⟩,⟨(R u65 Z447 65),(R u21 Z1458 21),Z2344,Z3300⟩,⟨Z710,Z1642,Z2471,Z3810⟩,⟨(R u91 Z979 91),(R u101 Z1890 101),Z2765,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4144,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1219,Z2117,(R u121 Z2944 121)⟩,⟨Z495,Z1527,Z2372,Z3328⟩,⟨(R u15 Z781 15),(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),Z3903⟩,⟨(R Z1040 u92 92),(R u37 Z1914 37),Z2806,Z4043⟩⟩,⟨⟨⟨Z287,(R Z4167 u62 62),Z287,Z287⟩,(R Z1256 u27 27),Z2170,(R u121 Z3144 121)⟩,⟨(R u76 Z542 76),Z1547,Z2390,Z3521⟩,⟨(R u76 Z822 76),Z1758,Z2641,Z3947⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),Z2842,(R Z4077 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4084,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1085 21),(R u101 Z1987 101),Z2853⟩,⟨(R Z296 u69 69),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3204⟩,⟨(R u91 Z558 91),(R u15 Z1556 15),(R u15 Z2398 15),Z3551⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1787 u36 36),Z2646,Z3953⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1140 21),(R u100 Z2043 100),Z2895⟩,⟨Z402,(R u91 Z1379 91),(R u101 Z2311 101),Z3258⟩,⟨(R (R Z666 u69 69) u79 79),Z1608,(R Z2434 u79 79),Z3663⟩,⟨(R Z932 u81 81),(R u100 Z1857 100),(R Z2695 u124 124),Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1191,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨Z469,(R u85 Z1487 85),Z2358,(R Z3311 u124 124)⟩,⟨Z720,(R Z1654 u92 92),(R Z2486 u108 108),Z3825⟩,⟨Z1016,(R u101 Z1896 101),Z2791,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4150,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1224,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u76 Z500 76),Z1536,Z2378,Z3449⟩,⟨Z792,Z1732,(R Z2589 u122 122),Z3910⟩,⟨(R u21 Z1053 21),(R u101 Z1937 101),Z2815,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R u101 Z1997 101),Z2859⟩,⟨Z333,Z1305,(R Z2217 u108 108),(R Z3209 u122 122)⟩,⟨(R (R u76 Z612 76) u92 92),(R u15 Z1563 15),(R u15 Z2402 15),Z3602⟩,⟨Z902,(R u100 Z1798 100),(R u60 Z2652 60),Z3957⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4118,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R u100 Z2048 100),Z2905⟩,⟨(R u1 Z408 1),(R (R u91 Z1389 91) u92 92),Z2325,Z3262⟩,⟨Z683,(R (R Z1630 u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3670⟩,⟨(R (R Z957 u20 20) u27 27),(R u100 Z1867 100),(R u37 (R u21 Z2719 21) 37),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1203 u20 20),(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨Z479,Z1503,Z2365,Z3317⟩,⟨(R u15 Z731 15),(R Z1658 u92 92),(R u121 Z2516 121),Z3868⟩,⟨Z1022,Z1905,Z2795,Z4035⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4155,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1229,Z2152,(R u57 Z3117 57)⟩,⟨Z504,Z1540,Z2382,Z3500⟩,⟨(R u76 Z815 76),(R u100 Z1750 100),Z2594,Z3914⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),Z2829,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1110 85),Z2011,(R (R Z2880 u64 64) u184 184)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1313 u58 58) u154 154),(R Z2221 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1583,Z2414,Z3637⟩,⟨Z921,Z1808,Z2677,Z3983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),Z2052,Z2909⟩,⟨(R u65 Z440 65),(R u91 Z1393 91),Z2336,Z3294⟩,⟨Z698,Z1635,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u91 Z970 91),(R u37 Z1880 37),(R u101 (R u85 Z2745 85) 101),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,Z1216,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨(R u76 Z488 76),Z1514,Z2369,Z3322⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),Z2551,Z3898⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),Z2802,Z4040⟩⟩,⟨⟨⟨Z261,Z4161,Z261,Z261⟩,Z1235,(R (R Z2167 u108 108) u122 122),(R u121 Z3137 121)⟩,⟨(R u15 Z525 15),Z1544,Z2387,Z3506⟩,⟨Z819,(R u100 Z1754 100),(R (R Z2618 u59 59) u179 179),(R Z3943 u20 20)⟩,⟨(R u85 Z1073 85),(R u37 Z1960 37),Z2839,Z4073⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4099 u62 62),Z35,Z35⟩,Z1129,Z2031,Z2887⟩,⟨(R Z378 u136 136),(R (R Z1337 u92 92) u122 122),(R u37 Z2281 37),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z643 u5 5),(R u91 Z1592 91),(R Z2430 u79 79),Z3647⟩,⟨Z925,Z1817,(R u100 Z2685 100),Z3995⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1171 85),Z2057,(R u57 Z2924 57)⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),Z2347,Z3304⟩,⟨Z712,Z1646,(R Z2482 u108 108),Z3816⟩,⟨(R u91 Z980 91),(R u101 Z1891 101),Z2766,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4146 u62 62),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1220,Z2124,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u76 Z496 76),Z1529,Z2373,Z3352⟩,⟨(R u15 Z785 15),(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178),Z3905⟩,⟨(R Z1041 u92 92),(R u101 Z1932 101),Z2811,Z4044⟩⟩,⟨⟨Z288,(R u121 (R u91 Z1265 91) 121),Z2185,Z3193⟩,⟨(R u91 (R u76 Z546 76) 91),Z1548,(R u15 Z2391 15),Z3522⟩,⟨Z823,Z1763,Z2642,Z3948⟩,⟨(R u21 Z1078 21),(R u37 Z1971 37),Z2849,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4085,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1103 85),(R u101 Z1988 101),Z2855⟩,⟨(R Z297 u69 69),(R u121 Z1280 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨(R u76 Z592 76),Z1557,Z2399,Z3559⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1788 u36 36),Z2647,Z3954⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),(R u100 Z2044 100),Z2899⟩,⟨Z403,(R u91 Z1381 91),(R u101 Z2313 101),Z3259⟩,⟨(R (R Z668 u69 69) u79 79),Z1609,Z2435,Z3665⟩,⟨(R Z933 u81 81),(R u100 Z1860 100),Z2700,Z4005⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4133,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z476,Z1496,Z2359,(R Z3313 u124 124)⟩,⟨Z722,(R Z1655 u92 92),(R Z2487 u108 108),Z3854⟩,⟨Z1018,(R u101 Z1898 101),Z2792,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4152 u62 62),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1225,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u76 Z501 76),Z1537,Z2379,Z3491⟩,⟨Z793,(R Z1734 u36 36),(R Z2591 u122 122),Z3911⟩,⟨(R u21 Z1057 21),(R u101 Z1938 101),Z2823,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4089,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u101 Z1998 101),Z2862⟩,⟨Z336,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2218 u108 108),(R Z3210 u122 122)⟩,⟨(R (R u76 Z613 76) u108 108),(R u15 Z1569 15),Z2409,Z3613⟩,⟨Z903,(R u100 Z1799 100),(R u60 Z2658 60),(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4119,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),(R u100 Z2049 100),Z2906⟩,⟨(R u1 Z414 1),(R (R u91 Z1390 91) u92 92),Z2329,Z3263⟩,⟨Z690,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u91 Z967 91),(R (R u100 Z1868 100) u108 108),(R u37 (R u21 Z2720 21) 37),Z4015⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4137,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨(R Z480 u12 12),Z1506,Z2366,Z3318⟩,⟨(R u15 Z743 15),Z1659,(R Z2537 u81 81),Z3871⟩,⟨Z1027,(R u37 Z1906 37),Z2796,Z4036⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4158 u62 62),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1230,Z2161,(R u57 Z3118 57)⟩,⟨Z505,Z1541,Z2383,Z3501⟩,⟨(R u76 Z816 76),(R u100 Z1751 100),Z2600,(R Z3916 u62 62)⟩,⟨(R u85 Z1064 85),Z1957,Z2830,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),Z2019,(R (R Z2881 u64 64) u184 184)⟩,⟨Z353,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2222,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u91 Z1584 91),Z2416,Z3641⟩,⟨Z922,Z1809,(R u100 Z2679 100),Z3987⟩⟩,⟨⟨⟨Z87,Z4124,Z87,Z87⟩,(R u85 Z1168 85),(R u100 Z2054 100),Z2910⟩,⟨(R u65 Z441 65),(R u21 Z1449 21),Z2340,Z3298⟩,⟨Z700,Z1640,Z2465,Z3747⟩,⟨(R u91 Z971 91),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4142,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,Z1217,(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨(R u76 Z489 76),Z1517,Z2370,Z3325⟩,⟨(R u15 Z779 15),(R u37 (R u1 Z1678 1) 37),Z2557,(R Z3900 u20 20)⟩,⟨Z1038,(R u37 Z1911 37),Z2803,Z4041⟩⟩,⟨⟨⟨Z262,(R Z4163 u62 62),Z262,Z262⟩,(R u57 Z1242 57),(R Z2168 u122 122),(R u121 Z3138 121)⟩,⟨(R u15 Z530 15),Z1545,Z2388,Z3517⟩,⟨(R u76 Z820 76),Z1755,(R (R Z2619 u59 59) u179 179),Z3944⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1961 37),Z2840,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4100 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),(R Z2033 u36 36),Z2888⟩,⟨Z399,(R (R Z1338 u92 92) u122 122),(R u37 Z2284 37),Z3245⟩,⟨Z651,(R u91 Z1597 91),(R Z2431 u79 79),Z3649⟩,⟨Z927,(R u100 Z1845 100),Z2686,Z3997⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1180,Z2061,(R u57 Z2925 57)⟩,⟨Z455,(R u85 Z1478 85),(R Z2353 u62 62),Z3305⟩,⟨Z715,Z1647,(R Z2483 u108 108),Z3817⟩,⟨Z981,(R u101 Z1892 101),(R Z2777 u62 62),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4147,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1221,Z2126,(R u121 Z3036 121)⟩,⟨(R u76 Z497 76),Z1530,Z2374,Z3412⟩,⟨(R u15 Z786 15),(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178),Z3907⟩,⟨(R u21 Z1045 21),(R u101 Z1933 101),Z2812,Z4045⟩⟩,⟨⟨Z291,(R u121 Z1268 121),Z2188,Z3198⟩,⟨(R u76 Z547 76),Z1550,(R u15 Z2392 15),Z3524⟩,⟨(R Z827 u79 79),Z1765,Z2643,Z3950⟩,⟨(R u21 Z1080 21),(R u37 Z1972 37),Z2850,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4086,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1104 85),(R u101 Z1995 101),Z2856⟩,⟨(R Z298 u69 69),Z1288,Z2207,(R Z3206 u122 122)⟩,⟨(R u76 Z596 76),(R u15 Z1561 15),(R u15 Z2400 15),Z3560⟩,⟨Z883,(R u100 Z1796 100),Z2648,Z3955⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),Z2045,Z2901⟩,⟨Z404,(R u91 Z1384 91),(R u101 Z2317 101),Z3260⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2437,Z3666⟩,⟨(R Z934 u81 81),(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2710 21) 37),Z4006⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1197,(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨Z477,Z1500,Z2361,(R Z3315 u124 124)⟩,⟨Z723,Z1656,Z2488,Z3865⟩,⟨Z1019,(R u101 Z1901 101),Z2793,(R (R Z4032 u20 20) u62 62)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4153,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1226,(R (R Z2142 u58 58) u170 170),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z502,Z1538,Z2380,Z3493⟩,⟨Z797,(R Z1735 u36 36),(R Z2592 u122 122),Z3912⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z2824,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u101 Z1999 101),Z2869⟩,⟨(R (R Z348 u69 69) u79 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2219 u108 108),Z3211⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u15 Z1573 15),Z2411,Z3632⟩,⟨(R Z904 u20 20),(R u100 Z1800 100),Z2674,Z3960⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),(R u100 Z2050 100),Z2907⟩,⟨(R u65 Z434 65),(R (R u91 Z1391 91) u92 92),Z2330,Z3292⟩,⟨(R Z694 u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3690⟩,⟨Z968,(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2736 85) 101),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4139 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨(R Z481 u12 12),Z1511,Z2367,Z3319⟩,⟨(R (R u15 Z746 15) u143 143),(R u37 (R u1 Z1666 1) 37),Z2541,Z3872⟩,⟨Z1031,(R u37 Z1907 37),Z2797,Z4037⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4159 u62 62),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1231,(R (R Z2164 u108 108) u122 122),(R Z3129 u62 62)⟩,⟨Z510,Z1542,Z2385,Z3503⟩,⟨Z817,(R u100 Z1752 100),(R (R Z2615 u59 59) u179 179),Z3917⟩,⟨(R u85 Z1066 85),Z1958,Z2837,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4095,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),Z2020,(R (R Z2884 u64 64) u184 184)⟩,⟨Z363,Z1331,Z2276,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z621 15),(R u91 Z1586 91),Z2420,Z3644⟩,⟨Z923,Z1810,Z2680,Z3989⟩⟩,⟨⟨⟨Z88,Z4125,Z88,Z88⟩,(R u85 Z1169 85),(R u100 Z2055 100),Z2911⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),Z2342,Z3299⟩,⟨Z709,Z1641,Z2470,Z3756⟩,⟨Z972,(R u101 Z1889 101),Z2753,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4143,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1218,Z2112,(R u121 Z2943 121)⟩,⟨Z491,(R Z1524 u62 62),Z2371,Z3327⟩,⟨(R u15 Z780 15),(R u101 (R u65 Z1692 65) 101),Z2560,Z3901⟩,⟨(R Z1039 u92 92),(R u37 Z1913 37),Z2804,Z4042⟩⟩,⟨⟨⟨Z284,Z4164,Z284,Z284⟩,(R u57 Z1245 57),(R (R Z2169 u108 108) u122 122),(R u121 Z3143 121)⟩,⟨(R u91 (R u76 Z541 76) 91),Z1546,(R u15 Z2389 15),Z3519⟩,⟨(R u76 Z821 76),Z1757,Z2627,Z3946⟩,⟨Z1076,(R u37 Z1969 37),Z2841,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4101,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R Z2034 u36 36),Z2889⟩,⟨Z400,(R Z1339 u122 122),(R u37 Z2290 37),Z3246⟩,⟨Z654,(R Z1603 u79 79),(R Z2432 u79 79),Z3651⟩,⟨Z929,(R u100 Z1848 100),(R u100 Z2689 100),Z3999⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2064,(R u57 Z2926 57)⟩,⟨Z459,(R u85 Z1481 85),(R Z2354 u62 62),Z3306⟩,⟨Z718,Z1648,(R Z2484 u108 108),Z3820⟩,⟨(R u91 Z982 91),(R u101 Z1894 101),(R Z2778 u62 62),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4148,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1222,Z2135,(R u121 Z3037 121)⟩,⟨(R u76 Z498 76),Z1532,Z2375,Z3415⟩,⟨(R u15 Z787 15),Z1712,Z2579,Z3908⟩,⟨(R u21 Z1048 21),(R u101 Z1934 101),Z2813,Z4046⟩⟩,⟨⟨(R Z294 u69 69),(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3199⟩,⟨(R u91 (R u76 Z548 76) 91),Z1551,Z2394,Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,Z2644,Z3951⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),Z2851,Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
