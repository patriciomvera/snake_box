import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1335363) (lf 155655) (lf 155655)) (lf 8412490009117514285188) (lf 1477237857751449668) (lf 140754200363224)) (node (node (lf 95118293049477) (lf 15772155968) (lf 95118293049477) (lf 95118293049477)) (lf 11879702671) (lf 14698602707) (lf 3178773)) (node (lf 10268893331) (lf 104465886920854) (lf 15101321431) (lf 3293515)) (node (lf 14966546583) (lf 12819292335) (lf 136904835916005) (lf 3441021))) (node (node (node (lf 2483134469) (lf 2031779) (lf 2483134469) (lf 2483134469)) (lf 8486285992611741450374) (lf 663629) (lf 1153060609606910140)) (node (node (lf 7674638256168252850312) (lf 2031811) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766697) (lf 119311441649815) (lf 3227941)) (node (lf 7896026202252887867526) (lf 68723570860085) (lf 123710025179297) (lf 3211615)) (node (lf 53328528744465) (lf 106115557105825) (lf 8389501029) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 16912810108) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 7449731143) (lf 17249050873)) (node (node (lf 46732801122323) (lf 138552827412566) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 1007707) (lf 3506485)) (node (lf 972865490711134356) (lf 106115557138605) (lf 13134568226422340206660) (lf 3424613)) (node (lf 123705863938201) (lf 1859779) (lf 7449927727) (lf 123155503644696))) (node (node (node (lf 13745036271621) (lf 12214501430) (lf 13745036271621) (lf 13745036271621)) (lf 11611185293) (lf 5436465169) (lf 3260675)) (node (node (lf 86321931657349) (lf 2031723) (lf 86321931657349) (lf 86321931657349)) (lf 103366241058964) (lf 8389304397) (lf 3522881)) (node (lf 85835946946058649289785356) (lf 1564735) (lf 13208364209916567142438) (lf 3457393)) (node (lf 1351717) (lf 6912860231) (lf 811091) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 14362001443) (lf 1335429) (lf 1335429)) (lf 56628540137479) (lf 647245) (lf 13946297033705294348346)) (node (node (lf 9731956871) (lf 1597524) (lf 9731956871) (lf 9731956871)) (lf 16040452263) (lf 5704818709) (lf 3211543)) (node (lf 12282175639) (lf 8254890043) (lf 14967070935) (lf 3424597)) (node (lf 999887088542466190) (lf 35738356260913) (lf 136355080093924) (lf 3383707))) (node (node (node (lf 10000343173) (lf 12215189558) (lf 10000343173) (lf 10000343173)) (lf 128104984289447) (lf 14027432133) (lf 17249034479)) (node (node (lf 82814444134824463330082835) (lf 15033172052) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 797232803100295312) (lf 972895731106496662) (lf 3309863)) (node (lf 10330320810210796666888) (lf 35738221912093) (lf 1153045214564909216) (lf 3342687)) (node (lf 10805813401) (lf 1153027620231151792) (lf 8389500973) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 16040730831) (lf 17249018049)) (node (node (lf 29138736029701) (lf 15772418144) (lf 29138736029701) (lf 29138736029701)) (lf 29140480991253) (lf 1126021967331868826) (lf 3473719)) (node (lf 1269787) (lf 139101174472877) (lf 13134568226422339960868) (lf 3359079)) (node (lf 123705863905425) (lf 5167947781) (lf 16040911023) (lf 15771828248))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 6510223377) (lf 3416479)) (node (node (lf 702645114753925252) (lf 16913465468) (lf 702645114753925252) (lf 702645114753925252)) (lf 34638307581975) (lf 12839492374438240419868) (lf 3342661)) (node (lf 6936696433977169445004) (lf 1432179320012849198) (lf 127008828350631) (lf 3359091)) (node (lf 10773348923200854310916) (lf 56630687883271) (lf 2056419) (lf 10469859356)))) (node (node (node (node (lf 1597575) (lf 15301640227) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 1679555) (lf 2056411)) (node (node (lf 11745222791) (lf 15033983072) (lf 11745222791) (lf 11745222791)) (lf 8781505959783715618958) (lf 1540282755446358086) (lf 3473689)) (node (lf 118209782161559) (lf 12819325083) (lf 14967038159) (lf 3359063)) (node (lf 999903581216882830) (lf 1441187619047702576) (lf 909419) (lf 11275468816))) (node (node (node (lf 13221601413) (lf 1376340) (lf 13221601413) (lf 13221601413)) (lf 792726454291169416) (lf 13758931085) (lf 17248805055)) (node (node (lf 14161207443) (lf 1925204) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 123709622509721) (lf 3244331)) (node (lf 1261025489527685128) (lf 68723570810909) (lf 1859683) (lf 3473761)) (node (lf 10805780625) (lf 1153027620096835744) (lf 139104127590573) (lf 11275534360))) (node (node (node (lf 11208351879) (lf 125356405981236) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 13893165199) (lf 141304224555201)) (node (node (lf 46732801187861) (lf 15301697636) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 8389353557) (lf 3211583)) (node (lf 12550643867) (lf 139100905971869) (lf 1062975421309026468) (lf 3539303)) (node (lf 303139) (lf 55531042086981) (lf 1657385143260479568) (lf 10940022812))) (node (node (node (lf 92918464454789) (lf 12885450816) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 123709085556881) (lf 3547567)) (node (lf 30238247673875) (lf 1396149973036613654) (lf 53332690001999) (lf 3424585)) (node (lf 846763051944411276) (lf 12953575607) (lf 1044962122311188646) (lf 3187075)) (node (lf 99517145063557) (lf 1035945575865442498) (lf 1859763) (lf 1376419)))) (node (node (node (node (lf 1089541) (lf 1925155) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 1925327) (lf 8389500989)) (node (node (lf 82209907429036952849072136) (lf 15436636262) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4362477585) (lf 119311441748167) (lf 3326235)) (node (lf 12282159239) (lf 1548349) (lf 6510338129) (lf 3539287)) (node (lf 53328528777241) (lf 1441187618913386528) (lf 1958123) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 15436415078) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915957384) (lf 5436465223) (lf 140754267521214)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 123159866687640) (lf 3375413)) (node (lf 119307280507017) (lf 139101174472891) (lf 8634112179769926238370) (lf 3195235)) (node (lf 15100813457) (lf 811075) (lf 1067481769849749676) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 1712209) (lf 3187075)) (node (node (lf 83418980840616371454885892) (lf 15435915366) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366241173668) (lf 6510256157) (lf 3408193)) (node (lf 981886983818403986) (lf 9298023808194401697948) (lf 56631493189671) (lf 3309935)) (node (lf 1351843) (lf 112163408068740) (lf 1657384043480219696) (lf 105563585773596))) (node (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 5839167571) (lf 3244303)) (node (lf 47832447000599) (lf 105015642742935) (lf 15101321435) (lf 3162443)) (node (lf 12819112087) (lf 12819325111) (lf 7047274597) (lf 3342715)) (node (lf 125906229502117) (lf 4765294601) (lf 140754200363224) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113556504708) (lf 1477237857080344584) (lf 2056315)) (node (node (lf 112710479093893) (lf 16644571200) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 14430134419) (lf 3277077)) (node (lf 100615582834835) (lf 855784546461073558) (lf 15101321423) (lf 3342667)) (node (lf 12819062927) (lf 1564855) (lf 128108608659625) (lf 3473789))) (node (node (node (lf 2483200005) (lf 16912449571) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 630853) (lf 140754468946108)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 122609976533143) (lf 3309861)) (node (lf 1253401) (lf 35738221977645) (lf 141302345441489) (lf 3244383)) (node (lf 53330676293657) (lf 141300197728433) (lf 7315693645) (lf 126453501706256))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 7449862223) (lf 17249050849)) (node (node (lf 15944596496389) (lf 125359358771296) (lf 15944596496389) (lf 15944596496389)) (lf 12550824083) (lf 8255168603) (lf 3522869)) (node (lf 972861642219094152) (lf 106115557138589) (lf 13134568226422340206628) (lf 3457381)) (node (lf 106113677893777) (lf 1613893) (lf 7449731119) (lf 125354526933016))) (node (node (node (lf 1677795333) (lf 117659958689846) (lf 1677795333) (lf 1677795333)) (lf 15906218149) (lf 663629) (lf 3293443)) (node (node (lf 99516339658901) (lf 2031851) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 5704884253) (lf 3547567)) (node (lf 88521223397525) (lf 35738356244535) (lf 131407277777095) (lf 3482023)) (node (lf 55528894341157) (lf 6912925767) (lf 811059) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 10846928735012479320070) (lf 745551) (lf 2072827)) (node (node (lf 113809185431687) (lf 14362001475) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 1531270608053633044) (lf 3375385)) (node (lf 14429659287) (lf 12819341499) (lf 14967070935) (lf 3473749)) (node (lf 999903581619568790) (lf 35738356260897) (lf 128108541542568) (lf 83572547584016))) (node (node (node (lf 11074084997) (lf 12886278208) (lf 11074084997) (lf 11074084997)) (lf 128104447402121) (lf 15906513101) (lf 17249034431)) (node (node (lf 10134659219) (lf 15301640276) (lf 10134659219) (lf 10134659219)) (lf 864788446912544912) (lf 999917878962077846) (lf 3326247)) (node (lf 10330320810210796666888) (lf 68723839311917) (lf 1153045214564843680) (lf 3375457)) (node (lf 10805813393) (lf 1153027620231151776) (lf 68726792429645) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 12080283700) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 14027448463) (lf 17248821441)) (node (node (lf 46730922074117) (lf 16644833376) (lf 46730922074117) (lf 46730922074117)) (lf 33538661720085) (lf 6510305365) (lf 3506487)) (node (lf 1270064576834273307) (lf 139101174472861) (lf 1062977070778040516) (lf 3408231)) (node (lf 123708011454617) (lf 6778691653) (lf 16040714415) (lf 16644243480))) (node (node (node (lf 92918464454791) (lf 12214689846) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488437388) (lf 663569) (lf 3449251)) (node (lf 810731505810817156) (lf 1396149973036711974) (lf 12839492371139302883356) (lf 3342663)) (node (lf 720662262378037388) (lf 106115691405495) (lf 131407143297191) (lf 3391859)) (node (lf 99517413531813) (lf 98531217821735768159698950) (lf 2056403) (lf 16644276252)))) (node (node (node (node (lf 1335443) (lf 15302156388) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1794253) (lf 2056379)) (node (node (lf 13892706439) (lf 15301640259) (lf 13892706439) (lf 13892706439)) (lf 1450033) (lf 1540282755446358038) (lf 3490073)) (node (lf 12282159251) (lf 16845889723) (lf 1827031) (lf 3408215)) (node (lf 1318945) (lf 1441187619047702560) (lf 876643) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 14362673238) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957412) (lf 15906480269) (lf 16846282975)) (node (node (lf 12013756563) (lf 2031700) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 136903762043033) (lf 3260715)) (node (lf 1261025489527668744) (lf 95509714830349899919622172) (lf 6913040483) (lf 3490145)) (node (lf 12953329817) (lf 565315) (lf 130307497500845) (lf 98966247473176))) (node (node (node (lf 13355835527) (lf 126455917625396) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 16040845519) (lf 141303956119745)) (node (node (lf 46732801122309) (lf 15772450916) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136010772) (lf 6107602973) (lf 3277119)) (node (lf 14698127515) (lf 139100905906333) (lf 1062977070777794724) (lf 3309933)) (node (lf 319523) (lf 55531042021381) (lf 1657385143260479536) (lf 11275567132))) (node (node (node (lf 92919001325701) (lf 13087801408) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 123159329751244) (lf 3383707)) (node (lf 47830433718291) (lf 11437260579116744491030) (lf 1576312652513886286) (lf 3457353)) (node (lf 846764701413179532) (lf 12953575607) (lf 1071984270166769830) (lf 3195259)) (node (lf 125906229469349) (lf 963883583311200390) (lf 1728691) (lf 12080021539)))) (node (node (node (node (lf 1409359877) (lf 1335403) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 1794243) (lf 1711436586065690684)) (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783081) (lf 119311441748119) (lf 3391773)) (node (lf 14429642887) (lf 35738222026805) (lf 6510338081) (lf 3178845)) (node (lf 53328528777233) (lf 106115691421873) (lf 1925347) (lf 9664364560))) (node (node (node (lf 1105927) (lf 1376363) (lf 1105927) (lf 1105927)) (lf 1044931881915941000) (lf 6376005711) (lf 140754267390142)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 12550840499) (lf 136354006220952) (lf 3391797)) (node (lf 119307817394325) (lf 103916399665309) (lf 1876069) (lf 3309923)) (node (lf 15101075617) (lf 1614019) (lf 1135037413930401964) (lf 13087473688))) (node (node (node (lf 7305658333200028598407) (lf 105565330604086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 6510223439) (lf 3195139)) (node (node (lf 86321931657363) (lf 15772467302) (lf 86321931657363) (lf 86321931657363)) (lf 103366241173652) (lf 8389402701) (lf 3440961)) (node (lf 1286173) (lf 9298023808194401632412) (lf 13208364209916567371846) (lf 3375473)) (node (lf 1368227) (lf 125357547602052) (lf 1007715) (lf 10469531676))) (node (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 7449468943) (lf 5704933395) (lf 3457297)) (node (lf 47832446984211) (lf 104465887019174) (lf 15101321435) (lf 3195211)) (node (lf 14966595735) (lf 12819325111) (lf 7047274597) (lf 3375485)) (node (lf 125905692565637) (lf 5436399625) (lf 17181909224) (lf 12885426211))))) (node (node (node (node (node (lf 1106053) (lf 688163) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1477237857751449608) (lf 8389615707)) (node (node (lf 112711552966797) (lf 138551351017536) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 14698569875) (lf 3293461)) (node (lf 118207768879251) (lf 1531963) (lf 15101321423) (lf 3375445)) (node (lf 12819030159) (lf 1564847) (lf 136904835915945) (lf 3506557))) (node (node (node (lf 4630814725) (lf 16912769148) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 7315497029) (lf 139105000063164)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 999917878962176198) (lf 3211559)) (node (lf 13745439023113) (lf 35738221977629) (lf 1153045214564909264) (lf 3293535)) (node (lf 53330676293649) (lf 141300197728417) (lf 7315693613) (lf 9664552976))) (node (node (node (lf 4764917767) (lf 105565196386356) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 14027448519) (lf 17249050817)) (node (node (lf 29139004497941) (lf 126458870415456) (lf 29139004497941) (lf 29139004497941)) (lf 6863008549520194945170) (lf 14967070931) (lf 3359031)) (node (lf 972865490711134344) (lf 139101174472885) (lf 13134550210374361710628) (lf 3506533)) (node (lf 123705863938193) (lf 5704884293) (lf 13503516619794991923246) (lf 126454038577176))) (node (node (node (lf 1677860873) (lf 123157516910646) (lf 1677860873) (lf 1677860873)) (lf 12684992653) (lf 6510223437) (lf 3326211)) (node (node (lf 99516071190661) (lf 16912449643) (lf 99516071190661) (lf 99516071190661)) (lf 34638307680295) (lf 8389304349) (lf 3178821)) (node (lf 86322065875085) (lf 35738356211759) (lf 128108608413863) (lf 3506545)) (node (lf 55528894275589) (lf 5839052807) (lf 679987) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 16980599003)) (node (node (lf 11745239183) (lf 14362894422) (lf 11745239183) (lf 11745239183)) (lf 16040583343) (lf 1761367) (lf 3408153)) (node (lf 100615582834823) (lf 12685107355) (lf 1827035) (lf 3490133)) (node (lf 999903581619568782) (lf 35738356162593) (lf 136355080093864) (lf 85771570872336))) (node (node (node (lf 13221568645) (lf 1376323) (lf 13221568645) (lf 13221568645)) (lf 128104447385737) (lf 14027432077) (lf 17248936159)) (node (node (lf 12013707411) (lf 15435874388) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 999917328870719638) (lf 3162411)) (node (lf 1261025489527685140) (lf 68723839311901) (lf 9445746397715736690848) (lf 3408225)) (node (lf 12953329821) (lf 9445602264933595480224) (lf 110016824868412175078228012) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 117659824472116) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 14966972615) (lf 141304224751841)) (node (node (lf 46732801155093) (lf 138553498501216) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674136125476) (lf 8389402715) (lf 3522871)) (node (lf 1270064576834265106) (lf 103915996946589) (lf 1062977070778040484) (lf 3457383)) (node (lf 123708011454609) (lf 5704818693) (lf 1076488969238724782) (lf 138548666662936))) (node (node (node (lf 92919001325703) (lf 16644489270) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 6510223377) (lf 3482023)) (node (lf 810733704834072708) (lf 1396149973036711958) (lf 1826911) (lf 3375433)) (node (lf 846764701413228692) (lf 12953575611) (lf 1071984270166999238) (lf 3252619)) (node (lf 95119098552453) (lf 127008023109831) (lf 2056371) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 100616656707719) (lf 1695939) (lf 2072701)) (node (node (lf 13892968591) (lf 15302418532) (lf 13892968591) (lf 13892968591)) (lf 4362477615) (lf 1540278906820018198) (lf 3522841)) (node (lf 14429642899) (lf 12550824091) (lf 1827023) (lf 3473751)) (node (lf 18143888220177) (lf 11806208975238779502624) (lf 1007723) (lf 100065222246416))) (node (node (node (lf 13221666949) (lf 15033761888) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 1062963875027648652) (lf 16846282943)) (node (node (lf 14161240211) (lf 16912449620) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 136904298930329) (lf 3309867)) (node (lf 84122774184073) (lf 106115557187765) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 15100813465) (lf 581699) (lf 139104127393965) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 12080472116) (lf 11208417415) (lf 11208417415)) (lf 4094009381) (lf 16040714383) (lf 1157563659344150720)) (node (node (lf 83417800140907063963435012) (lf 16644866148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996995733) (lf 6510256205) (lf 3350935)) (node (lf 120407060603027) (lf 7084401006900703232156) (lf 1892455) (lf 3342701)) (node (lf 417827) (lf 97926681115943859833552900) (lf 1657385143260282928) (lf 98966515908636))) (node (node (node (lf 92919001391241) (lf 12885590080) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 114912791199888) (lf 3178761)) (node (lf 30238247673863) (lf 105015642841239) (lf 1576312102422495310) (lf 3490121)) (node (lf 10805797015) (lf 12953575599) (lf 1071983720075411622) (lf 3219847)) (node (lf 125905424130181) (lf 1035941177349128326) (lf 137454121795762) (lf 12080930868)))) (node (node (node (node (lf 2483101701) (lf 1925283) (lf 2483101701) (lf 2483101701)) (lf 127005875298439) (lf 1053962173398220994) (lf 141304224653501)) (node (node (lf 7674566190327676371080) (lf 1597547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 122610110881991) (lf 3244321)) (node (lf 14429905047) (lf 35738222026781) (lf 1585320401457250336) (lf 3277149)) (node (lf 53330676293661) (lf 106115691421857) (lf 2056427) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 1925288) (lf 1543577607) (lf 1543577607)) (lf 876591) (lf 7449747535) (lf 140753462083774)) (node (node (lf 29138736029715) (lf 15772336214) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 136354476007576) (lf 3424565)) (node (lf 720660063086346376) (lf 139100906021045) (lf 59930162520101) (lf 3375461)) (node (lf 88521223381137) (lf 1630403) (lf 1957999) (lf 10201235480))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 663631) (lf 3227907)) (node (node (lf 99516071190675) (lf 16644882534) (lf 99516071190675) (lf 99516071190675)) (lf 99517749035156) (lf 6510190621) (lf 3473729)) (node (lf 2214830101) (lf 9298010295745849426076) (lf 13208364209916567371814) (lf 3408241)) (node (lf 1466531) (lf 1630279) (lf 1007699) (lf 13087506460))) (node (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 6107619411) (lf 3391763)) (node (lf 47832446984199) (lf 104465887019158) (lf 123710025162959) (lf 3244363)) (node (lf 10403111055) (lf 1564859) (lf 860263) (lf 3391869)) (node (lf 125906229436549) (lf 7047012361) (lf 17181909208) (lf 12886237248))))) (node (node (node (node (node (lf 1204357) (lf 1335380) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 1477237857751433224) (lf 8389615675)) (node (node (lf 1216014783430647814) (lf 688195) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11745419407) (lf 981902380672499858) (lf 3326229)) (node (lf 10268893319) (lf 4228358203) (lf 1843423) (lf 3391829)) (node (lf 855771900466610318) (lf 1581121) (lf 136904835899561) (lf 3539325))) (node (node (node (lf 9463472261) (lf 12080971828) (lf 9463472261) (lf 9463472261)) (lf 128104447402149) (lf 893005) (lf 140754468831420)) (node (node (lf 1543675923) (lf 14362001492) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 999917878962176150) (lf 3227943)) (node (lf 18143619751945) (lf 68723839311925) (lf 1013431976446263456) (lf 3318163)) (node (lf 10625756950164750401552) (lf 869299194305052832) (lf 8389501005) (lf 16644177936))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 1433763) (lf 14966989007) (lf 17249018081)) (node (node (lf 46731190542357) (lf 15033262176) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 14698569883) (lf 3408183)) (node (lf 972865490711117960) (lf 106115557073053) (lf 13134568224772871192612) (lf 3539301)) (node (lf 123708011454621) (lf 6778626117) (lf 16040911055) (lf 10201423896))) (node (node (node (lf 9739988966106397196292) (lf 125356540198966) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906349229) (lf 794705) (lf 3350935)) (node (node (lf 99516339626117) (lf 16913358972) (lf 99516339626117) (lf 99516339626117)) (lf 30239992635415) (lf 12839366270349736509468) (lf 3227973)) (node (lf 103914386186389) (lf 1432179870104240174) (lf 131407143526599) (lf 3539313)) (node (lf 10773132750418740527108) (lf 56630687948871) (lf 1666398938913718322) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 1695949) (lf 16980598971)) (node (node (lf 13892722831) (lf 15033172035) (lf 13892722831) (lf 13892722831)) (lf 16040452239) (lf 52232641372183) (lf 3424537)) (node (lf 118207768879239) (lf 16845873339) (lf 14967038159) (lf 3539285)) (node (lf 999903581619536014) (lf 35738221944865) (lf 893035) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 1597608) (lf 11074117765) (lf 11074117765)) (lf 128104984289417) (lf 15906480325) (lf 17248936127)) (node (node (lf 14161191059) (lf 876628) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 136904298930391) (lf 3195179)) (node (lf 1261021641035644936) (lf 68723570810925) (lf 1153045214162190496) (lf 3440993)) (node (lf 15100813469) (lf 1153027620231053472) (lf 139104127590605) (lf 10939990040))) (node (node (node (lf 10134610055) (lf 123157382692916) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 16040714439) (lf 141304224751809)) (node (node (lf 29139004465157) (lf 126459138850916) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136125460) (lf 6510305309) (lf 3277117)) (node (lf 10537361555) (lf 139100905971885) (lf 1044961022799544484) (lf 3506535)) (node (lf 1335331) (lf 6778560517) (lf 7449976913) (lf 10469269532))) (node (node (node (lf 84122371432581) (lf 138550679928886) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 123709085573265) (lf 3514795)) (node (lf 1237015) (lf 1396146124410372118) (lf 53332690034775) (lf 3408201)) (node (lf 846764701413228684) (lf 106115691372719) (lf 1071984270166999206) (lf 3449251)) (node (lf 125905692598437) (lf 127008023044231) (lf 1859795) (lf 1376291)))) (node (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 1794255) (lf 8389615725)) (node (node (lf 927837190414786694) (lf 15435874371) (lf 927837190414786694) (lf 927837190414786694)) (lf 4362477613) (lf 1540282755446259734) (lf 3293467)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 1843297) (lf 3490135)) (node (lf 35736342732825) (lf 1441187619047604256) (lf 1941739) (lf 105562780467216))) (node (node (node (lf 13221798021) (lf 15302197348) (lf 13221798021) (lf 13221798021)) (lf 1044928033423917192) (lf 1695823) (lf 140754267521246)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 136354476007638) (lf 3326251)) (node (lf 119307280507029) (lf 106115557187741) (lf 15504023779) (lf 3539297)) (node (lf 12953329809) (lf 680003) (lf 1135037413930598604) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 16644472884) (lf 13355901063) (lf 13355901063)) (lf 7315234853) (lf 8781650092566125265038) (lf 3162371)) (node (node (lf 83418980732527781374738436) (lf 138553766936676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996881045) (lf 8389402709) (lf 3375425)) (node (lf 12550627475) (lf 9298023808194401697964) (lf 57731273252903) (lf 3285391)) (node (lf 811043) (lf 125907840311429) (lf 1657385142991847472) (lf 100066027552796))) (node (node (node (lf 756683911430455428) (lf 117660629778496) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449468967) (lf 1728595) (lf 3211529)) (node (lf 47830433718279) (lf 100617327796375) (lf 123710025195735) (lf 3539273)) (node (lf 14966595739) (lf 1581247) (lf 1908841) (lf 3309947)) (node (lf 99517413499013) (lf 5436399685) (lf 141303956185305) (lf 12214255651)))) (node (node (node (node (lf 4630585349) (lf 2031651) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 5436448837) (lf 140754468946156)) (node (node (lf 7674638256168252850316) (lf 2031683) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 122610110881943) (lf 3178789)) (node (lf 118209782145159) (lf 68723839311931) (lf 141302345490649) (lf 3342685)) (node (lf 35736342700049) (lf 141300197744829) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 2031784) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 6375989319) (lf 137454927200446)) (node (node (lf 46730922074131) (lf 16644751446) (lf 46730922074131) (lf 46730922074131)) (lf 12550856883) (lf 778331) (lf 3473717)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 55531981545509) (lf 3391845)) (node (lf 106113677893785) (lf 1728707) (lf 7449927759) (lf 117657945423896))) (node (node (node (lf 1677795335) (lf 13087719478) (lf 1677795335) (lf 1677795335)) (lf 12684992677) (lf 6510223439) (lf 3252619)) (node (node (lf 99516339626131) (lf 138553901154406) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 8389402653) (lf 3506497)) (node (lf 4093911069) (lf 9298023808193998979228) (lf 13208337187768711561254) (lf 3441009)) (node (lf 1859747) (lf 5839118407) (lf 1007667) (lf 10469670940))) (node (node (node (lf 112710479126669) (lf 12885778496) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 5839151123) (lf 3522835)) (node (lf 10256632912558071889926) (lf 100617260679318) (lf 15101321431) (lf 3260747)) (node (lf 12819062935) (lf 12819292335) (lf 860261) (lf 3416479)) (node (lf 6641602578041397330052) (lf 5436383241) (lf 16712007896) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1242304c5950c11 0x13c424848eb87c6 0x1dbc39748ed87ce 0xd3417048ef8d1e) (w 0xbf20fbc0e703ee 0x7c417048f18572 0x11e424948f381ce 0xdb41ba824c91eb)) (q (w 0x63c02b845686db 0x115e13f82830a0a 0x1d7447bc77f0e7d 0x19cc388849691f3) (w 0xb3a47dc1310d16 0x129247ec2af019a 0x1e2438848ff8a1e 0x1b12481c6ed1203))) (q (q (w 0x241e34589058f12 0x2426157812d05da 0x1dfc3be490b819a 0x196434f81e8921b) (w 0x25a487c0030cae 0x17c42b74911851e 0x245607c812c9227 0x1a2a48bc5eb0c6d)) (q (w 0x246e24989199202 0xbb248ec5e50925 0x182c30f491f855e 0x248e08584a69243) (w 0x249606e80e5002d 0x249e0808107002d 0xb3a494c90d0eb9 0x1794192892b818a)))) (q (q (q (w 0x24be3208920925b 0x24c6327864d10f1 0x24c446686531109 0x24ce0da81449263) (w 0x1a6a49ac5330ab5 0x1914311469b8efe 0x1e2438249378c16 0x1da42f349398e22)) (q (w 0x1dfc36c47698ce6 0x192432088849277 0x24fe3ba86fa927b 0x24da4a0c60b0c45) (w 0x1e243954943868a 0x251e49c848a928b 0x1af24a4c6410bf1 0x1dd4357494b8ede))) (q (q (w 0x19bc399851c929b 0x1914441494f8dbe 0x1c524a8c93d11d2 0x1ae24a9c74d0ec6) (w 0xe0c1804955920a 0x25661c182fc92af 0x21ea4adc77f0e0d 0x257641588830b0e)) (q (w 0x12424a2c9450e21 0x1cca4afc6730e22 0x24ec35d47338e6a 0x258e4ac885a92c3) (w 0xb42384c76f0e11 0x19be386866f0d82 0x18824b2c501094d 0xae44ac49678c16))))) (q (q (q (q (w 0x25ae4a7839892d3 0x25024b6c21900b5 0x1e243bd496f8c86 0x3fe34480fe92e3) (w 0x932344c9050dad 0x6a409e497383d6 0x25de150824c92eb 0xb424bcc1a90311)) (q (w 0x1e243ad497b855e 0x23e42ec497d8e92 0x1ad4393870092ff 0xb6a4c0c23f081a) (w 0xd143114983857a 0x6cc1bb83ae930b 0x262618c8622930f 0x1ade11f86670d6d))) (q (q (w 0x9324c5c3510c45 0x144c491498d8c1e 0x1f7c071884a9247 0x264615c82da931f) (w 0x1aea4c9c2590499 0x228400b49958efe 0x1cd436048a19042 0x122a4ccc70d132f)) (q (w 0x266e157866f8cde 0x26763a187630e15 0xc024cfc5450916 0xdec12649a1841e) (w 0x268e39a870c86f7 0x17ea4d2c9990915 0x76c11b49a78c82 0x140425549a983b2)))) (q (q (q (w 0x26b63c487489357 0x179424549af8e7a 0x1ad635a823e9363 0x55624281550991) (w 0x42c405888d124d 0x22244038926890b 0x77417f87f89367 0xd2c1d849b583b6)) (q (w 0x1a241c949b7837e 0x19cc36282ee9373 0x252e4a587808ce7 0xb3a4ddc76f0f01) (w 0x1d742ec49bd92c2 0x38406d8016937f 0x270e32488749383 0xe6249dc93b0ef9))) (q (q (w 0x51a4e2c79b0532 0x85c41849c781c2 0x272e21785ba9393 0x1cbc4e6c76f0de1) (w 0x274628e8405139f 0x19724e9c60b0c6d 0x275600186b10eda 0x152c2a782630b75)) (q (w 0x974131823a93af 0xd3c12649d98b76 0x17b431f49db867a 0x25ce4b982dc93bb) (w 0x1bf24efc2af0599 0x176c2a149e18eda 0x279615c82dc93c7 0x279e383877f0ddd)))))) (q (q (q (q (q (w 0x12e42ff49e98802 0x159428b848d13d7 0x13260a984c893db 0xbaa4f7c5af0a99) (w 0xd4c12649f1855e 0x199c33249f3867e 0x153c12e89ca8ccb 0x199e0f9854d0476)) (q (w 0x272e16186130be9 0x27d63de84d70f99 0x9324fbc5e10a81 0xb7416d837904be) (w 0x17d21bcc2b911e2 0x19044fa49f9857e 0x27ee39a871693eb 0x37c4c149fd8d96))) (q (q (w 0x27fe47980171307 0x17ea500c2bf0499 0x27d64fa8a038aca 0x21ea502c4670a39) (w 0xd844f84a078796 0x282e1de83f29413 0x1242506c5a110cd 0x25841c94a0f88f2)) (q (w 0x2182509c2cf1423 0x11341f949c99392 0x285e309824c942b 0xc9c1cc893b0c35) (w 0x28664fe82ee9277 0x1bd250dc5a90c35 0x19c434a4a1d8e6a 0xdb250fc1330d2b)))) (q (q (q (w 0x6b41d883af068e 0x288e236851c9443 0xeaa512c0c70fa9 0x19740014a27835a) (w 0xc6447e465d8cbe 0x28a60a8818a8cbf 0x2142515c5170971 0xf2c4334a2d8796)) (q (w 0x86c50082fc945f 0xdc1ed4a3183b6 0x28d615c82d89467 0x5a366c6710d99) (w 0x84c1264a37857a 0x28ee1a6833b1473 0x1b0a4bdc0cd12f5 0x275411f4a3d8ce2))) (q (q (w 0x28fe0fc8a3493ab 0x5c12684831395 0x8fa520c1f503de 0x176c2a046b18d62) (w 0x1bf637e840c9487 0x932522c3350499 0x28da19dc34d0676 0x28de17082db03e2)) (q (w 0x291e440833b0fb1 0x16742f6830f12e5 0x1d863b1876092e7 0xa1431f47318e62) (w 0x1002524c21f0bda 0x235a525c3cb0afe 0x14342644a4d8c82 0x1740994a4f8c22))))) (q (q (q (q (w 0x5cc0c180b90136 0x1ea40d5807d02de 0x93414982990632 0xa141be83970726) (w 0x19ac36d81db06c2 0x1bcc33686910de2 0xa8c126418391ce 0x1ea40f082130476)) (q (w 0x17403285451082 0x76c24581330bc2 0x2102528c8e70796 0x33442c82db1476) (w 0x17b43098a510172 0x15fc0ed81830c7e 0x1bbc334873f0e0e 0x13b4379866d0d22))) (q (q (w 0x1bc4335872f0a3a 0x239c23381a31496 0x24f42b585650fda 0x280c526864107ba) (w 0x16cc2a6418389b2 0xf6401689d88cd7 0x19b62a6854f085e 0x7bc00b89cb0499)) (q (w 0x17fc24c866d03ea 0x239c42082130e7f 0x159402c81db077a 0x60e0c186410ad2) (w 0x1aee35d877f0d19 0x60e2b281830bf5 0x1d9a4e5c8f70ddd 0x19c637085d90ce2)))) (q (q (q (w 0xb6a51dc03305b5 0x135c0c14a4d84be 0x334168418393ea 0x1bce3b186f294a3) (w 0x3345124a538d22 0x2ce05982c4944b 0x5ca4f3c9e70915 0x54418b4a5580f2)) (q (w 0x2966032879094af 0x122a52dc5b10a99 0x256c3464a5d8786 0x196432b800294bf) (w 0x196605885f48caf 0x1252530c9010d71 0x11e407c89151232 0x298e50c84949233))) (q (q (w 0x294250bc59d142d 0x27aa532c1d103aa 0x60e0c185650a2e 0x1b6c347c76f0d1d) (w 0xc5a534c12d14cf 0x182c31c4a6b857e 0x29be1b082f094db 0x280a538c0630265)) (q (w 0x17941774a738c82 0x179424a4a75892a 0x1b143888a7494ef 0xe6453381308d8b) (w 0x29e626f88b494eb 0x27fa53dca730306 0x27fe0ed82130676 0xef453d87df1062))))))) (q (q (q (q (q (q (w 0x29ee0c188b100b2 0x18fa53ec2131061 0x3240994a7f8706 0x76c1de873e9503) (w 0x27c239fc8b100b2 0x18fc1b08a839372 0x2a160d186030a26 0x13d411f894d0e41)) (q (w 0x17441b184bf0886 0x1cb43ae83930a3a 0xa543be86690db2 0x2a1449d861b052e) (w 0x20144e181a3064e 0x16842bf88a7115e 0x2184233873f1156 0x229c41882170426))) (q (q (w 0x22d44258a0313da 0x15a42b58565040a 0x29ec539818313ea 0x19a622883f28307) (w 0x2a0a39fc07d013d 0x265c167477d864e 0x2536096893b8d26 0x125c4a2c9450a39)) (q (w 0x27b65298130932f 0x27d610b8a731081 0x216253dc37d0c7d 0x13643f64a838c82) (w 0xef442089ff150b 0x2a0c32088b500b2 0x17fc25983f30832 0x60c2b28059077a)))) (q (q (q (w 0x265a541c5650bf6 0x12cc2ff4a8788ce 0x2a2e0c185651513 0x17d2037c06f0139) (w 0x2cc0a7862b090e 0x3bc4bc818f02a2 0x105c226845114c6 0x81445a83f308f2)) (q (w 0x1641de83dd03b6 0x15a40c182af058e 0x230454189f510de 0x60c0d48a731516) (w 0x27d626c88b48c57 0x29cc3158a838fda 0x29ce226818e8c57 0x18ae2b2862b0bf5))) (q (q (w 0x2852508ca110599 0x186a251c3bd0946 0x1c82546c5a9065e 0x24fe27a840d127e) (w 0xd5a037c07900dd 0x184c53d4a8f861a 0x53c039801694f7 0xa1c04b4a91827a)) (q (w 0x249c0a78188812f 0x1114228806f002e 0x135c315406f889a 0x1be1de806e850f) (w 0x12521cac2990729 0x2a42493c2f313fa 0xa1c4e149c19382 0x1641de866893fb))))) (q (q (q (q (w 0x1f7c037879a8cd3 0x2a460c9819d034a 0x6a4549c4df0fbd 0x1bc36b89c4952b) (w 0x40436281590f12 0x2a540c7818d01de 0x105c548877d06c2 0xf740ed820507e6)) (q (w 0x29ec1938059077a 0xa1c0c1856b0cd2 0xa1c4e4862b13fa 0xef450a8287114e) (w 0x60c2b28a8900b2 0x25e40d489c080df 0x1bc143884a8cd3 0xa1e1a08a4480df))) (q (q (w 0xb6a362c25f06b5 0xcec549477d9492 0xfcc20c862b14fa 0x1bc02c8a8b077a) (w 0xae43be49c183b6 0x1df60ed8a3705b6 0x11343be84d71381 0x76c4928a8b07e6)) (q (w 0x1642b5806f0306 0xd7a037c62b077a 0x280a0c1c359048a 0x12d4300406f80de) (w 0xd7e4aa82ce86b3 0x15ae1cb868905e1 0x122a315c5070c6d 0x1532344c61b0bba)))) (q (q (q (w 0x24962a7877d885e 0x149a4aac4b50bfd 0x33445449c1888a 0x29a41cc49c580de) (w 0x27f627287e29393 0xabc53180ef0cd2 0x19a623c81db040a 0x19a442789ff13f9)) (q (w 0x233446483dd1152 0x20d410b88650c82 0x22dc1f98451089a 0xef40378a030c8e) (w 0x191c2b289eb00b2 0x27f445443f39406 0x232402c83bd13fe 0x191c41a8641119a))) (q (q (w 0x1a22334c06f1406 0x19b2344c5a10796 0x22a434488c31482 0x191c32088cd1192) (w 0x1c3402c83bd03b6 0x1b043b787350f02 0xabc4e282cf0d7a 0x1594334884f064e)) (q (w 0x21e432088cd0ad2 0x85c43282130c92 0x280c32383f3106a 0x2a243e0456980de) (w 0x1bc2b283f30ad2 0x1cf21f9ca030c8e 0x42417e45658f12 0xb442f185428ad3)))))) (q (q (q (q (q (w 0x1b8c3b786c30e82 0x156a334c7870f02 0x1a2624a866d8bc2 0xebc1d5829f050d) (w 0x1b0e06387d68d7b 0xeac1d882a506d9 0x1e2625785fc8e1b 0x18842f6825905b1)) (q (w 0x11ac20249c584ba 0x160429b857093ff 0x285603e81729407 0xaa251bc5c90499) (w 0xebc1d5828304b6 0x290632987888553 0x152430d89bb0e81 0xae451d8a348e83))) (q (q (w 0x28ee39a874e9377 0x291619b83470499 0x122a524c5070c75 0x25c43a44a69940e) (w 0x14cc2d0855d0c36 0x25c64a984948e93 0x28ec37a4a7d8ac2 0x258a51dc55f0deb)) (q (w 0x80416c4a8b81de 0xec2548c2450576 0x294c0954a95838e 0x1dfc3a54a97880a) (w 0x15c02c82fe9533 0x2a760f082e09537 0x157a54fc9cb0805 0x240c2014aa18bc2)))) (q (q (q (w 0x2a9629b856e9547 0x150a3b7c76f0ebd 0x1d3c2af4aa7935e 0x1c5e38b85e30e6a) (w 0xebc1d8836f1489 0x125438b89269553 0x249e4ce85408e2f 0x1d32555c59f0c41)) (q (w 0x2a64383474d8ec6 0x11e4516848a8e0f 0x2ab6280852c9533 0x14a2557c1111369) (w 0x168430d4ab189ee 0xf2c2d087409567 0x2ad61ff85488e83 0x5023a1c7630e85))) (q (q (w 0x17fa55bc1450052 0xc2c3624ab98b02 0xb82362c2dd05b6 0x1dbc3784abb81c6) (w 0x1dbe2f682da8de3 0x2af624580b90c46 0x7842f68aab0a91 0x15c2555c2e105b6)) (q (w 0x125255fc20507ba 0xdac1264ac19542 0x2b161b982fa9587 0x1c4254ec0b91539) (w 0xf2c24a85450aca 0x264a2b2c53307c6 0x13943f5471184fe 0x15c2563c0e31327))))) (q (q (q (q (w 0x17c416c4ac9809a 0x2b3623584069597 0x14ba567c5f105b9 0x19940014ad18856) (w 0x2b4e10e82fe8ccb 0x63a56ac3e30ac1 0xe041bd4ad7811a 0x2b660fe82dc86f7)) (q (w 0x18e456dc28905f5 0xbfa56ec60b0702 0x2b7e15c88f1050a 0xb72570c5330ab9) (w 0x279c2014a4d949a 0x2b962de863e95c7 0x1762370c6e30dc1 0xdec4784ae788d6))) (q (q (w 0xf8c299855e95d3 0xde656f837895d7 0x276a576c37311e1 0x17d2577c2b915ba) (w 0xdb41d74af1815e 0x15417d4af38376 0x2abe1718aae95eb 0x93257bc283142d)) (q (w 0xd7257cc3490672 0x29b257dc2410492 0xc0257ecaf90506 0x9742a64aff86e2) (w 0x10344f086e69603 0x2c0e084895893c3 0xdf431d4b058572 0x235a583ca17049a)))) (q (q (q (w 0x9841004b098796 0x11544884261805e 0x25e02880969223 0xb12130c1d904c1) (w 0x16642e642c583ba 0xfc61de83f08b9b 0x14e21fac3bd07e9 0xefc24345398782)) (q (w 0xf661dd83d8890f 0x87a1edc3bb07b5 0x76c111421f83b6 0x8860ed82208447) (w 0x16e22dbc5970b6d 0x165c2dd45b98b2e 0x8060ec82008b77 0x80a0ffc1d903fd))) (q (q (w 0xeec519420383b2 0x2ce18a80b29467 0x16b218ac1d90e21 0x74c10545ad8b1e) (w 0x8360e9820c8417 0xfaa1eac3b307a9 0x7440f343eb876a 0x17162c885c483cf)) (q (w 0x7a229ac5930a69 0x1ff452341e983a2 0x291e2bd8aea8e23 0x27621a7c34f1389) (w 0x3e454549c58b2e 0x2a2e1258a9093b3 0x1d02548c1b70e19 0xe8c57e47418afe)))))))) (q (q (q (q (q (q (q (w 0xa0614084568747 0x243a22bc5790e91 0x198c001474983a2 0x196e32d80028cc7) (w 0x2a2001c6610005 0x19fc05446618cfa 0x19f6356823e8153 0x8fa33fc6af047d)) (q (w 0x1be4206423f8d66 0x1abe37d840c8d5b 0x1032359c6ff0819 0x1c0c20646f98e02) (w 0x1bee39c8534881b 0x179a29ac73b0a69 0x1de430445e78ed6 0x1c063b986088dff))) (q (q (w 0x1982304c7770c11 0x1dfc2f346618efe 0x19ee3b1867a8bcf 0x2a2349c7350d25) (w 0x1dc433e40a98dc6 0x1ab63b886ac8cfb 0x19fa32dc7750cb5 0x1dd4357467f8eea)) (q (w 0x1b8e3ba86fa8d5f 0x1a8237dc7750e01 0x1db435346a18eda 0x1b9e3b686e68d4f) (w 0x8fa001c7570005 0x1d5c359423f8eae 0x1a1639386848d67 0x1c9234bc7270d2d)))) (q (q (q (w 0x1c9c33147018e4e 0x1be639386f88cc7 0x1aaa34cc6d50d31 0x1b5434346ab8daa) (w 0x105620a80168d0f 0x5a1dfc3bf002d 0x1ffc00b43bb8776 0x1c0e44e80168dab)) (q (w 0x5a1dec3bd002d 0x104400b43c18782 0x106e20d80168823 0x5a392c82f002d) (w 0x222400b4727912a 0x1ce643980168e6b 0x5a39dc8a5002d 0x217c00b4757911a))) (q (q (w 0x1dae44c80168ec7 0x5a3b6c7bb002d 0x212400b47719122 0x1dd63cc80168ee7) (w 0x107200bc7dd002d 0x200c20e4015802a 0x2e005841c8eef 0x1dda008c0110839)) (q (w 0x77c29c441d903a 0x2ce0ee80b28a73 0x1c0a36ac1cf0da9 0x77c1e047039036) (w 0x14d60eb85348783 0x1c92371c1d70dc5 0x204c39347258fe2 0x1cd640387348e4f))))) (q (q (q (q (w 0x1cea39cc7fd0e71 0x202c3ab473b904a 0x1d8e3fc87628eaf 0x1db23b5c8170ed5) (w 0x203c3b8476d8f5e 0x1dce3fa87728ee3 0x5a3bac78f0ee9 0x28c418040178fa2)) (q (w 0xe8e1cd83a28eef 0x1592333c5870ccd 0x40c39c45658af6 0xac44ea4779821a) (w 0x54450477f8566 0x1e3e471800b0022 0x1e6608681030775 0xbb23ddc2170ae1))) (q (q (w 0x1b1417d47dd8d9a 0x13e428180108d8b 0x16e413386228fff 0x29341ad82da9007) (w 0xb7240ec5ed0c26 0xbf2417c1f3057a 0x1684573484986f6 0xf8c429485f8532)) (q (w 0x11fc1f2865c90e7 0xb72444c493092e 0x187a446c2b903e2 0x40c3b948039006) (w 0x96c57b4891821a 0x18ec44cc63d112b 0x144c1bb83af0756 0xe8c1ba83ae913b)))) (q (q (q (w 0xa94561437595f2 0xe8e1d883ab053e 0xeaa452c36f075d 0xcc16c437586ea) (w 0x28c654582bb121f 0x986170826102e5 0xb3a545c467080d 0x26c64ca895b1362)) (q (w 0x189c311825d1319 0x2b0e305863a931b 0x802573c5bd0ba5 0xb6416d803304c6) (w 0x2bae31386230bda 0x28c615d8a3105b5 0x2bde152829f0499 0x103257ec0f10cb9))) (q (q (w 0x1cd2585c45f08ca 0x168c2e84b0d81be 0x2c4615d8a56961f 0x2c4e2de84ed0c6d) (w 0x13224eac2b513a9 0x1836306850b0902 0x2da58ac6950ecd 0x53c15e8483022a)) (q (w 0x1d4c2d640b781be 0xadc17647538df2 0x2b0a58cc0f1162f 0x14fc2f34b1b8a26) (w 0x2c76284878e8a7f 0x63a58fc5bd0bad 0xddc5614b218112 0x2c9632285131647)))))) (q (q (q (q (q (w 0x1f62001c0030d05 0x101a341c7970356 0x144458e46f18de2 0x1e5e05d86628a23) (w 0x2c00880150e71 0x2c9e03c80a2963b 0x26a590c11b1641 0x1742594c08900fa)) (q (w 0x3d457e4b2b8886 0x2c8e3228b2295fb 0x228c596c5a10a81 0x2cbe1d983b91126) (w 0x163c2ca861b11c9 0xd9c11f86d29663 0x46c4504367860e 0xe0c56146d3822a))) (q (q (w 0xe00180d89667 0x2b82022c0450abd 0x156a06cc27304de 0x112137c43f0886) (w 0x144c31d40458086 0x2cd6305838315c3 0x150259bc5e305d9 0x2ec2754b398a66)) (q (w 0x1acc32e871d017e 0x109c2a044eb8dfa 0x2cee18c8392884f 0x167c30f4b3d86c2) (w 0x290e521861a967f 0xeea001c0a70005 0x443934b41806e 0x2d025a1c00b002a)))) (q (q (q (w 0x220458e4b4183b2 0x163c2c98540963b 0x2c0088756968b 0x101a45ec8bd002a) (w 0xe4a4e7c51d139e 0x4ca5a3c68f0db6 0x183c3124a6794ce 0x1a4437984069693)) (q (w 0x2d361e784029697 0x80651a89bb0401 0x12b25a7c3191469 0x1b343a84b518906) (w 0x13d625f84f496a7 0x25625aac8f71689 0x19044b34b57823a 0x2d6e2d085d896b3))) (q (q (w 0xb625aec469139d 0xb725afc1dd03b2 0x23bc28e4b618bda 0x135c43748ef8266) (w 0x2d9647b854096c7 0x1f463e8834316bd 0x2d9e36b890505d9 0x15c42b68289043d)) (q (w 0x14e62cd8538843f 0x17322cdc90f05b5 0x2b0c4e9890f851a 0x2dae24183be96d3) (w 0x18f25abc2b916ad 0x2bbc1004b1f963e 0x2db6044809a8403 0x80431082631469))))) (q (q (q (q (w 0x806320860b15de 0x116c200843f0a39 0x2dc602f813096df 0x150206cc0d9072d) (w 0x10022d5c3c70b56 0xfaa5b9c3b50766 0xfae203840100be 0xbae1b2820705d5)) (q (w 0x198c57e820905dd 0x156a5bac6b50d62 0x27a21ec43d0872 0xbea013c0a1004e) (w 0xfcc2b74b77841e 0x186a5bcc56d07e7 0x113c1fa4b7b864e 0x15c25145638ac6))) (q (q (w 0x2df625985fc8947 0xc025bfc1a11445 0xb6a5c0c20501de 0x173431c4b8381c6) (w 0x2e1e32685fc970b 0x17f25c4c90d1565 0x121c2fa4b8b8c8e 0x2e3e25a8b86971b)) (q (w 0x217a1bac37306e9 0x2b22378c46b0de2 0x12d45c54ac98096 0x2e4e32485fc9723) (w 0x29b21bac64506e9 0x193c2fe4b958c8a 0x2e6648088f4972f 0xfd25cdc5bf0df1)))) (q (q (q (w 0x120c25484a7089a 0x16fc1f0855a889b 0x5040248146973b 0x23ac589855a973f) (w 0x42c0a04ba187c6 0x2a8655088ea9747 0x15ba5d2c5bd14f5 0x18ea5d3c56d00de)) (q (w 0x14dc2a54ba9870a 0xa3456d4bab8b02 0x2eb610e8a0295b7 0x2bd615c8af511e1) (w 0x28825d7c0550441 0x2e9a5d8c33715ee 0x17ea5d9c5810a6e 0x254c2ad4bb58b02))) (q (q (w 0x2bdc1d84bb7892e 0x14cc5964bb98386 0x2eee4a9855e965b 0x29125d8cbb11521) (w 0xddc1d5863d0506 0x285a5deca21035a 0xdec31e863b15b6 0x267e1e5899e977f)) (q (w 0x18ea5e0c5330af6 0x1945664bc38c92 0x24044d68688978b 0x2f1e141863c8d13) (w 0xc525cccb990d15 0x122a5e4ca3506d6 0x2f2e1e58927924e 0x2b6251fc34d147d))))))) (q (q (q (q (q (q (w 0x27dc2454bcd81ce 0x14cc2bc854293ef 0x5ec0c0816a979f 0x2c6410389d482f7) (w 0x12520c0c2f105da 0x14dc2fa42f181f2 0x2f4615782ce93ab 0x2f0a5e9c073138d)) (q (w 0x3140964bd586ee 0x2f660d1812c97af 0xbc25edc0c71231 0xb3a5eec3b7076a) (w 0xa3c0c74bdf9332 0x2540c74be18c7a 0x2f8e0f982e0812b 0xb3a4e0c4fd1381))) (q (q (w 0x6cc0a04be581a2 0x256282809497cf 0x7a25f4c5070c79 0x182c4c54beb8d42) (w 0x1f763ee871897db 0x29225f7c6410c45 0x2fc6326860b070a 0x14b25f9c64d1315)) (q (w 0x28f43a34bf588de 0x2fe60d983aa97ef 0x2fee25a81cb0281 0x4f25fec60b17dd) (w 0x30060d88bff80ea 0x17ea601c6411585 0x135c4474c058c92 0x2d9c1c94c07910e)))) (q (q (q (w 0x275624389d496cf 0x2dca604c5bd0ab5 0x194c3004c0b88ce 0x191c3004c0d896a) (w 0x30462c085f8981f 0x251a609c1c70a55 0x222c4438bdd019a 0x30561d983b7095e)) (q (w 0x20b260bc581165d 0x191c2fd4c198b0e 0x129a60ecc191837 0x17f260fc4a500ae) (w 0x308e2598c218c82 0x23f2612cc0b111d 0xf642a74c27864e 0x23e42e84c2993de))) (q (q (w 0x6bc29448f98a82 0x1f6c1a88abc9857 0x3054423848b018e 0x256c45183b3076e) (w 0x12d43dc8bdd0e26 0x3342454847911e 0x2cba60ac3b3076e 0x224c2bf84011396)) (q (w 0x121a616c3b3076a 0x307459744c7898e 0x2f7438988f70afa 0x2f7630a84b50f72) (w 0x18ea60ec0650261 0x17ea487c637121e 0x1b411c4c2f8aee 0x30ce1b683a69863))))) (q (q (q (q (w 0x189a61ac5eb183d 0xabc2f34ad195a2 0x30e6083813c986f 0xeba61dc5070a55) (w 0x16ea61ec233050a 0x14dc2a74c3f84d2 0x2f7e5ef848a9883 0x310e22384490c79)) (q (w 0x286a622cb8b113d 0x6bc2934a1b8656 0xa6423585d6988f 0x312e13385ba9893) (w 0x305a626c5850bfd 0x23dc32385fb0aee 0xbc43898bdd112e 0x12bc44583b5076e))) (q (q (w 0x217445184b50f72 0x211a5eec89f188a 0x221c5ee86150c9a 0x227c62284af1116) (w 0x3094423c85d0a2e 0x274a42ec6f30aee 0x156c5eec5bd0a26 0x1bb447b89ad165e)) (q (w 0xee41da8b730dde 0x211c44784670aee 0x20b42c288970b0e 0x2cbc3058ba0982f) (w 0x1bbc37688f7135a 0x225c60b888b16e6 0x119c41685850b0e 0xedc2bb885d0e2a)))) (q (q (q (w 0x17ec423888f0772 0x228c4238c0690bb 0x2dca423c85d0c82 0x119c475857d1206) (w 0xd4170485d876e 0x15344f783d90c3a 0x4ba30ec1f30a9e 0x2d943894b2f94be)) (q (w 0x2dce276851c96cb 0x1292603c19d0725 0x211c44f4c1787ea 0x311610b8236908f) (w 0x223a627c5ff113d 0x1c2c3798c0b1716 0x223c0e0814098a3 0x122c26b87db0172))) (q (q (w 0xecc1db8c5109ca 0x17f432088a30212 0x30646274c51908e 0x313e2c1882c9833) (w 0x211a629cc19113d 0xdec3bb4c558212 0x1dde423889b1002 0x14aa62bc1ef0a9d)) (q (w 0x316e2768c5988b2 0x14dc62a8c570eed 0x157a3bbcc4f105a 0x1bb44d68957040a) (w 0x12d4447857d1816 0x31543bb8897113e 0x211c1dc83b518a6 0x15042cf892e8eef)))))) (q (q (q (q (q (w 0x119c3778c2d11ee 0xee41d9857f1816 0xe0c17d48939126 0x227c3bb88929817) (w 0x2cfe59f85408eef 0x223a616c2c90bcd 0x227c3bb8c4f9722 0x314e10b82fe8eef)) (q (w 0x50a62ac1b50281 0x221a62bc02d006a 0x12d46124c5198a2 0x314650e8c2598a2) (w 0x17ec2c08ba1112d 0x135c45186410c16 0x221c1dc83b71126 0x224e6278c510e9e))) (q (q (w 0x224c38a86f31849 0x315c60c83da9127 0x224c44581110966 0x17fa445c8470eee) (w 0x20b2449c88b0aee 0x28cc0168ba1988a 0x15dc3bb884707b6 0xf6e445857d112e)) (q (w 0x211c01680371741 0xa341264a338aee 0x7bc17f8301057e 0x211c44d8801042e) (w 0xf64217854d105a 0x2ecc29b8a330f32 0x223c2be889707b6 0x222c2bb8893096a)))) (q (q (q (w 0x227c3bb88471002 0x7cc06e82dc87b7 0x1e660e0813c8eef 0xc5a445c4ed0a55) (w 0x7cc4f2415782ae 0x225e19383929127 0xbba44dc0cd1229 0xdf4588491d923a)) (q (w 0x37407287349467 0x129c1f78b6a9623 0x2244b64b6b8956 0xaec16c496d87de) (w 0xa6c4bb4ba183e6 0xde01b81fe92ef 0x156c2af82770415 0x306629b87ba83ff))) (q (q (w 0x2d225cec57d1739 0x19925a4c24d13e6 0x2b82612c0c101a6 0x2b8630583850c82) (w 0x2c00880150ed9 0xc440ac476d8f92 0x31461bd8a6c989f 0x99c62bc30b0499)) (q (w 0xc0262ec6230c3e 0xa41184c5f8212 0x1dfc16740298066 0x62662781888eff) (w 0x3062627c4b70281 0x2fac3584c198b06 0xa3c22a85cc97d7 0x1b5403987ee851f))))) (q (q (q (q (w 0xde2630c0490202 0x20121bcc819039e 0x31964118c6389ae 0x12d462a4c678c82) (w 0x315605c8c67101a 0x203425a81b5028d 0x2e462a8c6118ce 0x159623c856498ab)) (q (w 0xf8c5238953092d 0x2e4077837898c3 0x1b521bcc1330262 0x276c4dd82db0156) (w 0x23c457a82fb041e 0x319e15c8819039e 0x74c2c28c611029 0x2b660728ad898d3))) (q (q (w 0xb6c05581190da9 0x276c635c9bb0572 0x31b60e7881906fe 0x1b5429c831315e1) (w 0x7ac10a8217049a 0x1fbc15c8819039e 0xb6c4dd8c6d05fe 0x20641bf89db05b2)) (q (w 0x1fba189c2b9039e 0x276c16c831303e6 0xae440c81cf06fe 0xc4c63387ee8627) (w 0x46407386d48627 0x2d1c096437f8156 0x2d1e12d802895e3 0xc4c41184e51009)))) (q (q (q (w 0x1fba189c37f0f9e 0x25c42af437f8b0a 0x11e41bf881507c6 0x1e242bb8809100a) (w 0x75c0e986470bf6 0x89c1bd82fa8f9f 0x25c63f78819039e 0x8e4347805d06f1)) (q (w 0xc2c1c983150db6 0xae440c82fb06c2 0x14e432c43798632 0x83c10b86d512e6) (w 0x224c0f8837900aa 0x20340d181cf0fde 0x293416d87cf12e2 0xae4077831313ca))) (q (q (w 0xde61b78b768627 0x1fec3f78c6b050e 0xae440c81cf0626 0xf8c2af41cf92d2) (w 0x1eb2189c1d703a6 0x15120e7c1cf160a 0x75c0e886d58796 0x207a3fdc8110f9f)) (q (w 0x86c55241cf839e 0x25c62f982dc9033 0x207a552cb87103d 0x207a552caa5096a) (w 0x207c2fd8c678c9a 0x31b607c82ee98d7 0x27ec17884791009 0x202452383e30e9e))))))))) (q (q (q (q (q (q (q (q (w 0x16143c48811102a 0x207c63587ef0b0e 0x74c55287ad18ce 0xbca552c1cf0fee) (w 0x1d4460186cd06c2 0x31a440a84ed148e 0x7540e985fb0b0a 0x319e2c385fa85e7)) (q (w 0x1fdc07c82f31022 0x2f742ae42f3839e 0x20543e7873d135a 0x20142c385851022) (w 0x74c17988090bf6 0x286424942f383ae 0xbce61782f29433 0x1d3c50e8a4b1009))) (q (q (w 0x205452383e308ce 0x74c2c385851022 0x2df44048aa5101a 0xbce2fd82f30f5a) (w 0x1fba552c3131029 0x25b2179c81f05e6 0x190440f496d80d6 0x17d42b384ac97bb)) (q (w 0xbce5ee82f28acf 0x10bc1ec4bdd98ca 0x12b2632c02d185f 0x2e2a634c63f0bd6) (w 0x2f744064c6b895e 0x31b43d64bdd98d6 0x1fdc0ea81d31722 0x73e5ee8809039e)))) (q (q (q (w 0x306c2bb837f1549 0x20240e786c90e9a 0x2a9c18941cf97ba 0x161440888150b42) (w 0x7442bb87ef0b0e 0x318c40641d383ae 0x73e1798823039e 0x15342a7842f1389)) (q (w 0xbce0d98c3283af 0x207a1bfc3351741 0x113c50541cf839e 0x1f3a552c56f0fef) (w 0x74c2fd47cf935e 0x191c40641d3903e 0x74c40f880509ae 0x10cc13485b883a7))) (q (q (w 0x20443e78312954f 0x15dc2c28587102a 0xc4e40f87ef0bf6 0x29941688c550f59) (w 0x73c3f981d103aa 0x207c320831283a3 0x208a0e9c1d31046 0x74c40241d5934e)) (q (w 0xc4e223852e83a7 0x1fea223c2bf14ad 0x1f3e40285770b0e 0x12bc40684d703a9) (w 0x20140e988090bfe 0x1afc3a187ef0f9e 0x7540e8880483ab 0x73c53287f283a3))))) (q (q (q (q (w 0x20220e7c1d5100a 0x1eb40e881d316fa 0x1cc0a341cf839e 0x73e0e7881e83a3) (w 0x1ee20e9c5ed05f9 0xee429a41d587b6 0xee61dc86e287b7 0x75229ac433187d)) (q (w 0x46c4b646e3982a 0x1ee62bf885e8f5b 0x11323e7c60b1039 0x163c3a9444d801a) (w 0x1fbe14d8c3c8ea7 0x1872378c57f0de1 0xaf43bb461d8b0e 0x1fce218816e8eef))) (q (q (w 0x1fee26584d50819 0x30e0e780c30f2d 0x5ca3cbcc2d0915 0xb42402c627154e) (w 0x190c4e9480983ca 0x1c1e3838a46901b 0x204648289011239 0x73c2458c250ff5)) (q (w 0x11fc0798494902b 0x2fdc2a2481d87c6 0x12ec294481f85a2 0x217e5cc812c9047) (w 0x8ca48ec0e50ef1 0xf8c2ad496d8b0e 0x2d0a52bc5330ab7 0x182c2fa4a6591a6)))) (q (q (q (w 0x1b410a82369687 0x1abc39084f29733 0x30561f1849497bb 0x30ce2f083c7084d) (w 0x30f65238b5305dd 0x56261fc4810959 0x5660c781910352 0xade07d82b705dd)) (q (w 0x73c32b868101a9 0x283c21d840481ab 0x3740a04c5587be 0x3bc6304c63820a) (w 0x1454286878e98c3 0x31be2e4857298db 0x18fa638c6290be9 0x278c5594c738b92))) (q (q (w 0x41c080877098eb 0x28de2cc8a3698ef 0x274a189c3130a51 0x3f406a4c798c82) (w 0x12b263dc0f901f6 0xddc5244c7d89fe 0x320610b8ac498ff 0x17442eb82530ea5)) (q (w 0xa2c1328c568ea7 0x62c4bc816b02da 0x11c4237800a84cb 0x315e3218b328517) (w 0x195a641c5b10c3d 0x73c32d4657839e 0x19960e786648cb7 0x198a32ec1cf0cb9)))))) (q (q (q (q (q (w 0x73c35a4663839e 0x1ade0e786b68d6b 0x19f2358c1cf0d61 0x73c33f467d839e) (w 0x8fe0e7823e8cff 0x2602444c1cf1111 0x73c2754981839e 0xe0e7800289d7)) (q (w 0x2bf21b3c1cf06cd 0x73c5ba4afd839e 0x6060e7818096eb 0x30923bfc1cf0efd) (w 0x73c5f54c25839e 0x2fae2c385fe839f 0x8e2642c0db1141 0x233a643c06d042a))) (q (q (w 0x1ef2644c5850b0e 0x2282645c8a70966 0x832646c0db01c2 0x1f92647c6630d52) (w 0x1aa41054c9197d6 0x82e05380450cc6 0x284a649c69f03d1 0x160c2b74c95819a)) (q (w 0x8c264bc537042e 0x11a43d44c9980ea 0xbfc107824c88d3 0x51264dc5ed0c1e) (w 0x2e1a64ec1bd00ea 0x119c2eb4b87895e 0x267e299899e993f 0x31c650c0f910bd)))) (q (q (q (w 0x2c00887709947 0x1032652c8c9002a 0xf7c2004ca78cca 0x291454a4ca988b6) (w 0x5c40bb8172952b 0x8e4015823282ef 0x32b62f6861e9957 0x32be06680c50fbd)) (q (w 0x9a6134826702e5 0x15cc51cc1db1471 0x2a7e54f85409963 0x139e356871b09cd) (w 0x1c6e5b583f50955 0xb3416780230e91 0x7ee0fd85528e93 0xd5207fc65b01fd))) (q (q (w 0x15c2659c2410492 0x1bf265ac21907de 0x280265bc4f109de 0x280618082fd041e) (w 0x2f9265cc37b0c7d 0xf146534be5864a 0xabc07c82ec9977 0x316662c8400997b)) (q (w 0x18e265fc5e30ab5 0x2ebc17e4cc18c92 0xf8c2004baf85f6 0x204607c88109987) (w 0x165e2cb859d0c3d 0xde2a680370a95 0x124a662c0e10279 0x14c0ac4cc781f6))))) (q (q (q (q (w 0xb7a664c00d00ae 0x138c37e4ccb8632 0x35632e80d509a6 0x2602666c3e30d11) (w 0x25841c84ccf86ca 0x33462cb88e692c3 0x334e03981f1046d 0xb6416e80e306b5)) (q (w 0x307e60f8c1699ab 0x2b02550c3e31541 0x3342560c3e901fa 0x18c44bc4cd189ae) (w 0x27409e8165030e 0x29220b2c089020e 0x173c52b46318706 0x42c25549799496))) (q (q (w 0x24044d68aa099af 0x33662e089809543 0x18aa4dcc9b91979 0x3302315c5990b3a) (w 0x16662cc859d06ee 0x3341e58479124d 0x239c26b88b099b7 0x232266fc9a719bb)) (q (w 0x337e2fd8cdf0c8e 0x33860ff86630d51 0x156e47585e10ab5 0x23dc2a083cb1161) (w 0x119c0d1851d0e5a 0x220446d85330aee 0x165c47385a10b32 0x243c276858711a6)))) (q (q (q (w 0x106466f85850b3a 0x106431588c88833 0x165e66888b08833 0x1f242cb8b911191) (w 0x3344d844198832 0x16664e584008b2f 0x18144c0459d8a82 0x308466e88c88c57)) (q (w 0x20f420c85f70c8e 0x168c4c0441999be 0x299c1cc45a38b4a 0x20f602983f48f93) (w 0x2dd2440c3cb0915 0x2bf435848b1817a 0x234e18c82ce9193 0xb3246dc0f10259))) (q (q (w 0xf2c4d848e78562 0x133458549b1819a 0x3dc3324a678a3a 0xc8430d4b7581e6) (w 0xa5c1c84cd18c0e 0x94c2e84cdd8656 0x68c44b42538bae 0x337e221893e912f)) (q (w 0x1002671c67f0d49 0x832672c43b087e 0x38c6274ce399c6 0x33160398cc499cf) (w 0x1972674c3631301 0xd8c3584ceb81fa 0x2b061048ac099db 0x33be1b284d51301))))))) (q (q (q (q (q (q (w 0x33c613a82790ab9 0x1972679c02d07b1 0x10644714cf581a6 0x110c21d85d68833) (w 0x238e2838c568877 0x237a62bc6431585 0x109a5f6c7e717da 0x1c7427443d187a2)) (q (w 0x102c27444278d66 0x13a623c88808817 0xd4413046b392b6 0x33de268840c8e3b) (w 0x199467b4cf987be 0x1fea67ec3e519f7 0x181c30d4cff96ea 0x182630487688c0f))) (q (q (w 0x122c24a83f9025d 0xa642ec4d0188f2 0x10341f286649a07 0x341e62184749a0b) (w 0x8fe199823f0d9d 0xb4a199c3df0819 0x982367c32303c6 0xc7c3034d09869a)) (q (w 0xf341ef8ca69a17 0x343633287fa994f 0x932687c21d0ae1 0xbfc1b5836f03b6) (w 0x1da2688c41905fa 0x1742689c5950b26 0x16a21cc4390882 0x238c46144418112)))) (q (q (q (w 0x1be41ed4d1590ce 0x18221edc3df07c6 0xf6e1ef83db0df2 0x182627084d10df9) (w 0x102a473c32111cd 0xc2437f44098812 0xf9465343098982 0x76c17d440b878a)) (q (w 0x3ec24a44c183ba 0x345e1b9863a8dff 0x203268cc10d0e75 0x3ec58b4d1b8b92) (w 0xdb620c836c962f 0x2882126c4190499 0x10643334a218832 0x27ce20c89f28ccf))) (q (q (w 0x275a19dc4190675 0x106414349d78832 0x291620c8a44850f 0xc52554c4191551) (w 0x10641bd43158832 0x2a4620c8a9086f7 0x2be2579c41915e5 0x10644ed4af98832)) (q (w 0x2c1e20c8b0693b7 0x2ba2577c41915dd 0x106435e4ae98832 0x212620c88488d7b) (w 0xe8a005c4190015 0x106438643a38832 0x263620c898c8e1b 0x4257bc41915ed))))) (q (q (q (q (w 0x106400a40118832 0x1ffe20c87fe802b 0xdd2100c4190401 0x10645df43758832) (w 0x2ec620c8bb0977f 0x2f225dec4191779 0x10645dc4bc98832 0x317620c8c5c9773)) (q (w 0x25da628c41918a1 0x10645a449778832 0xa2e20c828a9693 0xbca132c41904c9) (w 0x106450042f38832 0x2a5620c8a949403 0x32c265cc4191971 0x106451c4cb18832))) (q (q (w 0x106620c8c9a9473 0xee61dc86fb0ed1 0x29e0ea80a701fd 0x1f0207fc1010e75) (w 0x1f8a37dc1b30376 0xc0264dc1bf0396 0x10fc5ee4d1d8232 0x34861b286b49a3f)) (q (w 0x1762691cac50ec5 0x2b6c65c4d2587f6 0x10cc13485b89a4f 0xd4430581730c4a) (w 0x6dc0d6878c9a53 0xcd44bb46838d06 0xddc32583af0756 0x1edc3e086fb1a57)))) (q (q (q (w 0xd041b646fb8f5e 0x34be1d783b11a5b 0xa84143836d0755 0x3052697cd2f0536) (w 0x83c14349399272 0x34ce150836c9a63 0x34de1d58d358762 0x2400781db1a45)) (q (w 0x2802691c01303ba 0x34ee0848d398706 0xe0c4ac85ed0c75 0x9bc5ee4d3d8212) (w 0x130e2ed84c31a7f 0x1c926a0c977074d 0xeba6a1c00b002a 0xce46a2c36d12ee))) (q (q (w 0x191469b8d478692 0x109621285d08c8b 0xec41d5836b12ed 0x2be44bb88a49a93) (w 0x932452cd490672 0x3343da4d4b870a 0x5d418b4d4d9086 0x5d6500824d057e)) (q (w 0xb32500c04503fd 0x160c6204d4f8bbe 0x1d2412883909aa3 0xc8c35a4d53859a) (w 0x3344274d558636 0xcec4794d578f82 0x464089820f0e76 0xe0c4ac84c105f6)))))) (q (q (q (q (q (w 0x12526acc7ed0572 0xb726adc0fd07ca 0x15126aec1dd03b2 0xe145614d5f8a66) (w 0x35745f18d6193b6 0x3596147818e9ac7 0x349a5f0c38517c1 0x3443d94d278c16)) (q (w 0x1f0a512ca250f56 0x31ca6b3c851019a 0x16f431e4c73870a 0x174414a85c49ad3) (w 0x125460a83f70bb2 0x17165f08b0687ef 0x35ae0d481b50fc5 0x35b60d481b10f19))) (q (q (w 0x42405c848d189d 0x349c4ed4d6f8a2e 0xae44c88d5d149a 0x192c0e38d2e9a4f) (w 0x35ce18f89809ae3 0x35426bac5a10a91 0x14cc2ce4d5183e6 0x28fc6844d7787c6)) (q (w 0x35e61bd8b769a13 0x1ff415c834d0e22 0x35ee07789588e23 0x12fc26b84e117b9) (w 0xcdc1a38d449afb 0x26a19bc64b1a6e 0x5cc0be89f3053a 0x26a6a2c07902d6)))) (q (q (q (w 0x27cc4a04d7f811a 0xa3a6c1c6431b03 0x30644394d85842e 0xe0462e4d8787ba) (w 0x3626321860b0c76 0x362e06d80e10ee1 0x9321bacd2306e9 0x5cc0b6807d02a2)) (q (w 0x361431f4d8d93e6 0x5626c2c957031e 0x122a0acc5cd082e 0x13cc2118729184a) (w 0x1912394c4bf17ba 0x6bc19b4d8f8366 0x2bec1508a169b23 0xdcc6a48d17075e))) (q (q (w 0x238c4144d938c96 0x19144374d959082 0x2212322c7f910b6 0x28d26c9c8251b26) (w 0x7ac6884d9783e6 0x35060a88d409a23 0x27624f4c9e90915 0x32042e649d995da)) (q (w 0xa6c15081749903 0x12420bac3730752 0x34c0534d998816 0x339e0d48ce69b37) (w 0x16e108809100b5 0x17b410b85151709 0xe0c4ac89571a7a 0x288e0d28a22970b))))) (q (q (q (q (w 0x2762361c6c30f69 0x2bb43db80ef0572 0x53c13249d981de 0x36761c2833a95db) (w 0x189268ccd1910dd 0x78c1664d9f8b6a 0x1241184da18646 0x36960668d9a9b47)) (q (w 0x360a6d3cbe11b05 0xa841d74da99a36 0x18e26d5c64b06e6 0x285c28182bf1902) (w 0x36ac6c98afb06ba 0x348c1ba8d3706e6 0x141c6d343758c8a 0xd8c4f846458c86))) (q (q (w 0x350a640c20d0d6a 0xdac1264d238022 0x350e046809c86d7 0x364e39e890111d5) (w 0x2c5c6d3c2750419 0x13c0c54dad856e 0x20c0054daf831a 0x36ce4ad88809b63)) (q (w 0x261268ec2151a39 0x22924c2c3450ede 0x30e26dac6510376 0x4045764c3980da) (w 0x7c415e873895db 0x2fe26dbc2e105b6 0x25dc5794bf99a6a 0xce61a4833915e7)))) (q (q (q (w 0xdaa69ac65117f2 0xf3465d436b86de 0x2fc065866486df 0xece1d9836e9977) (w 0x2bb26dcc4210801 0x9fc1184dbb8026 0x160c11b4dbd93b6 0x7cc6204dbf8432)) (q (w 0x361e6c38a2c9883 0x21f446f88171b69 0x34d60da8d349b83 0x2e40688d6b0279) (w 0xdec514824c9b87 0x35065228d409b8b 0x34c6e3c65d0c11 0x372e2458dc98182))) (q (q (w 0x2aa46e6c29b1489 0xae43624d499a92 0x7644f287f48d8b 0x29346bc833a9b9f) (w 0x22826bcc2b905b6 0x2ba26e8c1190226 0x254c5234dd383d6 0x375e4288dd5982a)) (q (w 0x1614552caa50ae1 0x1fac06387ca9bb3 0x28945c788589bb7 0x21cc53e4ddd90ae) (w 0x1614077820510a6 0x16f460d895905f6 0xe0c31d863d0bda 0x373c6bc88570c8e)))))))) (q (q (q (q (q (q (q (w 0x24d44a98c149bbf 0x30524a9c85310e6 0x16845b2c53316ca 0x214c4288a2d1bc3) (w 0x3bc60d85850b0e 0x5026f1c85708f2 0x306a6f2c1c1096a 0x11e46ef4de78b0e)) (q (w 0x121c20b85cc9bbf 0x175a6f4c5f50c7e 0x135c42c47318e62 0x213c1c18c031bd7) (w 0x373c6ef8d7910ae 0x96c1bd4ded89da 0x37a26f7c2fb0462 0x2b6c10b85390cb2))) (q (q (w 0x2ba41bd8cb90d8a 0x224c52687cf1a4e 0xe1c05c848d0572 0x24440ac465989da) (w 0x85c2f682c10c7e 0xbf44d082451802 0x34ec68e810918be 0x37b432c8a250706)) (q (w 0x56605c8dcf09da 0x151232ccdcf1af1 0x273a362c8d71612 0x1740d289d11b0e) (w 0x6a4600813d0f26 0xe0417d491188ce 0xefa4e7c33b041e 0x2c629c85f50162)))) (q (q (q (w 0xdec57a82fb042e 0x29340f887cf15d2 0xae44498d7913ca 0x377a3e7c3870172) (w 0x244268ec0b90a0e 0x347442780b90212 0x12e46108dea9223 0x3474488884f091a)) (q (w 0x373c0ac87cf10ae 0x13946ee41598172 0x136442749118faa 0x5643ea89111a3b) (w 0x56605c8dcf0f9e 0x44c17d8d310e71 0x1f3e15c811906f6 0x24460d686531a91))) (q (q (w 0x2242693c4b9172d 0x2fec25a81cb03a2 0x56c1a187109123 0x31c3bc87b68e23) (w 0xa1a3bcc7d915d2 0x1c443bc837986f2 0x279416d8a4d03e2 0x3522388c0b90572)) (q (w 0x1de64228649035a 0x1f5451288911a39 0x1c4442b88450ef2 0x56605c8dcf02b2) (w 0x36f2213c423084d 0x194378471185ae 0x374417f48918796 0x37c07388a1042a))))) (q (q (q (q (w 0x2ba641082b91af2 0xae44ac888d1ba1 0x276c27288e8911b 0xbec107859b1042) (w 0xae405580e90706 0x22344ac859b8fd6 0x223615c8ae9160a 0x1daa4e7c2b9139d)) (q (w 0x1c9c17d8217133e 0x78423c811906f6 0x285a574c1eb0572 0xefc17d85f5041e) (w 0x7ac08c837b0782 0x37c15c89cf146a 0xe0c2604b0581ce 0x374c51a4b05960a))) (q (q (w 0x2b7c17f81db0676 0x2c1615c8659160a 0x83c10b89730161 0xbe45a3837a8163) (w 0x29341bd82fa92e7 0xb6c44980b10572 0x2c64f281f10572 0x2934058837b15e9)) (q (w 0x37ba058c2b91b9e 0x2d1e16b82b9026a 0x2ac5a3897301d1 0x28d40f5837a968f) (w 0x2d1e15c82fb168e 0x34c600b84e50e75 0x12e269dc4e50fcd 0x1f946488d799bce)))) (q (q (q (w 0x34ec272848d1baa 0x379c4664c9188f2 0x11e46ea88d709b2 0x3946488d5911be) (w 0x2ac07789db1a62 0x2d1c10b820f040a 0x2d1e4468b050162 0xf041df8b431a61)) (q (w 0x2ac15c8b471376 0x3a25a1cb050162 0x2d1e0558005021a 0x3a41ad81371841) (w 0x90c004824b16be 0x2c40558b471686 0x25a4582888d070e 0xd6e0f5836a8163))) (q (q (w 0x273c51a8d9715d1 0x1ff2446c0e701be 0xd6c39c47d18fa2 0xbfc19d8215146a) (w 0x1f4444688f115be 0x56c32c80df01ce 0xd6e05882b902b2 0x20841bcc2b906f1)) (q (w 0x3942cd46599322 0x19640558b471142 0xdac4d0459b9106 0x28d232cc341050e) (w 0x166c32cc6591a22 0x166e15c88211106 0xb6c52681f10f9d 0x22123e7c2b913ca)))))) (q (q (q (q (q (w 0xbec10789db09ca 0x2ac07489bb12e6 0xae43ec87cf123a 0xa1c1b58b768f9f) (w 0xa1e15c82db149a 0x3a409b8b971a61 0x2ac5a383791376 0xa1e2cd87cf050e)) (q (w 0x3a41cf81370bf9 0x1ff46ae84c116be 0x166c14380130012 0xae41718962850f) (w 0xa1c17f81db0cb2 0x2c615c80b106b6 0x21cc2d08533153d 0x1742c28853145a))) (q (q (w 0x25b4118823310a2 0xd4c12f825b10b2 0x215c17c837b050f 0x214217cc0b10fea) (w 0x16142c385bd12a6 0xd5c32085fb18a2 0xbec15f82870fea 0x28b2143c85708f2)) (q (w 0x213c24583579bce 0x1c4c26b835b92b6 0x83c4f9885911ea 0x11e417c8ded050e) (w 0x2c442b87f502b2 0x3aa17cc0ef070e 0x96c6f78029026a 0xa1c17a837b04be)))) (q (q (q (w 0x4d605580ef0fea 0x213a143c28f0319 0xe7e60d82f589ae 0x21641cf85871bad) (w 0x83c10b89f310a6 0x11e417c8135040a 0xe1c05887f510ae 0x2040b4413581de)) (q (w 0x135c5fe88588103 0x256c2458357109e 0xbe623c88f50e26 0x2cca1abcde305e9) (w 0xd5c27688590c82 0x2c442b815905f2 0x12e209ac13501de 0x4d44ab42f99836))) (q (q (w 0x21443838a98826b 0x213c3208dea86af 0xd5c2c38de70bf6 0x85c1cfc85310ae) (w 0x2c40ac8135040a 0x13641ad8712826b 0xe7a1adc479182a 0xd6c0778957040a)) (q (w 0x4d43ea885310ae 0x34721cfc1590162 0x1f541cf85851836 0x4d60588857026a) (w 0xd5a1cfc7f50ef1 0x161c429835b1702 0xdcc32485fb0b0a 0x4d4422839f0faa))))) (q (q (q (q (w 0x2c60ac80b110ae 0x296a09ac5850bf5 0x24a4559415983de 0xd5e14e87a70f72) (w 0x8141098dd511b9 0xc6419d83570462 0x22840f888f300e6 0x3bc4108101020e)) (q (w 0xd6e03287a686af 0x22821cfc0490241 0x1bc2260c101020e 0x300409e87a700ba) (w 0x1624669459b81c6 0x31cc46e8dd5040a 0x130430188f30676 0x3bc29d882106ae))) (q (q (w 0x11bc238878e86af 0x63429381530b13 0x208419d8385011a 0x2f7232cc1af0a0e) (w 0x2874378c8f519ca 0x1d1427084d11202 0x1c1e1e58d750e7a 0x4bc17882931a49)) (q (w 0x1a5448087610462 0x1c1438580550092 0x2ac24581210e1e 0x1c1c0f082e10172) (w 0x168444887a70cb2 0x141c1ab87cb0976 0x1234436884708f2 0x2ae1e580ef0a2e)))) (q (q (q (w 0xd5e3dc80750f4d 0x1de61268a171465 0x2aa3e7c6890eb5 0x20846b888830162) (w 0x220c0e0859a8157 0x166e1e588211ae2 0x63c2a08361166d 0x1c2c04486cd0e86)) (q (w 0x37c24588a10e1e 0x196447982e10172 0x224438387a703c2 0x11e40d785070b42) (w 0x123425d83cb0a2e 0x220c2cd87cb01f2 0x24522cdc8211ae2 0x196623c848b14be))) (q (q (w 0x21b442380ab0b35 0xa9c3d340ab8162 0x1c1e26b88ca8b37 0x1c1a3e8cbbb05e1) (w 0x130c50740ab8156 0x2ae05589928987 0x23a43eac35112dd 0x240437986f0908b)) (q (w 0xf2c24587050e16 0x57427184d308f2 0x57646588450fd6 0x14aa378c8451195) (w 0x141c401861f0856 0x21160da860b0c86 0x328a446c53b1196 0x22343e58bdb1a3e))))))) (q (q (q (q (q (q (w 0x1bc43f584e309a6 0x1f2a0aec8e902ba 0x211c0ae80f9108a 0x232c474853b10da) (w 0x339c47984c082bb 0x13643f546f186a2 0x145c24686f1108b 0x2e41e586588de3)) (q (w 0x23dc5e788dc911b 0x17640bb875d18e6 0x16e423682990866 0x7840f587a70ef2) (w 0x223469482e10356 0x1fac1a886250b3e 0x68c29d882109b2 0x57437887cb0c16))) (q (q (w 0x2bc20aec8e910da 0x1f2c18c83511bb6 0x23a44a1888282ef 0x2ae05880ab02ba) (w 0x1cc14482830461 0x30e41c288a10c7e 0xb7419d85ed0a0e 0x1ddc0e080e305c2)) (q (w 0x1fac46a81f31042 0xe7c118415d89ca 0xa3c1448283031e 0xb742f68c730c7e) (w 0xe7e1c281f3105e 0x39c0b38daf1141 0xe14283839f01be 0x1234410833b035e)))) (q (q (q (w 0x27ec68041679196 0x1b2c4ad8693073f 0x155410646f18d8e 0x1ac421b86a70b9a) (w 0x20be3bc824f1302 0x2441418da3031d 0x6bc283863f105e 0xd841b18365040a)) (q (w 0xec37882ed05de 0x37c15685ed1142 0xb8416c88f30172 0x1fac0ae87cb02ce) (w 0x211c27284e109a2 0x23540f9882110da 0x1cc450415d9196 0x2b1c0b3cc39027a))) (q (q (w 0x3e43e581b50eee 0x21b4465815d01de 0x2ac05884d711aa 0x20be0358b2882bb) (w 0x1c1c4c988211ae1 0x32b20aec15d1106 0x140c27c878f0b5e 0x190c0f982dd1ac6)) (q (w 0x8c43888bc6911b 0x276c2d782110ffe 0x182c0f9896f0c3e 0x394450806d0c86) (w 0x1ddc4748821111a 0xab416c47ff91aa 0x2f720bbc17705da 0x10fc27184d389a6))))) (q (q (q (q (w 0x65c5ed8ca309c7 0x932446c7cb0fd6 0x3a42d88029050a 0xea42f682bd0c42) (w 0x19444bb82e105b2 0x2234441834506fe 0x211c28b87d50ffe 0x23540f9882110da)) (q (w 0xd4455d402991d2 0xa160f9884501d3 0x1d841b08ae50ea5 0x5dc21f84ed0a32) (w 0x246465084d50d22 0x2e42658bd90de2 0x182c422835105c2 0x5de3e588e90346))) (q (q (w 0x2dfc118806b0f4d 0x23cc12688a10422 0x1cac31287eb0b62 0x1f2c47a890109b2) (w 0x17b41bf882112ee 0x7cc1a282d9057a 0x18862768b228753 0xa140bb88830752)) (q (w 0x21b442380291196 0xa647488d503e6 0x16c3888a7307e1 0x16e4ed82110122) (w 0x244118827f031d 0x16c428f824d0422 0xb642f686250c46 0x36fc499805b1742)))) (q (q (q (w 0x59c07288a100da 0x7cc3bb8821036a 0x5de52d824c80b7 0x3bc02d84d91195) (w 0x7cc07487eb091a 0x23a401480f90f96 0x21b405588d502ba 0x2b2c0bb40298162)) (q (w 0x8ec13e89db1742 0x3ec1b7405b846e 0x5766b082e08157 0x21920bbcb910051) (w 0x5dc058886f09ae 0x16142e48b78850b 0x26b426187688753 0x15041f8c73d1202))) (q (q (w 0xea4462853307c6 0xf2c23c85a109c2 0xcec56784d70987 0xb741568d5d05c2) (w 0xa4058884701c6 0x14cc1d488c48e23 0x17c415d8769049a 0x1d0418c82db055a)) (q (w 0xa7411c47ff9aba 0x1e7c2c2821300ea 0x21e426187b90a72 0x357429d83430676) (w 0x130c126488d81c6 0x223416d85f10576 0x23dc3ae87ff0bbe 0x357423c8d750e7a)))))) (q (q (q (q (q (w 0x130e26b83cb01c6 0x130a3bcc33b0ef1 0x211c38881e103d6 0x130e0bb80290162) (w 0x1992388c4d713f9 0x1ffe476840d1582 0x130e0bb84c30e21 0x2236039806d0e75)) (q (w 0x151460a802318f5 0x256c47b89010916 0xf8c20086ef0dda 0xcea478c4790a66) (w 0x23ce1708acf0752 0xcec12682bb1705 0x1b141ee8598923b 0xea4109853118de))) (q (q (w 0x23cc0f081eb123a 0x119c47888df0b0a 0x2094423815b01c6 0x2a14466853b1612) (w 0x5dc14284c3119a 0x16ea0bbc0290162 0x161c2a7854d085e 0xd3426b82859186)) (q (w 0x130e07182e1159e 0x7cc2ccc4d71185 0x5dc0148b910986 0x1b1627287d68987) (w 0x1532479c4e50fc9 0x2e443884929985e 0xb82261c0290986 0x25524b1c0e30676)))) (q (q (q (w 0x136446649698b0e 0x258c3f6896912e7 0x223411d823704fa 0x235c2c381f30eee) (w 0xa40bb84c3104a 0x130e32e8cb682ef 0x21924b4c4d90fcd 0x1cf24c8c7d709b2)) (q (w 0x243c2a084ed12be 0x200c30f840f0b3e 0x14cc1f1895f8c82 0x17b423c88c50796) (w 0x11e44af49bb85ba 0x10042e78540939f 0x273a519ca5713cb 0xf2c4b4853307c6))) (q (q (w 0x5766ae815c939f 0x16144ddc9cf1375 0xb745c785ed01d2 0x8dc0368dd8939f) (w 0x2e3c4e789bb0426 0x2b3c16e89db0bda 0x3a42468d5d05c2 0x273e2e784009377)) (q (w 0x28ca4b4c9691189 0x1d0c4b4853307c6 0x1c1438589ad0de6 0x2e423c83cb0916) (w 0x29ce2c289a694bf 0x26ec5c780e914be 0x100427780aa9377 0xf8c47588ed182a))))) (q (q (q (q (w 0x230a055c4791ab6 0x3a43f28b8f09b2 0x2a66370876694bf 0x292a4ddc9bb14bd) (w 0x14cc1f185451396 0x37641418c309397 0x2e0c10985f10ade 0x16144c88351123a)) (q (w 0x219423389cb10d2 0xa0e5c7848d145e 0x2476555899d1579 0x11e44b483510c82) (w 0x6c06a49698796 0x2874507840319ca 0x3f439e87451202 0x267c2b2854501f6))) (q (q (w 0xf2c23c853307c6 0x2c442389690037 0x7840bb81230052 0x7840f58283171e) (w 0xa40bb89bb03b2 0xa40bb8a730162 0x35416b8bfc81ab 0x35601481771376)) (q (w 0x1f94141c35117f9 0x3545c788c309b2 0x16a06ac1770052 0x30a202dc1f31352) (w 0x16c039806d0782 0x3542c381f30eee 0x8ca06ac1770052 0x122a0bbc213053a)))) (q (q (q (w 0x24044d18c15024a 0x150454f873d0e8a 0x2834434853307c6 0x28bc3da8c1b0b0a) (w 0x1f9a16bc47910de 0x1dde2728a491b3a 0x16842a084e107e1 0x17b43bb853307c6)) (q (w 0x357417082dd055a 0xfc61e5851708f2 0x4b42f1838b05d9 0x168407c85411486) (w 0x1e1459687c510fa 0x268c36686950e86 0x2e4245870f0e16 0xfc61e5847907e2))) (q (q (w 0x17b4290839d1785 0x357417082dd1a56 0x1943d1439d9716 0x3e40c981cd0256) (w 0x148640b87c51a56 0x14841f182f10df5 0x1c3c38286951202 0xe1c1ce80b90916)) (q (w 0x28ca1cec51708f2 0x1c5447b86f30e9a 0x14cc1f18c150e26 0xfc43e688df01f2) (w 0x191c23c83cb073a 0x306a1cec2d7108e 0xe761ce83f18b0a 0x17b417683611491)))))))))) (q (q (q (q (q (w 0x299237dc2dd055a 0x11bc238890f0c22 0x64c3d085070a56 0x2e4097891900ca) (w 0x1c6436686950df6 0x16146448c1507c6 0x1f0c3238c1b01f2 0x2c423c839d10ce)) (q (w 0x35da1cec0d50052 0x2194506886908ce 0x167237dc86f145e 0x25a623387778b42) (w 0x1f143e0853307c6 0x26a626b88c49323 0x264407c85a116ca 0x23c24ddc3cb08f2))) (q (q (w 0x237c478c46709b2 0x1bec1e589bb119a 0x235a4ddc8470df7 0x16144dd89cb8b32) (w 0x12341ce84b90bfe 0xe7606a80290162 0x10324ddc01b0f89 0x32ec67c4a2f9976)) (q (w 0x268c6ad82f10916 0x1cf43a284e11202 0xf2c23c89bb1aea 0xa4058884707e2) (w 0xfc446f49bb81aa 0x1f3407c85651467 0xa405882d71376 0xb5e1ce81e101aa)))) (q (q (q (w 0x134422e805f145d 0x26ee200840309c2 0x1c5c66e82090301 0x12244dd418181f2) (w 0x305438a86f307c6 0x2c7a38bc47901f2 0x6041b0838d0a0e 0x246409783cd07fe)) (q (w 0x35c443d87170916 0x256c3b084e50fca 0x1c5437086cd0d2a 0xf8c60a87190e26) (w 0x3e43238c1b1912 0xb5c43388d70f86 0xa4058884708f2 0x6061ce81d901aa))) (q (q (w 0x211c2ff85850df5 0x60425c80290162 0x6044e580d5091a 0xb5e1a8891c8303) (w 0x25e21cec0b90d86 0x1c1438589ad0de6 0xe74361c9270916 0x4d4434853307c6)) (q (w 0xe761e584790c9a 0xe7437dc4b91841 0x65c32c439d891a 0xd443f34717818e) (w 0x247605c80c7123a 0x2fb4290871710f9 0x2474245870f0d2a 0xf2c30a84790f8a))))) (q (q (q (q (w 0x257a290c64d026a 0x11e405c82dd0bda 0x14cc32681350796 0x784361852107c6) (w 0x14cc1e584790036 0xa406a852107c6 0xb7200dc0b1108e 0x150405c859f195a)) (q (w 0x7844ad88f70916 0x3e417885650e26 0x148429983e30036 0x35401484790c9a) (w 0x12341ce86fb0796 0x60406a80290162 0x2fcc1a8876e8037 0x24641f384d2873b))) (q (q (w 0x1f92269c1971942 0xe7605c80c7073a 0x2fcc43d84d30fc9 0x122c211860b1286) (w 0x3054389895b0a2e 0x3e43268135119e 0x1f0c37d839d08f2 0x12340c0801b10ce)) (q (w 0x35401480b1108e 0x199c632854c8037 0x7cc2c385371882 0x153401a8c2e8303) (w 0x35e42ff439d8a9e 0xa4246801b0b0e 0x7ac126401b81aa 0xcec16d82e10576)))) (q (q (q (w 0x356151882e8053 0x13c422f83e7132d 0x1704103855c88bf 0x51c0e4879289a7) (w 0x167402e80b908d6 0x21cc2998a9f124e 0x28b4428847910a6 0x303a290c857096a)) (q (w 0x1684290855d8b0a 0x214442b884f096a 0x148600d87b309ae 0x1b0e2c28de110a5) (w 0x3e43618c1b109d 0x28b405888430a42 0x6c42b885910a2 0x6c42c84d708f2))) (q (w 0x1ecc5c882f48a43 0xbd600d885710b2 0x6c42b8de70a41 0x161c17a812313d6) (w 0x6c42b848d0a42 0x5eb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555024665588318212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,54710128814497624928985140),(19,7674638256168252850309),(20,6678505073937625620628),(27,71335183677961894102401192),(34,13208337187768711176199),(45,9335097462316812542088),(55,1121523314164293729),(64,56825896815999337094086789),(74,8301967182757513920662),(75,113260906021007),(83,1992356458997481521156),(84,130869245464505973024653331),(85,465560778445863940217352858378621157916727),(88,6752269496495165317172),(89,100067639189659),(91,118209647976595),(97,14942159953224739758086),(106,6383334645811997974663),(108,7261894951168312449307894763348000),(116,1139510222534189209),(127,9297848146914723266684),(154,140754200354985),(170,1126021967331434643),(171,9224227824150620029075),(172,9335097462319832473769),(174,9445872498502953894036),(178,636364050238970674866159681671),(179,74959636536263985746575506),(186,633900865099130604870259982497),(187,8560329677933764706449),(189,1004389038701052044),(192,9298280536465791688873),(193,1135012671898681500),(196,549711270947254737214635131022),(231,32040223829836485148057604),(232,7969754636150751002757),(233,138001461469334),(234,548888),(235,76170886956420410062962824),(243,1315079681447600132),(244,1315106069726666756),(251,99517413433477),(253,8707908163811694452869),(255,886453928013460644046087569414),(256,76473745596095335159365794),(257,1026919682631049348),(261,487301631484059928958990654722889727778820),(262,1324114368627269638),(271,70126220951332925597876358),(272,1035923583082487942),(273,1035927981531652230),(287,307041168638452088749129302044),(294,102266259734690),(297,1657385142991847469),(304,68915708509049480019157140),(306,549694344842068487938004664468),(308,1067448230181314708),(311,13208337187768711766095),(320,68009752131199995640807559),(321,139104932503709),(322,5111783782572358790495232984907872),(323,8818579617206003564698),(325,1013429776952729733),(327,16040902799),(340,77380070868302693309612176),(347,1396163716931960851),(354,837769598330101906),(363,42540427762928781825971294002452512836),(373,11437445232199360462895),(376,12617964804669589348377),(377,7121289985950399873177),(378,76168562112657292780019764),(380,1121523865128452248),(388,224308694573117),(393,1153045214162182304),(394,105015844151461),(409,123314344715807602564980802),(411,8301904120816986226845),(412,77380587521253595929714850),(413,851279847053607069),(423,1153060604975915181),(427,911198828550544612316339281985),(428,1153058409375604889),(429,136349105725449),(431,1400652473018236948),(435,3910998008641286946860),(437,869299743725289634),(438,106115691282594),(439,262470492295739758674184388614),(442,42539859885177392620526817108870823990),(444,7121294493398921978018),(445,105015642783906),(447,1031430430090764457),(458,11806208975238779371537),(462,1044961022799282325),(463,1062255322732092060519150829588),(465,77378373745326065200660625),(468,1121523315976298665),(473,32039855016569794759639046),(476,8377608224659482188240272920887346),(477,887298196832829572),(478,896305396087570564),(479,950348591616016516),(480,124804368744580),(488,13134550210374361849933),(490,11953940565911115702276),(492,13691822212),(493,4605272681164865872171008373678419445392293938),(501,6653437518339196800118881595719705),(504,136904701649065),(505,9187550532977523704007),(506,126457663250566),(507,500956463225280089051911111229147816927254),(516,1567320846488952860),(517,262470492369558261266127536146),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,76473819180403598646591638),(525,986377388634980484),(526,119860593524899),(530,13577299091389214728261),(531,307041169819174324852394311708),(540,1657384043480211527),(541,1657381843852976176),(542,13208337187768711651407),(544,7305658333200229924999),(547,9224227824150620070045),(550,1035946675980648595),(555,37783433363963737478234150),(559,3800466176182080241686),(564,1134986279256858705),(578,84122774044758),(579,119861130453138),(593,14966907031),(608,136349710737540),(609,2150175607069896720337864199553028),(611,117661905412242),(612,1126021967331868829),(617,13208337187768711438383),(625,32040076422538523973271581),(627,262472305868963647901279993884),(628,1531279404482338836),(629,20605184092936967036127233118293770244),(634,192420910907470),(648,136354408882380),(666,16913375373),(668,15436906723),(671,126035018155287723565793317),(685,108211478923908868997890135),(686,1121523315909525673),(689,131407277514886),(690,3800484190580992409622),(691,619042261483807790925434208406),(692,104465887019161),(693,19647332212727234408218646),(708,1117016417277452433),(715,15384967400829514850329),(716,1026943868732211285),(717,1116998822339616784),(718,32644834507279763107266628),(721,269902968825080357342314709038),(725,13134644787616005505101),(726,13429788191944442740780),(731,138554371768524),(732,130307430383788),(733,138554371571884),(738,9445732859425439613078),(742,131407076245678),(755,1878068121400131634),(771,1711436585125773371),(772,14610384314611207356482),(774,139102919516317),(782,77682819084263437972709545),(784,16980123743),(789,2535605765745535260714062871642156),(792,140754267414711),(802,9335065900284372033686),(811,1751936540138848260),(812,26297272829385728552280084),(813,1769950938648330244),(814,1787965337157812228),(815,11364045576467592421401),(816,126033542186047456325828627),(817,1823994134176776196),(818,1842008532686258180),(819,76171514145718916993065096),(820,115154169283443240294711316),(821,8560320698774472466596),(822,13208364209916567248966),(823,25692699239112873404039188),(824,1445714860993806384),(825,1860016886029533206),(829,3481873),(830,1751958533056086060),(831,1769972931565568044),(833,88514981232656),(834,3318037),(835,3350805),(836,124825649627337670324174870),(839,3449113),(841,3514649),(842,3547417),(843,3318043),(844,3350811),(845,3416349),(848,3252517),(851,3252519),(853,3350823),(854,14352044320389790793794),(855,14499618272979467206722),(856,1783483730447679532),(857,1878056575789867028),(858,1819512527466643500),(859,1842030525603495980),(861,2531609),(862,77378373754332164943773841),(866,819740902477701174),(870,3547447),(871,11363649248705133256724),(873,136353871487108),(874,13134550210374361849892),(880,3547457),(881,186922681524277),(883,3252549),(888,11474266673745844420628),(889,3481929),(890,2941257),(892,14942340130748496445506),(893,1139547609956532376),(894,14610298737421724516418),(895,12617964804669589348371),(896,3318111),(897,80273342496875),(899,136354475253845),(900,3449173),(902,9445602263832338890897),(904,123155772317781),(907,26297272829391227653955609),(909,549710667369995814319500083332),(910,76472970621166809125200020),(914,92368775725188),(915,1026900988382969956),(916,56494339993990114342801429279533342726),(920,1589831148581290032),(921,3514721),(922,80273342496852),(924,864771401797632064),(925,1134987379439861884),(927,62870636653085369849487502),(928,4612235513112969052196),(929,3481957),(932,6247229765882061438279230744051718),(934,3481959),(937,61147003097275227364555517762478899266),(939,963850593599782998),(944,3481969),(945,819735405523927094),(948,1860053722890649650),(949,1035908187637710950),(950,981897982155882520),(952,1008886589873487968),(953,810728206269186100),(954,657604719426961424),(955,37782769240641937099767876),(956,815247201609728157),(958,8560320698774472663204),(959,51177427936563469212387987540404125700),(964,140754200305879),(967,136354073264332),(971,8458606640825314068308624958464037),(972,8301741982433502462088),(982,1040449722765156487),(988,1657393389127606289),(989,8560329705973257527465),(996,19647258394216945212882952),(999,111527465611576749402406934),(1000,2109625644049759195788039638269977),(1002,139103321890973),(1006,1544768760739938326),(1015,77379812613877415105822880),(1017,7564052382712339865754),(1019,131406002446470),(1021,15053020599039514230850),(1023,267918644895784199447479418080907264428498130846236676),(1025,1153060609606844620),(1026,77380587534761644086501524),(1028,11363649242107861958661),(1030,139104194666718),(1032,15237433991081509568537),(1034,56494339996462971996124668918069895174),(1036,8781695141208258961583),(1038,1540287703248216083),(1039,257522057164172478927826354196),(1041,77380403053828803430449304),(1054,126457663250575),(1058,136349911621717),(1059,1491011),(1060,824256599887724694),(1070,463924094242054211),(1071,28412966877236173258014740),(1081,1035926876180766772),(1088,1531279404348096532),(1092,119998505593084561080893444),(1093,1153045213624926303),(1094,9297920205609078169724),(1096,4612140928723358785553),(1097,1031424932129874068),(1098,1130534910794539170),(1099,96718677692073663508422681),(1100,77380513720764852942020770),(1101,84628017489329076144701465),(1102,1153039715060170912),(1104,136349240836228),(1106,77380587377132908953485472),(1112,28317776302989068642130713966038496449290116964356),(1118,981902380337037398),(1124,2150098843603716468584700197396484),(1129,1387212592636117012),(1133,10330424396850718212115),(1137,16980385975),(1139,1387177408666705956),(1141,1540287703718486098),(1142,12618036870511105556559),(1143,29319919473846178935898120),(1144,17282053283486290066691940819250110516),(1145,1026906485336866901),(1146,1540282755446382614),(1147,3416421),(1148,33249445004552116728627268),(1149,28412966809682178847457288),(1150,11363577188362450542617),(1151,972895731106570438),(1152,3383639),(1153,2810185),(1154,3383607),(1155,2547993),(1156,18740379584583234373206036),(1157,25691961310803128658108438),(1158,3416445),(1159,1153058958997176526),(1160,75263934175139180162859165),(1161,1071984270166614182),(1162,10330568524683647590420),(1163,140753462083795),(1164,26297272838392927807021076),(1165,1265563178176757782),(1167,1396149973036736534),(1168,17181941996),(1169,118761685926041),(1170,1044961022799618212),(1171,267426484283635822124312592404),(1172,8560320698773935521924),(1173,11363464594523139842073),(1174,11363568183911840456729),(1175,16980582636),(1176,1157562001754161216),(1177,1013428673683046536),(1178,13208364209916567396422),(1179,16980123836),(1180,1535784103621312534),(1181,1265544484197122068),(1182,141303955292224),(1183,32040039506532928642973762),(1184,17181941948),(1185,16980123829),(1186,1544788004810915872),(1187,1544781406935744532),(1188,139104932921560),(1189,3121461),(1190,18135842874288826065534996),(1191,1445708813008764960),(1192,17247993920),(1193,4665399900503324351487861995241494),(1194,136904768757913),(1195,12282282134),(1196,12282380438),(1197,3416405),(1198,128105990357056),(1200,1391648023146627120),(1201,6678505071188846551193),(1202,1013428677844287638),(1203,140754468831420),(1204,37782769240641938240618564),(1205,29319919473864323226796064),(1206,9187509969790390550692),(1207,16980385980),(1208,116010624778388),(1209,1135030259721871389),(1210,707149264204234888),(1211,869296994543542434),(1213,11363577185613537116185),(1214,3023207),(1215,1607844447579144240),(1216,262470492037476332793191841836),(1217,103366241001619),(1218,1153060605781254292),(1219,140750441808025),(1220,140754468945981),(1221,1153060609606459549),(1222,9445872479810987868322),(1223,689132662241525788),(1224,4665508851921277347675251052937240),(1225,136349911851093),(1226,3416373),(1227,29319919505397767626555414),(1228,2793781),(1229,25692699239113973116993556),(1230,2924885),(1231,31435871794169839821815828),(1232,855784546259771542),(1233,3514709),(1234,1391659019605147668),(1235,16980582632),(1236,1035951067986968661),(1237,1013428677844189334),(1238,3383655),(1239,2941285),(1240,15385039467769401614361),(1241,84122774044756),(1242,10939973686),(1243,9445872482559699689625),(1244,215421214167891416914290016281),(1246,1445688469291941908),(1247,1873556825594003504),(1248,8302007728900203405472),(1249,141303954964544),(1250,9298226493818341236872),(1251,7969714102104837128325),(1252,19647258394216945212899348),(1254,3449161),(1255,12101564071842467594308),(1256,31435650401713008331194376),(1257,140754468847838),(1258,75566387153120553030008978),(1259,9298203974172413624516),(1260,6752323566078972657687),(1261,1139514621721690274),(1262,130856783429811),(1263,1387141674270367780),(1264,11990861078954968186946),(1265,13134635782615975370788),(1266,881512443984044769577183789124),(1267,1481731012152557588),(1268,31435207625812043773804564),(1270,1481701871268839432),(1271,9335097462319832735908),(1272,1396149973036736550),(1273,1139514621251829917),(1274,138546787393565),(1275,881516070650823149021578166292),(1276,1126024165750956215),(1277,3514711),(1278,1008892086827352149),(1279,1477237857079926792),(1280,886453928013460644046087569431),(1281,1121523316177813670),(1282,193520556818464),(1283,1026926273861558336),(1284,1396220891536728102),(1285,117661570228358),(1286,1026920778988101686),(1287,1540282755446382662),(1288,19647332235247982129479712),(1289,19647332235247982129446932),(1290,6936754982421794029713),(1291,138000387637410),(1292,28412966863738020437475350),(1293,1711436586065338413),(1294,3514697),(1295,1950076232515354632),(1296,1153027619291414685),(1297,1585320401457127441),(1298,810733705034899477),(1299,1153027620231151773),(1300,8191210155471317213334),(1301,119311374155873),(1302,1026919676791791668),(1304,1026924081684324520),(1305,9298280533163229806694),(1306,103366375415972),(1307,1076487317018214562),(1308,1040433780048076967),(1309,12138426031493557567526),(1310,3547445),(1311,1031424932129906845),(1312,136904298913985),(1313,940942028867007175288410374204),(1314,869298643609600157),(1315,1612345298226176038),(1316,140754267414718),(1317,1477236208819634246),(1318,99517749108884),(1319,14698561693),(1320,11363577184513824161817),(1321,2695449),(1322,6936696433976766767237),(1323,13208364209916567396439),(1324,92368640614409),(1325,9335097462319832473764),(1326,1531332180906229780),(1328,2810165),(1329,26297162157928486757777430),(1330,1026940575633997924),(1331,1010265462141159845005571407904),(1332,102767107247278954608328724),(1333,9224227824150620070042),(1334,140754468847806),(1335,1396220891536605206),(1336,1261025489527668741),(1337,139104932913321),(1338,19647258394216945212899336),(1339,1540278906014556182),(1340,138544975347741),(1341,15973728443),(1342,272378244514514778272773226518),(1343,137454927200439),(1344,10330415389651463372805),(1345,138548935098465),(1346,1134992876326625365),(1347,3579091736498079531030),(1348,136904768675993),(1349,1477237858892283912),(1350,1711436586065240109),(1351,9298023808193998979227),(1352,1153027620096721041),(1353,85770296369236),(1354,77379554359460933263442077),(1355,257515709270439689015296950280),(1356,3023169),(1357,109413689344135),(1358,103366240018453),(1359,32644834507279762436161544),(1360,15237479035876493942822),(1361,1544791851490902024),(1362,8560329705974331129990),(1363,15906668685),(1364,77378373722804218773110941),(1366,9445746394417134698656),(1367,118209782243481),(1368,9445746396066469306528),(1369,1711436586065633340),(1370,107598382910851809831845897),(1371,972865490711134341),(1372,136904701681880),(1375,1044962122310148135),(1376,108211478896886720403791879),(1377,140754468716734),(1378,106115154460838),(1380,1044962122310688903),(1381,124807187701924),(1382,1477237856945709064),(1383,124806717800596),(1384,77380587521266241387331744),(1385,1040432131183132807),(1386,13208364209916567281702),(1387,8191210148874247389329),(1388,1031423832416788613),(1389,131403921899695),(1390,1153060605110141103),(1392,139104932782255),(1393,31435207625806546081054728),(1394,137453853196399),(1395,1657456061760471088),(1397,9445872501801958678696),(1398,67101360454354063401844883),(1399,9445872480361146392738),(1401,77379554359466430687420578),(1402,104465887043719),(1403,869296994543485073),(1404,1139516821281816738),(1405,1135011022027219100),(1406,14647012062339038109700),(1407,106115154362518),(1408,8560320698772593418404),(1409,12282380441),(1411,1153043562075881634),(1412,1135032458745126981),(1413,15053020599039849799746),(1414,6678428501746964791380),(1415,13577299091390624038989),(1416,815235655193903188),(1417,140754266480735),(1418,3023129),(1419,1396163717401862163),(1420,1396149973036507155),(1421,140754468659390),(1422,981897982156210240),(1424,8191322747111268819079),(1426,16980304065),(1427,62870636594536924620849285),(1429,13577290084190966644815),(1431,1535741218305245192),(1432,208924121587772),(1433,140754468716727),(1434,140754468659383),(1436,13134568226422474448964),(1437,1441255788969967648),(1438,1441256896803119136),(1439,881490688558824550380616826948),(1440,108312969494662),(1442,1603340298196131908),(1444,9335115446478148223133),(1445,1265568675265019912),(1446,12101532542244747280389),(1447,100617461989437),(1448,999917328065020051),(1449,2941239),(1450,1878059875465732164),(1451,14429905077),(1452,139104932954300),(1453,13577366645385034596400),(1454,31435650401706408711168008),(1456,138000857333908),(1457,1135007168165748790),(1459,19647332235249081641074710),(1460,1153060608264618190),(1461,69823657410009289765077124),(1462,6493974569610130817159),(1463,106397573658627413702639648),(1464,1261025489527685127),(1465,1585389670891126816),(1466,15089828501747556081668),(1468,1121527164670107874),(1469,14020088513050138124341),(1470,140754200223897),(1474,9445557220139953496214),(1475,139104932864215),(1476,1878069772278341692),(1478,9224389970231691722898),(1479,139104932864153),(1480,16711950489),(1481,16711876801),(1482,139104194404542),(1483,139104932790465),(1484,8560113501852780404871),(1485,122407834890603758849982530),(1486,196819494387791),(1487,972865490711117959),(1489,972895727750684820),(1490,14899699823),(1491,9187550532977523703905),(1492,140754267390127),(1493,1121526065091354820),(1494,9187519006128649724039),(1495,8486358058452854882472),(1496,1153027618351849617),(1497,1121527164602982497),(1498,140754200355045),(1499,272378244514564324466885181462),(1500,77378373745327714468077713),(1502,1153043563350868125),(1503,9445732865473827405986),(1504,3800484189481279455252),(1505,1126036810940031166),(1506,1477237856945774609),(1508,7121303503347090104497),(1509,32644834507279763442909204),(1510,1031423832416821381),(1511,1603340847884836900),(1512,1387141674270367764),(1513,7969754636151019479173),(1514,137455665397953),(1515,10330415389651731947542),(1516,10330613566177009647636),(1518,32040076422541273222185026),(1519,25692699239116721896177684),(1520,1153043562142892182),(1521,1031427680908943508),(1522,11363577191111095369757),(1523,972883632652992660),(1524,140753462108350),(1525,136904567357609),(1527,139105000169660),(1528,139104932864175),(1529,9335178538108174377117),(1530,77379554490087314904318097),(1531,2924853),(1532,77378373745318368619266201),(1533,9187491964736656031892),(1534,16980582588),(1535,6235720156976914792593),(1536,761192459732680849),(1537,139104932839614),(1538,16712007873),(1539,11806353092076257116189),(1540,13208945174268498165830),(1541,12282380454),(1542,1121523865665151129),(1543,136904768757976),(1544,1153058409308528856),(1545,9445746397715199697053),(1546,1540287703248683030),(1547,69521425955105635693084806),(1548,1040457421293019305),(1549,16712007905),(1550,1261025489527685137),(1551,8486502191785355919566),(1552,16980582616),(1553,139104932782233),(1554,15089819494550180372486),(1555,93091900179186579986096153),(1557,1153045214564909213),(1558,126035018141776923609833493),(1561,1603338648727216205),(1562,1130525566757953671),(1563,15385134050509878386741),(1564,761196308224704647),(1565,140752589553824),(1566,31133566489222998084861974),(1567,999919528229519510),(1569,140751515803838),(1570,8560329682331811217544),(1571,1013431976446263453),(1572,1657385142991724561),(1573,138554371571901),(1574,136904701575337),(1575,74961665921310322167300244),(1577,1040432131183288470),(1578,103375259109585343610478600),(1579,139103322226878),(1580,812166045325699516855491280964),(1581,1153045210403168337),(1582,9445872513896787853474),(1583,104465886920857),(1584,5571380636553549897766),(1585,7969961813278951940243),(1587,140754200338601),(1588,8781650096413811916950),(1589,16711950551),(1590,16644825292),(1591,1044962120431952038),(1592,1157556511042060466),(1593,137454457438383),(1594,940942028867007175288410308644),(1595,1008890439305035872),(1596,139104932970718),(1598,1013428127752831126),(1599,140754267414721),(1600,549947818492364120038814718021839633088518),(1601,1153060609606852781),(1602,9150292209824074612868),(1603,8560113505701406646407),(1604,1121524411662123108),(1605,1121515609998917656),(1606,1116979029519540358),(1607,30830043577577798159613956),(1609,1747451633954234372),(1610,210469454010749894714980565017),(1611,1071983720276615337),(1612,6494015113553259995281),(1613,869283249036984348),(1614,7969754634501483577489),(1615,1657385142991986736),(1616,28412966877248818111520788),(1618,1008926177124515936),(1619,17614096576441723279861470218716069894),(1620,12101532540046865457220),(1621,1044931881915957381),(1622,140754468831411),(1623,85765463941141),(1624,71939646596761015184359593),(1625,864795044384989340),(1626,8560329705974398263431),(1627,119687567288493311217205314),(1628,9224444015624163000482),(1629,15089819494548301324294),(1630,11437373172956055117849),(1631,13208364209916567281715),(1632,1126036812013772990),(1633,12101532543345400348740),(1634,6235720159176139391109),(1635,12617996332616565317651),(1636,67103426665348848495566983),(1637,815249400095998013),(1638,15237506058024617959446),(1639,17614096554156082120668585983862038572),(1640,1711436585125765173),(1642,623979815102177205570130706585),(1643,999917878962077849),(1644,2251609940426824538008949281472556),(1645,267426484283635823224025423897),(1646,1441220604597878829),(1647,33551602631941034418470978),(1648,59485062437019034444379789088444694532),(1649,32040297616812779986280454),(1650,1477237858758156356),(1652,17614096554156082120668585983660638252),(1653,119989097627488584571437060),(1654,119687567144360528807575596),(1655,144295842289554138325247390485273943400492),(1656,13208337187768711503919),(1657,13691822217),(1658,119989023840511190087385094),(1659,123315045764138898188501058),(1661,2535563669437339004807910449528836),(1662,20771337584984556978544290535389151236),(1663,2150175604651971303139510736576516),(1664,846853755896435892686703214612),(1665,13577290084189959888913),(1666,2150158273491163044394182490865668),(1667,1153036417263714448),(1668,55315034747939072851026068),(1669,1711436585125814331),(1670,262472607915924082622751358980),(1671,8560329705973257527431),(1673,227056332455986),(1674,1139536056761974838),(1675,1153058958460068023),(1676,76167972019532010070442038),(1677,1139537714419056815),(1679,32040076422541273087926338),(1680,122105418783589787358388268),(1681,119860593524904),(1683,9335174020763913560216),(1686,869299744128016546),(1687,9445602259984517972128),(1689,869299743322611874),(1690,9335065917327406284953),(1691,9445602263832808669344),(1692,824253301151514774),(1693,1035913684591624277),(1694,140752388022425),(1695,59485103004315634016718714480590684226),(1696,477902285560816616055990624411),(1697,7674633752568625463432),(1698,42040263495061917167090103663262236805),(1699,77380587377136207488368800),(1700,77378373722800370482413725),(1701,105015844110498),(1702,6715425574331791884309),(1703,1387176309222187044),(1704,1040457421158785193),(1705,435612606965043340591911241923478046261254),(1706,14905446628856040955950),(1707,8264952076524132671509),(1709,1540278906819895303),(1710,12148039828),(1711,13134550211474074664996),(1714,8818579617206003564694),(1715,8412526029114077519893),(1716,140752388079727),(1717,88520954478620),(1718,88520953921552),(1719,74960153045098046056751125),(1721,20771337592410081520240230993746051116),(1722,13134644787616005259300),(1725,12282380311),(1726,4612163452220396388418),(1727,6494042131851214160008),(1728,1153060604506030237),(1729,1139534412461129885),(1730,75566054936067596317098134),(1732,1139534415682527394),(1733,8264848494286016135264),(1734,76470978287234057325674641),(1735,1139516819939541145),(1736,1013416030373167261),(1737,1607841698129043538),(1738,123706333429814),(1739,1031427681043259561),(1740,56826646987983072070411830951483555858),(1741,25691666153874806527926278),(1743,1139548158437064877),(1744,11363649248705133297709),(1746,3136189716049103593478),(1747,1324114369768120326),(1748,9335092956520913322141),(1749,8301904128514305892512),(1750,93702598165064096694820870),(1752,981897979001675909),(1753,1878056575655624724),(1754,9335065917328345866402),(1755,58035376132518366397120576),(1756,1477237857550123076),(1757,8191075030989351846035),(1760,69521536486925995707514944),(1761,46246947236024010383204373),(1762,549700692219197857197966205078),(1763,309517049491862665984561168388),(1764,309517049491862665986910101510),(1765,56494725384528362084999568864028565510),(1766,7121294490099581730973),(1768,136351724003460),(1770,3800484190580791099414),(1772,75264155684703894810968198),(1778,9187491944945446731924),(1779,136904567431337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f52290ca99072d 0x27944a946c389da 0x11e44288a2d0a66 0x1bcc6f3887310a6) (w 0xbc4389871511ee 0x21cc5c887b301f2 0x210c23c864d026a 0x6c42b82f50162)) (q (w 0x1e4e65487fa8edf 0x190409a88f110a5 0x2c44218847145a 0x1dbc427885705ea) (w 0x269a058c01b10a2 0xbd442b80b10b0e 0x123437d401b8036 0x122c00e8b2e8163))) (q (q (w 0x172e2e5863e85eb 0x1bee6ad83e51545 0x4c23b7caa305e1 0xf644eb47b39696) (w 0x210e3798404905f 0x275c2f48537121d 0x2146323847108de 0x3522439c4b50bf9)) (q (w 0x171c40648f1838e 0xb5e07182d6923b 0xbb24a9c4b91725 0x1c54366874d197e) (w 0x16f44afcc150e32 0x25e66018c7906c2 0x1594389895b0f2d 0x14cc1e58479182a)))) (q (q (q (w 0x122c16485448f2f 0xb264ad88f70bce 0x30942a2c1e51335 0x1384304840d0cba) (w 0x30467d49bb89a2 0x1254245843907ca 0x1e0c48087090ec2 0x2acc0f2877b0f02)) (q (w 0x168427083cb0e82 0x10e467e474188f2 0x23dc480875d092a 0x150406080d30e7a) (w 0x13843a085db124e 0x1d062d084790796 0x6c44f89cb864e 0x23d421c8d7c93cb))) (q (q (w 0x1afc4808761092a 0x2ffa4f5c2cf0d72 0x1ee424587a70172 0x1c2423c81c10796) (w 0x1c263c187610f02 0xb3c43682ad1af5 0x1c243e580cd01f2 0x3bc1938787147a)) (q (w 0x1d741ab813c8e13 0x150449388f70172 0x168423c81c10796 0x141c0d78d8486af) (w 0x1f2c07c886d0706 0x2dec30185db06ae 0x1fac4f280ef0e12 0xd5e2d0801b09ca))))) (q (q (q (q (w 0x125447a843917b9 0x292a384c9010ec2 0x1d1422e83df143a 0x11e41e585411376) (w 0x1c243c147818b42 0x27aa384c4790ef6 0x11e43848b7b0bbe 0x134427080cd064e)) (q (w 0x170c2e947098036 0x1dfc5ba8295081a 0x28f43b081e503c6 0x3dc3c387830cd2) (w 0x23a41ab88d48cd3 0x279602f812e8eff 0x3fa4f5cb090915 0x2dd420640ff820e))) (q (q (w 0x1dfe323877e945b 0x37945cf81030e4d 0x1f9425a81c117a6 0xb1c05c80d11ace) (w 0x3e43788cbc945f 0x2084576816694bf 0x85c14789dc9547 0x6d462f818f05fa)) (q (w 0x27761c185070212 0x173c6e5803f14f9 0x1224200840308ba 0x24344ad83e316f6) (w 0x305438a86f30e26 0x2e741b74aab88f2 0x17c2f182b31577 0x165c3a6812f059e)))) (q (q (q (w 0x1c4c38a8695147a 0x11e446e8c150e32 0x282a2cbc0cd113e 0x325c02b8abd8b8e) (w 0x123407785971832 0x63c147863e958f 0xe0c28381af15bf 0x165e2cb8d7b0bda)) (q (w 0x85c64b862f0601 0x13443f58ac70b2e 0x1dfc4ee87cb09ca 0x165e00d88e9064e) (w 0x27760f78b010469 0x5040b3851f15d9 0x372a0b3c1af1042 0x8244ad874d173a))) (q (q (w 0x298c38987150bb6 0x11e41f18c151556 0xf7c682451f855e 0x160c11b820514c6) (w 0x1344244851f11ba 0xabc44f847909c2 0x2aea563c01b0182 0x176c30282090e9a)) (q (w 0x2aac28f8a630e2a 0xabc23c83e3182a 0xf7c5ee451f8182 0x1ae4480849511ea) (w 0x11e416784e109a2 0x1cc0fa8ac69557 0x33406987cb0982 0xabc193889f1556)))))) (q (q (q (q (q (w 0x1f2a55dc0ef0036 0x59e05c80cd02ce 0x110c33b8c4900cd 0xdbc32d8a0f18aa) (w 0x268c24583cd194e 0x2b1e48086f30ec2 0x1b0407c80fd01f6 0x138426886b90d7e)) (q (w 0x2aec0b382cf1556 0x13943f5851708f2 0x6c44f8327055e 0x13cc32e872282cf) (w 0x125447a8d5b07be 0x332455e4ae988f2 0x8141b0856f0ae2 0x1c6436682ef05da))) (q (q (w 0x994574815102a6 0x14dc2c1848d09a2 0x2e406080d311ba 0x1fac4108aab0a3e) (w 0x227c19382af09ca 0xa5c21d4abd8036 0x24043b28749141e 0x1bdc3768a1d147a)) (q (w 0x103422e83df0802 0x6c1578c250912 0x1afc56386c095d3 0x134457482cf0d72) (w 0xabc193847909c2 0x59c4364ac78036 0x1a4c4d18d0082cf 0x2bb635c86c11202)))) (q (q (q (w 0x165c0b34af191fa 0x37620b3c77f11d2 0x12d455c4597842e 0x2bc607c8af08eff) (w 0x191c0b34b01819a 0x59c1c3865482cf 0x2c7e4e588c2960b 0x6c0b380ef09ae)) (q (w 0x186a591c12303aa 0x24342f382cd0a7a 0x11ac2ce453d932a 0x327429983e30f3e) (w 0x2ca62c285f7118a 0x314c180862f1225 0x268c6e54b2d842e 0x167401e874508ba))) (q (q (w 0x14cc1f18a9f0a82 0xf2c5948b2d118a 0x48c0ea801b08f2 0x13943f187410b42) (w 0x75400d83271186 0x292a3a0c4d70246 0x14f422e83df0dde 0x1e041e585db1376)) (q (w 0x3f4157832708f2 0x230c58f80fb0a7b 0x1e060ea801b10ca 0x2c8c3a084d70246) (w 0x2f2a3a0cb0502ce 0x1c243348ab30bb6 0x138444784790b42 0x6c0b3832709a2))))) (q (q (q (q (w 0x1c2621f8d7c8cd3 0x355c46186690f81 0x1d0400d8167058e 0x1614596466989ae) (w 0x12540228d9a8e83 0x256c48089ad0916 0xf8c52586ef0dda 0x14cc23c83cb08ce)) (q (w 0x4243a0804591be 0x59c466801b05c6 0x2c14091866911ae 0xf7c0d289d09377) (w 0x1fec23487a900ba 0x2e46128c01027a 0x298a234c8a30036 0x2c7e1f286fb007e))) (q (q (w 0x32dc654890311e9 0x34c612865d0ff6 0x333a591c4d50182 0x1bcc1768ca906c6) (w 0x1c3c38581e30d9a 0x132c591848b1336 0xabc1e58b1f09aa 0x6c4518b2388f2)) (q (w 0x21bc46b8b2981de 0x34c2618468965b 0x11a626a88a30036 0x1e4e37986650f25) (w 0x122c4cd870b03ca 0x3ec07e81a908d2 0x13643f688a31646 0xf2c23c801b10de)))) (q (q (q (w 0x23344dd8b2d165f 0x26ee33488d702ce 0x4b4346895b13d5 0x6c23c80cd01de) (w 0x23344dd87cd0346 0x27a24f5c1670cd2 0x11e41e5846707c6 0x1d04596c8df13d3)) (q (w 0x33446b8b0513d6 0x23344dd87cd0036 0x26024f5c1670cd2 0xd8c1b289950d9e) (w 0x242c3468423087e 0x226c32c89191942 0x228c4f5886f01f2 0x6c06684cb11ae))) (q (q (w 0x23344dd87cd0346 0x12e232cc1670cd2 0x161c2ff848d0212 0x1b3e02e8dc28cd3) (w 0x3312481c9030801 0x1cc4e249bb8352 0x153c2a683bb085e 0x25645cc85f10582)) (q (w 0x161c4da8d3903de 0x59c58286590cd2 0x17fc24684b905c6 0x59c58286590b0e) (w 0xa1412e823a8cd3 0x1dc429b81f50a9a 0x147c0838101118a 0x161c2ff81391556))))))) (q (q (q (q (q (q (w 0x14ec07782af064e 0x2bb416742858036 0x3bc1428d570f82 0xc9c32c8b05058e) (w 0x59c43282af108e 0x2b1a142c01b0cd2 0x101437689011ab6 0x2943cf805d08d6)) (q (w 0x362c3b88c01027a 0x35ac662812308f2 0x2b1a4f5c4e50fc6 0x370c5558b3781f6) (w 0x48c157803b00da 0x2b1a5a1c01b064e 0x1dc44f580a507ca 0x48c6b58cc51686))) (q (q (w 0x29627287e30a76 0x1f0416780f915d9 0xabc14280a51aae 0x19640b382c710ca) (w 0x19a4423801b064e 0xa1613e8222814b 0x275a4f5c23b046e 0x41c0808b410822)) (q (w 0x75e29b81d703ea 0x2cc0a9814f13a9 0x18a431781a90316 0xbba4eacbb30c5a) (w 0x135c0524b43840a 0x8dc0fa80fe814b 0x3bc1f18a63040a 0x3fc0eb88de81ff)))) (q (q (q (w 0x161c23c85ff0272 0x1bea07fc2af104a 0x122409e846900ba 0x1fb40d480b90182) (w 0x75e23c801b09b2 0xc8c1c5845f1301 0x28f417682cf06c6 0x298c38c82070d9a)) (q (w 0x117e1f182af182a 0x11a648086f30155 0xbaa37dc6b90d7e 0x2ac4c086f70d9a) (w 0x73a055c47911da 0x256c175848b079a 0x2ac38c87130d9a 0xb3c16883230636))) (q (q (w 0x11e426a84cb03ae 0x119c37d801b055e 0x11a438540ab9146 0x12344ea41cf8e0a) (w 0x3fc26c87ed058e 0x19a44378b050cb2 0x29400d8167119a 0x75c05588de83af)) (q (w 0x19a443780ff0a76 0x19640528167119a 0xf6a055c01b160a 0x242c345836309aa) (w 0x3e444d89190996 0x2ac3e680cd0346 0x228c334886f055e 0x196429d80a5119a))))) (q (q (q (q (w 0x2960b3801b08f2 0x2ae465864b1105 0x2ac323864910f1 0x13444c040ab814a) (w 0x9417a40ff89c2 0x9633e869f03d2 0x23a20b3c27506cd 0x22120ebc0ab09ae)) (q (w 0x2ac05282f589ae 0x1502052c1d70c92 0x14cc1e587970c2e 0x11e460a871311ee) (w 0x75e2838d3c8157 0xd9e3e588cb014a 0x23a41ab8abb11a9 0xd9c43688831196))) (q (q (w 0x11a61be8a2887b7 0x3ec32cc0fd158d 0x7041ab88d5157a 0x141c3e584e50fd6) (w 0xd9c43688cb113e 0xd5e1ed88e91106 0xd9e69c82411709 0xd5e47484d706ad)) (q (w 0x67c03282990f91 0x1e3c23887a707b7 0x14bc294831309f6 0x19a60d781230976) (w 0x1faa3e4c38310d9 0x123446584e50cd2 0x3344748327014a 0x135c00d888306ae)))) (q (q (q (w 0xa84583435791d2 0x34dc57d89870a0e 0x208416381cb066e 0x6c05283570f96) (w 0x14a2334c8e90e0e 0x12ec4eac5070376 0x48c1ab80a5091a 0x13e43c743578cd2)) (q (w 0x23a41ab87068cd3 0x1c1e084886c86af 0x21f22cbc1190b2d 0xc9c5784a29826a) (w 0xbc438488f49577 0x2f7a384c6b91202 0x16143004abd8796 0x1f140778ccc958f))) (q (q (w 0x2acc09a89590ef6 0x1f0c2f686030b7a 0xe0c0eb8a490c7a 0x6c1938c670a0e) (w 0x1eda578c0a506ae 0xd5c5788b059722 0x2d1e5c8835695e3 0x14f60ea853d1395)) (q (w 0x75406086590a3d 0x9a42a6451f8036 0x14dc1d48b0703de 0x141c0d7851f0f8a) (w 0x30429e87c30b0e 0x1ebc1ab80a50172 0x147e00d84e50f56 0xf2c5558d5b166d)))))) (q (q (q (q (q (w 0x2f7c16786b91202 0x2d1c3da82af0a3e 0x145c00d8479064e 0x1b3c54f451f83aa) (w 0x14cc077853d924e 0x281c2d083e30156 0x16142c3895d10fa 0x147c3db84b50c02)) (q (w 0x29400d847915e2 0x1f3228fc51706ae 0xd5c052851f10e6 0x249c2f18bde8a3f) (w 0x173232cc5a10796 0x17b456d8449026a 0x6bc524863d0a56 0x19643f283830a0e))) (q (q (w 0x319c066847909ca 0x147c19380a506ae 0x14cc51446cf8036 0x21ec50385a1124e) (w 0x29423c8c670d9e 0x6c28f80cd06ae 0x33423c86588d9f 0x272e2838c2a8cb3)) (q (w 0x196600d83270cb1 0xa2c01a815302d5 0x214423883d90062 0x6bc29583db0f2a) (w 0x161c27287d70a0e 0xd5c0528b0110ce 0x196400d8327019a 0xbbc55f82f0806b)))) (q (q (q (w 0x14c42c286cd1202 0x249c43e870f0e0a 0x11e41e580ab14d2 0x14ec07c82af019a) (w 0x3e423c87088cb3 0xd5c2d086588e13 0x1b3c28f803510b6 0x9d401246598036)) (q (w 0xcbc4bd8cbd05de 0x2c0457686f10642 0x216c15780f90cb2 0x33423c86cf006a) (w 0x249a012c01b0a3e 0x14cc1f18a57139e 0x26b4379813511be 0x2c2424587050e16))) (q (q (w 0xd623c8c6711ae 0x6c28f80cd004a 0xd9a012c357014a 0x6c05580ef136a) (w 0xf2c4c889a905c6 0x16641ab80a5026a 0x94052835718ce 0x166625c85fc8a3f)) (q (w 0x2941ab8659891a 0x9428f86cf8246 0x135c29d87808a3f 0x214663388c28f03) (w 0x2941ab878109ae 0x219438488fc8f03 0x6c193878109ae 0x147e28f8847004a))))) (q (q (q (q (w 0x147c01284d710f1 0x59e19781668a3f 0x319c09a804511ad 0x94466801b05c6) (w 0x11628f80a506ae 0x944668b29165d 0x11443787cd110a 0x319c46b40458a3e)) (q (w 0xd5c05280450e13 0x4d459640458a3e 0x23341ab80a50f03 0x114066851f004a) (w 0x29428f87090036 0x3734510402586ae 0xcdc69d404597f2 0x23143e288170396))) (q (q (w 0x1160d98044866f 0x2b8a19bc135066d 0x2fec0a280b900ba 0x289228fc4b50396) (w 0x11e42d089271b22 0x147c3d783cb0a66 0xf8c1e582c708f2 0x147e19b80ab01de)) (q (w 0x1f042d083cb0a79 0xf8c05580ef0a3e 0x6c19b853308f2 0x135c1ab8025014a) (w 0x147e3538cb6866f 0x14f60ec81db0465 0x205c2728d910fcd 0xd5c2c28025118a)))) (q (q (q (w 0x81457f8a0c8e13 0x291c49382f101de 0x14ec29983e30156 0x122c38289ad1202) (w 0x2ae06684790796 0x17ea101ccab0405 0x9405280ab0e12 0x2ae00d833706ae)) (q (w 0xcdc05585170d9d 0x230c5c887c28157 0x29419bc5fb0b0e 0x1b3e26b80ab06ae) (w 0x230c4098d9111e5 0xd5c01280a518ce 0x145c4a940ab8156 0x123436781230156))) (q (q (w 0x2f7a055c357004a 0xdd418c80d1055e 0x36445848d370fda 0xb1c23c8de70396) (w 0x1e021bac825070e 0x209402287ed01a2 0xd21bac375119a 0x235c1ba87cd019a)) (q (w 0x2941ab802518ce 0x232a012c01b0156 0x29601280358c86 0x2a2a055c1a516b9) (w 0x1b4642435793ce 0x2f4c2608145189e 0xdd626c87eb0352 0xdd201fc03f0809)))))))) (q (q (q (q (q (q (q (w 0x123432188cb096e 0xe5a1bac7cb004a 0xbb448286d70a36 0xd8c67746cf855e) (w 0xabc4ca8da10d9e 0x18fc2d18ae68d9f 0xbb41b0836306ca 0x13bc36786c70eba)) (q (w 0x182c44f84ed09e2 0x168e00d82af004a 0x1b3e0d28299072d 0x1e9a384c6710721) (w 0x2ae02e80750156 0x11e440a80fd1645 0x73c64047818796 0x123c35285a3052a))) (q (q (w 0x356c525865b0cc6 0x28f448086f31b42 0x1c3c382870b0d9a 0x227c23c84f10f02) (w 0x34c0608467055e 0x3bc59147818036 0x2e43c080ab027e 0x13643f581a9113e)) (q (w 0xbb2055c3cb0036 0xabc24785a30712 0x3ec68645a38036 0x292c2d188f5102b) (w 0x24043798d5b1952 0x1c1438581e50d9a 0x122c5ef899b0e1e 0x227c23c83cb0156)))) (q (q (q (w 0x2ae233801b055e 0x1c5453186f3007d 0x83201fcd5b07ca 0xbb417786a506ca) (w 0x73c18d86cd0772 0x122c5ef870f0e0a 0xabc01f80250c2a 0xfda0e7c4790036)) (q (w 0x1b2c2cf876113f6 0x160c6d6854b0d92 0x237435387590a6e 0xdbc22f8cb70df2) (w 0xfc0e783c3078a 0x6c157889f08f2 0x13bc27888d508ce 0x13542658ae8839f))) (q (q (w 0x1cac176851d0716 0xfc38c89010d9a 0x119c157847911ea 0x14721dcc01b0182) (w 0x1cac17682cf0716 0x1c6448086cd147a 0x15121e2c2af11ea 0x309433283f787a6)) (q (w 0x1b3467782ec88bf 0x2f7c38783230636 0x9322a2c2af0916 0x23d22d1c2a3053a) (w 0x253c36747598fba 0xe62367c46d034a 0x18544a847dd834a 0x118c0318a2c929f))))) (q (q (q (q (w 0x1c2c37984010806 0x3cc23c836f0916 0xc6c0a5436f891e 0x19941598661059e) (w 0x256c34c848b07a6 0x56c34687fb132a 0x33444f8845025a 0x1354261414b8346)) (q (w 0xace3878a3d1012 0x11e424583d319fd 0xbfc10b88dc8987 0xacc4d682ad126a) (w 0x18fc2de84c30e0a 0x3cc247886d0706 0x11e40a580ef01f2 0x6c27680cd113e))) (q (q (w 0x253c1ba84ef09e2 0x52e01280a50c16 0x3dc0968db30d19 0x6c06684790296) (w 0x2944a783750346 0x73c436414b804a 0x1d843a985bd14fe 0x4b434884d50a32)) (q (w 0x13b4066889f0c2a 0x68c27784f10036 0x294305894f06ea 0xdba0a5c14b004a) (w 0x13c4277814b01ee 0xdd4066889f014a 0x36cc389414b8036 0x29aa0e7c47911ea)))) (q (q (q (w 0xa844bb8d410832 0xdc40d683a71342 0x3340d1885e8567 0xdc630a895106df) (w 0x10664ad872d1409 0x2dd42488b0b1289 0x36621fcc01f07f2 0xfe4099868b1202)) (q (w 0x122c079889f08f2 0x3340d184cb0832 0x10661b883f988f2 0x1064441834b0565) (w 0xdc407780f910da 0x52c05284d90fd6 0x2084012801b06ea 0x13b40848aa2814b))) (q (q (w 0x1024394414b8382 0x9430a801b08f2 0x11e46d488dd1272 0x13b4410889f004a) (w 0x309438f87eb1196 0x52c43682af007e 0x1fac0e0852b08b2 0x6c23c80b901a2)) (q (w 0x13b43e580a5113e 0x75c465403f9196 0x2b0a0a5c0a50f96 0x1c3c36682ed06c2) (w 0xabc23c83cb0916 0x1fac1928abc83af 0x52c0eb886c8567 0x294012801b007e)))))) (q (q (q (q (q (w 0x34d4441403f89da 0x1fac0e086448297 0x75e077882101a2 0x122c38586f318b1) (w 0x75c0da83cb1196 0x11e4465803f091e 0x1f2c05280250036 0x1e04436403f89da)) (q (w 0x13b405280251666 0x8241f48a6286e3 0x11e41e5854486eb 0x13bc2788371113e) (w 0x2940128b3310da 0x220a1b8c01b09da 0x10263e588211b1e 0x3ec22f889f0ff5))) (q (q (w 0x21b4204837101fa 0x13b401f84f11666 0x227c012801b08f2 0x78c676403f814a) (w 0x2c7c2b287590cba 0x21b413688dd055e 0xf2c6c48d831b52 0xfc410889f08f2)) (q (w 0x1fac01280d30182 0x141c465801b01a2 0x52c01f81cf1196 0x232c3e58821004a) (w 0x3bc410864486e3 0x75c00d44098382 0xdc446587cb004a 0x106647188ca83af)))) (q (q (q (w 0x1024159445f804a 0x11e422f886d055e 0x232c3e580250036 0x232c0a581d706e2) (w 0x75e3e58821004a 0x6c06881a90fd5 0x20120e7c1cf1ade 0x237431c85c913e6)) (q (w 0x304069866306ea 0x208444f84790172 0x14fa159c2af0c16 0xb3c168848b0612) (w 0x368435a86b70566 0xd9451e895b0352 0x1c64389836106c6 0x136447a87590fd6))) (q (q (w 0x11e40e7886d055e 0x29401286150036 0xd2c5fc41cf8a76 0x208426c87eb037e) (w 0x29401281cf1106 0xfe0eb803f0f96 0x29b20e7c3631a41 0x21b2159c5c9070a)) (q (w 0xb46052882106ce 0x145c24684b70155 0x2fe2055c0ef05a2 0x220c168c1b31a8e) (w 0x940eb803f0156 0xfe3e580a51042 0x35142d783851a0d 0x384295861f1b06))))) (q (q (q (q (w 0x1252055c0730c16 0x2f9435c890109c6 0x130405581d78fd6 0x232c410889f08f2) (w 0x6d438382af09da 0x3172184c8cb11aa 0x182c69c8ac30482 0x29443684ed1042)) (q (w 0x360c0eb4371804a 0xdc415781b517c2 0x227c00d84790612 0xfc3e580a51042) (w 0x75e27688cb004a 0x6d42e2860b1905 0x208427681d701de 0xfc46a87cb014a))) (q (q (w 0x21b20ebc8cb004a 0x2ac3f543098832 0x2f940da85070982 0x3bc47a8719147a) (w 0x2f7a055c2af1042 0x99c2e243718786 0x182c283896f0c3e 0x75c18480ab036a)) (q (w 0x1f2c05288210036 0x232c012803f11aa 0x208401288cb0296 0x2ea44f940ab8f96) (w 0x52e30588210c46 0xd9a0ebc5b112cd 0x16bc63642678212 0x52e305814b0c3e)))) (q (q (q (w 0x29401284d90fd6 0xfe055803f11aa 0x123427684bb1855 0xc2622f886c8157) (w 0xdba1b3c4ed1665 0x21b4184836707f2 0x6c01f80a5004a 0xdbe21f84268613)) (q (w 0x2ae46581230155 0xe2c38c8a3d11f9 0x33465088f50eb2 0x226a1c5c0f9055e) (w 0xabc0cb8be50d76 0x1fac055838a87f3 0xc8c47e40ab87f2 0xd8c1b289950d6e))) (q (q (w 0x13c4485868d0ff6 0x2ac204c1a317b2 0x227c18480f90716 0x6c01f80cd014a) (w 0x20846da80248613 0x208a20cc3091106 0x6ec2768123091a 0x95411f44279196)) (q (w 0x25ec13a815f060e 0x1b3451e82ef11fa 0x328447a87590e32 0x21b415780f9084e) (w 0x9430a88cb0832 0x6c01f80cd014a 0x21120afc3091106 0x8fe41088a5035a))))))) (q (q (q (q (q (q (w 0x5d6452860b02e9 0x6841b0859b0759 0x188465087590326 0x3e426c87eb0696) (w 0x57c11f886d055e 0xfc06683091106 0xfe012801b014a 0x3132052c0250c82)) (q (w 0x41c39c415f8972 0x1d6c2e8423f8202 0x1c2c00e8792860f 0x11e4245899b06ae) (w 0x119c1e280fb01fa 0xf165c788c486af 0xf1220cc4b50a59 0x4d43e243c5826a))) (q (q (w 0xe3c2ec43c5878a 0x109e0528134871f 0x2cfa22fc13510d1 0x1e5c389860311ee) (w 0x14cc1e58479182a 0xb243018b3e8987 0x170410542c991ee 0xb243a58a47126a)) (q (w 0x11e41e585330986 0x230a105c0d307c6 0x2192271cc67145e 0x82c2718d4d171e) (w 0x138e16383c503aa 0x1d2c52585cf1269 0x14cc49382c90dde 0x138c19b853f8796)))) (q (q (q (w 0xcde23c83c507c6 0x138e09a88e31189 0x15965618d1b18b9 0x1fe443288690c16) (w 0x170627684e30b37 0x198c3a586a91401 0x79416480f301ee 0x267c1e585330986)) (q (w 0x130e1f180cd08f2 0x14fc2e7cc671a29 0x33423c85c107c6 0x9401f80a5066e) (w 0x141c2cd45c18036 0x173a271c4e310ca 0x1c4c4ad86e30986 0x170427183e30922))) (q (q (w 0xfc00d8479066e 0x99a19bc0a5004a 0x117c09a87c5102e 0x138e091859888bf) (w 0x117e28b848d08be 0x166e633881304cd 0x12e42cd820b13d1 0x117c28b848d0bfa)) (q (w 0x219c105853e8b37 0x11e40ea859b18ce 0x145c271845f07c6 0xfc00d848d066e) (w 0x360a105c0a5004a 0x2fc46ab8a250f5e 0x16f463c43379aae 0x1d2c5078a5709da))))) (q (q (q (q (w 0x14cc1e582c90e26 0x2142164c3e308f2 0xb2419b845f9722 0xc941b84337858e) (w 0x16c40f787ab0aa6 0x141c5838d830b0e 0x1ebc3e087c317e2 0xf14164833708be)) (q (w 0x2ff219bc2af08f2 0x26ec3b5437193e6 0x10cc0b5817b029e 0x6a461c861f1006) (w 0x1f9c1b883851806 0x14ec3058135102e 0x1f1425c8ac682f7 0x5ec64489a686e3))) (q (q (w 0x2e40bdc51706e2 0xec40a8544878b 0xd5c3b584f109de 0xfdc1e580e101b6) (w 0x269c09a8c890fce 0x145c423817b06e2 0xcdc23c84d9078a 0xfc052820b05c6)) (q (w 0x5ee246801b004a 0xd5e63388131b01 0x135426580fd15d1 0x300c18c84ed0772) (w 0x3041ab838517fa 0x13643f282e3108e 0xcdc0bd82c918ce 0xfc00d80250416)))) (q (q (q (w 0x26241674357814a 0xabc23386fb06ae 0x82c19b82e3108e 0xfc0bd801b014a) (w 0x2e320bdc0250c16 0x102219bc0b3029e 0xe2c06682e3108e 0xdbc178435781f2)) (q (w 0x256c4fd848b097e 0xd8465e86c70d96 0xfe427683571586 0x211c0bd80cd0716) (w 0x6c23c820b05c6 0x9605280250c2a 0xb2440982d110f5 0x5ee00d80a518ce))) (q (q (w 0x5ec43e881705a1 0x1eda0bdc0a5026a 0x145c246817b12a6 0x379c16487c282f7) (w 0x5ec09a87c10f8a 0x203a105c01b014a 0x21e2164c2d1171e 0x2940bd82c9171e)) (q (w 0x161c534417b8416 0xc640f082370756 0x23f44bd820500ba 0x28f44ad82ef025e) (w 0x1c4c1b086cd0d2a 0x124c3ac81930e32 0xabc066847910be 0x34cc1d5420b81f2)))))) (q (q (q (q (q (w 0x2c2164c1ad1442 0x197a058c5170246 0x124c38c8623147a 0xce469b436f88f2) (w 0x11e44bc43398376 0x5ec10584ed01f2 0x34da105c01b014a 0x2c0418c83718376)) (q (w 0x82c43e88c5102e 0x4d400d817b0162 0x319c40940b1814a 0x166419c88010986) (w 0x5ec091801b0162 0x2572105c48d014a 0x82c43885fb0986 0x2940bd801b0162))) (q (q (w 0x18546e088688417 0x12340918599026a 0x2940bd80b10416 0x5ee07e83748163) (w 0x82e3d88b8f1069 0x1f4a1bac0b10f61 0xd2c41a838b89b2 0xdd40588b8f126e)) (q (w 0x18e42298ac286eb 0xdd441543b98c16 0xd1457543758162 0x87e3fb821e878b) (w 0xdd4091848d1a4d 0xa2418043758a2e 0x20d43058c7e87ef 0xdd605883750c9e)))) (q (q (q (w 0xe144ed81d7160d 0xdd441541d79586 0x9741b640b18162 0x6fc4db89670756) (w 0x13643f441bf8696 0x21fc327881b037e 0x193c24685990162 0x6fe28b80b110fe)) (q (w 0x2e5a144c2890b99 0x319c41d4375896a 0x11e4204cbcb11a2 0x33432785930b1e) (w 0x26121bac3750f8e 0x163c23c84090172 0x2152204c64f0b26 0x6fc463840906ea))) (q (q (w 0x21f2058c0b110fe 0x24f42fd41bf8afa 0x2c605885770c2a 0x20fa1bac0910499) (w 0x2c441087cb05a2 0x117e2bf88d48813 0x14dc5f181f30739 0x15dc2bf883f11aa)) (q (w 0x138e2e48b948987 0x102229fc5c90add 0x138a204c61512a2 0x138e57c834906da) (w 0xdbe31080f906dd 0x23722a2cc3710a9 0x130e26185998afa 0x16621b7c36f10d9))))) (q (q (q (q (w 0xfc1b7817509c6 0x20844708857107e 0x130c01f41758c16 0x25440ba8345107e) (w 0x1024058861511c2 0x93451c853e82eb 0x2c40ba888286df 0x5d6223824c8163)) (q (w 0xde01b82590a99 0x352a204c4c5090d 0x1734536444786fa 0x18541fc8d948987) (w 0x1316084814487f3 0x18942d8837b02e9 0x138e2d7861e82eb 0x27ca29fc1a31941))) (q (q (w 0x1224481459b8566 0x119c23c83e311d6 0x166e2cd86228b83 0x13643e9860b0fe2) (w 0x188615889808b9f 0xb3c13682970b7e 0xc644f985d90ba2 0x188c51e87610b3e)) (q (w 0x132c38c87150c3e 0x23ac2be85c109aa 0x20ec23c85cf1072 0x1f4c305882d0fe2) (w 0x9b6058846709b2 0x31e4601828d18b9 0x1fc4305826d09da 0x173e215880284db)))) (q (q (q (w 0xd52261c3b90985 0x2fc46c143558616 0xfe43e946458fe2 0xfe605888350c8a) (w 0x20d41fc8b8f0f61 0x173c30f426d84da 0x9342da862687f3 0xafc2b445cf93e6)) (q (w 0x35522b4c37b049a 0x19041364627852a 0x172440c426d904e 0x197e2df8cd88c8b) (w 0xe0c0848d6514fd 0x1a660d2896a8cc3 0x20fa371c0e114a9 0xee433446fb84da))) (q (q (w 0x32cc2d78c5d0c76 0x182c410896f0c3e 0x2d4263461f8c86 0xafc4fc8317016b) (w 0x131e4b082ce862f 0x2b62334c509187d 0x15fc61947078572 0x1ca63258c7e8e3f)) (q (w 0xa21cdc39b1791 0xed420540299aba 0x1d4e32589d48817 0x99232fc5910cbd) (w 0x6b46a042658352 0x1e060008dac8eb3 0x5921e2c6510789 0xd444c141658356))))))))) (q (q (q (q (q (q (q (q (w 0x1e5e2bd8a568f27 0x36ea06ac1ab01a9 0x194419c47f781b6 0x1a603481648673) (w 0x8020b2c9f302e9 0x9b43f889a70b02 0x1f4c5f9883482eb 0x2c407c871717b2)) (q (w 0xb5c1c5820a8403 0x1a542bf82010f62 0x11e41e588810e1e 0x269a100c6410c16) (w 0x80441b820b8b02 0x5d613681751052 0x190456e8383175d 0x8060ba826d0572))) (q (q (w 0x1a2c561890514dd 0x2c429f8bd909da 0xf4c3ff42d781f2 0x20dc59f83d1162e) (w 0x241448089ad06c2 0x1a2c56181d711ee 0x24642ac85570d1a 0xb5c5ec84ed09de)) (q (w 0x2c423c853f0346 0x3e43f8883b0c16 0xf4628381d685af 0x20d40cb8bf30fa5) (w 0x182c05882d71232 0xd441c542d78c82 0x1ec45c888351282 0x20e441483e305ae)))) (q (q (q (w 0x5d410088470c82 0x564126417584da 0x5960b285e90c1e 0x92100cb450049) (w 0x15dc10042d78afe 0x22043858743134e 0x80605884790796 0x319c2bb88d10049)) (q (w 0x2c41008641134e 0x194099417582ea 0x4d44294201833e 0xcde0a983368717) (w 0x136432281650fd5 0x15dc410857f11aa 0x238405883090b32 0x5960ba86fb1196))) (q (q (w 0x5921e9c57f0611 0xd4055416591c6 0x2c40ba88e106ae 0xd40b2886c806b) (w 0xd60ba88570f96 0x2c447083d30df5 0x1fcc2a540ab82ea 0x3840b643578b5e)) (q (w 0xd5c63684690982 0x56419b836f067e 0x182c0d488210a6e 0x2ac46a8599066f) (w 0x123446584d90fd6 0x1bec1848577006a 0x5d40b288e10162 0x190c0a5861e806b))))) (q (q (q (q (w 0xe1c01a80ab11aa 0x20fa01ac1750162 0xb1c470857f0036 0xdec56b8dc48157) (w 0x16c4f78cf28297 0x14dc0f9805b9aa2 0xd5e5a9855e82cb 0x15f446e853700b5)) (q (w 0x20fc18481f30aee 0xd447080ab11aa 0x4b201ac1750162 0x19cc345405b832e) (w 0x23540b288dc8157 0x5962bb857f0afa 0x1f4a0bac1530315 0x178c53140c7818e))) (q (q (w 0x28c2184c0f90fa2 0x98c170433d867a 0x35744ed824d12ce 0x75e32081d684c7) (w 0xcf413182b30b15 0x75c27685c084c7 0x15dc13185811072 0x2e432087f10bf6)) (q (w 0x32e20ebc6fb006a 0x172418185750946 0x14dc18b824d0436 0xe142e5426386f6) (w 0x75c41f42b38a2a 0x16042e38b7883af 0x75c41a43178a6e 0x31e06387b083af)))) (q (q (q (w 0x9b45c8860b17e6 0x75e41f81d7006a 0x92136c7c705ad 0xf2c2ce433d8afa) (w 0x2364468846707c6 0x942c78593118e 0x269c2bb85850b0e 0x17ea1e9c0b103ae)) (q (w 0x1d2a251c3d30c9a 0x23443cb83cb16aa 0x15dc012859111b2 0x193463381350946) (w 0x2c60eb80b107a6 0xf4e14b82950d6d 0xcfc19b82bf04c5 0x1fac3e5860b06de))) (q (q (w 0x123442b80d1019a 0x14dc0ac8821006a 0x15fc46a857d11ba 0x23840eb803f0aee) (w 0x75c01f81650162 0x348a01ac0b111c2 0xc340c6403f89f2 0x5400583c08163)) (q (w 0x246c09640d18022 0x20c20acc47f01e6 0x1cc428e4165806a 0xe4c313839683af) (w 0x5f4145809c84c7 0x23c0c7417d82a6 0x9442ec408f8a0a 0x57c459425784ae)))))) (q (q (q (q (q (w 0x9320afc035091a 0x57c0b2427f84fe 0x596421869082bf 0xcde100806508d6) (w 0xd40af88e310c1 0x22cc327813482bf 0x1e40d7817c867f 0xc7419486b482fb)) (q (w 0x11f438f86fc863b 0x1592194c4931112 0x128e30586430a0e 0x22a2282c035100e) (w 0x14fe01a80f917b2 0xe622abc8d317f9 0x156619182d304a2 0x265445982af0aad))) (q (q (w 0x141401a853f0d1a 0xcfc01a887502be 0x20c401a884b006a 0xd43de415f806a) (w 0xf1c682415f82be 0x124219fc407080a 0x23ea1dac3b5076e 0x1cd21dbc05f07ca)) (q (w 0x5b40b98079029e 0xede07b83b682db 0x14162c287410bf5 0x93229fc19f1839) (w 0xd445945578b6a 0x15966ec87f08abf 0x190430588070b35 0x57c06280350fbe)))) (q (q (q (w 0x15fc2e8415f8abe 0xd40af884a8aeb 0x35a2e0c7cb0b37 0x178e0ea86570d02) (w 0x3632307c47f198d 0x11fc249461f8356 0x1ec2053c5e3014e 0x166c2e08641026a)) (q (w 0x4b435d8bd08b37 0xbf41028c608b83 0x594099462785f6 0x1a064f6840482cb) (w 0xc94062893b17b1 0x17841ab46fb855e 0x15c21abca6305de 0x17941ab47319686))) (q (q (w 0x3e42e043098612 0x1d062de855a86af 0x35a2184c0f90611 0x32f23e8c68906c2) (w 0x182c401435f86be 0x1fe62be88388fe7 0x3052281c5031239 0x13b45db47ff8bca)) (q (w 0x14c0c748058b7a 0x61e1868186902b 0x66e3d5819b0f15 0xbea186c60f0bc5) (w 0xa5c0e74819843a 0x24d2411c3990726 0x932421c5bf07ce 0x167c2d885d1174a))))) (q (q (q (q (w 0x2c2a428c60b18e6 0x178a429c51d099e 0xf7c19445e38046 0x76c64c87748653) (w 0x4c004800f03b2 0x226e07d8cea90bf 0x22962c785910ba1 0xf5218ec31d1045)) (q (w 0x234e2028401003e 0x19dc32d847f0dfd 0x123c39846ff80ce 0x7c37f448f87ba) (w 0xf8c5608401080a 0x3e45eb46ff83aa 0x32405e866491f7 0x166e2cd87c49207))) (q (q (w 0x246e21584290a95 0x6e43c8491d88e6 0x24d60318b4c924f 0x24de07b83e9092d) (w 0x65c02d80c30639 0xf8c40e8ce0863b 0x1a2417485609273 0x18c201493b935a)) (q (w 0x2f74390865b0792 0x11f42c8844309e6 0xbc44238689092e 0x26b417180f91582) (w 0xf26480881d07c6 0x1aa432d80c314e1 0x226c44440c38d4a 0xca619484969283)))) (q (q (q (w 0x24e24a2c46b152d 0x1cac4a7c901135a 0x274428e805f00c6 0x13b40eb495d87c6) (w 0xc6c16649618b7a 0x323c35281e50cfe 0xbb407e8da1041a 0x1b3451e89f1162e)) (q (w 0x113c2e6420d855e 0x229623388a492cf 0x244c180862f0bf5 0x25ae2578c0e9227) (w 0x25be3c187611149 0xf2c440899d1671 0x26265778bfc930b 0x21fa4c8c47b0915))) (q (q (w 0x2d124cfc85516f6 0x11dc25649a18796 0x26d6066812c9353 0x24cc4548c2114f1) (w 0x42426281a90fbe 0xbfc11585fe898b 0x1cc03687350582 0x197a262c109098a)) (q (w 0x1d345e7879703c6 0x1254389871511ee 0x186c30385dd0c0a 0x1cf42d583e30b42) (w 0x8bc2ff49b78ef6 0x1a4c4d1839e939f 0x27562838bbc873f 0x11d24f3c64316d1))))))) (q (q (q (q (q (q (w 0x6e42928413082e 0x2a642ea49e98a52 0x26664cc888093db 0x28160ee81df0be9) (w 0x213202cc0590605 0x1e6a506c84b006a 0x23dc59c4a2980ca 0x28be1e58b38945b)) (q (w 0x20ca52ac6ef11ee 0x201a52bc831006a 0x22fa534c80b006a 0x441fa4a6b806a) (w 0x2df441f4a6f888a 0x13f45fa4a718ca2 0x194412382d094f3 0x13dc4f44a9794e2))) (q (q (w 0x2b444108af889ef 0x72c3288b7d0962 0x27a420e82d093d3 0x29c432884f7152e) (w 0x111466b441d8962 0x72c20e84fd0a5a 0x330a20ec6510962 0xfb42b644f78afa)) (q (w 0x16843a443ed8b8e 0xfa418444fd8b52 0x13fc62b43e98412 0x194625f893e8a5b) (w 0x2824f4c60b0c49 0x16042b64a71839a 0x364c517456d8a6e 0xc340534a9788f2)))) (q (q (q (w 0xc36266840c814f 0x2a661de83bf0949 0x2a7e38484590a49 0x17ac2fc85630949) (w 0x2a7c1b0863b0c7a 0x12bc2d084ff0c8e 0x2a7e26b87348ac7 0x2a8e431803510c1)) (q (w 0x16b635b87550b59 0xb6a232c465161d 0xb1c18c832d131e 0x1d562c28830865b) (w 0x17fa555c5810a9d 0x29140b947558eaa 0x13162628830957b 0x1cd445a89bb1525))) (q (q (w 0x20c413382150c82 0x22a44038b030582 0x99e4ab84c5096a 0x99a262c3e3150d) (w 0x14cc4db42678212 0xc9c34489b78af6 0x238c31e88b50b7a 0x191c44383830a0e)) (q (w 0x115a471c3e30af6 0x16f41028227169e 0x292431e82fb0c06 0x22d415c83830a0e) (w 0x212c2fd89890b16 0x191c455880711c6 0xde451a48e38aaa 0x17ec562858b044e))))) (q (q (q (q (w 0x3144a243798572 0x1f7c0c9879b1452 0x8ac4788dab14e2 0x17ec1108c430452) (w 0x18f4120828f0b9a 0x189c02a84ed177e 0x1ef44038ac505fa 0x15ec2aa864704ce)) (q (w 0x18e202ac37307c6 0x1542f68bc3100a 0x21d41b983791096 0x1554323880711c6) (w 0xf8c455857b0a66 0x1a24589849680ab 0x191c31842219202 0xe0c0e98a488453))) (q (q (w 0x156323805501de 0x8ae0e38a450755 0x22b41bcc1351061 0x22b202ac64700aa) (w 0x99c24684b90eaa 0x17c4d681fe8eab 0x14cc1938681136e 0x2e220ffc3e30af6)) (q (w 0x28d43a585dd0632 0x8141138a471baa 0x212c15c82fb0bfe 0x1a9c1c18b7503fe) (w 0x13c42778cb7081a 0x20c44ae83cf078e 0x68c2d084670b3a 0x221c32089c3116a)))) (q (q (q (w 0x99c3de82e3115e 0x7fe1f1857b0a66 0x1d540ff82670cb1 0x99c02a88a90972) (w 0x2aa202ac48d1156 0x71c1a183ab0736 0x89e2c28c4483ff 0xd7a1cdc02d1389)) (q (w 0x24b460a435f855e 0x1a3434589951202 0x15c232cc0c500b6 0x202a3aac1db03be) (w 0x2e1c5344805806a 0x7741218cd491c7 0xaaa125c24b03b2 0x90c11989eb00ea))) (q (q (w 0x91c0ed81d9001e 0x203c37087dc8557 0xa6462485630ece 0x1f762bf8327001e) (w 0xe640c984850289 0xa4c2e987670dc2 0x1f743ba885f00ea 0x12cc246857f0b42)) (q (w 0xc9c009800f0012 0x1f745f588128fbb 0x3c00487250966 0x12cc61088250026) (w 0x23dc51788068fbb 0x203c23385d90eba 0x15f4193800f0ac6 0xa6442f45638b42)))))) (q (q (q (q (q (w 0x161c40948f18526 0x23c42aa85630556 0x1dcc55788250fe2 0x1ce42598c210496) (w 0x158e00780090026 0x158c40b85850add 0x1dcc3ee85bd0fe2 0x77c0ed8c210496)) (q (w 0x3c00484b30e72 0x161439245638026 0x25162c387248fbb 0xb7412580351621) (w 0x202c0ec800f03ba 0xc9c1c8424b8ac6 0x26de32084c292bb 0x12543ae85dd1711))) (q (q (w 0x26ee2d084670bb2 0x26ec407864717d1 0x291c3cb82e90b7a 0xd841f18901135a) (w 0x174c302865e9377 0x1d6c30d8da10b56 0x26ec3bd86b90e7a 0x26dc41283270b42)) (q (w 0x2004123836106c6 0x26ee29982af0aaa 0x368430d86070c55 0x2434231845d05d6) (w 0x1b643848905132a 0xc9c4ae85a10dae 0x181e157881b1002 0x181c41280350e69)))) (q (q (q (w 0x15dc2c387271376 0xb8c3f888f10556 0x1dcc2b1880b0e72 0x4c3d785550496) (w 0x92e4108009001e 0x7741258b030ec5 0x1ebc0098009001e 0x76c0078dd883bb)) (q (w 0x77440b872503be 0x4c3d788210ac6 0x1c920eec00f0012 0x92e00780090026) (w 0x2a92155c471188d 0x158e0ef81db001e 0x2032211c4231b71 0xf84200460789fe))) (q (q (w 0x31a221ec43d0c57 0x11560c7845108aa 0x2282406c0c119e9 0xa9c42f48f18966) (w 0x168452a840690bf 0x15dc393846b0796 0x24009853d12da 0x101e0ed81d9001e)) (q (w 0x208425989cf0289 0x101c412453d8f5e 0x17441084b3172e 0x76c0ec853d0462) (w 0x1dd2203c7af03ba 0x24009840710be 0x1c940ee87af001e 0x4c3ab81dd0366))))) (q (q (q (q (w 0x1ebc0048485001e 0x3c00480130e6a 0x303426b880e880f 0xd441281dd0f5e) (w 0x119c20c880e8a7b 0x2a5c2ce84ed08b2 0x1c9c29985a10796 0x14f42bb8587014a)) (q (w 0x3c004801307c6 0xd441287af1036 0x7743d781b30496 0x92e4108807080e) (w 0x2492203c44507e9 0x208220cc1df03b2 0x3c0048013128a 0x209426d893e8a7b))) (q (q (w 0xc644d68bfd0f2e 0x75c1cc875b097e 0x68c40d8801193e 0x1c9c1c381dd08ce) (w 0x75e00780090026 0x13d60e7870109e9 0x2ff441284db1ae5 0x12fc27a83930632)) (q (w 0x26b439987970a3a 0x206c400875b0eca 0xe1c0ee84670346 0x3c00480130e4e) (w 0x26dc59e8b5889eb 0x13d42e885a1104a 0x91c0eb8297052a 0xe1c0ee84670346)))) (q (q (q (w 0x24009876b0e4e 0x194428e41d7801e 0x1d84399879708ca 0x1b5c36e86df135a) (w 0x103c21b85b903ae 0x1614393876b0b9a 0x2400982430b0e 0x206c4008247001e)) (q (w 0x7740d184670fe2 0x75e2de8577070e 0x16ea232c521193d 0x228220cc54d0832) (w 0x13d600780130012 0x25e2290cb2b1301 0x3e42b1876b0afa 0x28143b1847703ae))) (q (q (w 0x182c3208c791666 0x3c0048013091a 0x75e276838703ba 0x103c4d3853d1005) (w 0x13b4305864116d2 0x4c3ee44779042 0x281229ec00f0012 0x1d5430589490932)) (q (w 0x75c3ab84770a7a 0x208400780090026 0x1b8459d8bfc83af 0x119c0eb851d0e6e) (w 0x20841c381dd0346 0x11de54f882483af 0x3c004801303ae 0x300c26b882483af)))))))) (q (q (q (q (q (q (w 0x13d41b088070a26 0x3764392449983ae 0x2400988170932 0x13d40ef81db001e) (w 0x244db84768933 0xd8427a800f0026 0x91c24c855503ae 0x91e26b880683af)) (q (w 0x77c0ec82430831 0x10664098243928a 0x201223bc4b31725 0x1ff41238825164a) (w 0xbc20ebc80703ae 0x26143b5424794c2 0x11e400d8dd9019a 0x206c0ef81db091a))) (q (q (w 0x1266009800f0012 0x15fc24c87890ead 0x201c47188250b42 0x240eb880f0ca6) (w 0x205a24cc013001e 0x1ebc1258c0d0b0a 0x75c40787f10932 0x3c00480130e4e)) (q (w 0x75c471880e8933 0x3c00484990486 0x25ac40742438026 0x2400987dd03ae) (w 0x76c0ef8565001e 0x9440341db801e 0x203c40d8c6b1016 0x76c3b5857903ae)))) (q (q (q (w 0x4c12187390fe2 0x4c20c800f0012 0x203c471800f0012 0x47417f41d783ae) (w 0x77e14a88c883b7 0x90e14c819f0731 0x2400781d71141 0x4740a540098026)) (q (w 0x52e25784a4801f 0xefc1de85011142 0x42c4d541d78012 0x23c425444198962) (w 0x121400483bf077a 0x75c65281a30eda 0x2420884150836 0x2fbc3c74485891a))) (q (q (w 0x106c20884150c16 0x12141c983190012 0xea462e8c028933 0x14743b5872509da) (w 0x12141e084670afa 0x104420a81d7194a 0x190430580090836 0x200c428890e89eb)) (q (w 0x119c28e84ed195a 0x10540eb8ca5090a 0x1b743b0841b0822 0x241df85f50c82) (w 0x1ccc27a860b0782 0x121645084990dbe 0x1cea24cc94513ad 0x12140eb8ca5153e))))) (q (q (q (q (w 0x24208841b082a 0x75c54f8ca4890b 0x2420d8411082a 0x1cec60188a083af) (w 0x12141b0851303ae 0x12163208b1a83af 0x13d605f80cb0cc5 0x275a29eca411141)) (q (w 0x1c9463385870c9e 0x192429d87f28ac7 0x106c20a81d7163a 0x1cea2b2c0090822) (w 0x29922b2c56509ae 0x2c741dd85650ac6 0x104420d841503ae 0x75e39a83c10012))) (q (q (w 0x32920a5c4ff0295 0xefc1de814b03ae 0x24208841b082a 0x74c68b414b9142) (w 0x22541d541d386e6 0x5a20ebc63d075e 0x78c6a7416980fa 0x1c921deca8d065e)) (q (w 0x15fc3b58a651aa2 0x10541dd841b0afa 0x275a1dfc0090822 0x6c39a45638b0e) (w 0x10540a588bd0e06 0xb1c004841b0822 0x141c5df43bf877e 0xefc39245658572)))) (q (q (q (w 0x3b41178a20877f 0x180458e81411266 0x6d439280a5004a 0x1c0c07c876d096a) (w 0x3bc0a588bd077e 0x104420a8ca50afa 0x5a076c0090836 0x9458e891109ca)) (q (w 0x22f401a873b0e06 0x106c20884150296 0x1d8c392857d0012 0x104420a8ca501da) (w 0x126200bc0090836 0x22f401a83bb0782 0x106c20884150296 0x14cc3bb40ed8012))) (q (q (w 0x119c07687270796 0x1cec1f1857d002e 0x10540a588bd006a 0x5e004841b0822) (w 0x22042a482cb1485 0xf2c4ad88f7121a 0x109e2138724845f 0x5c3b587030afe)) (q (w 0x1054208814b117a 0x275a24cc0090836 0x1dac24c8a650b02 0xd41dd83c1002e) (w 0x104420a814b117a 0x1daa00bc0090836 0x8bc3898c15084e 0x3b4393857f0b42)))))) (q (q (q (q (q (w 0xd423c873b002e 0x10540a588bd0e06 0x1dcc004841b0822 0x192409a4017877e) (w 0x228400b873481db 0x52e2ee8494802f 0x196a117c0e30f31 0x33c406c43bb817a)) (q (w 0x191c4e540d98a66 0x11e412388fc877f 0x1e0428f860e848f 0x17fc11681428823) (w 0x17c4a744158966 0x112c04d441b80c6 0xa7c52244278146 0x112e1938a10853f))) (q (q (w 0x1266278845b132d 0x17c10480ab0261 0xb342ef8ab28157 0x1d1c3a18a3d0f06) (w 0x4c228fc5a1179e 0x1fda021c05f0086 0x2a3c0b945498352 0x107c1ea45b982d6)) (q (w 0x107e29b8aaa87ab 0xfce29b83f30ad9 0x125a2b6c5010e35 0x3e44808811157e) (w 0x1c062de8be88ca3 0x3172154c2a90c71 0x2832381c6410c16 0x1c0a392c85915c2)))) (q (q (q (w 0x2c6c39288590fea 0x1c0e42c8641141a 0x2a62392c4b31899 0x1c9e5b5811b022a) (w 0x12b21c5c57d0715 0x10bc1cd47398216 0xe6e0fa854d0a9e 0x2ce20dbc1b7075d)) (q (w 0x289a3aac5a10af2 0xe2c00d475786ee 0x119c2e8438b90aa 0x1dae0a9818c8ec7) (w 0xa7e554829f0745 0x1db6031805f0cb9 0x23fa143c2870c7d 0x11162248445122e))) (q (q (w 0x12b23b9c8ed1301 0x24fa17bc5f305ee 0x279a3bac51d0996 0x20c21a477789fe) (w 0x3e0d5800e8107 0xdb23c4c071164d 0x160c65a479783de 0x28b43ae47998a6e)) (q (w 0x1ebe2bd87b90b42 0x243a04fc089013d 0xa344e947dd8c22 0x1fce305863b18ba) (w 0x149a290c2950a41 0xc4413f47f5885a 0x1fde24e863e8623 0x1ff647b890d1485))))) (w 0x16842bf85d10eba 0xc421883d89003 0x63 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555024665588318212),(4,163),(5,119860593524869),(7,67103315912816914985099409),(8,119860593524871),(10,119860593524883),(11,9798992004),(13,6235476935654773530676),(18,6235476935654773530689),(19,7674638256168252850309),(20,815247201408360596),(24,1613965),(26,16979255381),(27,71335183677961894102442152),(31,1013432525530955944),(33,1261029338288168967),(34,9445602253386978402457),(42,1121521663822454868),(44,7342659925882862485639),(45,10330469431197724491796),(52,9482563288931134218375),(55,1121523314164293729),(64,56825896815999337094086789),(65,8707800064226497896581),(71,8301967182756507205777),(74,8301967182757513920662),(75,113260906021007),(79,7674638256168252833927),(82,9482387620504831451221),(83,6936816843473492692218193844944900),(84,130869245464505973024653331),(85,31131869222122384531832839),(88,8191210156572640805006),(89,100067639189659),(90,14363025563),(91,118209647976595),(97,730469250420861735095045865478),(99,756690509506453525),(104,124809201172684),(106,779215654804922503),(108,886461786031288140784654999584),(116,1139510222534189209),(118,136904701386921),(127,309517049491862665987245850668),(154,140754200354985),(165,1540298698364862486),(170,1126021967331434643),(171,9224227824150620029075),(172,3468379716618840866835),(174,9445872498502953894036),(175,76473081297118850762317849),(178,31435023104301719850483720),(179,37782842860965802996572199),(180,56825896815999337094086801),(182,56825417187137673357213780),(186,8191340761509778399382),(187,8560329677933764706449),(189,3800421137435417001991),(190,68007870329103000978653317),(192,9298280536465791688873),(193,1135012671898681500),(195,7010614031154278482062),(196,549711270947254737214635131022),(205,5756068777312087449624),(219,1153027620231053457),(223,126456722956352),(231,14905446628856175190060),(232,7969754636150751002757),(233,1153043563351040150),(234,548888),(235,77380513720766502276448416),(237,118209782366374),(238,12886237208),(239,17613609744133712887069820607944384516),(243,1315079681447600132),(244,1315106069726666756),(251,99517413433477),(253,8707908163811694452869),(255,77379554359464782023901341),(256,1261043631469527057),(257,574473093641755076055350427813),(261,139104932913381),(262,589386673847065438610858665177499052711982),(271,591805464999363113123472277638),(272,1022615852926019911180568018966),(273,1035927981531652230),(275,9187518980837935972488),(276,137455665422519),(277,77379554359468629844836509),(279,8301850071023783952520),(287,864775251229179968),(289,1441187618913198097),(291,26297272838395678129823769),(293,10939588632),(294,102266259734690),(297,1657385142991847469),(299,1657381842846064677),(304,68915708509049480019157140),(305,122113314174702019548717088),(306,67101360440841615252308116),(307,136901479833684),(308,1067448230181314708),(310,51082724143827887160041496),(311,13208337187768711766095),(319,860289795288826018),(320,68009752131199995640807559),(321,139104932503709),(322,1035927981732978822),(323,9224407986827613700250),(324,131407076245671),(325,1013429776952729733),(327,16040902799),(335,77378373722796522057474193),(340,77380476696672314919747728),(341,8302034751047588880529),(345,16778911919),(347,1396163716931960851),(354,837769598330101906),(356,9445602263832808669341),(360,9445872482559229968537),(363,6235476934005506089025),(373,11437445232199360462895),(376,12617964804669589348377),(377,7121289985950399873177),(378,1135012665723887680),(379,8191322751510859112615),(380,1121523865128452248),(387,1855543526864781392),(388,31435871731111196889497625),(390,123315045764145495258267714),(392,860284847150874779),(393,1153045214162182304),(394,105015844151461),(395,136904701681871),(398,435607954788752551008007783661828038639622),(404,7221384601927126756510013075931140),(406,54710461067571678857928765),(409,123314344715807602564980802),(411,3837238055041308459025),(412,1139534413736255650),(413,851279847053607069),(414,6235476935105017716801),(415,3657466509564609364549745593785629328673931268),(423,1153060604975915181),(426,7084410015749225414812),(427,26296350433634148407255060),(428,1153058409375604889),(429,136349105725449),(431,26296424243129542303227924),(435,140754468397151),(437,869299743725289634),(438,106115691282594),(439,70126220951326327857029282),(440,9445746381770938720418),(442,837764099563708551),(444,140754200354900),(445,105015642783906),(447,1031430430090764457),(453,77380439744625822036303924),(455,111225160369684151410335777),(458,11806208975238779371537),(461,9298203974172413337733),(462,1044961022799282325),(463,15827698275141298602004),(465,77378373745326065200660625),(468,1121523315976298665),(473,32039855016569794759639046),(474,188022797295683),(475,423386195876323335),(476,140754468593854),(477,118779396986059571631013892),(478,14020912673430744506413),(479,136904298922141),(480,124804368744580),(482,9335079445720085209256),(484,1022637608204319197534605467673),(488,9445872502354197520546),(489,1842030526073356337),(490,11953940565911451246596),(492,13691822212),(493,292766962805800977),(500,3837386685925652897799),(501,6653437518339196800118881595719705),(502,1044962122311327951),(504,136904701649065),(505,1121527164670107877),(506,126457663250566),(507,1076464776828543126),(508,1153060609606844625),(515,126457864577158),(516,122609909522578),(517,32039855025580842439712786),(518,15053020595190753755202),(520,56830784629256405100430172050558476307),(522,75263565132161418236444820),(524,123709488152729),(525,8376892688969767052951997208797193),(526,1139534415212847257),(527,1121523316177797284),(529,180326886907974),(530,13577299091389214728261),(531,7637744768020833730696),(540,1657384043480211527),(541,1657381843852976176),(542,108210962388052657274740804),(544,7305658333200229924999),(546,9445732883618252595407),(547,12819202210),(549,37781330218939061262123040),(550,1035946675980648595),(554,8191322756459131043990),(555,37783433363963737478234150),(559,16644866153),(562,33249297399054536035139616),(564,999901932352151702),(571,136903627645081),(578,139104932782270),(579,119861130453138),(583,6288121451134050686827150770102322),(588,3579060206902641426454),(593,139103724904610),(608,136349710737540),(609,1153060608264356014),(610,3800466180030907809814),(611,19647332235247982129578004),(612,1126021967331868829),(617,13208337187768711438383),(625,1153060609606852813),(627,262472305868963647901279993884),(628,1531279404482338836),(629,20605184092936967036127233118293770244),(634,14942245541958624911366),(635,1477237308465479748),(638,6247291675880199660605970904662022),(641,139103724904655),(642,1121523313090568342),(648,136354408882380),(655,4612149944718371233828),(656,33615742043148493237809272231380468896032625139756),(662,139103322169534),(666,16913375373),(668,15436906723),(670,8302003213201853956228),(671,1261043631469543441),(674,126037158072189611890327607),(676,122056328028307),(683,9335119967121145446562),(684,96725429056282854917668884),(685,108211478923908868997890135),(686,1121523315909525673),(687,16980574295),(689,76171514145718918536790185),(690,9445746376272910844066),(691,619042261483807790925434208406),(692,824254400864469145),(693,19647332212727234408218646),(694,557138307605708095968894828676),(698,1657385143260454992),(708,1117016417277452433),(715,75264155684703895750516887),(716,16644882537),(717,9334863232799689334808),(718,32644834507279763107266628),(721,837766848812695697),(725,13134644787616005505101),(726,307042076882518952194490089516),(731,138554371768524),(732,623979814880775734392358338700),(733,138554371571884),(736,18135916674775919785852948),(738,9445732859425439613078),(741,1126021966526398639),(742,131407076245678),(743,77380587431177754084917405),(753,25388807397082652290990086),(755,1878068121400131634),(771,139104194666711),(772,14610384314611207356482),(774,139102919516317),(775,1540282755446136851),(782,77682819084263437972709545),(783,9334836216703174738065),(784,2150158270771006118239079124811820),(787,57430728741723228793978967),(789,12101532543344930578500),(792,140754267414711),(802,1044962122512392367),(808,1022608598670675382811293573145),(811,1751936540138848260),(812,31133049881308641494245398),(813,1769950938648330244),(814,1787965337157812228),(815,33551491928950896100589612),(816,9224407986827143938201),(817,1823994134176776196),(818,1842008532686258180),(819,76171514145718916993065096),(820,120410953269398),(821,8560320698774472466596),(822,13208364209916567248966),(823,25692699239112873404039188),(824,1445714860993806384),(825,1860016886029533206),(829,3481873),(830,1751958533056086060),(831,1769972931565568044),(832,31435023104301719850500104),(833,88514981232656),(834,3318037),(835,3350805),(836,124825649627337670324174870),(839,3449113),(841,3514649),(842,3547417),(843,3318043),(844,29319919473864323226796049),(845,3416349),(848,3252517),(851,3252519),(853,3350823),(854,14352044320389790793794),(855,14499618272979467206722),(856,1783483730447679532),(857,1878056575789867028),(858,1819512527466643500),(859,1842030525603495980),(861,2531609),(862,77378373754332164943773841),(865,137455665160287),(866,819740902477701174),(870,3547447),(871,436900845264027665),(873,136353871487108),(874,13134550210374361849892),(880,3547457),(881,6936696433977102311557),(883,3252549),(888,11474266673745844420628),(889,3481929),(890,2941257),(892,14942340130748496445506),(893,29318849450111458238210070),(894,14610298737421724516418),(895,59489890207579535826670932935758250000),(896,140752589406319),(897,136901278269492),(899,1031424932129742981),(900,32644834412686027782586416),(902,9445602263832338890897),(904,123155772317781),(907,26297272829391227653955609),(909,549710667369995814319500083332),(910,76472970621166809125200020),(911,195719848419405),(914,1121523315238051993),(915,8523395679932774629508),(916,16779059393),(920,767592950577887103354531102742),(921,3514721),(922,80273342496852),(924,999917328870719641),(925,1134987379439861884),(927,62870636653085369849487502),(928,108211479504873220928684119),(929,3481957),(932,6247229765882061438279230744051718),(934,3481959),(937,15101264065),(938,1603350193733673028),(939,140750441906333),(940,58337681342873122077122715),(944,3481969),(945,1657385143260479585),(948,1860053722890649650),(949,8191340761509778399374),(950,1787965337627672585),(951,257517825333517032812936634376),(952,1008886589873487968),(953,3813571725788089097428966604677465285943738412),(954,58488181990140648147624760305525473312),(955,1139537164663185614),(956,815247201609728157),(958,8560320698774472663204),(959,1121523316178034841),(960,11438305440071300866067),(964,62870636635070971340005509),(967,136354073264332),(969,139100368904339),(971,8449478085501760348322),(972,1040457422433755271),(982,1040449722765156487),(983,4612149944718908203025),(985,31435023095294520595759112),(988,1657393389127606289),(989,8560329705973257527465),(996,16644562998),(999,111527465611576749402406934),(1000,8377269058707474375088808988762134),(1002,139103321890973),(1006,1153047963344003278),(1015,77379812613877415105822880),(1017,140754468716706),(1018,8302034751047588905101),(1019,9224444012877531635902),(1020,15436415081),(1021,15053020599039514230850),(1022,126035128867289459990233148),(1023,1540287703248429078),(1024,4612181469917105127484),(1028,11363649242107861958661),(1030,14647097636781151133702),(1034,8191250689517230932103),(1036,1040435979809603719),(1038,1540287703248216083),(1039,257522057164172478927826354196),(1041,122113314174702019414515744),(1047,9298203974172413624452),(1054,126457663250575),(1057,13208337187768913027151),(1058,136349911621717),(1059,1491011),(1060,824256599887724694),(1065,1010265461440143036156815343645),(1070,463924094242054211),(1081,140754200305817),(1088,1531279404348096532),(1092,119998505593084561080893444),(1093,1153045213624926303),(1094,9297920205609078169724),(1096,4612140928723358785553),(1097,1031424932129874068),(1099,96718677692073663508422681),(1100,77380513720764852942020770),(1101,14647106643980540108804),(1102,1153039715060170912),(1104,136349240836228),(1106,202317321011297),(1112,28317776302989068642130713966038496449290116964356),(1129,812186592599971418776158175302),(1133,10330424396850718212115),(1139,1387177408666705956),(1141,1540287703718486098),(1143,29319919473846178935898120),(1145,1026906485336866901),(1146,1540282755446382614),(1147,3416421),(1148,33249445004552116728627268),(1149,84628017354219986402648089),(1150,11363577188362450542617),(1152,3383639),(1153,15089733919008555704326),(1154,3383607),(1155,2547993),(1156,18740379584583234373206036),(1157,25691961310803128658108438),(1158,3416445),(1159,1153058958997176526),(1161,75264192600692998607782038),(1162,10330568524683647590420),(1164,26297272838392927807021076),(1165,1044961022799651021),(1166,8560320698775747829966),(1167,1396149973036736534),(1168,17181941996),(1169,118761685926041),(1171,123706333732880),(1172,8560320698773935521924),(1173,11363464594523139842073),(1174,11363568183911840456729),(1175,16980582636),(1176,1157562001754161216),(1178,12101532542244747419653),(1179,12618036868861837647879),(1180,487341176037229328882878199315766557327364),(1181,1022571721747150195295640870967),(1182,141303955292224),(1183,32040039506532928642973762),(1184,119998505593084561081163780),(1185,16980123829),(1187,1544781406935744532),(1188,139104932921560),(1189,3121461),(1190,18135842874288826065534996),(1192,17247993920),(1193,1121519466880442520),(1194,136904768757913),(1195,12282282134),(1196,12282380438),(1197,3416405),(1198,11806479192865823432752),(1199,272378244514514778272236494870),(1200,72241545438258660578295840),(1201,6678505071188846551193),(1202,1013428677844287638),(1203,131407076188334),(1204,37782769240641938240618564),(1207,209464146591841),(1208,116010624778388),(1209,1135030259721871389),(1210,707149264204234888),(1211,869296994543542434),(1213,11363577185613537116185),(1214,3023207),(1215,1607844447579144240),(1216,262470492037476332793191841836),(1217,103366241001619),(1219,140750441808025),(1220,9445872513346495226018),(1221,1153060609606459549),(1222,9445872479810987868322),(1223,689132662241525788),(1224,1531270607113715731),(1225,136349911851093),(1226,3416373),(1228,1391667815899611156),(1229,25692699239113973116993556),(1230,2924885),(1231,114855037223830736656498795),(1232,1603340298196131925),(1233,3514709),(1234,1391659019605147668),(1235,16980582632),(1236,999917328065019987),(1238,3383655),(1239,2941285),(1240,15385039467769401614361),(1241,84122774044756),(1242,10330559516384881221654),(1243,1139547610358988974),(1244,215421214167891416914290016281),(1246,1445688469291941908),(1247,1873556825594003504),(1248,8302007728900203405472),(1249,141303954964544),(1251,7969714102104837128325),(1252,19647258394216945212899348),(1254,3449161),(1256,31435650401713008331194376),(1258,1153045212618309789),(1259,9298203974172413624516),(1260,6752323566078972657687),(1261,1139514621721690274),(1262,70126147164342885991891080),(1263,1387141674270367780),(1264,11990861078954968186946),(1265,13134635782615975370788),(1266,1261021641035644935),(1268,16980476092),(1270,1445715960773869616),(1271,9335097462319832735908),(1272,1396149973036736550),(1273,1139514621251829917),(1274,138546787393565),(1275,881516070650823149021578166292),(1276,1126024165750956215),(1277,3514711),(1278,1008892086827352149),(1279,1477237857079926792),(1280,886453928013460644046087569431),(1281,1121523316177813670),(1283,1026926273861558336),(1284,1396220891536728102),(1285,117661570228358),(1287,1540282755446382662),(1289,19647332235247982129446932),(1290,6936754982421794029713),(1291,138000387637410),(1292,28412966863738020437475350),(1293,1711436586065338413),(1294,3514697),(1295,1950076232515354632),(1296,1153027619291414685),(1297,1585320401457127441),(1298,810733705034899477),(1300,79170474549257),(1301,119311374155873),(1303,13134568226422474448981),(1304,1026924081684324520),(1305,9298280533163229806694),(1306,103366375415972),(1307,1076487317018214562),(1308,1040433780048076967),(1309,12138426031493557567526),(1310,3547445),(1311,1031424932129906845),(1312,136904298913985),(1313,940942028867007175288410374204),(1314,869298643609600157),(1315,1612345298226176038),(1317,1477236208819634246),(1318,99517749108884),(1319,14698561693),(1320,11363577184513824161817),(1321,2695449),(1323,16980295848),(1324,92368640614409),(1325,9335097462319832473764),(1326,1531332180906229780),(1327,26297272802364132197343252),(1329,26297162157928486757777430),(1331,1010265462141159845005571407904),(1333,139104865665109),(1334,140754468847806),(1335,1035947775090065607),(1337,139104932913321),(1338,19647258394216945212899336),(1339,1540278906014556182),(1340,77379554463065167384281233),(1341,15973728443),(1342,272378244514514778272773226518),(1343,137454927200439),(1344,10330415389651463372805),(1345,138548935098465),(1346,1134992876326625365),(1348,136904768675993),(1349,1477237858892283912),(1350,1711436586065240109),(1352,1153027620096721041),(1353,85770296369236),(1354,77379554359460933263442077),(1355,32644834516288612569112661),(1357,109413689344135),(1358,103366240018453),(1360,15237479035876493942822),(1361,139102583701558),(1362,8560329705974331129990),(1363,15906668685),(1364,77378373722804218773110941),(1366,9445746394417134698656),(1368,9445746396066469306528),(1369,1711436586065633340),(1370,107598382910851809831845897),(1371,972865490711134341),(1372,136904701681880),(1373,309511307094160943655860510740),(1374,58337090993014619705081996),(1378,106115154460838),(1379,1153058409308422313),(1380,1044962122310688903),(1381,124807187701924),(1382,1477237856945709064),(1383,124806717800596),(1385,1040432131183132807),(1386,13208364209916567281702),(1389,131403921899695),(1391,9224407986827613700246),(1394,137453853196399),(1398,11400479697451006214164),(1401,77379554359466430687420578),(1402,104465887043719),(1403,869296994543485073),(1404,1139516821281816738),(1405,1135011022027219100),(1406,14647012062339038109700),(1410,1121520015158804504),(1411,1153043562075881634),(1412,1135032458745126981),(1414,6678428501746964791380),(1418,3023129),(1419,1396163717401862163),(1420,1396149973036507155),(1424,8191322747111268819079),(1426,16980304065),(1432,208924121587772),(1434,140754468659383),(1440,108312969494662),(1444,9335115446478148223133),(1448,999917328065020051),(1451,14429905077),(1452,139104932954300),(1453,13577366645385034596400),(1456,138000857333908),(1457,1135007168165748790),(1459,19647332235249081641074710),(1462,6493974569610130817159),(1463,106397573658627413702639648),(1464,1261025489527685127),(1465,1585389670891126816),(1466,15089828501747556081668),(1468,1121527164670107874),(1469,14020088513050138124341),(1470,140754200223897),(1475,139104932864215),(1480,16711950489),(1481,16711876801),(1483,139104932790465),(1484,8560113501852780404871),(1485,122407834890603758849982530),(1486,196819494387791),(1487,972865490711117959),(1489,972895727750684820),(1491,9187550532977523703905),(1493,1121526065091354820),(1494,9187519006128649724039),(1495,8486358058452854882472),(1496,1153027618351849617),(1497,1121527164602982497),(1498,140754200355045),(1499,272378244514564324466885181462),(1500,77378373745327714468077713),(1502,1153043563350868125),(1504,3800484189481279455252),(1505,1126036810940031166),(1506,1477237856945774609),(1510,1031423832416821381),(1512,1387141674270367764),(1516,10330613566177009647636),(1518,32040076422541273222185026),(1520,1153043562142892182),(1521,1031427680908943508),(1523,972883632652992660),(1524,140753462108350),(1525,136904567357609),(1531,2924853),(1534,16980582588),(1538,16712007873),(1539,11806353092076257116189),(1540,13208945174268498165830),(1541,12282380454),(1542,1121523865665151129),(1544,1153058409308528856),(1545,9445746397715199697053),(1546,1540287703248683030),(1547,69521425955105635693084806),(1548,1040457421293019305),(1549,16712007905),(1551,8486502191785355919566),(1552,16980582616),(1553,139104932782233),(1555,93091900179186579986096153),(1558,126035018141776923609833493),(1562,1130525566757953671),(1564,761196308224704647),(1565,140752589553824),(1566,31133566489222998084861974),(1569,140751515803838),(1572,1657385142991724561),(1573,138554371571901),(1574,136904701575337),(1581,1153045210403168337),(1585,7969961813278951940243),(1587,140754200338601),(1589,16711950551),(1591,1044962120431952038),(1592,1157556511042060466),(1593,137454457438383),(1594,940942028867007175288410308644),(1595,1008890439305035872),(1598,1013428127752831126),(1603,8560113505701406646407),(1605,1121515609998917656),(1606,1116979029519540358),(1607,30830043577577798159613956),(1609,1747451633954234372),(1610,210469454010749894714980565017),(1613,869283249036984348),(1615,1657385142991986736),(1616,28412966877248818111520788),(1623,85765463941141),(1624,71939646596761015184359593),(1625,864795044384989340),(1626,8560329705974398263431),(1627,119687567288493311217205314),(1628,9224444015624163000482),(1629,15089819494548301324294),(1630,11437373172956055117849),(1632,1126036812013772990),(1637,815249400095998013),(1640,1711436585125765173),(1643,999917878962077849),(1645,267426484283635823224025423897),(1646,1441220604597878829),(1647,33551602631941034418470978),(1649,32040297616812779986280454),(1650,1477237858758156356),(1652,17614096554156082120668585983660638252),(1654,119687567144360528807575596),(1659,123315045764138898188501058),(1665,13577290084189959888913),(1668,55315034747939072851026068),(1669,1711436585125814331),(1671,8560329705973257527431),(1673,227056332455986),(1675,1153058958460068023),(1676,76167972019532010070442038),(1677,1139537714419056815),(1679,32040076422541273087926338),(1681,119860593524904),(1686,869299744128016546),(1687,9445602259984517972128),(1691,9445602263832808669344),(1692,824253301151514774),(1695,59485103004315634016718714480590684226),(1697,7674633752568625463432),(1702,6715425574331791884309),(1704,1040457421158785193),(1705,435612606965043340591911241923478046261254),(1706,14905446628856040955950),(1707,8264952076524132671509),(1709,1540278906819895303),(1711,13134550211474074664996),(1717,88520954478620),(1718,88520953921552),(1722,13134644787616005259300),(1727,6494042131851214160008),(1733,8264848494286016135264),(1739,1031427681043259561),(1743,1139548158437064877),(1744,11363649248705133297709),(1746,3136189716049103593478),(1747,1324114369768120326),(1752,981897979001675909),(1755,58035376132518366397120576),(1761,46246947236024010383204373),(1763,309517049491862665984561168388),(1764,309517049491862665986910101510),(1768,136351724003460),(1772,75264155684703894810968198),(1779,136904567431337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256c1e585a113ed 0x3241dd480391ee 0xc2c12d827e8777 0x20c42c2823684ff) (w 0xc2e0f0820500ba 0x125c24885e11401 0x207a402c9ad1202 0xfbc68745e18bc2)) (q (w 0x204e07380389023 0x206e2c18581107d 0x214606f80e7002d 0x21563de80350f7d) (w 0xc0e2fa86350605 0x18d65018c19107d 0x255a42cc017043a 0x1f4a42fc21d00ae))) (q (q (w 0x20c4420889589ca 0x5c42f8858917b 0x16044898a9a90b3 0x22ca10ec057043a) (w 0x10c45d5485f94d6 0x16041f944318866 0xbb46d382ee87e7 0x13d423d88809193)) (q (w 0x18c34f86a30cae 0x190c3f948e380be 0x2fc065865c91db 0x302431f48f18c12) (w 0x6a2edc6030bb6 0x6f437148ff858e 0x23e0dc808e837b 0x74a371c1b31871)))) (q (q (q (w 0x143c22241d38c92 0x24463208988888b 0x16b222ac51508a9 0x242e245ad8b1e) (w 0x12661ef84988b8b 0x5b2444c3b51111 0x3d4055416d8356 0xca61da83288157)) (q (w 0x16542c9854510d5 0x14d413485b8876b 0x14d62c7899e84d3 0x5a2a2c64b1825) (w 0x54c0a789138016 0x35440f98928922f 0xd445549258a6e 0x3d465d49299172))) (q (q (w 0x2f62499c1330262 0x18c02f8afd09d6 0x68c37e840d1266 0x13ae26a84cb09ae) (w 0x17c3328cbb11b5 0x74246dc93300c6 0xcc4495493381ca 0xbc468f84929257)) (q (w 0xeaa4a2c0f91202 0x14a24a7c3430ca6 0x1342b6496b8a02 0x12c40da8ab7028a) (w 0x17422b6c10b0832 0x1db4358496d8b5a 0x103c61a8c1692f3 0x9e42b049858bd6))))) (q (q (q (q (w 0x6a40ba456184ea 0x223409e49898a1a 0x8e24cbc18b029e 0x942bb823704b2) (w 0x1d6425988851182 0x223447288e9028a 0x2441268051116a 0x53c4cb80e10e76)) (q (w 0x62c0a88825031e 0x2f042f2881e8123 0x4ba3acc0cd0a66 0x207e0328bc514a6) (w 0x223623c89471829 0x237a4a3c57f0149 0x313444288b5067a 0x210447284b5181a))) (q (q (w 0xcf445a49979182 0x14142fd88df1262 0x265c3e680f910de 0x2304420851711ca) (w 0x1c4c3a58938867b 0x3dc3ac89b103ca 0x14cc45187cd01f2 0x2e4442088e50036)) (q (w 0x29444283710632 0x20944728b09004a 0x237c45a88d71082 0xcf42bb85850b0e) (w 0x2c2219ec8c11082 0x256c066848b18ce 0x15f438980a50036 0x1d6623c88e5182a)))) (q (q (q (w 0x2e443e688411466 0xcf6460833d116a 0xcf407787591169 0x2e443e6813511be) (w 0xcf632388c11082 0xcf23acc10b0289 0xc54170433d98d6 0xc564a783b11462)) (q (w 0x8ca1d8c5ed12b1 0x24c60f9837f12ee 0x34e249cc33d11d1 0x34645cc8c8704b2) (w 0x96617188250e76 0xa1e3088153050d 0x253e308850d0c75 0x221441280451509))) (q (q (w 0x1f3447280a5004a 0x265e49c88cd1082 0x15fc46f8bb511ad 0xe1c4a8499f8afa) (w 0xc40f785b89357 0x14dc1348bab0a9a 0x7844cd886e9377 0x2e406d839d04b2)) (q (w 0xe6c3e682c71376 0x4dc04842598a6e 0x2eac21885b30b72 0x6a412c83c30ac6) (w 0x14dc55c862f0c5a 0x15fc46f88d71766 0x15dc16384790afa 0x24e446684d90fda)))))) (q (q (q (q (q (w 0x23a4420899f1356 0x13da048c7cd132e 0x161c46f8b0908ce 0x23a449c88cd0b0a) (w 0x1acc37742599082 0x23a42c3825911ae 0x29430042599082 0x158e42088e911ca)) (q (w 0x1bc448c848f1941 0x237c55c88d68d67 0x12e42b1857d0afe 0x48c4748939091a) (w 0x24604880cd04b2 0x9661c3893d18cd 0x24922b1c1230971 0x237c46b85370736))) (q (q (w 0x1c0c2bb857d0afe 0x2104048801b11d2 0x41439d409191ca 0x24e4466473b821e) (w 0x1cee0f8873a9273 0x230425989711245 0x248e47488b50122 0x244460873b0829)) (q (w 0x105649188e9116a 0x1fb445a833d12e5 0x1056474841501c6 0x12c4082848312c9) (w 0x105620a88408e77 0xc52491c6ef1599 0xc560e383430ca6 0x13c427784db0819)))) (q (q (q (w 0x135c425496594ce 0x118c4bf85aa92e7 0xad45b345ab8b42 0x29dc176497f863e) (w 0x212a4cbc9051202 0xe2e41386470716 0x2132413cadb175d 0x1ad21c5c38b18d6)) (q (w 0x25cc381484b89ea 0x14121c5c38b109e 0x2cc2fa45978b2e 0x128460c40b3816a) (w 0x123425c40b58a0a 0x1c0e22e8bdc8a0b 0x21361268a1713f1 0x163232ac60b0ca9))) (q (q (w 0x16362a5855103ea 0x13aa427c3650cf9 0xf744d444eb96de 0x267e07a89e492e7) (w 0x1f72471c8e303cd 0xe2c42b47dd882e 0x1146228883c8717 0x20f615e80dd05b5)) (q (w 0xe2a1bfc37f0715 0x184431d4345868a 0x23dc480832890af 0x2c5c1b28cec9353) (w 0x1a8c350868501ae 0x932342c02303d2 0x2bdc0db46a3861e 0x26ae0808016836f))))) (q (q (q (q (w 0x271646080911169 0x27124e5c5090fb9 0x13ec26449cf94ae 0x47c08b80168993) (w 0x44e0898016823f 0x12602580490601 0x1f32025ccd11301 0x135c54944fb882a)) (q (w 0x135c6f3886493a7 0x12bc551886f10c2 0x2d8c4148ab910ca 0xe62105c8610416) (w 0x99c3de49e593da 0x87610e8bac93cf 0x40c5da862f05f9 0xb042c08537174e))) (q (q (w 0x145c10e80170972 0x1bc256421d9572 0x120c2fa83030c66 0x204408f80170582) (w 0x160429b8ba7043a 0x17cc24d82fc80df 0x14dc322884d06f6 0x2ae4004811f8b02)) (q (w 0x1bc1eb8bab0b66 0x16cc243884c843b 0x15c410d83d71756 0x1604002840f1416) (w 0x87420980090a6e 0x20c210dc06f000e 0xc0e420821d89ae 0x275c5a0802d044e)))) (q (q (q (w 0x1c2c085370436 0x165a003c06f000a 0x1be29b8beb016a 0x296c2d8825f16b1) (w 0x1bc52b8949023e 0x1c00485810a6e 0x14340ba40078416 0x47e2578834816b)) (q (w 0x2dea005c3d70015 0xcf446641758bbe 0x160460d88348437 0xd445b4007800e) (w 0x97e4a58b7a844f 0x1a209c1af0b71 0x165a003c20b00de 0xc042f887bb0942))) (q (q (w 0x16142ff821705f6 0x21dc4a3887a80df 0xe0c037420b90fe 0x21bc26b886080df) (w 0x126e0378865090f 0x126a2cbc21318dd 0x2a543eb449b94e6 0x73415387ef09ca)) (q (w 0x2f146ba879503c2 0x200c38586ef0e86 0x946a6885b09d2 0xf2c47f80a50122) (w 0x1ed44318aa30afe 0x126c25a84af10c2 0x219c43585850012 0x96626806f000e))))))) (q (q (q (q (q (q (w 0x20a2037c4710a5d 0x2e443d841cd804a 0x1e14521449b804a 0x18ce38589a30e86) (w 0x1ada322c3cb09d2 0x194c0ff46b78656 0x20cc2bf864483ff 0xb3a322c5a1095e)) (q (w 0xc9c2f285dd04be 0xf2c319888084bf 0xb3a319c5a10afe 0x97c319417582ea) (w 0x97e2d08327019a 0x1eee41b87859062 0x15fc2358803137d 0x2aa41d182930f22))) (q (q (w 0xc644158653038e 0x20dc2d087bb0012 0x3340038025039a 0x296449147ef8936) (w 0x15dc3c889b10796 0x194c0e38601053e 0x243f7882b0c8a 0x940e688370f76)) (q (w 0x20c424d80cd000e 0x464569429f804a 0x1592300c2b910a2 0x71432386011a12) (w 0x20ac41888910f22 0xe2c00481ff106e 0x940e68007053e 0x139441840078936)))) (q (q (q (w 0x1e00380250fa6 0x7fe3ef80350fc1 0xcf40128b8714ad 0x32ec1994007800e) (w 0x1db424c86fc853f 0x2592092c0bd024a 0x190459a43338cca 0x7360e680250606)) (q (w 0x7340128a570605 0x23dc4868c74839b 0x73441a449b8b42 0x229a003c025000e) (w 0x39c586402580aa 0x194c56340558fbe 0xd426b8090839b 0x17e632685f88acb))) (q (q (w 0x1a544e6873309d5 0x211c3b3875f0eca 0x25e2275c1a305c6 0x2f64099836501e2) (w 0xc8c3708695072e 0x17544f287670636 0x68c23382e3108e 0x15fc27585d08c03)) (q (w 0x732322c4670796 0xb433341cd895e 0x17ec4928d510c3a 0x8ca016c5810a6e) (w 0xcfa30ec2130536 0x241448086f30822 0x1ecc3458691078e 0x211c24c84cd0262))))) (q (q (q (q (w 0xc1a19fc0f905c6 0x1c5d386510b7a 0x1d744d4875a860f 0x4b448388c88823) (w 0x211c37c81250d52 0x3e424c82af05c6 0x1234515412580be 0xb3a333cc4d0246)) (q (w 0x1b0465e82ef02ce 0x59e15780f90d96 0x25fa3afc32717a1 0x15fc3b147bb86c6) (w 0x1a623b1c8ab0b42 0x250435846998532 0xd941b182970046 0xe4c1cc82cf059a))) (q (q (w 0x1cac3708a3d1202 0xb8c423851d0e6e 0x1a123f7c467055e 0xa5c1c68295041a) (w 0x1a1636682e3108e 0x204607e83e5092d 0x2d9c50980231135 0xabc17188470896)) (q (w 0x32dc37c81cf064e 0x211c14b84db0a36 0x213627784f105c6 0x1aac343878101ad) (w 0x1be42068823033a 0x211c27884ef09b6 0x8c36686e105c6 0xabc51e82cf059a)))) (q (q (q (w 0x204405340d7864e 0x28f406b8901059e 0x1d8c1e787670eb6 0x8c33140a79002) (w 0xb3c6d081cf01fa 0x27c417782b7059a 0xb8c42386cd147a 0xf3c4a040fd855e)) (q (w 0x9cc14b884d0d62 0x1d8c2ec8cd11486 0x1c643a387670f0e 0x22ac2d0857f01fa) (w 0x22bc19382e3108e 0x6c404b42b788ce 0x26cc05981910316 0xc5c316862f0c52))) (q (q (w 0xadc29b8bb30736 0x12cc16382e3040a 0x191c4548c8b0c2a 0x16143de8007026a) (w 0x14c0598190812f 0x18b431786291366 0x2ecc1cd8a031bb2 0x22a400382e30a6e)) (q (w 0x14e2c284b30c8e 0x18b431781071029 0x16145bc85711bb2 0xabc05345718966) (w 0x137c23388af064e 0x10442ec40a79156 0xb3c3f782e90d0a 0x28f406b820d059a)))))) (q (q (q (q (q (w 0xc9c15782e3108e 0x15fc26f85a108ce 0x1014185854281af 0xf3c06b86f70e8e) (w 0x9dc2b983dd12d2 0x15c429880a70b7a 0x137c2bf87df0352 0x14c45582b70b42)) (q (w 0x15546458467012e 0x18544578007058e 0x1ef409a86471152 0x8e2029cc4d0b0a) (w 0x10142ec805d0526 0x78424d86ef0eba 0x17c456783dd065a 0xa41d482130b2e))) (q (q (w 0x15fc26f898f0fbe 0x255445484670b42 0x1ef445585850716 0xe2c30a818100a6) (w 0x29cc45a405380a6 0x2a34025405380a6 0x14c07688748097 0x2ed416b88c280a7)) (q (w 0x14a04bc8c700a6 0x26aa053c8c705ae 0x35ac0c580d7820e 0x18b431480b309ca) (w 0xe6c1f981810c5e 0xb8c05388c30a6e 0x1f040298585000e 0x185445b8879012e)))) (q (q (q (w 0xd64136409781da 0x29e02985850c8e 0x29c2c289550f7d 0x1dfc3f240a7812e) (w 0x7bc1ce40b38f56 0x83628389bb160e 0x161430a81dd035e 0x2cc32385370752)) (q (w 0x191c1ac87c309ca 0x3b40298585014e 0xb5c3e140a7812e 0x25540c087c70f7e) (w 0x18540298585014e 0x2ae410540a7812e 0x29c3db8359096a 0x3b40298585012e))) (q (q (w 0x22dc25a8c4c812f 0x25c10d803510aa 0x135c029409780a6 0x29cc4e24097812e) (w 0x165c4f94097812e 0x25243f98623093a 0x1eac2c286410c16 0x14c26b84d90f9a)) (q (w 0x14e1c381dd012e 0x1f0404b84af1899 0x14e04b872500a6 0x1c9402980ed0f6d) (w 0x25e41a8053812e 0x1ec2053c2271151 0xf2c3fe40b380a6 0xfe429241818b42))))) (q (q (q (q (w 0x25a0eec4a70bd6 0x20c426b80b31722 0x34b435e409780a6 0x97401b40b38e1a) (w 0x89e3be841e806f 0x1c171821f16f1 0x8e616d838a843f 0xbb2136c9e316f5)) (q (w 0x12cc4944277839e 0x25c0298840856f 0xc2e1e5883085af 0xb5a196c6410fe5) (w 0x12cc4e742d79842 0x1ec404b805305ae 0xe140c6405380a6 0xcec0b44097811a))) (q (q (w 0x37c0a780970ef2 0xb5e1f7857282d3 0x2102008c0111225 0xc0c41a435989ae) (w 0x20d461083028737 0x191c3f94411989a 0x54008449d89fe 0x560e2806e8023)) (q (w 0x545588a790021 0x2e4130406f838a 0x9860c088030632 0x24401849d0435) (w 0x20dc20885170aee 0x127662688310b02 0x12743468201124d 0x20ac2088123018e)))) (q (q (q (w 0x6bc62680531062 0x2e424e45718822 0x2f1410d86ef0e3a 0x104428b85771122) (w 0xc2c02988311056 0xe2c6268581106e 0x98419e45738ae2 0x15dc24e80b90e3a)) (q (w 0x160441b88310822 0x9861c58c4d0ae2 0x1bbc22e84390801 0x118c67b44398eba) (w 0x1bbc2d0843907d6 0x193403743eb8dd6 0x1a3446d83eb0436 0x15542b9879104c2))) (q (q (w 0x15dc00382e3108e 0x20c441d84110a2e 0x160441b830b00a6 0x772037c48d189a) (w 0x3bc10d864d0a02 0x1a3446d805b07d6 0x1bc06387d3093a 0xb8c09188470aaa)) (q (w 0x104428b8577000e 0x14c418882b1076 0x31342c088370616 0xa2c556405b891a) (w 0x140439386471562 0x16c0c9819f0f22 0x14c41584110012 0x5401f405b989a)))))))) (q (q (q (q (q (q (q (w 0x71432383130a52 0x1c5c44887d30f22 0x16c4198a571082 0x20ac41888370616) (w 0x313402985810822 0x1e423a403f800e 0x16e002891702d6 0x17fa037c57f106d)) (q (w 0x31341cd403f807e 0xfc2fe8653172e 0x160429b8226807f 0x14c09182f8818f) (w 0x20d20b5c581007e 0xe2c0b584af005a 0x47c01f402d807e 0x7c40bb411f94e6))) (q (q (w 0x1eb442880170052 0x1e7c1c58585016e 0xfc25780531122 0x86c27287e3106a) (w 0x22a443c88c3023e 0x47e016803f095e 0x47c01f856300a5 0xbc46ad829e82d7)) (q (w 0x138448084d109d2 0x211c346868b12b6 0x371a0bbc47905c6 0x23c427441dd817e) (w 0x23c2113c3e507be 0x211c02983e507be 0x18ca130c00705c6 0xff41fd85a1071e)))) (q (q (q (w 0x1d841308915025e 0xb8c42382270e16 0x14c07c817708f2 0x9544714177800e) (w 0x15fc6ba81810ede 0xf2c47b82e3108e 0x1c4c4ad84e90196 0x5dc23c80f9092a)) (q (w 0x332a0bbc00700a6 0x2cc415680b903c2 0x24342f384e90a8e 0xf2c23c895b11ee) (w 0x89e2c985950b1e 0x191c29584590ae9 0x23d43d284ed038a 0x1a34389875d0a7e))) (q (q (w 0x163c2c887e9044e 0xe2c1e5871702ee 0x1c02980f90c2a 0x161410585fa82ef) (w 0x2a720bbc1771056 0x6044018d750632 0x82e2bf83cb11ee 0x5dc113c3f11065)) (q (w 0xd409a883282ef 0x5de0bb821b0c9a 0x5ac0bb83f1106d 0x20c2016c11f005a) (w 0xb601688a907e2 0x47e60285851069 0x4d441b416b805a 0x1e420bbc653176a))))) (q (q (q (q (w 0x28c405c8bb9103e 0xf2c3e98343062a 0x4d40bb85fb0aee 0x5ac3298bb50012) (w 0x14c07c838b005a 0x194c09a8831000e 0xde20bbc16b005a 0x13940b5802d0ca6)) (q (w 0x4d41e2821b02ee 0xe2c0168653176a 0x290409a883302d6 0xb6016816b0ca6) (w 0x135c1b6834f1081 0xd0c0d68a210756 0x30142fb84d90fa6 0x24016803f1062))) (q (q (w 0x14120b5c0ed0716 0x145c01f80530246 0x199c0294177805a 0x135c141884084ab) (w 0x986016838b1062 0x2e9c1e0821905ad 0x32d425c42838b0a 0x1724014428b90a2)) (q (w 0x159a16bc28b053f 0x214425c862d0236 0x17a42f885ef053e 0x145c01f812305ae) (w 0x9842c2838b0bf6 0x12e214fc053005a 0x48c07380df0506 0x145c01f838b00a6)))) (q (q (q (w 0x126c3964283805a 0x13b4233857f0a3a 0x1fdc31f88c11172 0x784658831906a2) (w 0x2b3c52682db0492 0x17a42f882830052 0x14c0d1829f174e 0xe2c0bb802d007e)) (q (w 0x32d2124c2610b0a 0xd446db82db0be2 0xe2c01684d7110a 0x21dc43a82610b0a) (w 0x18920bbc16b02ee 0x167c2d0888506a2 0x17a429885bd11f2 0x281c0bb828b0506))) (q (q (w 0x21ec233857f10ea 0xfc02981230492 0xe2c0b5802d0a2e 0x2eca0b5c2610b0a) (w 0x14c091853705ae 0xe2c0168517007e 0xfe0b582610b0a 0x18bc14183850051)) (q (w 0xfc1c585850bf6 0x1364016402984c2 0xfe41880290fa6 0x269c0b5c4df13e9) (w 0x5de016803f0b0a 0x5dc3ef84d70fd9 0xa401f8585134e 0xc1451b4029805a)))))) (q (q (q (q (q (w 0x202c25184b8805b 0x48c01482c702be 0x1aec404403f80a6 0x19ba0afc0631502) (w 0x3d464741778bc2 0x220423d82ed13e2 0x23f436386c11346 0x211c18d83631362)) (q (w 0x92606682af05c6 0x98632085130fe5 0xfe01f82838012 0x30820afc0c902bd) (w 0x135c453403f807e 0x241424786508517 0xabc12388fd0d72 0x5ae01f816a853f))) (q (q (w 0x229c257855d1061 0x5ac10d84e51152 0xb0c638416b807e 0xb6e5d9853705af) (w 0x144c53d85a30475 0x4cc100805d0f52 0x266c38781e10d2a 0x2c2406688251102)) (q (w 0xa446b88410b0a 0x80601f8053000e 0x1fec14a85c3193d 0x2bf427586b10cca) (w 0x242c2bf831b01ea 0x9341b0824f192a 0x144c6398a7b0c7e 0x2e9c2f4820108f6)))) (q (q (q (w 0x2c2441282e3108e 0x68c0af88410b0a 0xfc47288d7055e 0x80600380530052) (w 0x1a343b6895b1321 0x1ac457e812d0f66 0x169464f82950492 0x119c2bf864509d6)) (q (w 0x68c0af82010b7a 0xb8c4238555110a 0x3344728007055e 0x2c2446b802900a6) (w 0x3b44204201807e 0xfc45a8201007e 0x291401b83ac8403 0x17242898377160e))) (q (q (w 0xb1c0d682590c92 0x14dc01f88250052 0xde1008bb30b02 0x120c58382db0499) (w 0x2eac2a68b4103de 0x14dc1d487990b02 0x9342d9882e835b 0x1ea40d584690f12)) (q (w 0x167c30082930532 0x20940778513035a 0x247442083a9019a 0x14c0038029062e) (w 0x239445a8bb30b7a 0xfc01b88850a6e 0x6b628b82010b02 0x31c018891702e1))))) (q (q (q (q (w 0x78418c839d083e 0x1a344ca897b11fa 0x1e6418b81ad025a 0xdc44281a31082) (w 0x33410085370b02 0x1c01487ed116a 0x135c01bc03f00a6 0xdba0d6c87502e3)) (q (w 0x20bc2d98c710586 0xb5c12642018a6e 0x120c100854d03de 0x172440387990e6a) (w 0x80601f85370b02 0x279414c816d0f35 0x167c2de8c4b08ce 0x7d41ce80c70a9a))) (q (q (w 0xa419381a3007e 0x14c5d985810a6e 0x5b41008bb482db 0x6b40b887990fbe) (w 0x5c44188bb3006e 0x1e1c136416d82d6 0xb3435f8a3d0e86 0x2dc44644201864e)) (q (w 0x17443b386cd0d2a 0x926301863f0b7a 0x2f6409880bd0ed9 0x92455987870d2a) (w 0x78c35886a715fa 0x119c2bf85a10402 0xd841b183650a26 0xc9c17188470aaa)))) (q (q (q (w 0x22bc15781a302be 0x92600380530052 0x147466884cd0a41 0x119c2d084db0e12) (w 0x1b6448683270346 0x1b7c39986dd0ec2 0x22bc1718847112e 0xabc0d1844b03c6)) (q (w 0x15fc0148053000e 0x6b40b688ab0492 0xde0b5803702e2 0x84c14d82030c39) (w 0x194341416d8482 0x6b61c381930266 0x20c2101c6491a6d 0x5ac01b817101da))) (q (q (w 0x12bc0e3896a806f 0x5c641a87d30ca6 0x1f8c52286490591 0x16140e6800902da) (w 0x5b601482c702e2 0x47c25786531821 0x97c3ef411f82da 0xa402987d90fca)) (q (w 0x5c625783be82db 0xfc10d811f02da 0x230c12f805282db 0x22a401f821b0052) (w 0x5b608f816d10f2 0xb1c4dd81f50739 0x160429b803f0052 0x7bc6388b06839b))))))) (q (q (q (q (q (q (w 0x5c1ce80af015a 0x20d43cc89bb039a 0xf6c3cf81ab0a26 0x2de42e488a9019a) (w 0x160429b8053058e 0xc9c3f1880f02da 0x86c014811f10f2 0x12bc55c40ad807e)) (q (w 0x5ac01b816d015a 0x2302056c227006f 0x2b445b803f0516 0x252c5e84037806e) (w 0x11c33940ad8c36 0x17c09886810d16 0x9cc35a404781ea 0xef466885d10bb2))) (q (q (w 0x1b244ca890d0ec2 0x2ec2057c5a10d8e 0x49419f411f8c92 0x49626682af02be) (w 0xdc02986671075 0xa40038555024a 0x136c233857f006e 0x194c1b8412580a6)) (q (w 0xc64193887f02d7 0x10c647416d8052 0x2f4366869505de 0x5b459880ad0f0e) (w 0x165411e88c71076 0xabc17188470aaa 0xa400380f9007e 0x1ff2021c053006e)))) (q (q (q (w 0x232436380af07fe 0x17c1dd86630d4a 0xb8c4238131025a 0xabc0af857f0b42) (w 0x17743028944839b 0x24343fe8ab3078e 0xb8c423868d0d16 0x732113c57f0b42)) (q (w 0x3e4113812d017a 0xbbc13a8ce2839b 0x2424096868b120a 0x61578001017a) (w 0x52c38f845d0095 0x323c1f28d5b008e 0xbbc1948275097e 0x24344828901197a))) (q (q (w 0x211c346868b11ee 0x15fc2d080f905c6 0x2ad2023c2af02be 0x232436380af11ee) (w 0xb2c1dd86630d4a 0x11c098812d00be 0x73419783210002 0x15fc0af81250086)) (q (w 0xabc17188470aaa 0x1c029803701f2 0x62d080290012 0x20c4023c255006d) (w 0x334359404b89ae 0x14dc2c08831024b 0x3e401482af106e 0x52e0038053006e))))) (q (q (q (q (w 0x49607c82af0249 0x2f44016832f0cfd 0xeec096868d132a 0x2b2446489dd0d4a) (w 0x9d46ec856f0076 0x155465e82ef040a 0xa415782e3108e 0x14c01b80f9091a)) (q (w 0xb629b8585000e 0x70c11d8797074d 0x1f8c3cf8879054e 0xa419383190b0a) (w 0x21d43298c66839b 0x240148327039a 0x31c2dd854c839b 0x1d244ef824f03c2))) (q (q (w 0x19402f80bd039a 0x24ac098812d00ba 0x1b1c36589950d26 0xb8c4238125005a) (w 0x1c07c803f055e 0x161402980370012 0xa4000804b0296 0x324056402d8a6e)) (q (w 0x1654463804302da 0x14c01480070b1e 0x170406688aa8087 0x14c01b80f90052) (w 0x5ac43d4065800e 0x230c0328319064e 0x12c0a58043005a 0x600080290012)))) (q (q (q (w 0xb60b6829f115d 0xa4003803700a6 0x10c33388c68087 0x234441d85370b02) (w 0x10e004803700a6 0xc64193820310f5 0x3341cf86c111fa 0x1c07c88371156)) (q (w 0xdc0c980290012 0x59a032c00100a6 0x3e443a80cd073e 0xa40038053006e) (w 0x22f42188abc815b 0x34002882f01d6 0xfcc076821f0b92 0xfc01482c70246))) (q (q (w 0x14c01b8009091a 0x1f7a063c5810a6e 0xa41638647041a 0x160429b8009007e) (w 0xfcc2e488311152 0x2b41938197053e 0x19429b8581018e 0xa400380430096)) (q (w 0x14c01b80010326 0x12e40528ac68087 0x123409188c71152 0x10c2bf8053006e) (w 0x12c32985fa8097 0x1384268894480cb 0x33423c88810e0a 0x1d9a052c2e3108e)))))) (q (q (q (q (q (w 0x116410285d101fa 0x16f406a852b1bb2 0x2de41d48647160e 0x67c3ef879b0a0e) (w 0x29443a8327032e 0x1234029800700ca 0x64c0148009006e 0x10c2bf85a10002)) (q (w 0xa4003802d0096 0x12c02980370012 0x294418402d808e 0xa402980070a2e) (w 0x12e41d8043006e 0x146c1834065805a 0xb4032883508ce 0x1684000803700a6))) (q (q (w 0x1d12016c0430afe 0x20c42a080cd073e 0x14c01b80f90616 0x15fc2d08029000e) (w 0x1e01685310086 0x171c06884710a55 0x141c26486470c6e 0x65c0cf87df0f36)) (q (w 0x40c9805310ea 0x4d2032c5ef0bd2 0x336c00380650ca6 0x16842bf802d0a62) (w 0x14c01480370086 0x1c0238cdb1152 0xdc029802d0a62 0x10c2bf85a10052)))) (q (q (q (w 0x14c3c28028800f 0xa600385850086 0xb6329800913a9 0x10e00385850095) (w 0x6843e9811f0f21 0x20ac02188350332 0x2400385850052 0x2102000c0530002)) (q (w 0x86c02980370cce 0x197a000c03f0002 0x1e2e985d90842 0x209a014c363109d) (w 0x141c114863d0bda 0xde00086470706 0x29e455880151a45 0x87441a4015895e))) (q (q (w 0x10e12e81fa807f 0x2752023c0b30715 0x210444a86530fe2 0x20ca025c831006a) (w 0x1f72025c04b1482 0x234a029c00109f2 0xd62032c5a10b4e 0x20c40258835006a)) (q (w 0xfe025803e814b 0x20cc01f8b251081 0x142c60f403f814a 0x2f9a025c4170902) (w 0x32409740a58216 0x82442540ad80c6 0x13420340b3840e 0x114403e873f0136))))) (q (q (q (q (w 0x16fc15a80fe818f 0x34666e895f05da 0x1c643668309040e 0x3e41f18479092a) (w 0x524054876c81ab 0x2cc358818d025e 0x176c31e8a1b051e 0xd8c17286470a0e)) (q (w 0x7143a680d506c2 0x1f4c10387190e2a 0x13941848791092a 0x20c41f1853f08f2) (w 0x20fc00088390ff2 0x20b436b877b0d16 0x20fa054c0f91076 0xf8c40240d58002))) (q (q (w 0x560e2801481db 0x179415882710ee5 0x156426688970732 0x265448086df059e) (w 0xc9c346868b0d26 0x38c1c540fd8346 0x6440b1818e81c7 0x49615e838a823f)) (q (w 0x3f60d180fd0265 0x9c42ac8621059d 0x245a096c3930732 0x62c0c782ab0112) (w 0x1f541c54089811e 0x4d61a6838a811f 0xb120a4c1eb0715 0xb641c5414b858e)))) (q (q (q (w 0x59e16e838a82c7 0xe2a0b5c1f70715 0xd041c5416d866a 0x64616f838a831b) (w 0x3aa0d0c2e10715 0x39c1c540eb858e 0x37e06f838a81cf 0xe2a06ec0dd0715)) (q (w 0x7c41c540e581ca 0x7ae15c838a839b 0xe2a0f8c2c706b9 0xaec1c541f785aa) (w 0x7ce0f9838a83f7 0xe2a0fcc1f90715 0xb1c0c141fd83fa 0x80e1a8838a8307))) (q (q (w 0xe2a106c98b0715 0xcec1c5421d946a 0x89e526838a843f 0xe2a114c9db0715) (w 0x2b3c1c5423d9596 0x9561638afa8493 0xe2a05bc0b70715 0x2bd41c542599286)) (q (w 0x9c65ab838a84db 0xe2a139ca3f0715 0x2f341c5427597c6 0xac6449838a853f) (w 0xe2a15acc630715 0xb1c65942b98e0e 0xaf61638d568577 0xe2a161c2c71449))))))))) (q (q (q (q (q (q (q (q (w 0x1de41c542c593b2 0xb2e4c1838a8593 0xe2a16acd970715 0x258c1c542d79a5e) (w 0x5760ae838a85b3 0xe2a074c0e90715 0x1e4c1c542db87a2 0xb7e163835485bb)) (q (w 0xe2a170c2c70b35 0x8bc1c542e59222 0xbe616385b8845f 0xe2a182c2c70a69) (w 0xb1c1da43079026 0xc56492838a8627 0x9a218bc8510715 0x24cc1c54269858e))) (q (q (w 0xcd6498838a8653 0xe2a19dc4150715 0x25c41c5433f96c2 0xd0e27d838a8683) (w 0x104a02ac0550715 0x20f41c542c7858e 0x5a60b4838a869b 0x2942105c20b0715)) (q (w 0x7c00e848b0bca 0x22cc00088ac869f 0xd56078866286a3 0xd6631f86550c79) (w 0xd761a880351175 0xdbe10f8a150591 0x1ada1b8cadb0b99 0x144c66b431f863e)))) (q (q (q (w 0xcbc0f1851e86f3 0x2ee05d81588717 0x5664ca890d02e9 0x2420bac64f05a1) (w 0x30844604091806a 0xe9e5c888be871f 0x22da014c0291925 0xea61d3828b8516)) (q (w 0x6a43ce80751a85 0x27cc55384ed0d32 0x1fcc2c383f90632 0x182c3208bfd125e) (w 0x22fc4058467134e 0xe9c45b84d90fc2 0xe9e1d488c110ee 0xed614c81a508c9))) (q (q (w 0xe9c645838f117d 0xe3e45f83a90246 0x23021d3c75d0f71 0x22fc40583a902ea) (w 0xaa20bac833071e 0x38c0a342a9867e 0x15e02b8058871f 0x18e202cc37b0601)) (q (w 0x312c0d043a986f6 0x26b43368490877b 0x13c42df83e71202 0x58401082d2877f) (w 0x642010c69b132a 0x16bc691416183f2 0x295c497850f0a12 0x1fc441f8303065a))))) (q (q (q (q (w 0x243c4c28d228323 0x12bc4e58525088a 0x21cc41f41f989fe 0x184424084c885a7) (w 0xf1622e85d08783 0x1294292898514dd 0x191c0fc43d18bd6 0x20fc0c8883501aa)) (q (w 0xbc448080a881ab 0xb4c3d880371052 0x11e4048864707c6 0x441c88311066) (w 0xc0c41a803f1056 0x2a606a8a57107e 0x63a06ac4e50121 0x45c256419188a2))) (q (q (w 0x2a403741178906 0x3394511806680df 0x203432d86fd0cee 0x135420080410182) (w 0x10623384cb1516 0x1ebc3c886470029 0xc2c25785f91082 0x42c58839106e)) (q (w 0x20fc01f882b0152 0x20d44d38302802b 0x20fc000858b002a 0x1db430440158152) (w 0x13a4201843d017e 0x1c544ad86f30e9a 0xf8c29980910e26 0xbc401b8828807f)))) (q (q (q (w 0x2e441f187b1007e 0x20b441d830b00de 0x20fc000883908f2 0x20dc00a88331062) (w 0x5452b839b0152 0x1f4c06a8830802b 0x13944204037802a 0x136441a84af0bf2)) (q (w 0x1f4c41880a90b16 0x401b8833002a 0xde14d8015907e 0x208401fc3390029) (w 0xfe403803e80df 0x2a665782c30f79 0x68205fc9a111a1 0x141c3f941f9839a))) (q (q (w 0xa6e004885f0c9a 0x182c26182bb0c45 0x1c403588a08577 0xb0e149809b002a) (w 0x52158c2b10029 0x16dc13541ef83de 0xb5616a801485a7 0x28ba10bc2170029)) (q (w 0x28e419a43038af6 0xd42185c58306fe 0x155400088e909ae 0xce64e98a82866b) (w 0x1554000884506a1 0x12c40e581d086ff 0x1d603a80148737 0xee44a784e30021)))))) (q (q (q (q (q (w 0x12e21dcc6410c16 0x5d432085fd0536 0xfae066894c87bf 0x2921f8c46b1a05) (w 0x73400a40a581ca 0x8ee11d8014839b 0x232a1f9c1f90029 0x2960ba80a50966)) (q (w 0x394052839b0029 0xad429e40a582ea 0x521cdc4b10396 0xe9415a43fb8292) (w 0x232c2598b7d069a 0x5d4052839b0ee2 0x1b60368014814b 0xff6087839b828a))) (q (q (w 0xff21ffc5870029 0x521fec4b30366 0x7cc00a42198432 0x5d41fe88ca83e7) (w 0x12c41cd43fd814a 0x29408783fd0396 0x17cc11c40a582ea 0x101e125881687fb)) (q (w 0x104606e812502cd 0x104e082810f1141 0x52118c2310029 0x96419d42138426) (w 0x3941f9441589ae 0x29420a88b287e7 0x12a2052c17508ee 0x43c0a1804d07fa)))) (q (q (q (w 0x135466f404d82ea 0xed61da86cf0996 0x237437788f71abd 0x12b41ee83ef1496) (w 0x117c0f085f30796 0x9d40d0823911aa 0x144c2338015021e 0x13425888cb1166)) (q (w 0x17b411c404d82ea 0x8e65f58014821f 0x5c4bb812502ad 0x7e4371836d05e6) (w 0x6840ec810f0292 0xc2c46e4125802a 0x238400d845f0afa 0x29432980091166))) (q (q (w 0x52600a8125031a 0x5b40c6882115e5 0x49400a814910e6 0x6cc41082d68293) (w 0xaa4015807682af 0xe8457b8b9f028e 0x634410836d130e 0x52425b812502da)) (q (w 0xae0ab80a5091a 0x5400d84d7118d 0x2940158c050aee 0x52409283450676) (w 0x5b44bb80148057 0x4940158807130e 0x2f9c19489aa8057 0x1b8c092802b074a))))) (q (q (q (q (w 0x496470801a80ef 0x29424684b700ed 0x5401586490292 0x1de00d80148057) (w 0x192c0a4c2d70029 0x55e0e581230496 0x270c5c9813b0291 0x92c01583871166)) (q (w 0x231c03b41498246 0x2940a4857d0aca 0xc5441f407782ae 0x39446e857708be) (w 0x520a4c0770056 0x4960528149024a 0x496092807706a1 0x22b43f384e50675))) (q (q (w 0x1dc092800106ba 0x294246802b01c6 0x1f9c02280148057 0x1924091840709ca) (w 0x75c5e140778002 0x4961bb80a58c92 0x101c63380450fc9 0x52632481230002)) (q (w 0x48c00084070249 0xf2c3aa41259936 0x1c4c47b80150292 0x139409284ed11d6) (w 0x1de23c807709ae 0x1132092c3e701fd 0x4162598001020a 0x1dc0a4c47702e9)))) (q (q (q (w 0x1dc048814880ef 0xb420a4c8b500ef 0x193c0918001080e 0x22a20a4c0150292) (w 0xce20abc0771722 0x42038157008a 0x52400a86150246 0x1161c380771386)) (q (w 0x5c03bc1d10029 0x52080c101020e 0x445d4149846e 0x5b6214803882af) (w 0x6363c581a30f3d 0x7460cf81a50f81 0x5c0ebc2150029 0x1424287801083b3))) (q (q (w 0x85611a801483f3 0x632029c64700a5 0x15e4421418d83a2 0x8d600089b683a3) (w 0x7fa11bc5950609 0x4487424b970e 0xaa62bd8a9684eb 0xb6a168c64b13a9)) (q (w 0x15fc2d542d78c86 0x6062bf818085b7 0xd62009c01302d1 0xc9c0ac41698002) (w 0x86067802082b3 0xa1a067c36d10ad 0x15fc4b442878a1a 0xc16236869885e7))))))) (q (q (q (q (q (q (w 0x297a185c1ab06dd 0x32c1a74315819a 0x89c351810e8653 0x185c616410f8bda) (w 0x5400d85330606 0x357c446853b017e 0x11e460a871311ee 0x6e1e580910af6)) (q (w 0x5205fc2a10029 0x7b400a42278546 0xa86153801483db 0x5214ec29d0029) (w 0x1c400a407380e6 0x1ae035801480e3 0x52107c20f0029 0x7d400a42118422))) (q (q (w 0x8b6116801483eb 0x52112c2250029 0x26bc36a40158466 0x26c2119c533148e) (w 0xa8e47b83030c32 0x28a153c48318f9 0xcee03d822700e2 0x5a21a2c21712ad)) (q (w 0x2020b4c3850b92 0x5e4223817f026a 0xacc164408181ce 0x39e073816b067e) (w 0x43e2804510f9 0x17ac228873882d7 0x42c2898adf031e 0x26f441141798352)))) (q (q (q (w 0x1e9c1ad89fe82ff 0xd662df83c4869f 0x1bf4374845d11a5 0x18c02f876d0cca) (w 0x75c6e8830086df 0x10cc01785508743 0x14dc40d854c805f 0xf160368016874b)) (q (w 0x5120f4c02303d1 0x7bc5a443fd80ea 0x5a203c5af13de 0x2a22086c10d0206) (w 0x7f401c441587fe 0xa4c118402f805e 0x12aa0fec1e10073 0x1b46c541918322))) (q (q (w 0x1da20bc141028a 0x105c0838c771b16 0x24427287e31ad6 0xa140a440779152) (w 0x107e0fa82858476 0xffc084810718ee 0x3bc09c801b1186 0x1dc4548001118a)) (q (w 0xc04107824c820f 0x4e6424837b057e 0x25644ab82c103b1 0x52c16c89fc83b3) (w 0x91412088a9101e 0x26943af400d801a 0x154c6e183c30297 0x8ec12d825d02c6))))) (q (q (q (q (w 0x26bc3aa424587fe 0x91446183cb148e 0x814111806d001a 0x11443c8001118a) (w 0x41c45484790122 0x2f72006c8650482 0x283c21d824589a2 0x2874480876509c2)) (q (w 0xa6423584050dda 0x223c02e80750f3e 0x23142be83e3118e 0x24402288790002) (w 0xf2c3d7425b9152 0x89c461879f057f 0x96c0a4823107fe 0x446281d9001a))) (q (q (w 0x22a4048804510f2 0x83c2b4400d820e 0x283c276811e8853 0x1ae46c5890100a2) (w 0x1f8c6b5875f027a 0x10c604884e51b86 0x59c0b1813b030d 0x844028824d03f6)) (q (w 0x144208877080a3 0x2194223825b0862 0x11443c880f0852 0x22a400088c507c6) (w 0x146006810700ee 0xb6c15484390489 0x14cc1e585a10416 0x15dc1ff82931186)))) (q (q (q (w 0x5c03681490462 0x2314463888f0822 0x14445480910002 0x1d7c4cc88c280ef) (w 0x21e40a48dc307fe 0x11e4048825b008a 0x1dc02881071152 0x1dc02c886480ef)) (q (w 0x41c407800d00a2 0x6c6d28bc0801b 0x7bc00b88c30076 0xbfc1bd81eb0582) (w 0x231440788650602 0x1460f084790002 0x14cc2bd8bf70da9 0xc9c15788c3059a))) (q (q (w 0x1660f083fb03de 0x53c0a88375002d 0x111c03bc18b031e 0x240450784ed02c7) (w 0xb343f18d6b0d72 0x203c19382af09ca 0x23141f1804510f2 0x2f720b3c0910002)) (q (w 0x1814200843d0842 0x26b43b48a1d141e 0x1cf43a282e71202 0x6c1e586d50466) (w 0x7cc46185330af6 0x231c447805902ce 0x23141f1804510f2 0x22a404884790002)))))) (q (q (q (q (q (w 0x59e00681e1020e 0x61e6e18bc11185 0x89421483fb03de 0x7840b3886500a2) (w 0x4462880f001a 0x3608388a908f2 0x7840e681f5030d 0x22a423c8001118a)) (q (w 0x1460068073020e 0x11ac2988a3b09ed 0x10c3cf854d0786 0x8ec102822704ba) (w 0x15f41f183ff0292 0x1c0a021c001118a 0xaa42ce84e109a2 0xf8c463888f0b42))) (q (q (w 0xf2c2bd85330122 0x10c2148148820f 0x203c08388c307fe 0x1cc4548001118a) (w 0x230a021c051001a 0x10c14283ff020e 0x34002807300a2 0x3600088c51152)) (q (w 0x10fc24940439196 0x104400b4051892a 0x41e0368073045a 0x9b20b3c2170c69) (w 0x7341fd801706f6 0x29e24680a6830f 0x1db20fdc06b16d9 0x12f42554211903a)))) (q (q (q (w 0xfc43a422587ea 0x172405f824c807f 0x18ec31e83ad0c26 0x9340f7866a845b) (w 0x18f430980110b92 0x14dc004863b10ae 0x8ce15083ae8463 0x9160368073002d)) (q (w 0x17cc22780570449 0xe0c2538a7f0956 0x10c45b40578a26 0x8961e9840c8087) (w 0x5e2020c4890081 0xfec16c425b86c2 0x1e4038809c84bb 0x46c2eb801708b2))) (q (q (w 0x18fc56f85bd051e 0x144c0c98361071a 0x115405a8010813b 0x198408483b0816b) (w 0x1124295426d8a0e 0x13fc32187770c0e 0x9c08d8016859b 0x6e4046829d031e)) (q (w 0x1fc0458010804f 0x42045c09f0142 0x22c04fc47108de 0x17ac2288c7c8117) (w 0x28627f8adf031e 0x16a413c85bf19d1 0xa641f88c490722 0x6e60da826c831f))))) (q (q (q (q (w 0x24ea12ec25d0591 0x2332136c3610e02 0x1c400b4279964a 0xb9e27e835885b7) (w 0x1a17fc3c10021 0xa42d08ab30c0a 0x1a014c363064e 0xe3a003c4d10c32)) (q (w 0xdc11543758382 0xe2115c1c7075e 0x10ac2394039840a 0x1f4051842704d6) (w 0x10e02187c0871f 0x421d6c227071d 0x5121bec37d0b9e 0x55407543b1848a))) (q (q (w 0x440b980710c22 0x26e238807d0136 0x206c1f683770461 0x10bc1de40eb8a6e) (w 0x7cc2a6854f073a 0x28a0aac5371036 0xef60d5807d044e 0x23b21e9c2171815)) (q (w 0x46c22043f189fe 0x8661f7821900d6 0xfbe35387810cb9 0x8b21c7c38f0499) (w 0xddc39489871132 0x8c2116c64b0a0e 0xa7414842319036 0x17241098385011a)))) (q (q (q (w 0xe041fb8cb88427 0x259c17b42918482 0xa4418082fd0c7e 0xbde32f896c8523) (w 0x18921fac5ed0521 0x47402b43f78aae 0x4d609a816080af 0x21ba0b0c23d0739)) (q (w 0x3c45ec423d8706 0xb8c423866309ea 0x1ae03582da8853 0x111c10f83fb0759) (w 0xbf216dc009070a 0xeb608e800907ea 0x30821fac43b127d 0x4443e5832d093e))) (q (q (w 0x16d428841118012 0x85c11a89e90522 0x4e4120860b0602 0x4e41a983830012) (w 0x4e2088c0090222 0x2ff46108353093e 0x4741a24235865a 0x182c11a84bd00ae)) (q (w 0x145c08881230012 0x4464f983f680af 0x2402b826110d9 0x8f428983ac80af) (w 0x135c02b833510de 0x2ff208ec2e300af 0x68c1578a130632 0x10a42ac81ce846b)))))))) (q (q (q (q (q (q (w 0x18c3708695147a 0x1474477873700be 0x121211ec1a3019a 0x8d6066823506c2) (w 0x1b8434a842904c5 0x23bc39b805f00c6 0x68c06684670a3a 0xcc046838e80bf)) (q (w 0x54400b806b0586 0x5cc0b781fb029e 0x1e3c232807f0526 0x17c49f84370886) (w 0xed43d3860d0356 0x145c2468a130632 0x23840d180cd055e 0x4744238057046a))) (q (q (w 0xce00484cb09aa 0x3bc57e80190e35 0xe240fd86b1129a 0xd941578293052e) (w 0x10a202fc00906c6 0x267c0998d5500c6 0x1d9c37086950732 0x1fc0d5805f193e)) (q (w 0x110c19b878f0f4e 0x24fc21f860d086e 0xcc1b2823d09da 0x68c11a88e1097a) (w 0x145c2468123019a 0x47442384d50996 0xec2019c05708ce 0x6a408584b3020a)))) (q (q (q (w 0x234646861e80bf 0x2414982c303f6 0x5e4113831082a3 0x5bc00b821903f6) (w 0x144c2a48319037a 0x544263816f8012 0x58a0b9c5130a92 0x58e004807900fa)) (q (w 0x1b7c4e687330081 0x5cc1c880d30db6 0x15240b1815102de 0x1e9c6b685130216) (w 0xabc0ad848d076a 0x15c14187cb11c2 0x106019811d108e 0x31cc23481110169))) (q (q (w 0x144c0d4810b02f2 0x1f2c305804106c2 0xce00480330506 0x914020c1a90eb1) (w 0xca457e40b5820a 0x28f44ad8133136a 0x175c3b3875d0d2a 0x33419183890d62)) (q (w 0x34e1b183650346 0x7c00e81770b59 0x198c12985d10266 0x3c407a87610d26) (w 0xfac0bf86bf0d82 0x33415780d311fa 0x761b183650346 0x1e3a020c0750081))))) (q (q (q (q (w 0x144c3068c73080e 0x2429b83ed0c16 0xcc2cc845f0aee 0x102019c8b30506) (w 0x68c3cd87bd1916 0xca020c48d034a 0x3d433140338506 0x1bec0bf815f01e2)) (q (w 0x3140ce8325055e 0x1fac26c88b281a7 0x16d416f41058066 0x2ff432081f90576) (w 0x24000892f065a 0x41401983870223 0x41626b88b28067 0x546019811d91d2))) (q (q (w 0x5be00083830759 0xd8c14b80231161 0xe6417589df0ebe 0x1b843668a3d112e) (w 0x152a011c2af064e 0xf0c2cf88ab07fe 0x2dbc1ac85310a66 0x1d9c28e893f04de)) (q (w 0x22bc37b87370ea2 0x5ce2be8467110e 0x8c1c9825b0f79 0x5bc24381730dc2) (w 0xc9c000848d0a26 0x22bc1a884cd09b6 0xce426b8041110e 0x17ea020c03302a2)))) (q (q (q (w 0xd540bf417387fe 0x5e606682af07d6 0x7423281df1215 0x78c0bc831b0cbe) (w 0x235c584815f02ee 0x15f423388e51146 0x57e15780ab019a 0x32540bf8b9b0039)) (q (w 0x334157857d08ce 0x1d9c3b68a1e82ef 0xa5407882f70d62 0x197c00e84651216) (w 0x14ec0bb83230636 0x239445180cd02be 0x1f3200ec57d08ce 0x7402b405f80be))) (q (q (w 0x237c19c805f0346 0x22d426a84cb0002 0x7601981510082 0x9d2019c51302d1) (w 0x13fc292844507a2 0x22a4257864700a6 0x15e00e80418002 0x4bc00b80ef16a1)) (q (w 0x16410a805d00e2 0x1f0400088c5018e 0xaf43af86c10d26 0x47a02cc1fb0446) (w 0xbe41268447011a 0x17e00481ab08d2 0x6ac432800100b1 0x58c02f82270482)))))) (q (q (q (q (q (w 0x6ac289821b070e 0x1ac20f801680b3 0xffc02c81150236 0x1e7c000825f1186) (w 0x1d7c4ca86d90486 0xaf4289816f10ca 0xa0c10d83270f82 0x105a02bc01d00ae)) (q (w 0x15c25981a90216 0x86a02bc171003a 0xe1c3f184e50222 0x15c00e804118d6) (w 0x1aa02bc8b30083 0x89c1de80c7022e 0x5a02cc009001e 0x109c045807980f2))) (q (q (w 0x42046c06b038a 0x162404680a300fe 0xdf2046c06b038a 0x14b432185031a36) (w 0x6bc1e084ff059a 0x285c04e40f18012 0x4542e0833b004e 0xd8405080ef0da6)) (q (w 0x162402c886d0b32 0x1e9c0d784ff0782 0x3c4474832707b6 0x31c15340278012) (w 0xa4c0b1805f011a 0x9c176839101de 0x265448287610db2 0xabc61386b90d7e)))) (q (q (q (w 0x1e9c2c4805910da 0x1f2c066838707b6 0x3c44748327035e 0x2162013c4ff0782) (w 0x76c00782c10676 0x1cc2007c009042e 0x16629b80ef0942 0x53c1028a090315)) (q (w 0x89c0f7808d002a 0x1ae4482805900be 0x3c43682af184e 0xfb4293801100fe) (w 0x1e9c40d85370b12 0x3341c3802707b6 0x6bc12f88d5064e 0x13fc1e080f111d2))) (q (q (w 0x10446580570f96 0x27042b6400f803a 0x240e084b10832 0x7402088cb001e) (w 0x9e00488ec801f 0x23a402bc4e51165 0x744658501004e 0x3e020800f0fd6)) (q (w 0x21e200ec1c907f9 0x35fa013c87505ea 0x135c4564041853a 0x18e202fc8df00b3) (w 0xbf418085ed0512 0x242898bbc80ff 0x9c04ec6490672 0x9e2013c00f0506))))) (q (q (q (w 0x6b444e40c78c2a 0x5cc46182a30d1a 0x86c45480cd09ca 0x1f044628649018e) (w 0x3c000802710f2 0x2c9444140278012 0x47401380c7801e 0x1faa013c0271196)) (q (w 0x1bc474805780ae 0x3c6013800f1106 0x11d4005842b0b19 0x1ca41bb85e91886) (w 0x282088c64b1396 0x16241bb81110da6 0x13fc075864b1396 0x26a075c64b038e))) (q (q (w 0x19a40678185068e 0xa842c4846f10ae 0x2f1420087a707ba 0x117c1e588030dde) (w 0x22cc06680eb11aa 0x3c40e3854508b2 0x23a43e584ff0c96 0x9c007888300de)) (w 0x9b8012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,207993875794555024665588318212),(3,61147023364829247759836055704600707116),(4,163),(5,1031444175261311109),(6,1121519462786007127),(7,14428938293),(8,14631420108),(9,8191075030988949168180),(10,127555161342116),(11,9798992004),(13,463926292795531286),(14,1013428673683046545),(16,126032730542822310992363525),(17,589389830844690020983135183968880331849753),(18,1121521665903616084),(19,123159731961909),(20,2329668603827814026826704706598816860302186531588074151940),(21,12953264180),(22,136904298733725),(23,567044849865560249573038923828),(24,1613965),(25,1040454673654874287),(26,16979255381),(27,12953460911),(28,90169080684583),(31,139103321096256),(32,788217905451991176),(33,123159664394264),(34,16711688345),(35,9445602249538553389108),(36,104465886683271),(37,126458535805143),(38,74960337481010839531733044),(40,1540278906820091926),(41,16711950555),(42,671110017394835484),(43,16644276349),(44,126452226637921),(45,63173975052245038164770949),(47,138553900974177),(50,812186593374775213263990423622),(52,9482563288931134218375),(53,9799082121),(54,10268778631),(55,139104865755329),(56,9731907717),(57,10268778629),(58,10268844169),(59,549702807765550169408197017732),(60,707145415577936006),(63,9445768906916035485846),(64,7047385905618480046132),(65,8707800064226497896581),(68,557140121031258947366996328593),(69,557138910629564697202163515527),(70,74961702832821664457310353),(71,139103321694260),(72,8322211925),(74,8301967182757513920662),(75,999895335282360465),(77,136353871495221),(78,1135044009725010017),(79,123709689569425),(80,8486515702032804085910),(82,9187478453940257046688),(83,139103254085719),(84,85772107948053),(85,3800277004653611393031),(86,1261037034399776773),(87,1000349550337225756706098249781),(88,8191210156572640805006),(89,17614360242809067532637432951517421589),(90,1121515068900745369),(91,118208037281844),(93,3468379716619109343251),(95,12953460909),(97,730469250420861735095045865478),(99,139104865673269),(104,1961826273267378522327642869438075334553157143582493491222),(105,2150185511193899100390641312702489),(106,5839167517),(107,10268893316),(108,886461786031288140784654999584),(110,84122639949876),(111,86321663205428),(113,86321931657268),(114,84122639835188),(115,7637690725925622161460),(116,1139500876215558196),(118,124832438029156795909070902),(126,1393940871747516479141375800033539079272562696),(127,309517049491862665987245850668),(128,972865490711142548),(130,16644022369),(131,128103373414452),(134,100615582834820),(135,1130499174854459444),(137,100615448477828),(143,8191210138977971642510),(146,20771337624599242956818162931229638700),(150,3568538477255042852988783921808678113652244500),(154,8449410521610939695156),(156,100616857993366),(164,127554490237064),(165,309510702520584188195590545428),(170,138553969123380),(171,136903559790678),(172,15385147566805177770004),(174,9445872498501812912180),(176,8560320677880999878708),(177,8191075030989150494861),(178,31435023104301719850483720),(179,127008962560183),(181,136896043286552),(182,63173937978606307440132229),(185,17181909221),(186,14362550358),(189,3800421137435417001991),(190,68007870329103000978653317),(191,8194355942810861777646657288273940),(192,1878069770868924476),(193,1135012671898484789),(195,824249452390924340),(196,549711270947254737214635131022),(198,1008889889078911009),(199,33618105948001329859426420365903068478177423056913),(200,69521425955105634350530710),(205,5756068777312087449624),(208,103365100077108),(219,9445602264933461147793),(220,126458938187929),(223,126456722956352),(230,11074052148),(231,14905446628856175190060),(232,1612345298226176079),(233,1121518365959446678),(234,548888),(235,12282290311),(236,12282151044),(238,2535563669437338959749374388781060),(243,1315079681447600132),(244,1315106069726666773),(245,12282388532),(246,11611185285),(247,15369347237),(248,9298010295745312423989),(249,15369281588),(250,15369281669),(251,103915862532148),(254,91268592312357),(255,139102583488540),(256,309517654655852330344134361124),(257,139100905775156),(261,1878069770868924468),(262,1153060609606262836),(263,12282355879),(264,119998505633616957727252489),(265,15503581329),(269,138555176222816),(270,103366375276596),(271,851275997957562420),(272,1022615852926019911180568018966),(274,262470492037476332793661702193),(275,11879686289),(276,1139514621251829812),(277,9445746381771072880797),(278,8523409178083716235417),(279,8301741982433502363700),(280,9445773423162194247870),(281,1153027620230922385),(283,1711473419906539573),(284,16711983320),(285,127555161325704),(287,864775251229179968),(289,1441187618913198097),(290,10268852361),(291,26297272838395678129823769),(292,124805576818740),(293,1139547610023165980),(294,102266259734690),(297,1657385142991847469),(298,1135011021691519029),(299,1657381842846064677),(300,16980123700),(302,783715406141661236),(303,4612140928723359014937),(306,67101360440841615252308116),(307,136901479833684),(308,76171071257191676256616501),(310,8377269059614168739799780869791799),(312,14429904948),(313,1031424931592904756),(315,1000349247404609903721661693974),(319,105016045478050),(320,68009752131199995640807559),(321,16980582615),(322,8560325178182092259462),(323,1035948323570450589),(325,123159664631894),(327,16040902799),(333,16980386006),(334,11879702673),(335,1031422181739896884),(340,3984960646214528458837),(341,8302034751047588880529),(344,125906363514932),(345,16778911919),(346,7969961801733610037300),(347,9335174022963137814628),(348,1031424930250530868),(351,4612149944720049053713),(354,6752192925954107408407),(355,623989788961509411202207416373),(356,783720904035377204),(357,103364630306868),(360,123708011462813),(361,623990696098668047984193994892),(362,125906699345972),(363,1139536614906937396),(364,6420205617060791918644),(365,67706893275317652606222388),(366,139098758209588),(368,9334737104521325355032),(370,1139547607204642868),(371,4103756365176978314007176140495918689687846918),(376,12617964804669589348377),(377,4612140935872332218436),(380,623979814585573784367605579829),(383,1013428127484444829),(385,1603340847884836949),(386,436900845264011281),(387,59243416400315122732539956),(388,31435871731111196889497625),(389,6420196607112154062900),(390,123315045764145495258267714),(393,1878101107352944693),(394,3210116308882340356121),(395,86321663098932),(398,435607954788752551008007783661828038639622),(399,15089999660526313381934),(406,139104932839586),(409,58488567378209362856227501089109360644),(410,16913326177),(411,3837238055041308459025),(412,16912711777),(414,138555177050236),(415,137999716352052),(416,116009483796532),(417,138546787024920),(418,15503646870),(422,103364361871412),(423,12102181084232870838297),(424,835668),(427,26296350433634148407255060),(428,1657384043480408143),(429,136349105725449),(430,139103657705574),(431,26296424243129542303227924),(435,140754468397151),(437,869299743725289634),(438,106115691282594),(439,3657466509564589082139235100140513023316082697),(440,1076486768604668082),(442,8302007697010741805108),(444,118761685827737),(445,105015642783906),(447,15503425633),(453,563006585048571949),(458,11806208975238779371537),(461,972865490711134343),(462,1044961022799282325),(463,15827698275141298602004),(464,1116997173474549892),(465,77378373745326065200660625),(466,129757876101284),(467,1873566171241390097),(468,9445858996500299088034),(472,972865490711134354),(473,32039855016569794759639046),(475,423386195876323335),(476,139104932896958),(477,14499438108649850052614),(478,936843840786145416),(479,15237479035876695269455),(480,123709756727453),(482,84122438541444),(484,1022637608204319197534605467673),(489,15503646898),(490,11953940565911451246596),(492,13691822212),(493,292766962805800977),(495,139104932773974),(500,3837386685925652897799),(502,1044962122311327951),(503,983018086707139712522848878596),(504,139103322169506),(505,103364361756724),(506,7464189208867719813356481008910384),(508,1153060609606844625),(509,11611185204),(511,16712016101),(516,122609909522578),(517,32039855025580842439712786),(518,15053020595190753755202),(520,90170222338100),(521,1117010915356762244),(522,136904567349401),(525,8376892688969767052951997208797193),(526,1139534415212847257),(529,180326886907974),(530,13577299091389214728261),(540,1873556825593995332),(547,12819202210),(552,15436669071),(555,37783433363963737478234150),(559,16644866153),(564,999901932352151702),(588,436896997912608790),(589,15385147564608570490916),(608,136349710737540),(610,3800466180030907809814),(612,1126023616599310493),(617,13208337187768711438383),(627,262472305868963647901279993884),(635,1477237308465479748),(662,139103322169534),(668,15436906723),(671,1261043631469543441),(676,122056328028307),(685,108211478923908868997890135),(687,16980574295),(688,13208337187766832455727),(690,6510272597),(693,19647332212727234408218646),(708,1117016417277452433),(716,16644882537),(718,32644834507279763107266628),(731,138554371768524),(733,138554371571884),(738,1153043561941565590),(741,1126021966526398639),(742,131407076245678),(753,25388807397082652290990086),(771,139104194666711),(772,14610384314611207356482),(774,139102919516317),(775,1540282755446136851),(787,57430728741723228793978967),(789,12101532543344930578500),(792,140754267414711),(811,1751936540138848260),(812,31133049881308641494245398),(813,1769950938648330244),(817,1823994134176776196),(824,1445714860993806384),(829,3481873),(830,1751958533056086060),(836,124825649627337670324174870),(839,3449113),(841,3514649),(842,3547417),(843,3318043),(848,3252517),(854,14352044320389790793794),(855,14499618272979467206722),(856,1783483730447679532),(858,1819512527466643500),(865,137455665160287),(866,819740902477701174),(870,3547447),(871,436900845264027665),(873,136353871487108),(880,3547457),(883,3252549),(888,11474266673745844420628),(889,3481929),(890,2941257),(892,14942340130748496445506),(894,14610298737421724516418),(895,59489890207579535826670932935758250000),(904,123155772317781),(925,123709487784083),(928,108211479504873220928684119),(929,3481957),(932,6247229765882061438279230744051718),(937,15101264065),(938,1603350193733673028),(939,140750441906333),(943,11363757335096324431892),(944,3481969),(949,8191340761509778399374),(950,1787965337627672585),(954,58488181990140648147624760305525473312),(967,136354073264332),(983,4612149944718908203025),(988,1657393389127606289),(989,4611978784842451255318),(996,16644562998),(999,111527465611576749402406934),(1000,8377269058707474375088808988762134),(1018,8302034751047588905101),(1021,15053020599039514230850),(1023,1540287703248429078),(1025,15385147564608570695700),(1026,1022627332334852472087108960310),(1030,14647097636781151133702),(1032,1540282755446136839),(1036,1040435979809603719),(1037,15638257893),(1041,122113314174702019414515744),(1058,136349911621717),(1059,1491011),(1065,1010265461440143036156815343645),(1066,139102583455768),(1070,463924094242054211),(1071,16980574422),(1088,1531279404348096532),(1092,14648255077280829849604),(1093,1153045213624926303),(1096,4612140928723358785553),(1101,14647106643980540108804),(1104,136349240836228),(1106,202317321011297),(1129,812186592599971418776158175302),(1133,123622995615119366364069913),(1139,1387177408666705956),(1141,1540287703718486098),(1145,1026906485336866901),(1146,1540282755446382614),(1147,3416421),(1149,84628017354219986402648089),(1152,3383639),(1153,15089733919008555704326),(1154,3383607),(1156,18740379584583234373206036),(1158,3416445),(1159,1153058958997176526),(1162,10330568524683647590420),(1163,927853683961716870),(1164,26297272838392927807021076),(1165,1044961022799651021),(1167,1396149973036736534),(1168,17181941996),(1172,139103523487844),(1173,11363757328498918924313),(1174,11363568183911840456729),(1178,12101532542244747419653),(1179,12618036868861837647879),(1180,16912449632),(1181,1022571721747150195295640870967),(1182,141303955292224),(1192,17247993920),(1193,1121519466880442520),(1196,12282380438),(1197,3416405),(1198,11806479192865823432752),(1200,72241545438258660578295840),(1207,209464146591841),(1209,999917324843245639),(1210,707149264204234888),(1214,3023207),(1216,262470492037476332793191841836),(1219,140750441808025),(1220,986392782536122518),(1222,9445872479810987868322),(1225,136349911851093),(1226,3416373),(1227,15237402456538739040278),(1230,2924885),(1233,3514709),(1235,16980582632),(1238,3383655),(1241,84122774044756),(1244,215421214167891416914290016281),(1249,141303954964544),(1250,16913186940),(1251,7969714102104837128325),(1252,19647258394216945212899348),(1254,3449161),(1256,31435650401713008331194376),(1257,10470006881),(1263,1387141674270367780),(1264,11990861078954968186946),(1267,136901479268376),(1268,16980476092),(1272,1396149973036736550),(1273,1139514621251829917),(1277,3514711),(1278,1008892086827352149),(1285,117661570228358),(1292,28412966863738020437475350),(1293,1711436586065338413),(1294,3514697),(1296,1153027619291414685),(1297,1585320401457127441),(1300,79170474549257),(1310,3547445),(1314,869298643609600157),(1319,14698561693),(1326,1531332180906229780),(1329,26297162157928486757777430),(1334,140754468847806),(1338,19647258394216945212899336),(1342,272378244514514778272773226518),(1343,137454927200439),(1348,136904768675993),(1352,1153027620096721041),(1353,85770296369236),(1360,15237479035876493942822),(1361,139102583701558),(1362,8560329705974331129990),(1363,15906668685),(1364,77378373722804218773110941),(1373,309511307094160943655860510740),(1378,106115154460838),(1386,13208364209916567281702),(1391,9224407986827613700246),(1394,137453853196399),(1398,11400479697451006214164),(1404,1139516821281816738),(1406,14647012062339038109700),(1410,1121520015158804504),(1412,1135032458745126981),(1418,3023129),(1419,1396163717401862163),(1420,1396149973036507155),(1424,8191322747111268819079),(1426,16980304065),(1453,13577366645385034596400),(1465,1585389670891126816),(1466,15089828501747556081668),(1475,139104932864215),(1480,16711950489),(1481,16711876801),(1486,196819494387791),(1489,972895727750684820),(1499,272378244514564324466885181462),(1505,1126036810940031166),(1506,1477237856945774609),(1512,1387141674270367764),(1516,10330613566177009647636),(1518,32040076422541273222185026),(1520,1153043562142892182),(1524,140753462108350),(1534,16980582588),(1538,16712007873),(1539,11806353092076257116189),(1546,1540287703248683030),(1549,16712007905),(1552,16980582616),(1553,139104932782233),(1555,93091900179186579986096153),(1565,140752589553824),(1566,31133566489222998084861974),(1569,140751515803838),(1572,1657385142991724561),(1581,1153045210403168337),(1589,16711950551),(1605,1121515609998917656),(1606,1116979029519540358),(1627,119687567288493311217205314),(1629,15089819494548301324294),(1632,1126036812013772990),(1669,1711436585125814331),(1673,227056332455986),(1675,1153058958460068023),(1695,59485103004315634016718714480590684226),(1705,435612606965043340591911241923478046261254),(1709,1540278906819895303),(1743,1139548158437064877),(1752,981897979001675909),(1764,309517049491862665986910101510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2455480bf06d5 0x3ae2578238819f 0x9e0138c6b0135 0x104a04dc0c711d1) (w 0x2e8c01340c780e6 0x232c082809a81e3 0x3234209839a8137 0x22cc27287eb01c2)) (q (w 0x23a40e584b101e2 0x220c013809b083a 0x136443a409b801e 0x9c04d804510f2) (w 0x2d43ec40f1801e 0x11400784b301e2 0x26c63580270136 0x9e004836c801f))) (q (q (w 0x288204dc0090499 0x244f940b58012 0x446004821e81e3 0xdea08ac0091489) (w 0x2454841178012 0x4760048af88237 0xe8a0a7c0090451 0x244c641518012)) (q (w 0x5a6004826482bf 0xb620b7c0090591 0x2416b41718012 0x5e600482d082ef) (w 0x111a0c2c00905c9 0x2413f41a58012 0x11e0048046835b 0xea20dec0090615)))) (q (q (q (w 0x2419641c98012 0x43e004810e83b7 0x6da052c0090149 0x2403b41b78012) (w 0x77e004822a80ef 0x61a0f1c00904b9 0x2407341878012 0x206004808081cf)) (q (w 0xfc209cc0090271 0x2411641f98012 0x7ee22d862a8013 0x5140a080db0489) (w 0xd2c327875681b7 0x8563b08252828b 0x233a10bc64902e5 0x77a10cc57d0afe))) (q (q (w 0x2182067c1c7019e 0x6d40c841c784ce 0x13da0c8c10b0a02 0x26b450e875b084a) (w 0x23a210fc4630e9e 0x232a111c00f10be 0x22cc25d84d70ea6 0x88e441800f0446)) (q (w 0x21604285b30869 0x214c35480ed0e55 0x1db45ba8663196e 0x3dc079816500c6) (w 0x68c062865909ba 0x3f2031c3e308ce 0x32dc206876d1206 0x22ca07ec4cd09e2))))) (q (q (q (q (w 0x59600788bf0aca 0xeec0ac86ef0845 0x13cc5ee87210b4e 0x5661f183e9097e) (w 0xa4c14c808d0f4d 0x59e5058166811b 0x309a114c6710731 0x244066886d15da)) (q (w 0x59a115c00f117e 0x235411583831032 0x3c45f809104be 0x3e43e4818a82cf) (w 0xe0c143418b81de 0x17cc0c5822b02ce 0x16242378a4f02a6 0x12ec1ed85270f4e))) (q (q (w 0x6bc2838327019a 0x88c3e584e50fd6 0x3c45f88b30122 0x12420b3c1651196) (w 0x1a2c4ca8901125a 0x1ffc167418b8d1a 0x1a3434589951202 0xdc08a412f825e)) (q (w 0x7c205ac0b50eae 0xeac14780bf0162 0x6cc31e8987016a 0x16fc4f040b186ee) (w 0x1962ec85d700ca 0xeac1d780370239 0x2fe06a88b2806f 0x198c01084cf0299)))) (q (q (q (w 0x183c408869706c6 0x1b844808823180e 0x147439b872d0e56 0x86192819d08ce) (w 0x45630788110bc5 0x72c00485070161 0x220c03781670c96 0x220a004c1651196)) (q (w 0x1cc26040b182f2 0x2fc3f5411d8282 0x14205fc00f117e 0xd8c07f86b11136) (w 0x536048847906ca 0x5344f8803912b9 0x268c36c848b079a 0x93c0f789051202))) (q (q (w 0x171435c86c1132a 0x11e405c81370ebe 0x356c3a440398122 0x24144808995162e) (w 0xabc4ae86d70db2 0x8c42e6414d864e 0x5341b08be91886 0x5a41278153011a)) (q (w 0x152423c8be10b8a 0x24444f85070a56 0x21b4004800f117e 0x232c05f81c11166) (w 0x6ce29d816702ca 0xb3c6ad80c11aa5 0x24144ca89fb0dae 0xabc17686c70d96)))))) (q (q (q (q (q (w 0x72e048832708f2 0x310c02d842d02d9 0x13040fa81cb06c2 0x14ec01c81b301de) (w 0x152412281c10a56 0x594465889f0a0e 0x2400788bf11c2 0x59c05f88b310da)) (q (w 0x18240f283ee8073 0x10e410084f71ab6 0x168436386ef0e26 0x235422f83cb0302) (w 0xabc29584590072 0x141c23c80bf0382 0x594465889f02ce 0x22fc048832711c2))) (q (q (w 0x22cc4368009001e 0x1b6414c895c8073 0x1d7c03489950f4e 0x148c0b380b9191a) (w 0x245a034c1651196 0x1dc04a8083000a 0xb1c0d2809b0062 0x54c046814d049e)) (q (w 0x11a4034826902d2 0x7041c381cb01de 0x1524291847910be 0x227c0b385070072) (w 0x22fc04881651196 0x22cc4368009001e 0x29740424069817e 0x24c360878f1346)))) (q (q (q (w 0x47c3af80771312 0x2e40708c8d026e 0x24423c81670382 0x232c283800f117e) (w 0x93c07f409382ca 0xd8421b80950136 0x1da04ac36306ca 0x52a03bc083010a)) (q (w 0x93c01d86b1101a 0xc400582f91142 0x2543c780770786 0x152423c84691312) (w 0x9a41b183650a0e 0x14ec03483610126 0x244470889f0a46 0x70443688b3117e))) (q (q (w 0x594465803902ce 0xe1c007885f017e 0x2f74444400b8012 0x138426886091202) (w 0xc6048875f0d72 0x11e4157817b1b91 0xe9446e40778122 0x227c21b803100ee)) (q (w 0x3c45f88e102ca 0x20e459886d0012 0xc435c890100a1 0xc604884790ebe) (w 0x1ac2028c1f50749 0x1c5422e85bf042a 0x5ec60a8077101a 0xc402888dd0b32))))) (q (q (q (q (w 0x2c07784c10032 0xd941b1809304d2 0xabc29d806906c2 0x11e442f81c1070e) (w 0x232c44f80390a46 0x3c45f88e102ca 0x2fc459886d0012 0x226c018400b82ce)) (q (w 0x18246ad81e5101a 0x168438984390402 0x235422f83cb0302 0xc9c23c82af02ca) (w 0x238400788bf0122 0x16a40e74039913e 0x110c14c85d512ba 0x1a740bf8491034e))) (q (q (w 0x226c33183b30816 0x122c1e6803101f6 0x24043b089a30db2 0x1afc360899509a2) (w 0x32343af803b0d72 0x56c15781650172 0x48c048832708f2 0x238400788bf02ce)) (q (w 0x1fd40b64031913e 0x640fa808300b6 0x9a409f80ef0982 0x149c12284590062) (w 0x2fc0e083870a92 0x232c0b3850710be 0x22cc01c800b02ca 0x26436800f0012)))) (q (q (q (w 0x232c08483450371 0x260b3800902ca 0x14a429784f9013d 0xc620785cc8017) (w 0xe6474806f1105 0x40b580f910d1 0x5ac47d886880a3 0xd24013405b8002)) (q (w 0x2f0a013c0370236 0x1a541b0873716e6 0x14402d80c51212 0xde1c3860b05c2) (w 0x3302028c60b0d85 0xddc48089ad0e82 0x15f4028851d0e56 0xde233860b006e))) (q (q (w 0x1cac40286950185 0x147407980f70e6e 0x1b0c1f1857d098a 0x401b87b510d2) (w 0xde23388470c16 0x242446783610771 0x21f406280d301f2 0x442388d905c2)) (q (w 0x843db4051806e 0x13b426280f90f8e 0xdc423805103b6 0x216c2be806280a3) (w 0x14443587b510d2 0xf7c4238001006e 0xd7201bc00f0012 0x146004800f0002))))))) (q (q (q (q (q (q (w 0x106c0b9853310f5 0xd9c28e89d10e56 0xb8c32087b710e2 0x19041b3405b87c6) (w 0x19d41ca806680c7 0x7c536865706c2 0x13dc23f892d0b7a 0x26b44e688eb0ab6)) (q (w 0xf43708a3d1202 0x274439b872b0e5e 0x18c28e885d098a 0xf8c2be805b064a) (w 0xf7c233895300a2 0xdc00780090c82 0x66c01387b6806f 0xdc0c98199033a))) (q (q (w 0x76a013c0090c82 0x7fa01bc4c509da 0x21d2013c027001e 0x3c1ef8045006a) (w 0x22bc01040518012 0xd402881db09da 0xf7c013812303aa 0x3c5518009001e)) (q (w 0xd4013826703fe 0x29c004800f07be 0x86004800f07be 0x1fa013c04510e9) (w 0x16f42298bb701de 0x189c2f68d171982 0xc3c2e681c880a3 0x6dc12a8515054a)))) (q (q (q (w 0x16e0a880a5075e 0x8ca031c0210671 0xd8443c879f0c92 0xd7c32c8193032a) (w 0x446280f906ae 0xdba033c331018a 0x2b54095847f043e 0x1a2c3768a7d08ae)) (q (w 0x2b1406a8689040a 0x17b430185bd097e 0x74c68b863d01de 0xf8c062864906e6) (w 0x1a627683310afa 0x29fc1ff80310b6d 0x1ec2f6823b04d6 0x90411381ed00e2))) (q (q (w 0x409c81d912b2 0x196419b80ef0f3e 0x13b403488790306 0xf8c06288c7111e) (w 0x219400088c50afa 0x1f8c010821b00ce 0x240078043116e 0x14cc028403180c6)) (q (w 0xdcc32483e30002 0x14410b88c280a3 0x4462857d10f2 0x24aa028c06710ca) (w 0x201435c82fd055a 0x2ec07780c30706 0x14432c818b076e 0x23142be83e3111e))))) (q (q (q (q (w 0xc403388650002 0x22dc3f180210436 0x18c004800f0086 0x19241b9805a8063) (w 0x65c0ca88790f3e 0x19c43280310326 0x10c45b87e30436 0x4007802100c6)) (q (w 0x9c3de40218012 0xc627288a6804f 0x2400783df1182 0x144048803e80a3) (w 0x2401085170436 0x11f42df84f280b7 0x305449d84970e46 0x21f41f1812f0422))) (q (q (w 0x24041af80f9037e 0xcc40628bd10d72 0xf8c2be826c80c7 0x3540318653115a) (w 0x45e8835f0d72 0x18e19880c50a2e 0x211c03184e510c1 0x84028800900b6)) (q (w 0x24401f821a80b7 0x35401240638a2e 0x24007865302e6 0x1a6323817280cf) (w 0x18c03384e510e9 0x8402d800900a2 0xf7c01a803e80a3 0x2428b800f0436)))) (q (q (q (w 0x16e0ba87be807f 0x2402284e50f79 0xfe0108051007e 0x840288b050011) (w 0xc410d403f807e 0x145c004800f07be 0x3541ab88608063 0xc40cb80c5064a)) (q (w 0x9201fc03f0042 0x3c06a805180d2 0x8401f80310012 0xfe5c887bc8063) (w 0x16c010800901aa 0x2602018c00f0062 0xcbc103876506b2 0x138426886190642))) (q (q (w 0x3e41238a63073e 0x15f41f18479055e 0x13443a58d3e80c7 0x168440182a909c2) (w 0x15f40b987e50a66 0x1f9c3f487db0a2e 0x1f7c05486530002 0x1f8402281ff0fda)) (q (w 0x86a022c009001e 0x8400485170496 0x9b435c40678062 0x1f92037cbd106be) (w 0x1c63ef825f00d2 0x3bc3d7801d0f19 0x8e43f2801b0796 0x1f9c03887ab096a)))))) (q (q (q (q (q (w 0x3c3f087df0002 0x1143ec80670012 0x30ea00ec0310042 0xf7c4604021813e) (w 0x22d40a288748063 0x240188091003a 0x3c40af4045801e 0x1b3c37f4067853a)) (q (w 0x26b455089cd05d2 0x15f4395872f1202 0x7c32d407188ce 0x23ac35284f708fe) (w 0x1cbc48080ed139a 0x274428e803d0e56 0x7e233857d07c6 0xf60d4810101b5))) (q (q (w 0x22d4000803706b9 0x3c00480310122 0x8e401240378346 0x3e4551807b8972) (w 0x48c45a8045006e 0x2401880911152 0x7f42a14037801e 0x10142cf805d0bb2)) (q (w 0x1bb439e875b1242 0x14cc61e8221040a 0xadc2bb83e308ce 0x190461089a702e6) (w 0x22d4000835d0c16 0xc404881c7055e 0x28a03fc009001e 0x1e6c1fc807500ce)))) (q (q (q (w 0x226c65b80711446 0x14cc2ce83c7079e 0x2484494859f154e 0x119c305864102e6) (w 0x1fc0d483e30afa 0x22bc000835d003a 0x22d442a81c7110e 0x2400780310122)) (q (w 0xc404888a9006e 0xde022800f0012 0x2401b829b0679 0x192405a4037801e) (w 0x21dc033c01d008b 0x1312038c00f0012 0x19c004401f803e 0x1d8426683f480cf))) (q (q (w 0x1fe14c82430dba 0x7a041c96f046d 0xcca00fc4c501f2 0x1cdc06480bd126e) (w 0xc9c01183570e32 0x25f41ac40238346 0x1012042c57d03a2 0x1ae4376875f024e)) (q (w 0x56422e85bf0d12 0x24e2be83e301f2 0x100c374838b07a9 0x49c4818029080a) (w 0x2b43af89df071a 0x24343798761123e 0x1c543668695147a 0xfa424b87190e26))))) (q (q (q (q (w 0x15f41f1832701f2 0x2f426d80fc8053 0xc9c15783570156 0x7a447340958346) (w 0x4b42b08369052e 0x26b41c983991046 0x1bdc37686e1147a 0x1be419383e311a6)) (q (w 0x1a8437386af0da2 0x13c427784db196e 0x454167409b88ce 0x1bb451e890113be) (w 0x1ab2051c2af0dee 0x194372875b077e 0x1961f1846711a6 0xda053c65303bd))) (q (q (w 0x21ea054c00f0516 0x740048239008a 0x11600781230972 0x2d202cc0591189) (w 0x3e400d88751386 0x2b603d88608157 0x334181899d1101 0x3c05580ad08f2)) (q (w 0x1642d08123003a 0x401b80a9008a 0x135c01340458012 0x2400780450086) (w 0x17c4624027806e 0x221c04d801e808b 0xe1c26b81a30106 0x8e446140598afa)))) (q (q (q (w 0x430a804500b2 0x2b404a802280b3 0x97c45788871152 0x11409184b900b2) (w 0xa2c30a80090002 0x8e0078037004e 0x1854004800100bd 0x3c0118043006e)) (q (w 0x75428d809a808b 0x1ae447340598afa 0x1ab433e81e1077e 0xa5414b86e50476) (w 0x17403288d30526 0x28c266840509b6 0x279c1ff886100b2 0x15f40ea83271156))) (q (q (w 0x20c26b846707c6 0x56c00483870afa 0x10c01b8027003a 0x114007802300b6) (w 0x2bc1c5827680b3 0x1bf437c82af1136 0x941e783c710c2 0x135c042859d099a)) (q (w 0x2400783e308ce 0x20c29985a10a76 0x16401b83870af2 0x10c0ea8027008a) (w 0x8e007802300b6 0x76408c811303b1 0x1160338874804f 0x33c1b0831510d1)))))))) (q (q (q (q (q (q (q (w 0x5ac43e8653014e 0xc4c03140598002 0xb8c17888470e26 0x17606683e308f2) (w 0x16402e802d10b5 0x1c4004801d0046 0xdc2022c037008a 0x14ac31e85ed1886)) (q (w 0x191c28386310706 0x17e0d780598002 0x2400e8023008a 0xf4070823e808b) (w 0xb43db84b501b6 0x2400e8023035e 0x1a4004402d808a 0xb412f88b90046))) (q (q (w 0x5d43df88a7006e 0x24c014403d801e 0x208c13686d68053 0x2f433180291372) (w 0xfa4323806f0192 0x221c45783270a2e 0x445683e30afa 0xa402888608053)) (q (w 0xb40118009001e 0x21a2007c03d006e 0x6bc02c80cd1576 0x843ca40298002) (w 0xf6c3238053035e 0x17c066832700ba 0x74004800f0052 0xf401b802d0046)))) (q (q (q (w 0x8c01f8008801f 0x2c3d14029801e 0x233c0c0875d0f72 0x12d40e086470472) (w 0x2e19380010f8a 0x1b6422c818f0dfd 0x24044d686f30ec2 0x1ae435f89950a56)) (q (w 0xc9c3af84e109a2 0x246a01fc57d03aa 0x10dc48780110bd2 0x41ff86090a56) (w 0x191c01f880d00a6 0x5ec0ea81af0a0e 0x1822022c479055e 0x1143e185a1010a))) (q (q (w 0x141c323803f101a 0xabc0bd81d5035e 0xb9c03b403f88f2 0x28f43b0875f0182) (w 0x3bc24a87190e2a 0xfc25a81c101b6 0x75419382af02f6 0xfe1f1857d08f2)) (q (w 0x8e4077801b10cd 0x1ed425a81c101b6 0x344c3bd8236808b 0x11e41c382af007e) (w 0x5cc15f87c2807f 0x7040e2878b0c8e 0xaa462d859c80a3 0x15f42d085330796))))) (q (q (q (q (w 0x9144e3405987c6 0x12d406d8103021a 0x191c0b980590f86 0x2c01f804500a2) (w 0xb401e800f0052 0x2400e80370046 0x2e3e889968013 0x892007c20f05f5)) (q (w 0x762e885d308ba 0x269a011c4db0619 0x6b4024402987fe 0x560eb80150292) (w 0x1464011831f0451 0x5c03982848047 0xde05a8338805b 0x4201ec1610341))) (q (q (w 0x18340d2816f0b96 0x16bc28980090c16 0x24445f89e90b62 0x2447482031166) (w 0xfe08288b3108a 0x11600480290685 0x52413e81e31525 0x1044016806d0476)) (q (w 0x11400081f307fe 0xb6004803f0f7a 0x1eaa01ec0090079 0x105401e820309b2) (w 0x16c1a181f307fe 0xfc01680090122 0xf2016c02d09ae 0xf600481f307fe)))) (q (q (q (w 0xa7405b806b0475 0xf42ff81110972 0x11600481f307fe 0x11e00481c3008d) (w 0x1fa018c0910061 0x1143cd830509b6 0x12e4246803d0632 0x22bc28b81230bfe)) (q (w 0x2a4c1ff89a7116a 0x211c2be89a7116a 0x12601f83ff005a 0x2e42cf82490a99) (w 0x1ea414c83db0452 0x48c233857d008a 0xf410183190346 0x241ff81f30a2e))) (q (q (w 0x12401f802d09ae 0xb44d38338805b 0x237a016c03f07fe 0x445684d70052) (w 0x21d2014c03f005a 0x135c4a8402d842e 0xfc0148173005a 0xb600481a08053)) (q (w 0x39201fc00901b9 0x240f340498012 0x17600481ea80a3 0x80a02fc00903ed) (w 0x2410640638012 0x19e004821c80cb 0x53a037c0090221 0x2412440718012)))))) (q (q (q (q (q (w 0x1fe00480b680ef 0xa041c00904b1 0x2413840038012 0x25600482728127) (w 0xad204dc009053d 0x2415c40a38012 0x2a600482c4814f 0xb2a055c00902dd)) (q (w 0x240b840ad8012 0x2d6004815c815f 0x5da05bc00901d1 0x2416e40bb8012) (w 0x2fe0048184817b 0xc1a060c009045d 0x2419f40c38012 0x3260048340818b))) (q (q (w 0x152066c0090685 0x2406f40558012 0x34e00480e2819f 0xc5a009c0090025) (w 0x2410540db8012 0x37e00481bc81bb 0xaa070c00903e5 0x241a6402b8012)) (q (w 0x396004810e81c7 0x132074c0090399 0x241fd404d8012 0x3c6004841081db) (w 0xb52079c009020d 0x2415840f78012 0x3f600483f281f7 0x61a080c00906e9)))) (q (q (q (w 0x2401741038012 0x39e00480e6805f 0x552040c0090101 0x2416d41078012) (w 0x43600481348213 0x3fa004c009011d 0x12e411c408f840e 0x100c4b9848a81ff)) (q (w 0x217a065c3cd0196 0x22fa087c9c50062 0x184094411182ae 0x286c35a80b30cc6) (w 0x1a3c1768b190bbe 0x81c1048905121a 0x15ac36b86d90db6 0x67c3dd8299072e))) (q (q (w 0x23c1f3891880c3 0x1032047c0910166 0x13842688cbb08c2 0xcac2d489c90452) (w 0xc22059c299033e 0xfa4059808f024a 0xd8c1b280f90122 0x31c0a0408f833e)) (q (w 0x12c406981c10202 0x6d422881888167 0x12c1bc81910216 0x41c39d84b109fe) (w 0x232c3e580b303f2 0x2aa025c8bf0052 0x27c0b183bd0082 0x21a059c1af00d6))))) (q (q (q (q (w 0x2bf41f0827b0cf2 0x32c1a780991892 0x256c4e6867b0ec2 0xe5c36c86db0dba) (w 0xd6c3d3819f08d6 0x13fc07780f50166 0x21e03f83c1011a 0x1b4c055817d012d)) (q (w 0x1ac04f80b3077a 0xf040d7807f09fe 0x1e9c0438060812f 0x23842cc88dd012e) (w 0xcac3b08006810f 0x3bc0988a750d22 0x21c1b083630142 0x25c1ad87a7033e))) (q (q (w 0x1fc0d783c1011a 0xbfa003c59911ba 0x15342a783ed085e 0x211c00385371036) (w 0x12c45f88b301c2 0xa446580091272 0x12e01488cb0162 0xa405d84e51271)) (q (w 0x232c02588b30fd6 0x1cc017404b8052 0x2b7c00880d707ae 0x141c1c282b30992) (w 0x2bc03b80c9018a 0x41c07080d30382 0x232c0488993006a 0xbe01488b30096)))) (q (q (q (w 0xc2410380d10121 0x1c6436686e107c6 0x21e07c8479182a 0x441de82810155) (w 0x13c3b5809f0116 0x21c1b080890242 0xd3c009806b0556 0x1c5428381af0de6)) (q (w 0x166446e83e3182a 0x238423c848d108e 0x772009c7cb01f2 0x298c378843f07ca) (w 0xab410282ef1432 0x1400c810d154a 0x153c21783d90b76 0x14dc40d854d073a))) (q (q (w 0x211c06a87eb0026 0xd4048847901c2 0x123425d88e11196 0x22cc01787cb01f2) (w 0x220a009c04b0052 0xbc25d80130ea6 0xa4025848d1196 0x3ac20a87c08027)) (q (w 0x6460d80428033 0x153200cc3ff0052 0x8a405c859f00ee 0x1e7c14c846b07b6) (w 0xbe0148123031a 0xc64017804513f9 0x48c070803d0afa 0x85c43c8001118a))))))) (q (q (q (q (q (q (w 0xffc4d388cd0032 0x306c01488a90026 0x292009c01307fe 0x6628383770376) (w 0xa4436806910c9 0x3c400b40138026 0xa600980e1014e 0x1ea017c0930025)) (q (w 0xbc17188b3038e 0x1a445940358026 0x45c1d04035806a 0x17404a809b01b6) (w 0x1faa01ec01301f6 0x22fc01e804581aa 0x3fa01ac035005e 0xffc00a8029005e))) (q (q (w 0x4c01a80f701c2 0x4e01a83ff1836 0x6a407483c50279 0x42c05b807f01a6) (w 0x5c074802c802b 0x4c46a402981b6 0x42c05183b0805f 0x51a01ac4b1036a)) (q (w 0x1a7c028403d823a 0x134014404b8cfa 0xa60698063017a 0xd400a88451195) (w 0x33445987cb021e 0x68c26a8774802b 0x236c3fd404d88ce 0x68c02687370d2a)))) (q (q (q (w 0x2e7437a81fa809b 0x15ec027c533009a 0x1c431140518796 0x14b43038643051a) (w 0x22fc45980511196 0x238400a802f108e 0x157c474860b10da 0x146082801591d2)) (q (w 0x14401ac0351195 0x21b2034c7cb117e 0x155445f8015000e 0x232c42388b300d2) (w 0x1e00a805700a2 0x95c302842109cd 0x1684685804b1436 0x6a425b803c80a3))) (q (q (w 0x34c003848d0a2e 0x152400b403d8f96 0x304039806d0a0e 0x232c459801b01de) (w 0x1f2c003802f007a 0x18200ac01500ae 0x22ca01ec0f9011e 0x21b400a80f90036)) (q (w 0x3a003c02f000e 0xb2007c05d0702 0x22fa00ac0db00de 0x1a017c0070126) (w 0x540224027804e 0xbc013800501d2 0x16003800f1166 0xcd2003c21301bd))))) (q (q (q (q (w 0x1f2c00288dd0052 0xd400288dd06fe 0x4200ac8bf0f96 0x183421b80ab1b3e) (w 0x182c031804d0066 0xe1c28b84d711d2 0x237443688e1108e 0x141a88015117e)) (q (w 0x224404b87a68023 0x44465800911d2 0x22fc00288d506a2 0x232a004c013002a) (w 0x23a41a884d903f2 0x243f588bf000a 0x4427283508023 0x2600280090fd6))) (q (q (w 0xd42008c4d7021d 0x5600480050aca 0x9e3dc8b150a7d 0x1ee406980070f4d) (w 0x374272875d0fd6 0x123408787cb11ba 0x141a888d50012 0x200c34640298026)) (q (w 0x2e4003402f922a 0x117c448802f0f4e 0x1fac246810f11ba 0xd44436802901aa) (w 0x4c00488d5000a 0x89c03e82d2800f 0x2ac03782ab01da 0x67c3d382130976)))) (q (q (q (w 0x232c46e8507000e 0x48c246885f002a 0xd4401480d50fd6 0x1e0098009000a) (w 0x1c02e83d311b9 0x34c4ba4005800a 0x34c4e988a8800f 0x322c6118143019a)) (q (w 0x260028b9100b6 0x271426f80070fbd 0x2e44006848d134e 0xc642768304802b) (w 0x18e2014c02d016a 0x3b40d2863b12c2 0x6c43cd82990052 0x182c0ce8467027a))) (q (q (w 0x1f7c26f89c50c82 0x12345c8800d000e 0x10245f04029800a 0x2ff402f80710bea) (w 0x1904014803f0276 0x137c4e2860b1842 0x542bb80070fbe 0x14e4004848d001a)) (q (w 0x4c0028b910002 0x1c085805a800f 0x33406987108013 0x145c8805b1846) (w 0x1402d84b30286 0x15940064015800e 0x145c88007002a 0x67427684c4800f)))))) (q (q (q (q (q (w 0x18c0ff8641016a 0x39c6d8400d891a 0x30c04081a9050e 0xbcc26f83c30fbe) (w 0x3f4074800d019a 0x14cc1f189b30092 0x2445688a91156 0x3bc0028b910002)) (q (w 0x1a004c013000e 0x135c01840078216 0x2e4400480070086 0x126c1d34007800a) (w 0x22b4455879b0af6 0xc640f084d70026 0x38c0788043019a 0x3cc00b8a89134e))) (q (q (w 0x1c039806d00ea 0x1e00280011722 0x1943d540098f7a 0x182c32087c109b2) (w 0x1401880cd18d6 0x13845ee82a8801b 0x16c0e8801589a2 0x1f0439e8c6b135a)) (q (w 0x342d084d70606 0x1f143e187c70012 0x211c0028001000e 0x89401140078026) (w 0x145c14184b88013 0x22d461080070246 0x2e1c14d400d800a 0x1445a800d1152)))) (q (q (q (w 0x68c3dd8008801b 0x1f3c45240098b42 0xc2410380090b22 0x211c1f1801f09b6) (w 0x126400280010432 0x68c00680f9099a 0x4ca004c013000e 0x1d9c1e786950006)) (q (w 0x28a43cd87b90f5e 0x4c45584df0346 0x1040728ade8007 0x6ac03581630212) (w 0x211c07780f50006 0x1f7c03f85130a2e 0x229c003800d09be 0x445688ab0012))) (q (q (w 0x5e0098861000a 0xe140208b2100f1 0x1e6c06f81ab00d6 0x144c03f8017004e) (w 0x1c00684df0fbe 0x22b44558009114e 0x4c43080050002 0x1ac0848b20802f)) (q (w 0x211c00185130356 0x22b400488a70a2e 0x1f7c06788610002 0x137c00b80550076) (w 0x22ac0028007001a 0x94402540038026 0x150c06c8b5b079e 0x26b43b086df0eaa))))) (q (q (q (q (w 0x1a2c348869311ee 0xc3dd8bd90d1a 0x68c23380170172 0x22b42bc8533115e) (w 0x168400388610002 0x4c002800d1156 0x24d402885428007 0x1bb439e875b063a)) (q (w 0x2c36b877b0d16 0x2141848507040e 0x229c07c83e307d2 0xc454864718d6) (w 0x22ac29985790b42 0x344568861115e 0x1c42380050002 0x182c03240038026))) (q (q (w 0x2e00286410013 0x235c4728b09009d 0x4c10c809111be 0x1c42380010506) (w 0x3600280030062 0x21bc26c800b0fad 0xc26b8003001a 0xc4141821a8017)) (q (w 0x360058003000a 0x1e840d7809f0a55 0x141c06a803d0fca 0x31ac32380531172) (w 0x446888cf1186 0x2b9200bc013108e 0x186c00e81090c06 0x1fc18f8d0b00d6)))) (q (q (q (w 0x10343c185130356 0x134c26884e10e86 0x1e7c3f185330eaa 0x224463588c5118e) (w 0x10e43ae874b09ca 0x5c2d083cb01ba 0x2c0008219108e 0x1c001800d000a)) (q (w 0x6bc010401d8026 0x1f843ce864700a6 0x1d5439e83c9116e 0x22441e580010432) (w 0x222a00fc01309ca 0x3e447a81c5013e 0x4443d1864700a6 0x7400f88c50fce))) (q (q (w 0x37427286ef0e26 0x86400680171122 0x400380030016 0x16200bc013000a) (w 0x191c3ca8863038a 0x2194362889118d6 0x3400b886710d2 0x400380030016)) (q (w 0x40a001c013000a 0x3c0378067015a 0x2fc19c80078006 0x92005c003000a) (w 0xc00288a918d6 0x23ca006c0130016 0x543f0400f8026 0x10e43ed87e70fd2))))))))) (q (q (q (w 0x16841e584e501ba 0x8644fe8c6b001e 0x3405f80071272 0x1400080030016) (w 0x2c9447440038026 0xc465888309ae 0x22cc46580111166 0x220c0bc8992800b)) (q (w 0xc45980050072 0x2426c87d8800b 0x21d426b893d110a 0x1e0018879000a) (w 0x6c07c80a910b5 0x31ac3db887710ea 0x21ec43e80071722 0x4c00280010006))) (q (q (w 0xa003c0830007 0x12e40038005013a 0x145c9802b1152 0x192401b40098006) (w 0x2e0038003000a 0x2f143cf804713f9 0xf2c3aa8745143a 0x230c46287c11272)) (w 0x15dc00480070016 0x140008c050c92 0x6400980030056 0x50006))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h20 h28 h36 h44 h46 h56 h58 h59 h64 h79 h92 h100 h106 h120 h122 h123 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3991,(R u1 Z9 1),(R u1 Z9 1)⟩,Z932,(R (R u36 Z1839 36) u44 44),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z290,Z4074,Z290,Z290⟩,(R u85 Z1158 85),(R u121 Z2102 121),Z3412⟩,⟨(R u79 Z539 79),(R (R Z1392 u92 92) u123 123),(R u79 Z2415 79),Z3668⟩,⟨(R u79 Z763 79),(R u127 Z1597 127),Z2675,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z985,(R u46 (R u37 Z1907 37) 46),(R Z3206 u122 122)⟩,⟨⟨Z404,(R Z4098 u60 60),Z404,Z404⟩,Z1219,Z2205,Z3491⟩,⟨Z562,Z1507,Z2468,Z3752⟩,⟨Z795,Z1646,(R u56 Z2764 56),Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4032 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R u37 Z1970 37),(R u127 Z3291 127)⟩,⟨⟨Z469,Z4131,Z469,Z469⟩,(R u121 Z1277 121),(R u46 (R u37 Z2284 37) 46),Z3569⟩,⟨(R Z614 u92 92),Z1537,(R Z2562 u58 58),Z3778⟩,⟨Z816,(R u101 (R u65 Z1704 65) 101),(R u56 Z2813 56),Z3931⟩⟩,⟨⟨⟨Z152,(R Z4054 u106 106),Z152,Z152⟩,(R u85 Z1108 85),(R u56 Z2021 56),Z3323⟩,⟨⟨Z496,(R Z4156 u60 60),Z496,Z496⟩,(R (R Z1340 u92 92) u122 122),(R u46 Z2346 46),Z3619⟩,⟨Z692,Z1553,(R Z2619 u59 59),Z3829⟩,⟨Z883,(R u36 Z1771 36),(R u57 Z2926 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,Z956,(R u37 Z1873 37),(R Z3129 u63 63)⟩,⟨⟨(R u79 Z331 79),(R Z4082 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1168 85),(R u46 Z2135 46),Z3424⟩,⟨(R u79 Z544 79),(R u21 Z1456 21),(R u127 Z2420 127),Z3710⟩,⟨(R u79 Z772 79),Z1608,(R (R Z2694 u100 100) u120 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4018 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,(R u101 Z1932 101),(R u127 Z3239 127)⟩,⟨⟨Z429,(R Z4115 u106 106),Z429,Z429⟩,(R Z1231 u120 120),(R Z2220 u123 123),Z3505⟩,⟨(R Z586 u28 28),Z1514,(R Z2484 u110 110),Z3757⟩,⟨(R u79 Z804 79),(R Z1654 u92 92),(R u56 Z2768 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),(R u101 Z1987 101),(R u127 Z3297 127)⟩,⟨⟨Z473,Z4136,Z473,Z473⟩,Z1296,(R Z2325 u110 110),Z3577⟩,⟨Z618,Z1541,(R Z2567 u58 58),Z3784⟩,⟨Z821,(R u36 Z1725 36),(R u127 Z2850 127),Z3935⟩⟩,⟨⟨⟨Z172,Z4058,Z172,Z172⟩,(R u85 Z1112 85),(R u36 Z2029 36),Z3331⟩,⟨⟨(R Z507 u106 106),(R Z4165 u60 60),(R Z507 u106 106),(R Z507 u106 106)⟩,Z1358,(R u46 Z2353 46),Z3641⟩,⟨Z718,(R (R Z1579 u15 15) u63 63),Z2636,Z3833⟩,⟨(R Z906 u20 20),Z1785,(R u121 Z2939 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4001,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,(R u101 Z1890 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u79 Z343 79),Z4086,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1180,(R (R Z2191 u44 44) u59 59),Z3436⟩,⟨Z548,(R u85 Z1487 85),(R u79 Z2426 79),Z3716⟩,⟨(R u79 Z776 79),(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4023 u20 20) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1036 u92 92),(R u101 Z1938 101),(R u127 Z3247 127)⟩,⟨⟨(R u65 Z447 65),(R Z4119 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1242 57),Z2256,Z3521⟩,⟨(R (R Z590 u28 28) u44 44),Z1519,Z2488,Z3761⟩,⟨(R u79 Z808 79),(R Z1658 u92 92),Z2797,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R u101 Z1997 101),Z3306⟩,⟨⟨Z478,Z4142,Z478,Z478⟩,(R (R Z1312 u28 28) u58 58),(R u46 Z2335 46),Z3608⟩,⟨(R u79 Z647 79),Z1545,(R Z2592 u122 122),Z3792⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,(R (R u56 Z2880 56) u64 64),Z3942⟩⟩,⟨⟨⟨Z179,Z4065,Z179,Z179⟩,(R u21 Z1131 21),Z2052,Z3339⟩,⟨Z515,(R (R Z1366 u28 28) u59 59),Z2387,Z3654⟩,⟨(R Z722 u110 110),(R u79 Z1585 79),(R Z2644 u123 123),Z3866⟩,⟨Z923,(R Z1812 u100 100),(R u121 Z2943 121),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4006,Z35,Z35⟩,Z972,(R u101 Z1896 101),(R u46 Z3178 46)⟩,⟨⟨Z378,Z4090,Z378,Z378⟩,(R u56 Z1202 56),Z2198,Z3449⟩,⟨(R u79 Z555 79),Z1500,(R u46 Z2437 46),Z3724⟩,⟨Z790,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3905⟩⟩,⟨⟨⟨Z87,(R Z4027 u20 20),Z87,Z87⟩,(R Z1040 u92 92),(R u37 Z1959 37),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u121 Z1265 121),(R (R Z2271 u100 100) u106 106),Z3563⟩,⟨Z600,Z1530,Z2537,Z3767⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1678 1) 37),(R Z2802 u120 120),Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),Z2011,Z3318⟩,⟨⟨Z484,Z4148,Z484,Z484⟩,(R (R Z1336 u92 92) u122 122),(R u46 Z2342 46),Z3615⟩,⟨(R Z669 u69 69),Z1549,Z2610,Z3824⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1760 u100 100) u106 106),(R (R u56 Z2885 56) u64 64),Z3946⟩⟩,⟨⟨⟨Z284,Z4070,Z284,Z284⟩,(R u21 Z1144 21),(R u57 Z2067 57),Z3385⟩,⟨Z522,Z1384,(R u127 Z2411 127),Z3661⟩,⟨(R u79 Z756 79),(R u79 Z1591 79),(R u56 Z2648 56),Z3872⟩,⟨Z927,(R u36 Z1822 36),(R (R Z3099 u122 122) u123 123),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z934,(R (R u36 Z1842 36) u44 44),Z3105⟩,⟨⟨Z291,(R Z4076 u60 60),Z291,Z291⟩,(R u85 Z1159 85),(R u121 Z2106 121),Z3417⟩,⟨Z541,(R Z1393 u123 123),(R u127 Z2416 127),Z3670⟩,⟨(R u79 Z764 79),(R u127 (R u79 Z1598 79) 127),Z2677,Z3877⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4013,(R u1 Z43 1),(R u1 Z43 1)⟩,Z988,(R u46 (R u37 Z1910 37) 46),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,Z1220,Z2214,Z3495⟩,⟨Z565,Z1511,Z2478,Z3753⟩,⟨Z796,Z1647,(R u56 Z2765 56),Z3911⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),(R u37 Z1972 37),(R u127 Z3293 127)⟩,⟨⟨Z470,Z4133,Z470,Z470⟩,(R u121 Z1280 121),(R u37 Z2290 37),Z3570⟩,⟨(R Z615 u92 92),Z1538,(R Z2563 u58 58),Z3780⟩,⟨Z817,Z1712,(R u56 Z2816 56),Z3932⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4055,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1109 85),(R u56 (R u36 Z2023 36) 56),Z3325⟩,⟨⟨Z497,(R Z4157 u60 60),Z497,Z497⟩,Z1341,(R u46 Z2347 46),Z3620⟩,⟨Z698,Z1554,Z2626,Z3830⟩,⟨Z901,(R u36 Z1773 36),(R u57 Z2927 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z957 u20 20),(R u37 Z1879 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z333,Z4083,Z333,Z333⟩,(R u85 Z1169 85),(R (R Z2141 u44 44) u58 58),Z3432⟩,⟨(R u79 Z545 79),(R u85 Z1475 85),(R u79 Z2421 79),Z3712⟩,⟨(R u79 Z773 79),Z1609,(R (R Z2696 u100 100) u120 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4019 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1025,(R u101 Z1934 101),(R u127 Z3241 127)⟩,⟨⟨(R u65 Z434 65),(R Z4116 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1232 u120 120),(R Z2221 u123 123),Z3506⟩,⟨(R Z587 u44 44),Z1515,(R Z2485 u110 110),Z3758⟩,⟨(R u79 Z805 79),(R Z1655 u92 92),Z2770,Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4039 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R u101 Z1988 101),(R u127 Z3300 127)⟩,⟨⟨Z474,(R Z4138 u60 60),Z474,Z474⟩,Z1305,(R u46 Z2330 46),Z3578⟩,⟨(R (R Z642 u5 5) u15 15),Z1542,(R Z2588 u122 122),Z3786⟩,⟨Z822,(R u36 Z1726 36),(R u127 Z2852 127),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z173,Z4059,Z173,Z173⟩,Z1128,(R u56 (R u36 Z2030 36) 56),Z3333⟩,⟨(R Z509 u106 106),(R (R Z1363 u28 28) u59 59),(R u46 Z2354 46),Z3651⟩,⟨(R Z719 u110 110),Z1580,Z2639,Z3835⟩,⟨Z920,Z1791,(R u121 Z2940 121),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u101 Z1891 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u79 Z344 79),Z4087,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1182,(R (R Z2193 u44 44) u59 59),Z3437⟩,⟨(R u79 Z550 79),(R u85 Z1488 85),(R u127 (R u79 Z2427 79) 127),Z3718⟩,⟨Z777,(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4024 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1037 u92 92),(R u101 Z1941 101),(R u127 Z3251 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4121 u60 60) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1245 57),Z2259,Z3522⟩,⟨(R (R Z591 u28 28) u44 44),Z1524,(R u57 Z2490 57),Z3762⟩,⟨(R u79 Z809 79),(R u37 (R u1 Z1666 1) 37),Z2798,Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z3309⟩,⟨⟨Z479,Z4143,Z479,Z479⟩,(R (R Z1314 u28 28) u58 58),(R u46 Z2336 46),Z3610⟩,⟨(R u79 Z648 79),Z1546,(R Z2593 u122 122),Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,(R (R u56 Z2881 56) u64 64),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z181,Z4066,Z181,Z181⟩,(R u21 Z1133 21),(R (R Z2058 u100 100) u120 120),Z3341⟩,⟨Z516,(R Z1367 u59 59),(R (R Z2406 u15 15) u63 63),Z3656⟩,⟨(R Z723 u110 110),(R u127 Z1586 127),(R Z2645 u123 123),Z3867⟩,⟨Z924,(R Z1813 u100 100),(R u121 Z2944 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,Z980,(R u101 Z1898 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z400,Z4092,Z400,Z400⟩,Z1213,Z2200,Z3452⟩,⟨(R u79 Z556 79),Z1501,(R u46 Z2439 46),Z3742⟩,⟨Z792,Z1634,(R u101 (R u85 Z2745 85) 101),(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z4028 u20 20),Z88,Z88⟩,(R Z1041 u92 92),(R u37 Z1960 37),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,(R u121 Z1268 121),(R (R Z2273 u100 100) u106 106),Z3564⟩,⟨Z604,Z1532,Z2541,Z3773⟩,⟨(R u79 Z813 79),(R u101 (R u65 Z1692 65) 101),(R Z2803 u120 120),Z3927⟩⟩,⟨⟨⟨Z139,Z4050,Z139,Z139⟩,(R u85 Z1104 85),(R u36 Z2016 36),Z3319⟩,⟨⟨Z486,Z4149,Z486,Z486⟩,(R (R Z1337 u92 92) u122 122),(R u46 Z2343 46),Z3616⟩,⟨Z671,Z1550,(R Z2615 u59 59),Z3826⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1762 u100 100) u106 106),(R u57 Z2923 57),Z3947⟩⟩,⟨⟨⟨Z285,Z4071,Z285,Z285⟩,(R u21 Z1145 21),(R u57 Z2074 57),Z3395⟩,⟨Z528,(R (R Z1389 u92 92) u123 123),(R u79 Z2412 79),Z3663⟩,⟨(R u79 Z757 79),(R u127 Z1592 127),(R u36 Z2650 36),Z3873⟩,⟨Z928,(R u36 Z1825 36),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3995 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R (R u36 Z1843 36) u44 44),(R u57 Z3111 57)⟩,⟨⟨Z293,Z4077,Z293,Z293⟩,(R u85 Z1166 85),(R u121 Z2109 121),Z3418⟩,⟨Z542,Z1447,(R u79 Z2417 79),Z3707⟩,⟨(R u79 Z767 79),(R u127 (R u79 Z1599 79) 127),Z2682,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4014,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,(R u37 Z1911 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,Z1222,(R Z2217 u123 123),Z3500⟩,⟨Z567,Z1512,(R Z2482 u110 110),Z3755⟩,⟨Z797,Z1648,(R u56 Z2766 56),Z3912⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4035,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R u127 Z3294 127)⟩,⟨⟨Z471,Z4134,Z471,Z471⟩,Z1282,(R u101 Z2313 101),Z3572⟩,⟨(R Z616 u92 92),Z1539,(R Z2565 u58 58),Z3782⟩,⟨Z818,(R u36 Z1723 36),(R Z2832 u63 63),Z3933⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4056,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1110 85),(R u56 Z2025 56),Z3327⟩,⟨⟨Z499,Z4158,Z499,Z499⟩,Z1352,(R u46 Z2348 46),Z3632⟩,⟨Z702,Z1558,Z2630,Z3831⟩,⟨Z903,(R u36 Z1774 36),(R u57 Z2928 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z959 u20 20),(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z334 79),Z4084,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1170 85),Z2170,Z3433⟩,⟨Z546,(R u85 Z1481 85),(R u127 (R u79 Z2424 79) 127),Z3713⟩,⟨(R u79 Z774 79),Z1614,(R (R Z2698 u100 100) u120 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4020 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1031,(R u101 Z1935 101),(R u127 Z3245 127)⟩,⟨⟨(R u65 Z440 65),(R Z4117 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R Z2222 u123 123),Z3517⟩,⟨(R (R Z588 u28 28) u44 44),Z1516,Z2486,Z3759⟩,⟨(R u79 Z806 79),Z1656,Z2778,Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z3302⟩,⟨⟨Z475,Z4139,Z475,Z475⟩,(R (R Z1310 u28 28) u58 58),(R u46 Z2332 46),Z3579⟩,⟨(R (R Z644 u5 5) u15 15),Z1543,(R Z2589 u122 122),Z3789⟩,⟨Z823,(R u36 Z1727 36),(R Z2855 u120 120),Z3938⟩⟩,⟨⟨⟨Z175,(R Z4062 u60 60),Z175,Z175⟩,Z1129,(R u56 Z2031 56),Z3335⟩,⟨(R Z510 u106 106),(R (R Z1364 u28 28) u59 59),Z2382,Z3652⟩,⟨(R Z720 u110 110),(R u127 Z1583 127),(R Z2641 u123 123),Z3854⟩,⟨Z921,Z1808,(R u121 Z2941 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u101 Z1894 101),Z3158⟩,⟨⟨(R u79 Z346 79),Z4088,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u56 Z1191 56),(R (R Z2194 u44 44) u59 59),Z3439⟩,⟨(R u79 Z551 79),(R u85 Z1490 85),(R u127 (R u79 Z2428 79) 127),Z3721⟩,⟨Z788,(R Z1630 u64 64),(R u37 (R u21 Z2720 21) 37),Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4025 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1038,(R Z1957 u110 110),(R u127 Z3252 127)⟩,⟨⟨(R u65 Z450 65),(R Z4122 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1248 57),Z2268,Z3524⟩,⟨Z593,Z1527,Z2511,Z3763⟩,⟨(R u79 Z810 79),(R u37 (R u1 Z1672 1) 37),Z2799,Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R Z3316 u120 120)⟩,⟨⟨Z480,(R Z4145 u60 60),Z480,Z480⟩,Z1320,(R u46 Z2340 46),Z3613⟩,⟨Z651,Z1547,Z2594,Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),Z1737,(R (R u56 Z2883 56) u64 64),Z3944⟩⟩,⟨⟨⟨Z184,(R Z4068 u106 106),Z184,Z184⟩,(R u21 Z1140 21),(R (R Z2060 u100 100) u120 120),Z3351⟩,⟨Z520,Z1379,(R (R Z2408 u15 15) u63 63),Z3658⟩,⟨(R u79 Z751 79),(R u127 Z1588 127),(R Z2646 u123 123),Z3868⟩,⟨Z925,(R Z1814 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R u101 (R Z1904 u69 69) 101),Z3199⟩,⟨⟨Z401,Z4093,Z401,Z401⟩,Z1214,Z2201,Z3471⟩,⟨(R u79 Z557 79),Z1503,(R (R Z2460 u44 44) u64 64),Z3746⟩,⟨Z793,Z1635,(R u101 (R u85 Z2746 85) 101),Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4029 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1052 21),(R u37 Z1961 37),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z462,Z4128,Z462,Z462⟩,(R u121 Z1271 121),(R (R Z2275 u100 100) u106 106),Z3566⟩,⟨(R Z612 u92 92),Z1533,Z2548,Z3775⟩,⟨Z814,(R u101 (R u65 Z1698 65) 101),Z2806,(R Z3929 u106 106)⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,(R u85 Z1106 85),(R u56 (R u36 Z2017 36) 56),Z3321⟩,⟨⟨Z488,(R Z4151 u60 60),Z488,Z488⟩,(R (R Z1338 u92 92) u122 122),(R u46 Z2344 46),Z3617⟩,⟨(R u46 Z684 46),Z1551,(R Z2616 u59 59),Z3827⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R u57 Z2924 57),Z3948⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,(R u85 Z1156 85),(R u57 Z2076 57),Z3403⟩,⟨Z532,(R (R Z1390 u92 92) u123 123),Z2413,Z3665⟩,⟨(R u79 Z761 79),(R u127 (R u79 Z1595 79) 127),(R u56 (R u36 Z2653 36) 56),Z3874⟩,⟨Z929,(R u36 Z1828 36),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3996 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R (R u36 Z1844 36) u44 44),(R u57 Z3112 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4081 u106 106),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1167 85),(R Z2112 u106 106),Z3420⟩,⟨(R u79 Z543 79),(R u21 Z1449 21),(R u127 (R u79 Z2418 79) 127),Z3708⟩,⟨(R u79 Z771 79),Z1606,Z2688,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4017 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1019,(R u46 (R u37 Z1913 37) 46),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u1 Z408 1),(R Z4114 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,(R Z2219 u123 123),Z3501⟩,⟨Z576,Z1513,(R Z2483 u110 110),Z3756⟩,⟨(R Z799 u15 15),(R Z1653 u92 92),(R u56 Z2767 56),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1065 85),(R u101 Z1986 101),(R u127 Z3296 127)⟩,⟨⟨Z472,Z4135,Z472,Z472⟩,Z1288,(R u101 Z2320 101),Z3574⟩,⟨(R Z617 u92 92),Z1540,(R Z2566 u58 58),Z3783⟩,⟨Z819,(R u36 Z1724 36),(R u127 Z2849 127),Z3934⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4057,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1111 85),(R u56 (R u36 Z2028 36) 56),Z3328⟩,⟨⟨Z502,Z4159,Z502,Z502⟩,Z1355,(R u46 Z2351 46),Z3635⟩,⟨Z703,(R (R Z1577 u15 15) u63 63),Z2632,Z3832⟩,⟨(R Z904 u20 20),Z1782,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,(R u101 Z1889 101),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z335 79),Z4085,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1171 85),Z2188,Z3434⟩,⟨Z547,(R u85 Z1482 85),(R u127 Z2425 127),Z3715⟩,⟨(R u79 Z775 79),Z1620,(R u37 (R u21 Z2710 21) 37),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4021 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1034,(R u101 Z1937 101),(R u127 Z3246 127)⟩,⟨⟨(R u65 Z441 65),(R Z4118 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),Z2255,Z3519⟩,⟨(R (R Z589 u28 28) u44 44),Z1518,(R Z2487 u110 110),Z3760⟩,⟨(R u79 Z807 79),(R Z1657 u92 92),Z2796,Z3921⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4041,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u101 Z1996 101),Z3303⟩,⟨⟨Z476,Z4141,Z476,Z476⟩,(R (R Z1311 u28 28) u58 58),(R u46 Z2333 46),Z3602⟩,⟨(R u79 Z645 79),Z1544,(R Z2591 u122 122),Z3791⟩,⟨Z830,(R u36 Z1728 36),(R u56 Z2862 56),Z3941⟩⟩,⟨⟨⟨Z178,Z4063,Z178,Z178⟩,(R u21 Z1130 21),Z2046,Z3337⟩,⟨Z512,(R (R Z1365 u28 28) u59 59),Z2383,Z3653⟩,⟨(R Z721 u110 110),Z1584,(R Z2642 u123 123),Z3861⟩,⟨Z922,Z1811,(R u121 Z2942 121),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,(R u101 Z1895 101),(R u46 Z3166 46)⟩,⟨⟨(R Z349 u69 69),Z4089,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u56 Z1197 56),(R (R Z2195 u44 44) u59 59),Z3447⟩,⟨Z554,Z1496,Z2435,Z3722⟩,⟨Z789,(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4026 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1039 u92 92),Z1958,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,(R u57 Z1251 57),(R (R Z2270 u100 100) u106 106),Z3525⟩,⟨Z595,Z1529,(R u121 Z2516 121),Z3764⟩,⟨(R u79 Z811 79),(R u37 (R u1 Z1677 1) 37),(R Z2800 u120 120),Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4047 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1083 21),Z2009,Z3317⟩,⟨⟨Z481,Z4146,Z481,Z481⟩,Z1331,(R u46 Z2341 46),Z3614⟩,⟨(R u79 Z656 79),Z1548,Z2604,Z3823⟩,⟨(R u21 (R u1 Z849 1) 21),Z1757,(R (R u56 Z2884 56) u64 64),Z3945⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4069,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1142 21),Z2064,Z3352⟩,⟨Z521,Z1381,Z2409,Z3660⟩,⟨(R u79 Z754 79),(R u127 (R u79 Z1589 79) 127),Z2647,Z3871⟩,⟨Z926,(R u36 Z1819 36),Z3095,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4011 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z983,(R u37 Z1906 37),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z403,(R Z4097 u60 60),Z403,Z403⟩,Z1216,Z2203,Z3488⟩,⟨Z558,Z1504,Z2467,Z3749⟩,⟨Z794,Z1636,Z2753,Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4031 u20 20) u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z463,(R Z4130 u60 60),Z463,Z463⟩,(R u121 Z1274 121),(R u46 (R u37 Z2278 37) 46),Z3568⟩,⟨Z613,Z1536,Z2551,Z3776⟩,⟨Z815,(R u101 (R u65 Z1703 65) 101),(R u56 Z2812 56),Z3930⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4052,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1107 85),(R u56 Z2019 56),Z3322⟩,⟨⟨Z491,Z4152,Z491,Z491⟩,(R Z1339 u122 122),(R u46 Z2345 46),Z3618⟩,⟨(R u46 Z687 46),Z1552,(R Z2618 u59 59),Z3828⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1770 36),(R u57 Z2925 57),(R Z3950 u106 106)⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z3410⟩,⟨(R Z533 u15 15),(R (R Z1391 u92 92) u123 123),(R u127 Z2414 127),Z3666⟩,⟨(R u79 Z762 79),(R u79 Z1596 79),(R u56 (R u36 Z2659 36) 56),Z3875⟩,⟨Z930,(R u36 Z1831 36),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
