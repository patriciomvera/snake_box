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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 6778626117) (lf 1071984270166999238)) (node (node (lf 9887652997286160605188) (lf 10940022812) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 7315365933) (lf 13758931085) (lf 1666398938913718322)) (node (node (lf 10256777044238822162438) (lf 12080472116) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 11363464594523139899412) (lf 119311441748119) (lf 3195139)) (node (node (lf 10805797015) (lf 16912449643) (lf 10805797015) (lf 10805797015)) (lf 106115557138605) (lf 123710025162959) (lf 3522869))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (lf 10846928735012479320070) (lf 98531217821735768159698950) (lf 136355080093864)) (node (node (lf 113809185431687) (lf 1376419) (lf 113809185431687) (lf 113809185431687)) (lf 7449485359) (lf 16040714439) (lf 8389615675)) (node (node (lf 7896026202252887867526) (lf 13087801408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396149973036613654) (lf 16711950553) (lf 3293453)) (node (lf 999903581619568782) (lf 1564735) (lf 1585320401457348688) (lf 3473729))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (lf 128104447402149) (lf 1477237857080344584) (lf 68726792429645)) (node (node (lf 7674566190327676371080) (lf 15302156388) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4362477615) (lf 6510223377) (lf 141304224653533)) (node (node (lf 118757994471560) (lf 15436636262) (lf 118757994471560) (lf 118757994471560)) (lf 8254873627) (lf 68725987057755) (lf 3162395)) (node (lf 12953329821) (lf 1564859) (lf 9445746396616225063072) (lf 3195211))) (node (node (node (lf 13745036271623) (lf 10939990040) (lf 13745036271623) (lf 13745036271623)) (lf 1417379) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 29138736029715) (lf 14362673238) (lf 29138736029715) (lf 29138736029715)) (lf 864788446912544912) (lf 14564352197) (lf 140754267390142)) (node (node (lf 85835946946058649289785356) (lf 126458870415456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977645) (lf 16980386013) (lf 3326247)) (node (lf 8265006124671490523280) (lf 869299194305052832) (lf 1062977070778040484) (lf 3293535)))) (node (node (node (node (lf 1106053) (lf 3539303) (lf 1106053) (lf 1106053)) (lf 125906229469349) (lf 15369609413) (lf 1071983720075411622)) (node (node (lf 112709673787525) (lf 105563585773596) (lf 112709673787525) (lf 112709673787525)) (lf 12685025453) (lf 8707854109071898083468) (lf 1859795)) (node (node (lf 10268893319) (lf 105565330604086) (lf 10268893319) (lf 10268893319)) (lf 11363464594523139899412) (lf 122609976533143) (lf 3260675)) (node (lf 12819112087) (lf 139101174472877) (lf 15101321423) (lf 3473719))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 127008023044231) (lf 876643)) (node (node (lf 13892706439) (lf 12215148598) (lf 13892706439) (lf 13892706439)) (lf 11879702695) (lf 8781650092566125265038) (lf 2056411)) (node (node (lf 10330320810210796666888) (lf 126456722931776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 100617327796375) (lf 1117015867454570648) (lf 3178773)) (node (lf 18143888220177) (lf 1432179320012849198) (lf 1585320401323032608) (lf 3178821))) (node (node (node (lf 4764917767) (lf 105562780467216) (lf 4764917767) (lf 4764917767)) (lf 792726454291169416) (lf 745549) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 1925155) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702993) (lf 114912791199888) (lf 1153060609606910140)) (node (node (lf 1270064576834265106) (lf 2031683) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12685107355) (lf 53332555702301) (lf 3326235)) (node (lf 15100813465) (lf 1564847) (lf 15504023779) (lf 3342667))) (node (node (node (lf 1677795333) (lf 105563317338136) (lf 1677795333) (lf 1677795333)) (lf 1532079) (lf 5436448781) (lf 7315529777)) (node (node (lf 29138736029701) (lf 1376363) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 14765719762) (lf 17249050849)) (node (node (lf 121506840682651) (lf 138553498501216) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311917) (lf 16980353229) (lf 3260715)) (node (lf 417827) (lf 1153027620231053472) (lf 1892455) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 1026932878448541828) (lf 860263)) (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (lf 15906218149) (lf 6375989319) (lf 141303956185305)) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (lf 12148162724) (lf 999917878962077846) (lf 3350935)) (node (lf 14966546583) (lf 139100905971869) (lf 1827035) (lf 3178813))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 1035945575395639430) (lf 1925347)) (node (node (lf 26940249612297) (lf 1597475) (lf 26940249612297) (lf 26940249612297)) (lf 11745419407) (lf 6510223439) (lf 68726792364093)) (node (node (lf 1261025489527685128) (lf 138551351017536) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 100617260679318) (lf 8255152219) (lf 3326229)) (node (lf 53328528777233) (lf 106115691372719) (lf 123709890896033) (lf 3293511))) (node (node (node (lf 13355786375) (lf 125353990062096) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957384) (lf 1679555) (lf 1067481769849749676)) (node (node (lf 82814444134824463330082835) (lf 2031779) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524493969) (lf 6107619411) (lf 17249034479)) (node (node (lf 120407060603027) (lf 123159664394326) (lf 120407060603027) (lf 120407060603027)) (lf 12550824091) (lf 12839492372788972978204) (lf 3178789)) (node (lf 88521223381137) (lf 1441187619047702576) (lf 13134568226422340206660) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 123155503644696) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 7315496973) (lf 1657385142991847472)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 1761367) (lf 17248821441)) (node (node (lf 121508719763613) (lf 16644866148) (lf 121508719763613) (lf 121508719763613)) (lf 68723570745373) (lf 9298167940976811278492) (lf 3211569)) (node (lf 1466531) (lf 581699) (lf 13208337187768711561254) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 6912925767) (lf 136904835915945)) (node (node (lf 918828891648401540) (lf 15771861020) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 14966989007) (lf 16712007896)) (node (node (lf 12282159239) (lf 15772074038) (lf 12282159239) (lf 12282159239)) (lf 34638307581975) (lf 14564384921) (lf 3547567)) (node (lf 14966841495) (lf 9298023808194401697948) (lf 1827023) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 8486322021408760414342) (lf 5436383241) (lf 7315693645)) (node (node (lf 97316511015053) (lf 14362632278) (lf 97316511015053) (lf 97316511015053)) (lf 16040452239) (lf 53331750395921) (lf 14020088513050138345532)) (node (node (lf 972865490711134344) (lf 15033983072) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228358203) (lf 14832853147) (lf 3424537)) (node (lf 53330676293657) (lf 12953575599) (lf 8302034753247350751392) (lf 3457353))) (node (node (node (lf 13355901063) (lf 16644177936) (lf 13355901063) (lf 13355901063)) (lf 876591) (lf 1794255) (lf 7449927727)) (node (node (lf 12013756563) (lf 12215189558) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 1728659) (lf 16846282975)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 16980353243) (lf 3326245)) (node (lf 123705863938193) (lf 106115691421873) (lf 130307766132933) (lf 3178845))) (node (node (node (lf 92919001325701) (lf 15771828248) (lf 92919001325701) (lf 92919001325701)) (lf 3288702989) (lf 15906513101) (lf 1007667)) (node (node (lf 47830433718279) (lf 117659824472116) (lf 47830433718279) (lf 47830433718279)) (lf 12550824083) (lf 1540282755446358038) (lf 141303956119745)) (node (node (lf 990895282853224602) (lf 16644882534) (lf 990895282853224602) (lf 990895282853224602)) (lf 139101174472891) (lf 1576312652513886286) (lf 3391797)) (node (lf 55528894275589) (lf 1630403) (lf 128108608413863) (lf 3424613))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (lf 95119098552453) (lf 5167947781) (lf 1071984270166999206)) (node (node (lf 9887797121270329483268) (lf 11275567132) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234829) (lf 15906611405) (lf 2056419)) (node (node (lf 10268893331) (lf 15772057652) (lf 10268893331) (lf 10268893331)) (lf 1387141674136125476) (lf 122610110881991) (lf 3219847)) (node (node (lf 10805797007) (lf 16913358972) (lf 10805797007) (lf 10805797007)) (lf 106115557138589) (lf 15101321431) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 10847144907794593103878) (lf 127008023109831) (lf 1925227)) (node (node (lf 11745239183) (lf 12080021539) (lf 11745239183) (lf 11745239183)) (lf 4228243495) (lf 13893165199) (lf 2072827)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 15101272217) (lf 3457297)) (node (lf 999903581619536014) (lf 35738356244535) (lf 1585320401457348640) (lf 3506497))) (node (node (node (lf 4764803079) (lf 11275468816) (lf 4764803079) (lf 4764803079)) (lf 97318121808009) (lf 1477237857751449608) (lf 68726792429613)) (node (node (lf 7674638247921714299016) (lf 15435874339) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719377) (lf 123709085573265) (lf 141304224653501)) (node (node (lf 1269787) (lf 1925187) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 53332555816989) (lf 3244315)) (node (lf 15100813469) (lf 12819292335) (lf 1859683) (lf 3244363))) (node (node (node (lf 1140924423) (lf 11275534360) (lf 1140924423) (lf 1140924423)) (lf 1532077) (lf 1679437) (lf 1076488969238724782)) (node (node (lf 29139004465171) (lf 15033761888) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 14832787653) (lf 140753462083774)) (node (node (lf 85837127663781805736280084) (lf 15033262176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 15101304989) (lf 3162411)) (node (lf 1335331) (lf 1153027620231151792) (lf 1044961022799544484) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 13758931077) (lf 1908841)) (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 1695823) (lf 1859763)) (node (node (lf 12282175639) (lf 12214362166) (lf 12282175639) (lf 12282175639)) (lf 1387141674136010772) (lf 999917878962176198) (lf 3293443)) (node (lf 14966595735) (lf 139101174472861) (lf 1843423) (lf 3506487))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (lf 100616656707719) (lf 1035945575865442498) (lf 1007723)) (node (node (lf 13892968591) (lf 12885426211) (lf 13892968591) (lf 13892968591)) (lf 12819243183) (lf 1712209) (lf 2056379)) (node (node (lf 10330320810210796666888) (lf 12885778496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015642742935) (lf 1794139) (lf 3227925)) (node (lf 35736342732825) (lf 106115691405495) (lf 123710025212121) (lf 3227973))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (lf 1044931881915957412) (lf 745551) (lf 139104127393965)) (node (node (lf 1204243) (lf 1335403) (lf 1204243) (lf 1204243)) (lf 4362477585) (lf 123159329751184) (lf 1153060609606779068)) (node (node (lf 10537361555) (lf 2031811) (lf 10537361555) (lf 10537361555)) (lf 16845873339) (lf 68725987057693) (lf 3391773)) (node (lf 12953329809) (lf 1581121) (lf 8634112179769926238370) (lf 3457357))) (node (node (node (lf 1677860873) (lf 10201096216) (lf 1677860873) (lf 1677860873)) (lf 1925295) (lf 6241755205) (lf 1657385143260479568)) (node (node (lf 29139004465157) (lf 1925288) (lf 29139004465157) (lf 29139004465157)) (lf 3959873587) (lf 14497235140) (lf 17249050817)) (node (node (lf 103914386186381) (lf 126459138850916) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311901) (lf 14832738461) (lf 3309867)) (node (lf 811043) (lf 1153027620096835744) (lf 57731273252903) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (lf 6641602578041397330052) (lf 1630279) (lf 860261)) (node (node (lf 112710479093893) (lf 125354795368476) (lf 112710479093893) (lf 112710479093893)) (lf 12684992653) (lf 7449731143) (lf 140754200363224)) (node (node (lf 12282159251) (lf 125356540198966) (lf 12282159251) (lf 12282159251)) (lf 103366241173668) (lf 999917328870719638) (lf 3416479)) (node (lf 14966546575) (lf 139100905906333) (lf 14967038159) (lf 3211583))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 5436399685) (lf 2056427)) (node (node (lf 44533509398537) (lf 1335363) (lf 44533509398537) (lf 44533509398537)) (lf 16040452263) (lf 6510223437) (lf 1711436586065690716)) (node (node (lf 1261025489527668744) (lf 14362001475) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 104465886920854) (lf 6376087579) (lf 3277079)) (node (lf 53330676293661) (lf 12953575607) (lf 141302345441489) (lf 3375433))) (node (node (node (lf 11208351879) (lf 126453501706256) (lf 11208351879) (lf 11208351879)) (lf 1044931881915941000) (lf 1794253) (lf 1135037413930401964)) (node (node (lf 10403111059) (lf 16912449571) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 5839151123) (lf 17249034431)) (node (node (lf 12550627475) (lf 125358687682646) (lf 12550627475) (lf 12550627475)) (lf 9224227824150620029082) (lf 15101305051) (lf 3195173)) (node (lf 106113677893785) (lf 1441187619047702560) (lf 13134568226422340206628) (lf 3473751))) (node (node (node (lf 92919001325703) (lf 125354526933016) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 100344827939109294114897932) (lf 1657384043480219696)) (node (node (lf 30238247673875) (lf 105565196386356) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 52232641470487) (lf 141304224751841)) (node (node (lf 121508719730829) (lf 138553766936676) (lf 121508719730829) (lf 121508719730829)) (lf 95507501207548606221221916) (lf 1826911) (lf 3244337)) (node (lf 1859747) (lf 680003) (lf 13208364209916567142438) (lf 3228003)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724199943) (lf 5839052807) (lf 136904835899561)) (node (node (lf 918828892453707908) (lf 16644276252) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 16040730831) (lf 140754200363224)) (node (node (lf 14429642887) (lf 16644489270) (lf 14429642887) (lf 14429642887)) (lf 1396149973036711974) (lf 136904298930391) (lf 3383707)) (node (lf 855771900466610318) (lf 9298023808194401632412) (lf 1843297) (lf 3375425))) (node (node (node (lf 882795696314450053) (lf 83572547584016) (lf 882795696314450053) (lf 882795696314450053)) (lf 8486322024707295297670) (lf 7046995977) (lf 7315693613)) (node (node (lf 114908697043081) (lf 15033172003) (lf 114908697043081) (lf 114908697043081)) (lf 8781505959783715618958) (lf 794705) (lf 1711436585126035516)) (node (node (lf 118757994471574) (lf 15301640259) (lf 118757994471574) (lf 118757994471574)) (lf 4094124083) (lf 14698569883) (lf 3473689)) (node (lf 53330676293649) (lf 1581247) (lf 9445746397716005191840) (lf 3490121))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 483363) (lf 1925327) (lf 13503516619794991923246)) (node (node (lf 14161240211) (lf 12886278208) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 14698602707) (lf 16846282943)) (node (node (lf 51129505521685) (lf 16644751446) (lf 51129505521685) (lf 51129505521685)) (lf 68723839311931) (lf 14832853149) (lf 3211559)) (node (lf 123708011454621) (lf 106115691421857) (lf 128108474179749) (lf 3277149))) (node (node (node (lf 92919001391241) (lf 16644243480) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 14027432077) (lf 811091)) (node (node (lf 47832447000599) (lf 123157382692916) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 1540278906820018198) (lf 1157563659344150720)) (node (node (lf 8117414157133615939724) (lf 138553901154406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 1576312102422495310) (lf 3424565)) (node (lf 10773132750418740527108) (lf 1728707) (lf 131407143526599) (lf 3457381))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (lf 125905692598437) (lf 6778560517) (lf 1044962122311188646)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307602444) (lf 14832738445) (lf 2056403)) (node (node (lf 100615582834835) (lf 16644472884) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136125460) (lf 122610110881943) (lf 3227907)) (node (node (lf 12819112091) (lf 16913465468) (lf 12819112091) (lf 12819112091)) (lf 139101174472885) (lf 15101321431) (lf 3408183))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 118211393151111) (lf 893035)) (node (node (lf 13892722831) (lf 12080930868) (lf 13892722831) (lf 13892722831)) (lf 7449468967) (lf 16040845519) (lf 16980599003)) (node (node (lf 13745439023113) (lf 123158187999296) (lf 13745439023113) (lf 13745439023113)) (lf 105015642841255) (lf 16711884953) (lf 3522833)) (node (lf 999903581216882830) (lf 35738356211759) (lf 12986944728738600452128) (lf 3522881))) (node (node (node (lf 2617368583) (lf 98965710602256) (lf 2617368583) (lf 2617368583)) (lf 128104984289445) (lf 1477237857751433224) (lf 139104127590605)) (node (node (lf 7674638256168252850316) (lf 15436374118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 123709085556881) (lf 141304224522429)) (node (node (lf 1270064574820999186) (lf 1597547) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 12819341499) (lf 68725718605853) (lf 3277083)) (node (lf 10805780625) (lf 12819292335) (lf 6913040483) (lf 3260747))) (node (node (node (lf 1677795335) (lf 98966247473176) (lf 1677795335) (lf 1677795335)) (lf 1925293) (lf 5436448837) (lf 7449976881)) (node (node (lf 15944596496389) (lf 15302197348) (lf 15944596496389) (lf 15944596496389)) (lf 3691421747) (lf 14832836805) (lf 137454927200446)) (node (node (lf 85837127663781805736230924) (lf 15772418144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311925) (lf 123709890863261) (lf 3195179)) (node (lf 303139) (lf 1153027620231151776) (lf 1062975421309026468) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 125907840311429) (lf 7047274597)) (node (node (lf 112710479126669) (lf 13087506460) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 5436465223) (lf 1728691)) (node (node (lf 14429659287) (lf 13087719478) (lf 14429659287) (lf 14429659287)) (lf 103366241173668) (lf 999917878962176150) (lf 3318163)) (node (lf 10403111055) (lf 103915996946589) (lf 14967070935) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 963883583311200390) (lf 1941739)) (node (node (lf 927837190414786694) (lf 12886237248) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 6510223439) (lf 16846119099)) (node (node (lf 1261025489527685140) (lf 15772155968) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 104465887019174) (lf 6376104027) (lf 3277077)) (node (lf 53328528777241) (lf 12953575611) (lf 123710025179345) (lf 3293509))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 1135037413930598604)) (node (node (lf 1543675923) (lf 1925283) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681342992) (lf 123159329734800) (lf 1139548160517701820)) (node (node (lf 12550643867) (lf 16912449603) (lf 12550643867) (lf 12550643867)) (lf 12819325107) (lf 68725718491165) (lf 3490077)) (node (lf 15100813457) (lf 35738356260913) (lf 1876069) (lf 3359063))) (node (node (node (lf 9739988966106397196292) (lf 13087473688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532067) (lf 7315497029) (lf 1657385143260479536)) (node (node (lf 10182728842672787832836) (lf 2031784) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3691405331) (lf 14765670596) (lf 17249018081)) (node (node (lf 121506572230797) (lf 15301697636) (lf 121506572230797) (lf 121506572230797)) (lf 68723570810925) (lf 16980353181) (lf 3326251)) (node (lf 1351843) (lf 1597507) (lf 13208364209916567371846) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (lf 8412490009117514285188) (lf 5839118407) (lf 136904835916005)) (node (node (lf 112711552835717) (lf 126454307012636) (lf 112711552835717) (lf 112711552835717)) (lf 15906349229) (lf 7449862223) (lf 17181909224)) (node (node (lf 14429642899) (lf 126456051843126) (lf 14429642899) (lf 14429642899)) (lf 12617949348) (lf 15101272279) (lf 3449251)) (node (lf 12819030159) (lf 7084401006900703232156) (lf 14967038159) (lf 3277119))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (lf 6715398561535624495238) (lf 4765294601) (lf 1941613)) (node (node (lf 82209907429036952849072136) (lf 1597603) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819226767) (lf 663629) (lf 1711436586065690684)) (node (node (lf 119307280507017) (lf 14362894422) (lf 119307280507017) (lf 119307280507017)) (lf 855784546461073558) (lf 8255135771) (lf 3375385)) (node (lf 35736342700049) (lf 12953575607) (lf 123709622460577) (lf 3408201))) (node (node (node (lf 13355835527) (lf 9664552976) (lf 13355835527) (lf 13355835527)) (lf 876589) (lf 1925325) (lf 1957999)) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 1761491) (lf 17248936159)) (node (node (lf 14698111123) (lf 126458199326806) (lf 14698111123) (lf 14698111123)) (lf 1548349) (lf 139103322218715) (lf 3227941)) (node (lf 123705863938201) (lf 1441187619047604256) (lf 13134550210374361710628) (lf 3490135))) (node (node (node (lf 84122371432581) (lf 126454038577176) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 14027432133) (lf 1007715)) (node (node (lf 47830433718291) (lf 12080144436) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 52232641372183) (lf 141304224751809)) (node (node (lf 846764701413228684) (lf 15435915366) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115557187765) (lf 53332690034775) (lf 3326257)) (node (lf 1351717) (lf 811075) (lf 131407277777095) (lf 3375461)))) (node (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 56630687948871) (lf 136355080093924)) (node (node (lf 1171471) (lf 138548935098396) (lf 1171471) (lf 1171471)) (lf 3288719399) (lf 14027448463) (lf 2056315)) (node (node (lf 14429905047) (lf 138550679928886) (lf 14429905047) (lf 14429905047)) (lf 1396149973036711958) (lf 123709622509721) (lf 3211529)) (node (lf 999887088542466190) (lf 9298010295745849426076) (lf 53332690051153) (lf 3408193))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 97318121824421) (lf 1477237857751449668) (lf 8389501005)) (node (node (lf 114910844559501) (lf 15033720928) (lf 114910844559501) (lf 114910844559501)) (lf 1450033) (lf 6510223377) (lf 141304224768221)) (node (node (lf 118757524684936) (lf 15302418532) (lf 118757524684936) (lf 118757524684936)) (lf 4228341811) (lf 9224371956933029675162) (lf 3490073)) (node (lf 10805813401) (lf 12819325111) (lf 9445746397716005126304) (lf 3539273))) (node (node (node (lf 7305658333200028598407) (lf 85772107743256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994736881380318609442) (lf 1794243) (lf 16040911055)) (node (node (lf 945853788618670227) (lf 1376323) (lf 945853788618670227) (lf 945853788618670227)) (lf 864788446912544936) (lf 14430134419) (lf 140754267521246)) (node (node (lf 51129237020685) (lf 138552827412566) (lf 51129237020685) (lf 51129237020685)) (lf 68723570860085) (lf 139103053766813) (lf 3227943)) (node (lf 123705863905425) (lf 106115557105825) (lf 130307497435301) (lf 3342685))) (node (node (node (lf 756688309476966532) (lf 138548666662936) (lf 756688309476966532) (lf 756688309476966532)) (lf 4094009381) (lf 14832738501) (lf 811059)) (node (node (lf 47832446984211) (lf 125356405981236) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 1540282755446259734) (lf 3162371)) (node (node (lf 990895282651873420) (lf 2031723) (lf 990895282651873420) (lf 990895282651873420)) (lf 139100906021045) (lf 15101321435) (lf 3473717)) (node (lf 10773348923200854310916) (lf 1859779) (lf 127008828350631) (lf 3506533))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063557) (lf 11953940561512599404548) (lf 1071984270166769830)) (node (node (lf 95117487743109) (lf 100066027552796) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 15906480269) (lf 2056371)) (node (node (lf 118207768879251) (lf 138550545711156) (lf 118207768879251) (lf 118207768879251)) (lf 1387137825643986964) (lf 119311441649815) (lf 3252619)) (node (lf 10805764239) (lf 106115557073053) (lf 15101321423) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (lf 96218610196615) (lf 127007486173319) (lf 909419)) (node (node (lf 11745222791) (lf 12214255651) (lf 11745222791) (lf 11745222791)) (lf 7449600047) (lf 16040714383) (lf 16980598971)) (node (node (lf 18143619751945) (lf 125357211287616) (lf 18143619751945) (lf 18143619751945)) (lf 105015642841239) (lf 136904298930329) (lf 3391763)) (node (lf 1318945) (lf 1432179870104240174) (lf 1585320401457250336) (lf 3547567))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (lf 128104447385737) (lf 647245) (lf 139104127590573)) (node (node (lf 7674638256168252850312) (lf 876579) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4362477613) (lf 123159329751244) (lf 1153060609606910172)) (node (node (lf 1270064576834273307) (lf 1925315) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 12685107379) (lf 68725987057741) (lf 3293467)) (node (lf 12953329817) (lf 1564855) (lf 106993846205060452603936802) (lf 3293515))) (node (node (node (lf 1140924421) (lf 100065759117336) (lf 1140924421) (lf 1140924421)) (lf 1433763) (lf 6241787981) (lf 7315726385)) (node (node (lf 29139004497941) (lf 15436415078) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 120960776290500) (lf 17249050873)) (node (node (lf 103914654638235) (lf 16644833376) (lf 103914654638235) (lf 103914654638235)) (lf 35738221912093) (lf 139103322218653) (lf 3244331)) (node (lf 319523) (lf 9445602264933595480224) (lf 1062977070777794724) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 125906229502117) (lf 15369543813) (lf 7047274597)) (node (node (lf 112711552868493) (lf 117658213859356) (lf 112711552868493) (lf 112711552868493)) (lf 11611185293) (lf 6376005711) (lf 137454121795762)) (node (node (lf 100615582834823) (lf 117659958689846) (lf 100615582834823) (lf 100615582834823)) (lf 12617949362) (lf 972895731106496662) (lf 3326211)) (node (lf 12819062935) (lf 139100905971885) (lf 14967070935) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 127004935774343) (lf 1035941177349128326) (lf 1958123)) (node (node (lf 1187857) (lf 548899) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 663631) (lf 2072701)) (node (node (lf 1261021641035644936) (lf 16644571200) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 104465887019158) (lf 6241869907) (lf 3293461)) (node (lf 35736342732817) (lf 12953575611) (lf 141302345474257) (lf 3342661))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 1044928033423917192) (lf 1695949) (lf 1135037413930598572)) (node (node (lf 1812127763) (lf 2031651) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 1728595) (lf 1153060608667254972)) (node (node (lf 14698127515) (lf 16913031292) (lf 14698127515) (lf 14698127515)) (lf 12819325083) (lf 12839366271999406604316) (lf 3522845)) (node (lf 15101075617) (lf 35738356162593) (lf 59930162274341) (lf 3408215))) (node (node (node (lf 84122371432583) (lf 117657945423896) (lf 84122371432583) (lf 84122371432583)) (lf 1925307) (lf 7315628109) (lf 1657385143260282928)) (node (node (lf 10182836931262867980292) (lf 16912810108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282405043) (lf 14765719748) (lf 17249018049)) (node (node (lf 121508719730843) (lf 15772450916) (lf 121508719730843) (lf 121508719730843)) (lf 68723570810909) (lf 139103053652125) (lf 3391789)) (node (lf 1368227) (lf 565315) (lf 13208364209916567371814) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 8412526040113556504708) (lf 6912860231) (lf 128108608659625)) (node (node (lf 112711552966797) (lf 10469859356) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 14027448519) (lf 17181909208)) (node (node (lf 118209782145171) (lf 12214689846) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 16711885015) (lf 3514795)) (node (lf 14966513807) (lf 9298023808194401697964) (lf 1827031) (lf 3326271))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 7047012361) (lf 8389501029)) (node (node (lf 82209907429036952849055752) (lf 14362001443) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040583343) (lf 6510223437) (lf 1711436586065559612)) (node (node (lf 87971199107208) (lf 15033172035) (lf 87971199107208) (lf 87971199107208)) (lf 1531963) (lf 14967087323) (lf 3408153)) (node (lf 53328528744465) (lf 12953575599) (lf 9445746397716005191888) (lf 3424585))) (node (node (node (lf 11208417415) (lf 15771762704) (lf 11208417415) (lf 11208417415)) (lf 385059) (lf 1695939) (lf 7449927759)) (node (node (lf 14161207443) (lf 12080971828) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 1794259) (lf 17248936127)) (node (node (lf 981886983818403986) (lf 14362173526) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026805) (lf 123709890977949) (lf 3309861)) (node (lf 106113677893777) (lf 1441187618913386528) (lf 13134568226422339960868) (lf 3539287))) (node (node (node (lf 92918464454789) (lf 10201423896) (lf 92918464454789) (lf 92918464454789)) (lf 4094042157) (lf 14832771277) (lf 1007699)) (node (node (lf 30238247673863) (lf 13087703092) (lf 30238247673863) (lf 30238247673863)) (lf 12282388627) (lf 1540282755446358086) (lf 141304224555201)) (node (node (lf 990879889489084556) (lf 15772467302) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115557187741) (lf 53332690001999) (lf 3375413)) (node (lf 55528894341157) (lf 1614019) (lf 131407277777063) (lf 3391845)))) (node (node (node (node (lf 872488965) (lf 3539313) (lf 872488965) (lf 872488965)) (lf 56628540137479) (lf 56630687883271) (lf 128108541542568)) (node (node (lf 9731956871) (lf 1376291) (lf 9731956871) (lf 9731956871)) (lf 4228259887) (lf 14966972615) (lf 8389615707)) (node (node (lf 118209782145159) (lf 12885450816) (lf 118209782145159) (lf 118209782145159)) (lf 1396146124410372118) (lf 136903762043033) (lf 3178765)) (node (lf 999903581619568790) (lf 9298023808193998979228) (lf 53332690051105) (lf 3440961))) (node (node (node (lf 1543577607) (lf 9663963152) (lf 1543577607) (lf 1543577607)) (lf 92919941079177) (lf 1477224662940811272) (lf 8389500973)) (node (node (lf 6493974569610265067656) (lf 15301640227) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 663569) (lf 139105067180221)) (node (node (lf 972865490711134344) (lf 15435874371) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228341787) (lf 1810525) (lf 3522841)) (node (lf 10805813393) (lf 12819325111) (lf 9445746397715736690848) (lf 3162443))) (node (node (node (lf 1122313) (lf 10200834072) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 1925339) (lf 16040911023)) (node (node (lf 15944596496403) (lf 1597608) (lf 15944596496403) (lf 15944596496403)) (lf 797232803100295312) (lf 14698569875) (lf 140754267521214)) (node (node (lf 51131384569877) (lf 125359358771296) (lf 51131384569877) (lf 51131384569877)) (lf 68723570860061) (lf 15101305037) (lf 3309863)) (node (lf 123708011454617) (lf 141300197728433) (lf 1062977070778040516) (lf 3211615))) (node (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (lf 7315234853) (lf 15906480325) (lf 679987)) (node (node (lf 47832446984199) (lf 126455917625396) (lf 47832446984199) (lf 47832446984199)) (lf 33538661720085) (lf 119311441748167) (lf 3187075)) (node (node (lf 990895282853224588) (lf 2031851) (lf 990895282853224588) (lf 990895282853224588)) (lf 139100906021021) (lf 15101321435) (lf 3506485)) (node (lf 10773348927598900822020) (lf 1613893) (lf 131407143297191) (lf 3539301))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13da4c3c41909ed 0x1a4c4c41d0aee 0x226a4c5c0fd01fe 0xd541b186cd0ada) (w 0x1ce441287e8931b 0x8341c68314931f 0x264e177832e9323 0x9c24cac2070629)) (q (w 0x1fda1d7c3af0772 0x266640a8997905e 0x1cd438d87cd09f9 0x2624cec1311337) (w 0x164c285499f8902 0x268e41c87cc9343 0x269e27e89a58f66 0x1cd44d4c8390f05))) (q (q (w 0xb94096831d1357 0x26be417882c935b 0x26ce35989b18fce 0x1d440fe49b58b46) (w 0x26de00386fd0dfe 0x180a4dcc2b90159 0x3ec09649bb8d16 0x26fe34286dc937b)) (q (w 0x13e44e0c9a30e69 0x271603581311387 0x13a24e3c67f09f1 0x272e36389c98d0a) (w 0x1b1a4e6c2e50639 0x43428649cf8d46 0x40c084801a93a3 0x1acc4d7881493a7)))) (q (q (q (w 0x39c18249d58cd6 0x276633f836313af 0x241c4edc6e7139d 0x72409f49dd920a) (w 0x27862e285ec93bf 0x1b2a3a5c82f0e95 0x24ba4f1c6a30dd6 0x1e724f2c967039e)) (q (w 0x1b9c49849e7905e 0x20a43e049e98dde 0x27b61dd819a93d7 0x278a4f7c6a30d95) (w 0x20e43f249f1870a 0x162c37885ba93e7 0x1b9c34949f5839e 0x27e6412877a93ef))) (q (q (w 0x169a4fdc7e50b4d 0x27f63d187170fda 0x27a44c286eb125d 0x201440d87d293ff) (w 0x280e4d487769403 0xcba502c3c70665 0x27cc3e64a07878e 0x1fb2505c4f71413)) (q (w 0x283e3d18a0d8fde 0x522508c9e70ef1 0x219a1a0c5350682 0x71c4f64535940e) (w 0x284e41787e693db 0x285638b87a307a9 0x1b2250bc79d07ad 0xbbc5034a198d46))))) (q (q (q (q (w 0x16a450a87ec9437 0x28764fe83d6942b 0x804104896f04e1 0x1ba44f74a1f83da) (w 0x288e41c882a9443 0x9c2512c9a90f35 0xb541384a278402 0x28ae0de819c9453)) (q (w 0x204a180c2e50601 0x1d32516c8011072 0x26643394a2f8e2e 0x1dac3f187c69463) (w 0xc3a519c25d089a 0xeec1f44a3585e6 0x1c443b64a37838e 0x1354274476d84ba))) (q (q (w 0xecc11583329473 0x28f61dd81a29477 0x274251fc3910d95 0x6f409c49d18b2e) (w 0x290e2b684e89483 0x29162ad856b08c1 0x9c2523c2ef061d 0x20bc3bc4a49850e)) (q (w 0x23444a5801a9497 0x29363f7877e9297 0xcca527c14b01b9 0xefc1384a51844a) (w 0x294e3738694877f 0x93a52ac3b3065d 0x200252bc1ed03de 0x296e3fa8a599072)))) (q (q (q (w 0x14f252ec68d0661 0x71c09b4a5f8d4a 0x1dae3b5825c94c3 0x2882386c2730e1a) (w 0x162c2df4a638ac2 0x8bc1284a658392 0x14dc23e846094cf 0x29a62df85c1093e)) (q (w 0x54626f81510a79 0x137e0e7858b1479 0x43445c893513a5 0x28f62a5816493a7) (w 0x7bc0f883311151 0x29b651283d294d7 0x29be38d8783063d 0xc144fcc9f91061))) (q (q (w 0x39c2a5836f0d6e 0x291652284e894e3 0x1ada539c8251061 0x29de1858a7593f2) (w 0x2fa53cca110609 0x6c42d24a7b810a 0x29f64d4882a8b4b 0x1c6c53fc79b07a5)) (q (w 0x29b418d4a81834e 0x18dc2f088729507 0x279c4164a858c6a 0x194a543c3d313cf) (w 0x29e41eb4a8988fe 0x2a3653a83029517 0x1e0c18d83a10dc9 0x10b426a8a44951f)))))) (q (q (q (q (q (w 0xf5a548c05b07f2 0x20943e84a9386d6 0x2a562fc86988fa3 0x1fa454bc8250f6d) (w 0x169c54dc4431533 0x2a7e35186dc953b 0x1c123c3c8250f0d 0x1c3b38aa19046)) (q (w 0x178c14886529547 0xa441294aa58bbe 0x9c2553c6530516 0x14fc2764aa9871e) (w 0xdf61be8aa89557 0x1c550caa10f85 0x26cc2d04aa9889a 0x19dc31e85471367))) (q (q (w 0x2abe34386e4955b 0x262c4338535078e 0x14d6078886b10be 0x1a3c558c6d3065d) (w 0x20b435b4ab385ee 0x152c1b58ab58e26 0x52c2d3885d0fce 0x19dc0d181a5034e)) (q (w 0xd940d38a82956f 0xbcc06c8865033a 0x2adc1d086d30d1e 0x7400d8ab310ce) (w 0x1f0c38387050a6a 0x3c42798aad089a 0x19fc267886b10ee 0xd945404a8389a2)))) (q (q (q (w 0xc8c432819d0f06 0x1a3c1d082f301b2 0x219c43482190dca 0x2ab64d886b69503) (w 0x152c1b58ab78b52 0x6940d3814b10ba 0x1e0a55cc6770346 0x1b4c55c49f393e6)) (q (w 0x133c4348ab31502 0x29f418f4a818cfe 0x219454283650d6a 0x59c276830f0072) (w 0x68c0d2815702d2 0x1aac369832f10ce 0x20ac35a41678d0e 0xc543c183550e36))) (q (q (w 0xbec1038323150a 0xc941a6823510ce 0x1b9434783a1055e 0x7bc540801b02ce) (w 0x19dc26788690432 0x19c00341678cfe 0x1c1c41d80630e0a 0xffc3e181bf087e)) (q (w 0x152c276844d10ba 0x1f942d4853f0a8e 0x21ac43b885f0f66 0x289c1884169834e) (w 0x6845378168864b 0x354069868f0da6 0x5a610c83170242 0x218a1a6c40f1549))))) (q (q (q (q (w 0x5a443386d3845a 0x13442698a8302ce 0x104c1fc84cf0cfe 0x17e402d821903de) (w 0x21f443785fd0bfe 0xc0a0b3c4bb10d2 0x21941b2816985ca 0x2a9c2f081f50412)) (q (w 0x1ecc21f805f10c6 0x2a941ff887d0eee 0x1aac5474a2790f2 0x814432827105ca) (w 0x1ad253ec8790412 0x2a3c389869d105a 0x10fc1b282e50f6a 0x2a9c18a805f10ca))) (q (q (w 0x2a142f08653052a 0x8640f7822914fa 0x21e455283ff10fa 0x218c25d8a270e36) (w 0x17e420986d310ce 0x1f0a513c5fd0bfe 0x2a842264a7d9046 0x13dc27d85750a6a)) (q (w 0xc8229ac86b10ee 0x1d944c5825d0746 0x196c40587030e02 0x19cc33582c70582) (w 0x1c6c38b88130f16 0x101429a87cd0faa 0x21ac43b885f0802 0xc6a29ac6130976)))) (q (q (q (w 0x19d433e86b5079a 0x20b440b85d10ce6 0x1c4c38a87830fee 0x1ecc3da87b70e36) (w 0x18dc25d8535087a 0x19d42e945358c26 0x86429a88668e07 0x1fde17783108a6b)) (q (w 0x289c43986d30a69 0x1bbc43e886902ce 0x128c24f86950dce 0x10b422784590916) (w 0xfe454a851710de 0x17e402d85e90826 0x157429e41678bfe 0xbc41384535829e))) (q (q (w 0x202e32285e08da7 0x9c24c5c2e50635 0x1c3a1bfc37f0726 0xa2c544470f8e22) (w 0x8242f082530bc6 0xef414682708e23 0xbbc4c98311061e 0x289e17a868e877b)) (q (w 0x168a356c4db0d5a 0x268c4154a818fce 0x1f563f787d49507 0xbd41384a858f16) (w 0x2a3e2fc86949513 0x16a4509ca130ef1 0x7d41834a95860a 0x2ace25d85a69543))))))) (q (q (q (q (q (q (w 0xf4a55cc9b10b51 0x2af62d18abb941e 0x10b2505ca0b0b45 0x284c1824abf87f2) (w 0x2b0631b89129427 0xf4a543ca870d6d 0x2b161828ac39422 0x6e4563c4bb0b51)) (q (w 0x23f41b289269593 0x1adc31a86370bbe 0x2ab42d14acb8d66 0x2b3e50485a2959b) (w 0x31a568c5170d25 0x127c2164ad3837e 0x2b5e355827095ab 0xf5c56cc9e70d69))) (q (q (w 0x2a1418f4adb86ca 0x3ec17284fd15bb 0x2b8631f86b495bf 0x1cfa571c7ef0f75) (w 0xe1c1d7473f8e32 0x2b960e083eb07d2 0xf92573c4c10b4d 0x1c140034ae98382)) (q (w 0xaa41f14aeb8e0e 0x6dc2d44aed855e 0x2bc60a6819e95df 0x1aca579c3550d6d) (w 0x2a241974af588da 0xc3257bc1ef0462 0x1c643c64af985de 0x2654179801a8f1b)))) (q (q (q (w 0x8a41384afb861e 0x2bfe31b88e495fb 0x1e020bdc14d02f5 0x2a8c12e47818e32) (w 0x2c0654c85a89547 0x10f2577c4bb15dd 0x1d9c12e4b038976 0x2c1633a85d08ecf)) (q (w 0x9c2583c7c30899 0xdec1384b0986ea 0x2c2e57d837b871a 0xc92586c9e70d75) (w 0xc9631986870696 0x1c4c587c7e7158d 0x206640d88189623 0x16a43398b138fd6))) (q (q (w 0xe842b986e4962b 0x2c6654c843c962f 0x184c21e4b1b8b52 0x2c7e0a7853c963b) (w 0x1cda590c6a90b22 0x1ed2591c779105e 0x1c6440f4b25932e 0x1f238cc7a50ce6)) (q (w 0xa34187407d8062 0x1ee640d87b8964f 0x36417d4b298e76 0x64e0c980be81b3) (w 0xf52595c08502fd 0x5341a94b2d8f3e 0x2cc60358842965f 0x4cc599c98f0b51))))) (q (q (q (q (w 0x2cde32385e0966b 0x2ce60dc81ad1111 0x1bf637f86fd000d 0x1a3a37fc14b033d) (w 0x6b42d14b3b81ae 0x2cfe56e84fa967b 0x20b25a0c0fb05ca 0x18cc56b4b119622)) (q (w 0x1c4c2b98a8095af 0x7bc58582349503 0x2d0e41287389617 0x2d1e0968b458f3e) (w 0x1b7a5a4c14b0241 0x1a40994b4b8d46 0x2a3a5a7c0e9169b 0x14fc2744b518dce))) (q (q (w 0x22c0df817e96a7 0x2d5e58c85a696ab 0x6e425d8a130b4d 0x284e073836305ca) (w 0xbcc27680330035 0xa2418882530d1a 0x6a5accafb0402 0xc44347820709b2)) (q (w 0x2c2c2b88b590da6 0x10b4227845908b6 0x2bec34c83250a2e 0x17f42fc822d0452) (w 0x1b4e1fc81ef00b6 0x9c41a583450dc9 0xbbc3fb830f051a 0x17fc02d81ef046a)))) (q (q (q (w 0x2b4c4214afb91d6 0x1c6c39a813100d6 0x2c2e07d87cd15a7 0x19fc18f8ad30f05) (w 0x236c0dc8b0b09f6 0xc4403e86ef0736 0x2abc46c80fb0826 0x10b424f84970946)) (q (w 0xc3a569c8e107f2 0xaa41188ad3155e 0x2bec12f8269055e 0x1a6428b842d093e) (w 0x59c2ff85f90432 0x1b4c54783f900b6 0xc7a569cb510b36 0x178a57dc4fb0cfe))) (q (q (w 0x19fc27d4b0b881e 0x1e0c3e68afa96b3 0xf5c5a281308f07 0x1c5c3f68ac695f7) (w 0x2d7634e8ab696b7 0x4ca5afc3c70dc9 0x29b44c54b6181d2 0x24b4522888896c7)) (q (w 0x2d9628b8698948b 0x5e25b3c05b157d 0x6fc4234b698296 0xf5c1d082cb0346) (w 0x3c438b87a307a6 0x2dae2d384fd0fda 0xd341658ac115b5 0x52c0df801b108e)))))) (q (q (q (q (q (w 0x1b940d281a30d3a 0x1a5b6c919123a 0x1f0c3838705169e 0x1fb42d48547089a) (w 0x1e8c38a87170e72 0x2db41d083d30f3e 0x242c07880f501f2 0xd940dc8917114e)) (q (w 0x322382c4bb123a 0x211c0df808b05ae 0x1ce4098805f00d6 0xf4c138879f0e2a) (w 0x1c1e48c83a10782 0x211c03582cb15f5 0x48406981a1037e 0x15d4382870716da))) (q (q (w 0x6e420983f916d6 0x12ec487891d06ca 0x1c1e04580c48e0b 0x1b944238ad7037e) (w 0xf5c1d082bd0596 0x1f3438d879b07a6 0x24741b281b90e0a 0xc1433c86b68e0b)) (q (w 0x1c4c3bc882d0e73 0x16a45a7c7e70f87 0x1c1444380e70a96 0x127c25d88d90452) (w 0x122c25184970846 0x17e402d81ef089e 0xd940dc85fd0bfe 0xf4a382c91d1212)))) (q (q (q (w 0x1b9438983a10f3a 0x29c4182869d0ef2 0x2dae07383650372 0x12ac03f80c3108d) (w 0x28f402f80b3057a 0x1d3409983d70b52 0x1c5c39b879d0fce 0x6e441688350e26)) (q (w 0x2a043bc4b6d8a96 0xd940dc830516d6 0x1d02540c54b01ce 0x20c0a4871f104e) (w 0x8c16384b70a66 0x168c1858a3d02c6 0x2bc09983d70b52 0x1e743f3877b0e9a))) (q (q (w 0x1c5c15880ad0e6e 0x20d45b687130e2a 0xb9c35b882d1062 0x152c540867905d2) (w 0x2b61b281b901ce 0x14ce5b385171521 0x242438280ad110e 0x16c48e89190dde)) (q (w 0x2b65a881670bfe 0x10b61fc8b650859 0x2d8a382c5f900b6 0x2c4435b471586ca) (w 0x94c2f08afe8e2f 0x17c0fa82bd0c6a 0x4c418183d70d6a 0x1cd43bb879b1056))))) (q (q (q (q (w 0xb9407d87830e36 0x2b5a38fc3650372 0x113411487c70e1a 0x24cc45b895711c2) (w 0x1c5c2a385410e3e 0xe941d186e50d3a 0x7bc20987150742 0x17f42ff85f90432)) (q (w 0x122c1b281670372 0x2b4382849f0846 0x1cf452683048e0b 0x3c438bc12d0e1b) (w 0x39c50985730a1a 0x1354299889d06c6 0x6e417284230a2e 0x1c7e5a8898302ce))) (q (q (w 0x8f404285e10821 0x2a9c27680c70182 0x23bc42d853f037e 0x125c25d806b0b52) (w 0x2274299844f0946 0x1f9409889d900be 0x1e0c38d87350eee 0x25745a080fb099e)) (q (w 0x6e438289830e3e 0x17e410c841307f2 0x2b45a881670bfa 0x1942a38aa88e0b) (w 0x4b409885a901d2 0x49c55085e08e3f 0x18d431b843f124e 0x167c56586b307fe)))) (q (q (q (w 0x1f9441584bb0e3e 0x1c6c39a87770f66 0x19dc26985770f06 0x2d0456f80fb0aea) (w 0x17f42fc82190826 0x22ac1728ad302ce 0x2d44498892b123e 0x152c1b78a948e37)) (q (w 0x291425d8b3901ce 0x108c28b84d50a66 0x24c4496871b1246 0x2d440b383f90e0a) (w 0x2b637780ad05ca 0x1c1627e8a090b4d 0x220a38dcb290261 0x1bbc46d471f8a96))) (q (q (w 0x13ba3a0c0ad045a 0x2d44477474d881e 0x2ac23bdc0ad045a 0x2c744724a138d0e) (w 0x103c089801a948b 0x1a142768aff07f2 0x1a7435b86b50a7e 0x103c25d8a44949b)) (q (w 0x14fc5634a4587fe 0x6c52284ed1503 0x1c4c3da87e70226 0x104c1fc8a4d105a) (w 0x284c34283650372 0x2b4116805b03de 0x1c4e3a0877b02ce 0x1d0626c82f70d1d)))))))) (q (q (q (q (q (q (q (w 0x17fc056871316bd 0x1c4e56988d7093e 0x9c43bdc3c10dc9 0x6fc060808b15ae) (w 0x12ec2d4854b110a 0x4c402f806b108a 0x1f9437788f30372 0x3ec3c188390e6a)) (q (w 0x2b447c890711e2 0x864389822d0452 0x59c2ff841303de 0x127c22d8ad316a2) (w 0x1a5421184a3092e 0x16c2fc842d0bf2 0x20d43bf8738815b 0x10b6292869882cf))) (q (q (w 0x1c12389ca0f0b51 0x147c34c47398976 0x211603a80c0905b 0x31c05f847b098d) (w 0x284e0a78178941f 0x1aca522cac30605 0x13542864a4d8c6e 0xfe42848ad4952b)) (q (w 0x18fc1b686b48a13 0x2a9e50485a09543 0x15ec22689eb0fbd 0x2aa6042884493d7) (w 0x1dea558c349072d 0x1e8c1eb477b8d56 0x16a43f6c7ed0fde 0x2b2e1b788889587)))) (q (q (q (w 0x10b2569c3811611 0x2b60568ad58bf2 0xe661cc8263073d 0x18d431b85e112bd) (w 0x1e0c41c882b0d6a 0x23ec49280fb06ca 0xe7e438891112a2 0xc82501ca030609)) (q (w 0x1b7256fc3d5144a 0x11fc2f04aff8b16 0xffc2774b098bc6 0x19d429f85d1163b) (w 0x39c299889096a3 0xf5a299c0ad12ca 0x13542754b47968e 0xdac0d583d696c7))) (q (q (w 0x19dc0fa839e96d7 0xd941728b410606 0x20e43bb892511f6 0x254443880fb0f06) (w 0x86456a86d31222 0x1bbc2fe85f90826 0x238c11686e712d2 0xe7e0568a8f0dda)) (q (w 0x1bb447186e70da5 0x14322fec0ad151e 0x6ac09680f10b2e 0x145c54884d51122) (w 0x1bb4377892512ca 0xc143bc882f0e6e 0x23ec1b282e50a66 0x249437389690bfa))))) (q (q (q (q (w 0x238c11689110dde 0x2a3c376839f0846 0x20b44384533815a 0x2b42fc839f0a66) (w 0x1fd21cfca8f0dda 0x19f42e945339072 0x17f633d85ec8bf3 0xb4c56946d389f6)) (q (w 0x1a5a3bcc3e907ca 0xb641d747838a42 0x110a416c3e507d6 0x2ac0d04a8f897e) (w 0x2b5605180c69523 0x18125b6c6f90f05 0x5fa5b7c6150b92 0x197c1384b718116))) (q (q (w 0xab414482de96e7 0x1fe25bac3e907ca 0x16042854a7394e6 0xddc1c382708b03) (w 0x2de62c586e096ef 0x17bc35a8a231001 0x13ea400c5c50c6e 0x4aa511c5f31402)) (q (w 0x11025bdc4431652 0xa3c0bf4b7d964a 0x2dfe33d85f0851f 0x180a5c0c9a50881) (w 0x209440b4b838b92 0x5040188310970b 0x296e52d85d2970f 0x2dda5c4c9990cd9)))) (q (q (q (w 0x2e2e1f483eb0762 0x20123fcc8250ff1 0x16142df48059036 0x2e3631b86b4904b) (w 0xcb25c7c4130c11 0x2e461da86df0bee 0x1fea5c9c4390bad 0x185434c47fb9036)) (q (w 0x1ede5c287b6972b 0xfaa5c2c2a907d1 0xee41d78ad305b2 0x104c3024b978ef2) (w 0x8c41964b998432 0x2e765bf84fa9737 0xcb25cfc3ab04e1 0x145454a4ba1876a))) (q (q (w 0x2e8e1ff85d4952b 0x1f325d2c14d02f1 0xaac52445338a66 0x292602886048f9b) (w 0x1eee3f787bb0885 0x2e9e30486830dbd 0xc425d4c4bf0889 0xab436f4bab8d16)) (q (w 0x2ebe243809a975b 0xcb2387c70f000d 0x17ca5c2c3b1170a 0x28c0d14bb18832) (w 0xefe1e283be9767 0xc425dac2690735 0x195436f4bb78422 0x2eee159832c9773)))))) (q (q (q (q (q (w 0x2ef635183c50dbe 0xbbc4c982af0661 0x2c9e5938310977f 0x1e925e0c6550dc9) (w 0xac40d147a58f4e 0x19ca5e1c3c30666 0x17142f84bc5897e 0xa1c16e4bc78832)) (q (w 0xef65df83bc85bb 0xdf25dfc3b51325 0x1a5a5dec2ef177a 0x14c05f4bc98df2) (w 0xebc1f44053809e 0x15c1964bcb839e 0x2f3e25f883a979b 0x2b5a5e8c56109d1))) (q (q (w 0xde41384bd3855a 0x18244bc4bd58712 0x97c134839c97af 0x2f541568b4a97b3) (w 0x2f7634386de97b7 0x13aa5efc9a50885 0xecc1994be18066 0x2f9614585e097c7)) (q (w 0x1b825f3c10b0275 0x19e434e831d0742 0x113453e87aa97d3 0x2fae0858a0694fb) (w 0x1a0c2f24bed85de 0x9c41e086e097df 0x129c4dc4bf195ae 0x267e01b899e9373)))) (q (q (q (w 0xbea11cc1ef0471 0x18bc33142fb83e2 0x10ae1fc842a8cc7 0x172a217c3f9085d) (w 0xfdc20845cb87fa 0x8d60f782348823 0x8da11dc1ef0475 0xfe4218423783de)) (q (w 0x1936316864c8863 0x194a328c62d0ca1 0x18b432746538c5a 0x8560f682148c9f) (w 0x85a109c1ed0425 0xd4406c421783da 0xd4628c8b6281b3 0x8823e6c1ed0f99))) (q (q (w 0x79c111422183ce 0x101e1f784068447 0x7ea210c3f10841 0x189c32d41fb83ca) (w 0x171e31485c68cb7 0x7fa0fec1e503f9 0x46451d41ff83ca 0x28ee0e88aa88c53)) (q (w 0x1e0a554c60f178d 0xfdc5344bc78de6 0x20b60e5882c94d3 0x20025edc3df17b5) (w 0x7944db48018c1a 0x1c2e3858006936f 0x1a380c701000d 0x1c9c06840078e12))))) (q (q (q (q (w 0x1c263b1825c81a3 0x972393c76504b9 0x1dbc142425d8ed2 0xd0e3c78342850b) (w 0x11323b1c7bf0899 0x1f1422647658f82 0x1dbe3e3844c8ed3 0x11ca226c7c90899)) (q (w 0x1fcc2e344738f96 0x1a0641086808b8f 0x3421a1c8390685 0x20bc14240d1905e) (w 0x1a064178680850b 0x11ca391c81b0e45 0x1fbc39e44739036 0x1d3e3d3874e8e7b))) (q (q (w 0x1c22392c7a70e49 0x209c3b14709904e 0x1d4e41487528ec7 0x1c9a380c8290e01) (w 0x20a43b247279052 0x1cae411872a8ecb 0x1d723aac8230ea9 0x208c3d5475d9046)) (q (w 0x171e41185c68f1f 0x972003c80f000d 0x203c3b4425d901e 0x1c863f187208ed3) (w 0x1d1a397c7e30e5d 0x1f8c3d647478fc6 0x1eae3f187b08f4f 0x1c2a3d6c7e30fc1)))) (q (q (q (w 0x1f8c3b7470b8fc6 0x1e5e3cc87968edf 0x1d223acc7990eb1 0x1e643b047498f32) (w 0x1cc63cc87308ec3 0x6a3bac7990ee9 0x115c00d4799928e 0xfee1fd801a88af)) (q (w 0x6a1fbc3f70035 0x251400d47b19162 0xfb61f6801a8f7f 0x6a1fcc3f90035) (w 0x114400d43fd87fa 0x117622e801a88a3 0x6a3e0c8df0035 0x248400d47c5927a))) (q (q (w 0x1f264a7801a8f8f 0x6a3e5c9350035 0x250400d47e1921a 0x1fbe436801a8fc7) (w 0x6a3f9c9390035 0x212c00d480f91ee 0x6e446801a9037 0x118200cc01908c1)) (q (w 0x3c2304821916a 0x5600a8460801f 0x1e62230c8cd1041 0x7cc2e54799919a) (w 0x3660f880d88b97 0x1efa3d8c1e30f61 0x22cc1f647bf9196 0xff60f983fc87db))))))) (q (q (q (q (q (q (w 0x1f022e3c1eb0b8d 0x23043e247c19142 0x1f1e45687c68f8b 0x1f2a3e4c8d50f91) (w 0x22a43f047cb9172 0x1f8e46287e28fc3 0x1fca3f7c8610fdd 0x229440747f3917a)) (q (w 0x206e420881a901f 0xcca00dc8810035 0xf645ed482195ee 0x1c4630d871087b3) (w 0x208e17482e71545 0xc4459380310429 0x5400c894a904f 0xfda414c97f001e))) (q (q (w 0x1812417c10f020a 0x161c00a4839845a 0xa5436548418afa 0x1a14436c6511097) (w 0x272c27484ef08fe 0xe6c187488d8ac2 0x22a634386ab164e 0x824458c2f30621)) (q (w 0x237e1df832e916b 0x2f1247bc3ff09d5 0x23fa486c2cb0c6e 0x106c57549218832) (w 0x24d627c84fd09a6 0xbbc49cc2070621 0x297411583fa927b 0x21b643686c69283)))) (q (q (q (w 0x13a44a2c4d907ed 0x11fc436494789de 0x273c351894f89ce 0x2d445c649cb8ac2) (w 0x20544cb89af0d76 0x1f0252ec90d0c6e 0x2f4a551c10f020a 0x2d463718af78512)) (q (w 0x2f541ec83b907d1 0x2f1631a898c87b3 0xf9416982d9173d 0xffc2764b9f87d6) (w 0xf661ec83e497a7 0x2f6e15582b5017d 0x26bc2e986750d65 0x12ec2224bf3932e))) (q (q (w 0x2c06580844497eb 0x2fde24182910ca1 0x1b825fcc5170d2d 0xbc41874bfb8d46) (w 0xb64169827097fb 0x30060798aea97ff 0x300e25884b70899 0x2cba602c6390cd5)) (q (w 0x15cc36e4c0785e2 0x189c3364c098caa 0x136c29a4c0b8c4a 0x207a29ac6a50b1e) (w 0x45406e4c0d8e7e 0x303e0a582f309ba 0x23444bf8bff10b1 0x40400387329823))))) (q (q (q (q (w 0x1cce176831c8203 0x120c3284c1381e6 0x305e2c68828982b 0x1b2a60cc67f0639) (w 0x27c0d14c1b8d4e 0x165c1dd8bfa983b 0x1c3964c1f8dd6 0x26e240809a9843)) (q (w 0x308e42481bf1111 0x1b2a612c5970a15 0x15644144c278906 0x1a8c50c86cb0906) (w 0x30ae3db84449853 0x1c2a60bc595182d 0x643e34c2d81be 0x2fea617c00f002a))) (q (q (w 0x46c60e4c318dd6 0x30d604580be9867 0x174c45f4c37813e 0x300261cc1e503d6) (w 0x18dc2e84c0181ee 0xfbc1fa893b129a 0x18ac35a89809877 0x1e441b94c3d8c4a)) (q (w 0xe9c12e879486e7 0x18ac35947918672 0x19a633485a8987f 0xd7c620c6a10d6d) (w 0x45408d894a86bf 0x31163758a189887 0xdf2623c3c717f5 0x31260f7862f0566)))) (q (q (q (w 0x312e14f829d0641 0x1aea61fc625187d 0xd6c6204c4d84ee 0x314658286b2989f) (w 0x17c2610cc2101dd 0x12542f64c538092 0x11c6294c558922 0xf1c2cb86e098a7)) (q (w 0x17142e84c578d46 0x1f6c06f855098b3 0x316e583876915d6 0x317618986870d95) (w 0x13b262fc46f0ba1 0xd541e94c6189aa 0x9dc35a4c638742 0x2c1435a4c658c86))) (q (q (w 0x319e2568442960b 0x3192634c03907ed 0x1f12321c6430e06 0x31960078019002a) (w 0x1b82626c27b1899 0xffc6304c6b8df6 0x31be39e812c98db 0x30ba634c1ed18d1)) (q (w 0x1a743724c2f925a 0x13ac23e857098e3 0x3c00a87ca98e7 0x111263ac9590032) (w 0xea263bc5a71532 0x1a0c37247958f2a 0x31ee26a851298f3 0x31da54dca9b0b51)))))) (q (q (q (q (q (w 0x1e7c1e94c7d98da 0x2d140994c7f9686 0x15bc2ae8828968b 0x320e35386cc9903) (w 0x321639d87b90889 0x9dc2e986750d71 0x26bc4cb827b04ea 0x32262028440990f)) (q (w 0x1742645c383148d 0x1cf40984c8d94e6 0x13ac23e8410991f 0x324e0058c9189d2) (w 0x32560fa835515f1 0x11f464bc00f0821 0x202264cc4e909d6 0x2b641e94c9b8f1a))) (q (q (w 0x4c44d5832095b3 0x15ee296857a993b 0x327e26a851709d1 0x19ca650c6e71431) (w 0x12843724ca38c6e 0x329e24b84c6994b 0x16a25cbc1cb172d 0x152c2d144b98972)) (q (w 0x7c40f6830c9953 0x32b634383109957 0x32be099898f0b4d 0xc72658c3830629) (w 0x1aca659c79b1352 0x2c341eb4cb58d3e 0x32de1b4863f161b 0x18dc2a5836b1619)))) (q (q (q (w 0x18041598234961b 0x2d0c5964cb98c0a 0x172e31885ca965b 0x328265dc2b70cc5) (w 0x13741fd4c27984e 0x32fe046817e997b 0x291a660c0a30189 0xdec1874cc3977a)) (q (w 0x331e04f80be998b 0x4c2661c6e71985 0x19042e84cc980ca 0x11fc2084ccb8802) (w 0xfc41f7843c999b 0xe9410e831a999f 0x334e10f831e99a3 0x1dac3b3870b1802))) (q (q (w 0x31c01780c499ab 0x335e16283d6805f 0x7ea66cc2250659 0xe7c3014cdb84fe) (w 0x1ad266fc60119bb 0x12842174ce186ca 0x1422672c5f519c7 0x147c34b450980b2)) (q (w 0x33a625d85a099cf 0x1b7a573c1b715cd 0x26bc5c64ceb8cc6 0x33be376869699db) (w 0x33c608181090f81 0xf62679c57309ed 0x106447343d9876a 0x12fc615890c99eb))))) (q (q (q (q (w 0x33de31b8b049857 0x33ba524c04f1491 0x1bbc34b4cf98a4e 0x33f64d184f899f7) (w 0x34062d08cff8fca 0x13e198804f0279 0x13e267bc36519ed 0x33fc2d34d038cee)) (q (w 0x18dc64686ba9a0b 0x33fc2d14c8d86ca 0x341e33b8acc99ff 0x2d2a1ecc6eb07b1) (w 0x1d40a04d098dd6 0x3436051819a9a17 0x19ca551c0751545 0x130458a4d0f8982))) (q (q (w 0x127c2174d118596 0x344e26e850f0a1a 0x1bc0e28109027d 0x195c20b85ec9a2b) (w 0x19c458985a89a2f 0xe42ed82149a33 0x29ce53986ba9a37 0x347609d804d0281)) (q (w 0x10644c38c090bd9 0x2e9e2848ba69a3f 0x1aea690c10d0275 0x2c9c10a4ab99572) (w 0x2dfc4c342158622 0x1804056860296ff 0x34962e485e09a47 0x349e30a85c90bbd)))) (q (q (q (w 0x1f025ddc2b71775 0x264a694c1130232 0x13f25e6c2ef179a 0x2f745d04d2b8832) (w 0x8da5eec2310cbe 0x2ffc5724d2d80ae 0x15b44f14d2f86ee 0x17246914d318716)) (q (w 0x185434a4d338c2a 0x3d407c870e9a6b 0x34de583844d126a 0x34e627e8a010bd9) (w 0x34ee0eb8bff07d5 0x20b269eca010be1 0xab45bb4d2f9a5e 0x7041dd83e50dc6))) (q (q (w 0x1bbc3704d3f95ca 0x268c52c86d29a83 0x350e15482368da7 0x2fa6a2c06b151d) (w 0x18342e94d478512 0x6440bb4d498b8a 0x134467f41918316 0x352e2a0857519ff)) (q (w 0x2b1c4d8c9b10d75 0xf5a6a6c5470c7a 0xc6a626c369189a 0x13ea18dc1e703d2) (w 0x17243474d4f81f6 0x354e17283049aa3 0x502637cc6f0efd 0x6b42d44d5580f2))))))))) (q (q (q (q (q (q (q (q (w 0x35661dd8d409aaf 0xc5418782f318d1 0x3576073812c9ab7 0x13b26afc1b90259) (w 0x1b9c4a64d619ab6 0xfcc1f88d4e9ac7 0x1b8c15c81a29acb 0x35a629184e89acf)) (q (w 0x274626a851913a1 0x5026b5c5870dc5 0x19743044d6d838e 0x35c62ee84ec9adf) (w 0x1b326b9c58b0dc5 0xe243644d758ada 0x7f26bbc6470d46 0x1e041824d798eaa))) (q (q (w 0x35f60de81409af7 0x4b26bfc7810ffd 0x127c28749c19382 0x145c2864d818a1a) (w 0x27064e084fa9b07 0x36160e2807b026d 0x13aa6c3c6e717f5 0x13a223ec4e908fa)) (q (w 0x149467d4c7398e6 0x7d415e824c9b13 0x2d0418183d70432 0x1a525a0c2e506ca) (w 0x1e945a04d8b8dde 0x1cfc098805f0f02 0xfc41f98d4f0fae 0x164c6c14b4181f6)))) (q (q (q (w 0x363e65983d29b1b 0x12ec6674d9186ca 0x3656376869a9b27 0x1a4a6cbc61911b9) (w 0x265c61d4d998c2a 0x157c2774d9b8f9e 0x367e30d88dc9b3b 0x1bb434a4da19876)) (q (w 0x142c02c850c9b47 0x369e23f86509b4b 0x24da6d4c6e70d2d 0x145c6d24dab9b26) (w 0x46c2894dad89aa 0x26664cc866a9b5f 0x19241094db18ba2 0x36d60e185ba9b67))) (q (q (w 0x30ea6dbc68319bd 0x24ec309843d164a 0x4c26dcc3ef07e2 0x32ec3704dbb80d6) (w 0x6e45a04cbb8dba 0x9425a0c8f510d6 0x2740d14dbd80e6 0x1094289409d8742)) (q (w 0x135428c8a42884b 0x37061d783e09b7f 0xf4a6e1c6851b49 0x162c2de4dc58356) (w 0x372626c84e89b8f 0x178a6e5c2970ca5 0x7740a04dcd8b92 0x126424d86e283bb))))) (q (q (q (q (w 0x139c34286c69b9f 0x16da6e8c47508f2 0x33bc4a44dd38b16 0x2b861b48ae09bab) (w 0x375e16584bf0ce1 0x1a626ecc2950ca5 0x2a5c3cf4ddb8c32 0x25242908dd49bbb)) (q (w 0x1ee43058dab1bab 0x19542cb8a9e9b57 0x265c52c8c3b0bda 0xfc466787b50f66) (w 0x24dc25d860b07ea 0x186449f861b1baa 0x1a8c68f4ddf91ba 0x1ecc4cb8a591876))) (q (q (w 0x377c4998ccf0f6a 0x237430c861b127e 0x182c6d587d30976 0x375449b83f507e6) (w 0x377e3778dab8d2a 0xc0a6f0c8190cdd 0x26946674de386ca 0xfcc25d89870c22)) (q (w 0x1ed44cb8da09bcb 0x21aa6d0c60b199e 0x12ec6d08d65085a 0x36ac3738dd5126e) (w 0x1c445a04d659216 0x24ec34c85c90a4a 0x184c02f893f11ba 0x1ee421e843f0c22)))) (q (q (q (w 0x12ec6d08d650fa6 0x377c48f86e7129a 0x242c1f7894307e2 0x242e6d58dd5126e) (w 0x242c4998da116c9 0x375449b84bb0d5e 0x29ca485cdab1ac6 0x15cc2d34b418c6e)) (q (w 0x35960d983d29ac7 0x34926d0c42f0a15 0x146451c4d258412 0x242e48589489473) (w 0x36ae26d858f0a19 0x13a6eac6991291 0x1e941eb404f821e 0x37566cf8dd49bbf))) (q (q (w 0x25226f3c61711b9 0x42c4854dd59baa 0x22cc1df88209bd3 0x178a6f5c90b1286) (w 0x17246f48deb040a 0x17c26f3cde711ba 0x1ecc52c8a050432 0x149c49b86111b26)) (q (w 0x37a46f3893f1292 0x242c1fa83f11baa 0x37561e3832c9b27 0x14fc6464de79216) (w 0x1a3417784e711ea 0x29642f882191bce 0x247c6cb87f5127e 0x36a4377894d1876)))))) (q (q (q (q (q (w 0x24ec1fa83ef07e2 0x10b448586970c16 0x24ee4a48d930a4a 0x139a34bc5250d2d) (w 0x1ba44e74d938ac2 0xcc26f3c5611b2f 0x72409d4de9845a 0x37b6019813c9bd7)) (q (w 0x10b26f7c5251291 0x11f26cfc9491b3e 0x8cc20883ed09b2 0xfc410c85f1127e) (w 0x182c49d890b07ea 0x30ec3fa8a59140a 0x37b44a4842d0c16 0x1abc49d890b1bde))) (q (q (w 0x14946d44c3b9b3e 0x252461d894d1b3f 0x1b9c6cd84fa9877 0x24cc07883f307e2) (w 0x30ec417840f0222 0x182c34b893b1166 0x20be4a4890b085a 0x2d2a49dc60b0d31)) (q (w 0x8243fb4c3b8caa 0x37be1b283d29b37 0x301a6f8c9c7063d 0x10a465e4c078782) (w 0x5da286c5110a1a 0x28a265ec565011a 0x14b42264a29859e 0x14843494df388de)))) (q (q (q (w 0x37de01c82129beb 0x17b42f882a50441 0x37ee2e488389bf3 0x320a68bc6111a2d) (w 0x1fba641c27106fe 0x21e400780150032 0xd3e1a781569bfb 0x37fe34286e916f1)) (q (w 0xc72700c3bf1695 0x268c4d480fb138e 0x38161a282709c07 0x381e36586c7052a) (w 0x2902411c8230609 0xd3c0ce4a418212 0x37ee30b8dfa9c13 0x1aea6bccd790ecd))) (q (q (w 0x129c3314e0b84fe 0x382c1814e0d8572 0x382e4d78a4b06da 0x4da5c2c6871709) (w 0x7a46f14e0f838a 0x1e444f4de383ca 0x384602681030f62 0xef646481e30779)) (q (w 0xb2c41f807b113d 0x22fc30d889e9c27 0x6f443f4b0d961a 0x69c70988d3161a) (w 0x1ec2586c13b0d32 0x384e0398079116a 0x1bbc45585251619 0x149409e4b0d8dce))))) (q (q (q (q (w 0x37aa586cb0d1c2b 0x149e58688bb0a4e 0x20fc43f82cb1525 0x5040d381c5037a) (w 0x22ac37388d30a4a 0xc7c4d4879b0dde 0x42c45381e903ce 0x149e2938e1101e2)) (q (w 0x10645548a0109f9 0x4c407883bc907f 0x152c1b58acc877b 0x186441f88c29403) (w 0x31fc0964a9383ce 0x31fe30c889e961b 0xcb2708c6ed0f05 0x23240f18241077e))) (q (q (w 0x17c1de4241913e 0x1f343cf82511686 0xcb41d0834507a6 0xef61aa82ef1192) (w 0x1ec419285cb1675 0xef402b8225045a 0x78c44f8d9b040e 0x384412088bb0372)) (q (w 0xbbc3fb8b27061e 0xc9625d8a9a8483 0x291c56983b119b1 0x78c12088ab113e) (w 0x78e50d82ef1192 0x7ac0f384190be1 0x78c5f6885e8483 0xef629284ea83c7)))) (q (q (q (w 0x1ec611283c30665 0x2e0a0f1c1e3119d 0x1a341884b3b8462 0x2fb607d831e9707) (w 0xc8a66ccbc7119d 0x20246c3878d0742 0x2a4c46185731552 0x7a40f386950c32)) (q (w 0x2a4e30d86948647 0x229c07d8323117e 0x2fe445b4e1783c6 0x2b7427c4e179c2e) (w 0x110c02f8e1495bb 0x12ec078880715c6 0x230c1918aa90832 0x182c30d8619117e))) (q (q (w 0x22dc66c88bb03ce 0x229c70b885f19ce 0x2cda191c69503c6 0x9044614cd9841e) (w 0x233c191889e99cf 0xc8c37388ce8647 0x385e00484108647 0x386632a85730dc5)) (q (w 0x18dc2e984bb1331 0x234c0f581e5117e 0x186c5b249998646 0x2d924ccc89f1332) (w 0x26664cc8e1b8c16 0x387637286850a25 0xf3435a859718e1 0x20cc18d86730742))))))) (q (q (q (q (q (q (w 0x265c3fd878d102a 0x12ec31b85d30ffe 0x7ac0f2861b117e 0xc8c46981e3114e) (w 0x2d944cc86551c36 0x146c677431b913e 0x266418d88ba9333 0x31c63778bf88637)) (q (w 0x217a18dc31b1156 0x79c67c8e1b97da 0x22dc0f188a703d2 0x31fc6734e1f8636) (w 0x20146d1860b18ff 0xc6c45b8e1f0f12 0x18dc52d824099cf 0x186c30c88bf1186))) (q (q (w 0x7ac0f2860b113e 0xc6c45b832311a6 0x79c2168e1a8483 0x22dc0f188a703d2) (w 0x1ffc3c682410636 0x7940f586370ba6 0x2fb252dc32311a6 0x1c425f6c1e903ce)) (q (w 0x1cf4098805f1756 0x23245f681b90f16 0x339c45d82090646 0x229c18d88b701f6) (w 0x362c45541e383c6 0x904216885f03c6 0xc6e44f8a5b117e 0x17243888e1310bd)))) (q (q (q (w 0x227c46188bf03c6 0xc8c46486110c26 0x9046c588ab0636 0x9062a585a883c7) (w 0x30e218dc4bd0b51 0x3702191c8bf0c6e 0x6a409948a7838e 0x78e0f188ce9193)) (q (w 0x180c52dc4a1157d 0x370632a866a99cf 0xc8e305861b0645 0x378e0f18de31145) (w 0x233c44f83231b15 0x386e3058d8a9c27 0x292c6f18e131155 0x31fc2164e13932e))) (q (q (w 0x387e4678e131006 0xea42bb87970899 0xf4c2d38d4d0a82 0xd945f681b91592) (w 0x12ec3778bed9156 0x1a6434a85211176 0x231c457825b04ae 0x1e143ce81e31146)) (q (w 0x233c70f885f0fce 0x384c4018c7f1c26 0x386c5f64c7f919e 0x1a6429088bb0976) (w 0x231c457825b04ae 0x1e143ce81e31146 0x182c4678e130fce 0x10b442f425798fe))))) (q (q (q (q (w 0x233c63f860b04ae 0x96e3c0830284af 0x22be24382970ca1 0x35d445dc68509d9) (w 0x234a43fc87f0ada 0x21fa463c25714a6 0x39c1aa863507fe 0xc1c1818c390baa)) (q (w 0x20244018781132e 0x186445f88c31552 0x7940f481e70c36 0x234c0f188a303d6) (w 0x78e463860b04ae 0x78c42f85270d2d 0x15b436541e3913e 0x79e1688ad483cb))) (q (q (w 0x2cba0f4c4990b81 0x78c46741eb85ea 0x95e1da8d0883c7 0x149e0f18b65116d) (w 0x22ac6f18d7f0645 0x2fe437386ef11a6 0x227c29381e3116e 0x1a1c19741e3919e)) (q (w 0x135428a8bd08647 0x217e1aa83e48a4f 0x171a417c82f10d5 0x121c6e543f587ea) (w 0x21ae26a8d828b8f 0x363243fc6eb1aed 0x11dc6e8489f89aa 0x22ae0ec8cbc9147)))) (q (q (q (w 0x243245bc6251be5 0x1a8c45448bf8c26 0x230e0088d129153 0x272a463c6a3184d) (w 0x9d432148cf8dd2 0x234e1638cb68c87 0x132a486c6131855 0x324a265c4cd089e)) (q (w 0x1b9c46344cd89b2 0x272e1e28bdc918f 0x2f760f180e51859 0x1b3c62e86851ae1) (w 0x2fb61c8856d0d96 0x1a1427680391999 0xe4451f8c5d0d9e 0x22bc0bf4a3f8ada))) (q (q (w 0x30ae0fc8306984f 0x37c2616c6e9153d 0x13ea61cc9a91346 0x106462ec4d301ea) (w 0x324e30d824a98ff 0x32de01c85db0821 0x32f625d86371571 0xc4413807307f5)) (q (w 0x17b2413c1ed0d1a 0x35c62e28d138832 0x1a3a632c96f18c9 0x1041104d778d46) (w 0x35fe07a84f88443 0x18dc5638bf30fcd 0x1d943ef85789b07 0x372e20c84fa9b1b)))))) (q (q (q (q (q (w 0x19ec20086390ba1 0x6940de81569ba3 0xbb418f4de38346 0xa9432d42ed81fa) (w 0x37ce078883e9be3 0x384e29181df0281 0x28a270dc0791ad9 0x216270fc3e912fe)) (q (w 0x16444144e218362 0x38963728e238b32 0x922713c97f075d 0x18bc5698a290566) (w 0xec2058e249c53 0x389c1788e290d0e 0x81c18a83811272 0xac40d04e25801a))) (q (q (w 0x117c29b853915a6 0xdc27684850ae2 0x387c1ef82491c4a 0x24e471382f10d1a) (w 0xc541c083850706 0xea1efc00d040e 0x71c1ef4e1f8b8e 0xf7e03c8e1b0a4a)) (q (w 0x11741fb857109d9 0x18741274e1b88a2 0x386c02b80590c12 0x7c434682f31c52) (w 0xdd41c283111756 0x40c70d4e258706 0x7b41c183850212 0xf7c29281351c4a)))) (q (q (q (w 0x136408483fa9c4f 0xf7c71281ed1c4e 0x386a712c1350a4a 0xc440f8868d0212) (w 0xf7c71288b50412 0x2982712c383070a 0x7c43468e1b00e6 0xf7c45a82090622)) (q (w 0x389e7128383070a 0x2982215c42b00b9 0x209c70d4a619c4a 0x197c303482783da) (w 0x38a6368868e9c4b 0x38ae4c28cbd12e1 0xd547158e211135 0x226a715c383070a))) (q (q (w 0x152c4c24e2d8706 0x298403d8e2b1c5a 0x298629283851c4e 0x229a713c65f0dc9) (w 0x804655826b059e 0x9c2453ca61062a 0xbc465588a712fe 0x298418a8201061e)) (q (w 0x89c12448a78a4a 0x38ae104895e94c3 0x259a716c7031719 0x3522453c8a70a4a) (w 0x91c6b64a7394e6 0x9446de88269c5f 0x8241c1838507be 0xf741218140904f))))) (q (q (q (q (w 0x82426688268487 0x9c2121c8a70486 0x117c0398a2914c2 0x1a341798c731c36) (w 0xe141ba838303e2 0xf7c18a83110702 0x8fc6b64375914e 0x347211fc375114e)) (q (w 0xbcc27583f7038e 0x229c1ef830f0d1a 0xaea1c0c37503da 0x38bc12143dd8caa) (w 0x229c1ba823f0702 0x90e3178b72847f 0x7a42dd43758c12 0xe063738a9e83d3))) (q (q (w 0xa9614e82a50ce1 0x335a1efc3bb16f1 0xf24548445f836a 0x229e65983d0904f) (w 0x5e415a82931c09 0xad60cf8a2b02ee 0x144245ac8b50999 0x311a515c04d00a2)) (q (w 0x1a242764a618dd2 0x1bf60f186fc9523 0x1c02003c1e3000d 0x78c387470183c6) (w 0x2bae0f18aea8e1f 0x1daa385c1e30e15 0x78c3b6476b83c6 0x1d9e0f187668edb)))) (q (q (q (w 0x1c9a384c1e30e11 0x78c12e472783c6 0x24d60f1893484bb 0x28ca080c1e30201) (w 0x78c62d4a3383c6 0x30860f18c2096e7 0x30023c8c1e30f21 0x78c66a4c0183c6)) (q (w 0x32ce0f18d3698b7 0x35e2411c1e31045 0x186c34c41e383c6 0x21ec28c895a99ab) (w 0x145c292886e99af 0x10042e84cd799ae 0x1d7c1114d379466 0x1da43ed4d6d8e16))) (q (q (w 0x1f6e50883028ed3 0x7f2508c70b0ed5 0x1ec1244d798ea2 0x381610c82489b7b) (w 0x1fca70dc4bb0ce1 0x259400c800f002a 0x38c6387844c9c5f 0x38ce25684150879)) (q (w 0x37f2654c1b31951 0x34245fd8537094a 0x31144f884830dd6 0x92a71ac3bb070a) (w 0x1b1a71bc2510062 0xa540bf4e398d0e 0x7bc57e4e3b852e 0x174271ec60715fb)))))))) (q (q (q (q (q (q (q (w 0x14ec0ab4b7d96fa 0x1f642a740db81b6 0x10bc288453b8ec6 0xa44db45118a1a) (w 0x13da4dbc303060a 0x9a41ca4e3f882a 0x15d45834e4184be 0x8945444e438aee)) (q (w 0x1b92544c333065e 0x3ec18e4e45877e 0x28ca724c2e51c8f 0x14455f4e4b86ba) (w 0xb8c72389189c9b 0x13aa186c30d15f2 0x34741878d5b0d1a 0x180c02d86009ab7))) (q (q (w 0x36be2148dae9c8f 0x1b22727cabf0c11 0x3682728c62d0c66 0x28ca729cdad09aa) (w 0x19f46894e558c7e 0x396637786de9caf 0x34b61968d2d065d 0x256472dc4190879)) (q (w 0x186c2ef8b6507fe 0x30e272ec6310c5a 0x19fc6a74e5f81f6 0x37dc2ef4e61863e) (w 0x18c431682650bc2 0x37de269868084cb 0x2d7a731c0fd09f1 0x399631786330ae6)))) (q (q (q (w 0x9ac4b78a1f0bc1 0x9ae318862d04de 0x13b2137cc191a9d 0xa042e94a1f9746) (w 0x2aac6c1428184fa 0x36825d1c1f50d1a 0x10645bf4e679b4a 0x107c07f8b9c96ff)) (q (w 0x39ae0dc83d49cd3 0x1b9c4b786371305 0x40c6c24e6d8c36 0x39c608481369cdf) (w 0x5dc0ba86c50df5 0x2146c2818d0d22 0x39bc73887991476 0x21e444c8141098e))) (q (q (w 0x11540d381b90366 0x1b162cd892d08b6 0x1e660fd87550ecd 0x2dfa51dc9a31b95) (w 0x20425bfc9a314b2 0x16c2174e6f8eda 0x9ae13588ea80b7 0x1782738c6591465)) (q (w 0x3922739c6310c5a 0x18cc57f4a6d94da 0xeec72c4aff8c5e 0x1e6a73ac62f0c66) (w 0x2b641e986771476 0x1c142b986e50742 0x256407d84bb0832 0x337c4bb863316ca))))) (q (q (q (q (w 0x25940dc86310c5e 0x21e46c5892d0dda 0x260c34a8637085a 0x39e61358e7794a6) (w 0x12ec20c80f10e09 0x1d044ac89411cca 0x25dc4668b651272 0x25940dc862f19be)) (q (w 0x362c49686950dda 0xbbc347842d10f2 0x246447586310c66 0x2e8c18a48cd9cf2) (w 0x260c22a8411061e 0x1bb44b281b914a6 0x10b443c8d8b125a 0x25dc34a860d0b9a))) (q (q (w 0x2506318862f19be 0xd544a0899511d5 0x32ca135c26b119a 0x1a44d18a591a2e) (w 0x39942d38a9d0fca 0x39dc65e89190a82 0x12ec4a186230b8a 0x337c4bb86110832)) (q (w 0x6e46a686310c5e 0x1bb44b28d8b125a 0x21e434a8a531306 0xb8c12d48cd885a) (w 0x39740fa868f0f7a 0x177c1328e7309c2 0x12ec30888cd12de 0x240c1b28b6512b2)))) (q (q (q (w 0x24b4316863304d6 0x25dc52989831b16 0x2594318862f19be 0x96e34c86950dda) (w 0x9966fc870b0ebd 0x344a135c1f50615 0x2af2318c9870cf6 0x259434b88790372)) (q (w 0x36a42b983a10b56 0x116c3178cbb0dbe 0x96c30c8e75125a 0x1b1c29f8e5106aa) (w 0x32ca2d5c6330c5a 0x2fe44ac8d1f09a2 0x174433584050cae 0x268c52c88191996))) (q (q (w 0x1f9c3f287eb132e 0x188c25d81b90b4e 0x25dc2e2860b1286 0x260c31b8e75125a) (w 0x15cc30d896f0b56 0x96c30c86331976 0x2bfc4b245ab88b6 0x1a5c43c45ab8b56)) (q (w 0x28b468945ab8b56 0x1e34186462d8cd6 0xf343f881f51206 0x360c58a835506ca) (w 0x6e425d8ab91592 0x1a3449c8410861b 0x115622a84e909de 0x3ec5368b170e09)))))) (q (q (q (q (q (w 0x18be0dc862f0c66 0x2a743f2822116fd 0x18bc48c8e650b4e 0x1d7c22a890306ca) (w 0x14fc2a085470ede 0x23ac4a18623061a 0x18b432c86570832 0x6e44b785c50976)) (q (w 0x22640df8856861b 0xd541b582cb1ab6 0x215a22acab9162a 0x69c0dd814100f6) (w 0x1ec362445588aa 0x18b649681bb10ae 0x2ae41b284551205 0x2c9421e44558976))) (q (q (w 0x14fc277462f8ba2 0x18bc1ff84550c67 0x106418688790c5a 0x1714475892d0c16) (w 0x28ca186c96f0976 0x26cc62784558d3e 0x196416384e70a7e 0x19ac33983ff0cae)) (q (w 0x26bc40c8ccb0ba2 0x169c3f387eb132e 0x116c26a8e530ae6 0x96c30589430c46) (w 0x6e425d89770b8a 0x265c47b85d08c47 0x394c2b985a70fce 0x96c305845b09aa)))) (q (q (q (w 0x12ec4b289770b8a 0x188c43c862d12ca 0x25944c1830d12b2 0x24b43768da91cda) (w 0x25bc30c89771cea 0x23ac2d586910c36 0x10cc335425b84b6 0x18ec31c8a32861b)) (q (w 0x116e36987348867 0x10ba2d5cb4507ad 0xe84724462380aa 0x1b160708c5a8c5b) (w 0x174242bc3550609 0xc0a43cc5d519b6 0x334508489985ce 0x44c52748cd8052))) (q (q (w 0x16a2475c4d905ee 0x240e259840118be 0x246634f852d0d65 0x168c2d385411805) (w 0x3d407c870e925b 0x250e35084549283 0x2566350835d0d69 0xf424b2c4010c5d)) (q (w 0x25de1b4896f858e 0x19c44c1c27b0cd5 0x2bfe0dc8ab2932b 0x2cf258bc1b91bdd) (w 0x106c5754b258a96 0x2d1629f8ac8967b 0x3ec02180411cc1 0x317e393875a9747))))) (q (q (q (q (w 0x10f266dc6f10dc5 0x347e1ff848f0922 0x88a6adc11d1529 0xcc2774c5f98be) (w 0x29060378a409ca3 0x26dc3b386a11719 0x399633a85ee9cbb 0x12e2736c079026d)) (q (w 0xa9c33844b98a8e 0x39d607f8aea9ce7 0x39a273bc3a30ecd 0x96c4bf4e69843e) (w 0x1254247867084b7 0x29862c58a6092ff 0x2efe4438bbf1111 0x1ad21d3c793074d))) (q (q (w 0x5340cd4e798d42 0x39f616586729cf7 0x39fe226841b0e1d 0x3a061b081f70615) (w 0x21f2741c35b1cf1 0x181271ac8651c6a 0x124c3354e858466 0x27c02e448d891a)) (q (w 0x22661ae88989d0f 0x2212744c6790d65 0x129c3724bbf977e 0x11b43394e8b8346) (w 0x30c2746cc03089a 0x7bc1964c31876a 0x3f427d4e8f83e2 0x3a4e1da86e09d23)))) (q (q (q (w 0x1cca616c65f1859 0x56c1e9473381fa 0x96c1d7415b82be 0x9c612d8270875f) (w 0xd32534c25b14d1 0x96c410434d84b6 0x2b9612d8ae49043 0xdfa388c25b0e21)) (q (w 0x96c1bd437f84b6 0x2a9612d8aa486f7 0x2dda569c25b15a5 0x96c5c54b7784b6) (w 0x1f3612d87cc9717 0x20b21dfc25b077d 0x96c5e5482d84b6 0x2f5612d8bd49797))) (q (q (w 0x2fc21bec25b06f9 0x96c5de4bf184b6 0x1de612d8778977b 0x3a46fc25b11bd) (w 0x96c5cf400f84b6 0x2ffe12d8bfe973f 0x6200ac25b0029 0x96c420401984b6)) (q (w 0x326612d8c989083 0x331264bc25b192d 0x96c5cb4cc584b6 0x330e12d8cc2972f) (w 0x34ba1ecc25b07b1 0x96c69f4d2f84b6 0x34ee12d8d3a9a7f 0x3802703c25b1c0d))))))) (q (q (q (q (q (q (w 0x96c5144e0184b6 0x320e12d8c829453 0x2a2215ac25b0569 0x96c7224a8984b6) (w 0x38f612d8e3c9c8b 0x1f2212dc25b15f9 0x3c4074afd8206 0x3a5e08c83329d2b)) (q (w 0x1daa74cc4911b19 0x2e843f04e9b874a 0xdce38483729d3b 0x1b342438e3b0ca1) (w 0x643f04e9f82fe 0x643e44ea1801e 0xe443518e9e9d47 0x6400a87e29d4b))) (q (q (w 0x1a0c36e4ea7801e 0x72c0e0883c9d53 0x1a841b94c239846 0x6400a8e9486e7) (w 0xfac16a83ae9d2b 0x382c5194eab87ca 0x4c0f78e9c9d5b 0x3a7600b81f1001a)) (q (w 0x112622384490af1 0x3abe00780190f81 0x3ac61d78a2907d1 0x1bac755838906f2) (w 0x3ad6236866a9d67 0x68a75bc3c904e1 0x382608480a91c12 0xea629cc531bf1)))) (q (q (q (w 0xd9435d4eb9810a 0x3af633c83029d77 0x3a8a6e6c6171b99 0x1daa751c00f002a) (w 0x220a75fc35706c2 0x3af435b4ec186d6 0x3fc20d84fa9d87 0x7c40f683109d8b)) (q (w 0x3b2670681a29d8f 0x389a6b3c3c91acd 0x19543714e278792 0x359e6b38bf09d97) (w 0x3b360de81c51079 0x28ca767c1bd1105 0x8246e64ed186b6 0xddc1c38eb09b9b))) (q (q (w 0x2fa1bbc6f11d56 0x5fc0c6837f05a2 0x2fa758c08502ee 0x1840984ed38146) (w 0x3a7674e83d880c3 0x22c76ac14d04e1 0x3b5e1bf817f02f2 0x383433184591bc5)) (q (w 0xdde0e183769bc7 0x37e276cc20915f1 0x38d44344df98b8a 0x3b6e25086dc9c6b) (w 0x30ba76ec65513c1 0x17276fc5910b32 0x6a770c227014e 0x3b8e0078019002a))))) (q (q (q (q (w 0x174a772c28d0d9d 0x52c15a4ee783ea 0x16442cc8e2e856b 0x201c3ea84f69dd3) (w 0xd840fb83029dd7 0x37c41d2898a9ddb 0x547574df18cb6 0x3a8600a8ea09d5f)) (q (w 0x9c21d5c3ab04e1 0x88a777c37f174a 0xbb43998ef18546 0x3bd6116832c9de7) (w 0xad274bc22b1d2d 0x28a45e542b58206 0xeaa5e5c38906f2 0x4643f943ab8762))) (q (q (w 0x119c21e4ef78226 0xad600b82b49df3 0x3bee1df8af104e1 0x37aa77ec75d160d) (w 0x44c4a54deb8216 0x339c3024eff8232 0x2df2780c61919cf 0x387c2f34f038c6e)) (q (w 0x3c1658986709c3f 0x682783cb27077d 0x2440ba4f099c1a 0x3c3637389ee9e17) (w 0x1a52726ce4d04a1 0x1ac42c4f0f8c32 0x40c084894a9e23 0x130c26288289e27)))) (q (q (q (w 0x9c456b8c069e2b 0x3c5e3698812980f 0x353a18dc1bb0635 0xe445104d3d9a7a) (w 0x3c662c488289443 0x21b436384790b79 0x3c6e35186e90b16 0x372a78ec2cb10b1)) (q (w 0x1c461b4f1f8f9e 0x28862b38a20986f 0xf82790c64704e1 0x4244ef4f2383ae) (w 0x197c66f49df80e6 0xdec6034f258c32 0x3c9e734870e980f 0x3ca603c80730f91))) (q (q (w 0x194a795c1030f89 0xc52796c29508fe 0x2bac7214f2f86f6 0x3cce30c8a529e63) (w 0x328279ac7a5103d 0x368a79bc8c70ca2 0x18dc3174f398c32 0x2b2279ec4bb1e77)) (q (w 0x87c5754a099412 0xbc410082709e7f 0xdec7a0c30f062a 0x30de16b8c369e87) (w 0x1c127a2cba30261 0x3d1e2bb84b1083a 0x17ba7a4c6ef1251 0x39527a5c659043a)))))) (q (q (q (q (q (w 0x40c4074e558c7a 0x1ac54b8ba89e9b 0x159400c4f4f902e 0x3cd41ea45578aae) (w 0x3d462b98d588acb 0x1ac1658b2d0261 0x3d4e16083d4965b 0x1b924f9c9f31591)) (q (w 0x20a42cc8f558cc2 0x353a7abc68d1642 0x32140984b819702 0x3d663dc8442990b) (w 0x2cb25efc06517bd 0x19744144b2d836a 0x3c662be8f189eb7 0xc727aec2f104e1))) (q (q (w 0x1f4c3c688051cae 0xe8432a8dcb0fae 0x4ba7afcd870702 0x3d8e07c8f6180ca) (w 0x216257ec10915f9 0x38345574f65836a 0x68c70686e4955f 0x2abe55781a29ecf)) (q (w 0x2f961028be50499 0x3c027b4c9c70609 0x38ec3294f6b845a 0x3b9e3fc8ee69edb) (w 0x37a419986d71375 0x6ec68846d7845a 0x1b5e30c86d69377 0x8ea688c1bd1cd9)))) (q (q (q (w 0x94c127823b8552 0x39b610c831e9bd3 0x3dbe08981190f91 0xc7c7b8c2a30f21) (w 0x2a9c4c34f739c92 0xf045784aa78976 0x1ac16585aa95e3 0x4647b545ab836a)) (q (w 0xa4e14981769ed7 0x36d234dc6190d35 0x53c0bb4db58b16 0x3dde30d86929eeb) (w 0x390a7b8c36d1ee1 0x10747184f798eba 0xb2c1ea4f7b883e 0x1c641e84f7d8376))) (q (q (w 0x3e063db866a9eff 0x9c27c1c8190ce5 0x3df27c2c2d705a2 0x27f626081bb13fa) (w 0x3e1e10f841f167d 0x3e261d183a51421 0x343a7c5ca6112cd 0xe8c74d4d0f8596)) (q (w 0x197c1e48b4a9d37 0x377e6ef881e9f1b 0x311a7c7c0230615 0x12f42214f918ae6) (w 0x3e56409866a9f27 0x3a862c885991d41 0x169a7cbc37f0d95 0x3aaa7ccc66b1626))))) (q (q (q (q (w 0x3aaa5e5c1cf1796 0x3fc7c34eab839e 0x21fe43f83ae9f0f 0x1a8c36f84a517f5) (w 0x296e52d8cb89f37 0x2e7c1f4837917fd 0x34b21bcc3b30396 0xcca576c32d15da)) (q (w 0x14dc74a4cb98566 0x3e7e15986629f3b 0x4ba7d0c6111251 0x29c1384fa39646) (w 0x3e9e30989709f4b 0x180a7d4c65f1a11 0xebc7d44fab8cbe 0x3a3a7d4cbd50712))) (q (q (w 0x2c8c1854fad8766 0x3ec630889789f5f 0x96e138825b1f55 0x22420f5c1eb04e1) (w 0xf0475b4fab8356 0x380632f8e008783 0x352275bc6631695 0x1a9c7904b899712)) (q (w 0x3ba67748c468d4f 0x1b3432383bf03d5 0x19142b786c683d7 0x3ece2c88eae9e43) (w 0x3e6c4638f9d0d95 0xf5c1d083551b0e 0x3e760dc86a31cd6 0x3ed63658f8d06fd)))) (q (q (q (w 0x21b27dbc2e71465 0x1a9c3674fb988f2 0x3ada353c37f0d96 0xd141ca46cf9f36) (w 0x3ee67dc86c69d6f 0x3b963238ee5166d 0x1a9a7ddc2c11d7d 0x197c59d45678ace)) (q (w 0x3ef632e8b5e8d4f 0x2d7a738c6571ce1 0x3b261e3810b1d92 0x26fa50ec1bb1439) (w 0xae47274fbf8cba 0x26a15cc0ab014e 0x1664413409b806e 0x37463098dd0904f))) (q (q (w 0x394a1efc6f107bd 0xc5c74e4e4f8a2e 0x3a767638f429ca7 0x3ba27a0ccab1e81) (w 0x447044ee994c2 0x39563128e549c13 0x3dea219c6250865 0x189c7384f4387e2)) (q (w 0xac615882b89ce3 0x2e2215cc0051de5 0x184c6c14b898c1a 0x3bce3438f569b07) (w 0x3ac21f7c3ef1d19 0x246664e8d801a 0x1a3427685dd1ac2 0x15b418786870d9a)))))))))) (q (q (q (q (q (q (w 0x28fa2eec391062a 0x183c6b84a3f97da 0x30de0df8c3697db 0x2f2a6b0c4591c11) (w 0xf2477946f78dee 0x7ae1bf81ea9797 0x3a321f7cc0b07dd 0x30b47034c0b837e)) (q (w 0x18545294d7197f6 0x6d403581329c13 0x3ac630888749d1b 0xcd2779c6611051) (w 0x2042394f578d0e 0xefc5d98efa8103 0x2ece64d85f088e7 0x1cd264dc1ab0259))) (q (q (w 0x39bc32d4efb94de 0x3dee51d89789cdf 0x38127e0c14f033d 0x6e442e4e05857a) (w 0x19f459f4fc38366 0x3df269ec0fb1a7a 0x1c4e0dd84c10e26 0x3d562cc83c91ea9)) (q (w 0x337a7e2c0750271 0x3f1e2e486150cba 0x3d127e4c8190f11 0x3f2e4d489a31686) (w 0x1db27e6c79b0f3e 0x3f461638fcf8582 0x16ea7e9c37d1e81 0xcba2aac5550afe)))) (q (q (q (w 0xd240d04fd58d16 0xdf460d82709faf 0x6400783fc9837 0x4247a64fd9802a) (w 0x3f6e3d38e9a9e9b 0x3c44e1c9c30259 0x3d463783069fbb 0x3d44e14c6f85d2)) (q (w 0x136452749c389a6 0x266e4cd812c949f 0x3a0418581f91045 0x3f7e31a89ce9047) (w 0x1954757866b0ad2 0x311c36f8f9b0b22 0x1a8c3f58819078e 0x3f847c885a69fc3))) (q (q (w 0x12ec3098fe18dce 0x3f8e0dc88ed11ca 0x238c6fac6f31be9 0x3f827f1cfe311da) (w 0x6e430588ed0976 0x228c2aa8eae9fc3 0x238a2aac5c103d2 0x3f867f18fe114c2)) (q (w 0x3f8e35186e71f69 0x3f8646c8fe110c5 0x3aba7f2c4d7144d 0x3aba7f3c5590ad2) (w 0x3b9432282711fca 0x3f1c3738fe70d8e 0x236430a86a30d4e 0x3f842e488ed1142))))) (q (q (q (q (w 0x3c1678285a69dcb 0x3e6a7f0c4d91485 0x263c0964fe5876a 0x3fae2b98c309fd3) (w 0x1ac7f6c3791085 0x3fae7f588a1195e 0x12ec7f581b71fd9 0x236c37a8bc711c6)) (q (w 0x3b9677288a111b2 0x278a7f5c1d71715 0x3b944314fa99f52 0x212c4e74ee591da) (w 0xb8c19a484b8d46 0x7960f2885c9fdb 0x3fbe2ac85691bf9 0x3eee1e98fbb07a9))) (q (q (w 0x16247f8c0a50345 0x191420485e49fe7 0x3fde26b84e89feb 0x3fe613f82750ce5) (w 0xc147f6c3a11fd9 0x226c7c88363157a 0x2af61168f0f125e 0x26341828fed07a5)) (q (w 0x8b43d286d7125e 0x1b5c7de88289fdb 0x3fb43f885a30ae6 0x3c455e86bd0d82) (w 0x2ce42b485590a7e 0x2b244ff4abd8ada 0x1cfc3f885a31f22 0x15b459c8abd025a)))) (q (q (q (w 0x85a55ec6af0a7e 0x85e1258e370522 0xcb410b828b077d 0x1a2c0f985c90d9a) (w 0x186436b8f6b0d06 0x3d6a10bc22d09e2 0x192c71186e51642 0x25c47fa8bca8523)) (q (w 0xa6c75f870b03f2 0xd8c44d829104e2 0x1b34183830503ea 0xb8c345868d05ea) (w 0x25244be83351eae 0x3e41e3892f11a2 0xa4611680f101ea 0x309c33781bf1e39))) (q (q (w 0x389c37281eb0caa 0x234425d85a70ae6 0x1e520f5c6350d46 0x3c76160879584ba) (w 0x2c341738f5b84ea 0xd8c182830b168e 0x20644be81eb1136 0x4b439f87f10e76)) (q (w 0xf1c35186cd0372 0x27bc10b892f0522 0x20a20f5cee5157a 0xcc210bc5590ad2) (w 0xc14171867f1fba 0x3e44787892f0372 0xaac1384291845a 0x7cc1968345157b)))))) (q (q (q (q (q (w 0x92c7b582890d16 0x3f7611686190dae 0x3c45a38f5b1619 0xc1417182e70662) (w 0x6e44be830b045a 0x7d41488fdd125e 0x13c40f583550616 0x6fc0f341eb9dca)) (q (w 0x38e414a8271072a 0xe8442c833505ea 0xd541eb83d30166 0x3c429f84ab13de) (w 0x4b42d185a700be 0x234449781b90266 0x2ce1168f911e1e 0x3c409681b913fd))) (q (q (w 0x15cc7de42918dae 0x14fc35e82170b46 0x1a3429484e88d7b 0x4b407886bd0662) (w 0x2cc148892f0372 0x292c39e8a0d0f3a 0x1abc27881eb0efe 0x259a059cee5045a)) (q (w 0x2ce77280b31e66 0x3b940598f331209 0x2cc799891a8167 0x3d6439d40b39dca) (w 0x3a3403584bf03d7 0x1af630c8df48523 0x3b940598a611236 0x27be37a8f0e8167)))) (q (q (q (w 0x13ac0198c690491 0x1a3417a8a290a52 0x2f8c19681131dfe 0x234411686290766) (w 0x234437b89ef09e2 0x27bc48d462993de 0x2ce77280b30c52 0x18a62ac85691dc5)) (q (w 0x2c2a530c0771815 0x20e2605c5c90416 0x1daa634c3fd07f2 0x2c1a71cc35906ce) (w 0x13e449a84d11ba2 0x3d6e23a84109eb3 0x35c22eac0250ba9 0x35c635186e90b16))) (q (q (w 0x21ea15fc2bf1cd5 0x2ce77280b31e66 0x35c2772c3bb1f35 0x158435e8f9191a2) (w 0x22f42b68fe28d7b 0x326c6af889112ce 0x10cc4b84fdd81f6 0x10ce30586170cd6)) (q (w 0xaf41e6826b0495 0xf5c5e2866e84d7 0x1b9432a843304d6 0x169c29685730aee) (w 0x6e435184bb1592 0x292c18b890b12ce 0x1e8c39d88190e6e 0xe8439f87f10e7a))))) (w 0x86472483a50746 0x3f7439a89a9063e 0x2cc17280fb0d7a 0x4d7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(23,7674638256168252850309),(39,972878136772599943),(41,6494006103054195196039),(45,126457663250599),(48,10330320810210796642311),(62,756695457309204614),(64,578524555094182224912445523076310490021892),(77,108313439338637),(78,999887088273317903),(86,1121523314164293729),(89,76473081297118850762326036),(104,126033542186047456325828627),(108,100067639189659),(109,116010960257179),(128,25994340335139282386731012),(168,9224371956933029240979),(173,11806335077677747380245),(179,15790975927630359339028),(180,1387141674270367780),(189,8117414171977224265868),(200,1004423673720004748),(201,67404108418090684514402440),(238,1013428673683005576),(241,32040223829836485148057604),(242,77380587633840835350724632),(243,7674633757517434462344),(244,9445746396616225054880),(245,1265568675265036296),(253,1315079681447600132),(254,1315106069726666756),(255,1315106070263537668),(265,810742502202318980),(266,1026920232789540996),(267,139104865722574),(272,1324087980348203017),(273,1324114368627269638),(282,819750800968704134),(283,1035923583082487942),(284,1035927981128999046),(285,1035927981732978822),(287,1008912431551160473),(288,12987070831176628568093),(289,1076487317018214562),(299,139104194404535),(301,70126220951326327857029282),(302,1806001728584532012),(306,59485062437019034444379789088444694532),(309,344406966077541385357397806335992453603348),(311,846844681832268996679970267158),(312,102266259734690),(320,13134550210374361653293),(322,126034501461787381667758092),(327,8117414164280978440349),(328,3837238055041308459025),(329,8117418667880270241946),(338,1657381842846081063),(344,1040455773099253903),(346,8191345248616529993875),(348,11438305440071300866067),(351,96717644530288697423372305),(366,864788446912512165),(374,1396163716931960851),(381,837769598330101906),(384,11363464595622852853780),(390,13577299093589848547397),(397,1585320401322909713),(401,138001461469334),(402,3837359667077674434568),(416,155039394127890),(417,124826092160020613624643610),(422,9298203974172413624453),(423,981889732597473426),(424,14430011545),(431,1711436584052023325),(441,2535605765745018684318307206922268),(442,69823804902881143901438114),(443,1013416030373167261),(444,9445872482560169492625),(445,851279847053607069),(446,1139514621721690274),(447,1139514621251829917),(448,139104932970718),(460,1135012671898681500),(463,136904701436071),(467,1765446242529656878),(469,869299743725289634),(471,106115691282594),(478,136903292125337),(479,105015642783906),(480,12819202210),(492,1139516820879065248),(494,7010555477762455486575),(495,16779059393),(502,80273342496835),(503,1010270297069634516180458315824),(506,218259904036963),(507,887298196832829572),(508,896305396087570564),(509,950348591616016516),(510,124804368744580),(515,1459221259950268420),(520,125358017388676),(528,12027736550504854511622),(530,8191322758109539254407),(533,569517103203430547493825347719),(534,16712007833),(535,126457663250566),(536,126458200121478),(548,192420978090061),(550,15053020595190753755202),(552,923326993851793540),(554,2535605765745535260714062871642156),(555,932334193106534532),(557,84931097580054907558871062),(558,986377388634980484),(559,11806208974138261053457),(560,119860593524899),(569,549700692145365843807141281937),(574,14497235149),(582,1657384043480211527),(604,12987070831176427241489),(613,15034097808),(614,15302590611),(623,123708011364494),(644,14966907031),(646,69823657410009289765077124),(648,549710667369995814319500083332),(659,16980386007),(665,2924887),(666,139102919516317),(669,262472305979671133941301526556),(682,77380587521268441148620960),(683,1013431426018943123),(690,1661864000788758560),(691,77380587539285585618550941),(701,1576312102623821902),(704,8302007728900404797638),(722,106389051217826614903808017),(725,292766962805800977),(739,16913375373),(741,15436906723),(746,107598235323386768985759749),(750,16980025501),(764,13134568226422339821604),(766,13208364209916567248966),(785,126457663250575),(788,1139532215585308700),(790,11437841561061196996633),(791,32644834507279763107266628),(792,108211478923908868997890135),(793,14497120349),(801,114861087508177387602190381),(806,138554371768524),(807,138554371768492),(808,130307430383788),(809,138554371571884),(813,1648378493358686254),(817,131407076245678),(820,12986998773583396085792),(832,1878068121400131634),(843,17181909145),(845,1153058409308422313),(851,1044962122512392367),(854,1017933926738911415),(862,139103724904617),(866,28317776302989068642130713966038496449290116964356),(871,1153060608264356014),(873,124825649627337670324174870),(875,9482747977199800098966),(891,1139534413736255650),(894,1751936540138848260),(895,8191210140627708854419),(896,1769950938648330244),(897,13134635782615975370788),(898,29319919505397767626555414),(899,62870636653085369849487502),(900,1751958533056086060),(901,1823994134176776196),(902,1265544484197122068),(903,1842008532686258180),(904,76171514145718916993065096),(905,436899745752399889),(906,37781330218940160975093792),(907,18135842874288826065534996),(908,1445714860993806384),(909,1481701871268839432),(911,756690507694612573),(912,3318029),(913,3481873),(914,3547409),(915,1769972931565568044),(917,3252501),(919,3318037),(920,3350805),(921,1396163717401862163),(924,3579091736498079531030),(926,3514649),(927,3547417),(928,137454121574547),(931,3318043),(932,3350811),(933,3416349),(934,125908847100037),(935,3547421),(937,3219749),(938,3252517),(940,3350821),(942,3252519),(944,3350823),(945,14352044320389790793794),(946,14499618272979467206722),(947,1783483730447679532),(948,12876304794493026664514),(949,1819512527466643500),(950,1842030525603495980),(951,14942340130748496445506),(954,3350833),(956,77378373754332164943773841),(957,15973728443),(960,3547445),(961,17181909217),(963,3449143),(966,3547447),(967,3252549),(968,3910998008641286946860),(970,3910993502292410744876),(971,3350847),(972,32038674276312695781498884),(978,3547457),(979,3318085),(981,3318087),(982,3318111),(984,100617059377302),(987,3023177),(988,3481929),(989,1932101420115869704),(991,80273342496875),(992,92368775725188),(993,15385147558008749203476),(994,1026900988382969956),(995,864771401797632064),(996,1134987379439861884),(997,963850593599782998),(998,105015844151461),(1000,3449175),(1002,3514711),(1005,1445688469291941924),(1008,819735405523927094),(1009,1035908187637710950),(1014,1589806406616612896),(1015,684627416702812184),(1017,1008886589873487968),(1019,12282405028),(1020,3449189),(1021,3481957),(1024,37783433363963737478234150),(1026,3481959),(1029,9335097462319832735908),(1031,810728206269186100),(1036,3481969),(1037,657604719426961424),(1040,1040435979809554582),(1041,51177428023221085793878941840464576518),(1042,9445746394417134698656),(1043,113811198836890),(1044,136354073264332),(1046,1153027620096721041),(1047,548888),(1052,8560329705973257527465),(1055,3800484194429417340950),(1056,123710025072775),(1058,62870046267194771252543621),(1061,140754468700333),(1067,1387212592636117012),(1071,1153027620230922301),(1077,136904097587350),(1078,9445872513899271258316),(1084,881501563393400308432514744324),(1087,1139536612759691426),(1094,1153060608130425048),(1100,1387177408666705956),(1103,136903627759766),(1105,1153060607324987597),(1107,19647332235249081641205782),(1108,138001595670684),(1109,1013422626637562001),(1111,15906668685),(1112,12148048019),(1114,118759403888787),(1115,15053034108739421585474),(1117,16846127300),(1119,1657393389127606289),(1121,1035946675980648595),(1123,139104932700348),(1124,10330307299411780313096),(1126,2150098843603384418180325745795078),(1127,1139536065151566034),(1129,563000535318634528),(1135,824256599887724694),(1141,12282208403),(1147,14497235013),(1153,881519697280694527872081698848),(1157,1491011),(1158,4612140919377509883912),(1164,1711436585126060123),(1168,1035926876180766772),(1174,1010265462141159845005571407904),(1178,119998505593084561080893444),(1180,99517749076101),(1181,16711876713),(1182,100617462030469),(1184,15089828501747556081668),(1185,309522188201359284755134529580),(1186,950367834143244420),(1187,990910676150042756),(1189,136349240836228),(1191,633901773896644841369205670098),(1196,1711436585125765173),(1202,32644834507279763107323974),(1207,1441187619047702573),(1211,1441220604597878829),(1215,1657381843852976176),(1217,13577299091389214498861),(1219,1540287703718486098),(1220,12618036870511105556559),(1221,1396149973036736550),(1222,76473782579684604398510133),(1223,2892057),(1224,99517413433477),(1225,104465887043734),(1226,1657385142991847469),(1227,3416421),(1228,16711950551),(1229,28412966809682178847457300),(1230,28412966809682178847457288),(1231,108313439240333),(1232,972895731106570438),(1233,3383639),(1234,2810185),(1235,1481735960290443286),(1236,3383607),(1237,2547993),(1238,18740379584583234373206036),(1239,3416445),(1240,1589839395187032124),(1241,37783433354953239219109968),(1242,37783433354953239219109920),(1243,6247229765882061438279230744051718),(1244,131401304367238),(1245,3984965147614998175761),(1246,10330568524683647590420),(1247,140753462083795),(1248,26297162157915840696205332),(1249,3468379716618840866835),(1250,28412966863725374375903249),(1251,1540282755446104086),(1252,16846127320),(1253,1153048511153365167),(1254,1396149973036736534),(1255,140754468831452),(1256,1761433),(1257,84122774044758),(1258,37783433363966486458892368),(1259,11363464594523139842073),(1260,11363568183911840456729),(1261,139104932954332),(1262,1062970470419103796),(1263,1013428674756812935),(1264,13208364209916567396422),(1265,139102986444988),(1266,136350247157824),(1267,3121473),(1268,141303955292224),(1269,32040039506532928642973762),(1270,869279400746729614),(1271,1139547610426122409),(1272,139102986444981),(1273,1400672816600719385),(1274,123709823844545),(1275,139104932921560),(1276,3121461),(1277,1855536379099480096),(1278,436900845264027665),(1279,17247993920),(1280,37783433305411992103944221),(1281,1400652473018236948),(1282,12282282134),(1283,12282380438),(1284,1544788004676575257),(1285,29319919527919614859722784),(1286,3514721),(1287,67707446749699107198189704),(1288,262463237744553761983627837444),(1289,990912327162527901),(1290,29319845686888028522807328),(1291,1873533183140954144),(1292,140754468831420),(1293,12282405014),(1294,29319919473864323226796049),(1295,107602515458907531882807332),(1296,139103321890973),(1297,272378244514514778272773226518),(1298,2629943),(1299,1126024165750956215),(1300,869296994543542434),(1301,999917878961578119),(1302,3023207),(1303,3514653),(1304,1607844447579144240),(1305,262470492037476332793191841836),(1306,12617949331),(1307,140750441808025),(1308,14765711513),(1309,1860043276791988246),(1310,703187724824897537175839735820),(1311,140754468380829),(1312,972863841443651719),(1313,139102718148765),(1314,19647332235247982129479712),(1315,12617965749),(1316,1044962122310688903),(1317,3416373),(1318,1711436586065633372),(1319,97867072192659),(1320,855784546259771542),(1321,16980582632),(1322,106115154460822),(1323,127554691555464),(1324,3383655),(1325,591805464999363113123472277638),(1326,65286606413638293768339473),(1327,9335052421375286984858),(1328,76472675419212386325897349),(1329,16980385980),(1330,1153045214162190489),(1331,8560329678483520290951),(1332,77379554463061318557016224),(1333,10939973686),(1334,215421214167891416914290016281),(1335,1860016886029533206),(1336,37783433305389451108917273),(1337,37782916823603376103587876),(1338,1391681012522254396),(1339,37783433282875301464145940),(1340,1445688469291941908),(1341,53198639728292136364343429),(1342,11990861078954968186946),(1343,1855518784765788192),(1344,193528878342176),(1345,3121495),(1346,2810167),(1347,37783433282878050847391776),(1348,7010587001310781128854),(1349,19647258416744840497987604),(1350,37783433282875301464260644),(1351,1477237857079926792),(1352,15235514564),(1353,140754200338601),(1354,123709958054038),(1355,3449161),(1356,2892105),(1357,31435650392705809076453384),(1358,31435650401713008331194376),(1359,140754468847838),(1360,1711436586065240109),(1361,6752265019837868286089),(1362,9298203974172413624516),(1363,3800466180031243804754),(1364,1612345298226176038),(1365,14094467165),(1366,1589839396126556220),(1367,8486502177489288429718),(1368,9298023808193998979227),(1369,193520556818464),(1370,1878069772278267964),(1371,37783433305410893599178784),(1372,37782916796576829731733536),(1373,1589806406750928928),(1374,860289795288826018),(1375,117661570228358),(1376,1026920778988101686),(1377,29319845686888028388589600),(1378,19647332235247982129446932),(1379,193520556802080),(1380,1585320401322909721),(1381,7084252354570109820981),(1382,37783433305411993916112928),(1383,1544788004811014176),(1384,140754200363223),(1385,869298644079460514),(1386,7674638264415596716168),(1387,138000387637410),(1388,37783433354935644885319712),(1389,37783433354935644281241632),(1390,28412966863738020437475350),(1391,19647332212727234408218646),(1392,1711436586065338413),(1393,3514697),(1394,1153027619291414685),(1395,1585320401456799761),(1396,1153027620231151773),(1397,1787965337157812228),(1398,633894820470041541673359917224),(1399,1585320401322582033),(1400,999901932352151702),(1401,1711471770639220828),(1402,14020088513049064480837),(1403,1130534910794539170),(1404,103366375415972),(1405,19647258394216945212899336),(1406,1134991228871409788),(1407,1585320401457127449),(1408,31435650392705808942235656),(1409,1477237858892300356),(1410,940942028867007175288410374204),(1411,14610298737421724516418),(1412,1044961022799618212),(1413,1044961022799282309),(1414,19647332235236435579551764),(1415,228704928890912),(1416,209463475404832),(1417,3023201),(1418,32644834489262066062721056),(1419,96718677692073663508422681),(1420,1589827848435712068),(1421,31435650392705809076748320),(1422,14765719621),(1423,9224371956933029675165),(1424,120960977617053),(1425,2531609),(1426,12987070831177568067609),(1427,12148162733),(1428,2695449),(1429,8117414157133615865989),(1430,292768062317445137),(1431,9224227824150620029085),(1432,92368640614409),(1433,1265564827779727392),(1434,29319845686869884097691656),(1435,9335097462319832473764),(1436,864776896871931929),(1437,8781695141208258961583),(1438,14647106646730057334788),(1439,26297162157928486757777430),(1440,1607853793226752060),(1441,3449113),(1442,1585388571379376153),(1443,19647258394216945212899348),(1444,64684246671375854973673606),(1445,140754468847806),(1446,1261025489527668741),(1447,13023964316573926596628),(1448,77380513720764852942020770),(1449,14497235037),(1450,990895283725639825),(1451,31435650401713008331489312),(1452,1540278906014556182),(1453,235851754471456),(1454,75864707303736154859733024),(1455,137454927200439),(1456,10330415389651463372805),(1457,14497276100),(1458,16712007895),(1459,117661570228391),(1460,990895282853224595),(1461,11806479192864883712025),(1462,16711950529),(1463,1121523316177813670),(1464,8117414164280642871441),(1465,168797668150216573936684183442075429158916),(1466,77380070868302693309612176),(1467,869298643609600157),(1468,140754267414718),(1469,257515709270439689015296950280),(1470,32644834507279762436161544),(1471,15237479035876493942822),(1472,257517825333517032812936634376),(1473,14161453220),(1474,9445863475360914858144),(1475,7969808689242353901701),(1476,4058770141607484588068),(1477,77378373722804218773110941),(1478,1711436586065633340),(1479,1071983720075149383),(1480,77380476876838841680847026),(1481,107598382910851809831845897),(1482,136904701681880),(1483,1153027619626958993),(1484,1044962122310148135),(1485,1040435979809603759),(1486,886468435123296013548869959702),(1487,77378373745326065200660625),(1488,106115154460838),(1489,103374594950219900188172295),(1490,990895284665188509),(1491,77380034145969475148890263),(1492,1477237856945709064),(1493,15235195044),(1494,1153058956312453295),(1495,1067447680156934276),(1496,13208364209916567281702),(1497,11474343244840013709350),(1498,9298023808193663434908),(1499,125906229543045),(1500,140754267127919),(1501,131403921899695),(1502,9445872480361146392738),(1503,5756059726129482072092),(1504,137453853196399),(1505,999899734335553686),(1507,16980582625),(1508,136904298922177),(1509,9150575964640159064221),(1510,104465887043719),(1511,83572548050968),(1512,139103322177746),(1513,14765670469),(1514,1139516821281816738),(1515,9150657041529354633318),(1516,1135011022027219100),(1517,7047444454062500708488),(1518,14942159953224739758086),(1519,12654934852911161876487),(1520,118761349783685),(1521,106115154362518),(1522,70126147164342885991891080),(1523,118759538032793),(1524,11438134369258574372886),(1525,12282380441),(1526,1612349146651205719),(1527,1130533264211607716),(1528,1153043562075881634),(1529,126035128867289459990429732),(1530,1477237858892283912),(1531,130307430523045),(1532,17181909207),(1533,140754468716734),(1534,12617998517),(1535,869296994543485073),(1536,14647012062339038109700),(1537,15053020599039849799746),(1538,13577299091390624038989),(1539,815247201609728157),(1540,140754266480735),(1541,1044962122512277637),(1542,3023129),(1543,118209647976595),(1544,1116998822943662096),(1545,1396149973036507155),(1546,130307430523052),(1547,136354408882380),(1548,1396161518378606614),(1549,77380587498728999716487330),(1550,8191210140627239051399),(1551,16980304065),(1552,19949194611137382822494212),(1553,88514981232656),(1554,118761685926086),(1555,8744783632612264771741),(1556,1153060609472446652),(1557,11363649242107861958661),(1558,1139537714419056815),(1559,981897982156210240),(1560,139103120662711),(1561,8191322747111268819079),(1562,53199119357155448965939336),(1563,779215654804922503),(1564,15237433991081509568534),(1565,140754468454511),(1566,208924121587772),(1567,208915598762076),(1568,1711436584052031547),(1569,136353871487108),(1570,139104060186812),(1571,140754468716727),(1572,1139542110049312935),(1573,1396146124343336982),(1574,114859759342597481028755488),(1575,1711436584052072507),(1576,940942028867007175288410570820),(1577,886453928013460644046087569431),(1578,13208337187768711766095),(1579,140754468659383),(1580,13134568226422474448964),(1581,3456759802610970293228846808983953707041439748),(1582,1540278906014343187),(1583,32040297616812779986280454),(1584,14765711556),(1585,1441256896803119136),(1586,1026940575633997924),(1587,12101532540046328512520),(1588,574474000446768720772995268740),(1589,76171551124774360572231870),(1590,14765711429),(1591,26296092093637178211598355),(1592,16711868609),(1593,9298167939327409668252),(1594,981902380337037398),(1595,31435650401713008196976648),(1596,130857119236286),(1597,122060220711062),(1598,544758600885731275451612266504),(1599,1540287703248216083),(1600,1139547059999326365),(1601,76473265944715673285705885),(1602,31435023095294520595759112),(1603,126035128849273411609174061),(1604,12101532542244747280389),(1605,106115154485405),(1606,309516445619338755318233964597),(1607,1932061834005889032),(1608,125358822801540),(1609,9187509969790390550692),(1610,100617461145637),(1611,1026940575633998021),(1612,1026940576305135822),(1613,10330469431197724491796),(1614,18740379517029239962648584),(1615,16711909591),(1616,139104932954300),(1617,13577366645385034596400),(1618,1126021966526472382),(1619,123159329734855),(1620,12987070831177568362525),(1621,12617949347),(1622,16845807780),(1623,29319919473846178935898120),(1624,106115020128413),(1625,56826646987983072070380302455355416580),(1626,1711436585126035547),(1627,128106796458149),(1628,1076464776828543126),(1629,1153058958997176526),(1630,4612140935322240778272),(1631,8117490733720645378193),(1632,7674638264415596716172),(1633,1139547607204798626),(1634,815249400767201437),(1635,6493974569610130817159),(1636,1261025489527685127),(1637,13134644787616005505101),(1638,130307430326404),(1639,180326886932547),(1640,11437445232199360462895),(1641,11437445226701466550279),(1642,136904567357609),(1643,14563328024),(1644,9335097462319832539309),(1645,1071980421272051902),(1646,9187550532977523704007),(1647,1121527164670107874),(1648,14020088513050138124341),(1649,131407076188294),(1650,131407277514886),(1651,8560329705974331129990),(1652,193520556818524),(1653,9445858992103796228270),(1654,1878069772278341692),(1655,16711950552),(1656,92369245626500),(1657,1540353673946349638),(1658,126455112196167),(1659,940942028866989159238418833461),(1660,16711950489),(1661,16711876801),(1662,1860038328989663254),(1663,29319919527921814218211350),(1664,29319919527919614859804694),(1665,1540298698834763798),(1666,29319919505398867809271830),(1667,37782510954696409440813088),(1668,139104194404542),(1669,972865490711093381),(1670,7010550965915685666961),(1671,13577290084191100739601),(1672,761194658957279365),(1673,13208364209916567371863),(1674,118757524643975),(1675,196819494387791),(1676,33249297399069380650074144),(1677,1049447026616762533),(1678,118757994471559),(1679,1477288986652958799),(1680,118761685516441),(1681,9187550532977523703905),(1682,8707908164913420738729),(1683,1121526065091354820),(1684,100616589467780),(1685,1540287703718486038),(1686,8486358058452854882472),(1687,1153027618351849617),(1688,16980123805),(1689,1121527164602982497),(1690,140754200355045),(1691,3969679664935341329451999059053977205614166060),(1692,272378244514564324466885181462),(1693,77378373745327714468077713),(1694,257522661221316976361771155481),(1695,1153043563350868125),(1696,1126036810940031166),(1697,1035925232349929606),(1698,1477237857079992337),(1699,57128128270896396512624776),(1700,1603340847884836900),(1701,4612122917624860639254),(1702,563003284903133216),(1703,12617964804669589348377),(1704,1126026915805282482),(1705,1387141674270367764),(1706,972870438983245957),(1707,12986944727638283100185),(1708,137455665397953),(1709,123709958054071),(1710,10330415389651731947542),(1711,10330613566177009647636),(1712,8191286701821307068551),(1713,1585389670891126816),(1714,11806353092076257116189),(1715,9445732859425439613078),(1716,123709823795353),(1717,1153052361591742654),(1718,30830043577577798159613956),(1719,1040455772629680294),(1720,1139537714419040418),(1721,140753462108350),(1722,1139548160517439645),(1723,139103389237426),(1724,1747451633954234372),(1725,1950091627557437460),(1726,118757793144968),(1727,12617996332616565071891),(1728,972895731106570390),(1729,4612140935322240581664),(1730,92919001432209),(1731,139104932839614),(1732,16711688345),(1733,16712007873),(1734,32040076422541273222185026),(1735,19647332235249081641074710),(1736,309504657153557798708773650454),(1737,1139534415280095428),(1738,136904768757976),(1739,139104060448988),(1740,1153058409308528856),(1741,125906363785385),(1742,123709555318980),(1743,16980582553),(1744,69521425955105635693084806),(1745,16712007905),(1746,999917878962176135),(1747,130307430326444),(1748,16980582616),(1749,120411020517526),(1750,136904097587335),(1751,1040453574143393927),(1752,33249445004552116728627268),(1753,71637304344289428509073540),(1754,1153045214430691485),(1755,1130540411641463015),(1756,138553766576195),(1757,1261025489527685137),(1758,6494015113553259995281),(1759,139102650605721),(1760,1657456061760471120),(1761,1130525566757953671),(1762,11806208975238779346969),(1763,1153045214430625952),(1764,14765719699),(1765,1540287703248683030),(1766,1040457421158785193),(1767,140751515803838),(1768,195719848419405),(1769,1153045214430691536),(1770,12282380454),(1771,1657385142991724561),(1772,138554371571901),(1773,136904701575337),(1774,2695489),(1775,1661864000654540832),(1776,1914090322020401200),(1777,4848065414793214095374973951721618),(1778,463924094242054211),(1779,16980476129),(1780,70126183859670450447646854),(1781,123709555138713),(1782,972885831676248197),(1783,11806479192865823432736),(1784,906265804603555089398026919989),(1785,5571380636553549897766),(1786,139104932921569),(1787,15385134050510213890067),(1788,886453928013460645695355011078),(1789,1040457421293019305),(1790,981897982155882520),(1791,139103322136766),(1792,77380587548269695196299426),(1793,15237433991081979469849),(1794,761198506106298407),(1795,77380587633858430155210914),(1796,139104932913381),(1797,15385147558008279416877),(1798,16040902799),(1799,84122707042440),(1800,2040033),(1801,123708011389064),(1802,136899466543240),(1803,125358017388679),(1804,140750239948895),(1805,1657385142991986736),(1806,8781650096413811916950),(1807,76170886956403917052772485),(1808,1116971878934913053),(1809,16644825292),(1810,1044962120431952038),(1811,137454457438383),(1812,1157556511042060466),(1813,8264956589474239512672),(1814,940942028867007175288410308644),(1815,1008926177124515936),(1816,262470492037476332790507159556),(1817,12101532540046865457220),(1818,684615317376630808),(1819,1044931881915957381),(1820,14905446628856040898589),(1821,1067474069577007261),(1822,71939646596761015184359593),(1823,1540282755446358095),(1824,864795044384989340),(1825,119687567288493311217205314),(1826,9224444015624163000482),(1827,1071984270166999175),(1828,11437373172956055117849),(1829,20771337592410081520240228794185924652),(1830,70125593671962976278880422),(1831,1121522765952377038),(1832,120960775692421),(1833,139101174423712),(1834,37782953658532082238308398),(1835,13208364209916567281715),(1836,1126036812013772990),(1837,12101532543345400348740),(1838,36176403084776215428067261901697055697645026295814),(1839,15237433991081509568537),(1840,846844681832268992830538719254),(1841,12617996332616565317651),(1842,13208422760010325221414),(1843,8486502191785355919566),(1844,108211478896886720403791879),(1845,11806353092076257017881),(1846,1396207697397170198),(1847,33551602663459632861003820),(1848,33551491928950896100589612),(1849,13577272056596169883695),(1850,119989097627488584571437060),(1851,119687567144360528807575596),(1852,1711436585125773371),(1853,7010605009111415439502),(1854,13577290084189959888913),(1855,2150158273491163044394182490865668),(1856,11363649248705133256724),(1857,1711436585125814331),(1858,8560329705973257527431),(1859,7305658333200229924999),(1860,1711436585126035507),(1861,9224371949784257527958),(1862,1261043631469527057),(1863,12752183459),(1864,12617964804669589348371),(1865,1153058958460068023),(1866,981897982156111924),(1867,104465886945415),(1868,32040076422541273087926338),(1869,14905446628856175190060),(1870,99517480640669),(1871,76473782489603824013279389),(1872,122609238196278),(1873,1135026966690889852),(1874,9335079442970500661405),(1875,1035947774888738918),(1876,140753462124766),(1877,9445746381770938720418),(1878,4649875532691232542928384145858649373337337902),(1879,119860593524904),(1880,126454038601752),(1881,1139516819939541152),(1882,13577299091389214728261),(1883,7084410015749225414812),(1884,7231862353554427674757),(1885,14020088505352482988085),(1886,1387176309222187044),(1887,14905446628856040955950),(1888,756690507694350397),(1889,114859316620739711664037924),(1890,1540278906819895303),(1891,1482915),(1892,9224407986827143938201),(1893,140752388079727),(1894,88520953921552),(1895,92369782513692),(1896,20771337592410081520240230993746051116),(1897,6494042131851214160008),(1898,783720904035377307),(1899,76472675441733133845897361),(1900,1031427681043259561),(1901,1153058958460182727),(1902,13208945174268498190406),(1903,122609238278208),(1904,7305698876042572267655),(1905,981897982155915292),(1906,140754468593857),(1907,15532901663382566641762),(1908,1153060606519468128),(1909,1616843949111656518),(1910,11363649248705133297709),(1911,76472675441738631538278557),(1912,1324114369768120326),(1913,1117024113858805935),(1914,1040435979809603753),(1915,1008906931979452512),(1916,12101532537847171039300),(1917,1265541735216627734),(1918,10884056434532395089986),(1919,136351724003460),(1920,75264155684703894810968198),(1921,37782769240641936428662792),(1922,33249297399070480161701920),(1923,860288146289868962),(1924,8818579617206003564698),(1925,6936754982421794078853),(1926,139104932823228),(1927,140754200354985),(1928,136349105725449),(1929,136349710737540),(1930,1117016417277452433),(1931,111527465611576749402406934),(1932,136354543165644),(1933,1139536065151598752),(1934,32038932580275921357250604),(1935,1873554075674099734),(1936,9445872513899338244253),(1937,7121298999746992775313),(1938,1121523315976298665),(1939,67964043233924354043150126101660057604),(1940,9297920205609078169724),(1941,8412404431376664789092),(1942,138554371514557),(1943,815247201072857245),(1944,2150175607069896720337864199553028),(1945,139104932913321),(1946,3023169),(1947,1139547610224754860),(1948,136904701649065),(1949,37782769240641937099767876),(1950,37782769240641938240618564),(1951,119989687923298944350830596),(1952,103366241140905),(1953,262474421489161483201370275844),(1954,6937351691901245574968838457573383),(1955,3800466176182080241686),(1956,1157562008867749952),(1957,13208337187768711438383),(1958,810732055700734004),(1959,1661885441667964945),(1960,137455665160287),(1961,1441187619047596064),(1962,16778911919),(1963,1130507972356915350),(1964,59157582658987022389330033718050603012),(1965,125358352932996),(1966,815249950523097250),(1967,5132066190962657111933401000501270),(1968,1261021641035644935),(1969,1261055726097432583),(1970,1116971876787429401),(1971,9224407986827613700246),(1972,846844077627690166491336065044),(1973,75264155684703895750516887),(1974,9298226487221271396509),(1975,1135007721545826428),(1976,37782842860965802996572199),(1977,421967749017635955110772473907013205827606),(1978,990912325283455116),(1979,1153058409174204585),(1980,89162190343223924555874370),(1981,15238127624041353854998),(1982,1441205211435089937),(1983,32644834412686027782586416),(1984,1481744757793030224),(1985,1914089222240337968),(1986,837766848812695697),(1987,3800421137435417001991),(1988,2150098845719631841347876782391300),(1989,139104865411168),(1990,140754468790447),(1991,11363464594521126412293),(1992,1139547060670570716),(1993,12101532540045724098568),(1994,1855543526864781392),(1995,77380587633858429014261917),(1996,33249445004549917436936224),(1997,140754468593854),(1998,53174312754728091895718994109536796697),(1999,131407076245671),(2000,126456722956352),(2001,1391626030229389320),(2002,837764099563708551),(2003,16644866153),(2004,1139537714083274914),(2005,8264843959344669401113),(2006,12953510051),(2007,1265544484197007380),(2008,16644882537),(2009,122609372594344),(2010,77380587633864479415222429),(2011,2150158270771006118239079124811820),(2012,9445872513899271258321),(2013,122113314174702019548717088),(2014,1126026915335495863),(2015,1153048513099751631),(2016,8191340761509778399382),(2017,702645111263600673),(2018,7969714099905612619909),(2019,136904701681871),(2020,3023159),(2021,1042470337879146586326182313991),(2022,97019507005258390101475335),(2023,15089914069592935112748),(2024,1842030526073356337),(2025,1139510223205376162),(2026,124807321936022),(2027,8191210156572640805006),(2028,124809201172684),(2029,11990861065210066034732),(2030,5679701156506076737063091435675668),(2031,140754468700269),(2032,139102717714579),(2034,1153060606720876727),(2035,139103053660328),(2036,1589788262325731348),(2037,77378373722804218773086353),(2039,1139532215585275928),(2040,8191286718314249896081),(2041,8301967182756507205777),(2042,1139536614974398628),(2043,14765744344),(2044,1657381842846064677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16447178857118d 0x10ce3738d871f36 0x16a420d846b087d 0x28cc3ae84b30446) (w 0x215e2ba85770ece 0xd84185827507ad 0x2e8c42b8934978b 0x1d9c3ae82230002)) (q (w 0x215e07d83171216 0x361c7f1c5731565 0x10cc72483a10372 0x10ce72483a105ca) (w 0x292c4d487f104d6 0x3f7439b87350e7e 0x3ed2135c0b30d7a 0x22b459c8fb58ada))) (q (q (w 0x3f8c3704fdd8d46 0x26a43f88e490742 0x3f7409687350e7e 0x9ac4ff89250d46) (w 0x2cc07d86af0d7a 0xaec76a81a084d7 0x392235ec49b0932 0x6b41d0812d1356)) (q (w 0x158410b89671f36 0x27fc6988fa91136 0x9ac1e589ef11a2 0x9ae05980fb0d5e) (w 0x2c34175827710ad 0x268c0dc831d0642 0x1cfc3f8873b0f72 0x357c39a89a91896)))) (q (q (q (w 0x3f8c5fd485781f6 0x1b9c7ce88570742 0x1cf439f87a30fe2 0x23cc47d81b91abe) (w 0x240430c89ef1bea 0x3ec2f4826b120a 0x292c219426b8166 0x26a439f87f10e6e)) (q (w 0x238c07d8d5f0e6a 0x9ac05988ed178e 0x23b2219c26b11b6 0x73c2aa485784d6) (w 0x10cc37a85210ac2 0x2b1a2aac26b10ae 0x6b40968857931e 0x34c47d488830a7e))) (q (q (w 0x9ac07d88a111c6 0x235c2aa84330166 0x20446f8426b84d6 0x1c2c3ae82b88867) (w 0x9ac43d45558ece 0x37d430c8862931f 0xd541b181e49be3 0x37d64f7886283cb)) (q (w 0xf2432e8fef1c0d 0x21842b98d870702 0x3e5a76ac6e70d46 0x6cc5594f978ada) (w 0x28347c68f9710ba 0xc1435188610efe 0x2194172886903ca 0x21c476a86e70d46))))) (q (q (q (q (w 0x9ac4c780b31be2 0x2ce135898f1bea 0xfda0f2c0e71105 0x102423080150032) (w 0xfec276426b881e 0x540078c970032 0xffc548498f88c2 0x110c2008e7e9567)) (q (w 0x1943854df1888a 0xfc41f984f69beb 0x19420d899c87e3 0x2c7a76ac0f91cff) (w 0x1a962b686a509ae 0x1b5e30c86d70d29 0x1bcc2908d991119 0x3f760da8dba9f3b))) (q (q (w 0x35c27c8c56d1f21 0x35c644088910ac2 0x39c6b88f9112cd 0x1a8c7da4d718166) (w 0x212c7008f969f23 0x62700c6a30ada 0x39c44d415182a2 0x6447de898e9f6b)) (q (w 0x3bfc01b874d0816 0x1a8c1e3832f09de 0x14a452184d70d1a 0x3ed42b6859b09e2) (w 0xaea7dec0b31ae2 0x8a416880a30792 0x3f8e0df8ed70cbe 0x1b944b8865d04d5)))) (q (q (q (w 0x32141d085730c26 0xffc0358b2d138a 0x21647f188ec938b 0x12ec07d81b9138a) (w 0x3ef4468891b125e 0x290c27784cf09ae 0x1a8c2cd84f10a52 0x35c47da8d310ada)) (q (w 0x228470049c58166 0x7963738f0f03ca 0x35c644888bd1f21 0xe943f28d6d1871) (w 0x15cc5368e7f0b4e 0x212c3658bf106aa 0xe0261cc0fb0d46 0x30e2700c65d0b32))) (q (q (w 0x18a47d488891672 0x17a444088870976 0x242c07080e901ce 0x3c0445046299f1a) (w 0x30e600981ef03e6 0x35c427886291f22 0x38040738f9d0dce 0x2ce4e280b303ca)) (q (w 0x24120f2c65516bd 0x15a474a46298166 0x23f4309866a938b 0x3a543f586451032) (w 0x15cc2c886550b4e 0x381c31a8bf11696 0x229435789dd1096 0x27124eec4bb0d46)))))) (q (q (q (q (q (w 0x6b44ee89c58ab2 0x38047c68f91110a 0x3e7447d86e7114a 0x302314c0b30c52) (w 0x10444eec0370066 0x39fe314887a9ae3 0x20bc37e872901d9 0x398e2698e628e53)) (q (w 0x21ca74ac1bf1dad 0x3c3c4314ed784d6 0x18a63148e7f0dce 0x7f273fc2cb1085) (w 0x2c8c6a94f9d804e 0x39c38b4fa9825a 0x3ef617280fb035a 0x1cd452589a31ed1))) (q (q (w 0xcb27b4c12d0e6e 0x19ec50f4fe38d1a 0x135c3474a1f899e 0x3fbe54988d69fdb) (w 0x361c1ec818b1409 0xf2470343d98776 0x8646f94ffb8d46 0x4ca6f9c32d065e)) (q (w 0x3ebc09941eb83d6 0x3ff639b81309f5f 0x357a38dc71b0885 0xb941b180e70e1a) (w 0xc7c33d8bb29fff 0x39b43024bb3967e 0x34f433f8bb2a003 0x400e07d8fa89a7b)))) (q (q (q (w 0x18b2802c1a91b75 0x10c4254462d8f1a 0x28461758a10a00f 0x34f2318c6550c61) (w 0x13447184d3d81f6 0x40266e58c7f1a2e 0x3b2e36983a11d95 0x2f42501ca031c91)) (q (w 0x2f462b08fb90d0a 0x239a230c46107f5 0x104c1374fb98c22 0x1cd430389a91346) (w 0x3ec64e81310432 0x19542b98d3884df 0x402e02a81a2993b 0x3862054c0a90951))) (q (q (w 0x16647d94e198742 0x22540d688749f67 0x12cc2a485a8a01b 0x40466238886a01f) (w 0x26f25b9c0e516e5 0x6c441d49bd835a 0x37c575501390ba 0x32ae65588a4a02b)) (q (w 0xf5c1e982c71d35 0x4cc00f8160a02f 0x40663a7873f01ca 0x1542752c56d1d49) (w 0x1bc09b47698ed2 0x3a7e2b68e9ea037 0x278632b841d13c1 0x92280ec1a707d1))))) (q (q (q (q (w 0x150c601501f85b6 0x1ca2810c5a70b46 0xe947a950238052 0x1dbc7a9d0171c72) (w 0x3d6620a8f58a04b 0x7b40f78dbd1035 0x36f600b800d0026 0x19aa73ac0fd1ce9)) (q (w 0x405a813c6250c4e 0x9420350299c72 0x390a815c443087a 0x3a42816d02b0f1e) (w 0x1b438e870109a6 0x104c27a90009d23 0x110c0128e90a003 0x20bc20c8e69087a))) (q (q (w 0x1dbc75f90169d23 0x40be80790249d7f 0x1da26aec0fb1ab9 0x384387503189a2) (w 0x268c63f503381d2 0x2d840fc85d4a06b 0x40de31488748bab 0x40e623c84750bbd)) (q (w 0x2f7471c503b898e 0x1ba47fd8dfe9c73 0x2c8626b8b209bff 0x334a60ccc191b95) (w 0x3a6c3b3870b1cea 0x1a46444cd38746 0x40f601584409913 0x40a26bfc4d31afd)))) (q (q (q (w 0x40fe0d58c9b17ba 0x99620c8c7f04c9 0x17ca820cf430da5 0x410e52c86d30632) (w 0x1c0420180690881 0x12542bc8d8d0fbe 0x1b4c27e84d10c4e 0x3ec7348d4f1216)) (q (w 0x31fc20c8a59062e 0x2f745a64e699346 0x41163ad875f0e02 0x180a7a2cf45207d) (w 0x24d25b3c60116ce 0x3d6427e50479cea 0x2f745a6870a9eb3 0x1ca2824c76b169b))) (q (q (w 0x102427640cd819a 0x84420785e48e53 0x23b430f8a52a097 0x268c52c82648c3f) (w 0x19403487e5209b 0x106454e85a7209f 0x414e5e3887aa0a3 0x3f9a82ac7a32049)) (q (w 0x3e3460d4e019c02 0x18a44508e011096 0x20f230fc61f11da 0x23b260dc1b30376) (w 0x50230fc61f0d2e 0x1b9c30f4e019d9a 0xd5c181461f91da 0x35b43ad81f90e4e))))))) (q (q (q (q (q (q (w 0xc7407f8eed0446 0x1e343c0898b0e66 0x1284331422385ca 0x144c15985ff1f1b) (w 0x1b8437186851eae 0x409e25d9026a0af 0x2d9282cc6ef07d1 0x2064813505b8c2a)) (q (w 0x3384495505d9066 0x10bc289505f9202 0x418e31a8ce0a0c3 0x20a832c9af0d75) (w 0x152c65e408388e2 0x2fb40fb8e7088e3 0x1f4c4cb88051a92 0x19dc34f84fb0f9e))) (q (q (w 0x106431b86b51cf2 0x419e41587f51996 0x19ba834c58b1a7d 0x7cc347506b9e6a) (w 0x15f4749506d83e2 0x41c64cb8c58a0df 0x41ce24b8015085d 0x396a590c55b1641)) (q (w 0xdbc7de4e5b8c22 0x10c62838430a0eb 0x41de32e84230c01 0x41e608f811707ed) (w 0x41ee31f8637136d 0x41f609880210259 0x107e10f841f1a79 0x2d0c609907d0e1d)))) (q (q (q (w 0x41fe3cd879f1352 0x42066268c4f0ecd 0x27aa453ce9b114d 0x1a8c36650838a5a) (w 0x172430a8600a10b 0x9ac2af84e6a10f 0x422e346847ca113 0xd260b783490735)) (q (w 0x142a846c5410899 0x1aca847c3f907f6 0x30121b9c6bb06e6 0xd541874c05896e) (w 0x424e30a85e2a123 0x9c456b83471721 0x272c1f483e50512 0x12f454e49cb876a))) (q (q (w 0x425634f8e549723 0x425e2a5835f0d6e 0x1ce284ac6a12129 0x39c433547398832) (w 0x183c2e29066a133 0x1b4c60484fca0cf 0xdb47254c099346 0x19e483185e69c97)) (q (w 0xd94185830503ea 0x280e1728a028bcf 0x292c4d189d91b95 0x39c64d87370e6a) (w 0x7bc0f98604a0c7 0x37a403d82e0a137 0x7b400982610496 0x36f2170c26703de))))) (q (q (q (q (w 0x1f026dec2bd0596 0x186c3e04de98c32 0x427e1b283d0a13b 0x33b2850c6e70d9d) (w 0x19cc27d88150cee 0x35ca676c6370976 0x195467688bd0dda 0x29645548bed0632)) (q (w 0x33b61d084191346 0x332c336869f1ce1 0x1fd440986b51dda 0x18dc676882b0eee) (w 0xe8c85088d506ca 0x17a445982670742 0x1152676c5c505ca 0x334477686b51cf2))) (q (q (w 0x292c4d784b5095e 0x1e6c3ce8f7f1352 0x22cc1b2909f0c6e 0x235222ac2e51196) (w 0x1f1467684551b3e 0x36f4170860b0c36 0x22e43e383171142 0x17a4763880f13a2)) (q (w 0x34009801710c2 0x2fac3f042e191a2 0x3400981f105c2 0x3c02170c861002e) (w 0x1f040f981ef0026 0x23444e882e1118a 0x4c006801710c2 0x115626a906c85c3)))) (q (q (q (w 0x7cc0f7801319cd 0x36f62358ef899db 0x32aa22ac6a308a9 0x1aea655c35506ca) (w 0xffc2e784ef0a7e 0x1b343228c268b9f 0x129c70e4c278ade 0xb82253c1a30946)) (q (w 0x218646888611b12 0x9023ddc7bb100d 0x125c2174e1d8976 0x7cc0f68b089cf3) (w 0x5c84e88d09613 0x27aa77cc013001a 0x3cdc5f688d50a8e 0x204c296835514b2))) (q (q (w 0x386c7828d1907ae 0x6e446588b304c2 0x1f141e582e10976 0x3c16009800d002e) (w 0x3dfe74d87ad0af5 0x3cdc46a85471da1 0x14b47bf83d306aa 0x28345f68ac70b4e)) (q (w 0x984409881d14b2 0x12ec0dc88cb1166 0x5c3e283cb05c2 0x3282768c013001a) (w 0x18dc46a90a118c6 0xb1c1608ed10cd6 0x12ec0dc82671e0a 0x1f8c3e283cb05c2)))))) (q (q (q (q (q (w 0x318e009800d002e 0x301456390830b4d 0x296440c8a0d17da 0x318c3cd87a10f46) (w 0x198c227848b0ca2 0x186c30c87c50fc6 0x4c006801704c2 0x228446588b304ce)) (q (w 0xf2c17081b90976 0x386a631c6550c16 0x2c2432945658aca 0x186c1c08ca18bc2) (w 0x3b460f981ed04c2 0x1f143d086371f05 0x295c15e861b07aa 0x3c438d805f0492))) (q (q (w 0xb840f781ed14d6 0x5c009800d0796 0x5c006894a94af 0x18447af4a6b8026) (w 0x318c07d8ced0fc6 0x311c83687e1099e 0x13c435186e70702 0xb84009800d002e)) (q (w 0x1f2a631c5730796 0x23446318f0588aa 0x318e009800d002e 0x3400b8de90c05) (w 0x3d7e0f981ef0026 0x4c00680171bd1 0x27dc27f906c9eff 0x3dfc676909b0d46)))) (q (q (q (w 0x133c4c38f0489ff 0x13fc3f186a320da 0x318c2d387e51346 0x12ec009800d002e) (w 0x23441e582e10372 0x1e9465583d289ff 0xf2c17081b90fe2 0x22824fbc4ff11aa)) (q (w 0x12ec724841914ae 0x26a430888d10372 0xf2c1708b170f36 0x1f2a27fc4ff11aa) (w 0x14fc46884ff193e 0xb840dc89f7158e 0x4c00b800d0796 0x27de76388a489ff))) (q (q (w 0x135471444ff89fe 0x3d7c7bf8ced15a2 0x7c446884ff118a 0x38a456844ff83e6) (w 0x13540f981f11a46 0x4c00680171bd2 0x1f020f8ca6b118a 0x5c46281f11e02)) (q (w 0x7cc0f78013001a 0x40d457541f194d6 0x3afc72180690f36 0x352c3828f470e36) (w 0x22cc1d280fb083e 0x353420c84bb1196 0x6e430889f706ca 0x428446a83cb05c2))))) (q (q (q (q (w 0x17a427f83a114d6 0x1f824fbc26703e2 0x3400b89f71d1e 0x13fe27f83a10026) (w 0x2284768841109d5 0x393c285844f0942 0x1f2c28b84d50b2e 0x4c00b800d09fe)) (q (w 0x7c60f885e914d6 0x10460f88fad1159 0x1f8227fc41509f9 0x4c00680170822) (w 0x7bc6e086088823 0x27de30984bb03e6 0x205458388c50c72 0x13442098419082a))) (q (q (w 0x13e427e8935132e 0x22ce46588b31eb2 0x232e46884f11871 0x228440d805f203d) (w 0x218420c81b70886 0x5c2d388cb0fc6 0x7bc0f68013001a 0x1ee40f888ad0976)) (q (w 0x184c4d187e50fa6 0x187c78088d09197 0x13c40f981ef0026 0x265c40a89f6926b) (w 0x24d446a86370ba2 0x104c20c8405118a 0x13e427e88b30cf6 0x22ce2e686131196)))) (q (q (q (w 0x4c5b78fc7157d 0xb6c64948c583de 0x1ce40db881b1142 0x5c46287e310c2) (w 0x7bc0f68013001a 0x230427881f1115a 0x98465041ef9166 0x252a0f6c1f303da)) (q (w 0x4c006801703de 0x27bc462861e83df 0x21820f9c4f111a2 0x7be20881ef01f6) (w 0x98639387710599 0xd74339866b0542 0x31c445644118c6e 0x7bc3e588d103e2))) (q (q (w 0x7be009800d002e 0x22045c681c110bd 0x275440a854b135e 0x350432a869d0cd6) (w 0x12ec37783bb0dc6 0x7bc2b981f1115a 0x5c3e286370c26 0x7be46a8013001a)) (q (w 0x252a3bac7750599 0x4c006801703de 0x217e150866a83df 0x7b60f78ef903d9) (w 0x7cc46883bb2141 0x7b413384551172 0x32d20f6c1f1115a 0x17e461541ef8a82)))))))) (q (q (q (q (q (q (q (w 0x7c60fc8a4b132e 0x13ba0f9ca251cd5 0x160c54a42678ac6 0x39e40e7882488ab) (w 0x384445e45f98a16 0x154c2dd41ed83da 0xb2c0da83d6904b 0x1bc40e78dc690c3)) (q (w 0x4c0f6894a839f 0x17e2006c017001a 0x142a009c6f10b06 0xda474d41ed8a36) (w 0x1b9c56845f9a02e 0x22b61728d909103 0xfec1fc85171849 0x114422e84571052))) (q (q (w 0xfe461248b3801a 0x186463448c587f6 0xc740328a109197 0x1e1c098907d1826) (w 0x145c27549359686 0xbbc569830e93ab 0x186c37a8aa493df 0x28c5bb49f79526)) (q (w 0x289628a84e69423 0x3a4a0f6c58303d9 0xf92191c3b50646 0x295e37183e915ee) (w 0x28ca535c08b02e9 0x150416182c90aee 0x2bbc25c86730b4e 0x3af2161c1b70982)))) (q (q (q (w 0xb26550836d03ee 0x18dc5f98c950d75 0x37343e044b9935e 0x184430987e318ca) (w 0x114422b83f708ba 0x27cc18f4a95801a 0x38bc17180fb1556 0x368c71487ef0f8e)) (q (w 0x1f8410c842d1b16 0x3c0430c86010d2a 0xfe41fb83fd1196 0x115c4598c7507f6) (w 0x27ce006845d08a2 0x1fa4568c3cd1269 0x2b244698b15053a 0x2aac25d8d3d197a))) (q (q (w 0x38bc07d86370372 0x368c3f787c50f8e 0xff42168aa51b16 0x1efc1fd83f707da) (w 0x27cc3f18419152a 0x114422b88b318ea 0xa763e4800d08ba 0x30964d18a592011)) (q (w 0x2b2414081ad06e5 0x1f943fa86bb0b52 0x107c10e8c251056 0x101420080fb1a7a) (w 0x18dc2e284bb0c5e 0xdce17e8aab0832 0xdcc61cce111c5d 0xfb414e861b0f8a))))) (q (q (q (q (w 0xef43f789f30fc6 0x114422b88b318ea 0xfec54a87bf08ba 0xa763e4800d07ee) (w 0x32ea1b9c61b1549 0x1ce435186e70ae6 0x1774717801b035a 0x1f8c07d829d178e)) (q (w 0xfec1de87ef13e6 0x115c4598c7507ee 0x6e006845d08a2 0x17c25c871118c9) (w 0x12ec5638a9b0fce 0x30bc6458ee2853b 0x2aac14e81b9035a 0x10641fe8d770f92))) (q (q (w 0xef43f789f30fc6 0x31d41fb83fb152a 0x117422884571166 0x6c3f082ef001a) (w 0x117422884571872 0xa3a00dc7c1001a 0xa3e71d85e5051a 0x104214ec5c51e75)) (q (w 0x419c4ac836d0586 0x268c4d788190fca 0x12ec6e587cf0fa6 0x38bc3f787e30c16) (w 0x1a5c78786950f8a 0xff437789f70f06 0x31d41fb83ed0f7e 0x117422884571166)))) (q (q (q (w 0xf2c00d880f001a 0x29443438cea8587 0x3ec3f083bb065e 0x31d437786970fde) (w 0x114422e84571166 0x3c3a208c0f1001a 0xb0c20884b98dde 0x1abc1b987c50c6e)) (q (w 0xff400683f708a2 0x20641868cf68587 0x1e143c48997135e 0x1fbc07d831f167e) (w 0x18041728655085a 0x3c0430c87e10432 0x22cc63a83f91196 0x6c407845d08ae))) (q (q (w 0xdcc3e286370c26 0x341fb84510d5e 0xc3616187c707fa 0x3baa208ca3b20cd) (w 0x198c3728aa90ae6 0x28143d886870432 0x3ec3f083c7140e 0x1c4607887e30832)) (q (w 0x104438883bd1bf9 0xfec1f6830d0fc6 0x117422b88b318ea 0x114435783730f8a) (w 0xd941fe800d07ee 0x6c40782c30f8e 0xc3630c842c8587 0x14fc55344118c52)))))) (q (q (q (q (q (w 0x32ec549857310da 0x2f1c71786a30dce 0x31d400d84110fc6 0x117422884571166) (w 0xb0e16187c9001a 0x1c4671785211b25 0x13aa3c1c52109d5 0x1ec600683fb07ee)) (q (w 0x30bc16d83bb20b1 0x69c0db81b91036 0x21b607d90509037 0x2a6a279c67b09e6) (w 0x1c3c27680650a7e 0x206c2798f47089a 0x10143d885250fde 0xfb43df862f0802))) (q (q (w 0x184c26884d30cf6 0x22cc63a84190c6e 0x1f143c18e2f0976 0xb0c3e483fd06e6) (w 0x114422b83f707f6 0x19aa3d8c00d08ba 0x3ec25d831f1f92 0x19543c187ef1c5e)) (q (w 0x1f8410c8601085a 0x1f8c4658f010c32 0x1f1430986370f62 0xfdc1fe87c906e6) (w 0x22cc63a83fb07f2 0x3422e845108ae 0x1ce21b9c2c30cfe 0x1fbc2b9881b09e6)))) (q (q (q (w 0x1a8c37386971976 0x184416183ed0976 0x6c1b984110fc6 0x114422b88b318ea) (w 0xdcc388800d08ba 0x114422b83f708ba 0x6e3e0800d07f6 0xb0e268891909ed)) (q (w 0x252a133c52304cd 0x19dc27d401b8036 0xfb63548fec86e7 0xfe63d2873f207d) (w 0xff6082810f0f95 0x104603980790f95 0x308222bc0e10e01 0xc5c48587331c92))) (q (q (w 0x1c463768db488bb 0x1e0e23e8cb709d5 0x26bc76147b1862a 0x3de473147bf9496) (w 0xa7c1d447c98572 0x206e31c89648fc7 0x2b8c6a78c8904c9 0x1fd43fe89a314b2)) (q (w 0x40a2132c4190b8a 0x259607988cb969a 0x27ce03480652099 0x16a24fbc07114cd) (w 0x29462598a3b8a8e 0x2fa533c03909dd 0x75c54ac0c9093a 0x2b1c3df87e6967f))))) (q (q (q (q (w 0x5a459181309873 0xb4c5bb4c6381f6 0x29161b28a4498d3 0x1aca162c2c51d35) (w 0x12b43824c8b86e6 0x3bec0984c938aee 0x2e3210fc065043e 0x20cc1818c958cf2)) (q (w 0x35243ff87fb0f02 0x13544ea4ca18c6e 0x32d60708d6c9957 0x275626a803913a9) (w 0x16fc2a9855f20e5 0x11c0984cb78b76 0x156c0074ceb80ca 0x108c2c04d918ad6))) (q (q (w 0x364e06981748b03 0xdc61b8863f0d75 0x5fa15ac1bd0569 0x101a558c1771562) (w 0x6bc1eb446588ca 0x17248494dc186d6 0x37a62c7826a9b8f 0x1e044198c950611)) (q (w 0x18dc6a487ff0ff6 0x32562ad84e88613 0x4ea73cc40f1d71 0x9d41854eb98a4a) (w 0x3374843427784ee 0x33bc4b44cdd8b92 0xcc4a24cef9b52 0x99c68e814109d2)))) (q (q (q (w 0x15c2133c1d50ac6 0x13f24a2c44f08b2 0x3ec4d18e5f1732 0x36762048d9c9733) (w 0x363a75ec6ed1f7d 0x1b7a761cad90cf2 0x3aa43044b7596ea 0x149467d88f29d53)) (q (w 0x241c3738bf89d8f 0x3b8e6d489069da3 0x3c407d8a8911e1 0x24842e2860f1a72) (w 0x187c432862911fe 0x27144258ee30a4a 0x2d2c7cd85730caa 0x241c37388a51b0e))) (q (q (w 0x2a2647e8ed111f2 0x201a775c8a51ff5 0xe0432a8bed16b6 0x271444281ad0b32) (w 0x23fc775853f0ada 0x149447d88650c52 0x3b4447c86e70a42 0x3b8c54488fd120e)) (q (w 0x241e48386e71fde 0x3a323feca0d0ff9 0x423a4e2c4bd1666 0x1436286811b022a) (w 0x1a146e18ce503d9 0x2a260e583e883db 0x2cce31b860d18b1 0x1bbc574c3bb15d1))))))) (q (q (q (q (q (q (w 0x3c3c46b4b5b920a 0x2ab655685a098b3 0x2ddc57282cf11ad 0x241437788a516b6) (w 0x2d6e6388904914b 0x1d4447e81fb1b05 0x235c03286fd1526 0x396c63f8a9b004a)) (q (w 0x12ec47a88ff1242 0x1fa454b87e51346 0x182c62c8907158e 0x26bc1b888f90d2a) (w 0x21940d68ac70fce 0x1bbc48388fb0a96 0x2294442852116b6 0x22961e589051d8e))) (q (q (w 0x22964528cfb1209 0x2d6e5c58c69173d 0x16a25c5c14d02e9 0x36429e4c599fd2) (w 0x3a3608e851298d3 0x3b1e034806515d5 0x28461f08a110341 0x2682768cf090dc9)) (q (w 0x126c24b89bf937e 0x145c26a850a9dc7 0x1acc31e84069dd7 0x1bf433a85c50f52) (w 0x10f4032806913e6 0x2a5c3f389af1536 0x1f944d18c7f0fd2 0x28ca77cc1b90b52)))) (q (q (q (w 0x329c7754efb9312 0x13042d24f0588ee 0x1a3419485128b4b 0x111402184208653) (w 0x8141d74043887a 0x143e214850e8843 0x22fc31b90711029 0x250c5264f098c1e)) (q (w 0x173c27782810a7e 0x250e1ff89af132e 0x3dd258fc55b163d 0x6dc6dd4f3b8ab6) (w 0x3d7e04f80c49b77 0xb4c5ff8b7702f5 0xb4e035871a82f7 0x31827bac6a91975))) (q (q (w 0xadc54f4f7f881e 0x3e0e35186e11c0e 0x3eb629f8c9f1209 0x2c1a212c11b0849) (w 0x140c3724fbf9d8e 0x265c4d78b049f93 0x184c33588151fd3 0x3a422b4fed8c6e)) (q (w 0x1b94343832c88af 0xd141448abc9fdf 0x2ffc1d68e7a957b 0x39c44743ad837e) (w 0x3fee47c8e7b90de 0x314a500c1b31401 0x268c27e84f70cf6 0x127c6524c5394b2))))) (q (q (q (q (w 0x224244449f957e 0xadc19a4ca58816 0xc3a59dc2311676 0x264a804c2ef068a) (w 0x291a06bd00901ae 0x172406b868f0696 0xa5418940d785de 0x2cea4c9c20f0bc2)) (q (w 0x35c4c982710226 0x35e17785c9002e 0xfde2f18b0b07ed 0x8461fb82110035) (w 0x16419a8993077d 0x172410882330c0a 0xfde67680d705de 0x342e480d70421))) (q (q (w 0x264e2148e8481af 0x35e2e483f701ae 0xfde30b861511d9 0x15a436640d781ae) (w 0xb0416387949677 0x19741f6801499db 0x1a3c36d833487db 0x2dbc6fd88ec8db7)) (q (w 0x402600d82331d0b 0x281280fc26b0bbd 0x6c804823300b2 0x8cc2138d6ea013) (w 0x407c6d98dc68467 0x36ce30a85c904d6 0x40a624384811a4d 0x96a464c0e71191)))) (q (q (q (w 0x337212dc6830d56 0x42480d4cdd8c2a 0xc74778831ea037 0x2e3e2e18b8ea06b) (w 0x20a2826c4050879 0x68282cc5530abe 0x1bac7f25067829a 0x302e30b8c0a9fcb)) (q (w 0x10c2041c2830105 0x4441fe428380b2 0x10c62c28d5a87fb 0x3fca2c2c1d11655) (w 0x1aa48374d5b839a 0xc8e37783229fe7 0x3b8a2c3c5871d79 0x135c58f4ebd8b26))) (q (q (w 0x129e2cc84a6963f 0x359a4dfc593137d 0x6fc2394d67801a 0x309e3518c2688e7) (w 0x5ea649c4151925 0x384637417b83ae 0x27160db89c498df 0x87a35ec49d0d79)) (q (w 0x30fc840421f81ee 0xfc61f88f589dc7 0x40ba1f9c3f309e5 0x38ec55844f38366) (w 0x189482f4f598b8e 0x117e1b4845ea05f 0x52c82fc00f0035 0x97c5da506d829e)))))) (q (q (q (q (q (w 0x1a7c29686b6976b 0x5fc146803aa0df 0x41c623b84751562 0x98c13486631c89) (w 0x4408b9060a103 0x275e1b789d6a0c3 0xce619d83390639 0xcee2b185210e21)) (q (w 0x13e2388c5831b49 0x3ec4d18d4f1d32 0x420e76387669d33 0x1a142278dc31b41) (w 0x421e54885e29b43 0x35d2847c20b081e 0x2af40d0509386fe 0x17ca84dc14b02ea))) (q (q (w 0x11022f9c2a3054e 0x209284ec44308ca 0x11dc2df457f8afe 0x2ca409745bf8b76) (w 0x166c2908cee904b 0x428e086813e9653 0x1442852c06b10b5 0x172480045119456)) (q (w 0x127c1ba46178c2e 0x127e34386dc86eb 0x334a515cb291309 0x53c7684cd399a2) (w 0x2e1416f4ed18d52 0xfa41f2828916ea 0x164437042df876a 0xf1c77a4b758d52)))) (q (q (q (w 0x13a429f8d18970b 0x1b9434682cb0caa 0x7140c4893910b6 0x3c439c857315fa) (w 0x3ca409e81411152 0x6cc45a84bb0c22 0x8fc6ed893112f6 0x2274594852512d2)) (q (w 0x2e1a57ec8ef130a 0x25a25c3cbe10d1a 0x22d47944a2b9456 0x104c6b74ef58282) (w 0x3bd677a88ee9adf 0x6f40868afd12b9 0xc45c14f299dea 0x6f457e500197c2))) (q (q (w 0x37b42884afd9dea 0xd4479488d5027a 0x13546398537128a 0x3bd40de8a2b0b36) (w 0xd4657e895d1472 0xd461a885251309 0x3182288c1c52035 0x7d453948d58ada)) (q (w 0x18dc187831106aa 0x11346018a3a94e7 0x24b649685770aea 0x332a51dc2cb1b81) (w 0x28c631b84b51462 0x363a57ec41518cd 0x24b2175c35b05d6 0x86c601ca0d20fe))))) (q (q (q (q (w 0xb047358adf0f46 0x1e8a10dc1b901f6 0x1fa256fc0fb1806 0x25dc3b6892d126a) (w 0x86c07d81b905d6 0x241c45288f311e2 0x2b7a49ac90111ea 0x24d43cd879f1f96)) (q (w 0x241c47a89010372 0x23c407d88a511e6 0x300e07d8fcc926b 0x1407d80ef0259) (w 0x12c5ac40018002 0x26a44d18321063a 0x97439680010e6a 0xf541e982c106d6))) (q (q (w 0x3ec1758c0312ee 0x268c5ac831c8003 0x102c27740ef9352 0x1cb65dd8d2c84bb) (w 0x34425acc4bf0e35 0x6cc4328885021a 0x23ec45288f30372 0x1d547714bbb9c22)) (q (w 0x7ec16087a5135e 0x2c543f887e706d2 0x2b1c31b8cbd1b06 0x23f45b2860b0976) (w 0x241c70888fb19aa 0x747d688a511e6 0x13546484bbb9776 0x2eec34c861b18cf)))) (q (q (q (w 0xf3458a4bbb91ae 0x26bc09886bb0876 0x2b1c3f887e70e7e 0x2d1a21dc4bb0372) (w 0x10ea688c2c706d2 0xe8c1d28e550c66 0x3ec6498d4b126a 0x6e448388f511e2)) (q (w 0x384447d88a511e6 0x37061ff8bbb11f2 0x182c25d86331df1 0xc5c34c88ff1242) (w 0xffc46b8dc11bb6 0x2eec47c890711ea 0x22944798e1111f6 0x2484305829c9b83))) (q (q (w 0x376c34c88fd11fe 0x2eec47c890719aa 0x384447d84bb1b82 0xda4040429d91ae) (w 0x17e435d87210ede 0x1fac3d283f9135e 0x12ec56387f10fce 0x36ec1d283a31caa)) (q (w 0x6e4098806520fa 0x152c3e48c208103 0x41f403280810a8e 0x2d0c3c38d5f0262) (w 0x324c47a89010fa2 0x6e448380fb1a96 0x22944798e1111f6 0x2b242a3876e8103))))))))) (q (q (q (q (q (q (q (q (w 0x6e43cf87e90bf2 0x17c6be888487f3 0x11c26e0c29d10ca 0x3704238c1b306d6) (w 0x235c216861b11fa 0x219445288f3120e 0x370670888fb053a 0x6cc1b5854b1585)) (q (w 0x278415289429587 0x296440e85d31552 0x1ecc5718401132e 0x17142218b7d0f6a) (w 0x235c6ed88ff1242 0x10b430584bb0c6e 0xa7443288f51202 0x23ec5dd88f91b82))) (q (q (w 0x250e47e89071c22 0x3d346e584cf17c1 0x6f40a0813b01e2 0x184422187b31346) (w 0x23ec4428dc10976 0x2e5449088ff1c22 0x21945dd88f91286 0x24ec54d429d853a)) (q (w 0x229447981b31b82 0x23ec483829d0a96 0x19dc55a493b9c22 0x248449d49438fce) (w 0x12ec23888fd172a 0x23ec45288f3120e 0xa745dd88f91c22 0x24ee7b586d6853b)))) (q (q (q (w 0x149414e4ab591e2 0x152c62e8c209777 0x4c421d843500ca 0x2d0c0408d5f20fa) (w 0xe941fc8e550fa2 0x24d46498d4b0746 0x23d4480831701f6 0x384447d81b9120e)) (q (w 0x235a040c8a511e6 0x17a44328081156a 0x145c14e443b91f2 0x1b5c2838dfa956b) (w 0xb041d28e6a8daf 0xa7428b843a97c3 0x2045c288f08877 0x219446b8ab511f2))) (q (q (w 0x2eec21d868b0bd2 0x12b420b8b1a8103 0x1ee43f58ac88877 0x21e426982649637) (w 0x110464480651d8e 0x23d44808b071636 0x6e4307843b0b8a 0x384447d88a511e6)) (q (w 0x12cc320862e84cb 0x15d42688a0a9637 0x11343ac8264970b 0x23d4480843b1636) (w 0x6e45c2860f0b8a 0x23ec45288f3120e 0x413c54d42659c22 0x324c25685a301f6))))) (q (q (q (q (w 0x10ee30785c50aee 0x282463f8ec70649 0x994200843b160e 0x6e447a8901170a) (w 0x22944798e1111f6 0x167438d42658c1e 0x25043878ec71daa 0x37e42fc845c8877)) (q (w 0x1e3439f8805025a 0x31fc3eb87d30f4a 0x6e44a0843b000a 0x152c30788a511e6) (w 0x11343b08b070ede 0x150447a89010a8e 0x241c70888fb04ca 0x1a42028f0284cb))) (q (q (w 0x241c30785c504ca 0x15dc4368c9284cb 0x23e449084bb04ca 0x23f42e2860f156a) (w 0x2eec43281b911ea 0x22944798e1111f6 0x314a132c08111fe 0x1f9403487010eb6)) (q (w 0x2a7476a80f501f6 0x184425d87390b4e 0x23ac847880e8b47 0x3a5c29f854b110a) (w 0x23d446b8ef90c36 0x12ec45288f3120e 0x23c43088e1111f6 0x3082407c8f1078e)))) (q (q (q (w 0x31fc6af82bd1586 0x1a43e88b4304a2 0x1c6c10c83f900be 0x3ec20f8d3d126a) (w 0x12ec480880f062e 0x168c2ba85770c22 0x23ec46b861b0372 0x241c45288f31c22)) (q (w 0x2eec490886511ea 0x206132808111fe 0xa74040851711f1 0x9967ab86e48103) (w 0xf5c339827d1725 0xaea13ec2c70c76 0x33cc372429d8cbe 0x3fca2d1c685099e))) (q (q (w 0x152c6ab480f8de2 0x289a436c4bb10cb 0x1bea442c27115ae 0x12b42d348a58d46) (w 0x195410c826491af 0x3d0a132c5ed0be2 0xb7a2f6c4fd20fa 0xdde378837716b6)) (q (w 0x177c2f2820b0c41 0x18861d287088be3 0x1c3c2698dcb0f91 0xe9472a48f19cea) (w 0x19dc268831d0d66 0x2eba359cc4f0cfe 0x3dc7b04297852e 0x23d622c8f7491e7)))))) (q (q (q (q (q (w 0x19ac338827b04c1 0x49419c876691f3 0x241219ccc131d8e 0x128c31140818102) (w 0x131c24c8d608947 0x1bc06380bf08f6 0x2e1c4a34623813e 0x23f6569808091f7)) (q (w 0x2bd247fc3850101 0x3cc62d490188d6 0xbb61768c20920b 0xfc2483c6a90dc1) (w 0x39da490c9971346 0x1cbc0768733074a 0xa40fe87570eaa 0x2ddc0bd8ed28e5f))) (q (q (w 0x24d60848f2a8e67 0x3724a3c59918c9 0x9c43e284d7068e 0x294051809f18ca) (w 0x9c20cdc8c10336 0x28c6328b1f0696 0x22c46080a5032e 0x2c844a34347811a)) (q (w 0x66c1a381a11413 0x5ac0df808b010a 0x22c46083c1011a 0x2ee05d84a88337) (w 0x156c0b6882718c9 0xaec05e84a8868f 0x63c02c80570cc2 0xd1c5b487c5002a)))) (q (q (q (w 0x2140cd81bf0146 0x2ea05ec14f011a 0x125c06340bb80a2 0xadc15580bb00ba) (w 0x5405e81a3055e 0x2da40bc87c5029e 0x21404681bf068e 0x284a02ec0a30336)) (q (w 0x282402e40bb8ab6 0x16640d0405d811a 0x9c40a680bd8782 0x29404588c100ba) (w 0x6fc0cd80bb18ca 0x34345bb405d811a 0x28ca05dc1bf02d6 0x2c84632419b8582))) (q (q (w 0x2940bb856b0557 0xabe0a5805d037e 0x31423b849918c9 0x5d40bb8abd0a6e) (w 0x6fc157819d1182 0x155a157c14b00ba 0x2aec56443478986 0xedc5bb45578372)) (q (w 0x26a47248080876f 0x4c41e08735071a 0x257c1db89270372 0x2fc062805f068e) (w 0x426c489817712a6 0x44c08a8d9310e6 0x3c449a81950332 0x6fc46083a1055e))))) (q (q (q (q (w 0x251a062c14b00ba 0x29415541998a6e 0x15ac0df81990342 0x52c02e81bf02ee) (w 0xebc833405d818a 0x6a062cbff05b2 0x22a404041998a1e 0x9a47f5839c8557)) (q (w 0x34b41548d0904be 0x3a3c196872d15da 0x2ffc54442af876a 0x3a3c15782f5068f) (w 0xcca157c6ef076a 0x198c159850f8316 0x1a1c6a08e59094a 0x23823e2c5e9076a))) (q (q (w 0x15cc39a850516fe 0x3c4371813119f6 0xcb4197872d0432 0x2cc416f81a70f8a) (w 0xed42f48fb9055e 0x62c37142af8dde 0x141637782df076a 0x141439685f70d29)) (q (w 0x1bbc1da832d065e 0xed42fb850e8a0b 0x239c377869505be 0x14143438d411cb2) (w 0x6a157c2af076a 0x163447a42df8206 0x27c45fb83148a0b 0x3b4a1c2c385188a)))) (q (q (q (w 0x37da287c2371a86 0x45c00d45f785d2 0x25645194117823e 0x1cb61a8887c823f) (w 0x194a3e2c6ef1a69 0x23066e385e10812 0x84c49ac6150b92 0x2e5429089108427)) (q (w 0x27c63778a92928f 0x542504d06b07ad 0x27dc3f084d90e52 0x282415e82cb108e) (w 0x2ae429f854b110e 0x31a471441519816 0x177c80f84e509c2 0x2041b281510c6a))) (q (q (w 0x6e432a8e09123a 0x149443389f11212 0x348c36886d51f8e 0x251c25d86150b92) (w 0xa5449a4151972a 0x5441048f410bc2 0x382430a85c91e4a 0x349a0a8c8d91a6a)) (q (w 0x1d341a6840f0906 0x26da241c6150b92 0x21f2270c30501c2 0x36cc00c4729885a) (w 0x17243a086a91f8e 0x172449d900901ae 0x1b6405685128fc3 0xbdc26e868f0db6))))))) (q (q (q (q (q (q (w 0x1f844c981170036 0x2b630a85c91a46 0xefc3468501065d 0x18542e486a7110a) (w 0x349c3248b95001a 0x1f6a280c0ad081a 0xd9456d83d70cf2 0x282236cc1b911de)) (q (w 0x20ec5e783650376 0x195473f86d90e52 0x82c0fa86351a46 0x149406b80811b8e) (w 0x172430a840d1a4e 0xcba36ccb95015a 0x1b6406480c3030e 0x22141df82dd0d1a))) (q (q (w 0x140455f86050462 0x371c324820b0062 0x40a4206903b1a4e 0x166c30a85c9089e) (w 0x2b4004800d0796 0x8c624d84c6830f 0x18542e481870699 0x1a9c44240ad815a)) (q (w 0x335436b893a830f 0x18a4470834d8b92 0x10b444080d7015a 0x2b60a880ad0c2a) (w 0x3f0206bc34d11b5 0x35c0a8440d8b22 0x3382056c7c5015a 0x2ca44b440d78cf2)))) (q (q (q (w 0x1b5e2be89068a03 0x185436ccda311c5 0x238a056c0ad0db7 0x27e467047298a42) (w 0x1f6e0e18ab08f8b 0x2b60a8834d0159 0x1a2c41c85071275 0x1a64116832d0666)) (q (w 0xa3412541518c32 0x184c192434d8512 0x5461e381508a0f 0x389a3f0cacf09f9) (w 0x15cc74e825f04b6 0x12ec2388705110e 0x2b448988670372 0x1a5437789090826))) (q (q (w 0x34488891d0c32 0x145c1868151121e 0x20e61148e24861b 0x11c444348479d3a) (w 0x24740568913108e 0x1a5437789091222 0xc34423c1510c32 0x2cac5b4801a861b)) (q (w 0xd940dc8cbc9103 0x241c25c8908920f 0x244c30c842d10ce 0xea249ac081015a) (w 0x6e45a38b0d0582 0x38459e843a9277 0x26bc741443b81d2 0x10ec096893b0e6e))))) (q (q (q (q (w 0x324c583844d0f2e 0x12e448483650372 0x145c433890f0c26 0x24d42a08547085a) (w 0x242c30c830d0102 0x2b44898637122e 0xc360a88911123a 0x3a40f887b517e9)) (q (w 0x7c63098069080a 0x2c5c1eb8e830fc5 0x1fc43f387a5135e 0x1c044a08793125a) (w 0x243c07a80f903e2 0x245c48581b90a2e 0x242404083650c6e 0xffc2b58a908f2f))) (q (q (w 0x170c3728f3d1d42 0x3c9432f83c904b6 0x211c2098e9d04be 0x221c21688670f2e) (w 0x1864006861308e2 0x247448880ad1226 0x362c0a88909061a 0x376c2908f330c32)) (q (w 0xc367b1882282a3 0x26fa3cbc47b0461 0x26d23f1c65d0846 0x32aa411c69f0aea) (w 0x14940568c671bda 0x24d61ff8aaa908f 0x50249dc15111b1 0x1db24a3ceb91546)))) (q (q (q (w 0x1f14182496986d2 0x1f161b2867f0cee 0xdda06bc0d70609 0xb04186437783b6) (w 0x264e1e28b9a861b 0x6621d8c3b11735 0x4444234199822e 0x2bf46f841119276)) (q (w 0x22641648f1c908f 0x1e044d783d7162e 0x211c3de87b50f4a 0x12ec30981b918de) (w 0x150431b81f106ca 0x256478e49b5920e 0x1e944d783d7162e 0xd940dc87bd0f6a))) (q (q (w 0x1c3409449bf8c6e 0x211c07a82e901c2 0x6e44da81f7137e 0x7c41b284bb0c26) (w 0x4a648385410c6e 0x25643398fcf1259 0x1cfc4d788190fe2 0x1c360dc87370e76)) (q (w 0x4947638c93160d 0xc341eb49b581c2 0x24b43f887a50f02 0xd940dc812d1282) (w 0x3f42186c63703e2 0x20dc49683d712b2 0x292c3c08a0d0f3a 0x26fe1b281b90efe)))))) (q (q (q (q (q (w 0x27c621185950a25 0x3aea4fbc4711105 0x18dc64f853f1622 0x236c4778a138372) (w 0x264c6624a2791ca 0x11c444182ef001a 0x239446d8a270102 0x315a513cc7111de)) (q (w 0x218a513ca270dce 0x5440568a270222 0xec456941119276 0x6a1d8c2ef148e) (w 0x50468e810500ea 0x14940e88eb9020b 0x416082813a944f 0x272e37789cb0d29))) (q (q (w 0x22fa544c61f11c1 0x210c73f81bb1bbe 0x11c41b28883144e 0x1c32551cd8911b6) (w 0x15044da830d1d02 0x241c1b281291a9a 0x184c31b81b9137e 0x75c15741298976)) (q (w 0x152c157c8831396 0x12ec31b800d1572 0x69c4e5430d90c6 0xaba186c00d061a) (w 0x4a446d830d06de 0x24ec0068aa310c6 0x23bc47088dd11d2 0x239408882fd1512)))) (q (q (q (w 0x27da088c151015a 0x330c4c988ef198a 0x236a094c8e505de 0x20400681290762) (w 0x24ec0a880ad0222 0x265c4d78e2c815b 0x2b447141118c6e 0x5fa056c1511c22)) (q (w 0x3644274412986f6 0xabe37c869a82a3 0x28ca186c2f30625 0x1bc1fd43b1867e) (w 0x351a037c1391f8a 0x13a234dcab1014a 0x3baa386c5251706 0x314249dc4230b2a))) (q (q (w 0x264e31b8997135e 0x26fe26a851709cd 0x326a4e5ccb10101 0x1f246f84a8981f6) (w 0x10044d489a30f72 0x4c464287350e76 0xc5c4858c931a96 0x2eac7924aa381f6)) (q (w 0x376418a4ab59d3a 0x17242f08dc70812 0x104c1ff8f3c9577 0x3c9441c85c31522) (w 0x14fc2a588891d3a 0x362c3098a531262 0xb447264acf8c32 0x96c11488391eaa))))) (q (q (q (q (w 0x3455a82011d3a 0x36dc3724ad38c32 0xe842b9865515db 0x205472485a10cd6) (w 0x2bd605687850fce 0x3447638825108d 0x390c2268749028e 0x19dc68081ad0aee)) (q (w 0x293435d82ff0802 0x2fcc4c9895903de 0x3460f88af5135e 0x184c569808105ca) (w 0xc5c48584bb0c6e 0x2b407d84f10c32 0x6dc4248b391256 0x18dc30980d0828f))) (q (q (w 0x3ec18b890b0976 0x3d62068c0ad05ca 0x30bc80f8dcd0ad6 0x18642e48fc704d6) (w 0x19547ca47499642 0x20960568d231732 0x211e40a89211025 0x98227fc4ff1965)) (q (w 0x265c4d7864312b2 0x19ac15084ff0f9e 0x184c0f888470ce6 0x15042cf82618c6e) (w 0x1d2449381470a8e 0x12ec04086291262 0x2ce40db884915a6 0x3ec18b890b034e)))) (q (q (q (w 0x48c278892b015a 0x4b44d59034828f 0x242c3b789b50ebe 0x3ec64982e5062e) (w 0x264c57a484780ca 0x2a8c42385470802 0x17a431b861303e2 0x3ec6a584bb0c32)) (q (w 0x31746b64921815a 0x185c83e82a319d6 0x268c5cc8e49063e 0x1fc43f2878d0e7e) (w 0x3ec18b890b0bd2 0x1d2230bc5c905ca 0x16a42a588891846 0x24c449089270c2e))) (q (q (w 0x186405682fd0166 0x12ec0a381231256 0x40d431e8e888c2f 0x1947639045160e) (w 0x26bc096813101be 0x1fc43f3878d0e7e 0x352c649854b0b52 0x294c56989311112)) (q (w 0x17a425d86170102 0x3ec30c83171216 0x51c278892b015a 0x172478046179092) (w 0x40d44938219007a 0x17a41728921063e 0x24ac05680fb09e2 0x2ad410489268e93)))))))) (q (q (q (q (q (q (w 0x22243a48081159e 0x27a4496854b0ec2 0x26a43f885a91e1e 0x36ec25e87350e7e) (w 0xc5c48581470c2e 0x51e49580ad01f6 0x392418f8f710609 0xb9407d878b0efe)) (q (w 0x1d260a88c908c2f 0x9760078d9104b9 0x9d4490c76d1259 0x1e6c1818c3d07ae) (w 0x26a452589af141a 0xd940dc87850f16 0x22de45b86b69357 0x30f41b9876d19c2))) (q (q (w 0x9d42bb89af1346 0x2bec4ce87370e6a 0x104025813118c6 0xe8c4d5831f1ada) (w 0x242c1b28a6d074a 0xb940dc80fb062e 0x353a526c0e901c2 0x265c4d181e31ba2)) (q (w 0x9d42bb85750ede 0x267480b87370e6a 0x300c0988c6315f6 0x242c6b680410096) (w 0x3a407080fb062e 0xe8c1d28a4d1302 0x405a020c1b914da 0x1cf43cd81311bea)))) (q (q (q (w 0x10418f878b1352 0xb9407d83171216 0x29344c080e901c2 0x48c17e80b30bd2) (w 0x1060a380ad0372 0x1c8c18f80450169 0x1cd439d870b1352 0x1ac5968dbb1d36)) (q (w 0x12ec0dc83171216 0x6fc01e8880808b 0xc5c4858e9b0e16 0x7cc72441e39302) (w 0x78c022885a83e7 0x166457640459302 0x15ac02241e38cba 0xe8459081e31d46))) (q (q (w 0x2b417280fb03e6 0x11609182fd0166 0x15ac42d81bf197d 0x2c840f18ea30596) (w 0x5fc0c2817c83e7 0x30d204bc56b012e 0x216c0df8185814a 0xf0404b8ea30596)) (q (w 0xaf40068b2103e6 0x1e2c39e813100be 0xd8402283cd1c92 0x3ec30c804106aa) (w 0x227407480e10372 0x17a40568147149a 0x48c17e80b301ce 0x118c5908ea28083))))) (q (q (q (q (w 0x15d44ec876f113a 0x12c4cd8d4f0aee 0x1c9c0f1875b206a 0x242c2f489811d36) (w 0x2cc0dc8619062e 0x1cdc525812305fa 0xe84172831f1346 0x26a472483a3074a)) (q (w 0x2b407d8d5f0e6a 0x7ce1b28d52808b 0x292c3d18bc5008a 0x1046af87370e7a) (w 0x51c0dc80ad01f6 0xc5c48589208083 0xe8c1d2873f0fe2 0x11639e87a307a6))) (q (q (w 0x25b41e6c2091575 0x1143158b8d1243 0x1cdc4d78619015a 0x3ec6af81b9008b) (w 0xe9410d4a4d815a 0xc5c485892d0eda 0x1a2c7924abb8372 0x2aea567ce9d061e)) (q (w 0xdac1ad8acf112e 0x18645298a4d06aa 0x3ec6af873f0fe2 0x2b407d8d11015a) (w 0x1f243874a4d8372 0x283435d892d0a8e 0x844d489a3135e 0x1e6c3ce87a31806)))) (q (q (q (w 0xb1c31f83d715f6 0x242c2f4825506d2 0x6e405680fb062e 0x28341d18aba8043) (w 0x242c3d18c0315be 0xbaa12ac1b9062e 0xce41e942eb8746 0x95418b890b0436)) (q (w 0x1fc43c6873f0262 0x3ec0dc82eb1576 0xe942aa8e9a84ab 0x4c483e8ba304aa) (w 0x1f943c6873f1346 0xc5c4858abb0fe2 0xce607d81b905d6 0x104c25d85730e09))) (q (q (w 0x197c41c825b0dca 0x225c55a8e9d0402 0x3ec30c800d01be 0xd540224555815a) (w 0x225c6108acf20fa 0x2b407d83171216 0x8430c8a530372 0x26c456440458102)) (q (w 0x1142a5836b0f93 0x2b401083390c4a 0x184c49040458bd2 0x114032841b0e36) (w 0x3ec1d085550976 0x294c01083390372 0x17a405680810c32 0x152c1b58556808b)))))) (q (q (q (q (q (w 0x155456988968aab 0x3ec2788b2d10aa 0xce40228081015a 0x8601080ad0bd2) (w 0x3c945da868b061d 0x2932022c61914a6 0x389a010c0810042 0x96c20987050ae6)) (q (w 0x2ad474e82011072 0x12ec05680fb001a 0xd5480b425b8c32 0x1145ee8f410aab) (w 0x1cfc6af813100ca 0x2b418b890b0f4a 0x41f447847058372 0x1e7c60189a91686))) (q (q (w 0x390c812844d0f36 0x2b242d3900f0a86 0x227438287d70fe2 0x260464984bb04b6) (w 0x1040408a530042 0xc5c48581470372 0x12e405680fb0c32 0x10616f813a8043)) (q (w 0x1d9a0a3c2cb1439 0xe8c1638029208e 0xf5c1828303074a 0x1e943c089a307a6) (w 0x242c2d387f10fca 0x96e25d82e5062e 0xf3c16082230e5d 0x1e3418b890b058e)))) (q (q (q (w 0x3fc20d84fc8e0b 0x514350834290ab 0x313c31e819a828b 0x39d21a1c2c70d76) (w 0x29146c78ac50052 0xd9417283171216 0x390c3b78e9b1243 0xb1c1a185470b3e)) (q (w 0x15dc1b283171216 0xae407649b18aea 0x19ba3b0c7610e62 0x1c143b088190866) (w 0x2ae475d81b31066 0xa43c685470c7a 0xb943c083050606 0x6cc3b0443386ca))) (q (q (w 0x10cc3b7844d202e 0xc5c48585770aea 0xc0c014878d0f4a 0xd941728781060a) (w 0x150434f8aac8867 0x96e43b825a8ec3 0x1fbc03b90711949 0x2ac40bb8c370296)) (q (w 0x1fbe2b5808d1eb2 0xe843f781e31bf9 0x3f0c3828b21213e 0x20ec12d81a70366) (w 0x18642f48433028e 0x1e9418188770d5e 0xb943c0830505fa 0x8425c886906ca))))) (q (q (q (w 0x90212dc4bb015a 0x156c120c85d1f86 0x135c6a880d90a7a 0x407c36a86d10412) (w 0x172466e8fc70bc2 0xc5c31a863710e6 0x12e44348619015a 0x3b5a219cf0f0042)) (q (w 0xffc32a865d1fda 0x21cc30985d08a7b 0x14f61ff853d1a66 0xb044d88e3f1465) (w 0x19bc2a08677058e 0x10cc35d895919c2 0x242c12d87f1103e 0xd9425d80ad062e))) (q (q (w 0x19545488cde8ba3 0x151c33a85d10a7a 0x1aec35a8b210a7e 0x1ffc41b84330482) (w 0xd9412d87d70fe2 0x12e443488770c32 0x14fc559425b8976 0xd5420986bb1e7a)) (w 0x21746628acf1072 0x170c31b84710c26 0x34cc66f88730d16 0x219c619001a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,20771337584978511759055820990993080327),(3,1805979735667294212),(6,163),(7,119860593524869),(9,69521536635570077950288006),(10,119860593524871),(12,119860593524883),(13,9798992004),(16,9187518973136522108953),(23,7674638256168252850309),(32,972865490711003268),(33,812187197062890234389511913540),(34,75264155531563365941190812),(39,972878136772599943),(41,6494006103054195196039),(45,126457663250599),(46,8412422443576889213028),(48,10330320810210796642311),(55,534853873785734690390368469137),(62,756695457309204614),(64,1474612),(65,1207024624592855044),(75,923342939589288093),(77,108313439338637),(78,999887088273317903),(84,8781650092566125265031),(86,16711999542),(89,76473081297118850762317849),(93,477902286114187410320435323021),(94,7637726754722842624142),(98,549703714644382321117173522574),(102,1033125767164584837124),(104,2776758597637559153979010510009456923360108569),(107,940927521757171778295085572116),(108,100067639189659),(109,116010960257179),(119,15237402456538739040278),(128,25994340335139282386731012),(130,972878135564640401),(136,15385147564608570490916),(139,118209782145156),(143,517249969098023311461261407400700556984364),(148,66497598583874693809545356),(162,68627115231416724649671504049622712338),(163,3579091732649453518865),(168,972892982058655877),(173,11806335077677747380245),(179,15790975927630359339028),(180,1387141674270367780),(189,66498041319243261519470732),(194,62568405198181712555810952),(195,574474002144125907123796541602),(200,1004423673720004748),(201,67404108418090684514402440),(204,69823436044574058253271172),(205,2150158270771006118245676664365100),(231,123709823779009),(238,1013428673683005576),(241,1121523866067919038),(242,137453853139055),(243,7674633757517434462344),(244,9445746396616225054880),(245,31435023104301719850483720),(246,621521164172125038321786880215),(247,1711436585126076507),(248,3984951636813498490885),(249,11363757335096324431892),(253,1315079681447600132),(254,1315106069726666756),(255,1315106070263537668),(264,70126147164347283568476294),(265,623997043955529854551355359364),(266,1026920232789540996),(267,139104865722574),(269,20771337609743961784390301034488389657),(271,3800277004653611393031),(272,1324087980348203017),(273,589386673847065438610858665177499052711982),(280,131406673617100),(281,1040455772629557383),(282,819750800968704134),(283,1035923583082487942),(284,1035927981128999046),(285,1035927981732978822),(287,1008912431551160473),(288,871556941372245885759605186584),(289,1076487317018214562),(298,20771337609743961747483298239158099989),(299,139104194404535),(301,5050891970690140033169644874801176),(302,981903479848280197),(304,766327098276616451696929212334692220585011441340478832656),(306,7261652340915469336238160289218630),(307,1013428674287083673),(309,125908712800453),(311,4827787959666002072814074915397640),(312,102266259734690),(315,1387137825576951828),(318,7464808244169688853605281725415433),(320,13134550210374361653293),(321,126458401448087),(322,126034501461787381667758092),(327,69219342092158518741434525),(328,3837238055041308459025),(329,8117418667880270241946),(331,130302598029444),(334,8523251542751781896334),(338,1657381842846081063),(341,138001595465780),(343,9187519003930834509993),(344,1040455773099253903),(346,999920074092650643),(348,11438305440071300866067),(351,96717644530288697423372305),(353,114860570999345522087223366),(354,122105418783589787157012497),(356,14020912673430744506413),(361,31435023104301719850500113),(366,864788446912512165),(367,84122774061188),(368,12886237208),(373,4611978784842451255318),(374,51509349569725717604671840280767414276),(381,837769598330101906),(384,11363464595622852853780),(388,37782732347132897147518996),(390,103366241058963),(397,1585320401322909713),(401,1121518365959446678),(402,3837359667077674434568),(404,8191322751510859112615),(412,20771337622126385266556387603188490261),(413,16711950493),(416,155039394127890),(417,63140865363455057364850833846260170801),(419,9445602264933461147793),(420,9298154414233064145051),(422,1044939029009997990),(423,981889732597473426),(424,138550613057660),(431,1711436584052023325),(440,1711436584051908637),(441,1540298698364862486),(442,41543060664510646863053681473520681094),(443,1013416031312691357),(444,9445872482560169492625),(445,851279847053607069),(446,1139514621721690274),(447,1139514621251829917),(448,139104932970718),(450,139103523315893),(460,1135012671898681500),(463,136904701436071),(467,1765446242529656878),(469,869299743725289634),(470,58337201673477412225163406),(471,106115691282594),(472,2150158270771006118244576347389979),(475,869299744127860893),(478,136903292125337),(479,105015642783906),(480,12819202210),(486,76171514159232467875569833),(492,9335174003719402733730),(494,7010555477762455486575),(495,16779059393),(502,8818584123005593862279),(503,1010270297069634516180458315824),(504,881516675039932465394288345092),(505,2109625643747527745393477986492439),(506,218259904036963),(507,15638257893),(508,571695147764786363487390821860395425652761),(509,950348591616016516),(510,824242854582845526),(515,1459221259950268420),(518,986392782737481878),(520,7895967656007152246870),(527,3837386685925652897799),(528,8449478085501760348322),(530,999917328870793351),(533,569517103203430547493825347719),(534,16712007833),(535,126457663250566),(536,15101255863),(537,517270574768980738648249962552241439645720),(541,556767917331556939934404133823252156063765),(548,192420978090061),(550,15053020595190753755202),(552,923326993851793540),(554,15101255830),(555,14499438108649850052614),(557,84931097580054907558871062),(558,6287762397439232959580875475959812),(559,11806479192864682352657),(560,65894242622850078675615876),(562,1459221260285812740),(568,563005485268607005),(569,67102135271651103778979985),(574,14497235149),(577,9298280536465791975557),(582,1657384043480211527),(591,140753462083763),(593,15436669071),(595,968387732090126486),(604,136904701386921),(613,15034097808),(614,15302590611),(623,123708011364494),(624,6247229765882061438279230744109062),(633,58492522448082075042694697135748079645),(639,56826646987983072070371289755791048708),(640,138555176222816),(642,140752925188311),(643,3726679202635417124872),(644,14966907031),(646,8523395679932774629508),(647,569503199117631917162293690502),(648,10268844167),(659,16980386007),(665,2924887),(666,139102919516317),(669,262472305979671133941301526556),(682,122113314548523328810180640),(683,3579082717203660242969),(690,33249297399054536035139616),(691,77380587539285585618550941),(701,1576312102623821902),(703,1153045214363582624),(704,8523409190731657134287),(706,8117414155484079988869),(707,1121523315909484751),(721,12618644919139875610694),(722,12986944728738600034321),(725,292766962805800977),(735,9445746397715736666272),(739,16913375373),(741,15436906723),(743,114855922419835097512902693),(746,7221231096757792477544315527307269),(750,16980025501),(755,7708078290577981584557795260669972),(758,3813808562814048273380929668880884341988835346),(760,74962108715263623284949125),(761,13208337187766832455727),(763,15385134050510213914643),(764,1000352270420319868178714255392),(766,13208364209916567248966),(779,8681180827412480528035263201615892),(783,139103523110999),(784,117571946960034927953240108),(785,67706339872994892100804743),(788,1139537711398584407),(790,15975740603193746694169),(791,32644834507279763107266628),(792,108211479504873220928684119),(793,14497120349),(801,114861087508177387602190381),(806,138554371768524),(807,138554371768492),(808,130307430383788),(809,138554371571884),(813,1648378493358686254),(817,131407076245678),(820,12986998773583396085792),(832,1878068121400131634),(843,17181909145),(845,343041183825124270416954348088048063971464),(850,139103120875677),(851,1044962122512392367),(854,1017933926738911415),(857,517280707840192137675290826235340910944278),(862,4239536171769933726358021562695837),(866,28317776302989068642130713966038496449290116964356),(871,1153060608264356014),(873,124825649627337670324174870),(875,140752589643966),(876,136904768290912),(877,1121523316177567840),(891,1139534413736255650),(894,1751936540138848260),(895,8191210140627708854419),(896,1769950938648330244),(897,13134635782615975370788),(899,62870636653085369849487502),(900,1751958533056086060),(901,1823994134176776196),(902,1121517265642356889),(903,1842008532686258180),(904,1013428677844287623),(905,436899745752399889),(906,37781330218940160975093792),(907,18135842874288826065534996),(908,1445714860993806384),(909,31435023104301719850500104),(911,756690507694612573),(912,3318029),(913,3481873),(914,3547409),(915,1769972931565568044),(916,136903761657952),(917,3252501),(918,138550612819992),(919,421967749281364226408977095986057461301269),(920,3350805),(921,4462608014786254092587878518456456),(924,3800466180030907809814),(926,3514649),(927,3547417),(928,137454121574547),(931,3318043),(932,1026939476390822045),(933,3416349),(934,125908847100037),(935,3547421),(937,3219749),(938,3252517),(940,3350821),(942,3252519),(944,4612122919274396909628),(945,14352044320389790793794),(946,14499618272979467206722),(947,1783483730447679532),(948,307041169708493860410606764060),(949,1819512527466643500),(950,1842030525603495980),(951,14942340130748496445506),(954,15089724909611687182352),(956,77378373754332164943773841),(957,15973728443),(960,3547445),(961,128107601871013),(963,3449143),(966,3547447),(967,3252549),(968,3910998008641286946860),(970,3910993502292410744876),(971,131406673617037),(972,32038674276312695781498884),(978,3547457),(979,3318085),(981,3318087),(982,3318111),(984,1049457474527527093),(987,3023177),(988,3481929),(989,1616849446199934984),(991,15385147558008749203492),(992,92368775725188),(993,15385147558008749203476),(994,4612172452821238980628),(995,864771401797632064),(996,37782916796576828725100569),(997,963850593599782998),(998,105015844151461),(1000,3449175),(1002,3514711),(1005,623989789994617163968484188300),(1008,29319919527919614054105110),(1009,1153048512697131215),(1014,1589806406616612896),(1017,1008886589873487968),(1019,12282405028),(1020,3449189),(1021,3481957),(1022,2924897),(1024,37783433363963737478234150),(1026,3481959),(1029,9335097462319832735908),(1031,123709756547255),(1036,3481969),(1037,3837377684775390257222),(1040,1040435979809554582),(1041,37782916796576830470152224),(1042,338959789750928672155962668486024764194841),(1043,113811198836890),(1044,136354073264332),(1046,1153027620096721041),(1047,548888),(1052,1044962120431952041),(1055,3800484194429417340950),(1056,123710025072775),(1058,62870046267194771252543621),(1059,144296673199040753244074486107960626061321),(1061,140754468700333),(1066,1540282755446136839),(1067,154487894016032),(1071,13577290084189959757871),(1072,1441187618913198097),(1074,12987070831176628543513),(1077,136904097587350),(1078,1585335794820947993),(1084,881501563393400308432514744324),(1087,1139536612759691426),(1088,8117414157133615865990),(1090,8338874177855457427618),(1094,1153060608130425048),(1100,1387177408666705956),(1103,136903627759766),(1105,1153060607324987597),(1106,1157563109588336832),(1107,8194355942810861777645007886712854),(1108,138001595670684),(1109,1013422626637562001),(1110,37781330218940160975044630),(1111,15906668685),(1112,12148048019),(1113,118207298977924),(1114,118759403888787),(1115,8276163990503171781435140120002620),(1117,16846127300),(1119,1657393389127606289),(1120,623997043992432376839687995556),(1121,1035946675980648595),(1122,7969961802832651796612),(1123,139104932700348),(1124,10330415388002196004872),(1125,3568500365629460897857599763771208290642575366),(1126,2150098843603384418180325745795078),(1127,1139536065151566034),(1129,563000535318634528),(1130,139102650925213),(1131,1585320401457242144),(1135,824256599887724694),(1141,12282208403),(1144,4561042818328967511978927799804418771594035204),(1145,1261038133911388167),(1146,140752925212891),(1147,14497235013),(1148,7464199112992829002551229451452432),(1149,544758905958277536724739498118),(1150,869298643609600052),(1151,139101174472756),(1152,1711436586065436741),(1153,881519697280694527872081698848),(1154,3456759802610970293228846808983953707041480708),(1155,37782658542159796791320601),(1157,1491011),(1158,4612140919377509883912),(1164,1711436585126060123),(1168,982962173334481132321407148064),(1174,1010265462141159845005101645856),(1178,14093623365),(1180,99517749076101),(1181,136904701567183),(1182,100617462030469),(1184,15089828501747556081668),(1185,1589839394113216572),(1186,1135030266232430748),(1187,75263602088701610175963281),(1189,136349240836228),(1191,633901773896644841369205670098),(1196,1711436585125765173),(1202,3568500365629460897857599763771208290642616326),(1204,123617277219031559224901678),(1207,1441187619047702573),(1211,1441220604597878829),(1215,1657381843852976176),(1217,13577299091389214498861),(1219,1540287703718486098),(1220,12618036870511105556559),(1221,1396149973036736550),(1222,76473782579684604398510133),(1223,1026941675950948556),(1224,99517413433477),(1225,15385147564608570753092),(1226,1657385142991847469),(1227,3416421),(1228,16711950551),(1229,28412966809682178847457300),(1230,28412966809682178847457288),(1231,108313439240333),(1232,972895731106570438),(1233,3383639),(1234,2810185),(1235,1481735960290443286),(1236,3383607),(1237,3468108903768523247772356509171996351665651737),(1238,18740379584583234373206036),(1239,3416445),(1241,37783433354953239219109968),(1242,144295842289559089480941568138818778996745),(1243,6247229765882061438279230744051718),(1244,131401304367238),(1245,3984965147614998175761),(1246,84628386433217747979804692),(1247,136903963369668),(1248,26297162157915840696205332),(1249,3468379716618840866835),(1250,3579082717201176887313),(1251,1540282755446104086),(1252,16846127320),(1253,106113879220276),(1254,1396149973036736534),(1255,140754468831452),(1256,1761433),(1257,84122774044758),(1258,136903627415685),(1259,11363757328498918924313),(1260,11363568183911840456729),(1261,139104932954332),(1262,7674732831760427630725),(1263,1013428674756812935),(1264,13208337187768913027151),(1265,139102986444988),(1266,136350247157824),(1267,3121473),(1268,141303955292224),(1269,32040039506532928642973762),(1270,869279400746729614),(1271,869295345544577186),(1272,1040449725517127830),(1273,8376892688969767052951997208797193),(1274,123709823844545),(1275,6198808639034534666305),(1276,3121461),(1277,1855536379099480096),(1278,436900845264027665),(1279,17247993920),(1280,4612235510914549817373),(1281,26296424243129542303227924),(1282,12282282134),(1283,12282380438),(1284,33249444896445931912036384),(1285,29319919527919614859722784),(1286,3514721),(1287,67707446749699107198189704),(1288,4503172834296305406182343509754001),(1289,616559123939064598538333102105),(1290,29319845686888028522807328),(1291,1873533183140954144),(1292,140754468831420),(1293,12282405014),(1295,13135072629580605579300),(1296,139103321890973),(1297,272378244514514778272773226518),(1298,1013430876867543236),(1299,1121496923066540177),(1300,869296994543542434),(1301,16912449632),(1302,3023207),(1303,3514653),(1304,4612154448320548937776),(1305,262470492037476332793191841836),(1306,12617949331),(1307,140750441808025),(1308,14765711513),(1309,1441220604597608465),(1310,703187724824897537175839735820),(1311,140754468380829),(1312,972863841443651719),(1313,139102718148765),(1314,37781330218939061262123040),(1315,12617965749),(1316,1044962122310688903),(1317,3416373),(1319,97867072192659),(1320,1585335794821341216),(1321,16980582632),(1322,106115154460822),(1323,77380513720766502276448416),(1324,3383655),(1325,591805464999363113123472277638),(1326,65286606413638293768339473),(1327,9335052421375286984858),(1328,76472675419212386325897349),(1329,16980385980),(1330,1153045214162190489),(1331,120960775921797),(1332,77379554463061318557016224),(1333,6936754982421794078865),(1334,215421214167891416914290016281),(1335,1860016886029533206),(1336,37783433305389451108917273),(1337,6678523064142919409756),(1338,1391681012522254396),(1339,37783433282875301464145940),(1340,1445688469291941908),(1341,53198639728292136364343429),(1342,11990861078954968186946),(1343,1855518784765788192),(1344,193528878342176),(1345,3121495),(1346,2810167),(1347,37783433282878050847391776),(1348,84628017399257081986621460),(1349,19647258416744840497987604),(1350,37783433282875301464260644),(1351,1477237857079926792),(1352,15235514564),(1353,140754200338601),(1354,7637744768020833730696),(1355,3449161),(1356,2892105),(1357,31435650392705809076453384),(1358,31435650401713008331194376),(1359,140754468847838),(1360,1711436586065240109),(1361,11419163622717615516313004260336151663410197626884),(1362,9298203974172413624516),(1363,3800466180031243804754),(1364,1612345298226176038),(1365,14094467165),(1367,8486502177489288429718),(1368,623988277804270929959900651660),(1369,15235514437),(1370,9187518979738424344733),(1371,37783433305410893599178784),(1372,37782916796576829731733536),(1373,58488567378209362856223011785616490521),(1374,105016045478050),(1375,117661570228358),(1376,1026920778988101686),(1377,4612122911576070422557),(1378,19647332235247982129446932),(1379,193520556802080),(1380,1585320401322909721),(1381,7084252354570109820981),(1382,37783433305411993916112928),(1383,9187518983587520389277),(1384,4694451154981720122096879808084199672020934678),(1385,75264155630642557340590225),(1386,7674638264415596716168),(1387,138000387637410),(1388,37783433354935644885319712),(1389,37783433354935644281241632),(1390,28412966863738020437475350),(1391,436943330464094731048757372728776155406342),(1392,1711436586065338413),(1393,3514697),(1394,1153027619291414685),(1395,1585320401456799761),(1396,140750441906333),(1397,1787965337157812228),(1399,1585320401322582033),(1400,999901932352151702),(1401,1711471770639220828),(1403,1130534910794539170),(1404,103366375415972),(1405,19647258394216945212899336),(1406,12101532540046865457160),(1407,1585320401457127449),(1408,31435650392705808942235656),(1409,1477237858892300356),(1410,940942028867007175288410374204),(1411,14610298737421724516418),(1412,127558718431395),(1413,1044961022799282309),(1414,19647332235236435579551764),(1415,228704928890912),(1417,3023201),(1418,32644834489262066062721056),(1419,96718677692073663508422681),(1420,1589827848435712068),(1422,14765719621),(1424,1794205),(1425,2531609),(1426,12987070831177568067609),(1427,12148162733),(1428,16711950460),(1429,8117414157133615865989),(1431,9224227824150620029085),(1432,92368640614409),(1433,1603350193733673028),(1434,29319845686869884097691656),(1435,9335097462319832473764),(1436,864776896871931929),(1437,1139548160517578940),(1439,62569032400989367489888392),(1440,1607853793226752060),(1441,3449113),(1442,1585388571379376153),(1443,19647258394216945212899348),(1444,64684246671375854973673606),(1445,140754468847806),(1446,1002816059063645395572853194758),(1447,13023964316573926596628),(1448,77380513720764852942020770),(1449,14497235037),(1450,990895283725639825),(1451,31435650401713008331489312),(1452,31434653998279611327324168),(1454,75864707303736154859733024),(1455,137454927200439),(1456,10330415389651463372805),(1457,14497276100),(1458,16712007895),(1459,8781695141208057888974),(1460,990895282853224595),(1461,11806479192864883712025),(1462,16711950529),(1463,1121523316177813670),(1464,8117414164280642871441),(1465,168797668150216573936684183444274720972806),(1466,17181663422),(1467,869298643609600157),(1468,140754267414718),(1469,257515709270439689015296950280),(1470,32644834507279762436161544),(1471,15237479035876493942822),(1472,257517825333517032812936634376),(1473,14161453220),(1474,3579082731498989207584),(1476,4058770141607484588068),(1477,846779545021554828),(1478,1711436586065633340),(1479,1071983716048068679),(1480,31435650401707508222795784),(1481,107598382910851809831845897),(1482,136904701681880),(1483,1153027619626958993),(1484,1022608598670675382811293573145),(1486,886468435123296013548869959702),(1487,77378373745326065200660625),(1488,106115154460838),(1489,103374594950219900188172295),(1490,990895284665188509),(1491,77380034145969475148890263),(1492,1477237856945709064),(1493,15235195044),(1494,1153058956312453295),(1496,13208364209916567281702),(1497,257522661221262924919569956886),(1498,1135012671898640540),(1499,125906229543045),(1500,140754267127919),(1502,9445872480361146392738),(1503,5756059726129482072092),(1504,137453853196399),(1505,999899734335553686),(1506,96725429056282854917668884),(1507,16980582625),(1508,136904298922177),(1509,9150575964640159064221),(1510,104465887043719),(1512,9445872501804441993425),(1513,14765670469),(1514,1139516821281816738),(1515,9150657041529354633318),(1516,1135011022027219100),(1517,7047444454062500708488),(1518,14942159953224739758086),(1519,12654934852911161876487),(1520,11806353092075787247641),(1521,106115154362518),(1522,70126147164342885991891080),(1523,118759538032793),(1524,11438134369258574372886),(1525,12282380441),(1526,1612349146651205719),(1527,1130533264211607716),(1528,1153043562075881634),(1529,126035128867289459990429732),(1530,1477237858892283912),(1532,17181909207),(1533,140754468716734),(1534,12617998517),(1536,14647012062339038109700),(1537,11843201538727830822919),(1538,13577299091390624178253),(1539,815247201609728157),(1540,1022615852926019911180568018966),(1541,127008962322565),(1542,3023129),(1543,118209647976595),(1544,1116998822943662096),(1546,130307430523052),(1547,136354408882380),(1548,103374595022295088895549462),(1549,702640713217089569),(1550,8191210140627239051399),(1551,16980304065),(1552,19949194611137382822494212),(1553,88514981232656),(1554,562164084513665343497573594089986090647556),(1555,1139523418284359837),(1556,1153060609472446652),(1557,11363649242107861958661),(1558,1139537714419056815),(1560,139103120662711),(1561,8191322747111268819079),(1562,53199119357155448965939336),(1563,779215654804922503),(1564,37782510945671615986565152),(1565,140754468454511),(1566,208924121587772),(1567,208915598762076),(1568,1711436584052031547),(1569,136353871487108),(1571,140754468716727),(1572,1139542110049312935),(1573,1396146124343336982),(1574,114859759342597481028755488),(1577,1022627332334852472087108960310),(1578,13208337187768711766095),(1580,29319845686869884097708052),(1581,3456759802610970293228846808983953707041439748),(1583,32040297616812779986280454),(1584,14765711556),(1585,215419702752330945951726510088),(1589,76171551124774360572231870),(1590,14765711429),(1592,16711868609),(1593,9298167939327409668252),(1594,981902380337037398),(1595,31435650401713008196976648),(1596,130857119236286),(1597,122060220711062),(1598,544758600885731275451612266504),(1599,1540287703248216083),(1600,1139547059999326365),(1601,76473265944715673285705885),(1602,31435023095294520595759112),(1603,126035128849273411609174061),(1605,940937797626638517488289628182),(1606,309516445619338755318233964597),(1607,1932061834005889032),(1608,125358822801540),(1609,436896997912608790),(1610,120411020476573),(1611,1026940575633998021),(1612,1026940576305135822),(1614,591802740230241978953385951254),(1615,16711909591),(1616,4612149944718371233828),(1617,13577366645385034596400),(1618,8707854109071897665669),(1619,123159329734855),(1620,12987070831177568362525),(1621,16711868612),(1622,16845807780),(1623,29319919473846178935898120),(1624,106115020128413),(1625,56826646987983072070380302455355416580),(1626,2068969203677620439441654931308548),(1627,77379738971042150021128352),(1628,1076464776828543126),(1629,1153058958997176526),(1630,4612140935322240778272),(1631,8117490733720645378193),(1632,7674638264415596716172),(1633,1139547607204798626),(1634,815249400767201437),(1635,6493974569610130817159),(1636,1261025489527685127),(1637,13134644787616005505101),(1638,130307430326404),(1639,180326886932547),(1640,11437445232199360462895),(1641,3456759802611396243640586916833859183545827332),(1642,136904567357609),(1643,14563328024),(1644,9335097462319832539309),(1645,1071980421272051902),(1647,1121527164670107874),(1648,14020088513050138124341),(1649,131407076188294),(1650,131407277514886),(1651,8560329705974331129990),(1652,193520556818524),(1653,1261029338288168967),(1654,3911002512240713056305),(1655,136903694188640),(1656,92369245626500),(1658,126455112196167),(1659,940942028866989159238418833461),(1660,16711950489),(1661,16711876801),(1662,1860038328989663254),(1663,29319919527921814218211350),(1665,1540298698834763798),(1666,29319919505398867809271830),(1667,37782510954696409440813088),(1669,972865490711093381),(1671,13577290084191100739601),(1673,13208364209916567371863),(1674,118757524643975),(1675,196819494387791),(1676,33249297399069380650074144),(1677,1049447026616762533),(1678,118757994471559),(1679,1477288986652958799),(1680,118761685516441),(1681,9187550532977523703905),(1682,8707908164913420738729),(1684,100616589467780),(1685,1540287703718486038),(1687,1153027618351849617),(1688,16980123805),(1689,1121527164602982497),(1690,140754200355045),(1691,3969679664935341329451999059053977205614166060),(1692,272378244514564324466885181462),(1693,77378373745327714468077713),(1694,31435871731111196889497625),(1695,1153043563350868125),(1696,1126036810940031166),(1698,1477237857079992337),(1700,1603340847884836900),(1701,4612122917624860639254),(1702,563003284903133216),(1703,12617964804669589348377),(1704,1126026915805282482),(1705,1387141674270367764),(1706,972870438983245957),(1708,137455665397953),(1709,1013423728363749521),(1710,84628017354219986402648089),(1711,10330613566177009647636),(1713,1585389670891126816),(1714,11806353092076257116189),(1715,1153043561941565590),(1716,123709823795353),(1717,1153052361591742654),(1718,30830043577577798159613956),(1719,1040455772629418055),(1720,68916446482411162749247630),(1721,140753462108350),(1722,1139548160517439645),(1723,139103389237426),(1724,1747451633954234372),(1725,1950091627557437460),(1726,118757793144968),(1727,1540282755445891091),(1728,972895731106570390),(1729,4612140935322240581664),(1730,92919001432209),(1731,139104932839614),(1732,16711688345),(1733,16712007873),(1734,32040076422541273222185026),(1735,19647332235249081641074710),(1736,121509860581509),(1738,136904768757976),(1739,139104060448988),(1740,1153058409308528856),(1741,125906363785385),(1742,125909182644429),(1743,16980582553),(1744,9261301474976778084557),(1745,16712007905),(1746,999917878962176135),(1747,130307430326444),(1748,16980582616),(1749,120411020517526),(1750,136904097587335),(1751,1040453574143393927),(1752,33249445004552116728627268),(1753,5050891988826462662457761843183748),(1754,1153045214430691485),(1756,138553766576195),(1757,1261061223655587857),(1758,1477237858623922246),(1759,139102650605721),(1761,1130525566757953671),(1762,11806208975238779346969),(1764,14765719699),(1765,1540287703248683030),(1767,140751515803838),(1768,195719848419405),(1769,1153045214430691536),(1770,12282380454),(1771,1657385142991724561),(1772,138554371571901),(1773,136904701575337),(1774,2695489),(1776,1914090322020401200),(1777,4848065414793214095374973951721618),(1778,463924094242054211),(1779,16980476129),(1780,1031446924644434117),(1781,123709555138713),(1783,11806479192865823432736),(1785,57430728741723228793978967),(1791,1139534415548539042),(1792,972861641278586896),(1793,15237433991081979469849),(1794,761198506106298407),(1795,77380587633858430155210914),(1797,15385147558008279416877),(1798,16040902799),(1799,84122707042440),(1800,2040033),(1801,123708011389064),(1802,136899466543240),(1803,125358017388679),(1804,140744938217535),(1805,1657385142991986736),(1806,1585335794820972573),(1807,76170886956403917052772485),(1808,1116971878934913053),(1809,16644825292),(1811,137454457438383),(1812,1157556511042060466),(1813,8264956589474239512672),(1815,1008926177124515936),(1816,262470492037476332790507159556),(1817,12101532540046865457220),(1818,684615317376630808),(1819,1044931881915957381),(1820,2150098845719558013830939430526982),(1821,1067474069577007261),(1822,71939646596761015184359593),(1824,864795044384989340),(1825,119687567288493311217205314),(1826,9224444015624163000482),(1827,1071984270166999175),(1828,11437373172956055117849),(1829,2535563670948496279326199803977774),(1831,1121522765952377038),(1832,120960775692421),(1833,139101174423712),(1834,37782953658532082238308398),(1835,13208364209916567281715),(1836,1126036812013772990),(1837,1477237308465479748),(1838,36176403084776215428067261901697055697645026295814),(1839,15237433991081509568537),(1840,846844681832268992830538719254),(1841,1540282755446136851),(1842,13208422760010325221414),(1843,8486502191785355919566),(1844,1022637608204319197534605467673),(1846,1396207697397170198),(1847,33551602663459632861003820),(1848,33551491928950896100589612),(1849,13577272056596169883695),(1850,14647106643980540108804),(1852,8449347462419258081413),(1853,7895909108658213396501),(1854,13577290084189959888913),(1855,92368640942129),(1857,1711436585125814331),(1858,1040457421293019302),(1859,7305658333200229924999),(1861,9224371949784257527958),(1862,999917328870719671),(1864,59489890207579535826670932935758250000),(1865,1153058958460068023),(1866,9335043388883439165585),(1868,68623545455525960599561125613449699353),(1869,14905446628856175190060),(1870,99517480640669),(1871,9335178526560819085469),(1874,1139536062198317213),(1875,1035947774888738918),(1876,9445804949459097403558),(1877,9445746381770938720418),(1878,4649875532691232542928384145858649373337337902),(1879,119860593524904),(1880,126454038601752),(1881,1139516819939541152),(1882,13577299091389214728261),(1883,7084410015749225414812),(1884,136899936329878),(1885,14020088505352482988085),(1886,1153040266292764879),(1887,435579043755355389315240166094248790573088),(1888,756690507694350397),(1889,309517653216830649460676886550),(1890,1540278906819895303),(1891,1787965337627672585),(1892,9224407986827143938201),(1893,8377269058707474375088808988762134),(1894,88520953921552),(1895,92369782513692),(1896,8486502193432945229981),(1897,6494042131851214160008),(1898,423386195876323335),(1900,1031427681043259561),(1901,1153058958460182727),(1902,13208945174268498190406),(1903,122609238278208),(1904,7305698876042572267655),(1906,140754468593857),(1907,15532901663382566641762),(1908,1153060606519468128),(1909,136904097587398),(1910,11363649248705133297709),(1911,76472675441738631538278557),(1912,1324114369768120326),(1913,1117024113858805935),(1915,1008906931979452512),(1916,1393938149488581124016393548425781815863066649),(1917,3813571725788089097428966604677465285943738412),(1918,10884056434532395089986),(1919,136351724003460),(1920,75264155684703894810968198),(1922,9187487477084511199441),(1923,860288146289868962),(1924,4612149944718908203025),(1925,6936754982421794078853),(1926,139104932823228),(1927,140754200354985),(1928,136349105725449),(1929,136349710737540),(1930,1117016417277452433),(1931,111527465611576749402406934),(1932,136354543165644),(1933,1139536065151598752),(1935,1873554075674099734),(1936,9445872513899338244253),(1937,7121298999746992775313),(1938,1121523315976298665),(1939,67964043233924354043150126101660057604),(1942,138554371514557),(1943,815247201072857245),(1944,2150175607069896720337864199553028),(1945,139104932913321),(1946,3023169),(1947,1139547610224754860),(1948,136904701649065),(1949,120407261945996),(1950,37782769240641938240618564),(1951,119989687923298944350830596),(1952,103366241140905),(1953,262474421489161483201370275844),(1954,255944016192933682284735817875106930245337399871873046),(1955,3800466176182080241686),(1956,1157562008867749952),(1957,13208337187768711438383),(1959,1661885441667964945),(1960,137455665160287),(1961,122113314174702019078783005),(1962,16778911919),(1963,1130507972356915350),(1964,76171071383310059552637085),(1965,125358352932996),(1966,815249950523097250),(1967,7674638256168252833927),(1970,1116971876787429401),(1971,9224407986827613700246),(1972,232759023736076107084845989908),(1974,9298226487221271396509),(1975,1135007721545826428),(1977,421967749017635955110772473907013205827606),(1979,1153058409174204585),(1980,89162190343223924555874370),(1981,15238127624041353854998),(1982,1441205211435089937),(1983,125908847091845),(1984,1481744757793030224),(1985,1153060607727730850),(1986,837766848812695697),(1987,3800421137435417001991),(1988,2150098845719631841347876782391300),(1989,139104865411168),(1990,131407076188334),(1991,11363464594521126412293),(1992,1153060608331235485),(1993,12101532540045724098568),(1995,9445872513895646904477),(1996,33249445004549917436936224),(1997,140754468593854),(1998,1315106069726666765),(1999,131407076245671),(2000,126456722956352),(2001,1391626030229389320),(2002,837764099563708551),(2003,16644866153),(2004,18135916674775919785852948),(2005,8264843959344669401113),(2007,18135842811238431282331656),(2008,16644882537),(2009,14966948008),(2010,1116978473051824149),(2011,2150158270771006118239079124811820),(2012,15436415081),(2013,122113314174702019548717088),(2014,29319661129369800717606937),(2015,262470492037476332790977019913),(2017,702645111263600673),(2019,136904701681871),(2020,9224444012877531635902),(2024,1842030526073356337),(2025,1139510223205376162),(2026,124807321936022),(2027,8191210156572640805006),(2028,124809201172684),(2029,11990861065210066034732),(2030,1261043631469543441),(2031,140754468700269),(2032,139102717714579),(2033,116011228913830),(2034,139102114029751),(2035,139103053660328),(2036,126035128867289459990233148),(2038,4612181469917105127484),(2039,1071978769857044646),(2040,8191286718314249896081),(2042,1139536614974398628),(2043,14765744344),(2044,1657381842846064677),(2045,7896017197252722999317),(2046,1873515038850072584),(2047,29318849450111458238210070),(2048,118759403626629),(2049,26296350433634148407255060),(2050,1261023840260243473),(2051,589328980125787105439928926342),(2052,1040457420286083204),(2053,8191250689517230932103),(2054,8486204919017993150497),(2055,1585320400316006429),(2056,9445872498501275271196),(2057,5756068777312087449624),(2058,119988322697587809748828164),(2059,122113314174702019414515744),(2060,130868433726703586047631365),(2062,1153027620231053345),(2063,8707908163813708087502),(2064,1010265461440143036156815343645),(2065,1365185175439622160390),(2066,53171269989667405922270528087676682269),(2067,202317321011297),(2069,99143871166988698312605766),(2070,446468079780833630306850659425438015209538),(2071,14020390286112150470763),(2072,2515281262251871046538346673750044),(2073,15089733919008555704326),(2074,93702598165046504173256710),(2075,9334863232799689334808),(2076,1044961022799651021),(2077,8560320698775747829966),(2078,12101532525199028715525),(2079,435607954788752551008007783661828038639622),(2080,562164749188525324883156363724867061825540),(2081,1022571721747150195295640870967),(2082,730469250420861735095045865478),(2084,381133864561177878004133271037390616674310),(2085,1062975421308903557),(2086,12101532542245418876933),(2087,7159948112750666827515162131636233),(2088,141574580437472461531079393264546506604569),(2089,139103321653272),(2090,71115847932763770206471923401461334045),(2091,9445732883066818846870),(2092,136354543149262),(2093,136904701681879),(2094,209464146591841),(2095,981897982155833478),(2096,69521425950599287018021011),(2097,31133049881308641494245398),(2098,1878069771338743868),(2099,8191210155471317213326),(2100,1153045212618309789),(2102,927853683961716870),(2103,1711436584253612092),(2104,41874921398445464383484471080253456517),(2105,1035947775090065607),(2106,37782510923150869070585881),(2107,1044962122311327951),(2108,7932987261437885997188),(2109,6247291675880199660605970904662022),(2110,1261025489527685125),(2111,8296300305348318085153005750108166),(2112,75566350228100609337647266),(2113,262463237744553761984097697801),(2114,139104060407996),(2115,1044961022396891300),(2116,69219305189674169667272909),(2117,14497194163),(2118,1010196854899879905402200621122),(2120,12148162621),(2121,9335178530957926088861),(2122,4612240021110173220910),(2123,7707625167344263710334683779022877),(2124,61146678563865985865969347980081709100),(2126,99143871166988697640960004),(2128,1139547610358988974),(2129,972895727750684808),(2130,1134986279256268809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aec43986351a49 0x21741aa854b08e2 0x10cc32f8e9d1e82 0x22fc41d44338c32) (w 0x2ad41048ad310e6 0x20d440c8a0d0482 0x96c04084331066 0x12e443484f10976)) (q (w 0x21c430c8b6510de 0x1cb2120cddb0a42 0x96e78782410dce 0x96c314824110f9) (w 0x90630c8b6510de 0x1c2a12dc5970a19 0x10b412044338052 0x47e550811e8483))) (q (q (w 0xb7a120c6190481 0x72c0d142df8212 0x14f612088e28a1b 0x39ba2e8c24110c5) (w 0x19746b5466f874a 0x28ec79a88be8da3 0x1fbe30a861e8e0b 0x3aa2140c2811a6d)) (q (w 0x23323ffc65d092e 0xc0c18282c1008e 0xf444bb898b063a 0x242c3d2878d0f02) (w 0x23361b282e5062e 0x14f62e88cf90a79 0x26c66c4824111b5 0xfb61f684531b65)))) (q (q (q (w 0x26c612089b110c5 0x44250ec4d71929 0x26bc31b8fe90b9e 0x337c32e87488b9f) (w 0x10b23a4c68b0d1a 0x3d747144a4d8c2a 0x29342e84aad8cbe 0xc5c52d8cde949b)) (q (w 0xc3c0404ad3815a 0x90452688e495db 0x34546858040949b 0x14fc4dd4041838a) (w 0x1f0403a8e511086 0x50409d8d1d0206 0x18dc2388ecf0a4a 0x26c429e82410c26))) (q (q (w 0x338229ec5d1149a 0x3a6c18e45d18e06 0x26c61ff89928e07 0x14f629e824111dd) (w 0x14f2526c6e71f05 0x15b4447453d9b52 0x218c292853c95eb 0xf240d042418482)) (q (w 0xdec535453d8146 0x29ae0a5853d180e 0x14f40ba808b180d 0x1186007846082eb) (w 0x405a588cec111dd 0x376c3e04b1b91d2 0x13a45338b82963f 0x2c7e6e48b1f14cf))))) (q (q (q (q (w 0x236c47789f711c9 0xce447749f791c6 0x852596c8e911c2 0x376c59ecc910d1a) (w 0x2c7e30a8b1f0012 0x1a624fbcda913ed 0x2c4446d4b1f963e 0x2c7e58f80809623)) (q (w 0x672271c4e30f61 0x16c43ff849d00ae 0x210436880a9069e 0x236a054c65d084e) (w 0x182453481a7150e 0xd545da82350ffe 0x1a0c343869d0626 0x1b7427587830742))) (q (q (w 0x2b418b85870da2 0x1974349859b0a02 0x14fc05485891bb6 0x15842b1855f0aa6) (w 0x2a63768d99099a 0x2a40cec01520bd 0x154c3768d99099a 0x27da054cbc90abe)) (q (w 0x2c7c67d80a91bb6 0x9aa054c081172a 0x172430a8aa51f8e 0xd3e7aa837a846b) (w 0x324427580390626 0x197466f86830d12 0xd3a24ec00d0e92 0x3401c84e3195a)))) (q (q (q (w 0x13340ce849d167a 0x156c2b58ddb046a 0x3d5466240398ada 0xe427586850d1a) (w 0x8d4266819d001a 0x2a42b6855b0ad6 0x67201cc081163e 0x123421e40198032)) (q (w 0x2a640a87b5095e 0x238211ac61311c9 0x1ca401c434f9e72 0x105445b448d9e66) (w 0x3bc70189af15b2 0x1e6c3ce907f0cf2 0xdac00083d31b1e 0x3ec18b890b0356))) (q (q (w 0x184c0888ffc893b 0x9444af81f500be 0x18641208b6f0496 0xc445c68e2a8497) (w 0x26a418f82e30cf2 0x133639b8735135e 0x138e4af86130221 0x40fc0fa82090f3a)) (q (w 0x4c402f806504a6 0x242c1258219099a 0x3ec4b18081062e 0x1864056851712a2) (w 0x24941b582410356 0x123428080390a42 0xdac56788908497 0x20cc5c644cd86aa)))))) (q (q (q (q (q (w 0x174c3e787fb06e6 0x104c30986370222 0x3c9441c895f0b86 0x2ad474e81f50412) (w 0x90428b895101f6 0x140430c84cd015a 0xe42908925091a 0x332481f45878102)) (q (w 0xc5c485879d0e6e 0x82427145898356 0xe7c12544e383ea 0x337c556834d0512) (w 0x16242718bab1706 0x11424e8f41074a 0x258c45e85871122 0x90428b895101f6))) (q (q (w 0x186434a84cd015a 0x1484492848d0a02 0x148447180810072 0x186447140458072) (w 0xd3677388308497 0x116022824b1b15 0x11602285210071 0x92e01c851711c1)) (q (w 0x904010839f8972 0x1de441e448d808a 0x12760d381ad036e 0x2b407d88571b75) (w 0x13360228241073e 0x342668b971085 0x123401c8d8b0d22 0x127438f84cd8102)))) (q (q (q (w 0x1fbc4778691001a 0xe4120839f1b16 0xeec040848d008a 0x1e2c0d38c8e893b) (w 0xe843e6831d07d6 0x133468d8aaa863b 0xf941f181a7050e 0x1a3469d8b31063a)) (q (w 0x32c41878bfd05c6 0x362c348849d0706 0x341cf80fb091a 0xe40408241015a) (w 0x13e42b986e0850f 0x90407d8685099e 0x24d45fa431d815a 0x1ee43f8831d158e))) (q (q (w 0x1cd439d873f1346 0x182c05680fb0262 0xc7612080450d2a 0x24b42a388f11c85) (w 0xc5c48585a90b4e 0xce21cfc9a31352 0x265c40c812d04fa 0x1f9c3f587a50e7e)) (q (w 0x2c6a13ec0fb0fe2 0xda43cd83398ede 0x16a455d839f0a8e 0x23941758d4b04fa) (w 0x19446d88e911de 0x324c18e84bb00d2 0x17a434a8d350c16 0xa1c02283171216))))) (q (q (q (q (w 0x28fc056824101f6 0xa1c46d427d8102 0x2aec1fc8976863b 0x1e8c5a183171216) (w 0xfae39f87f10e7a 0x1fb41cf448d91d2 0x23a40328369058e 0x4b4098907d165a)) (q (w 0x324c27884bb091a 0xe7e07d82eb1a96 0x2b42ee85e9063a 0x23bc04080450482) (w 0xce218ec0810bba 0x674596846306d2 0x308406581e31642 0x23a447780651a96))) (q (q (w 0x4b4098907d11b6 0x177418e879b0e6a 0x17a413e86911926 0xa1c04083171216) (w 0x13c405680fb02b2 0x67602280390482 0x15d42a0869f1365 0x10544d38afc84fb)) (q (w 0x6e446d431d8aee 0xa1c1208045033a 0xce60108240833b 0x92c0cec19d008a) (w 0x123632f8e9c8497 0x1f9a24ec24b0102 0x12ec30985a70222 0x1b944ae89530ae6)))) (q (q (q (w 0x38f41aa83911f92 0x2c9c187826903ea 0x1a0c3458e9d1756 0x9040dc849d1a46) (w 0x2040ce80450072 0x248a24ec24b0c32 0xa1c01c849d0a2e 0x1234699419d833a)) (q (w 0x6741258081008a 0x2041e48e9c833b 0x1fd4140424b833a 0x18dc6a582eb07a6) (w 0x23bc56f821b073e 0x9bc649806511d2 0x242c2f481b911ca 0x236c07d8235062e))) (q (q (w 0x170c28b85dd11c2 0xe40408d331a46 0x92c0ce83a1008a 0x86e05682870482) (w 0xf0459080970031 0xadc1bd865d001a 0x8d60068081033a 0x3b7c24f421b8436)) (q (w 0xf041c68097164e 0x25dc55d40978372 0xe7c1758adf0fca 0x236c47488ef0002) (w 0x177447080fb012e 0x86c34882350a2e 0x20448585e9001a 0x6741d080450072))))))) (q (q (q (q (q (q (w 0xc5c14382410496 0x542304001815a 0xc5c48584f2802b 0x1cf43d188e911b6) (w 0x3b1c098873f0fe2 0x242c2f489a90572 0x3ec0228b39062e 0x220c14380ad0482)) (q (w 0x3b1a04bc75d0002 0x1cd4544813101be 0xc5c4858b07012e 0x90407d80451672) (w 0x23a414388db015a 0x33fa04bc0011106 0x3e0a0cec5750a86 0x2c447e386e71fce))) (q (q (w 0x10dc43c8b1b11ca 0x271c6a78573086a 0x1d4481a867d0cfe 0x19437e8b4d208a) (w 0x2a24098907d01be 0x1e3439f89971346 0x1fc43f387e50f4a 0x324c0ce8097201e)) (q (w 0x3ec46d88a11106 0x2b418b890b0bd2 0x90414380011672 0xe428b88e1008a) (w 0x1cd40ad812c812f 0xf34040415b8f36 0x11c44a9421b8c32 0x8d64ae888f1246)))) (q (q (q (w 0x294c010821b0a2e 0xe412080970c32 0x60008287008a 0x6201cc3370485) (w 0x1b9c46386cb0a6e 0x12e447040458d46 0x417e80b3012f 0x405a10dc2410246)) (q (w 0x292c39e879d169a 0x3cc07b83050efe 0x3fec4478fff06c6 0x2b417283171216) (w 0x14844a881b912ae 0xbf4059821b1246 0x3e4412081230002 0x417e80b31172))) (q (q (w 0x2ce37382410246 0x86e2ae856f0031 0x1a45b08b231855 0x2ce28b80b28487) (w 0x62121c0e90485 0x36a2125c5590ad2 0x376c47740b38166 0x1d141a08a7084df)) (q (w 0x3cc07b801f000e 0x4cc0968a3d02c6 0x152c3bf873d145e 0xc5c48589d706de) (w 0x407380ad05ca 0x325a003c241035a 0x13ac2a9855f04d6 0x13542c08c9f0503))))) (q (q (q (q (w 0x365430c88e0850f 0x14fc4df42b7850e 0x184c35d8b0507fe 0x1df43fd836f0c6e) (w 0x14044eb8781106e 0x2b400082e50166 0x120c12d439f8482 0x22f4059839f12be)) (q (w 0x254215bc2b712a2 0xade15b85210a2e 0xadc059800712b9 0x21ac06a88b2873f) (w 0x366471486d51b5a 0x2cc2e484831a66 0x9ba06ac4d50a2e 0xe7c05980070a2e))) (q (q (w 0x24ec0a84007856e 0x32420a8c4d50a2e 0x544137c4d50a2e 0x2cc44e80d5056f) (w 0x145c5ca82b681ab 0x20dc2e842b79112 0xc0c3be87810ff6 0x54412d439f86ca)) (q (w 0xf3629f8c9e84b7 0x10d61208a130001 0x3428b825b1125 0xadc82d80d5086a) (w 0x54444140d5800e 0x54628b8ddb04de 0x54428b86ef1b31 0xa1a06ac00701aa)))) (q (q (q (w 0x145c12d41518a36 0x3540a888bd1122 0x5461a780d5800e 0xb2c42681bf1eb1) (w 0x407c2b586351412 0x223c17e8b2118ea 0xd940dc83cb000e 0x12ec2e486151f8e)) (q (w 0x2cc4ae8d330caa 0x5444a882410002 0x36cc63a425b81aa 0xeec52d8b750012) (w 0xc5c7e386ef0972 0x172400082fd015a 0x5444a88d330c2a 0x96e06a825b1246))) (q (q (w 0x9be35a89f91aa5 0x1c6c39a804b14dd 0xa1e07b80650262 0x169c58b849507f1) (w 0x1e6c49181ef0cd6 0x12e44d78819141a 0x1e243c589a90f0e 0x242c18f88e10f0a)) (q (w 0x2b400082e5062e 0x18dc30984bb12ae 0x2cc4ae815112a2 0x354120825b12a6) (w 0x19cc150876a856f 0x206416489590cd6 0x1e143c48a4b135e 0xb243c8434f8c6e)))))) (q (q (q (q (q (w 0x1e044d78d530bf2 0x1fc43f381250f4a 0x125424985a7153a 0x184c25d82a70cb6) (w 0xc5c4858c01101a 0x248a153c63703e2 0x207c3d285f9012e 0xd3c4c582a70cd6)) (q (w 0x17a415b80f30e16 0x7c44ab83171216 0xa1c059895d0c6e 0x12ec12d89530c26) (w 0xb9406a815112a2 0x25e05682410002 0x238446684b91245 0x25c4ab80ad0546))) (q (q (w 0x20544d78959103e 0x412d89530c6e 0x317c05980d512ba 0x1e044d782c912b2) (w 0x255c2f4881f102a 0xa1c059895d0c6e 0x12ec12d89530c26 0xb9406a815112a2)) (q (w 0x25c05682410002 0x35b40708276854f 0xa1c18b890b18be 0x354a13bc2e50c26) (w 0x242c13b835d196a 0xb943098287062e 0x25643218c5e84ef 0x1df43c087fb106e)))) (q (q (q (w 0x184c143863704ee 0xa9c33982a505ca 0x12ec4ab85e9012e 0x257431b81f10c26) (w 0x2b412d89530166 0x9040a889510002 0x1bbc697409781aa 0x6dc491884d03e3)) (q (w 0x223c45c80970372 0x9040a88951000e 0x3b1c098400781aa 0x90c4238aa2812f) (w 0x35607d8d4b05ca 0x1c120802111d1 0x2b1c4c987e682a3 0x96e30985470802))) (q (q (w 0x2b42f4815101a9 0x12ec30980070002 0x3aaa06ac24104b6 0xd541b2892b0df2) (w 0x33ac6b641518002 0x3843c6873f063e 0x54461e826f106e 0x18ac12c896311d2)) (q (w 0xb9418b890b0bd2 0x405680fb0166 0x3fa212cc241000e 0x40d43c2834f0872) (w 0x19422b870b0eb6 0xc5c4858131025a 0xb9412186130c6e 0x9de34f8e9884b7))))) (q (q (q (q (w 0x3fa45c684010cee 0x242c39b8735135e 0xa9e3098637062e 0xa9c09680e104b5) (w 0xa8c62f425b81f6 0x4b439a89a9063e 0xb9400280e1135a 0x3744257811e800b)) (q (w 0x106c762828706e6 0xfc415189191ada 0x26a44d18e49063e 0x1cdc39a8997135e) (w 0x18dc07d83171216 0x47e17282430c26 0x1e141a789971725 0x115c385875b206a))) (q (q (w 0x4c4096806505fe 0xdb41ae8005023e 0x90c06a825904b6 0xc5c48585e90c26) (w 0x90400380fb05ca 0x18dc000800d015a 0x47e2908b9481ab 0xbec5b784a107d9)) (q (w 0x2cc004821304c6 0x296c008800105fa 0x172400384f10c2a 0x1a109c0ad062e) (w 0x151c4da425b8672 0x2834098812d158e 0x86418f878b0e7a 0x23944748d330426)))) (q (q (q (w 0xc5c4858d4b04b6 0x2b407d800105ca 0xa1e120800701aa 0x1c9a153c6db11c9) (w 0x292c6a9803906da 0x1d6c22b812d0e6e 0xf4524903517ca 0x8641518f010c06)) (q (w 0x242c2f48e49063e 0x13c400082e5062e 0x2b4120800701f6 0x249201cc5c90c32) (w 0xd9425c82b7823e 0x104c1b98aa109c2 0x26bc52582e516de 0x4c403287d50f0a))) (q (q (w 0x1e2c39e83171216 0x35414382a70072 0x2b407d8001001a 0x2222164c241000e) (w 0x148415784e90ac6 0x94c21083e0855f 0x213c49282db03ae 0xd941aa86191122)) (q (w 0x136400d42fb8002 0xd9417d8c0b055e 0x2302157c00d0002 0x26dc0b4827303ea) (w 0x384164822f055e 0x4b402f806b00ca 0x292c39e89d70262 0x242c01c87850f16)))))))) (q (q (q (q (q (q (q (w 0x3ec05982e5062e 0x904003800d015a 0x35414382a70c32 0x9ba01cc5c90002) (w 0x258c12c815101d2 0x405686250c56 0x3ce44af41518482 0xa9c0a8803904b3)) (q (w 0xe606a800d050e 0x3560738fa313ad 0x40ec02b83ad018d 0x210c1098a49013e) (w 0x2b4c7e3888311b6 0x172430a8d330042 0x166c0d3800d09e2 0x6dc0dc8007035a))) (q (q (w 0x23920a8c2410072 0x90400381510042 0x54412c88e482a3 0x12e43948d988427) (w 0x15ac55842598dde 0x407c00c85c70c92 0x3f1c08f88911642 0x185412c82b70356)) (q (w 0xbf40a882130b92 0xe40d380b30002 0x9dc3bb411f8482 0x242c3e28d5304de) (w 0x1dc01d4151862e 0x30dc0a587f30816 0x15ac0468ab102ee 0x2c8466f865d0032)))) (q (q (q (w 0x6d444881f5109e 0xbf41e581ab073e 0x2cc056800105ca 0x18dc1208039034e) (w 0x2492109c11f0c26 0x96c6d182130972 0x20942cf80d08427 0x23a46d188e30976)) (q (w 0x1c12080010426 0x47c30986370072 0x15cc2a382608427 0x9f446d8d5901a2) (w 0x242c25d81b9036e 0x405680fb062e 0x18dc12080070072 0x23a41098683023e))) (q (q (w 0xdbc13740d18db2 0x98625c80d084b3 0x3f6441b862d03c5 0x2b429f856b1d76) (w 0x2c8400380010482 0x1945e98b7c83c7 0xe8c1d28c5f0836 0x7dc07d8e49063e)) (q (w 0xb943098637073e 0x1e145598fe884ef 0x6ac44881e304ee 0x258c130892506ca) (w 0x170c068825b1b46 0x2b42f482130d12 0xe400080070482 0x34608f86130c6e))))) (q (q (q (q (w 0x6ac471833b1105 0x186401c82410372 0x3483441e381a2 0x18640f188db0df2) (w 0x1a741ef421381a2 0x220c073836f04de 0x412080ad0426 0x78c46d811f0c6e)) (q (w 0x962000c0d10c32 0x7c442140ad81ce 0x238c0d681b71106 0x18640f188db0002) (w 0x90401c800d01a2 0x1c01088ee8003 0x2cc00085010482 0x1e76d8cba8003))) (q (q (w 0x1bb437081ed0dc5 0x39c2010c5830a36 0xe6336867308ce 0x2ce2e2860d1919) (w 0xb1c31d81f71711 0x47e6ca88e281a3 0xcb20f1c3a30c41 0xefc03e80850a1e)) (q (w 0x286c59381191a52 0xbbc00088a10fee 0xcc41e1823680fb 0x34a43e082f7065e) (w 0x1f60df807c83db 0x218a0f8c6e711dd 0x2cc47c94213821a 0xe0c04042379086)))) (q (q (q (w 0x8e602b82388483 0x3baa12cc26b09cd 0x96e28d8001196e 0x986000857d11e9) (w 0x19541258fdf1f31 0x350436f8f9b0ae6 0x187c441887f035a 0x1bbc45086a31a62)) (q (w 0x149443180011f72 0x238c25d851711c2 0x18f4815426f96da 0x196416642778c6e) (w 0x9dc143c66b0ce6 0x3b1c37e87730f52 0x2a5c40c837118fe 0x1a403289af1346))) (q (q (w 0x1f943f487eb00d6 0x6b42d483250fce 0xa9e20c84bb0a96 0x228454b8d2f046d) (w 0xa9c44184190dde 0x145c470826f11de 0x238c7dc852510c6 0xf2c00088e716da)) (q (w 0x34bc421423791ba 0x220c37788a115ce 0x218c28b88e1054e 0x23741e588e70a4a) (w 0x238c13788ef0fd2 0x47dc823716da 0x8dc2b98d3e846f 0x9bc47782a71106)))))) (q (q (q (q (q (w 0x145c7dc886311c2 0xf2c45088dd0a4a 0x2db4471800111ce 0x399a11bccfb0dde) (w 0x9be22c84db0b1e 0x164c4d084a1153d 0x12c42bb85a0854f 0x1a143548c72855f)) (q (w 0x165c08a86fe856f 0x39ca164c1c10776 0x10ec09642cd9896 0x166474542fb9282) (w 0xe0e2cc8ff08673 0x1b941e1c68509d5 0x4ba118c2310066 0x1f021f6c06901d2))) (q (q (w 0x263a210cb2b16d2 0x31847bf840b1e76 0x10d60df8d91010a 0x95607d82551abd) (w 0x23b2230c00111d9 0x36f446944838a42 0x41f454b8c5b184a 0x238c0dc83eb07f2)) (q (w 0x19ec2688c550906 0x372c20f84fd0cfe 0x239c7dc8c7f0832 0x3ec47488dd08c2) (w 0x29644d189a911c2 0x2aea1f5c3a50746 0x1f944098673058e 0x13c447483eb0976)))) (q (q (q (w 0x3ec6a58f471caa 0xe941d188e30372 0x133c47b43eb91ba 0x1f4454b84fb087a) (w 0x237420c84bb07f2 0x3ec7a38d4b11d2 0xfae47183eb0372 0x23921fcc41918a5)) (q (w 0x29cc04044618812 0x145c26a847c8907 0x8dc57f88da891b 0x3ec50d88d88927) (w 0x35fc2f6449d81e2 0x1fc43f2873f1346 0x12746a588e90926 0x4473808108c6))) (q (q (w 0x238411b88db0372 0x127e0008cf48927 0x405c5da8a4711b1 0xf4c1d086e50cc6) (w 0x44748b111152 0x236225cc23711b6 0x6fc03e817f0aaa 0x184438d8b31011a)) (q (w 0x447388e90976 0x8dc46d81b90246 0x1dbc22784b90ad6 0x352c47488dd0aee) (w 0x8dc46d81b9093a 0x118c2498573093e 0x1234470808111de 0xf5c0208e7e80fb))))) (q (q (q (q (w 0x13bc2b588830366 0x2c9c84886991a36 0x218c292908b0622 0x20411b88db00fa) (w 0x1dec2b985a480fb 0xe6c02086631086 0x14fc2b58883176a 0x2c9c34c8d1b09de)) (q (w 0x1494845830f0622 0x113c11b800110c6 0x1f43d18a0d0102 0x124e63f8fbe861f) (w 0x12746a581311926 0x268c5a1830f0372 0x20403e879b0f3e 0x236c47788e911ba))) (q (q (w 0x12344708463046e 0x239203ec00111ce 0x1674204871b0c1e 0x133c35b8ec709da) (w 0x372c27e8373160e 0x118c47488dd1926 0x179a187cc7f0832 0x1104472860b0812)) (q (w 0xb40fc8a4b0f72 0x2d847d787370e76 0x2c1c4a08ec701d2 0x118c47488dd089a) (w 0x183c230449f86ca 0x12b426783f309da 0xd94187849f1312 0x15ac11b88db0372)))) (q (q (q (w 0x44738c7f0832 0xfce2a08b84861f 0x2c1c4a08ec716c1 0x15dc46b4461889a) (w 0x2c1c2308096895b 0x20d439f8a0d095a 0x237463f830f106e 0x10641f9846311d2)) (q (w 0x239c11b88db0372 0x26d4098430f8002 0x3d424f4461825a 0x26bc3f284ad08c2) (w 0x1f5c3e789a30e7e 0x237420c83f3061e 0x4473846311d2 0xc3e11b88db0372))) (q (q (w 0x3d4721801f15d5 0x4cc5928a3d01f2 0x1cdc3f38a2f025a 0x152c07387c302ce) (w 0xb9c14f8efa803f 0x150458b83d70cfe 0x268c3d18305178a 0x1cd439e8a4b0f86)) (q (w 0x11860dc83650e6e 0x6e400f830f1105 0xd9423188e911ba 0xec2187c23711b6) (w 0xa7c2ba857704f2 0xf5c6548a3d02c6 0x1e743f38a2f07a6 0xd942a587c302ce))))))) (q (q (q (q (q (q (w 0x23641728f8684f3 0x282c7218aeb17d6 0x447388e911ba 0x1a7c2ba8a008763) (w 0x38c07583b11e86 0x447388e90a96 0x3cf21d8c23711b6 0x106447285c50c1e)) (q (w 0x15ac27783ff0812 0x133c1d8849f9106 0x239c231908b08fa 0xc3c43185250002) (w 0xec413c849e8763 0x8dc46d88e911ba 0x149400088e708c6 0x9e6470830f10c6))) (q (q (w 0x11f46e48cf100dd 0x220c421856b04ba 0x9e40d381b30376 0x1f418788630a4a) (w 0x8dc46d88ef1142 0x12344708453089e 0x16a4234816480fb 0x1f0c0b387e7145e)) (q (w 0x7e0dc854b003e 0x1cdc23085470f85 0x2b2425d8b1884f3 0x8dc46d80011f72) (w 0x3abc26a89a10826 0xffc64f853f04de 0x403e85171956 0x9bc757889f0426)))) (q (q (q (w 0x84e28b807d0002 0x202187c7b10d31 0x341c50542f385e6 0xd54292830e8763) (w 0x133c24e83b110c6 0x239c20c8a0b0fc2 0x502187c0810002 0x218c2928d1d11f6)) (q (w 0x236c45081a70372 0x852234c081046e 0x13bc34686990bb6 0x14943868a6709d2) (w 0x118409942158102 0x17142fb448d8372 0x9d451981fd0d42 0x1d6407682e90606))) (q (q (w 0x236213ac44d0e62 0xa43e08169009e 0x23a446e8275003a 0x236c1b2800111ce) (w 0xc12027c863046e 0xf5c14f8bc51f6e 0x1504566427587a6 0x1f47d942e98d3e)) (q (w 0x17cc21d804e8607 0x29641e983d704ea 0x1ed43d987a50f02 0x1a341ff843d0f7a) (w 0x236c27484ef1b92 0x10642a5853f046e 0x1134583800111ce 0x23a42a388dd0a82))))) (q (q (q (q (w 0x123403482fa809f 0x1494431843b08c2 0x239c7dc84bb009e 0x2c1c11b88db0002) (w 0x151c46e8541089a 0x2c84757848b11d2 0x13e470854b1106 0x22c35e8d290471)) (q (w 0xe0c05f80c7010a 0xf4c1eb83a1057a 0x3b1c63f87d70f4a 0x239c45088dd00be) (w 0x29411b88db0002 0xbee7dc871a8473 0x447384190472 0x106459882fa8473))) (q (q (w 0x84c470800111ce 0xbec0df823885f7 0x2c8475787390b3a 0x218c24e8c93160e) (w 0x23740278081042a 0x1f400088e711d2 0x150429f821311c2 0x23bc2a588830a8e)) (q (w 0x16745aa82fa809f 0x28cc14d8739180e 0x854431849d1926 0xd941b4835b0102) (w 0x23a446e804f06aa 0x236c00088e71142 0x14fc10988e1046e 0x152c44185470a82)))) (q (q (q (w 0xdc34d404f91de 0x1f042108eaf1ca2 0xad452084ef143a 0x210c43182fd0a4a) (w 0x69c0dd81b908d2 0x14fc2a58883009e 0xc0c03e823711b6 0x342c678404f91de)) (q (w 0x210c0d385250276 0x236c0dc88630376 0x2c847574215846e 0x7b45db88e48473) (w 0x239c1778bcd14e6 0xd941d841ed8002 0x8dc46d830f0832 0x33c217dc00111ce))) (q (q (w 0x2040a0813b2002 0x3134320872e861f 0x26bc3e187bf1d76 0x1fc43f387a50f1a) (w 0x48c47484b30b52 0x236c1b28be711b2 0x3b3c292830f046e 0x24844698e9a8763)) (q (w 0xec42ba8e430ede 0x236c47488dd05f6 0x236424588e1046e 0x3b3c292830f17ce) (w 0x234c66942fb82b2 0xe9407480e11356 0xb9453682eb1f52 0x239c47488dd01f6)))))) (q (q (q (q (q (w 0x8dc46d83650002 0x1f411c82fb10c6 0x23bc027821311c2 0x12ec77c430f842a) (w 0x23741878fb90832 0x8dc46d800111ce 0x1f411c82fb10c6 0x2384477804f042a)) (q (w 0x3c1c0f6430f8426 0xbb20f6c8a105de 0x353c1f58ba30bd6 0x954098907d0d66) (w 0x1cfc4d789a31abe 0x1fc43f387e50f1a 0x7b446c82eb1576 0x236c47488dd11a6))) (q (q (w 0x4473859b046e 0x122c040849d02b2 0x8e417d8863061e 0x23bc027821500fa) (w 0x2a9a03ec21311c2 0x239c4d786b70cee 0x1f9c65441ed8002 0x2c4447088db03da)) (q (w 0x1f4441804f046e 0x3cfa0f6c8ef0426 0xc7c3b380eb01c6 0xb941d18d5301e2) (w 0x251c15b88d91ece 0x220c469859b0a4a 0xe843c2800111ce 0x20dc3c083d3053e)))) (q (q (q (w 0x7b42bb85750686 0x23840e288dd11d2 0x2c443ce83d71cfe 0xc0c027821500fa) (w 0x8dc46d88ef0426 0x7e073801e8473 0x18f40fe87551c85 0x1efc75d80eb0c6e)) (q (w 0x218c11c89af0f86 0x237446981ed003e 0x220c47088db11d2 0x85403e82371622) (w 0x7e4778213009e 0x210c73f84c11585 0x8dc46d85250082 0x1fc433486ba83db))) (q (q (w 0x4b439b873f135e 0x19948204239968e 0xf5c35d863d0cce 0x1f9c3f287a5135e) (w 0x39406f8ac70fe2 0x218c24e8d4b0472 0x2c4400f808103da 0x13c10a807d1106)) (q (w 0x23bc474821311c2 0x8dc46d800111ce 0x6ac0738bc4803f 0x1f65108080809f) (w 0x2020f6c38d0101 0x804040420d841a 0x85618880808403 0x20211cc9910101))))) (q (q (q (q (w 0xc5404042558626 0x81e1038080856f 0xe72176c2ef0101 0xbf41ca42ef85fa) (w 0xbc6178808085f7 0x202104c2090101 0xbf41cc420f841e 0xc3e17e83968607)) (q (w 0x202188c3910101 0x2be40404313871e 0xd0e50d8080862b 0x3621bdc37b0101) (w 0xdf404040d985fa 0xe365de808086fb 0x2f621c7cbab0101 0x303c040439185fa))) (q (q (w 0xe5e6248080872b 0x2021ccccc50101 0x24e4040439d972e 0xfae6cd80808763) (w 0x20211fc23f0101 0xbf47204421916a 0x10f660380808877 0x202230ced90101)) (q (w 0x177404044699e5e 0x127e66c8080893b 0x202259c2fd1d6d 0xbf481b44b99fa6) (w 0x136e7528080899b 0x202271d04b0101 0x330c04044fba122 0x14de17e86288a1f)))) (q (q (q (w 0x2022a9c2fd1561 0x27bc04045558f62 0x157651a80808ab3 0x2022b7c2fd205d) (w 0xbf483842118422 0x161e17e8f588afb 0x2021a8c3510101 0x2e0c040458f995a)) (q (w 0x16c649e80808b4b 0x2022e1d0010101 0xc3404045d18e5a 0xbf617e87da861b) (w 0x2021c2c3850101 0x5d404045d394d6 0x176e533808082eb 0x2022eec8b10101))) (q (q (w 0x44c3e540818252 0x1ac46441298232 0x156c2b580188bcf 0x17ae0528a7a8ab7) (w 0x17b637288a50dc5 0x39122fbc0e71405 0xbc434745f98caa 0x2dc421e46158d56)) (q (w 0x52c228461986f6 0x68c0cf8829013e 0xf1c77f8ed10706 0xe3c2f14451801a) (w 0x99e29182668c43 0xdea312c35b12d1 0xf520bac1750a7a 0x328204ec0b5013a))))))))) (q (q (q (q (q (q (q (q (w 0x40fa05ac36d03ee 0x1cfc098806517c2 0x6cc56487f10f4a 0xb0462f462981f6) (w 0x30641ac83670836 0x359419080ef07aa 0x17b2190c9a30366 0x343c74843598cba)) (q (w 0x25e43088e5b08da 0x409419083a106b2 0x12ec1e5894912fa 0x324c0ce8a591346) (w 0x85c2cc89670366 0x1fc43c687a50fca 0x1fac40c87e9152e 0x252431484bb0b52))) (q (q (w 0x259c29f81b312fa 0x11b606f89c28643 0x35e52589af01ad 0x38da316c15112b5) (w 0x310c672842f0bfe 0x115428a87110a16 0x28cc245862d09aa 0x1b9447682c70f2a)) (q (w 0x2dac14f82bd0742 0x39c06b879d07a6 0x1a7c315869d0356 0x162c4a4854d0d42) (w 0x20dc35d854b12ce 0xd8c33c89d70f02 0xd7c01687988bff 0x18dc4d78bf31326)))) (q (q (q (w 0x18b6000892e86bf 0x98c42c8c111869 0xb941b18d8e84c7 0xd8c57a895c8c77) (w 0x36a44ae464186ca 0x19a667c895a8ccf 0x213233cc1c50281 0xffc020867f9e12)) (q (w 0x254c0008955077a 0x1a341d889d2877b 0x186c208813d077a 0x48c66b842d0842) (w 0x381418f43b192b6 0x1e140d380f107ae 0x173c0a0813d0f3a 0x104426c8c90877b))) (q (q (w 0x32840fa83bd00f2 0x10b4305861b12a6 0x44aa812319ae 0xec41b282e512b6) (w 0xef60f18d788763 0xdfa1d8c3b11245 0x1b1c364821b1eaa 0x19e210dc6350d46)) (q (w 0x6ec2b2441180f6 0x104442646798596 0x335c333895a8823 0x10421d8c3b10246) (w 0x1aec4198819117e 0x254c491863706ca 0x2132208c95b19aa 0x152c4478a2714ba))))) (q (q (q (q (w 0x19a44a883650822 0x33544a9860f1246 0x44aa83b1121e 0x335c4ad866712b6) (w 0xff41a144118246 0xec448784110b62 0x1bbc34b895a8687 0xd0e470834312b6)) (q (w 0x1b921d8c2f3149d 0x190449143fd855a 0x221c1b7891c8823 0xdbc2a587c28b63) (w 0x136426b80148c83 0x199e1df86de802b 0x268c52c85fd09ed 0x10762bb8657083a))) (q (q (w 0x292c0b080270615 0x83412a40278e96 0x83c12a420d83da 0x23403a857c841f) (w 0x17f62b58cbe8afb 0x2fe2334cd1f09d9 0x7c635788ed03e2 0x1154010818904b5)) (q (w 0x145c08f85830dda 0x23b40f8821311c6 0x47e70888ec8043 0x47c4718da9003d) (w 0x311c46c41f191da 0x7c429288630c52 0x23a43738f830a7e 0x8dc46d88dd1142)))) (q (q (q (w 0x238c00f802111c2 0x29320f8c8ed023e 0x7c0f888830ada 0x47c47188ed1142) (w 0x7c42b48fb283e3 0x276c3228fb28427 0x187c0f888ed0426 0x238a010c02111c2)) (q (w 0x23b4010801f023e 0x86257866a803f 0x41ca08fc2a51cc9 0x1a1428585b71b42) (w 0x123c4c1897e83e3 0x8de167801e8427 0x7a12dcd2b12b5 0x1bdc00f42cf9eee))) (q (q (w 0x3437b448f91a2 0x47534629803e 0x81c15b46939052 0x1a6e5e3889a8d33) (w 0x25e41f885731859 0x2a5c5a18e6920fa 0x166c3cd879f1346 0x3c6a359c97d01f6)) (q (w 0x1acc4308859039a 0x25c47d38589132e 0x3ec2b08bc712fa 0x341be829b0356) (w 0xc441aa869b20a6 0x2f1c497469b94c6 0x1a6e314869b0d67 0x256a35ec0f31699)))))) (q (q (q (q (q (w 0xfea34dc69b178e 0x35a42ed8dc913be 0x48c17085610a46 0x266a170c6290d36) (w 0x37fc467469b81f6 0x3c6a36cc8d10ac2 0x418c44d85610386 0x14dc43d897901f6)) (q (w 0x1b665e386d90a46 0x1bcc2908bd11ba5 0xb842b086d912b6 0x7c170c6290d66) (w 0x191478c8f828c53 0x22342b086e91bce 0x15d42d346b38dd2 0x1e6c3f284ad09e6))) (q (q (w 0x71431144f38976 0x234429186b28c47 0x1d34530861e8d67 0x3f84520806f1296) (w 0x1be2b688d109d2 0xfec00a84971dc1 0x3d6c78984ed09b2 0x79c05f8085011a)) (q (w 0x28c30f807b05a2 0x79e2b688d11d2a 0x7a24bc2b51295 0x6ec42c86d99b0a) (w 0xff236dc6b312ce 0x64405f8bdb0d0a 0x4d4207808509da 0x1bc0f386db1e26)))) (q (q (q (w 0x21642b68e950146 0x259c0d981bb1136 0x1be46881a70d66 0x3c4c2b68a61003d) (w 0x114c26389dc8323 0x36c0ab84ed08b2 0x169427640db84d2 0xff60e2853c83cf)) (q (w 0x1ce415682a917ad 0x102c0448a91017e 0xff42b985091c46 0x40c078806f01b6) (w 0x1acc4b38f1300ea 0xc840518191038a 0x1acc085891b01e2 0xc8206dc1911136))) (q (q (w 0x5427642a98d66 0x22604380890136 0xe842cc83591ef5 0x133c2d2863b09e6) (w 0x26c01a808909da 0xf2c4be8949010e 0x42c48d8f1301e2 0x3e12044c89b12ce)) (q (w 0x234416e83218ef6 0xc8430f43598796 0x23441ac803b081e 0x211405f84990936) (w 0xc8603a81c5014a 0x21140c6819714bd 0x13b4205800f098e 0x1814331400f838a))))) (q (q (q (q (w 0xb741ac8245047a 0x3b14778423d8796 0x17a44d489a3063e 0xb9431d866309e6) (w 0xdf414682fb0ef6 0x8f406484791676 0x102c01d83cb11a2 0x2524231876f0ebe)) (q (w 0x324c44d819d12fa 0x15cc682423d92ce 0x133c3448015047a 0xc8455f800f0d0a) (w 0x36c15484bb0112 0x1acc4b381911136 0x3c403781c500ea 0x246c27881091e26))) (q (q (w 0x10ec365400f8216 0x187a00ac6a30d9e 0x3054365406f80f6 0x1c44a540758d92) (w 0x256a044c01f00ee 0x7a007c10d001e 0x81400f40db87d6 0x6465a986b6821b)) (q (w 0x7a102c461003d 0xd14187422d845a 0x9160f18750847b 0x16a2154c1b11571) (w 0x7a16ec4c10362 0xf64487407b80f6 0x6479082fa8643 0x2dd412f8269008a)))) (q (q (q (w 0x48508f9b1b0e 0x3e621a2c6e70d46 0xf2c0dc82fb0436 0xc1459185e68437) (w 0xc841a1886f05ca 0x2b94426888f1cf6 0x12ec10d8923068e 0x21bc45c8b7912a2)) (q (w 0x97c4aa86110686 0xacc156865504d2 0x485086a30dbe 0x361c02283550ae6) (w 0xe8410dc6e71f36 0xf242b08e068567 0x1a8c10d86e71172 0x2544208855685f7))) (q (q (w 0xf24703853f05f6 0x21bc45c83cb0436 0xacc37386a30686 0x248c3738ee48567) (w 0xf6c10d42fb8566 0x3acc17d8cbb008a 0x445c82b31246 0x11637386a3003e)) (q (w 0x86e4ed86351f31 0x361c12586550ae6 0x1a8c7cd82b38dbe 0x12ec00089550c22) (w 0x254424e888f035a 0x243c3738a9305c2 0x7c02288b90a1e 0x12e2170c34310de))))))) (q (q (q (q (q (q (w 0x22e402282e10792 0x12fc73e4045803e 0xbee0e28ff085c3 0x7a103c207003d) (w 0x1a6400f425384a6 0x806100801e8643 0x7a1acc073003d 0x8bc00f43d98c36)) (q (w 0x826104801e845f 0x7a039c0730035 0x8a400f42498492 0x252c7898c1c8453) (w 0xff63438aec87d7 0xebc1388bad07c5 0x104666a801e87c7 0x148c21085c300e5))) (q (q (w 0x7a039c01f1c26 0xabc84b44219452 0x8fa157c54b0d76 0x3502039c01f00e6) (w 0x230a11fc6ef14ae 0x41e28f8001020e 0x64222cc94f0d8d 0x42243494191935e)) (q (w 0x6c6aa801e88c3 0x1aea24cc1030212 0x88225cc36f0a96 0x1f9a279c2a51dfa) (w 0x93c00f45098c82 0x104c10c8e60849f 0x143e07d86010c06 0x179e2a581ad156d)))) (q (q (q (w 0x21c2066c0290199 0x213a300cfc31f56 0x21c2301c83b0372 0x7a30dc1b50376) (w 0x187e00d822b8456 0x1a4e44d81ab10f5 0x6234cc2010629 0x7a2c6c58d0b26)) (q (w 0x41bc174424d849a 0x1b1e0008f488d67 0x4a2130c6ed04c1 0x186c3014129823a) (w 0x186e0008e4e8c07 0x4282364c60d13c1 0x18ac2b746cb8002 0x2e005805c8adf))) (q (q (w 0x418202ec0011975 0x189c73744dd89ba 0x1b6e0008c6a8d9f 0x84227dc36509f5) (w 0x9b48404211801a 0x1bce3098a3084db 0x31237bc1bf1101 0xedc05d40c58382)) (q (w 0xede313866e8177 0x17b200bc0170ba5 0xd9406b45d38002 0x9e075802681af) (w 0x208a2f6c6131e79 0x72c399466f8a82 0x51e26081468df3 0x18620bac1bf02e9))))) (q (q (q (q (w 0x72c50844c1837e 0x66e13d819a8c33 0x7a13dc2e5114d 0xb5c00f42d585aa) (w 0x80e101801e85af 0x7a16dc2db003d 0x1e400f42d185a2 0x1de03b801e80f3)) (q (w 0x7a038c071003d 0x89c00f4225844a 0x82e105801e844f 0x7a123c247003d) (w 0x3cc002401f84a2 0x9461b28278800b 0x178a13cc59718f5 0x8b430246fd8412))) (q (q (w 0x242411587c68dff 0xdbc2a582a88e1b 0x1c7e11683328553 0x4e28a84d50025) (w 0x2e449800b10a1 0x12c20c83ed1ad9 0x4bc01183068097 0x1dc064402381d2)) (q (w 0x2812394c08705ae 0x39c7d4472d845a 0xd9443d889b0d26 0x836343820c8e5f) (w 0x1cc61e4865f0ba5 0xf040c781ed1e15 0x3d5421e418f8312 0x25d211cc2390b1e)))) (q (q (q (w 0x24a2399c97d0002 0x1d1600088751b12 0x3e223a4ca79202d 0x1d2e18f898b0092) (w 0x320426a840b09d9 0x8b45d0474d889e 0x1de626a8a248ee7 0x5fc5b3865f16ed)) (q (w 0x113c073889b03b6 0x21ec2af87791612 0x177c32285c70a46 0x10242e485e30412) (w 0x3223c3c5210c16 0x69c02f8f1105b6 0x1dfc39e812d025e 0xc1e17280fb060e))) (q (q (w 0xeac55f80591041 0x1e1c18343ab8dfe 0x2c2422783ab1236 0x21ec2af877912b6) (w 0x19242e390390a46 0x19142f1820903ea 0x102430585c90bbe 0xbf439747878a42)) (q (w 0x26143c4c87b01f6 0x2afc00890088f23 0x1e4448d87998dfe 0x82c10487870c5a) (w 0x178c32285c70c92 0x182c22785c90bbe 0x157c204877912b6 0x14847d885210a46)))))) (q (q (q (q (q (w 0x21647888a8e8bbf 0x157c23d81ce8c5b 0x1e4623c81ce8f0f 0x359c32a80f10da5) (w 0x12242d985ad1ae6 0x166c4f283af0f22 0xf2c4bc841911a2 0x16cc2d68cba8f63)) (q (w 0x1924086848917de 0x113c31687b30f62 0x12222d9c9790832 0x1e1e204855f0f0e) (w 0x1e1c78a847b0b65 0x148c43d85df08a6 0x157c204877912b6 0x11ee2af87910a42))) (q (q (w 0x421a2d9c17b1ebd 0xcfc82440318062 0xf4c07c82c70582 0x31fc096816107ae) (w 0x28bc3ce86931136 0x292c04689a30e7a 0xc2c42c87770efe 0x21ec4a4897d0522)) (q (w 0x218203fc07f0832 0x58642c862d1bba 0x1fc073889b011a 0x21ec0fa820906ca) (w 0x2a442f2407f8832 0x25e429185df00fe 0x10243bc892f12b6 0x14844c2847b0abe)))) (q (q (q (w 0x1e94392809c80ff 0xb2c38d87bd01e2 0x2164788862d036a 0x12ac2da85ad1e2a) (w 0x12246cb807e813b 0x106423d892f013a 0x256c291887b12f2 0x177c2af84090ef2)) (q (w 0x81203fc4530a42 0xcdc19e839b13ae 0xb04734891b0f2a 0x2a5c5b583d3058e) (w 0x20ac41887a50f02 0x226c1b5897d106e 0x246a19ec985125e 0xe8c4ac839b040a))) (q (q (w 0x12264c2892f066e 0x1e9c33587b72055 0x28cc3b58e71095e 0xf4c16382c10912) (w 0x25244be85cd16d6 0x2614497889b06d6 0x8632b80208913 0x3b1c09980e52139)) (q (w 0x31fc0108b070f1e 0x268c54b8b431032 0x12243cd879f0f42 0x10644a4897d0b9a) (w 0xcf435d85451136 0x2614497889b06d6 0x338410481e6867b 0x3c423944898d3e))))) (q (q (q (q (w 0x18b42d6c91b0ae6 0x2a5c6a789871b96 0x122441588311346 0x148c43d88d109a2) (w 0x14843bc895b0832 0x4cc81e909c8913 0x84583878f1d8e 0x268c54b881918fe)) (q (w 0x20ac41888330e7e 0x40aa2dac419106e 0x1c3c58387af095e 0x1c9603480651d8e) (w 0x1e1e35d835502fd 0x1c9422184af0a76 0x25f42cd862d03b2 0x1e1a3c8c1591292))) (q (q (w 0x8442c853b03b2 0x25244be859b05c2 0x31fc3c8478782b2 0x204c40b89a3152e) (w 0x12242da87878f0e 0x25f42e6859b067a 0x1064291887b1292 0x2614497877912b6)) (q (w 0x10643c3433d8a42 0x314c2b984728913 0x4bc07880fb1236 0x1d7c3c7909d0056) (w 0x84220876f160e 0x2a5c40c8c7f0e4a 0x20c4419873f1346 0x25f424488371056)))) (q (q (q (w 0x122620c894911a2 0x353c4c385ad1b95 0x33022d6c41911a2 0x338404085b585a2) (w 0x13442d687cf135e 0x6d442c84890d3e 0x261419e81a70d26 0x18d432285c70c92)) (q (w 0x114c231809d00fe 0x21ec46885df0b9a 0x256c4bc84190a46 0x10243bc8521125e) (w 0x1e6203fc47b0abe 0x2061fb85c9089e 0x2764c283cb0f11 0x82c04e80811235))) (q (q (w 0x178c32285c70c92 0x113c1fb901f0dfa 0x157c3bc85c912b6 0x1484291807f08a6) (w 0x3c4463140818812 0x76c0bf85b306aa 0x13b444d84d907f6 0xeac48d830701ce)) (q (w 0x171c32481f50416 0x40e437e85e30c8a 0x20449783f7203e 0x1de44ad88d1089e) (w 0x148c43d855f0812 0x1fc2e484530a42 0x104c2038b808103 0x8bc38786050f5e)))))))) (q (q (q (q (q (q (w 0x133c26c83fb007a 0x49c07480e109da 0x24bc1b28150813b 0x23444be809d060e) (w 0x3d9204ec94912b6 0x14402a892f0182 0x246c37f83ab157e 0x7d41058985013a)) (q (w 0x18d432285c70c92 0x407c81c86fd0bc6 0x1734231844f07ee 0x172422988d10812) (w 0x21ec03f8081034e 0x157c20487790b36 0x1562ef85210a46 0x1fe2e483f70bc1))) (q (q (w 0xc1404ec02903f9 0x1c9c1ae82e71132 0x80c12440c18ea6 0xc1e1b0896e82a3) (w 0x1914405810d1905 0xeae2cb886a867b 0x17146388c8d1249 0x2314207895f0c1e)) (q (w 0x14fc5b183ff022a 0x22f42cb8da5193e 0xeac26a800112c2 0x213c0b8853c87f7) (w 0x3c2412a843d0692 0x27543728687041a 0x22f42e68c91031e 0xffc35783ab12c2)))) (q (q (q (w 0x2684250859316c6 0xfec274856b1c5e 0xf2c000826f09aa 0x8361ec8b64831f) (w 0x63e4b3818f12be 0x259c0c78c711249 0x1dbc73a827a831f 0x1aec34f863d160e)) (q (w 0x155213dc3650d6e 0xd261aa84fb0d1a 0xeae2b5840909dd 0x173c427881505c1) (w 0x4f2020c6370082 0x2d0459943fb80f2 0x43c1158be288f7 0x17241058b0a821f))) (q (q (w 0x103c5b1448987ee 0x14f61b2804089f7 0x10b429e83490081 0x183c6c4892519de) (w 0x10444af800112c2 0xd261ec842c8083 0x8ee129823b049d 0xbd4199822504e1)) (q (w 0x187a29ec8df077e 0x15565038a0505ee 0x52c0a68fa50035 0x157e1e0819f0346) (w 0x1064b385250081 0x6c16a807902a1 0x1a2c34682f7110a 0x5463b9810f045a))))) (q (q (q (q (w 0xdd21d3c727074d 0x97c13486870d16 0x5443b9810f045a 0x177400d410f876a) (w 0x5461ac8079048e 0x442123c22d1d09 0x3f8c276426983ea 0x1b2c2b4840b044a)) (q (w 0xdd637383c71dd2 0xdd61ba8ef70aa9 0x22c2b4c071198d 0x11cc00d859385ae) (w 0x3b1a2d9c1bf11d6 0x80c12645cf98fe 0x187e2178c7a8bbf 0x1f8a324c0510499))) (q (q (w 0xb5413847278a2a 0x1b8c1f386ab0cbe 0x1a1c3b947538dc2 0x1e1e16d83e88ef3) (w 0x12e6bf804b09f9 0x62140c28109d1 0xf7a3c4c6d10dae 0x17823c8c7730d0e)) (q (w 0x6a086c647021a 0x1a623ccc35900f2 0x81403a46998626 0x415a03ac38d0d32) (w 0x8162cb83c7023a 0x1d600686a300e9 0xef21c6cfd10899 0x80423446998052)))) (q (q (q (w 0x370c671850a8f4f 0x142e37086e30d0a 0x1036253840d0031 0x62253cbc51209) (w 0x3d7c063808d0142 0x131426180188143 0x3952262c0a10987 0x4244dc47b19a2e)) (q (w 0x1e9e3d3843c8f83 0xf8416a82370879 0x142a3e2c3bb0382 0x1082285c3bb0b2e) (w 0x108637083e70d56 0x2f02033c0671751 0xb5411b8e1b15ae 0x6a3e3c3e1057a))) (q (q (w 0x15a437c87cb80ee 0xf8430c816f02d6 0x1f120b7c1d705b6 0x240424942418482) (w 0x12ec20e8e5b0886 0x922249c9a30832 0xf044c582d70432 0xe230cc00d0742)) (q (w 0x18dc5c68ebb0d3e 0xe61d18365077a 0x1f16583863d0d75 0xcae1958abd0491) (w 0x3c8a3e8c2db0499 0x11e426347db85b6 0x22c0648a950532 0x1f8e02088708fc3)))))) (q (q (q (w 0x19aa3f0c2d70fc1 0x1a2c37f47ed9782 0x16467346ff8ee6 0x8b41da83330dfe) (w 0x391a02cc7730d16 0xb5c06446ff8cbe 0x37523f7c1bf0116 0x46c74347f3845a)) (q (w 0x46e214822f00e2 0x36f44818655171d 0xb5c0c247f7980a 0x28dc5a88752830b) (w 0x1bc42c583bb07be 0x28c16882ba8fff 0x197c11483c91017 0xf1465c8e44901b))) (q (q (w 0x3e34194481784be 0x205c199832f0dca 0x191c2fc866a8653 0x32fa2fcc6a30c6a) (w 0x19146cb41d183a2 0x7b60f6820e9043 0x268c4c3841d2061 0x16440a78174841f)) (w 0x5d61ae8c40829f 0x357a411c3651519 0x6e41728cd1094e 0x94f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,2150187975286545047489690795712531),(3,1153058958997176519),(5,1026901535856230416),(6,163),(7,9335169478127395151937),(9,1035951623783325830),(10,633901773158698497433935249461),(11,8191075030988949168180),(12,14631420108),(13,9798992004),(15,127555161342088),(16,1657384043480408143),(17,93097618525725993520513029),(19,126032730542822310992363525),(23,7674638256168252850309),(24,8560320695475333308549),(28,2329668603827814026826704706598816860302186531588074151940),(32,15033639008),(33,812187197062890234389511913540),(34,139104932773974),(37,56830176127253199991793500724226367510),(39,96725429056282854917644313),(41,6494006103054195196039),(42,125909182652621),(44,1044962121505841335),(45,126457663250599),(46,1153058960272244942),(48,10330320810210796642311),(51,1477237856945709061),(55,9335079406134445023319),(56,9731907719),(57,12953264180),(58,140754468397108),(59,9731907717),(60,10268778629),(61,10268844169),(62,139103321694260),(63,129757876101284),(64,1031448024290271264),(65,1207024624592855044),(68,136349240926345),(75,119996218070688392208891922),(77,108313439338637),(78,1315106069726666773),(80,539804727765020336780639010951),(84,1873556825593995332),(86,37783433354930146722947097),(89,37782732347150490340433973),(90,563006585048571949),(93,58337644395335181254402189),(94,7637726754722842624142),(96,973113962778582677484191727660),(98,67102504229050576106823822),(102,1365185175439756402694),(104,4058747622507420229677),(106,37780887443024900887068680),(107,15385147566805177770004),(108,100067571884085),(109,15369429044),(119,15237402456538739040278),(128,25994340335139282386731012),(130,972878135564640401),(131,136903627317395),(134,1139538264443338925),(135,8523359638489224462489),(136,15385147564608570490916),(139,118209782145156),(141,127008022601863),(143,911232072313289886909969596463),(148,100615448461398),(162,68627115231416724649671504049622712338),(163,436900845264011281),(167,986377389373268020),(168,128103373414452),(173,1020090702294815356998461366294),(176,74958713946813085698719769),(179,15790975927630359339028),(180,1387141674270367780),(183,67102504287597371262648465),(186,1711436584052023349),(189,66498041319243261519470732),(194,7637731257222756966536),(195,574474002144125907123796541602),(199,8265114240749428252768),(200,15385557450450388598844),(201,67404108418090684514402440),(204,69823436044574058253271172),(205,2211045117290069552543044051877937),(206,3579078225696647258134),(231,123709823779009),(232,8117490733720444018833),(238,1013428673683005576),(241,14352044306644888641580),(242,137453853139055),(243,120959433736244),(244,9445746396616225054880),(245,31435023104301719850483720),(246,1031422182813835316),(247,1711436585126076507),(248,5192918373956085552022920720220375),(249,11363757335096324431892),(253,1315079681447600132),(254,1315106069726666756),(255,1315106070263537668),(256,11611185204),(257,11611185285),(258,17181630647),(259,11074052148),(260,15369281588),(261,15369281669),(262,16711983319),(263,4605272681164947033998886759127466714170146844),(264,8560320698770512724020),(265,13577299091390221377581),(266,11946721332),(267,139104865722574),(269,5132066190358415567564068918788128),(271,3800277004653611393031),(272,1324087980348203017),(273,589386673847065438610858665177499052711982),(274,12282355879),(275,11745419399),(276,15503581351),(277,12282290311),(278,15503646887),(279,15503515783),(280,554664240952773779401588416645),(281,1040455772629557383),(282,76170739314895133405356118),(283,12953460911),(284,7637690725925622161460),(285,8560325178182092259462),(286,9298023809294114586677),(287,9187478453940257046688),(288,106113745002548),(289,3726481021159518445573),(290,10810269444492654731308),(291,127008962560183),(292,96768164659336),(293,16980353230),(294,1044931881714614408),(295,127554490237064),(296,382498151756759435198178190410558245904404),(297,127555161325704),(298,103366039732276),(299,139104194404535),(300,8449599697538260811982),(301,12618689956779578343446),(302,981903479848280197),(304,16711950555),(305,614076596539639133972722679824),(306,7261652340915469336238160289218630),(307,123705931047065),(308,15385327720138739064892),(309,125908712800453),(310,9224407986828687663287),(311,126458535805143),(312,102266259734690),(314,3568538477255042852988783921808678113652244500),(315,99143871261569239900356678),(316,14430027926),(317,34712057827478863932476069913911183876064002015236),(318,4612172460519565484112),(320,123709555359950),(321,126458401448087),(322,126034501461787381667758092),(323,7464679434332534743496792824184848),(327,69219342092158518741434525),(328,3837238055041308459025),(329,8117418667880270241946),(331,130302598029444),(334,8523251542751781896334),(338,1657381842846081063),(339,9445872495206701088975),(340,37782916796570230849773585),(341,138001595465780),(343,7708187196957802591970401326579741),(344,1040455773099253903),(345,42540427933792314681414532177884479520),(346,999920074092650643),(347,12617809972),(348,11438305440071300866067),(351,96717644530288697423372305),(353,114860570999345522087223366),(354,122105418783589787157012497),(356,118210453282963),(358,911217564502343106026879180822),(359,140754200338648),(360,11879702673),(361,31435023104301719850500113),(362,12953460909),(363,11879686289),(365,12953460881),(366,1585320401322614801),(367,10268893316),(368,1657384043480096785),(372,4612122919274396745760),(373,4611978784842451255318),(374,12282388532),(375,9298010295745312423989),(376,12550823988),(377,12013690932),(381,8191286718313780134033),(382,623989789994617159569430904885),(384,11363464595622852853780),(385,1135012671898484789),(387,1441187619047645229),(388,37782732347132897147518996),(390,103365100068916),(391,9298023808194401632309),(392,139100905775156),(393,139100905906228),(394,103366375276596),(397,1585320401322909713),(398,3837359664329499262984),(400,12617556020),(401,1121518365959446678),(402,3837359667077674434568),(404,619039541068640725739920179350),(405,57733181580107307937882248),(412,1126013719048093846),(413,16711950493),(414,5132024103121443125869674379886749),(416,155039394127890),(417,14362550358),(418,9335174023511216209973),(419,9445602264933461147793),(420,16711983257),(422,14057162137485802512482),(423,1000349550337225756706098249781),(424,138548733771828),(428,10268778631),(431,69288544843963920460381197706117611549),(440,1711436584051908637),(441,1540298698364862486),(442,1139547609956278368),(443,1013416031312691357),(444,9445872482560169492625),(445,851275997957562420),(446,1139514621251829812),(447,1139514621251829917),(448,139104932970718),(449,932349587208978577),(450,139103523315764),(454,262470492037476332793661702193),(455,15235055668),(456,1135011021691519029),(458,118208037281844),(459,1139542110049198132),(460,801736402056486964),(462,1153027618351751220),(463,309517654655852330344134361124),(467,3910998008641085620268),(469,125908578574493),(470,58337201673477412225163406),(471,106115691282594),(472,86321730314292),(475,274853519207739438184538759212),(478,262473513872351470606270898180),(479,105015642783906),(480,12819202210),(481,16846094532),(486,16711868509),(492,16712016101),(494,7010555477762455486575),(495,16779059393),(497,77380476696671216616177826),(501,614085361879020636341609308292),(502,1261037034399776773),(503,1010270297069634516180458315824),(504,881516675039932465394288345092),(505,4612122917624860950560),(506,218259904036963),(507,15638257893),(508,124832438029156795909070902),(509,118757524684933),(510,16845865012),(515,1459221259950268420),(518,7933018790483434119318),(520,16711983320),(526,15237479035876695269455),(527,3837386685925652897799),(528,77379443679004188527050912),(530,999917328870793351),(533,569517103203430547493825347719),(534,16712007833),(535,126457663250566),(536,15101255863),(537,14942159957622517809158),(538,968387180119597189),(541,864795044049289269),(542,783720904035377204),(548,192420978090061),(550,15053020595190753755202),(552,614087780911355072957828440196),(554,15101255830),(555,14499438108649850052614),(556,77380587633862830148223186),(557,84931097580054907558871062),(558,6287762397439232959580875475959812),(559,11806479192864682352657),(560,69219305189674169667272806),(562,1459221260285812740),(564,783716505988866100),(566,3468379716619109343251),(568,563005485268607005),(569,67102135271651103778979985),(573,4612149944720518840380),(574,14497235149),(577,6567603896825649266740),(580,15504023685),(582,1393940871747516479141375800033539079272562696),(583,139104865755329),(585,37729248601662889456951356275126534067385367281689),(587,74961592161353975825744004),(588,118757994471575),(590,16979828788),(591,9335097462319832473652),(593,15436669071),(595,1961826289985243666854376298750591100736294928529299243012),(598,1585320400987480096),(601,7084410015748688412725),(604,14020088505352818434077),(608,8117351107838344306740),(609,123709689569425),(610,557138910629564697202163515527),(613,15034097808),(614,9334737104521325355032),(621,1139536060789006388),(622,8486502191234995904659),(623,123708011364494),(624,6247229765882061438279230744109062),(625,1062975421308510260),(633,500913258488159020521642916801048870182921),(637,125908578656389),(639,56826646987983072070371289755791048708),(640,138555176222816),(642,140752925188311),(643,3726679202635417124872),(644,13023964319322235707412),(645,1153047962941317313),(646,8191223667918795579534),(647,6937351679212874817536799099248665),(648,10268844167),(659,16980386007),(665,2924887),(666,139102919516317),(667,1139537709519003701),(669,262472305979671133941301526556),(670,100616857993366),(681,623988277804234894565610455093),(682,12282151044),(683,3579082717203660242969),(684,869295345074716724),(685,14832746653),(686,12617670708),(687,67101729398244386383511684),(690,33249297399054536035139616),(691,77380587539285585618550941),(692,792721505079361671),(695,1711473419906539573),(701,1576312102623821902),(702,41874921398445463645601195134301544501),(703,1153045214363582624),(704,8523409190731657134287),(706,8117414155484079988869),(707,76171071383310058210435125),(708,1029998151617980629241661956118),(710,14967038156),(711,16845668404),(713,779210707002597511),(721,12618644919139875610694),(722,14161313844),(725,292766962805800977),(726,6937198154697960007753085873700889),(728,9297978754047796494389),(729,67102135226612358256402564),(730,936844940499099788),(735,9445746397715736666272),(737,118756450803764),(739,16913375373),(741,15436906723),(743,119998505633616957727252489),(744,138546787024920),(745,8781690633759871205566),(746,7221231096757792477544315527307269),(749,120960775659572),(750,11007057972),(751,8560081978854546145413),(755,37783433305404295186980889),(757,62568405139633267327172741),(758,4612140935872332218436),(760,74962108715263623284949125),(761,13208337187766832455727),(763,26296424243129542303260697),(764,7464553203440997539283958468771920),(766,923341288442667153),(767,614056042955797040141665804313),(768,1008892088639037473),(769,1008889889078911009),(778,124258908332084),(779,8681180827412480528035263201615892),(780,93698798415039980697477173),(781,136904097587406),(783,8486502191234995634310),(784,1044961020786016308),(785,8264934064328472141959),(786,15089999660526313381934),(788,1139536065151549495),(790,12102181084232870838297),(791,32644834507279763107266628),(792,108211479504873220928684119),(793,14497120349),(797,19647332212729982784610326),(800,15385147560757058314260),(801,114861087508177387602190381),(804,8560185563295243337863),(806,138554371768524),(807,138554371768492),(808,130307430383788),(809,138554371571884),(813,1648378493358686254),(817,131407076245678),(819,9445858996500299088034),(820,12102055019727188385871),(823,4612172460519565484064),(828,4058752123908024418321),(831,529881862755798829027230777409),(832,1878068121400131634),(841,1116978479695929377),(843,17181909145),(844,262473513872351470606270898197),(845,28412966809694823700963348),(850,139103120875677),(851,1044962122512392367),(854,1017933926738911415),(857,14020088499305101885472),(862,8215069155850231644273202386100230),(866,28317776302989068642130713966038496449290116964356),(867,141303955112000),(868,1612345298226176079),(869,139104932577454),(871,4095636594410358423596),(872,1153048513301045438),(873,124825649627337670324174870),(875,140752589643966),(876,10268885137),(877,76171551048213166906933438),(889,563005485335814192),(891,990895282651799686),(892,544751954929962656136533475464),(894,1044961022799544372),(895,1044962122311000199),(896,1769950938648330244),(897,1000349247404609903721661693974),(898,563005483120828433),(899,62870636653085369849487502),(900,1751958533056086060),(901,1823994134176776196),(902,7084301905715446415414),(903,1842008532686258180),(904,1013428677844287623),(905,436899745752399889),(906,37781330218940160975093792),(907,18135842874288826065534996),(908,1445714860993806384),(909,31435023104301719850500104),(911,127006345191574),(912,3318029),(913,3481873),(914,446468079780833628190529422256142326841353),(915,1153048513301110991),(916,936843840987472005),(917,3252501),(918,15503646870),(919,614065413200886770986723483670),(920,1040454674124636335),(921,876646),(924,3800466180030907809814),(926,3514649),(927,3547417),(928,137454121574547),(930,136896043286552),(931,3318043),(932,8194355942810861777646657288273940),(933,3456759797294058327420343978062528156147007492),(934,9335169512215879590021),(935,3547421),(937,633895123771421113504536740000),(938,3252517),(940,3350821),(942,3252519),(944,4612122919274396909628),(945,14352044320389790793794),(946,14499618272979467206722),(947,1783483730447679532),(948,307041169708493860410606764060),(949,1819512527466643500),(950,1842030525603495980),(951,14942340130748496445506),(953,127006546518194),(954,15089724909611687182352),(956,138004213014711),(957,15973728443),(960,3547445),(961,128107601871013),(963,1153027620230922385),(964,1153048513301020862),(966,3547447),(967,3252549),(968,127008694083767),(970,3910993502292410744876),(971,131406673617037),(972,10268852361),(978,3547457),(979,95668384538676),(981,3318087),(982,3318111),(984,7261412156064148412021915855044654),(987,3023177),(988,3481929),(989,1616849446199934984),(991,15385147558008749203492),(992,1076444433715691663),(993,15385147558008749203476),(994,8032775075258761363973471954550844),(995,7464476437858938830774312119369825),(996,37782916796576828725100569),(997,80274080735366),(998,105015844151461),(1000,8560158536199786602632),(1002,3514711),(1005,869299194304897169),(1008,554653963496684378539879964808),(1009,15033171992),(1014,111230399776486316978274384),(1015,936843840786145416),(1017,15503646898),(1019,4103821737112815091279312572012225046443040800),(1020,3449189),(1021,3481957),(1022,2924897),(1023,8523409178083716235417),(1024,37783433363963737478234150),(1026,3481959),(1029,1071961176664227985),(1030,15503581329),(1031,123709756547255),(1035,9224371936589111378070),(1036,3481969),(1037,3837377684775390257222),(1040,1139536614907412685),(1041,37783433282878050243330084),(1043,113811198836890),(1044,136354073264332),(1046,1153027620096721041),(1047,548888),(1055,3800484194429417340950),(1061,140754468700333),(1066,1540282755446136839),(1071,13577290084189959757871),(1072,1441187618913198097),(1074,12987070831176628543513),(1078,1585335794820947993),(1090,8338874177855457427618),(1100,1387177408666705956),(1105,1153060607324987597),(1109,1013422626637562001),(1110,37781330218940160975044630),(1111,15906668685),(1117,16846127300),(1119,1657393389127606289),(1125,3568500365629460897857599763771208290642575366),(1129,563000535318634528),(1130,139102650925213),(1141,12282208403),(1145,1261038133911388167),(1147,14497235013),(1148,7464199112992829002551229451452432),(1150,869298643609600052),(1151,139101174472756),(1155,37782658542159796791320601),(1157,1491011),(1158,4612140919377509883912),(1174,1010265462141159845005101645856),(1178,14093623365),(1184,15089828501747556081668),(1185,1589839394113216572),(1186,1135030266232430748),(1189,136349240836228),(1196,1711436585125765173),(1202,3568500365629460897857599763771208290642616326),(1215,1657381843852976176),(1219,1540287703718486098),(1222,76473782579684604398510133),(1226,1657385142991847469),(1227,3416421),(1228,16711950551),(1230,28412966809682178847457288),(1231,108313439240333),(1232,972895731106570438),(1233,3383639),(1234,2810185),(1236,3383607),(1238,18740379584583234373206036),(1239,3416445),(1240,15385471835326814920796),(1244,131401304367238),(1245,3984965147614998175761),(1246,84628386433217747979804692),(1248,26297162157915840696205332),(1250,3579082717201176887313),(1252,16846127320),(1253,106113879220276),(1254,1396149973036736534),(1255,140754468831452),(1256,1761433),(1259,11363757328498918924313),(1260,11363568183911840456729),(1261,139104932954332),(1265,139102986444988),(1266,136350247157824),(1267,3121473),(1268,141303955292224),(1269,32040039506532928642973762),(1270,869279400746729614),(1272,1040449725517127830),(1273,8376892688969767052951997208797193),(1274,123709823844545),(1277,1855536379099480096),(1278,436900845264027665),(1279,17247993920),(1281,26296424243129542303227924),(1282,12282282134),(1283,12282380438),(1284,33249444896445931912036384),(1286,3514721),(1287,67707446749699107198189704),(1290,29319845686888028522807328),(1291,1873533183140954144),(1292,140754468831420),(1295,13135072629580605579300),(1297,272378244514514778272773226518),(1301,16912449632),(1302,3023207),(1303,3514653),(1305,262470492037476332793191841836),(1307,140750441808025),(1308,14765711513),(1309,1441220604597608465),(1313,139102718148765),(1314,37781330218939061262123040),(1316,1044962122310688903),(1317,3416373),(1318,1139547609822363810),(1320,1585335794821341216),(1321,16980582632),(1322,106115154460822),(1324,3383655),(1326,65286606413638293768339473),(1327,9335052421375286984858),(1329,16980385980),(1330,1153045214162190489),(1334,215421214167891416914290016281),(1338,1391681012522254396),(1339,37783433282875301464145940),(1342,11990861078954968186946),(1343,1855518784765788192),(1344,193528878342176),(1345,3121495),(1346,2810167),(1348,84628017399257081986621460),(1349,19647258416744840497987604),(1352,15235514564),(1354,7637744768020833730696),(1355,3449161),(1356,2892105),(1357,31435650392705809076453384),(1358,31435650401713008331194376),(1360,1711436586065240109),(1363,3800466180031243804754),(1364,1612345298226176038),(1367,8486502177489288429718),(1371,37783433305410893599178784),(1372,37782916796576829731733536),(1375,117661570228358),(1376,1026920778988101686),(1377,4612122911576070422557),(1378,19647332235247982129446932),(1379,193520556802080),(1380,1585320401322909721),(1381,7084252354570109820981),(1384,4694451154981720122096879808084199672020934678),(1386,7674638264415596716168),(1387,138000387637410),(1388,37783433354935644885319712),(1389,37783433354935644281241632),(1390,28412966863738020437475350),(1392,1711436586065338413),(1393,3514697),(1394,1153027619291414685),(1396,140750441906333),(1397,1787965337157812228),(1398,12617924660),(1399,1585320401322582033),(1400,999901932352151702),(1401,1711471770639220828),(1403,1130534910794539170),(1405,19647258394216945212899336),(1408,31435650392705808942235656),(1409,1477237858892300356),(1411,14610298737421724516418),(1414,19647332235236435579551764),(1415,228704928890912),(1417,3023201),(1418,32644834489262066062721056),(1419,96718677692073663508422681),(1422,14765719621),(1424,1794205),(1428,16711950460),(1429,8117414157133615865989),(1431,9224227824150620029085),(1434,29319845686869884097691656),(1435,9335097462319832473764),(1436,864776896871931929),(1439,62569032400989367489888392),(1441,3449113),(1442,1585388571379376153),(1443,19647258394216945212899348),(1444,64684246671375854973673606),(1445,140754468847806),(1447,13023964316573926596628),(1451,31435650401713008331489312),(1452,31434653998279611327324168),(1454,75864707303736154859733024),(1455,137454927200439),(1457,14497276100),(1458,16712007895),(1460,990895282853224595),(1461,11806479192864883712025),(1462,16711950529),(1465,168797668150216573936684183444274720972806),(1467,869298643609600157),(1469,257515709270439689015296950280),(1470,32644834507279762436161544),(1471,15237479035876493942822),(1474,3579082731498989207584),(1477,846779545021554828),(1478,1711436586065633340),(1480,31435650401707508222795784),(1484,1022608598670675382811293573145),(1486,886468435123296013548869959702),(1487,77378373745326065200660625),(1488,106115154460838),(1490,990895284665188509),(1491,77380034145969475148890263),(1496,13208364209916567281702),(1497,257522661221262924919569956886),(1498,1135012671898640540),(1500,140754267127919),(1503,5756059726129482072092),(1505,999899734335553686),(1506,96725429056282854917668884),(1507,16980582625),(1509,9150575964640159064221),(1514,1139516821281816738),(1518,14942159953224739758086),(1519,12654934852911161876487),(1524,11438134369258574372886),(1525,12282380441),(1526,1612349146651205719),(1527,1130533264211607716),(1528,1153043562075881634),(1529,126035128867289459990429732),(1530,1477237858892283912),(1532,17181909207),(1533,140754468716734),(1536,14647012062339038109700),(1537,11843201538727830822919),(1538,13577299091390624178253),(1540,1022615852926019911180568018966),(1542,3023129),(1547,136354408882380),(1549,702640713217089569),(1551,16980304065),(1552,19949194611137382822494212),(1553,88514981232656),(1555,1139523418284359837),(1556,1153060609472446652),(1557,11363649242107861958661),(1558,1139537714419056815),(1560,139103120662711),(1561,8191322747111268819079),(1564,37782510945671615986565152),(1565,140754468454511),(1567,208915598762076),(1569,136353871487108),(1577,1022627332334852472087108960310),(1578,13208337187768711766095),(1580,29319845686869884097708052),(1581,3456759802610970293228846808983953707041439748),(1584,14765711556),(1590,14765711429),(1592,16711868609),(1593,9298167939327409668252),(1595,31435650401713008196976648),(1596,130857119236286),(1597,122060220711062),(1598,544758600885731275451612266504),(1599,1540287703248216083),(1602,31435023095294520595759112),(1603,126035128849273411609174061),(1605,940937797626638517488289628182),(1608,125358822801540),(1609,436896997912608790),(1612,1026940576305135822),(1614,591802740230241978953385951254),(1615,16711909591),(1617,13577366645385034596400),(1618,8707854109071897665669),(1619,123159329734855),(1623,29319919473846178935898120),(1625,56826646987983072070380302455355416580),(1629,1153058958997176526),(1630,4612140935322240778272),(1637,13134644787616005505101),(1638,130307430326404),(1639,180326886932547),(1640,11437445232199360462895),(1641,3456759802611396243640586916833859183545827332),(1643,14563328024),(1645,1071980421272051902),(1648,14020088513050138124341),(1651,8560329705974331129990),(1652,193520556818524),(1654,3911002512240713056305),(1655,136903694188640),(1659,940942028866989159238418833461),(1660,16711950489),(1662,1860038328989663254),(1665,1540298698834763798),(1671,13577290084191100739601),(1673,13208364209916567371863),(1675,196819494387791),(1676,33249297399069380650074144),(1680,118761685516441),(1688,16980123805),(1692,272378244514564324466885181462),(1694,31435871731111196889497625),(1695,1153043563350868125),(1696,1126036810940031166),(1698,1477237857079992337),(1700,1603340847884836900),(1701,4612122917624860639254),(1702,563003284903133216),(1704,1126026915805282482),(1705,1387141674270367764),(1708,137455665397953),(1709,1013423728363749521),(1710,84628017354219986402648089),(1713,1585389670891126816),(1714,11806353092076257116189),(1715,1153043561941565590),(1719,1040455772629418055),(1720,68916446482411162749247630),(1721,140753462108350),(1722,1139548160517439645),(1723,139103389237426),(1725,1950091627557437460),(1726,118757793144968),(1728,972895731106570390),(1729,4612140935322240581664),(1732,16711688345),(1733,16712007873),(1734,32040076422541273222185026),(1735,19647332235249081641074710),(1742,125909182644429),(1743,16980582553),(1747,130307430326444),(1748,16980582616),(1749,120411020517526),(1751,1040453574143393927),(1752,33249445004552116728627268),(1754,1153045214430691485),(1756,138553766576195),(1757,1261061223655587857),(1758,1477237858623922246),(1759,139102650605721),(1762,11806208975238779346969),(1764,14765719699),(1765,1540287703248683030),(1767,140751515803838),(1771,1657385142991724561),(1772,138554371571901),(1776,1914090322020401200),(1777,4848065414793214095374973951721618),(1778,463924094242054211),(1780,1031446924644434117),(1781,123709555138713),(1783,11806479192865823432736),(1785,57430728741723228793978967),(1792,972861641278586896),(1793,15237433991081979469849),(1797,15385147558008279416877),(1798,16040902799),(1799,84122707042440),(1800,2040033),(1802,136899466543240),(1803,125358017388679),(1804,140744938217535),(1806,1585335794820972573),(1807,76170886956403917052772485),(1808,1116971878934913053),(1809,16644825292),(1811,137454457438383),(1816,262470492037476332790507159556),(1817,12101532540046865457220),(1818,684615317376630808),(1820,2150098845719558013830939430526982),(1821,1067474069577007261),(1825,119687567288493311217205314),(1826,9224444015624163000482),(1828,11437373172956055117849),(1829,2535563670948496279326199803977774),(1833,139101174423712),(1834,37782953658532082238308398),(1835,13208364209916567281715),(1836,1126036812013772990),(1837,1477237308465479748),(1838,36176403084776215428067261901697055697645026295814),(1839,15237433991081509568537),(1841,1540282755446136851),(1846,1396207697397170198),(1848,33551491928950896100589612),(1850,14647106643980540108804),(1852,8449347462419258081413),(1853,7895909108658213396501),(1857,1711436585125814331),(1862,999917328870719671),(1864,59489890207579535826670932935758250000),(1865,1153058958460068023),(1866,9335043388883439165585),(1869,14905446628856175190060),(1871,9335178526560819085469),(1878,4649875532691232542928384145858649373337337902),(1880,126454038601752),(1882,13577299091389214728261),(1884,136899936329878),(1885,14020088505352482988085),(1886,1153040266292764879),(1887,435579043755355389315240166094248790573088),(1889,309517653216830649460676886550),(1891,1787965337627672585),(1892,9224407986827143938201),(1893,8377269058707474375088808988762134),(1894,88520953921552),(1897,6494042131851214160008),(1898,423386195876323335),(1902,13208945174268498190406),(1906,140754468593857),(1909,136904097587398),(1910,11363649248705133297709),(1911,76472675441738631538278557),(1913,1117024113858805935),(1919,136351724003460),(1922,9187487477084511199441),(1926,139104932823228),(1928,136349105725449),(1929,136349710737540),(1930,1117016417277452433),(1931,111527465611576749402406934),(1932,136354543165644),(1935,1873554075674099734),(1939,67964043233924354043150126101660057604),(1942,138554371514557),(1944,2150175607069896720337864199553028),(1946,3023169),(1947,1139547610224754860),(1954,255944016192933682284735817875106930245337399871873046),(1955,3800466176182080241686),(1957,13208337187768711438383),(1959,1661885441667964945),(1960,137455665160287),(1961,122113314174702019078783005),(1962,16778911919),(1963,1130507972356915350),(1965,125358352932996),(1971,9224407986827613700246),(1972,232759023736076107084845989908),(1974,9298226487221271396509),(1975,1135007721545826428),(1977,421967749017635955110772473907013205827606),(1980,89162190343223924555874370),(1982,1441205211435089937),(1983,125908847091845),(1984,1481744757793030224),(1985,1153060607727730850),(1989,139104865411168),(1991,11363464594521126412293),(1995,9445872513895646904477),(1996,33249445004549917436936224),(1997,140754468593854),(1998,1315106069726666765),(1999,131407076245671),(2000,126456722956352),(2003,16644866153),(2004,18135916674775919785852948),(2008,16644882537),(2010,1116978473051824149),(2013,122113314174702019548717088),(2014,29319661129369800717606937),(2026,124807321936022),(2027,8191210156572640805006),(2029,11990861065210066034732),(2030,1261043631469543441),(2032,139102717714579),(2033,116011228913830),(2034,139102114029751),(2036,126035128867289459990233148),(2038,4612181469917105127484),(2039,1071978769857044646),(2042,1139536614974398628),(2043,14765744344),(2044,1657381842846064677),(2047,29318849450111458238210070),(2049,26296350433634148407255060),(2050,1261023840260243473),(2051,589328980125787105439928926342),(2053,8191250689517230932103),(2054,8486204919017993150497),(2055,1585320400316006429),(2056,9445872498501275271196),(2057,5756068777312087449624),(2058,119988322697587809748828164),(2059,122113314174702019414515744),(2060,130868433726703586047631365),(2062,1153027620231053345),(2063,8707908163813708087502),(2064,1010265461440143036156815343645),(2065,1365185175439622160390),(2066,53171269989667405922270528087676682269),(2067,202317321011297),(2069,99143871166988698312605766),(2070,446468079780833630306850659425438015209538),(2073,15089733919008555704326),(2074,93702598165046504173256710),(2079,435607954788752551008007783661828038639622),(2081,1022571721747150195295640870967),(2082,730469250420861735095045865478),(2086,12101532542245418876933),(2087,7159948112750666827515162131636233),(2088,141574580437472461531079393264546506604569),(2090,71115847932763770206471923401461334045),(2092,136354543149262),(2094,209464146591841),(2097,31133049881308641494245398),(2098,1878069771338743868),(2099,8191210155471317213326),(2102,927853683961716870),(2103,1711436584253612092),(2106,37782510923150869070585881),(2107,1044962122311327951),(2108,7932987261437885997188),(2109,6247291675880199660605970904662022),(2110,1261025489527685125),(2113,262463237744553761984097697801),(2114,139104060407996),(2117,14497194163),(2118,1010196854899879905402200621122),(2121,9335178530957926088861),(2122,4612240021110173220910),(2124,61146678563865985865969347980081709100),(2129,972895727750684808),(2130,1134986279256268809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d541bf84250ded 0x20962b686a309aa 0x126c1e082d70e0d 0x32ec37086dd014a) (w 0x1c43e5449b801a 0xdec10087e08dbb 0x1f2e00683c90782 0x6400d808d0ad1)) (q (w 0x15c28947e1886a 0x6fc3f0483580b6 0x17ae36e85ea8fc3 0x257a41cc20b1cf1) (w 0xd540fa82090222 0x2106179855d042a 0x210e00c8645203d 0x92c6a880d914be))) (q (q (w 0x3ab206cc5c90d46 0xbdc00d48458a76 0x45c28983350852 0x32f44394429845a) (w 0x30a423c87110fa 0x40fa0c1c7290306 0xb5c05f485792ca 0x6c2658077010e)) (q (w 0x6541e081150952 0x144c32e84250312 0xa0208ac00d0846 0xa0626a85150b02) (w 0x10bc0d2801102ad 0x4ca0d2c4a30506 0x25fc4f5428385fe 0x10be1358c6085ff)))) (q (q (q (w 0x11f626a851908f9 0x4da2c0c3651595 0x192c60b48638f32 0x8b436590850652) (w 0x14f412f86a30666 0x3429e8393001a 0x342cb8a4c8653 0x22c2af43938a7e)) (q (w 0x428a2afc00d010a 0x41e0838799037a 0x1b2e3d287811789 0x14d4713833d1051) (w 0x172483b86a30b2e 0x1ab400c486b801a 0x434353833d04e2 0xcf600685c920ee))) (q (q (w 0x216478884bd18f9 0x216415e87e08d4f 0x25c22b2c6790aca 0x15940f180d1085e) (w 0x1d34621861f0022 0x195c2cb8b210032 0x21ec0dc897d12f2 0x463ec848b1b7e)) (q (w 0x1d343228ccd18c1 0x2c8439880192126 0x166c1e580110b2e 0x46006848b0d46) (w 0x216431687b71bad 0x3a3432a84130b66 0x4448d8b5f023a 0x1d342cb86a309aa))))) (q (q (q (q (w 0x36fc43d8b210032 0x3ec2008c00d0916 0x443058fa710d6 0x1abc29f87690aa2) (w 0x464a4897d02b2 0x3462e4907701b1 0x3d3c17041e387ee 0x2c8400c882510b2)) (q (w 0x3460b8dbf10f6 0x3e9c0688fb085c3 0x135418b82e10c16 0x41e463d40d1982e) (w 0x36f42098c611efe 0x2632170c00d0a7e 0x1e9440e83d30bf2 0x1a8c17087bd15c6))) (q (q (w 0x15460068463182e 0x195463d83270dc9 0x18bc6d88d770826 0x13544b885cb0b8a) (w 0x1fb2193c9790d46 0x154457183a1103a 0x305c23786a305c2 0x28343fb42e188c6)) (q (w 0x1e8c4cb8a971032 0x15463ce879f0f42 0x1b3c571881d1809 0x1eac1ab82c10086) (w 0x3eec1e983d5060e 0x297a021c4470976 0x1974004801920da 0x10c1d086e50852)))) (q (q (q (w 0xc9c2f4822d0aa2 0x14fc27882e112e2 0x305c35184d512fa 0x11ac23780d11236) (w 0x6e425d801108c6 0x3ec2021cdbf10f6 0x10c3058fa7067a 0x11ac23780d11236)) (q (w 0x4629f801108c6 0x1c42b487cd0c31 0x23430f8f6715e2 0x6fc21a80191886) (w 0x1a8c48d8597104a 0x192c29e4043801a 0x3435183d3131a 0x3441d0832881a3))) (q (q (w 0x21ec0dc874d022e 0x209400c40d19b7e 0x1e9402180d1182e 0x12ec2d387f10f1a) (w 0x36fc43d81b90d4e 0x203474a40d1801a 0x140c0cc42e1801a 0xcd434582f70c12)) (q (w 0x8b421481170daa 0x66632e85d2822f 0x6e435382e101a1 0x210a068cdbf10f6) (w 0x3e9c7d885c920ee 0x14ac29680d10c16 0x461c9853f0022 0x2d5a068c3a3094d)))))) (q (q (q (q (q (w 0x3dc38543078976 0x3ffc3a4824301e6 0x39c0d9836305ca 0x114c32890848487) (w 0x9b40d2825f0876 0x2d7c25083c70cc6 0xb5c2ef43278d46 0x17d42fd888500ee)) (q (w 0xc9c116880d022e 0x246c74683c716be 0x25f41e589710486 0x16ac42c86a31292) (w 0x165c7c1836301ce 0x3712193c00d1136 0x1e3439f878101a2 0x32bc3f880690f4a))) (q (q (w 0x39c0d983630b4e 0x37141de830081a3 0x1e943c086cb2032 0x297c58181430f7a) (w 0x122c630842f07fe 0x25e406889eb0922 0x39c0d9894912fa 0x173425d859706c6)) (q (w 0x13c466b889b064e 0x165c0f1891b09aa 0x13542788cd7064e 0xa5c65380c281a3) (w 0x1b74004908508a6 0x187c21d82d1034a 0x128c331826d09ba 0x2d7c25083c7023a)))) (q (q (q (w 0x122408b41438d46 0x34474683c70286 0x21642cb8f83064e 0x13c466b80e70b56) (w 0x226c1b1859b0796 0x1354274800d09aa 0x41dc0c380d881a3 0x342e484d50b2e)) (q (w 0x3ec47d385c9021a 0x15242a180d10c16 0x346008853f1136 0x12ca06ccecd027d) (w 0x1b9c2c680150c96 0x44ed8a4d1e1a 0x441e5853f001a 0x335c274401181a2))) (q (q (w 0x25c2068c4d509e2 0x10bc086c3ff1fda 0x1b8432a865d1176 0x12541c641178dc6) (w 0x256465185a70cd6 0x26bc40c8a0d0c6e 0x1e843d189711f4e 0x4546f7842f0f3a)) (q (w 0x25f42cd81170742 0x12ec26a83651292 0x165c59080d10372 0x1874156801e822b) (w 0x10bc331805b00a2 0x2c8413c84a10c3e 0x43445d405b8b2e 0x195402d8c431efe))))) (q (q (q (q (w 0x16e2cb86e30dc2 0x87452589af1cb9 0x1e7407480e11802 0x2b14456871504e6) (w 0x16c1d083c11bde 0xb9408a8979043e 0x25244be82051236 0x3440dc84bb06ca)) (q (w 0x150444d86fb001a 0x14fc4c2854b0a8e 0x46008859b0796 0xe8c16380290d89) (w 0xf5c668816903e6 0x1e943c68781162e 0x1a5202dc2e506ca 0xf3400840d187b2))) (q (q (w 0x316c3a181448023 0xa410e89a91802 0x1c54562879b01e6 0xb946f788ad148a) (w 0x16546f4411586ca 0x4fe2cb8730822f 0x16dc75e81f100b9 0x17637682610b06)) (q (w 0x50e006825f1d29 0x1720a2c1bf0aa5 0x13a202ec51b0002 0x14fc0c3c4d50a2a) (w 0x461e6801112ce 0x2a5426280850035 0x620d2c6dd03b2 0x3c540d280c9011a)))) (q (q (q (w 0x246a0d2c6dd03b2 0xb4476941d98862 0x1a1c7cf86de83c7 0x24ba0f8c32f0666) (w 0xf34130c011183e 0xa5e244801a84db 0x1be2180c4d51b5e 0x704595808500ee)) (q (w 0x2ec0bb4327801a 0x340e0814b16d2 0x21647888b908177 0x3e9c7c0862c8653) (w 0xc9c4f584950922 0x3dfc4a4897d09e2 0xffc45d86e4867b 0x6dc7cc8c770caa))) (q (q (w 0xc9c19e88591e22 0x3e9c25d85970776 0x21ec008892f1efe 0x25c431b85410a8e) (w 0x26142a5889b1efe 0x14fc1e6896704da 0x6c8058c7a867b 0xeec16481c11886)) (q (w 0x226c19e83578b2e 0x259c13689850a96 0x9b61e68011125e 0x24bc29f851513e9) (w 0xdda19ec26d0022 0x14fc02e4377801a 0x9b6136833d00bb 0x9b2130c2611309))))))) (q (q (q (q (q (q (w 0x335c0e9833d9a42 0x259c130854b1136 0x24bc136812309e2 0x147419e42618022) (w 0x24bc136826103be 0x27fc5fc42618022 0x9846c489250a96 0x222219ec01104da)) (q (w 0x4428f833d020e 0x17413682611b12 0x1904587401184c2 0x4460f898500bb) (w 0x226c0738967035a 0x47c519410790f6 0x296440c8d171ce2 0x19d434f86a10c7e))) (q (q (w 0x2adc55c87e50fd6 0x25f425d8ac71a9a 0x1f0c58742619292 0x9b61b780e7035a) (w 0x310c0428077167d 0xb6c0e080a50346 0x310c05d801a867b 0x1dc13140bb864e)) (q (w 0xcf428983af1886 0x156c60b8423014a 0x216408d80bb0ad6 0x2ee00684d50382) (w 0xd543f588190f8d 0xeec0e08261158e 0x46e008800d0b2e 0xd5c193833d0ab5)))) (q (q (q (w 0x6dc42c85970776 0x7be0f7909884c7 0x25e47d882630235 0x259c60f8985020e) (w 0x1cfc141411b90f6 0x25c43f88cbd1b06 0x2ec180806b15de 0x21ec00885970592)) (q (w 0xeec164816e8177 0x2ec0db88590b2e 0x2614083887b0236 0x2ee0068967183e) (w 0x2cd2083ca751aa5 0x46e42c8f11097a 0x5be1ae836d0ecd 0x3cc3d2873f1195))) (q (q (w 0x31643f883a501ee 0x6e425d8ac90aae 0x25f4008836301ce 0x3eea131c87b1292) (w 0x3cc034870b1d36 0x3164365813311e6 0x1cfc3d284bb0372 0x1d2a079cac90fe2)) (q (w 0x218421f831906c2 0x216478887131fba 0x1e343d284bb05ca 0x1fa454b87f10e7e) (w 0x3cc07080e91592 0xa0e4be8949125e 0x15b429a82e10085 0x15b463682828087))))) (q (q (q (q (w 0x1fc43c683170086 0x444b3892f1592 0x30e41de8b168087 0x26141b2890711a6) (w 0x1e9407980e90086 0x25f40088ac90fe2 0x259c49781b91292 0x24bc43d82631136)) (q (w 0x420a021c9670176 0x4cc14f833f019e 0x13c0b183d718b2 0x6e41b180e71aca) (w 0x16cc3a686fa809f 0x165c0df8205081a 0x3c4067c00d078e 0x226c0dc811b18b2))) (q (q (w 0x1cfc3c0874f009e 0x12ec56487f10f4a 0x25f44a48967125e 0xa5c7d840f38022) (w 0x141c19288eb12e2 0xf403281310092 0x33c6dd88588093 0x2524278811d0202)) (q (w 0x384024891b12ce 0x246c0dc80f301d2 0x1e043a7804f1136 0x2b243f887a50e7e) (w 0x25244b3892f0976 0x2ec021801112fa 0x156c0bd404390f6 0x341d680b9014a)))) (q (q (q (w 0x2ee08381d88093 0x13a482c87270025 0x145426a86f10e22 0xeba009c92f0086) (w 0x3413840cf801a 0x4060068ae481e7 0xdfa08dc00d15ad 0x341bd411d801a)) (q (w 0x76600688fc82f7 0xefa102c00d16ed 0x344164263801a 0xa0e0068bd484e3) (w 0x2fc214bc00d06f9 0x345cf42c9801a 0xc06006839885c3 0x391219ec00d1a7d))) (q (q (w 0x3421e4357801a 0xdf6006846886f7 0x159a1bcc00d06f1 0x34777437f801a) (w 0xe6600684728727 0x3a521d6c00d1f2d 0x342ac43af801a 0xf0600683c0877f)) (q (w 0x424a1e6c00d15ed 0x3437c43d5801a 0x31600680c4881b 0xe7205ec00d0179) (w 0x34133439d801a 0x108e00684c084cf 0x2932214c00d0ccd 0x3411f4431801a)))))) (q (q (q (q (q (w 0xd1e0068346847f 0x43a1f1c00d07c5 0x342d9410f801a 0x90600682408877) (w 0x108221ec00d0f4d 0x343a94421801a 0xcae006832a888f 0x14f211cc00d0471)) (q (w 0x343ff4469801a 0x1246006881688e7 0x10a006c00d029d 0xc1a0414f8a4e) (w 0x3e7453b85ff0106 0x1d9c39087470eaa 0xf4c160833f0ed6 0x58c0b28a3b16d6))) (q (q (w 0x1f0c4698a2f0f3a 0x17340a7898502ce 0x39c349897d0022 0x4c44d836310f6) (w 0x18dc2ff80ba8007 0xc4b8814f130a 0x4444d80e706c6 0xe43d80130086)) (q (w 0x10c009c563030d 0x92c12c40038006 0x10e26a8d811b56 0x20e22c82a70495) (w 0x922001c9d10005 0x2e2c07940bb85b6 0x125a08ec1e3023a 0x2a54263857d08ee)))) (q (q (q (w 0x53e16b855f0fde 0x58e1c586f515d1 0x59e3c0874f009d 0x3420c3c36f0bcd) (w 0x145c00140d18dde 0xa9e32383c084b3 0xcfe00182590821 0xb3c35184d50105)) (q (w 0x20e12c80030dce 0xb3e58184131341 0xc00086ef0a15 0x332c0f7434184b2) (w 0xdb44cb89af1032 0x32f43f387eb06ba 0x18dc2e284bb158e 0x128c6b884ea83df))) (q (q (w 0x327c775856b1e0a 0x6dc59c85971092 0x3e8449381ef034e 0x448f89291262) (w 0x25aa1c5c4d50b36 0xb3a22cc6110c26 0x2a5c2758c9907fe 0x13541c58ac90fd2)) (q (w 0xd04000845904de 0x9640018011067e 0x1a641e942cf8106 0x1f9c3d287c30f7e) (w 0xd9446985a90fe2 0x21a447b80b28683 0xcfc43984d518e2 0xb3c43a808310fa))))) (q (q (q (q (w 0x96400180010022 0x345c84a8eba8023 0x1e14401883719a2 0x41c3e187810cea) (w 0x2ce1b282e503e6 0x327c4a285970c35 0x14040c7c18f059f 0x4404189990006)) (q (w 0xe4e8800304b2 0x22aa008c2a3074d 0x20e0d288290296 0x11bc2338f811b79) (w 0xb545d280f284b3 0xcfe1d9820507c2 0x154a1c5c0551051 0x103c2f2828f006a))) (q (q (w 0x1182147c01b0b0e 0x3ad472d438b8716 0x201c52c8ae31026 0x19547cc43a7896a) (w 0x246c61882570ae6 0x278c31a83551f7a 0x6b44ad853f139e 0x12ec0018d311136)) (q (w 0x246a230c48f12ce 0x3c4439f8d5d06f2 0x11845638a9b0fe2 0x259c20c81ad0976) (w 0x123c4bc8fb11136 0x26144ff85371a62 0x21ec001892f12b6 0x3b1c20d871a86f3)))) (q (q (q (w 0x400c22680e12066 0x12ec2cf8c931c86 0x197c102446181f6 0x1bc40ed84470dc6) (w 0x172401e8ce6888f 0x11343058fa72066 0x167c64984612006 0x256c07d897d1292)) (q (w 0x111c44d44678006 0xe2c4b88637015a 0x1b5c3708be90d0a 0x119c4b386f10da2) (w 0xc7c72482190742 0x246c07d82e512f2 0x2b62b9800312b6 0x259c1c5c3bb088d))) (q (q (w 0x390a223c89b0ae6 0x111c04bc59f012e 0x1cf46a989d701c2 0x2b43c2878b1496) (w 0xb944bc897d1292 0xc4ad891b01f6 0x119e1c5889a815b 0x2b42a3854d12ce)) (q (w 0x12a056c9790ae6 0x397c40c873d059a 0x1df43bf89a91346 0x3ec6a98a030eee) (w 0x21544d28b028097 0x49c18e42cd8836 0xb34819844d1926 0x3ec02584ef07fe)))))))) (q (q (q (q (q (q (q (w 0x7d43e842cd8976 0x5a41178a4910b2 0x1cd43bb801b1b76 0x17242448b991b92) (w 0x14a4166860b1f4e 0x14fc4be89490b36 0x256c43d891b01f6 0x12ac0e742cd8006)) (q (w 0x246c4a480e70096 0x40ca18ec00312b6 0x1f7427e804b17be 0x14ec2a78415095e) (w 0x14fc4be8949063a 0xc4ad891b01f6 0x10247b6404b92ce 0x226c2f185e103b6))) (q (q (w 0x1ddc0b489d703ea 0x182c7d385c91732 0x256c16689670096 0xb9429f86af0006) (w 0xde4497887b1236 0x1ad43ea8d02859b 0x380c724882b0f16 0x259c37887890742)) (q (w 0xb34231846f0a8e 0x25e41bc892f015a 0x256c43d891b01f6 0xb947b940ad8006) (w 0x1404b42cd81f6 0x167c166878b0e7a 0xdb41ae80fb0a8e 0x14223892e800b)))) (q (q (q (w 0x21ec4ad897d1292 0xdbc001891b12f2 0x13fa002c379015a 0x292c39e87d50046) (w 0x8e16687850f16 0xdb407d82e50a8e 0x3ec1728022812f 0x118c1dd87888047)) (q (w 0x25c4b386f10046 0x246c056836d000a 0x24bc4ad897d1292 0x25e41bc887b0006) (w 0xcfc32f8fee800b 0x8e0e083b5045a 0x14a43b9868d09d1 0x25e29f80030b36))) (q (q (w 0x25c056c79112cd 0x6dc63b4097925e 0x139c42c8f1107fe 0x164346860b0fb6) (w 0x1218ec3b50ee6 0xeaa002c979012e 0x25e5c6897100aa 0xfd415e86130cd9)) (q (w 0x1ac40b783e70d9e 0x1e2404b835506ba 0x392455083a10546 0x1e344d786811032) (w 0x13e43eb87cf0fa6 0x246c17280fb15ba 0x25e4001895b12fa 0x226c1bb81db0de2))))) (q (q (q (q (w 0x1a7c296852f12ce 0x1422585410a8a 0x161bc887b125e 0xe842de86d70985) (w 0x3ea45018f11034e 0x3ec17280e701aa 0x25e233800312b6 0x23e202ac0551b39)) (q (w 0x1b9421b82a50caa 0x1a841b9831f025e 0x1cdc3e788150d3a 0x1f0c08381b70f0a) (w 0x12ec07d82e51f52 0x5fc240882881ab 0x389c37282050cba 0x2c841dd84ef1392))) (q (q (w 0x182c222412f8382 0x1ed43e781270a1e 0x64455b83ff0f0a 0x31e4342869d0786) (w 0x4bc2ad865d0dca 0x246c136889b0976 0xc4ad83bb0ae6 0x25f42b983bb01aa)) (q (w 0x246c001892f12b6 0x397c0ba801081ab 0x1f944d78e0b1c06 0x12ec06a85a10fce) (w 0xde44be89670a52 0x246c172800512f2 0x46001895b10f6 0x1b4444d83a10bed)))) (q (q (q (w 0xc4ad90590ac6 0x41c3e78d0281ab 0xfc20b7c0fb0f86 0x20ac41889a30ff2) (w 0x1544b886370d76 0x15cc78c816f01d2 0x4437880d5012e 0x25e41bc892f12fa)) (q (w 0x21ec48d80fb000a 0x2cfa008c00312b6 0x314069816d0dba 0x156c1c180a50342) (w 0x1cf46dd8859025e 0xb341dd81c10f16 0x24bc4be89670a52 0x256c43d891b01f6))) (q (q (w 0xdbc44d836d0006 0x15cc1c5857306f2 0xde41b7889b125e 0x1fc43c682cc812f) (w 0x162c1c540d586da 0x25c06a8ce912ce 0x144bc892f12fa 0xc4ad887b1236)) (q (w 0xde4008836f1136 0x203410287da8023 0x2bbc44d8859076a 0x12ec3e187e710ca) (w 0x19743bc86e4812f 0x39c44d812f0ab6 0xc4b38529012e 0x1e442b983b510f6)))))) (q (q (q (q (q (w 0x19742ad409792f2 0xed411680231fde 0x25c1b7889b0ae6 0x3c4396402392f2) (w 0x268c35b867709f2 0x16843f387e5135e 0x2b4001895b0976 0x156c6b7862c812f)) (q (w 0xc74345860b0fb6 0xed4116877300b2 0x16843f48a970976 0xc4b385290976) (w 0xdbc44d835510f6 0xdbc44d8377012e 0x444bc8023012e 0x160028379125e))) (q (q (w 0x15d42a38e4b08c1 0x1f541b940118aee 0x8e07d81070c2e 0x110c31e90650f69) (w 0x8c8198127089a 0x10644be894904c2 0x1844001895b083e 0x1f5464540598976)) (q (w 0x39543c2878b135e 0x1641ae836d059a 0x25242ba85770022 0x34f410e80fb12fa) (w 0x1844001895b0832 0x15a40b5839080b3 0x34c09083e70c5a 0x137c0d082370f66)))) (q (q (q (w 0x195470686630da6 0xeec0e78d731b9e 0x17a41bc86af13ca 0x246c07d86110832) (w 0xc4ad800510f6 0x25e49789670de2 0x246c02c85730a7e 0x2b643d8379000a)) (q (w 0x25c01185631f69 0xc4ad841912fa 0x246c02c89670ae6 0x2b443d8379000a) (w 0x226c2b180968047 0x1644b3802306de 0x1443d83790ae6 0x49c30b40239236))) (q (q (w 0x106425d87390886 0x12a02cc0fb0c22 0x1aec35a8dbd0a62 0xd546a980e120f6) (w 0x1644b386f107ce 0xe8444d82db03ae 0x1ee472489d70c5a 0x1f543c68781135e)) (q (w 0x96c3eb87cf0fa6 0x24bc4be89490046 0x3ec172841906f2 0x246c001895b083e) (w 0x8e002861110f6 0x18442a581ad04c1 0x3c4419384508097 0x27240f240978382))))) (q (q (q (q (w 0x25c22187b30da6 0x184420c85e90a7e 0xba04bc5730976 0x29406280bf0462) (w 0x114412e8085089e 0xbe59081c1076a 0x25c0788bc3067d 0x3c440db8a9b0a7e)) (q (w 0x17a40e0802f10b2 0x15cc25d86110832 0x25e001895b12ce 0x1032056c36f0095) (w 0x14fc71187db011a 0x2164674802f0dba 0x1ce44d181b70fca 0x259c1da85e904b6))) (q (q (w 0xca2062c8eb12b6 0xcc2069c859036e 0x23400d80532116 0x1664711804904ba) (w 0x2c84062802f01e2 0x75c29485e911d6 0x1064308896701a6 0x25c43d800312b6)) (q (w 0x259c29480ad1136 0x55a017c87b0006 0x279426f81a10226 0x1b84355880f0b36) (w 0xddc49786f1076a 0xed42f486e31c1a 0xde4002802f0de2 0xbc2c58023125e)))) (q (q (q (w 0x24bc011800506f2 0x2c1c7638afa800b 0x6e46a68c93071a 0x352c7d480e101f6) (w 0x14dc4c2836505d6 0x140dc897d1292 0x256c43d891b01f6 0x168c52140238006)) (q (w 0x9643d986551346 0x202a017c7691b7a 0x1f9436983af0caa 0x50c1e0802f1592) (w 0x226c78882190ada 0x418c38d85751a7a 0x14a425d87390832 0x3d1c2cd897d1292))) (q (q (w 0x6e448d80fb12f2 0x3ec44ad887b000a 0xbe0118003130a 0x3847d88f271259) (w 0x1f5c3f8880901d2 0xbc1b2805b1f52 0x246c07d802312f2 0xc4ad897d1292)) (q (w 0x8e43d80050372 0x15cc1e389c90dc1 0x11348198f68805f 0x3a0a024ced51926) (w 0xb1c171879520f6 0x2c5c1eb8331053e 0x3d43d28781135e 0x1243f887e701e2))))))) (q (q (q (q (q (q (w 0x8b40178ed50b4e 0x25f44a4853f0a82 0x12ec18b800312b6 0xbe0dc83651a9a) (w 0x25c40fa863500fd 0xbc4838c391572 0x8c0dc85290976 0xd942cd83cb0df6)) (q (w 0xc4ad8537130a 0xbe4bc887b000a 0x40843af83f90fc9 0x3b1c4a0870b1c86) (w 0x3e407a81eb00d2 0x6e407390630a92 0x962029c4190976 0x15dc5af87690caa))) (q (q (w 0x83a04bc5730aea 0x169c18387e508d6 0x25f44a48053012e 0x17a47d883170372) (w 0xc4ad84190976 0x50a04bc9850d46 0x19ec44d85ad0ada 0x1d3c4d189f3009e)) (q (w 0x3c443d2873f0f02 0x2b2454d87f10fca 0x25f44a48985012e 0x17a47d883170372) (w 0xc4ad84190976 0x40cc128812c809f 0x324c38d844d00ca 0x25e20c81b907e6)))) (q (q (q (w 0x113476390330919 0x6e41f985771c86 0x19f46bd40ad8832 0x2a7482887f1024a) (w 0x3e407a80ad0b4e 0x13c1b28d4d012e 0x25f44a484bb0832 0xc5c0dc800312b6)) (q (w 0x3cc2027c5e91f62 0x265c40985d5180a 0x20244018a590e7e 0x13d45af82650caa) (w 0x3e407885c50ae6 0x27ea062c3c701ea 0xba069c41d0962 0x1443d8023009e))) (q (q (w 0x208c46983bc8047 0x122c6c6869f0a5a 0x25244b880551052 0xbe172896712fa) (w 0x26bc42289a30585 0x1c6c39b8735095e 0x1c2c763841b0262 0xe7c0fb8e9b0ece)) (q (w 0x25f44a4802f0c6e 0x1c5c07080e905d6 0x22b41d282e506ca 0x246c001895b01f6) (w 0x115c6019016809f 0x13a06ac7df0f5a 0x22b4224802f0c26 0x3ec38b80d501d2))))) (q (q (q (q (w 0x256c48d836505ca 0xbe4a4897d0006 0x405c3cd89a92069 0xbc76a870b0ebe) (w 0x252438b80e901c2 0x246c07d82e512fa 0x13e1b2800312b6 0x23404182d705f9)) (q (w 0x1c1a041c5631052 0x109c37b830f0512 0x1974052877b0952 0x6d442c84c30106) (w 0x5642c58979009e 0x2c844b385630386 0x8c39783cb130a 0x25e429b898501f6))) (q (q (w 0x256c002891b10f6 0x2c84779404f8006 0x18a444d837f1042 0xc4ad80fb20c6) (w 0x158442583c11ae6 0x1e9480b40d58dd2 0x96c083c70b0fae 0x1c5c01780e901c2)) (q (w 0x3ec172897d1292 0xc4ad841f06ca 0xbe2f48fb11236 0x13448378a831b95) (w 0x35c3da8dbc8227 0x1f7c31e84570166 0x3ec08985791b1a 0x2ce20c841f06ca)))) (q (q (q (w 0x11043d78dbd080d 0x49c8198e0b016a 0x354c0b483cf0072 0x1ee440c8e4907da) (w 0x1e3439f8781135e 0x96c3eb87cf0fa6 0x2164041848b0166 0x252420c802f036a)) (q (w 0x107c07d82e512fa 0xd940ac85e91f62 0x256c48d83cb130a 0x1cbc59089670006) (w 0x13c06a898501f6 0x256c002891b10f6 0xbe01189670006 0x13e01780231f15))) (q (q (w 0x2c345a382e719d9 0x8cc41440838e2e 0x158c2e48055051e 0x3c4415e81a481ab) (w 0x12bc24a871b1412 0x69442c4121882a 0x3632092c2bd0596 0x2b6c33a869f0de6)) (q (w 0x3e9c31b8121024a 0x70c59080d512e2 0x20c073889b11d6 0xf2c4ad897d1292) (w 0xd9418b89670006 0xf2c06a4121930a 0x8c4b381a7009e 0x1a4c590802f11d6)))))) (q (q (q (q (q (w 0x3294414412f800a 0xd5c1cc865d1dfe 0x69416b864f0236 0x2164261812f101a) (w 0x6d42b188eb1642 0xbc002887b0d26 0x8c4b3858b009e 0x19dc67e879a825f)) (q (w 0x18dc0928adb07ae 0x70c59080d512e2 0x484073889b11d6 0x256c4be812f0106) (w 0x259c00183cb10f6 0xd9401783170046 0x25e4002804f130a 0x27c55f82468107))) (q (q (w 0x21640e68d5b0346 0xd94001887b0b56 0xf1c002804f130a 0x8c4b3858b005e) (w 0x70c59080d48243 0x484073889b11d6 0x259c00283cb10f6 0x356027802f0046)) (q (w 0x1fec41b843919ed 0x1df43c081330cd6 0x35c1828737102a 0x285a090c63706ca) (w 0xffc5908fe9024a 0x48407384ed1136 0x2d7c32a865d20b2 0x3d5c171868d05ee)))) (q (q (q (w 0x3e9c31b822d066a 0x162c09780d512e2 0x21ec04180f1078e 0xd94017802312ce) (w 0x25e4002804f130a 0x41bc6de8d8c8107 0x2a5c12d83730d6e 0x1e743cf89a3135e)) (q (w 0x10644be89490f36 0x4941eb40d592b6 0x154414848b01aa 0x17a47d8836512ce) (w 0xc4ad90631136 0x103c548828e81ab 0x6d442c84510012 0x23ac0e18b2101aa))) (q (q (w 0x256c831889b0ac6 0x17a44c283cb0006 0x16e206ac9670b16 0x1aa426188290102) (w 0x7346ad8f6720b2 0x23ac14740818b16 0x41643498683013e 0x356c0408f670346)) (q (w 0xbc1e380d501e2 0x10640b081cd0b16 0x20c2f48fb112b6 0xf2c027898506ca) (w 0x259c43d80050006 0x1ca42a940818046 0x2c8422884c3010a 0x3560e6858b0ac6))))) (q (q (q (q (w 0x35c078880304c9 0x35444d80e720c6 0x2044b885c50c6e 0xf2c43d841902c2) (w 0x14027898506ca 0x17a47d8800312b6 0x162c01783c70106 0xf5a002c02312ce)) (q (w 0x8141f040238e32 0x1a2c158402f8382 0x1860db8060809f 0x292c4d189d909ed) (w 0xf92040c7370e6a 0x71c1dd82370506 0x24bc00286eb146e 0x8dc1024083930a))) (q (q (w 0xbba06ac10115d2 0xf9470682d51fae 0x71c3718a3701aa 0x14e40d040d78776) (w 0x25142428e0d1052 0x171c2f88a9118f2 0x406105840f0076 0x171411d834d0971)) (q (w 0x4044b8861d0c6e 0x25e4357859b0012 0x4da080c89b1f62 0x1408081219e26) (w 0x5b41a980f28203 0x1a2c5488f5502e6 0x24c5f785f11052 0x103c01d85c70122)))) (q (q (q (w 0x3b2048cb210416 0x1f3c3958dcb09a6 0x100408883091c86 0x171411d862f03ea) (w 0x2444b8861d0c6e 0x4dc7898109003a 0x25f44a4810102b2 0x12ec35780050246)) (q (w 0x25e420c8fb10ae6 0x226a048c00312b6 0x1fac0a58659055e 0x1ee40cf89af0da6) (w 0x110c08187b50f66 0x144a4805f0f32 0xc4ad84190976 0x15cc4bc8fb10122))) (q (q (w 0x204413987748123 0xa843bd865b01e6 0x20643358ca30caa 0x12e442c8833101a) (w 0x25c47d386370552 0x256c2bb85730976 0x482092c5e90006 0x8a414e41218912)) (q (w 0xb54079412f846e 0x6340a6812f005e 0x1a0c158412f8776 0x1dec07941339c4e) (w 0xbc3ed82d51372 0x4bc0d08133040a 0x49444d81370212 0x140e385730242))))))))) (q (q (q (q (q (q (q (q (w 0xbe49780030776 0x1b942a581b116b9 0x68c0a589b91136 0x1ec0818859033e) (w 0xbc002879906b2 0x15cc25d8091005f 0x20c00283bb038e 0x1a1c7644091925e)) (q (w 0x244087810b065e 0xc2b981c70776 0x29f2048c92f000a 0x19cc33882770cae) (w 0x21641938f128207 0x226c09b81030162 0x17c29f85470a96 0x20643f284430b42))) (q (q (w 0x69c3e989a30f72 0x3ec439c841904b6 0x144be894912f2 0xc4ad84bb0ec2) (w 0x268c68186b68163 0x33a43f387e5135e 0x24c4138828821f 0x3c4c0bc8177040a)) (q (w 0x372049c1c7025e 0x52c10289ed009e 0x4dc3cc84d916d2 0xc0e38b210126) (w 0x152c44d804f800a 0x256c058810f0a7e 0x20c49780910006 0x5dc1c3899e8123)))) (q (q (q (w 0x52c26c8b6909da 0xfa411b82828127 0x1ec09b40b187ca 0x1ec7108a9a81bb) (w 0x226c2a5810100be 0xeec25d8005038e 0x15cc4bc84191f62 0x218a080c00312b6)) (q (w 0x15cc0cf81010296 0x4061dd8005038e 0x12ec2d08943154d 0x1e6403d8092821f) (w 0x14fc2a5889b026e 0x43a049c005038e 0x256c04989790202 0x15cc01741018006))) (q (q (w 0x20c1dd84bb038e 0x67a017c92f000a 0x407c00d859102aa 0x181473a822f003a) (w 0x10542e483f7160e 0xce427b89710826 0x19dc31a86370c7a 0x268c35b86bb0d3a)) (q (w 0x16843f387e5135e 0xeec080802f0ec2 0x71c4be89490976 0x3c400280830126) (w 0x256c0488317125e 0x15cc557402f8006 0xc4ad810f14aa 0x25e40498005038e))))) (q (q (q (q (w 0xbc48d83b30e3e 0x20c04880f1125e 0x19143238098805f 0xd5429f81788123) (w 0xbc1b7889b03a6 0x419a049c005125e 0x26657886e50f82 0x96c4bc855b009d)) (q (w 0x3c409b404f8006 0x33a43f289a3009e 0x24c04c85730b32 0x53459782f90f32) (w 0x8dc16a811b01e6 0xd541dd83e10fb6 0x20c1b7889b03a6 0xbe002892f005e))) (q (q (w 0x13e15a858507d5 0x218a041c55b03a1 0x24e08581bd11d6 0xd8c0d982cb1515) (w 0x266017891b05ca 0x390c05b806315d5 0x283416e900f02ba 0x3ac3d087a30e46)) (q (w 0xb2c04c83d701c6 0xc4ad897d1292 0x12f401783630366 0x68c16b83c080c7) (w 0x2660e2809f0c46 0x2de8078b131809 0x292c31d8eed1d35 0x390c3b7879d1cea)))) (q (q (q (w 0x15d417281b3204a 0xe8411141018aee 0x1fc432a82c10ba6 0x403c31c80b7162a) (w 0x25c47d381010a92 0x25f44a489790912 0x246c0d9859b0796 0x15cc001895b005e)) (q (w 0x3d9a05bc01d0976 0x102c263411b838a 0x21c1018a950076 0x46a090c2d70e52) (w 0x2dc2f481210782 0x3c351807b038a 0x166c2b9806310b2 0x32205bc005005e))) (q (q (w 0x9ac7ad82d7011e 0x55427680f31052 0x67c10b80a302a6 0x1ec0e282fb0346) (w 0x3e3c21f408f89b2 0x13b457583ff01d6 0x16a4807853f1c86 0x1e8c5258a97141a)) (q (w 0x3fc27a879d0f3e 0x23c1d08d8f07a6 0x2dc4a580cb09b2 0x25f44a484bb0132) (w 0xd8c0d981590b36 0x14007857305ca 0xbc48d806310b2 0xd02031c00312b6)))))) (q (q (q (q (q (w 0x152c0d984bb08e2 0x25f40318985011f 0x592031c02f1236 0xc2c7ce81490a86) (w 0x3ac61580270eaa 0xe8c163870b0ece 0x398c42a8747074a 0x268c80b8d6507ae)) (q (w 0x1f943d287810e9e 0x12ec2d387f10fce 0x9e17283630366 0x246c4be894900c6) (w 0x18e001895b005e 0x1a1c04ccde316bd 0xf1c19782f705ea 0x42c5028225045a))) (q (q (w 0x254205803a816f 0x1e410180b71c46 0x18c085855508d2 0x3c1c14063800a) (w 0xb2c23188591052 0x252480b83d70ede 0x25e204ac1bd12fa 0x11ac4148e5b0332)) (q (w 0x28342d4876908c6 0x25243cf87a3152e 0x15cc25d859b12fa 0x401a05bc5770aea) (w 0x2424480ab0cc2 0x24441484cb0726 0x3a7c613804f1c76 0x2541aa898d02fe)))) (q (q (q (w 0x6f42cd83cb016e 0x15b435785770aea 0x256c01785730d4a 0x18c44d80030d46) (w 0x38ec1ea404f800a 0x1a8c02783c10792 0x18c44d81bd0ada 0x294475f404f800a)) (q (w 0x1b4c1d2879b0fca 0x10640d180f11b1e 0x25244bc8fb11c1a 0x246c0de82e512fa) (w 0x15cc00280631136 0xc4ad85770aea 0x25632a802f06ca 0x20a427684090219))) (q (q (w 0x19743428b210ab6 0x1b8c32a80950db6 0x15cc25d80631136 0xd941e5859b0df6) (w 0x33204ac02f130a 0x29144568ac5008e 0xd9404a83a10e2a 0x14091804f130a)) (q (w 0xbc48d82e500c6 0x50c2af811c808f 0x1ec0de856d001e 0x2140f180f2801f) (w 0x68c789804f8242 0x25603d81bd20ce 0xad445d840b0035 0x38342ad88290db6))))) (q (q (q (q (w 0x2c8404a809f014a 0x3c1e586fb0dc6 0x166c031889b012b 0x53a055c02f000a) (w 0xb5c2b480bf032a 0x2ac05bc3c10116 0x6ec42c807b001e 0xf2c2cd8573008e)) (q (w 0x18c44d802f037a 0x740484047800a 0x3a6c0bf8e9f0e16 0x27f41aa8361131a) (w 0x25f44a48859028e 0x2154731802f037a 0xc351856d12b6 0x24600280631136))) (q (q (w 0x50c711808d0239 0x24403d800f801e 0xbc48d81bd0ada 0x11c00280631136) (w 0x5a421990168123 0x2444c2836503e6 0x1e044d18e6310aa 0x169c3f887e50f4a)) (q (w 0xc4ad897d1292 0x11c017891b0976 0x6f42b6800e808f 0x25442c400f80f6) (w 0x18c44d80470376 0x2dc002859b005e 0x3c03d81bd0796 0x226c02381bb10b2)))) (q (q (q (w 0x142cd802f00c6 0x154c14481928123 0x6f42b5808302ee 0x2447118599011a) (w 0x6ec42c807b001e 0xbc1e58005008e 0x226a007c0631136 0x3c00280630126)) (q (w 0x37bc16283d6801f 0x372c15c402f86ca 0xa473a80ed09a6 0x268c52581f302d2) (w 0xbc3cd879d1352 0x390c3b7872b0eba 0xa62bb857506ca 0xbe73188552045))) (q (q (w 0x4043b780eb0e91 0x15dc2ba836305ca 0xf5c4f3827a808f 0x162c06b406386ca) (w 0x1437881df08e6 0x3c4b3892f091e 0x228c78a84c88107 0x2362b085c103d2)) (q (w 0x2b1446980eb00c5 0x373c0d782cb0742 0x14fc4c288590916 0x29940468f151052) (w 0x25242bf85bf0b76 0x7241b182e512fa 0xc4ad85230b16 0x18e002800f12ce))))))) (q (q (q (q (q (q (w 0x13ac2e386890be1 0x1224207820b0076 0x130a01dc1391e26 0x162c0e485b91fee) (w 0x334c1db408d8a46 0xf4433680e30746 0x1e0440c82bd03e6 0x20cc06387a50f1a)) (q (w 0x3aec24580a5106e 0x23429f90590b5e 0x21640fb81f900f6 0x3e9c31b8705073e) (w 0xb944be894912e2 0x256c00281c906c6 0x226c03186e9130a 0x259c48d80030106))) (q (q (w 0x1e4789408d801e 0x23401d80798276 0x72429180630dd2 0x14041891b1136) (w 0x2972031c00f12ce 0xec42c89711f4e 0x26143cc8f1506ca 0x162c37482b50b72)) (q (w 0x148c0ea8b211b6a 0x1400789670ac6 0x37aa01dc0630106 0xec00789670a46) (w 0x113c3314005800a 0x178416a8652801f 0x152c55b403b84a6 0x3ec48a406386de)))) (q (q (q (w 0x2452041c0010e8a 0x23600087451aba 0x1fc43d2873f02cd 0x116a029c0531592) (w 0x33a048cd5d01f6 0x24e05882710712 0x19d48274095909e 0x358c6a040ab864a)) (q (w 0x26b439f83a10fe2 0x1334041808d01ce 0x3d42041c3cb0d46 0x18c472c408d8d46) (w 0x1f941dd89a314b2 0x20c308808d0b4e 0x4112041c4bb0d46 0x1fc43f28c530e7e))) (q (q (w 0x1ce42d380f501f2 0x24547a884190c22 0x1a8c000808310ce 0xd12041c4bb1216) (w 0x3ec4d6896b0742 0x133449480e70486 0x20c000890b12ea 0x296454b8e90811b)) (q (w 0x1fa416580b19346 0x16a468c88690fca 0x10c432a853f0122 0x184420c84bb0702) (w 0x21dc0138868816f 0x2dc2b9873901f6 0x236041890b011a 0x2454484861100a5))))) (q (q (q (q (w 0x20c046891710ce 0x11448580010976 0x86a041c003000a 0x1a5412586550c16) (w 0x3a4c7f282570ae6 0x92a046c6a30dce 0x41e380151f36 0x12ec04680050dce)) (q (w 0x7c2041c083000a 0xed47f28e530316 0x1a8c37380011d26 0x16641258014811b) (w 0x404c0498868802b 0x20c0d381ad0366 0x10c2041c0050dce 0x30242b987e51502))) (q (q (w 0x106435186e70e72 0xf1c00a40b78c22 0x3ec443808d2022 0x225442e86e7016e) (w 0x1400180450002 0x6dc049883c802b 0x217400a81a71672 0x5600286e70106)) (q (w 0x5600a8d9f0009 0x357480281a70129 0x418c60489250e6a 0x106435186e701f6) (w 0x2442041c00112c2 0x2244308808306ea 0x11400a87e312c2 0x5600280010006)))) (q (q (q (w 0x257425d850910c9 0xc1a18e7b10de 0x21d483a897a8107 0x1a6c70c89ac811b) (w 0x24607380fb0122 0xdbc2a580d1108d 0x1064377809110fa 0x246000808d0c22)) (q (w 0x41d407d90631261 0x21f404788688127 0x234048809310ee 0x23c3a2408d8002) (w 0x246000897512f6 0x149465e8411124d 0x3624498836f0a96 0x11c2e2881a8127))) (q (q (w 0x106425d898112e6 0x18ac04740478c22 0x11a047c4bb00c6 0x23c4c080270692) (w 0x1409180910126 0x8fa013c005011a 0xeec023c10f0ae6 0x21f4434836f0a96)) (q (w 0x14940a0408d8122 0x3624424808f80f6 0x6b40d981b1011a 0x20c4858027034e) (w 0x61a013c005002a 0x12ec0d688650156 0x2362a586110832 0x66c40c8e710ce1)))))) (q (q (q (q (q (w 0x1fac350863f0c7a 0x6cc2d480631572 0x2344338d891212 0x152c08785750aee) (w 0x24742d884bb0c22 0x20c0138917122a 0x5400280011216 0x3954738811e804f)) (q (w 0x18fc52c88191a2e 0x1fac33a869f0d42 0x18c55c8d4d0fca 0x6b41b7854b0b52) (w 0x21bc4ae84bb0c22 0xc1a1893312aa 0x172041c0050002 0x21d44bd80e70a96))) (q (q (w 0x42945bd405d8002 0xc8c11f80f10396 0x25cc2e290510ae6 0xed420c8317129a) (w 0x36e4046409181a2 0x12ec18b80d10122 0x7c2048c0e70c22 0x19542528d3901e2)) (q (w 0x37cc3438e931cb2 0x24c448f808c8127 0x25344c08052811b 0x2192029c6110976) (w 0xd8c029854b169e 0xc5c0738091011a 0xa942f740538976 0x39547388a591032)))) (q (q (q (w 0x18f43f287eb0aee 0x43c33a86a10c7e 0x18c1f98ab90b52 0x20bc43e836f0a96) (w 0x17420c861100a6 0xed402340538976 0x21f4434836f0a96 0x69c0d681b3201a)) (q (w 0x2192023c00100a6 0x6b42a58a9b209e 0x9c023800480a7 0x1552023c0150106) (w 0x14292810b07f6 0x2222013c027008e 0x7bc449834101a2 0x225c44587390022))) (q (q (w 0x34f410e80fb0976 0x444a86110832 0x1761dd8786808f 0x2ce40db86ef107a) (w 0x11e0238063834e 0xffc2b988bb1d25 0x171429f862f20a2 0x34444981ef0c6e)) (q (w 0x184420c84bb1116 0x221c3778001112a 0x34c7184083808e 0x3e42aa80ad003a) (w 0x353404b80f101ea 0xfcc04188890b02 0x106425d88971116 0x221c00088950c22))))) (q (q (q (q (w 0x14001888f008e 0xd2c33184288107 0xd1c1c8859905b2 0x236170823f07d2) (w 0x6dc37783b5107a 0x221c04181a71672 0x223c0028001008e 0x20f2023c89d0006)) (q (w 0x151c0148ecd011e 0x222444b888b113a 0xd02014c85d1b12 0x362041c4bb197a) (w 0x2a740a380f100be 0x20c01485250e72 0x184420c84bb112e 0x22742c08001112a))) (q (q (w 0xa642e8d891112 0xa40d3808f1835 0xa642e8d891112 0xbd417b84910131) (w 0x2fac1e3810b0d0e 0x13ca047c0010ae6 0x1f943f58b7f1032 0xfcc0698a9d0b4e)) (q (w 0x24630884190976 0x2440d381051835 0x23c08785470a4a 0x22242c08029110e) (w 0x225c023885d1b12 0x223c44a889d1116 0x140008003004e 0x1bbc3c34027802a)))) (q (q (q (w 0x6a41d08925109e 0x400c5019063034e 0x39c000896101f6 0xe9c392402986de) (w 0x20045d8812b09a6 0x86439a87b31446 0x19540898ba10da6 0x1b8c07886870d3a)) (q (w 0x1bbc1da83231d26 0xdbc308841901ce 0x3c32640478ae6 0x94c14c8b5f07b2) (w 0x80c03b80870d0e 0x1554503825f05ae 0x3c4427800108d2 0x249418190630522))) (q (q (w 0x258c49b8573008e 0x2584308841901ce 0x140401489110002 0x1f8c4a88891002a) (w 0x3e01380050006 0x106400085c50125 0x257a023c3b50dde 0x1844492804701a2)) (q (w 0xa4488800112c2 0xcbc17189d6808f 0x41141e38c530eee 0x20476a846d01e2) (w 0x106449b804720c6 0x244400089610c22 0x54280800f0052 0xc3f189511122)))))))) (q (w 0x232007c027000a 0x249442786ef076a 0x3c0d381ab0352 0x224428080291222) (w 0x5401387e312a2 0x3e00280010006 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1761333),(2,2031669),(3,1153058958997176519),(5,1026901535856230416),(6,120407060521012),(7,15033663541),(8,1393940871913669998426669622213717331005521945),(9,15101255837),(11,8191075030988949168180),(12,14631420108),(13,9798992004),(15,127555161342088),(16,1657384043480408143),(17,32644834412686027648270368),(23,846779399837942238964418281493),(24,8560320695475333308549),(28,2329668603827814026826704706598816860302186531588074151940),(29,623991905946996018479191326856),(32,15033639008),(33,1139536614303391894),(34,139104932773974),(36,1182071540700742933386845876225243530068697110),(37,74958012966049528179564569),(39,67706708807876915510706309),(41,1393938149488601418805397592950008511367192601),(42,15369773261),(44,4772805943722291248154973261312349167436603417),(45,589389830844690020983135183968880331849753),(46,140750441676945),(48,10330613544186575724551),(49,9187181163577755271193),(51,1477237856945709061),(55,9335079406134445023319),(56,9731907719),(57,12953264180),(58,140754468397108),(60,1117011465582354569),(61,10268844169),(62,139103321694260),(63,129757876101284),(65,2535563673064632922942969888546848),(68,136349240926345),(75,11419163622717781588658078043660166617554735013910),(77,108313439338637),(78,1315106069726666773),(80,539804727765020336780639010951),(84,1873556825593995332),(86,11419163621355655159412665086303890478336007356422),(88,8539917013045674703705553915543568),(89,11419163622717781568395477596331033579901898104857),(90,563006585048571949),(91,76473745033098096428711958),(93,869285998554652808),(94,932339691604361358),(96,973113962778582677484191727660),(98,187088926685413615834819959424995753249742342515269655),(104,16711983297),(106,17181450397),(109,15369429044),(110,87971199107217),(119,15237402456538739040278),(121,12483674284),(129,4103783587766372556386595032827609626825998384),(131,56992800418123987571911604546975088644),(135,37782732329137192953372732),(136,15385147564608570490916),(137,37782732320128344095424534),(138,11419163621354491496672001185641849551625830760473),(139,125909048418501),(144,8264920555728076341381),(148,100615448461398),(159,1040454673654874287),(162,623988277804234892915537707061),(163,436900845264011281),(168,128103373414452),(173,1020090702294815356998461366294),(176,74958713946813085698719769),(177,139104932602013),(180,1387141674270367780),(186,1711436584052023349),(189,103915527053364),(193,515036255462052825211459403909),(194,7637731257222756966536),(199,76171514123195423579414624),(206,3579078225696647258134),(236,106115557081140),(238,1013428673683005576),(241,788217905451991176),(243,120959433736244),(246,1031422182813835316),(249,11363757335096324431892),(253,1315079681447600132),(254,1315106069726666756),(255,1315106070263537668),(256,11611185204),(259,11074052148),(260,15369281588),(261,15369281669),(262,16711983319),(264,8560320698770512724020),(265,13577299091390221377581),(266,11946721332),(267,139104865722574),(271,3800277004653611393031),(272,1324087980348203017),(274,12282355879),(275,11745419399),(276,15503581351),(277,12282290311),(279,15503515783),(282,76170739314895133405356118),(283,12953460911),(284,932335293356351540),(285,8560325178182092259462),(286,9298023809294114586677),(287,1121518365959504032),(288,12953296948),(290,10810269444492654731308),(292,96768164659336),(294,1044931881714614408),(295,127554490237064),(297,127555161325704),(298,103366039732276),(301,12618689956779578343446),(304,614056042254798264937369534496),(305,12819292332),(306,7261652340915469336238160289218630),(307,15100780697),(308,15385327720138739064892),(309,125908712800453),(311,126458535805143),(314,3568538477255042852988783921808678113652244500),(315,99143871261569239900356678),(316,14430027926),(318,4612172460519565484112),(320,15503990999),(322,126034501461787381667758092),(323,7464679434332534743496792824184848),(329,8117418667880270241946),(331,139100905914420),(339,139104127590591),(341,138001595465780),(345,42540427933792314681414532177884479520),(347,12617809972),(351,96717644530288697423372305),(356,140752387948716),(359,1135044010329170076),(360,11879702673),(361,31435023104301719850500113),(363,11879686289),(365,12953460881),(367,10268893316),(372,4612122919274396745760),(373,4611978784842451255318),(374,12282388532),(376,12550823988),(377,12013690932),(383,7464189208867719813356481008910384),(384,97868213100596),(387,3837359668177186357280),(390,103365100068916),(391,9298023808194401632309),(392,139100905775156),(393,139100905906228),(394,103366375276596),(397,1585320401322909713),(400,12617556020),(402,3837359667077674434568),(405,7047507517102942773384),(413,16711950493),(414,140752388104349),(417,14362550358),(418,9335174023511216209973),(420,16711983257),(422,14057162137485802512482),(423,1000349550337225756706098249781),(424,138548733771828),(428,10268778631),(431,69288544843963920460381197706117611549),(440,1711436584051908637),(441,1540298698364862486),(442,1139547609956278368),(445,95669055627316),(446,95668518756404),(449,932349587208978577),(450,139103523315764),(454,262470492037476332793661702193),(455,15235055668),(458,118208037281844),(459,1139542110049198132),(462,140750441553972),(467,13245257698063986384973),(470,1153060609606402205),(472,86321730314292),(479,106115154427956),(480,1564844),(486,138004749852849),(492,16712016101),(494,7010555477762455486575),(495,16779059393),(497,9445858971761623122092),(502,1261037034399776773),(503,1010270297069634516180458315824),(507,15638257893),(508,124832438029156795909070902),(510,16845865012),(520,16711983320),(526,15237479035876695269455),(527,3837386685925652897799),(528,9445732870972190982304),(529,990887586070405172),(530,999917328870793351),(533,569517103203430547493825347719),(534,16712007833),(535,1031445275578392782),(536,139104932839644),(538,968387180119597189),(541,8191178613780580016260),(542,11678228532),(550,15053020595190753755202),(554,15101255830),(556,15436906601),(558,6287762397439232959580875475959812),(559,11806479192864682352657),(562,1459221260285812740),(564,12282331286),(568,563005485268607005),(573,4612149944720518840380),(574,14430085273),(577,6567603896825649266740),(580,15504023685),(585,37729248601662889456951356275126534067385367281689),(588,118757994471575),(589,77380476863323092781605009),(590,16979828788),(591,9335097462319832473652),(593,15436669071),(598,1585320400987480096),(609,123709689569425),(621,1139536060789006388),(624,6247229765882061438279230744109062),(625,1062975421308510260),(637,125908578656389),(640,138555176222816),(642,140752925188311),(646,8191223667918795579534),(648,10268844167),(659,16980386007),(665,2924887),(669,262472305979671133941301526556),(681,623988277804234894565610455093),(682,12282151044),(685,14832746653),(686,12617670708),(695,1711473419906539573),(701,1576312102623821902),(708,1029998151617980629241661956118),(710,14967038156),(711,16845668404),(713,779210707002597511),(721,12618644919139875610694),(722,14161313844),(725,292766962805800977),(730,936844940499099788),(737,118756450803764),(739,16913375373),(741,15436906723),(743,119998505633616957727252489),(744,138546787024920),(749,120960775659572),(750,11007057972),(757,62568405139633267394355333),(758,4612140935872332218436),(761,13208337187766832455727),(766,923341288442667153),(768,1008892088639037473),(769,1008889889078911009),(778,124258908332084),(783,8486502191234995634310),(784,1044961020786016308),(786,15089999660526313381934),(788,1139536065151549495),(790,12102181084232870838297),(791,32644834507279763107266628),(793,14497120349),(801,114861087508177387602190381),(804,8560185563295243337863),(809,138554371571884),(817,131407076245678),(820,12102055019727188385871),(823,4612172460519565484064),(831,529881862755798829027230777409),(841,1116978479695929377),(843,17181909145),(851,5030582340307975767467114293887001),(857,14020088499305101885472),(862,8215069155850231644273202386100230),(867,141303955112000),(868,1612345298226176079),(873,124825649627337670324174870),(876,10268885137),(878,9799082121),(891,990895282651799686),(894,1044961022799544372),(895,1044962122311000199),(896,1769950938648330244),(897,1000349247404609903721661693974),(900,1751958533056086060),(901,1823994134176776196),(902,7084301905715446415414),(903,1842008532686258180),(909,31435023104301719850500104),(920,1040454674124636335),(921,876646),(924,3800466180030907809814),(926,3514649),(927,3547417),(928,137454121574547),(930,136896043286552),(938,3252517),(940,3350821),(942,3252519),(944,4612122919274396909628),(945,14352044320389790793794),(946,14499618272979467206722),(947,1783483730447679532),(949,1819512527466643500),(950,1842030525603495980),(951,14942340130748496445506),(960,3547445),(961,128107601871013),(966,3547447),(967,3252549),(970,3910993502292410744876),(971,131406673617037),(972,10268852361),(978,3547457),(982,3318111),(984,7261412156064148412021915855044654),(988,3481929),(989,1616849446199934984),(991,15385147558008749203492),(993,15385147558008749203476),(994,8032775075258761363973471954550844),(996,37782916796576828725100569),(997,67706893275317652606222388),(1002,3514711),(1009,15033171992),(1015,936843840786145416),(1017,15503646898),(1022,2924897),(1026,3481959),(1030,15503581329),(1036,3481969),(1040,1139536614907412685),(1044,136354073264332),(1047,548888),(1050,69521425950599287017889927),(1052,1031410636062523525),(1055,3800484194429417340950),(1056,126038781498267985022550068),(1059,623990696836375635158917971992),(1061,140754468700333),(1067,435607954788752551008007783663477574541318),(1071,13577290084189959757871),(1072,1441187618913198097),(1073,87971199107218),(1074,12987070831176628543513),(1078,1585335794820947993),(1100,1387177408666705956),(1111,15906668685),(1117,16846127300),(1119,1657393389127606289),(1129,563000535318634528),(1130,139102650925213),(1141,12282208403),(1145,1261038133911388167),(1151,139101174472756),(1155,37782658542159796791320601),(1157,1491011),(1158,4612140919377509883912),(1178,14093623365),(1184,15089828501747556081668),(1186,1135030266232430748),(1189,136349240836228),(1219,1540287703718486098),(1226,1657385142991847469),(1227,3416421),(1230,28412966809682178847457288),(1233,3383639),(1236,3383607),(1239,3416445),(1240,15385471835326814920796),(1245,3984965147614998175761),(1246,84628386433217747979804692),(1248,26297162157915840696205332),(1250,3579082717201176887313),(1253,106113879220276),(1254,1396149973036736534),(1256,1761433),(1261,139104932954332),(1266,136350247157824),(1268,141303955292224),(1269,32040039506532928642973762),(1272,1040449725517127830),(1278,436900845264027665),(1279,17247993920),(1283,12282380438),(1286,3514721),(1287,67707446749699107198189704),(1290,29319845686888028522807328),(1292,140754468831420),(1295,13135072629580605579300),(1301,16912449632),(1302,3023207),(1305,262470492037476332793191841836),(1308,14765711513),(1316,1044962122310688903),(1320,1585335794821341216),(1321,16980582632),(1324,3383655),(1326,65286606413638293768339473),(1327,9335052421375286984858),(1329,16980385980),(1334,215421214167891416914290016281),(1343,1855518784765788192),(1345,3121495),(1346,2810167),(1348,84628017399257081986621460),(1354,7637744768020833730696),(1355,3449161),(1356,2892105),(1357,31435650392705809076453384),(1358,31435650401713008331194376),(1360,1711436586065240109),(1363,3800466180031243804754),(1364,1612345298226176038),(1376,1026920778988101686),(1377,4612122911576070422557),(1379,193520556802080),(1380,1585320401322909721),(1384,4694451154981720122096879808084199672020934678),(1386,7674638264415596716168),(1388,37783433354935644885319712),(1392,1711436586065338413),(1398,12617924660),(1401,1711471770639220828),(1408,31435650392705808942235656),(1409,1477237858892300356),(1411,14610298737421724516418),(1418,32644834489262066062721056),(1419,96718677692073663508422681),(1422,14765719621),(1424,1794205),(1428,16711950460),(1435,9335097462319832473764),(1436,864776896871931929),(1441,3449113),(1442,1585388571379376153),(1443,19647258394216945212899348),(1444,64684246671375854973673606),(1445,140754468847806),(1452,31434653998279611327324168),(1457,14497276100),(1458,16712007895),(1461,11806479192864883712025),(1462,16711950529),(1465,168797668150216573936684183444274720972806),(1469,257515709270439689015296950280),(1470,32644834507279762436161544),(1471,15237479035876493942822),(1474,3579082731498989207584),(1478,1711436586065633340),(1486,886468435123296013548869959702),(1491,77380034145969475148890263),(1497,257522661221262924919569956886),(1498,1135012671898640540),(1500,140754267127919),(1503,5756059726129482072092),(1507,16980582625),(1509,9150575964640159064221),(1518,14942159953224739758086),(1526,1612349146651205719),(1529,126035128867289459990429732),(1530,1477237858892283912),(1532,17181909207),(1533,140754468716734),(1536,14647012062339038109700),(1537,11843201538727830822919),(1540,1022615852926019911180568018966),(1542,3023129),(1552,19949194611137382822494212),(1553,88514981232656),(1556,1153060609472446652),(1558,1139537714419056815),(1561,8191322747111268819079),(1565,140754468454511),(1567,208915598762076),(1569,136353871487108),(1578,13208337187768711766095),(1580,29319845686869884097708052),(1584,14765711556),(1592,16711868609),(1593,9298167939327409668252),(1599,1540287703248216083),(1602,31435023095294520595759112),(1603,126035128849273411609174061),(1608,125358822801540),(1609,436896997912608790),(1612,1026940576305135822),(1614,591802740230241978953385951254),(1625,56826646987983072070380302455355416580),(1630,4612140935322240778272),(1637,13134644787616005505101),(1638,130307430326404),(1639,180326886932547),(1640,11437445232199360462895),(1643,14563328024),(1645,1071980421272051902),(1648,14020088513050138124341),(1652,193520556818524),(1655,136903694188640),(1660,16711950489),(1671,13577290084191100739601),(1673,13208364209916567371863),(1675,196819494387791),(1680,118761685516441),(1692,272378244514564324466885181462),(1694,31435871731111196889497625),(1696,1126036810940031166),(1698,1477237857079992337),(1700,1603340847884836900),(1701,4612122917624860639254),(1702,563003284903133216),(1704,1126026915805282482),(1708,137455665397953),(1715,1153043561941565590),(1721,140753462108350),(1722,1139548160517439645),(1726,118757793144968),(1732,16711688345),(1733,16712007873),(1734,32040076422541273222185026),(1747,130307430326444),(1748,16980582616),(1751,1040453574143393927),(1756,138553766576195),(1757,1261061223655587857),(1764,14765719699),(1765,1540287703248683030),(1772,138554371571901),(1776,1914090322020401200),(1778,463924094242054211),(1792,972861641278586896),(1793,15237433991081979469849),(1797,15385147558008279416877),(1798,16040902799),(1799,84122707042440),(1800,2040033),(1802,136899466543240),(1803,125358017388679),(1806,1585335794820972573),(1807,76170886956403917052772485),(1809,16644825292),(1811,137454457438383),(1817,12101532540046865457220),(1818,684615317376630808),(1820,2150098845719558013830939430526982),(1825,119687567288493311217205314),(1835,13208364209916567281715),(1836,1126036812013772990),(1837,1477237308465479748),(1846,1396207697397170198),(1850,14647106643980540108804),(1864,59489890207579535826670932935758250000),(1880,126454038601752),(1884,136899936329878),(1885,14020088505352482988085),(1889,309517653216830649460676886550),(1891,1787965337627672585),(1893,8377269058707474375088808988762134),(1898,423386195876323335),(1902,13208945174268498190406),(1906,140754468593857),(1926,139104932823228),(1928,136349105725449),(1929,136349710737540),(1930,1117016417277452433),(1931,111527465611576749402406934),(1932,136354543165644),(1935,1873554075674099734),(1942,138554371514557),(1946,3023169),(1947,1139547610224754860),(1954,255944016192933682284735817875106930245337399871873046),(1957,13208337187768711438383),(1961,122113314174702019078783005),(1962,16778911919),(1971,9224407986827613700246),(1975,1135007721545826428),(1980,89162190343223924555874370),(1982,1441205211435089937),(1983,125908847091845),(1996,33249445004549917436936224),(2000,126456722956352),(2003,16644866153),(2008,16644882537),(2013,122113314174702019548717088),(2026,124807321936022),(2029,11990861065210066034732),(2030,1261043631469543441),(2032,139102717714579),(2033,116011228913830),(2036,126035128867289459990233148),(2042,1139536614974398628),(2044,1657381842846064677),(2049,26296350433634148407255060),(2054,8486204919017993150497),(2055,1585320400316006429),(2058,119988322697587809748828164),(2059,122113314174702019414515744),(2062,1153027620231053345),(2064,1010265461440143036156815343645),(2066,53171269989667405922270528087676682269),(2067,202317321011297),(2069,99143871166988698312605766),(2070,446468079780833630306850659425438015209538),(2073,15089733919008555704326),(2074,93702598165046504173256710),(2079,435607954788752551008007783661828038639622),(2081,1022571721747150195295640870967),(2086,12101532542245418876933),(2090,71115847932763770206471923401461334045),(2094,209464146591841),(2099,8191210155471317213326),(2102,927853683961716870),(2103,1711436584253612092),(2110,1261025489527685125),(2114,139104060407996),(2118,1010196854899879905402200621122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x564398d89124d 0x3e0078e110009 0x21ba013cb290009 0x1144ae40298686) (w 0x25ec0b18928808f 0x27a406a40778002 0x19ac1e08bb88103 0x106425d8c091026)) (q (w 0x11a448440878d46 0x21e04380f101f6 0x18d4043869710d1 0x3e842b689db1096) (w 0x27a404089251262 0x11c007800100ee 0x116203bc003000a 0x2d2c32a8f99068a))) (q (q (w 0x1fc43d283d30742 0xd542b986350b4e 0x1b9c786843113b6 0x6e400083cb0976) (w 0x3f843cc8d7c8103 0x15b404088750a4a 0x206000896112f6 0x3e62043c0fb016d)) (q (w 0x15cc31a83c91876 0x1b9c21889db075a 0x20430884bb0d46 0x6e4002800f0ada) (w 0x3b744af408d80ee 0xf041a288051696 0x15cc07d84fd0fa6 0x1b9c218884b1222)))) (q (q (q (w 0x2341ba84190c22 0x1dc04083cb0ada 0xc0028047001e 0x1b8c3cb80a0811b) (w 0xf0437b82d103c6 0x6fc590830f0592 0x6423a84ec811f 0x22c3f782d7152a)) (q (w 0x126c34286ab011e 0xaea045c1bf1642 0xb440f180a10f2e 0x6fc1e0906701e6) (w 0x23e0df8593013e 0xdc048c1210289 0x6fc6e4801b09de 0x24e05c9066806f))) (q (q (w 0x7c1468553061e 0x29b434883a1049e 0x23c37b8355006e 0x2c8442d81bf0116) (w 0x8642b9805f00d6 0x3ec69e87390e36 0x6e41e58001123a 0x20425d86110832)) (q (w 0x3c001804700ee 0x256002808d0a02 0x24204ccf6f0875 0x6fc04c8091810a) (w 0x15cc02f806b10b6 0x6e41e587390e36 0x1dc04086110832 0x12ec0078003008e))))) (q (q (q (q (w 0x254002808d0a02 0xc1c06289728133 0x1a3427683ff081e 0x3c42aa8a070d0e) (w 0x26044a680950132 0x20430884190372 0x3c001804700ee 0x25604680050a02)) (q (w 0xaf40d0816d1529 0x166405281bf0742 0x1c2c3878fbb07de 0x206442d8c7f1606) (w 0x1ac3d289a3152e 0x1fac02f806500d2 0x122c3f887e50fd2 0x156c5648325170a))) (q (q (w 0x106430880950a7e 0x25344c085010372 0x11c0078081011a 0x1a603b8003000a) (w 0x15cc046c56d0861 0x19541e08b4a812b 0x212c31a88130cd6 0x1a8c37389db1812)) (q (w 0x15b420c86110976 0xc644fe8e908133 0x268c52c8b7f152e 0x12ec30887e50fd2) (w 0x16d475c86028143 0x166400c8479090e 0x15b44ed81a71642 0x2ae35186e7075a)))) (q (q (q (w 0x2342b980a10b4e 0x28604c80f10976 0x396c26980250e01 0xfe454b89870eb6) (w 0xfc3f287e91346 0x184420c8a9d0b4e 0x2ac04640b78976 0x3c40508095016e)) (q (w 0x11c040882f0132 0x1a43f18005001e 0x4ea03bc0770006 0x14940de80818932) (w 0x1a403b887d011b 0x9e0138005001e 0x3c034c6ef01a9 0xc002892300ef))) (q (q (w 0x103c0188e1e812b 0x1b1c06a40318416 0xb4a04cc0011252 0xa4c18740a1836e) (w 0x1c436e86f70296 0x22e24d808b0d56 0x372436e808f006d 0x24c2a940379642)) (q (w 0xb5c37b823d01e6 0x2c8400f808f05a2 0x382c4d884e08127 0x1ed41aa84ed0f02) (w 0x110c37b84d90f7a 0x24c02f80710dba 0x404580370d22 0x242c01386af001e)))))) (q (q (q (q (q (w 0x2d240d14037800a 0x23c0c283c1017a 0xe840774071814a 0x110c0a587b30342) (w 0x294038805f0dba 0x156c01b4071862e 0x308c038892b0022 0x28410c821d1092)) (q (w 0x107c20c84bb1766 0x242c0348fa11642 0xc18b82e501f6 0x26409181590002) (w 0x15cc0138005001e 0x70411f4011812a 0x15cc1dd8005001e 0x1c620c80a0806f))) (q (q (w 0x3c44a0801d0aa9 0x2a6c2a3844d00e2 0x106401381b700d6 0x1b74048870c80e3) (w 0x24c34884e88157 0x404580ab1fc6 0x242447586dd078e 0x3cc0b681e28117)) (q (w 0x2940c281a120ce 0x308c36e808b0ab6 0xf1c47580711092 0x247c4958fa11212) (w 0x1abc0ac8001006e 0x1400780270132 0x2542bb85750ae6 0x162008c4bb0022)))) (q (q (q (w 0x1f543dc8819204e 0x106407d84fd0fa6 0x2dc39c40378c22 0x1c603b800480b3) (w 0x166415e8197141d 0x2ac04581030666 0x33a429f85470a82 0x268c3dc88190fca)) (q (w 0x3e8449586af0fa6 0x23ac36e83c70002 0x4842aa40779212 0x1dc27e80f108d2) (w 0x6dc42488eb0dba 0xdc02c8909034e 0x446f280710832 0x3c01380950132))) (q (q (w 0x2492008c4bb000a 0x14007801100d2 0x9dc7ed81148023 0x105c32b80210426) (w 0x1ef440f854113d6 0x255c499805b0106 0xd946a684bb0c22 0x1acc17f40378372)) (q (w 0x1e743d089af1032 0x1c60dc82cb10c2 0x241a03bc1290aa9 0x254c041c5530a7e) (w 0x1dc04288390242 0x1c442681bf0dba 0x24cc1e586af11d6 0xd946a6861112ae))))) (q (q (q (q (w 0x255401b890f0372 0x56401380110002 0xde0028003001e 0x1dc36e8337009d) (w 0xa7c16388eb0f2a 0x6fc58b83d7121e 0x21343f887a500b6 0x12ec01b81470b4e)) (q (w 0x4499895712aa 0x9c1b2800f000a 0xde00180110372 0x400c80b8c032065) (w 0x2d0c030404f86ca 0x3a4819879f1282 0x6a02dc5ab10c2 0x25aa030c5550232))) (q (q (w 0x21441c81210106 0x214c0df86dd00c2 0x13c48a88eb00b6 0x25d46a6876f089a) (w 0x3c0028001127e 0x9c1b283cb0d5e 0x15dc2ba80110372 0x3e4056404f806e)) (q (w 0x15ba02dc09701ea 0x2d140184071a0ba 0x1ee41ec80610fd6 0x242c6678db911d6) (w 0x12ec6a6807100b6 0x1abc00780050c22 0x6e401383650796 0x13e0088037009e)))) (q (q (q (w 0x15540df86dd0241 0x3ec48a88eb08d2 0x25d4429804901e2 0x3c0028001127e) (w 0xba40a38d4d006e 0x441b281b9009e 0x3ec02c4049804e 0x1b7404840598e72)) (q (w 0x3c0df88eb00c2 0x16202dc0270d5e 0xdc02780491bca 0x405a01bc0110372) (w 0x384821870b0f36 0x29b420f865701d2 0x24dc1b280b32006 0x2584308841912c6))) (q (q (w 0x156c01840498002 0x3634475848b00c2 0x178a018c963126e 0x3c4105840f1faa) (w 0x23ac1e3811300c2 0x244435783d90062 0x258400189510092 0x441b280050002)) (q (w 0xc601b800f004e 0x1b24010ca2d0041 0x2964132404f8c22 0x2b64078882b0742) (w 0x363434f811320de 0x257c2e28637009e 0x15cc30884190062 0xc4a880491222))))))) (q (q (q (q (q (q (w 0x44b0893712c6 0x9c0088365000a 0x17ac0304031806e 0x2c8447581bf0032) (w 0x8c15e82cb109e 0x1de23184b50c7a 0x3c02489110062 0x2544013801106ca)) (q (w 0xdc4b086110006 0x110a018c0050002 0x1ddc3d981f3024e 0x2cc25786570da6) (w 0x126308841901f6 0x2940f1906701e5 0x156c09080850107 0x1b741e3805b00c2))) (q (q (w 0x180c024891111d6 0x3c2b98031034e 0x9c00883cb0246 0x24dc002800112c2) (w 0xdc001895112c6 0x3a407081068063 0x24dc07d900309fa 0x3c44ce404992c6)) (q (w 0x178c70f8fd500be 0x22e1ec820b081e 0x14ec6598a831d75 0x22c4af8637009e) (w 0x23ac1e38061003a 0x24dc357800f02b2 0x3b54024891112c6 0x44b084190062)))) (q (q (q (w 0x9c1b2800312a2 0x22e00280370022 0x2a843328e5709c1 0x20141eb8ce1171a) (w 0x1f4c3d28781135e 0x13444c387d70f9e 0x3b5430883650d3e 0x24403b808a8123)) (q (w 0x3c76a80491222 0x184420c893706ca 0x1400089610062 0xc4a880270022) (w 0x2d42324049806e 0xe422184410f5e 0x5a41e781272066 0x20644e683ed03e6))) (q (q (w 0x1cfc3c089af0f72 0x1f5c3e787d30f1a 0xd9407d841f09fa 0x20a01cc6110832) (w 0x156c09080850b32 0xf1c02d80610dba 0x180c01c891111d6 0x3c0188049034e)) (q (w 0x9c00883cb0246 0x24dc002800112c2 0xc01b895112c6 0xc6377833c8023) (w 0xde000808d10e9 0x14046803110d1 0x14fc02d883a8063 0x405c2d482cb10ce))))) (q (q (q (q (w 0x1ee43d287eb07ae 0x1dbc3c7902b0f7a 0x15d44178d4d1c86 0xc41b283cb0aee) (w 0x3ac443b80270ae6 0xdc20c85250002 0x12ec002800f0052 0xe600180110fc6)) (q (w 0x382c66881751465 0x1ef43da878d135e 0x15d4721878f2056 0x12617284190aee) (w 0x3aec41580b11061 0x12ec41780490c7a 0x18436e88388093 0x167c024886711d6))) (q (q (w 0x9c01c81bb0c06 0x3c2b98031006e 0x1f8c0008eb110ee 0x149443980030052) (w 0x219a01cc011000a 0x1a8402d8ad90746 0x14fc165838d1076 0x20bc35788470046)) (q (w 0xd941e585770aea 0x3ac443b85730062 0x173425d85250002 0x9c2f684010c6e) (w 0xa401b85c50832 0xc3f18005001e 0x882030c0390022 0x2aa474884430cb2)))) (q (q (q (w 0x268c52c8a9717da 0x167c75d882b1062 0x18dc25d84190376 0x390c3ae806100ef) (w 0xe42e285ed0802 0x149443b8eb10832 0x1401b882f0002 0xc01487e30062)) (q (w 0x9c00780110ae6 0xb1c04e88988073 0x405c13a85f30752 0x1e0452c83d307ae) (w 0x40ac3de87b30f4a 0x1e4c3b783650832 0x390c3aa878f0eca 0xd942bb85751a9a))) (q (q (w 0x9fc04e40618976 0x26bc3e187bf1d76 0x1d543c7902b0f6a 0x2e72041c3651c86) (w 0x1d6c0368221007e 0xb0416380c10e3a 0x2c0c22186730806 0x268c52c8a971032)) (q (w 0x20ac41888330f02 0x20c31e8ebb106e 0x1840dd859f0092 0xfe41784190976) (w 0x17b465e83ff0c65 0x1261b285c50832 0x1242008f7900ed 0x20bc01f85c50bda)))))) (q (q (q (q (q (w 0x184403886110832 0xf2c00280370072 0xc01487e30062 0x9c00780110ae6) (w 0xe603488688063 0x268c0b4802f0609 0xb943de87b30f02 0x26540fe8168805f)) (q (w 0x107432b87771026 0x1ea43d787630eb2 0x2c0c221902b004a 0x56402d8867005e) (w 0xf2c20c8877105e 0x151c29f84bb0ec2 0x51c41d8875021e 0x4758803906ca))) (q (q (w 0xc3f180290062 0x14292800f004e 0xd3c38140258022 0xb94583876f1cea) (w 0x2d4433804f080a 0x16c2e286370bda 0x20bc0a3883b004a 0x1d841e5841910ee)) (q (w 0x43c2a3853f0976 0x21d4758803906ca 0x1f8c01480310002 0x149400780270006) (w 0x2a9a012c011000a 0x13bc275853f099e 0x542e285ed07fe 0xbe3a284190822)))) (q (q (q (w 0x380201cc41110e5 0x5640a380390f32 0x2c742f640399b92 0x106429f80390b8a) (w 0xbc1b28037021e 0x9c014800f000a 0xc400180110fc6 0xcec0024003804a)) (q (w 0xf72001c00f0006 0x106441f8d390432 0x3b2c07740058b8a 0x46112832c801f) (w 0x9637883bb1ae5 0xe32013cdaf0035 0xbe335866d095e 0x3dfc08b84250035))) (q (q (w 0x2b52018c4d504d6 0x151c846403785a2 0xc1888d748073 0x17840a88248807f) (w 0x1b943618397055a 0x8241e08e2317f6 0xd2400182970626 0xadc1c7858f1fea)) (q (w 0xc1a880030412 0x8bc524824c8093 0x1574524801a80b7 0x1bf423f8dd90076) (w 0x17241fb807f0912 0x3542030c0030412 0xc179830d0d7e 0x1c600180da80db))))) (q (q (q (q (w 0x13542078117004d 0x1de06181e0804f 0x310a041c20d1309 0x2862021c04309f6) (w 0x9e2042cbfb054e 0x252c41a82ad0c92 0x3d5437285d91886 0x3cc1e08c611efe)) (q (w 0x82426a86470d82 0x22e00186a3041a 0x22c2f284e52109 0x3fd42c68043010a) (w 0xc3412a868b05e2 0x20c001820d0412 0x187c02880768087 0x310c26382791ece))) (q (q (w 0x31847bf84530136 0x38341068049085e 0xab42cb83c10dca 0xf047aa86e5042e) (w 0xc4418982970b2e 0x834351859b0086 0x252a021c0030106 0x2cdc03680f30dfe)) (q (w 0xfdc03f84890c2a 0x20c26a80430b92 0x10e001820d0412 0x20c02188ff056d) (w 0x259a021c0030412 0x20c10680430a4e 0x2b2454c8e5a8087 0x13a4275853f07fe)))) (q (q (q (w 0x3d5414b406d8976 0x135c12a8ff51052 0x1a8c036868d0d12 0x152482a406d8006) (w 0x3ec4de8c590e7a 0x82403640778372 0xbc412a406d8006 0x388c398829701e6)) (q (w 0x17241fb8ff5093e 0x166c294806d12f2 0x10c4ad804910f6 0xc4978209130a) (w 0x1e6c39a903e80db 0x3ec420c841f001e 0x246c61680fb12f2 0x1d444d8f190536))) (q (q (w 0x1ba403e8821052e 0x1b44b3856114c6 0x12443d894912fa 0x24bc4c2804312b6) (w 0x82415b406d8006 0x2614036800311fe 0x86402f824e80db 0x184420c8d3d0e36)) (q (w 0x44bd81b90976 0x3ec1ec82090a02 0x34449840758006 0x11c038891d00ea) (w 0x1b4024887d0086 0x1b41ec8a528087 0x15c09e40438086 0xa2400d83590492)))))))) (q (q (q (q (q (q (q (w 0x13ac178839b081e 0x169410a82670bba 0x10c3578523056e 0xec2024c0030412) (w 0x3cb42f140578006 0x10c35783f700fe 0x13b2036c0030412 0xdf47aa826b0ab6)) (q (w 0xc2c785a51642 0x216478986d880eb 0x2b0c14a82cb09c6 0x12ec03a889b0736) (w 0xadc02082f1125e 0x8240248215071e 0xc03980430d5e 0x108c36e80368083))) (q (q (w 0x7342c58563002e 0x10443d40378006 0x1d9c34f8ae08083 0xc340134049960e) (w 0x17241fb806d0dfa 0x1d600189ca804f 0xda03ec3730925 0x6fc0b040838986)) (q (w 0x9540f683551ace 0x9e420980070d0e 0x10410480f10b2e 0x10c35783cb0df6) (w 0x68a003c0031f62 0x6fc621809f0f96 0x20e4065894b0b2e 0x17c0328f111842)))) (q (q (q (w 0x242c098812d20fa 0x6e444d8007062e 0x1e00189670082 0x14fc63083950061) (w 0x1c39f87f11592 0x1bec02089670a0a 0x226c02186af0796 0x82401340078006)) (q (w 0xdac13040278006 0x3ec44bc80070a96 0x10c02081b9004e 0x1434316400792ce) (w 0x165c13c84130946 0x9e7d880f10776 0x85412482e31cd9 0x4c402f8f1105b6))) (q (q (w 0x1e3439f8a97004e 0x6b443287f10fd2 0x24bc03a80611136 0x1abc4b384bb000e) (w 0xc10480410086 0x13ec6218454800f 0x1e4ad80070a2a 0x1ecc3f28a512059)) (q (w 0x106439c8573001e 0xc5c4858fb112f2 0x252a007c4bb12fa 0x194c186828b00b6) (w 0x122403686fd08fe 0x3c2e483f700fe 0x17341e581b90df6 0x3ec10480430d5e))))) (q (q (q (q (w 0xc4b38041000e 0x9e00185dc801f 0x4c41aa8ec70f89 0x37c39f89af056e) (w 0x324c62c87f10fce 0x152c25d8ac71a96 0x24bc03a889b035a 0x242c0218967001e)) (q (w 0x3ec4be8209062e 0x3e0018041000e 0x173a018c0ef14fd 0x4b43b3845d150a) (w 0x1cd41b4813120fa 0xc5c48580ef0062 0x16e20c80fb05d6 0x216478884bf1909))) (q (q (w 0x2f2c2f2842307fe 0x5fc12a85c70d16 0x18600180430d5e 0x58401bcf15006d) (w 0x2c840e1806106aa 0x82444d856300aa 0x10420c800f01f6 0xc4bc8fb1000e)) (q (w 0x29643d886b480ab 0x1cd433b867b09a2 0xc5c4858a891382 0xdac20c80fb05d6) (w 0x18fc0ae828480c3 0x1dac0ff82c706e2 0x1840728bdd0eae 0x1541b58589135e)))) (q (q (q (w 0x107c20c8d3d043a 0x242c2e68fb112f2 0x10c175897d062e 0xc020800701f6) (w 0xb2c32a8de080ab 0x2164303873b097e 0x17c36e80510262 0xa2c108822f049a)) (q (w 0x18d423f8653061a 0xfdc03f806d0dfa 0x10c35780550b92 0x1c02080fb0412) (w 0x2c8401b40518006 0x1440da869310b2 0xde00780410246 0x4c4316805f0175))) (q (q (w 0x336a028c7350f66 0x96c1d086550ae6 0x1444d180ef0da6 0x25e420c8d3d0432) (w 0x14607d84f11f62 0x84423f8a490075 0x17241fb807f0dfa 0x82401380430d5e)) (q (w 0x224124403b8006 0x34f442c821905b6 0x25e402884190352 0x9c44d803b1f62) (w 0x3c01b892f00ea 0xc0208209000e 0x268c54b807c800f 0x1f9c3f287e9135e)))))) (q (q (q (q (q (w 0x3e20c819d1c3a 0x1e00380711235 0xe3c2f084091bb1 0xc02186af0c42) (w 0x1c10483d9056e 0x189401140078006 0x902013c59d0072 0xe7442d40378006)) (q (w 0xc10a403b8006 0x10e0018aec8083 0xbca028c003056d 0xc0fd40558006) (w 0x1c600182ec80db 0x23fa03ac00305e1 0xc188407d8006 0x216001831480ff))) (q (q (w 0x762044c00302f5 0xc14b408b8006 0x2460018394811b 0xc02049c0030555) (w 0xc5df40958006 0x2660018e34812f 0x136a04dc00306f5 0xc24e409d8006)) (q (w 0x29600183be813f 0x120a055c0030ab9 0xc2c740ad8006 0x2ce00185c28163) (w 0xe1205ac0030ba1 0xc1ce40b78006 0x2ee00185da8173 0xd7a00bc003002d)))) (q (q (q (w 0xc21140bd8006 0x1ce0018072817f 0x81a060c00307f9 0xc10040c38006) (w 0x31e0018150818b 0x10f2064c0030641 0xc0f340cb8006 0x33e0018238819b)) (q (w 0x32068c0030f95 0xc420400d8006 0x1e6c39a88568007 0x3560b8814081a7) (w 0x135464880b30192 0x2ce0038a390a32 0x10206bc9d110f5 0x383c42c40d98186))) (q (q (w 0x32400d40db80be 0x30c00d40ab8156 0x332c3fe8a5081bf 0x38e003897081c3) (w 0x3242072c07310f5 0x31402840e78d1a 0x7e168801e81d3 0x1cd410e8e391511)) (q (w 0x3bc69e8031083e 0xc607d84190c1e 0x3ae28e81c91a41 0x202022c04512b5) (w 0x2222040c1c90a46 0x502076c85d00e6 0x394497407980f2 0x3be479885681cb))))) (q (q (q (q (w 0xb4384875100d9 0x35e06b802881eb 0x1c02180c901cd 0x89c7aa842a8193) (w 0x1d406280f3014e 0x10c028810906b2 0xd478940a78156 0x1bc06e81e304a6)) (q (w 0xaf41658859038a 0x168c2764035800e 0x16a432a83ff0a7e 0x2a5c5068bed1cb6) (w 0x1e7c3d189a314b2 0x1be20c84bb0f36 0xf2401a80dd87ae 0x18740538355011a))) (q (q (w 0x24c4b3889b0366 0x13c443d8081013e 0x38c2f483cb01ae 0x169a01ac007016a) (w 0x1cfc3f88ac90af6 0x12ec7a58d1710ae 0x29e0dc8f530f5a 0x1e3439f8cd101dd)) (q (w 0x3d4c5ee80a71012 0x27aa053c1b9043e 0x2b242d3900f0a86 0x1e8c52c8a0d1a2e) (w 0x27c44d80a70f36 0xb8c30684bb0372 0x1354293868f12ce 0x171448585e90b96)))) (q (q (q (w 0x1a8c4be803501c6 0x1c4ad891b130a 0x2f7425b8076814f 0x39e0dc8f53204a) (w 0x3be00381bf0139 0xc407383a100dd 0x28442c80ef1136 0x324c39c84bb0aea)) (q (w 0x106420f89670372 0x13c407d86290c1e 0x25f448d8985014e 0x1c071890b006a) (w 0x28e41378570806b 0x166c66b847d0166 0x21ec01a86af0bd2 0x3ac4b340a792b6))) (q (q (w 0x29e43d895b014e 0x2ce1ad83a307a5 0x3152075c3a5057d 0xe435384170f76) (w 0x36ea01cc97d0a7e 0x1fc4015873f1802 0xe418d89c51602 0x117c075876d0ece)) (q (w 0x2cc4be80af097a 0x26a015c06b0372 0x6c21a81210cc2 0x6fc0688c330dc6) (w 0xe604885970dba 0x21646878f350055 0xf2c31b86fb0072 0xd435785c51216))))))) (q (q (q (q (q (q (w 0x38c307895b1236 0x12a015c0a70b36 0xd4015889b06d6 0xffc23d402b814e) (w 0xdac2748b630a7e 0x4c26a85151136 0xac4b3803501c6 0x30c11d402b92b6)) (q (w 0x12e43d81091e26 0x2460de805710c5 0x24409a861d0095 0x1c43d81bd00f2) (w 0x20443d404b8bd2 0x12c44d847112ce 0x16a025c0e3006a 0x34f410e841f0062))) (q (q (w 0x2d6202dc60f0832 0x106430781b500d6 0xda416380dc80f3 0x352c0708c931466) (w 0x106469e821d0b8a 0x16c1d082eb0c1e 0x38c485803512fa 0xac48d804b01f6)) (q (w 0x16c041896680b7 0x3ec03c88591642 0x38c015804b1236 0x184016901480b7) (w 0x4447f48ccb0092 0x16240278997135e 0x16c44d836b0c6e 0x107c4be85c505d6)))) (q (q (q (w 0x183c20c8d3d043a 0xac025891b01f6 0xb648580e3006a 0x1a4c4b38b210105) (w 0xb401ac1230372 0x12c07d807910b2 0xae071802b1236 0xb600d80930e81)) (q (w 0x4603883c50021 0x98c062832b0109 0x8ac198832d009a 0x1c406c8095005a) (w 0x172c015802d8022 0xae00383cb0bd2 0x197c1148ba70e61 0x1bec06580910792))) (q (q (w 0x12e40680be8093 0xb0408880f51fd1 0x2cc31b836b0c86 0x26bc4cb81ab16d6) (w 0x16e2b1804a809b 0x240c089f120d9 0x22bc666847f02fa 0x15b446a803f00fe)) (q (w 0xac4bc86a3013a 0x26003895b09aa 0x3c444dd89351219 0x1bec31b803910b2) (w 0x259c7d38009130a 0x25c41e584d50026 0x2600380d712b6 0x216403682451ef9))))) (q (q (q (q (w 0x265c52f81830bae 0x740198019098e 0x122c05482730516 0xffc6d38ccd08fe) (w 0x13b48128635115e 0x14fc2a485430d9a 0x4fc04686a312e2 0x259c2cb84d50796)) (q (w 0x1a4c4c28fa70a4e 0x35c004889b0246 0x25e4485897d1236 0x4e003895b0056) (w 0x3164098806517b9 0x6407b86bc8033 0x4c56387f10e7e 0x246c4be890b1ea6))) (q (q (w 0x48c00486931136 0x149c4b384bb01ae 0x27aa009c98512b6 0x169c29f85430cd2) (w 0x2a5c506900f1592 0x12ec009879f0f46 0x242c26a852712ce 0x24349889b12fa)) (q (w 0x35c4c28fa70246 0x1f22009c00712b6 0xdac4b886370a96 0x259a00cc0071136) (w 0x2400980190502 0xac4bc895b01ae 0xf2c04f80488013 0x166c43d802b12f2)))) (q (q (q (w 0x1fa454b8e328027 0x409438584ad080a 0x3f407f81b31ea6 0x1c3a00cc5430a92) (w 0x169c22684f5209a 0x1e8c54b8a0d095a 0x15242a180190f3e 0x3f407f81b30976)) (q (w 0x2fd403380da8033 0x2a5c7a9870b080a 0x16a43f887e90f4a 0x3c407f80fd0032) (w 0x25f44b881b30976 0xb8c81a4019800e 0x2340558043007a 0x28342d385731c4e))) (q (q (w 0x1e6c3d1875f1352 0x760d990250ede 0x216404685110155 0x18e471189bb1c4e) (w 0x25e44b884630a92 0xce003887b0056 0x64649819d0039 0x6cc25d802b12f2)) (q (w 0x242c4be891b0066 0x24c4b88471130a 0x4c44d887b0796 0x4e00380091f4e) (w 0x6607d8e0302b5 0x1e3439f89a31e89 0x3ec3f887e50f4a 0xce6018b72803b)))))) (q (q (q (q (q (w 0xe348128367168e 0x169c81084b10eda 0x641d283a3003a 0x15240dc80fb033a) (w 0x409401980768033 0x152400c859d0aee 0x660dc80fb033a 0x16a450a82c10039)) (q (w 0x3c4464240338372 0xe6277804b07fe 0x234c58a82c115a1 0x1fa425d8637197a) (w 0x261201ec1b9158e 0xe429f803d0ada 0xac4bc897112fa 0x242c48d81b901f6))) (q (q (w 0x13c429484bb1f4e 0x4c091859b0012 0xe9400e4039800e 0x11c400c8ac70066) (w 0x242c25d80391136 0x6e448d897112fa 0x4e00380090026 0x261200cc07b03b9)) (q (w 0x64314885914ba 0x148c0648fa706aa 0x13c448d897110f6 0x1c00989670012) (w 0x22fc6068fdc8033 0xac02d8978803b 0x18a44c2801d10b2 0x3ec009896709e2)))) (q (q (q (w 0x25c400c80091236 0x19540174033800e 0x151434e88190dca 0x1aec5c687a10802) (w 0x26bc0268fe90b16 0x3b0c1d083a50b12 0xbac019889b06d6 0x6407d897d1216)) (q (w 0x18a44c286371f4e 0x4c4b3800909e2 0xd400389711236 0x18a44c2801d10b2) (w 0x4c4b384f112e2 0x2448d801901f6 0x1fcc4bc4009800e 0x26015800900e2))) (q (q (w 0x2ec37289450cc5 0x6240c58093176a 0x36a40a081bd05be 0x41e585250192) (w 0x2470a800919f2 0x4c063842c8027 0x3a479b40138012 0x3d541594019800e)) (q (w 0xae37386a30792 0x66015808d0031 0x27c43886010976 0x443a860d178e) (w 0xae003800910e6 0x324463980cf1931 0x13545b2826f0f06 0x40148cd7005f))))) (q (q (q (q (w 0x3d542ad4029800e 0x1d407984ed0067 0x14402180c50d1a 0xcc06640358182) (w 0x22fc74840338162 0x1ed43e78803102a 0x22401981f50222 0x21741ff803506aa)) (q (w 0xa420c84710bda 0x443a860d0b8a 0x219c01580b510e6 0x2400988710976) (w 0x4e0048e11000e 0x3cc00d8227003d 0x1d402a80c50186 0x89c14480f2803f))) (q (q (w 0x14411d824f04a6 0x40568075003e 0x9e1c68026803f 0x1c0008517005d) (w 0x3ca015c59b0053 0x92403a828905a2 0x6a017c04100a2 0x340df808f002e)) (q (w 0xf0403780e7113a 0x166c01780c50186 0x324c20f898112e6 0x242c02c85750ae6) (w 0x8640dc871b00be 0x1064050885b1a7a 0x3ec000845912f6 0x12ec48e802b008e)))) (q (q (q (w 0x6400380130012 0x4c22c81b90976 0x3600380090002 0xc460483a501a5) (w 0x224407d8419083e 0x25844af89630c02 0x1a8c37389511222 0x140428b8521013e)) (q (w 0x422c800d19de 0x2400981231216 0x385c01a400d800e 0x1c0df80ab0bfa) (w 0x166c3578028802f 0x19fa00cc009001a 0x254c01a801707fe 0x1c004800112aa))) (q (q (w 0xe0c36e8a0e8037 0x345a015c1bf00ae 0x3c4175838d0042 0xb2c42680a30056) (w 0x8c1e48541057a 0x6c1aa8089197a 0x8d431b85c501c2 0xf2c4a9895712aa)) (q (w 0x6e42cd86af1216 0x3425d800108b2 0x1c00c80090026 0xbc04780de8033) (w 0x864005885100be 0x34f4050871b0ae6 0x25ac20c80591642 0x12ec00084590b36))))))))) (q (q (q (q (q (q (w 0x2e003815901f6 0x6e417580270079 0x3c5c813401b8c6e 0x34f410e801b0c4e) (w 0x171420c805901c2 0x2400084591216 0x3407d8d4b1926 0x6e00380130372)) (q (w 0x151c1aa838d0045 0x25d4429803d002e 0x2c31b801d0036 0x2425d800108b2) (w 0xbac6a58c931216 0x6e4006801901f6 0x224a005c0070026 0x11644b6896b001e))) (q (q (w 0x6c44a4021800e 0x24000802108e2 0x3ec0dc800d1216 0x2e00c800b0026) (w 0x13b408884cf1e3d 0x32f4019853f03ea 0x250401a83550112 0x17b422683ff080a)) (q (w 0x243c20c866f009e 0x183444380e10052 0x245456084710b8a 0x6e400589171226) (w 0x4c48580010b36 0x1c00686af0012 0x1abc28b818e8017 0xe9c6c640199c22)))) (q (q (q (w 0x1432a81131a26 0xf2405182d10576 0x258c00b83550112 0x18dc02785c508b2) (w 0x38444af800112c2 0x7d40174005800e 0x162400181110dba 0x874002889106d6)) (q (w 0x7469e884f0432 0x644a880fb0832 0x25844af896308b2 0x40058e111222) (w 0x3400480131216 0xf2c0164003800e 0xc00480010b96 0x3b946144003800e))) (q (q (w 0x24bc4ff898500fa 0xc01b892e800b 0x2e06283e28013 0x321c40c885f0179) (w 0x152c58a87e70fd6 0x1431b800d90da 0x12ec004889b035a 0x3947d3897112fa)) (q (w 0x2f2002c0070006 0x142004c9af06e2 0x1082009c35503ea 0x941ef83e9079a) (w 0x33200bc58b0776 0x6629f815f04d2 0x645f980130d75 0x5a009c9af0c6e))))) (q (q (q (q (w 0x24bc4b386f113ca 0x21a002c0050006 0x27c02288691672 0x27a44988bf90d2e) (w 0xc00280011252 0x660148004802f 0x32427780c701a9 0x6e0028525085a)) (q (w 0x7d46e585331a91 0x249c27680cd099e 0xc00280011252 0x1ac192401d800e) (w 0x3fe41434021836e 0x30243fa88131a92 0x212436e801f0d22 0x1a3402a84eb0042))) (q (q (w 0x7429f80ad0d0e 0x1dc473a801b10d2 0x10042028765160e 0x13c13e85ed07fe) (w 0x247c00c89230832 0x24a430685c51256 0x18dc35784bb0002 0x24944848017124e)) (q (w 0x660038003000a 0x2b200dc2cf0009 0x249c29284eb0d1a 0xc00280011252) (w 0x2ce4007401d800e 0x2c1c73a801d10d2 0x17b41ff8401080a 0x248c20c804f04fa)))) (q (q (q (w 0x64444854b0036 0x247c00b86af0c6e 0x249c30685c51256 0x12ec00089291212) (w 0x1c0018925000a 0x1400085cb005a 0x5e0028e11000e 0x1f940048a591e95)) (q (w 0x2dc00b40098fce 0x1a400b4019800e 0x1d4005401b800a 0x1bbc02180510182) (w 0x3962005c005002e 0x362c3058d41193a 0x3a00ec017000a 0x224c4b580fb035a))) (q (q (w 0x244c4b9895f12a6 0x4001896d002a 0x31c44858d8b0c16 0x6c00c8005002e) (w 0x8dc80e4007800e 0xd540458cbd0772 0x264076854b0016 0x5c37780730006)) (q (w 0x372a00ac01b000a 0x1ecc4cb89a3143e 0xffc0fa8b030f6a 0x362c30584ed0162) (w 0x1a1420c8017000a 0x106425d80a0803f 0x25744bd803b01f6 0x182c3778001123a)))))) (q (q (q (q (w 0x1400b8c711b16 0x8e00380150032 0x223c2a5800910d9 0x362c305890f12ae) (w 0x262e28017000a 0x1642b9801f1ab1 0x1200fc017000a 0x8441e402580c6)) (q (w 0x9400f853f0172 0x146c5860b0dde 0x7e20c801b002e 0x3c3f389af187d) (w 0x7c0d6854b10da 0x5c0028d8b0c16 0x3ec0298096801f 0x2420c800f01e2))) (q (q (w 0x362c30580030b8a 0x1400b8c711216 0xe00a84bb0036 0x1ccc44a900d0019) (w 0x5401186370006 0x182c03980010976 0x6c00b80051b16 0x4c3da4003800e)) (q (w 0x260358d4516f6 0x2c45d83db0039 0x2e4427400d802e 0x1bbc31783ff0012) (w 0x6c4488d8b0c16 0x1714039887101f6 0x5c63889510832 0x28ac31b800112c2)))) (q (q (q (w 0x173a004c019000a 0xffc7f48b7d0f9e 0x182c005800d06aa 0x171400b80051b16) (w 0x12fc427805d0832 0x1bbc0278b070012 0x3ec000896112c6 0x1cc4388c7112a2)) (q (w 0x151429f8637002e 0x28ac00d88910a9a 0x213a004c019000a 0x1bbc0d381a900ba) (w 0x5c0398871000a 0x2c1b98af2801b 0x1ed43d989af1346 0x146c5860b1a8a))) (q (q (w 0x1ae2007c419002e 0x7434e80b1069a 0x182c005835507b6 0x171400280171b16) (w 0x24007884f00ba 0x3ec20c8637001a 0x21c44a88a2b1122 0x1c001891112c2)) (q (w 0x463880190036 0x1400b86ef00e6 0x4405240019216 0x5c5b68001002e) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h20 h28 h36 h44 h56 h58 h59 h64 h74 h79 h92 h100 h106 h120 h122 h123 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,Z920,(R u36 Z1724 36),(R Z2641 u123 123)⟩,⟨⟨(R Z268 u5 5),Z3942,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z538 u15 15),Z4044,(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1309 u28 28),Z2200,Z3319⟩,⟨⟨(R u79 Z751 79),Z4158,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1537,Z2413,Z3570⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z957 u20 20),Z1791,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z333,(R Z3982 u20 20),Z333,Z333⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨⟨Z562,Z4066,Z562,Z562⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2261 106),Z3378⟩,⟨(R u79 Z774 79),Z1553,(R (R Z2456 u44 44) u64 64),Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3899,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1019,(R (R u36 Z1842 36) u44 44),Z2770⟩,⟨⟨Z401,Z4002,Z401,Z401⟩,(R u56 Z1191 56),(R u56 Z2031 56),Z3198⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4090,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,(R u21 Z1467 21),Z2332,Z3441⟩,⟨(R u79 Z806 79),(R u127 (R u79 Z1595 79) 127),Z2487,Z3663⟩⟩,⟨⟨⟨Z146,Z3921,Z146,Z146⟩,(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),(R u127 Z2852 127)⟩,⟨⟨Z462,(R Z4024 u20 20),Z462,Z462⟩,(R Z1232 u120 120),(R u106 Z2145 106),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z692,Z4134,Z692,Z692⟩,Z1511,(R u106 Z2367 106),Z3506⟩,⟨Z829,(R Z1653 u92 92),(R Z2589 u122 122),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R u65 Z19 65),(R u65 Z19 65)⟩,Z924,(R u106 Z1755 106),(R Z2646 u123 123)⟩,⟨⟨Z286,Z3946,Z286,Z286⟩,(R u85 Z1104 85),Z1957,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z543 79),Z4050,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1313 u58 58),Z2214,Z3323⟩,⟨(R u79 Z756 79),Z1541,(R u79 Z2417 79),Z3577⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,Z1811,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z344 79),Z3986,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1156 85),Z2009,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z586 u28 28),Z4072,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1381,(R Z2274 u100 100),Z3412⟩,⟨Z788,(R (R Z1579 u15 15) u63 63),(R (R Z2461 u44 44) u64 64),Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3903,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1036 u92 92),(R u37 Z1875 37),Z2798⟩,⟨⟨Z405,Z4006,Z405,Z405⟩,(R u56 Z1198 56),(R (R Z2060 u100 100) u120 120),(R Z3206 u122 122)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4097 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u85 Z1481 85),Z2344,Z3449⟩,⟨(R u79 Z810 79),(R u127 (R u79 Z1599 79) 127),(R u121 Z2516 121),Z3670⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3925,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1066 85),(R u37 Z1909 37),(R u56 Z2875 56)⟩,⟨⟨Z473,(R Z4028 u20 20),Z473,Z473⟩,(R u57 Z1245 57),(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u127 Z3293 127)⟩,⟨⟨Z701,Z4139,Z701,Z701⟩,Z1515,(R u106 Z2372 106),Z3522⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1657 u92 92),Z2594,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z929,(R Z1761 u100 100),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z290,Z3952,Z290,Z290⟩,(R u85 Z1109 85),(R u37 Z1969 37),Z3095⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z2221 u123 123),Z3328⟩,⟨(R u79 Z763 79),Z1545,(R u127 (R u79 Z2424 79) 127),Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R Z1815 u100 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z370,Z3990,Z370,Z370⟩,(R u85 Z1167 85),(R u56 Z2019 56),Z3178⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4077,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1391 u92 92) u123 123),(R u37 Z2284 37),Z3420⟩,⟨Z792,Z1584,Z2476,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3910,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1040 u92 92),(R u101 Z1890 101),(R Z2802 u120 120)⟩,⟨⟨Z429,(R Z4012 u60 60),Z429,Z429⟩,Z1214,(R u57 Z2076 57),(R u127 Z3239 127)⟩,⟨⟨Z651,Z4124,Z651,Z651⟩,(R u85 Z1490 85),(R Z2354 u42 42),Z3488⟩,⟨Z814,(R (R Z1628 u28 28) u64 64),(R Z2562 u58 58),Z3719⟩⟩,⟨⟨⟨Z173,Z3931,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1915 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,(R u121 Z1268 121),Z2170,(R u127 Z3300 127)⟩,⟨⟨Z713,(R Z4145 u60 60),Z713,Z713⟩,Z1520,Z2379,Z3546⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),(R Z2618 u59 59),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,Z936,(R u36 Z1773 36),Z2682⟩,⟨⟨(R Z296 u69 69),Z3956,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u101 Z1986 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u79 Z555 79),Z4060,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1358,(R u106 Z2253 106),Z3339⟩,⟨(R u79 Z769 79),Z1549,(R u127 (R u79 Z2428 79) 127),Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,Z986,(R u36 Z1831 36),(R u56 Z2765 56)⟩,⟨⟨Z382,Z3998,Z382,Z382⟩,(R u85 Z1171 85),Z2026,(R Z3183 u58 58)⟩,⟨⟨(R Z613 u74 74),Z4086,(R Z613 u74 74),(R Z613 u74 74)⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3434⟩,⟨Z796,(R u127 Z1588 127),Z2483,Z3656⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3915 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1052 21),(R u101 Z1895 101),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z449 65),(R Z4018 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,(R u121 (R u106 Z2100 106) 121),(R u127 Z3251 127)⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,Z1503,(R u106 Z2361 106),Z3496⟩,⟨Z818,Z1634,Z2579,Z3742⟩⟩,⟨⟨⟨Z181,Z3935,Z181,Z181⟩,(R u21 Z1079 21),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨Z521,Z4040,Z521,Z521⟩,(R u121 Z1280 121),(R (R Z2193 u44 44) u59 59),Z3309⟩,⟨⟨(R Z720 u74 74),(R Z4151 u60 60),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1530,(R (R Z2406 u15 15) u63 63),Z3564⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),Z2630,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,Z921,(R u36 Z1725 36),(R Z2642 u123 123)⟩,⟨⟨(R Z270 u5 5),(R Z3943 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1086 21),(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z539 79),Z4045,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1310 u28 28) u58 58),Z2201,Z3320⟩,⟨⟨(R u79 Z752 79),Z4159,(R u79 Z752 79),(R u79 Z752 79)⟩,Z1538,(R u127 Z2414 127),Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z959 u20 20),Z1808,Z2700⟩,⟨⟨(R u79 Z334 79),Z3983,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z565,Z4069,Z565,Z565⟩,(R Z1367 u59 59),(R u106 Z2262 106),Z3395⟩,⟨(R u79 Z775 79),Z1554,(R (R Z2458 u44 44) u64 64),Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3900 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1027,(R (R u36 Z1843 36) u44 44),Z2771⟩,⟨⟨Z402,Z4003,Z402,Z402⟩,(R u56 Z1192 56),Z2046,Z3199⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,Z1470,Z2333,Z3445⟩,⟨(R u79 Z807 79),(R u79 Z1596 79),Z2488,Z3665⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z3922 u20 20),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1062 85),Z1905,(R Z2855 u120 120)⟩,⟨⟨Z465,(R Z4025 u20 20),Z465,Z465⟩,Z1235,(R u106 Z2148 106),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z694,Z4135,Z694,Z694⟩,Z1512,(R u106 Z2368 106),Z3517⟩,⟨Z830,(R Z1654 u92 92),(R Z2591 u122 122),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z925,(R u106 Z1756 106),Z2647⟩,⟨⟨Z287,Z3947,Z287,Z287⟩,(R u85 Z1106 85),Z1958,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z544 79),Z4051,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1314 u28 28) u58 58),(R Z2217 u123 123),Z3325⟩,⟨(R u79 Z757 79),Z1542,(R u127 (R u79 Z2418 79) 127),Z3578⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,(R Z1812 u100 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z346 79),Z3987,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1157 85),Z2011,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z587 u44 44),Z4073,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1384,Z2276,Z3415⟩,⟨Z789,Z1580,Z2462,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3905,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1037 u92 92),(R u37 Z1879 37),Z2799⟩,⟨⟨Z406,Z4007,Z406,Z406⟩,(R u56 Z1202 56),(R (R Z2062 u100 100) u120 120),(R Z3207 u122 122)⟩,⟨⟨(R u79 Z645 79),(R Z4098 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1482 85),Z2345,Z3452⟩,⟨(R u79 Z811 79),Z1606,Z2537,Z3675⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3926,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1068 85),(R u37 Z1910 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z476,(R Z4029 u20 20),Z476,Z476⟩,(R u57 Z1248 57),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u127 Z3294 127)⟩,⟨⟨Z705,Z4141,Z705,Z705⟩,Z1516,(R u106 Z2373 106),Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1658 u92 92),Z2604,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,Z930,Z1765,(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z291,Z3953,Z291,Z291⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u79 Z550 79),Z4057,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1339 u74 74) u122 122),(R Z2222 u123 123),Z3331⟩,⟨(R u79 Z765 79),Z1546,(R u127 Z2425 127),Z3608⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u36 Z1819 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z372,Z3991,Z372,Z372⟩,(R u85 Z1168 85),(R u36 Z2022 36),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4083,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2291 37),Z3427⟩,⟨Z793,(R u79 Z1585 79),Z2478,Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1041 u92 92),(R u101 Z1891 101),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z443 65),Z4013,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R u57 Z2080 57),(R u127 Z3241 127)⟩,⟨⟨(R u79 Z656 79),Z4125,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1496,(R u106 Z2356 106),Z3489⟩,⟨Z815,(R (R Z1629 u28 28) u64 64),(R Z2563 u58 58),Z3721⟩⟩,⟨⟨⟨Z175,Z3932,Z175,Z175⟩,Z1076,Z1931,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z515,Z4035,Z515,Z515⟩,(R u121 Z1271 121),Z2183,Z3302⟩,⟨⟨Z717,Z4146,Z717,Z717⟩,Z1521,Z2382,Z3547⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1677 1) 37),(R Z2619 u59 59),Z3769⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z953,(R u36 Z1774 36),Z2688⟩,⟨⟨(R Z298 u69 69),(R Z3958 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u101 Z1987 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u79 Z556 79),(R Z4062 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1363 u28 28) u59 59),Z2255,Z3341⟩,⟨(R u79 Z771 79),Z1550,Z2435,Z3614⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3895,(R Z87 u74 74),(R Z87 u74 74)⟩,Z988,(R u36 Z1834 36),(R u56 Z2766 56)⟩,⟨⟨Z392,Z3999,Z392,Z392⟩,Z1180,(R u56 (R u36 Z2028 36) 56),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z4087,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,(R u21 Z1452 21),(R u101 Z2320 101),Z3436⟩,⟨Z797,(R u127 (R u79 Z1589 79) 127),Z2484,Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1053 21),(R u101 Z1896 101),(R Z2832 u63 63)⟩,⟨⟨(R u65 Z450 65),(R Z4019 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R u121 Z2102 121),(R u127 Z3252 127)⟩,⟨⟨Z684,(R Z4130 u60 60),Z684,Z684⟩,Z1504,(R u106 Z2362 106),Z3500⟩,⟨Z819,Z1635,Z2583,Z3746⟩⟩,⟨⟨⟨Z184,(R Z3937 u60 60),Z184,Z184⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R u57 Z2926 57)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,Z1282,(R (R Z2194 u44 44) u59 59),(R Z3316 u120 120)⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,Z1532,(R (R Z2408 u15 15) u63 63),Z3566⟩,⟨(R Z904 u20 20),(R u101 (R u65 Z1703 65) 101),Z2632,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,(R u36 Z1728 36),(R Z2644 u123 123)⟩,⟨⟨Z284,Z3944,Z284,Z284⟩,Z1102,(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨⟨Z541,(R Z4047 u60 60),Z541,Z541⟩,(R (R Z1311 u28 28) u58 58),Z2203,Z3321⟩,⟨⟨(R u79 Z753 79),(R Z4165 u60 60),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1539,(R u79 Z2415 79),Z3574⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,Z967,Z1809,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z335 79),Z3984,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨⟨Z567,Z4070,Z567,Z567⟩,Z1378,(R u106 Z2265 106),Z3399⟩,⟨(R u79 Z776 79),Z1558,(R Z2459 u64 64),Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3901,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1028,(R (R u36 Z1844 36) u44 44),Z2796⟩,⟨⟨Z403,Z4004,Z403,Z403⟩,Z1196,Z2052,Z3200⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4093,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u85 Z1475 85),Z2339,Z3446⟩,⟨(R u79 Z808 79),(R u127 Z1597 127),(R u57 Z2490 57),Z3666⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3923,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1064 85),(R u37 Z1906 37),(R u56 Z2863 56)⟩,⟨⟨Z470,(R Z4026 u20 20),Z470,Z470⟩,(R u57 Z1239 57),(R u106 Z2154 106),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z697,Z4136,Z697,Z697⟩,Z1513,Z2370,Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1655 u92 92),(R Z2592 u122 122),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,Z1757,(R u56 Z2648 56)⟩,⟨⟨Z288,Z3948,Z288,Z288⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z545 79),Z4052,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1336 u92 92) u122 122),(R Z2219 u123 123),Z3326⟩,⟨(R u79 Z761 79),Z1543,(R u127 Z2420 127),Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,Z971,(R Z1813 u100 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3988,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R u36 Z2016 36),(R u121 Z3150 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4074,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1389 u92 92) u123 123),(R u37 Z2278 37),Z3417⟩,⟨Z790,(R u79 Z1582 79),Z2466,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R u37 (R Z1888 u5 5) 37),(R Z2800 u120 120)⟩,⟨⟨(R u1 Z408 1),Z4008,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1203 u20 20),(R (R Z2063 u100 100) u120 120),(R Z3209 u122 122)⟩,⟨⟨(R u79 Z647 79),Z4099,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u85 Z1484 85),Z2349,Z3456⟩,⟨(R u79 Z812 79),Z1608,Z2541,Z3716⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3927,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1069 85),(R u37 Z1911 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z481 u42 42),(R (R Z4031 u20 20) u60 60),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u57 Z1251 57),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u127 Z3296 127)⟩,⟨⟨Z706,Z4142,Z706,Z706⟩,Z1518,(R u106 Z2374 106),Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),Z1659,(R Z2615 u59 59),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,Z932,(R u36 Z1770 36),Z2675⟩,⟨⟨Z292,Z3954,Z292,Z292⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u79 Z551 79),Z4058,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u106 Z2250 106),Z3333⟩,⟨(R u79 Z767 79),Z1547,(R u79 Z2426 79),Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,Z983,(R u36 Z1822 36),Z2753⟩,⟨⟨Z378,Z3992,Z378,Z378⟩,(R u85 Z1169 85),(R u56 (R u36 Z2023 36) 56),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z600,Z4084,Z600,Z600⟩,(R Z1393 u123 123),(R u37 Z2296 37),Z3432⟩,⟨Z794,(R u127 Z1586 127),Z2479,Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3912,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1048 21),(R u101 Z1892 101),Z2806⟩,⟨⟨(R u65 Z446 65),Z4014,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1219,(R u121 (R u106 Z2093 106) 121),(R u127 Z3245 127)⟩,⟨⟨(R u79 Z657 79),Z4126,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1500,Z2358,Z3491⟩,⟨Z816,(R (R Z1631 u28 28) u64 64),(R Z2565 u58 58),Z3722⟩⟩,⟨⟨⟨Z178,Z3933,Z178,Z178⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨Z516,Z4036,Z516,Z516⟩,(R u121 Z1274 121),Z2188,Z3303⟩,⟨⟨(R Z718 u74 74),Z4148,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1527,Z2383,Z3551⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),Z2626,Z3775⟩⟩⟩,⟨⟨⟨⟨Z35,Z3831,Z35,Z35⟩,Z954,Z1782,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z300,Z3959,Z300,Z300⟩,(R u21 Z1130 21),(R u101 Z1988 101),Z3105⟩,⟨⟨(R u79 Z557 79),Z4063,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1364 u28 28) u59 59),Z2256,Z3352⟩,⟨(R u79 Z772 79),Z1551,Z2437,Z3615⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z1016,(R (R u36 Z1839 36) u44 44),(R u56 Z2767 56)⟩,⟨⟨Z395,Z4000,Z395,Z395⟩,Z1182,(R u36 Z2029 36),Z3187⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4088,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,(R u21 Z1458 21),Z2325,Z3437⟩,⟨(R u79 Z804 79),(R u79 Z1591 79),Z2485,Z3660⟩⟩,⟨⟨⟨Z139,Z3918,Z139,Z139⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u127 Z2849 127)⟩,⟨⟨(R Z455 u74 74),(R Z4020 u20 20),(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1230 u120 120),(R u121 Z2106 121),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z689,Z4131,Z689,Z689⟩,Z1507,Z2365,Z3501⟩,⟨Z821,Z1646,Z2586,Z3749⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3938,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨Z528,Z4042,Z528,Z528⟩,Z1288,(R (R Z2195 u44 44) u59 59),Z3317⟩,⟨⟨(R Z722 u74 74),(R Z4156 u60 60),(R Z722 u74 74),(R Z722 u74 74)⟩,Z1533,(R u127 Z2411 127),Z3568⟩,⟨(R Z906 u20 20),(R u101 (R u65 Z1704 65) 101),Z2636,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z923,(R Z1737 u42 42),(R Z2645 u123 123)⟩,⟨⟨Z285,Z3945,Z285,Z285⟩,(R u85 Z1103 85),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨Z542,Z4048,Z542,Z542⟩,(R (R Z1312 u28 28) u58 58),Z2205,Z3322⟩,⟨(R u79 Z755 79),Z1540,(R u127 Z2416 127),Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,Z968,Z1810,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z343 79),Z3985,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1144 21),(R u101 Z2000 101),(R u121 Z3138 121)⟩,⟨⟨Z576,Z4071,Z576,Z576⟩,Z1379,Z2268,Z3403⟩,⟨Z777,(R (R Z1577 u15 15) u63 63),(R (R Z2460 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3902,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1031,(R u37 Z1873 37),Z2797⟩,⟨⟨Z404,Z4005,Z404,Z404⟩,(R u56 Z1197 56),(R (R Z2058 u100 100) u120 120),(R Z3205 u122 122)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4094,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u85 Z1478 85),Z2343,Z3447⟩,⟨(R u79 Z809 79),(R u127 (R u79 Z1598 79) 127),Z2511,Z3668⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3924,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1065 85),(R u37 Z1907 37),(R u56 Z2872 56)⟩,⟨⟨Z471,(R Z4027 u20 20),Z471,Z471⟩,(R u57 Z1242 57),(R (R u106 Z2164 106) u122 122),(R u127 Z3291 127)⟩,⟨⟨Z700,(R Z4138 u60 60),Z700,Z700⟩,Z1514,Z2371,Z3521⟩,⟨(R u21 (R u1 Z842 1) 21),Z1656,(R Z2593 u122 122),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,Z927,(R u106 Z1758 106),(R u36 Z2650 36)⟩,⟨⟨Z289,Z3951,Z289,Z289⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R Z2220 u123 123),Z3327⟩,⟨(R u79 Z762 79),Z1544,(R u79 Z2421 79),Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,Z972,(R Z1814 u100 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z353,Z3989,Z353,Z353⟩,(R u85 Z1166 85),(R u56 (R u36 Z2017 36) 56),Z3158⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4076 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1390 u92 92) u123 123),(R u37 Z2281 37),Z3418⟩,⟨Z791,(R u127 Z1583 127),Z2475,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1039 u92 92),(R u101 Z1889 101),(R Z2801 u120 120)⟩,⟨⟨(R u1 Z417 1),(R Z4011 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1213,Z2064,(R Z3210 u122 122)⟩,⟨⟨(R u79 Z648 79),Z4100,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u85 Z1487 85),(R Z2351 u42 42),Z3458⟩,⟨(R u79 Z813 79),Z1614,Z2560,Z3718⟩⟩,⟨⟨⟨Z172,Z3930,Z172,Z172⟩,(R u85 Z1073 85),(R u37 Z1913 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z484 u42 42),(R Z4032 u20 20),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1265 121),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u127 Z3297 127)⟩,⟨⟨Z707,Z4143,Z707,Z707⟩,Z1519,Z2375,Z3528⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),(R Z2616 u59 59),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z934,(R u36 Z1771 36),Z2677⟩,⟨⟨Z293,Z3955,Z293,Z293⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z554,Z4059,Z554,Z554⟩,Z1341,(R u106 Z2252 106),Z3337⟩,⟨(R u79 Z768 79),Z1548,(R u127 (R u79 Z2427 79) 127),Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,Z985,(R u36 Z1828 36),(R u56 Z2764 56)⟩,⟨⟨Z379,Z3997,Z379,Z379⟩,(R u85 Z1170 85),(R u56 Z2025 56),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4085,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,Z1447,(R u101 Z2304 101),Z3433⟩,⟨Z795,(R u79 Z1587 79),Z2482,Z3654⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1049 21),(R u101 Z1894 101),(R u56 Z2812 56)⟩,⟨⟨(R u65 Z447 65),(R Z4017 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,(R u121 (R u106 Z2096 106) 121),(R u127 Z3246 127)⟩,⟨⟨(R Z669 u69 69),Z4127,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1501,Z2359,Z3495⟩,⟨Z817,(R (R Z1632 u28 28) u64 64),(R Z2567 u58 58),Z3724⟩⟩,⟨⟨⟨Z179,Z3934,Z179,Z179⟩,(R u21 Z1078 21),(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨⟨Z520,Z4037,Z520,Z520⟩,(R u121 Z1277 121),(R (R Z2191 u44 44) u59 59),Z3306⟩,⟨⟨(R Z719 u74 74),Z4149,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1529,Z2387,Z3563⟩,⟨Z901,(R u101 (R u65 Z1692 65) 101),Z2627,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3832,(R u1 Z36 1),(R u1 Z36 1)⟩,Z956,Z1785,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u79 Z331 79),(R Z3981 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R u57 Z3111 57)⟩,⟨⟨Z558,Z4065,Z558,Z558⟩,(R (R Z1365 u28 28) u59 59),Z2259,Z3372⟩,⟨(R u79 Z773 79),Z1552,Z2439,Z3616⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3898,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1018,(R (R u36 Z1840 36) u44 44),(R u56 Z2768 56)⟩,⟨⟨Z400,Z4001,Z400,Z400⟩,Z1190,(R u56 (R u36 Z2030 36) 56),Z3193⟩,⟨⟨(R Z616 u92 92),Z4089,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u21 Z1461 21),Z2329,Z3439⟩,⟨(R u79 Z805 79),(R u127 Z1592 127),Z2486,Z3661⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R u85 Z1060 85),(R u101 Z1901 101),(R u127 Z2850 127)⟩,⟨⟨Z460,(R Z4021 u20 20),Z460,Z460⟩,(R Z1231 u120 120),(R u121 Z2109 121),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z690,Z4133,Z690,Z690⟩,Z1510,(R u106 Z2366 106),Z3505⟩,⟨Z822,Z1647,(R Z2588 u122 122),Z3752⟩⟩,⟨⟨⟨Z247,Z3941,Z247,Z247⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z532,Z4043,Z532,Z532⟩,Z1305,Z2198,Z3318⟩,⟨⟨(R Z723 u74 74),(R Z4157 u60 60),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1536,(R u79 Z2412 79),Z3569⟩,⟨(R Z907 u20 20),Z1712,Z2639,Z3783⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
