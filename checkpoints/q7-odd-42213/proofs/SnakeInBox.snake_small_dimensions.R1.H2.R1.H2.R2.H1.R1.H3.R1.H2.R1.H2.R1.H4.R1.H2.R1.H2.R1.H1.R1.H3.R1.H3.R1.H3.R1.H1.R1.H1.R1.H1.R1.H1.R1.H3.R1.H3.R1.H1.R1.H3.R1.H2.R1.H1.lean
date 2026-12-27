import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2721090 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 106113677893785) (lf 139653278580836) (lf 106113677893785) (lf 106113677893785)) (lf 35738356260897) (lf 55531981545509)) (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (lf 483375) (lf 1477224662940811272) (lf 16040911055)) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (lf 11879653521) (lf 6107619411) (lf 1720444884831944766)) (node (node (lf 1269787) (lf 15772074038) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 8389353501) (lf 3473689))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 1597507) (lf 61029942616103)) (node (node (lf 13892968591) (lf 3441021) (lf 13892968591) (lf 13892968591)) (lf 7315365933) (lf 1679437) (lf 1153052362329948336)) (node (node (lf 1237015) (lf 1597475) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 118761551708308) (lf 141304358969537)) (node (node (lf 85835946946058649289785356) (lf 14227767363) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115557187765) (lf 69825498701915) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (lf 30239724199943) (lf 55531042021381) (lf 7047274597)) (node (node (lf 3422724115) (lf 117657408552976) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 6375989319) (lf 137454121795762)) (node (node (lf 14429659287) (lf 14362673238) (lf 14429659287) (lf 14429659287)) (lf 103366241058964) (lf 999917878962176150) (lf 3187075)) (node (node (lf 14966546575) (lf 16913031292) (lf 14966546575) (lf 14966546575)) (lf 7084401006900703232156) (lf 15101321423) (lf 3473717))) (node (node (node (lf 1677795335) (lf 3359079) (lf 1677795335) (lf 1677795335)) (lf 1035923583082487942) (lf 56630687948871) (lf 15906676941)) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605713) (lf 6510223437) (lf 17114816731)) (node (node (lf 10330320810210796666888) (lf 125356405981236) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1531963) (lf 1117012018962530456) (lf 3211535)) (node (node (lf 35736342700049) (lf 15772336214) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117051) (lf 141302345441441) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 138553901154406) (lf 123708011454621) (lf 123708011454621)) (lf 11806208975238779502624) (lf 13134568226422340206628)) (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (lf 1532077) (lf 647245) (lf 16040714415)) (node (node (lf 99516339658901) (lf 125354795368476) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 14698586323) (lf 141304358985919)) (node (node (lf 12550643867) (lf 12885450816) (lf 12550643867) (lf 12550643867)) (lf 68723570860085) (lf 8389402701) (lf 3195163))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 811075) (lf 13208364209916567371846)) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (lf 15906250925) (lf 7315497029) (lf 1007699)) (node (node (lf 47830433718279) (lf 15435874339) (lf 47830433718279) (lf 47830433718279)) (lf 11363464594523139899412) (lf 1761367) (lf 17249050873)) (node (node (lf 720662262378037388) (lf 15033172035) (lf 720662262378037388) (lf 720662262378037388)) (lf 139100906021045) (lf 69825364451415) (lf 3260715))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (lf 10847144907794593103878) (lf 125907840311429) (lf 876643)) (node (node (lf 10403094675) (lf 15771762704) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 14027448519) (lf 2040024)) (node (node (lf 12282159251) (lf 1376363) (lf 12282159251) (lf 12282159251)) (lf 1396149973036711974) (lf 123709622509781) (lf 3260675)) (node (node (lf 999887088542466190) (lf 123159530176596) (lf 999887088542466190) (lf 999887088542466190)) (lf 1564735) (lf 17114587355) (lf 3408183))) (node (node (node (lf 84122371432583) (lf 3506535) (lf 84122371432583) (lf 84122371432583)) (lf 97318121824393) (lf 118211393151111) (lf 15906480301)) (node (node (lf 29138736029701) (lf 126454038577176) (lf 29138736029701) (lf 29138736029701)) (lf 11879702697) (lf 15101206735) (lf 2072701)) (node (node (lf 1261025489527668744) (lf 16644472884) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 94905178124558541550665754) (lf 778331) (lf 3490067)) (node (node (lf 10625756950164750401552) (lf 125359358771296) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 12953575599) (lf 1153045214564843680) (lf 3440961)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 16912449643) (lf 123708011454609) (lf 123708011454609)) (lf 141300197728433) (lf 130307497435301)) (node (node (lf 1215997189231337478) (lf 3449251) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 1925307) (lf 1679555) (lf 17248936173)) (node (node (lf 117110136316053) (lf 16644276252) (lf 117110136316053) (lf 117110136316053)) (lf 92484965266054652776169490) (lf 8043744303020015894674) (lf 1153061708313116862)) (node (node (lf 14698111123) (lf 123158187999296) (lf 14698111123) (lf 14698111123)) (lf 35738221912093) (lf 5704884253) (lf 3244321))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 1859779) (lf 13208364209366475784230)) (node (node (lf 6493974569610265067656) (lf 3539327) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992653) (lf 15906480325) (lf 679987)) (node (node (lf 10256632912558071889926) (lf 16912449571) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 17249050817)) (node (node (lf 846764701413179532) (lf 15436636262) (lf 846764701413179532) (lf 846764701413179532)) (lf 139101174472885) (lf 12913288357382577635406) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 1026937276495052932) (lf 1925347)) (node (node (lf 12013756563) (lf 85772107743256) (lf 12013756563) (lf 12013756563)) (lf 11745419407) (lf 13893165199) (lf 8389615707)) (node (node (lf 14429642887) (lf 17047027838) (lf 14429642887) (lf 14429642887)) (lf 11437260579116744491030) (lf 123709622509721) (lf 3416479)) (node (node (lf 999903581216882830) (lf 15772319828) (lf 999903581216882830) (lf 999903581216882830)) (lf 69823350956087) (lf 17114587343) (lf 3522871))) (node (node (node (lf 92918464454789) (lf 3309929) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 1035941177349128326) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 123709085556881) (lf 140754468946156)) (node (node (lf 119307280490633) (lf 12214362166) (lf 119307280490633) (lf 119307280490633)) (lf 16845873339) (lf 16846151899) (lf 3326229)) (node (node (lf 15100813469) (lf 16644833376) (lf 15100813469) (lf 15100813469)) (lf 140200551866551) (lf 6913040483) (lf 3547567)))) (node (node (node (node (lf 2483101701) (lf 3342675) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 16913465468) (lf 417827) (lf 417827)) (lf 1153027620231151776) (lf 129757741613220)) (node (node (lf 11745239183) (lf 3342715) (lf 11745239183) (lf 11745239183)) (lf 4094042157) (lf 1794255) (lf 17248919729)) (node (node (lf 117110136283269) (lf 12080021539) (lf 117110136283269) (lf 117110136283269)) (lf 12550856883) (lf 1531270608053633044) (lf 141304359002337)) (node (node (lf 2214830101) (lf 15772155968) (lf 2214830101) (lf 2214830101)) (lf 68723570810925) (lf 12839492374438240419868) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 6778691653) (lf 130857387704486)) (node (node (lf 7674638256168252850312) (lf 98965710602256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433647) (lf 1695823) (lf 2056371)) (node (node (lf 100615582834835) (lf 12886278208) (lf 100615582834835) (lf 100615582834835)) (lf 103366241173668) (lf 122610110881943) (lf 141303956119745)) (node (node (lf 14966841505) (lf 1925315) (lf 14966841505) (lf 14966841505)) (lf 103915996946589) (lf 123710025162959) (lf 3309875))) (node (node (node (lf 13355901063) (lf 3424613) (lf 13355901063) (lf 13355901063)) (lf 127005875364007) (lf 5302181895) (lf 68726792429613)) (node (node (lf 15944596496403) (lf 100065759117336) (lf 15944596496403) (lf 15944596496403)) (lf 16040452239) (lf 8781650092566125265038) (lf 114248139091603012690067514)) (node (node (lf 1253401) (lf 13087703092) (lf 1253401) (lf 1253401)) (lf 104465887019158) (lf 136903762026649) (lf 3514795)) (node (node (lf 53328528777241) (lf 123159664394326) (lf 53328528777241) (lf 53328528777241)) (lf 11732417495893935570990) (lf 6510338081) (lf 3277117))) (node (node (node (lf 756688309476966532) (lf 3309933) (lf 756688309476966532) (lf 756688309476966532)) (lf 385069) (lf 5436399625) (lf 69826438094895)) (node (node (lf 83418980840616371454885892) (lf 98966515908636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953460909) (lf 1728595) (lf 140754468831420)) (node (node (lf 972865490711134356) (lf 123157516910646) (lf 972865490711134356) (lf 972865490711134356)) (lf 12550824091) (lf 8389402715) (lf 3326231)) (node (node (lf 12953329809) (lf 15301697636) (lf 12953329809) (lf 12953329809)) (lf 17114325175) (lf 1876069) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 123705863938201) (lf 15435915366) (lf 123705863938201) (lf 123705863938201)) (lf 11806208975238779502624) (lf 59930430971941)) (node (node (lf 112709673787525) (lf 3342703) (lf 112709673787525) (lf 112709673787525)) (lf 876603) (lf 1477237857080344584) (lf 16040911023)) (node (node (lf 117108525670547) (lf 116558702215196) (lf 117108525670547) (lf 117108525670547)) (lf 12953460881) (lf 5839151123) (lf 1720444884026638398)) (node (node (lf 1270064574820999186) (lf 16644489270) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 35738222026781) (lf 6510256205) (lf 3490073))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (lf 10773132750418740527108) (lf 565315) (lf 57731273252903)) (node (node (lf 927837190414786694) (lf 3506557) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234829) (lf 663629) (lf 140753461969072)) (node (node (lf 30238247673875) (lf 14227767331) (lf 30238247673875) (lf 30238247673875)) (lf 33538661834789) (lf 972894631594852500) (lf 17249067233)) (node (node (lf 88521223397525) (lf 14228676692) (lf 88521223397525) (lf 88521223397525)) (lf 106115557187741) (lf 53332690001999) (lf 3162411))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 97926681115943859833552900) (lf 197919140266084)) (node (node (lf 1812127763) (lf 123154966773776) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 7449731143) (lf 17181909208)) (node (node (lf 100615582834823) (lf 15033761888) (lf 100615582834823) (lf 100615582834823)) (lf 1499191) (lf 972895731106496662) (lf 3195139)) (node (node (lf 14966513807) (lf 17046683715) (lf 14966513807) (lf 14966513807)) (lf 9298023808194401697964) (lf 17114603743) (lf 3506485))) (node (node (node (lf 13745036271621) (lf 3408231) (lf 13745036271621) (lf 13745036271621)) (lf 1035927981531652230) (lf 56630687883271) (lf 15906676909)) (node (node (lf 15944596496389) (lf 117657945423896) (lf 15944596496389) (lf 15944596496389)) (lf 1369121227842879504) (lf 5436448785) (lf 17114816699)) (node (node (lf 1261025489527685140) (lf 126455917625396) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4228358203) (lf 1117015867454570648) (lf 3244303)) (node (node (lf 53328528744465) (lf 16644751446) (lf 53328528744465) (lf 53328528744465)) (lf 106115691372719) (lf 1153045214564909264) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 139653412798566) (lf 106113677861009) (lf 106113677861009)) (lf 1441187619047604256) (lf 13134550210374361710628)) (node (node (lf 95118293049477) (lf 3506547) (lf 95118293049477) (lf 95118293049477)) (lf 1925293) (lf 745551) (lf 140203773452495)) (node (node (lf 117108525703317) (lf 126454307012636) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 14295916691) (lf 1153061709118554334)) (node (node (lf 14698127515) (lf 13087801408) (lf 14698127515) (lf 14698127515)) (lf 35738221977645) (lf 6510190621) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3473751) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 1614019) (lf 13208364209916567371814)) (node (node (lf 82208726765350394861289480) (lf 3408255) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12684992677) (lf 893005) (lf 1007667)) (node (node (lf 47832447000599) (lf 876579) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136125476) (lf 52232641470487) (lf 141304224751841)) (node (node (lf 846764701413228692) (lf 15033983072) (lf 846764701413228692) (lf 846764701413228692)) (lf 139100906021021) (lf 69825364418639) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (lf 100617059377319) (lf 125908377182341) (lf 1007723)) (node (node (lf 12013707411) (lf 16644177936) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 14966989007) (lf 17181909208)) (node (node (lf 14429642899) (lf 1925288) (lf 14429642899) (lf 14429642899)) (lf 1396149973036711958) (lf 136903762043093) (lf 3293443)) (node (node (lf 999903581619568790) (lf 125358553464916) (lf 999903581619568790) (lf 999903581619568790)) (lf 35738356244535) (lf 140202699579599) (lf 3424567))) (node (node (node (lf 92918464454791) (lf 3539303) (lf 92918464454791) (lf 92918464454791)) (lf 97318121808009) (lf 127008023044231) (lf 139104127590605)) (node (node (lf 46730922074117) (lf 10201423896) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783057) (lf 123709085573265) (lf 8389615725)) (node (node (lf 119307280507029) (lf 138550545711156) (lf 119307280507029) (lf 119307280507029)) (lf 12819341499) (lf 1007707) (lf 3178773)) (node (node (lf 10805813401) (lf 126458870415456) (lf 10805813401) (lf 10805813401)) (lf 140200686117039) (lf 9445746397715736690848) (lf 3473729)))) (node (node (node (node (lf 106662426886276) (lf 3342667) (lf 106662426886276) (lf 106662426886276)) (node (lf 8265006124671490523280) (lf 16913358972) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 141300197728417) (lf 129757741859012)) (node (node (lf 1216014783430647814) (lf 3187075) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 128655344124076) (lf 1794253) (lf 16040960177)) (node (node (lf 99516339626117) (lf 138548935098396) (lf 99516339626117) (lf 99516339626117)) (lf 12282405043) (lf 1744981) (lf 1148555359906676926)) (node (node (lf 14698373275) (lf 125357211287616) (lf 14698373275) (lf 14698373275)) (lf 68723839311917) (lf 8389304349) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 1613893) (lf 127008828350631)) (node (node (lf 7674566190327676371080) (lf 83572547584016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906349229) (lf 13758931085) (lf 1666398938913718322)) (node (node (lf 10256777027746147745798) (lf 17046683683) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1387141674136010772) (lf 1540278906820018198) (lf 141304224555201)) (node (node (lf 10805797015) (lf 876611) (lf 10805797015) (lf 10805797015)) (lf 106115557073053) (lf 123710025195735) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (lf 127005875314855) (lf 1630279) (lf 2056427)) (node (node (lf 14161240211) (lf 10200834072) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 16040845519) (lf 8389615675)) (node (node (lf 14429905047) (lf 100067638165556) (lf 14429905047) (lf 14429905047)) (lf 105015642841255) (lf 136903762043033) (lf 3449251)) (node (node (lf 1318945) (lf 16644735060) (lf 1318945) (lf 1318945)) (lf 69823350956079) (lf 9371954918371161194702) (lf 3359035))) (node (node (node (lf 92919001325701) (lf 3342697) (lf 92919001325701) (lf 92919001325701)) (lf 92919873962120) (lf 7047012421) (lf 1957999)) (node (node (lf 46732801122309) (lf 139648178307096) (lf 46732801122309) (lf 46732801122309)) (lf 97318390276241) (lf 14027432081) (lf 1153060609606910140)) (node (node (lf 119307817394313) (lf 13087719478) (lf 119307817394313) (lf 119307817394313)) (lf 12819325107) (lf 14967070875) (lf 3211543)) (node (node (lf 10805780625) (lf 138553498501216) (lf 10805780625) (lf 10805780625)) (lf 17114325179) (lf 106993846205060452603936802) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 811043) (lf 17047683198) (lf 811043) (lf 811043)) (lf 9445602264933595480224) (lf 1892455)) (node (node (lf 13892722831) (lf 3375485) (lf 13892722831) (lf 13892722831)) (lf 7315267629) (lf 1925327) (lf 140753462198480)) (node (node (lf 6641530511650192507012) (lf 12214255651) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388627) (lf 119311307530437) (lf 141304359002305)) (node (node (lf 4093911069) (lf 16644571200) (lf 4093911069) (lf 4093911069)) (lf 68723570810909) (lf 12839492371139302883356) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026915284316102788) (lf 5704818693) (lf 127008761233574)) (node (node (lf 7674638256168252833928) (lf 105562780467216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 5436465223) (lf 1859795)) (node (node (lf 118207768879251) (lf 1376323) (lf 118207768879251) (lf 118207768879251)) (lf 103366241173652) (lf 119311441649815) (lf 17248821441)) (node (node (lf 10403111055) (lf 2031683) (lf 10403111055) (lf 10403111055)) (lf 139100905971885) (lf 140202833862871) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 6912925767) (lf 13429720636300764741676)) (node (node (lf 29138736029715) (lf 105563317338136) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715618958) (lf 1712209) (lf 17114833147)) (node (node (lf 18143619768341) (lf 116560312827956) (lf 18143619768341) (lf 18143619768341)) (lf 100617260679318) (lf 136904298930329) (lf 3547567)) (node (node (lf 35736342732817) (lf 125358687682646) (lf 35736342732817) (lf 35736342732817)) (lf 11732696719070832541742) (lf 1585320401457250336) (lf 3309885))) (node (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (lf 368675) (lf 7047094341) (lf 13503516619794991923246)) (node (node (lf 86321931657363) (lf 100066027552796) (lf 86321931657363) (lf 86321931657363)) (lf 11879686289) (lf 5839167571) (lf 2089087)) (node (node (lf 972861642219094152) (lf 125356540198966) (lf 972861642219094152) (lf 972861642219094152)) (lf 16845856923) (lf 6510305309) (lf 3375385)) (node (node (lf 15100813457) (lf 15772450916) (lf 15100813457) (lf 15100813457)) (lf 17114325167) (lf 59930430972003) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3490121) (lf 155655) (lf 155655)) (node (lf 106113677893777) (lf 15772467302) (lf 106113677893777) (lf 106113677893777)) (lf 1441187619047702576) (lf 59930162274341)) (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318609442) (lf 1477237857751449608) (lf 17114718415)) (node (node (lf 117110136283283) (lf 117658213859356) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 102157552558725185994768402) (lf 14093884496544365527102)) (node (node (lf 1270064576834265106) (lf 138550679928886) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 68723839311931) (lf 8389402709) (lf 3522841))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (lf 10773348927599370608674) (lf 581699) (lf 61029808365607)) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 7315529805) (lf 140753327751344)) (node (node (lf 47830433718291) (lf 14362001443) (lf 47830433718291) (lf 47830433718291)) (lf 29140480991253) (lf 117112082825364) (lf 17249067201)) (node (node (lf 103914386186381) (lf 14362001475) (lf 103914386186381) (lf 103914386186381)) (lf 139101174472891) (lf 69825498701911) (lf 3195179))) (node (node (node (lf 2617434119) (lf 3440993) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 125908377247941) (lf 893035)) (node (node (lf 82814444134824463330082835) (lf 125353990062096) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243471) (lf 7449862223) (lf 2097401)) (node (node (lf 118207768879239) (lf 15302197348) (lf 118207768879239) (lf 118207768879239)) (lf 34638307680295) (lf 999917878962077846) (lf 3227907)) (node (node (lf 14966841487) (lf 17047249022) (lf 14966841487) (lf 14966841487)) (lf 9298023808194401632412) (lf 140202699612375) (lf 3522869))) (node (node (node (lf 1677795333) (lf 3424615) (lf 1677795333) (lf 1677795333)) (lf 97318121824421) (lf 98531217821735768159698950) (lf 16980484301)) (node (node (lf 29139004497941) (lf 123155503644696) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 6510223377) (lf 16846119099)) (node (node (lf 1261021641035644936) (lf 12080472116) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094124083) (lf 1117015867454554264) (lf 3457297)) (node (node (lf 53330676293657) (lf 138552827412566) (lf 53330676293657) (lf 53330676293657)) (lf 12953575607) (lf 1013431976446263456) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 2031723) (lf 123705863905425) (lf 123705863905425)) (lf 1441187618913386528) (lf 13134568224772871192612)) (node (node (lf 112711552966797) (lf 3539315) (lf 112711552966797) (lf 112711552966797)) (lf 1532079) (lf 12175328519692063703106) (lf 140203773452463)) (node (node (lf 99516071190661) (lf 10469859356) (lf 99516071190661) (lf 99516071190661)) (lf 3959873587) (lf 14698602707) (lf 1153061709118554302)) (node (node (lf 120409073885339) (lf 116561118134336) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977629) (lf 8389402653) (lf 3326235))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 1630403) (lf 13208337187768711561254)) (node (node (lf 82209907356971112272592904) (lf 3441023) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11611185293) (lf 14027432133) (lf 811091)) (node (node (lf 47832446984211) (lf 1925155) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136125460) (lf 52232641372183) (lf 141304224751809)) (node (node (lf 846764701413228684) (lf 15302418532) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115557138605) (lf 12913153249393756520526) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (lf 96218610196615) (lf 954875284410613892) (lf 1941739)) (node (node (lf 14161191059) (lf 138548129792016) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 14966972615) (lf 2056315)) (node (node (lf 118209782145171) (lf 2031784) (lf 118209782145171) (lf 118209782145171)) (lf 1396146124410372118) (lf 119311441764505) (lf 3326211)) (node (node (lf 999903581619568782) (lf 126458065109076) (lf 999903581619568782) (lf 999903581619568782)) (lf 69823350956091) (lf 14967038159) (lf 3473719))) (node (node (node (lf 92919001325703) (lf 3211625) (lf 92919001325703) (lf 92919001325703)) (lf 792726454291169416) (lf 1035945575865442498) (lf 139104127590573)) (node (node (lf 46732801155093) (lf 15771828248) (lf 46732801155093) (lf 46732801155093)) (lf 12953460911) (lf 14027448465) (lf 8389500989)) (node (node (lf 119307817394327) (lf 139650057355316) (lf 119307817394327) (lf 119307817394327)) (lf 12685107379) (lf 6376087635) (lf 3227925)) (node (node (lf 10805813393) (lf 15033262176) (lf 10805813393) (lf 10805813393)) (lf 17114341567) (lf 1153045214162190496) (lf 3506497)))) (node (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 17046683755) (lf 303139) (lf 303139)) (lf 869299194305052832) (lf 129757741858980)) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (lf 1417261) (lf 1925325) (lf 17248936145)) (node (node (lf 117108525670533) (lf 139648446742556) (lf 117108525670533) (lf 117108525670533)) (lf 12550840499) (lf 5704933397) (lf 141304359002361)) (node (node (lf 981886983818403986) (lf 126456722931776) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311901) (lf 8389238813) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3293533) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 5704884293) (lf 131407143297191)) (node (node (lf 7674638247921714299016) (lf 85771570872336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218125) (lf 15906480269) (lf 2056419)) (node (node (lf 10256777044238822162438) (lf 12080971828) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 103915996995749) (lf 1540282755446259734) (lf 17249018081)) (node (node (lf 10805797007) (lf 1925187) (lf 10805797007) (lf 10805797007)) (lf 139101174472877) (lf 140202833862875) (lf 3309873))) (node (node (node (lf 13355835527) (lf 3375461) (lf 13355835527) (lf 13355835527)) (lf 127004935774343) (lf 5839118407) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 11275534360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226767) (lf 14966972559) (lf 8523833435)) (node (node (lf 118209782145159) (lf 105565196386356) (lf 118209782145159) (lf 118209782145159)) (lf 105015642742935) (lf 136904298930389) (lf 3457285)) (node (node (lf 18143888220177) (lf 138552693194836) (lf 18143888220177) (lf 18143888220177)) (lf 69823216705591) (lf 1843297) (lf 3391803))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (lf 96768366002312) (lf 4765294601) (lf 69826438291535)) (node (node (lf 83417800140907063963435012) (lf 10469269532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879686313) (lf 15101206673) (lf 140754468946108)) (node (node (lf 720660063086346376) (lf 116560447045686) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819325083) (lf 1126021967331868826) (lf 3227927)) (node (node (lf 12953329817) (lf 139653010145376) (lf 12953329817) (lf 12953329817)) (lf 12819292335) (lf 15504023779) (lf 3227973)))) (node (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (lf 1153027620231053472) (lf 61029942616163)) (node (node (lf 11745222791) (lf 3391869) (lf 11745222791) (lf 11745222791)) (lf 4094009381) (lf 1794243) (lf 140753462198448)) (node (node (lf 7822122132367603810436) (lf 12885426211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824083) (lf 119311307415701) (lf 17249067257)) (node (node (lf 4093878293) (lf 138551351017536) (lf 4093878293) (lf 4093878293)) (lf 95509714830349899919622172) (lf 1826911) (lf 3227943))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 1026919682631049348) (lf 6778560517) (lf 130857387475110)) (node (node (lf 1204243) (lf 13087408144) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 6376005711) (lf 1859763)) (node (node (lf 10268893319) (lf 1597608) (lf 10268893319) (lf 10268893319)) (lf 99517749035156) (lf 122609976533143) (lf 9482770506747171569856)) (node (node (lf 12819062935) (lf 2031811) (lf 12819062935) (lf 12819062935)) (lf 139100905971869) (lf 15101321431) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3506533) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 819750800968704134) (lf 5839052807) (lf 13429788191944845393964)) (node (node (lf 46730922074131) (lf 10201096216) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 6510223439) (lf 16980599003)) (node (node (lf 13745439023113) (lf 117659824472116) (lf 13745439023113) (lf 13745439023113)) (lf 104465886920854) (lf 1117015867454570708) (lf 3383707)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (lf 106115691405495) (lf 123710025179345) (lf 3162431))) (node (node (node (lf 9887797121271134814221) (lf 3244399) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 483373) (lf 7047094281) (lf 13503584176538449985582)) (node (node (lf 99516071190675) (lf 105563585773596) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 6107603027) (lf 1720444884832075870)) (node (node (lf 972865490711134344) (lf 126456051843126) (lf 972865490711134344) (lf 972865490711134344)) (lf 9224227824150620029082) (lf 8389353557) (lf 3408153)) (node (node (lf 15101075617) (lf 16644866148) (lf 15101075617) (lf 15101075617)) (lf 9371810785588751548590) (lf 57731139264549) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938193) (lf 16644882534) (lf 123705863938193) (lf 123705863938193)) (lf 1441187619047702560) (lf 13134568226422340206660)) (node (node (lf 112710479126669) (lf 3359091) (lf 112710479126669) (lf 112710479126669)) (lf 1433773) (lf 1477237857751433224) (lf 17114718383)) (node (node (lf 86321931657349) (lf 123155772080156) (lf 86321931657349) (lf 86321931657349)) (lf 3691421747) (lf 14430150867) (lf 141304358985967)) (node (node (lf 10537361555) (lf 139650191573046) (lf 10537361555) (lf 10537361555)) (lf 33539064504349) (lf 6510256157) (lf 3162395))) (node (node (node (lf 78582687194285503361908741) (lf 3408215) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10773348923200854310916) (lf 680003) (lf 61029808136231)) (node (node (lf 26940249612297) (lf 3359103) (lf 26940249612297) (lf 26940249612297)) (lf 12685025453) (lf 630853) (lf 1007715)) (node (node (lf 30238247673863) (lf 15033172003) (lf 30238247673863) (lf 30238247673863)) (lf 33538661720085) (lf 118761551593620) (lf 141304358772929)) (node (node (lf 6936696433977169445004) (lf 14362894422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 69825498701903) (lf 3244331))) (node (node (node (lf 4764917767) (lf 3473761) (lf 4764917767) (lf 4764917767)) (lf 10846928735012479320070) (lf 117111747289221) (lf 909419)) (node (node (lf 10134659219) (lf 126453501706256) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 100949364644900102929432590) (lf 17181909208)) (node (node (lf 118209782161559) (lf 15436415078) (lf 118209782161559) (lf 118209782161559)) (lf 30239992635415) (lf 999917328870719638) (lf 3252619)) (node (node (lf 855771900466610318) (lf 117661971955796) (lf 855771900466610318) (lf 855771900466610318)) (lf 9298010295745849426076) (lf 14967070935) (lf 3359031))) (node (node (node (lf 1677860873) (lf 3457383) (lf 1677860873) (lf 1677860873)) (lf 92919941079177) (lf 127008023109831) (lf 16980484269)) (node (node (lf 46731190542357) (lf 125354526933016) (lf 46731190542357) (lf 46731190542357)) (lf 97318524493969) (lf 12396644407632502292496) (lf 9372081034554964132026)) (node (node (lf 1261025489527685128) (lf 15772057652) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8254890043) (lf 1794139) (lf 3522833)) (node (node (lf 53330676293649) (lf 139652339056726) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117047) (lf 1153045214564909216) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 2031851) (lf 123708011454617) (lf 123708011454617)) (lf 106115557105825) (lf 13134568226422339960868)) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925295) (lf 1695949) (lf 9372022478413690945710)) (node (node (lf 117108257235077) (lf 15771861020) (lf 117108257235077) (lf 117108257235077)) (lf 3691405331) (lf 14430134419) (lf 1153061709118423230)) (node (node (lf 12550627475) (lf 117660629778496) (lf 12550627475) (lf 12550627475)) (lf 68723839311925) (lf 8389304397) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 1728707) (lf 13208364209916567142438)) (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218149) (lf 15906513101) (lf 811059)) (node (node (lf 47832446984199) (lf 2031651) (lf 47832446984199) (lf 47832446984199)) (lf 1387137825643986964) (lf 1540282755446358086) (lf 17249050849)) (node (node (lf 846763051944411276) (lf 15435874371) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115557138589) (lf 12913288357932669026382) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 1026932878448541828) (lf 1958123)) (node (node (lf 14161207443) (lf 139647641436176) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 16040714439) (lf 8523849851)) (node (node (lf 12282159239) (lf 16912810108) (lf 12282159239) (lf 12282159239)) (lf 1396149973036613654) (lf 136904298930391) (lf 3350935)) (node (node (lf 999903581619536014) (lf 14227955796) (lf 999903581619536014) (lf 999903581619536014)) (lf 35738356211759) (lf 17114587351) (lf 3506487))) (node (node (node (lf 84122371432581) (lf 3228009) (lf 84122371432581) (lf 84122371432581)) (lf 96768366002340) (lf 963883583311200390) (lf 139104127393965)) (node (node (lf 29139004465157) (lf 16644243480) (lf 29139004465157) (lf 29139004465157)) (lf 11879702673) (lf 15101206733) (lf 1711436586065690684)) (node (node (lf 119307280507017) (lf 105565330604086) (lf 119307280507017) (lf 119307280507017)) (lf 12685107355) (lf 6376087579) (lf 3277077)) (node (node (lf 12953329821) (lf 15772418144) (lf 12953329821) (lf 12953329821)) (lf 12819325111) (lf 1859683) (lf 3522881)))) (node (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 17047576702) (lf 319523) (lf 319523)) (lf 1153027620231151792) (lf 125909249589412)) (node (node (lf 96216999387271) (lf 3309947) (lf 96216999387271) (lf 96216999387271)) (lf 3288703013) (lf 1695939) (lf 17248936113)) (node (node (lf 117110136348821) (lf 1376291) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 5704818709) (lf 17249067261)) (node (node (lf 1286173) (lf 12885778496) (lf 1286173) (lf 1286173)) (lf 33538661785629) (lf 12839366270349736509468) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 6778626117) (lf 130857387704518)) (node (node (lf 7674638256168252850316) (lf 11275468816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8707709976289488437388) (lf 1062963875027648652) (lf 2056403)) (node (node (lf 10268893331) (lf 12215189558) (lf 10268893331) (lf 10268893331)) (lf 103915996881045) (lf 122610110881991) (lf 17249018049)) (node (node (lf 12819112087) (lf 1597547) (lf 12819112087) (lf 12819112087)) (lf 139101174472861) (lf 15101321435) (lf 3326257))) (node (node (node (lf 11208417415) (lf 3391845) (lf 11208417415) (lf 11208417415)) (lf 100617059360903) (lf 6912860231) (lf 68726792429645)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 16040714383) (lf 8523833403)) (node (node (lf 7896026202252887867526) (lf 12080144436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 104465887019174) (lf 123709622493337) (lf 3490053)) (node (node (lf 35736342732825) (lf 139652204838996) (lf 35736342732825) (lf 35736342732825)) (lf 69823216672815) (lf 6510338129) (lf 3440955))) (node (node (node (lf 684626317392527492) (lf 3244397) (lf 684626317392527492) (lf 684626317392527492)) (lf 96768365985928) (lf 7047094343) (lf 69826438291503)) (node (node (lf 83418980732527781374738436) (lf 11275567132) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766673) (lf 1008921229322190992) (lf 139105000063164)) (node (node (lf 7969714099905612644488) (lf 117659958689846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16845889723) (lf 6510305365) (lf 3277079)) (node (node (lf 15100813465) (lf 126459138850916) (lf 15100813465) (lf 15100813465)) (lf 140200551833775) (lf 1053968771944571074) (lf 3260741)))) (node (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (lf 55528894341157) (lf 1153027620096835744) (lf 61029942616135)) (node (node (lf 13892706439) (lf 3416479) (lf 13892706439) (lf 13892706439)) (lf 7315234853) (lf 1053962173398220994) (lf 130857723101360)) (node (node (lf 7822230218758660702340) (lf 548899) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 837769598330101906) (lf 118761551708356) (lf 141304358969569)) (node (node (lf 4093878285) (lf 139650862661696) (lf 4093878285) (lf 4093878285)) (lf 95509714816837451367415836) (lf 53332690034775) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3342687) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 55531042086981) (lf 1071983720075411622)) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 7449747535) (lf 1728691)) (node (node (lf 12282175639) (lf 14228455508) (lf 12282175639) (lf 12282175639)) (lf 846776247694688404) (lf 999917878962176198) (lf 3162371)) (node (node (lf 14966546583) (lf 16912449603) (lf 14966546583) (lf 14966546583)) (lf 139100905906333) (lf 140202833862863) (lf 3424565))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (lf 1035927981531660455) (lf 6912794631) (lf 16980484325)) (node (node (lf 29139004465171) (lf 13087473688) (lf 29139004465171) (lf 29139004465171)) (lf 35737416622097) (lf 53331750412305) (lf 16980598971)) (node (node (lf 18143619751945) (lf 123157382692916) (lf 18143619751945) (lf 18143619751945)) (lf 855784546461073558) (lf 1008925627905638552) (lf 3293453)) (node (node (lf 53330676293661) (lf 14362173526) (lf 53330676293661) (lf 53330676293661)) (lf 12953575611) (lf 141302345490649) (lf 3211583))) (node (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (lf 385059) (lf 1477237857751449668) (lf 17114718439)) (node (node (lf 117108257235091) (lf 10469531676) (lf 117108257235091) (lf 117108257235091)) (lf 12953460905) (lf 5704933395) (lf 1720444884832075838)) (node (node (lf 972865490711117960) (lf 12214689846) (lf 972865490711117960) (lf 972865490711117960)) (lf 1548349) (lf 6107602973) (lf 3424537)) (node (node (lf 88521223381137) (lf 138553766936676) (lf 88521223381137) (lf 88521223381137)) (lf 1581121) (lf 59930162520101) (lf 3408201))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ba36cc64b0db1 0x168c2974a1f88b6 0xdfc37b4a2188c2 0x1dfc44888449447) (w 0x8d41dc8340944b 0xc4c1ac4a278226 0x44c11783409453 0x28b636787009457)) (q (w 0x69a517c4fb0a61 0xa4a518c2ab055a 0x1c021f0c3e107d6 0x227c42b4a338d52) (w 0x1d74412853490af 0x28de0b38a358ef6 0xcb251cc4b3011d 0x28f61838a3b81da))) (q (q (w 0x1ff451fc8a91049 0x290e45487c69483 0x58c1a58a458ef6 0x29260768a47860e) (w 0x89a525c89f1139 0x1c39f87410f26 0x293e16c80a2949b 0x58a528c6bd0c71)) (q (w 0xdc2274a538256 0x1bc428f85210cbe 0x1dea52ac5090dba 0x29662988a57947e) (w 0x296e38086ab0695 0x1d4c3ac88ad0f9e 0x14c252ec829105a 0xc1c1a54a5f8d62)))) (q (q (q (w 0x298e36d86f094c3 0x4a532c1410a81 0x229a533c0fd021a 0x3941964a699152) (w 0x29b6358838d14d7 0x29be18d83190329 0xa4a538c1f702f9 0x5f2539c3df07d2)) (q (w 0x17c43144a7583ea 0x1e3e44f878e94ef 0x29e636d871b0de9 0x206a53dc1110a41) (w 0x266a53ec8251152 0x1aca53fc9f103fa 0x1f9a443c75d110e 0x1c544ce4a81913e))) (q (q (w 0x1cb44cf4a838e42 0x202a541ca83143a 0x1b6c37a4a85912a 0x2a264548840950f) (w 0x2a362ed8a8b914e 0xa4a547ca7d0a31 0x22443df4a9187f6 0x2a4e42085da8f7f)) (q (w 0x1fb43ac88490bb5 0x264254bc403152b 0x29d60be81f714ea 0x286450d871b1335) (w 0x22144154a999506 0x290c3dd4a9b90ce 0x2a7e1fc835c953b 0x2072550c3f906b1))))) (q (q (q (q (w 0x2a244124aa3913e 0x1d7445387029513 0x2a9e3ae87ba954b 0x1fb4424c84b1091) (w 0x2aae54087bc9553 0xcba556c6cf0df9 0x2abe41087590f86 0x210a558c6a90df9)) (q (w 0x1b3c37f4ab3913e 0x2ade36d86f2956b 0x8a411889fb0525 0x2aee1e887009573) (w 0x95402e4abd8d9e 0x2b0645487e4957f 0x1e22561c719150d 0x1f942054789912a))) (q (q (w 0x2b1e453875d158b 0x1f92098c7730261 0x102c1a487739486 0x2b2e0f581c69593) (w 0x240a566c2290525 0xa4a567c8f90222 0xbfc20f4ad185e2 0x2b560f581c895a7)) (q (w 0xca256bc307065d 0x1bf41ed4329860e 0x1be256cc6ab0612 0x1dcc2054adb8cbe) (w 0x1eac41e881095bb 0xa4a56fc285091a 0xd6a570c64f0d0e 0xc5c19d4ae384a2)))) (q (q (q (w 0x4a573c10515cb 0xbfc20b4ae9820a 0x2bb6114834095d7 0x1bd2577c3c906b1) (w 0xfb420e4af18762 0x1d3c3d64af383ea 0x141c29047ad850a 0x2bde519852e95eb)) (q (w 0xf9457cc25106b9 0x2bf6128805c95f7 0x1bd257fc6af0c15 0x1b7c1494b01877a) (w 0x29962e78a649607 0x1dd2582c1eb02ed 0x42c4ad4775911e 0xcea567cacf0212))) (q (q (w 0x1d3c3bc4b078626 0x2c2615282928ef3 0x4a585c89f0f79 0x199437c49bd937a) (w 0x2c3e42587c2961b 0x2abc28c4b119042 0x207a589c307155f 0x146458ac85b110a)) (q (w 0x61c06a4b178c16 0x40c58dc31b1633 0x2c7e129863c963b 0xd72590c3bd0675) (w 0xfc41494b238496 0x2c9656088a687e3 0x2082563cac70e05 0x161447848219096)))))) (q (q (q (q (q (w 0x2ca61f28358964f 0x5da595c6550df1 0x16f42a24b2d8406 0x2cc64548860965f) (w 0x1b543804b3390aa 0x2cde35f835a966b 0x5d259cc6dd0ae9 0x1ac428c4b3b83ea)) (q (w 0x1eae3d58284967b 0x17ae0fb85c30bd5 0x1a9259fc25504e9 0x14c25a0c66705ea) (w 0xc4c5904b439466 0x50c09c80129643 0x107a5a2c9c5130e 0x101a5a3c201076e))) (q (q (w 0x1f1c1a64b498ee6 0x1efc4504b4b8eba 0x228644888a08f7f 0x1a7a574c11915d1) (w 0xf441a44b4d8ce2 0x2d463f28406969f 0x2d4e1e88b490691 0x5fa44eca811139)) (q (w 0x1c744eb4a81820e 0x15ce2b985d296ab 0x2d5e0e781c7099a 0x2d4a5acc6e50d81) (w 0x21ea5adc38d03be 0x2d7633d848d150a 0x1d64456882d15ed 0xd243e587cf0ea6)))) (q (q (q (w 0x20a23acc3d10b4a 0x2d7e4568af79122 0x1aac3588abb0a5e 0x20023acc5a50eb2) (w 0x2d8642288019122 0x1c2a5b1c5db090a 0x22443e54b658db6 0x1c041a487cb915a)) (q (w 0x2da6447874496cf 0x1b025b5c0070f4e 0xeec1494b6d8dce 0x94c3ac88d896df) (w 0x2dbe1d48b6e96e3 0x12340038b691019 0x1bf41e9867a96d3 0x1b9a5b9c6cf145a))) (q (q (w 0xc5c36080d506f6 0x236c5b888d496eb 0x238c362823f0e6e 0x2dc622986c90a96) (w 0xcf25bbc89b0ddd 0xc1c1954acd959a 0x2dee353860896f3 0x23ca5bec3130679)) (q (w 0x2dc63628b710e3a 0x1b225bfc5a50a5d 0x2e0e2948b818abe 0x1c413b4b858baa) (w 0x2e260c58574970f 0x102a5c5c3150525 0xdfc19d4b8d87a2 0x2e463578348971f))))) (q (q (q (q (w 0xa4a5c9c3070691 0x1d321d5c3ab077e 0xc5c06a474d8e9e 0x2e5634c82768e9f) (w 0x181a5cbc2310c2a 0x2c9c4704b998d5a 0xa4a5b8cb71164f 0xcf419d83ef0556)) (q (w 0x4a5cdc3131452 0x1ca45b84b9d8202 0x2e7e51f889a96e3 0x1f3c5d0c84b1059) (w 0x2b960808ae49747 0x1c025d2ca2b0026 0xc641494ba78d9a 0x2eae1e88b929753))) (q (q (w 0x1ef25b8cb710d89 0xf7420c4ab39566 0x2aa65548406975b 0x106a5d7c42d08dd) (w 0x13ec2974bb186fe 0x2aae55584069767 0x19a424f4bb5865a 0x10b4351869d0992)) (q (w 0x1a8c154869a976f 0x2eee2a586c29773 0x19c25dec1ed0171 0x11ba5dfc69b1772) (w 0x1b8c1494bc1899a 0x227644e86ee9787 0xc1c0f2838f16a5 0x2f1e5d1834c978b)))) (q (q (q (w 0x2f2609583070a6a 0x212c4024bcb8b4a 0x2f3e0f681ca979b 0x29ca3c2c75b0f09) (w 0x7bc20f841d0766 0x2f4e07388f897a3 0x2f563a38745000d 0x5a25ebc37f1479)) (q (w 0x13dc34d4bd98efa 0x1a8c257867097b7 0x6240e54bdd8d3a 0x2d662868b5897bf) (w 0x220a5f0c43912c1 0x195434f4be38f5a 0x58a5f3c4db17cb 0x22543a14be98242))) (q (q (w 0x191c33d800710f6 0x1bfc10c81270b4e 0x2fae1a4834f1576 0xd625c7c0d7171d) (w 0xce25f6c2591752 0x139445c4bef8626 0x2fce1bb86c097e3 0x9641498bed0632)) (q (w 0x1f463ad87d097db 0xa4a5fac3170025 0x1cdc49c4bf7849e 0x6b25fdc25317f3) (w 0x3b456b4bfd8312 0x1d6e3ad87c495af 0x11fa3e2cb6b0509 0x8dc5f74b6b8ffe))))))) (q (q (q (q (q (q (w 0xbc258844c97ff 0x8c45cb86150c2e 0x300e38e899e9803 0xa12602c71d12d9) (w 0x203424647a78f4e 0x30261d08292980f 0x302e1dc83a70525 0xd0419d822f17e9)) (q (w 0x303638e8a1697eb 0x194c35c83711599 0x303e3948a1c959b 0x17245c44c118e3a) (w 0x30443624c138dc2 0x305e38e86c4982b 0x30663de889f0ef9 0xcba60dc8570ffd))) (q (q (w 0x1d443de881d167a 0x1ef60f680ba8ea3 0x1e240ec0350675 0xaac19d4c1d805a) (w 0x308639486c4983f 0x2d3a611c0ed065d 0x200a56ec3d115ba 0x30963c08803910a)) (q (w 0xc7a5e9c0ed17a5 0x1aac55d40d181a2 0x1f1c4538b4f184f 0x102a615c75d1853) (w 0x6241be4c2d8fd2 0x30c603388b6985f 0x1462619c66d0c29 0x29140b44c358866)))) (q (q (q (w 0x23f261bc0ed1726 0x1c0261cc1e503b2 0x3245ba4c3b8d56 0x54009850f0322) (w 0xb441678beb03a2 0xc3c35586fb0572 0x8fc1a78121169e 0x2a8c3be4b7587a2)) (q (w 0x1940b4851917d7 0x160c2464c3d81d6 0x1c3a28747101a 0x30044ff8439187a) (w 0x25ac0938b7504ba 0x16842d386b1061e 0x2d3c5c9834f0b3a 0x186c3e388a71852))) (q (q (w 0x284c5088513047e 0xf440f289bf1262 0x1cfc0034745930a 0xc145c7473f8e82) (w 0x27fa3a0c30712d6 0x146421c894f1802 0x1ac4183896b0e82 0x2e9448947418a26)) (q (w 0x16c2168587129e 0x87413b894e8e8f 0x25ac61b8c2300be 0xf440f2823f0e8e) (w 0xb741bf8741130a 0x1f9440d840b080e 0x10b43a2875d0f76 0xf440f2863300b6))))) (q (q (q (q (w 0x1d063628c15130a 0x1d063a08253129d 0x26743a2c7370d89 0x161461087410e8f) (w 0xd45ce474196e2 0xc4c6058bef0676 0x2dd606786c0901b 0x14ca5c7ca3f0f75)) (q (w 0x13ec0958a5314ae 0x2e765e3853294af 0x14d2600c12b060e 0x194c5e14c158242) (w 0x30a62ea8b809787 0x20323a0c7410a26 0x7e420a480d84b2 0x30f61298938986f))) (q (q (w 0x1fa43bfc8910efd 0xdf2620c163187f 0x1b6c3864c438632 0x311e27d8b7e988b) (w 0x2f8a624c2b30781 0x1c04163867b079a 0x1940b44be38dfa 0x103456088249897)) (q (w 0x1a8c264846e9583 0x152c4a04c4d885a 0x2140f681b0989f 0x25545e5898e98a3) (w 0xbc0094c5392de 0x9dc35f83170a4a 0x2fd411482a7067a 0x142c0094c5595d2)))) (q (q (q (w 0x2ba419e86c1045e 0x11bc24d8c551716 0x2fd43648acd0a96 0x16c5748633049e) (w 0x163447b4b8b885a 0x10b412e880d18ab 0x2fe2406c94b00b6 0x20a43a988ad1576)) (q (w 0x25445bf86cf0b4a 0x114c360871309f2 0x19c5de88b697f3 0x2ef63ae877b02ce) (w 0x1f1a62bc12b104a 0x14cc358834d177a 0xf1449c81e518ae 0x30745fc86e70e42))) (q (q (w 0x10b45748453067a 0x24dc095894b129e 0x24e420981ce8e43 0x20a43a988ad1576) (w 0x254436785a50a6a 0x1ae418b871302ae 0x12644a784530e42 0x11bc26684c909a2)) (q (w 0x250449b812b085a 0x4c01c852482af 0xcec1a086bf062e 0xb3c164825902ae) (w 0x152c4068287051a 0x18cc31a823f0d92 0x10b402d8ae916e2 0x30845c5894f0d8a)))))) (q (q (q (q (q (w 0x14cc358834c82af 0x1d4e22586168e43 0x1c82406c6b10a65 0x2d32390c7c7104a) (w 0xd0418b80130472 0x30fc0b347c78676 0x16344ea4829881a 0x2ba6610874102ae)) (q (w 0x2d361278c0b1749 0x10b45748903127e 0x1d040ab89d100b6 0x2ba6127893e82af) (w 0x5a25c5c3f90e25 0xb745f34ba581d2 0x226c20685db0dde 0x275a5dec7e51082))) (q (q (w 0x1cdc38e898d178a 0x2fe65a48b9297cf 0x24fc1298be712e9 0x8fc4ea895b0d8a) (w 0x55c610874116e2 0x2f9e2a586c88e83 0x2f2c4c24c578e82 0x16c5d74c5993ca)) (q (w 0x31760c381aa98b7 0x2f2c5e28737131d 0x2dc46108c5718b2 0x1b025e2c453047e) (w 0x7440c486e701a2 0x316c24c84d1099a 0x4841e4858d11f6 0x2dfc29a8a2d09f2)))) (q (q (q (w 0x2ef43ae8825114e 0x1cdc62981e5071e 0x2f144c089770b4a 0x1bec62b8c590d9e) (w 0x18cc31a823f08a6 0x2f160ab8c2116e2 0x1e1a5e5c085016d 0x1c744c347879126)) (q (w 0x2f9c2374c53978a 0x316602d8c57885a 0x2f925fcc38f17f1 0x226c20686ef05ba) (w 0x1aa4390875d0fca 0x1c744f38c010256 0x114c62c84c908ce 0x2f143a08635047e))) (q (q (w 0xe3c5b881e518a6 0x1e0c587832c8e43 0x2c3e090875d82c6 0x300c5e287211821) (w 0x176a390c737178a 0x59a5e2c5351512 0xbec05b4be5984a 0x2fee5fd87209807)) (q (w 0x253a612c44b0a4d 0x1c84629c2531842 0xa2438486e698b3 0x1adc3298bed06b2) (w 0x16944a847098d72 0xc6c3604bed9282 0x229c5b94c5b8a16 0x2ef444a88a910f6))))) (q (q (q (q (w 0x2fb424686cf1016 0x1c7449d894912a2 0x31641c785890af2 0x119c25c86350c36) (w 0x2c625b8cb7103ca 0x142c58e4b738206 0x55c5b88934963b 0x2dc45fd893496e3)) (q (w 0xfcc3894b7182ae 0x25543ac8c04977b 0x1c844ae89530e6e 0x114c11f8b7104a6) (w 0x25ba0abc46702ae 0x55c3624721987a 0x55e02d874118ae 0x55c3a0c5590d91))) (q (q (w 0x34e069851096e3 0x244a5fdc8a90ff9 0x154c3644c058b0e 0x1b0262bc157187b) (w 0x30f42374c598a22 0x318603a80b898bf 0x2d6a631c18b0355 0x30f44f24b5b860e)) (q (w 0x8fc39b899d0eb2 0x55c608898508a6 0x73a3accc531842 0x1d643624c53899a) (w 0x319639b899e8eb3 0x3162555caab0655 0x2b545ab818706a6 0x1b0262cc42d03d6)))) (q (q (q (w 0xdd406886e701a6 0x3462168b570392 0x240a069c5850eb1 0x1c2462c8b578b1a) (w 0x11bc24c84cd09a2 0x10b43a086c90aa6 0x55c2ea863300b6 0x240a384c7590dd2)) (q (w 0x7d40f5898d16b6 0x11bc24c84d101a2 0x1b244e889750aa6 0x16c216823f0e82) (w 0x317a068c3210baa 0x344266805b085a 0x1ba40ab86330e12 0x1502068c0d30eb2))) (q (q (w 0x30f44e347098a0e 0xc7e18f8b6c96b7 0xde61bd83790d81 0xde40e6837317e5) (w 0x4fc09b8511063e 0x5b4237849909a2 0x10b45b886c90aa6 0x1ba40ab863300b6)) (q (w 0x5b606883210eb2 0x16c216853d1781 0x126c0a0846e863f 0x10b4068831f02da) (w 0x275a068c15700b6 0x55c06887410b0a 0x2a1441c40d18eb2 0xc7e2d8816d891a)))))))) (q (q (q (q (q (q (q (w 0x2ef21b9c36f0785 0x2e8c299437b8dc6 0x3421a8c3510a23 0x34c4ad40d18e3a) (w 0x34606881570e82 0xf12069c3ad1811 0x302c5ab453d8556 0x11bc24d875915d2)) (q (w 0x1d0462b805b085a 0x1f1a2d8c15701a2 0x4c12e82350592 0xd0419d83170626) (w 0x16142d8425d97ea 0x126c24784c904ba 0x55c5338c5708de 0x16c31a86e901a2))) (q (q (w 0x3182068c759085a 0x34436241578602 0x97627d8c0081a3 0xd3a237ca9d0659) (w 0x275a2d8c40b0ee6 0x153c2aa89e704ba 0x254412989870d92 0x3444fa8453047e)) (q (w 0x18ce258861484bb 0x23cc3acc55b0d91 0x97606889f504ba 0x295a3e3c4c90bc9) (w 0x261c48a80e703ae 0x275c4a88253169a 0x1b242a7855513ce 0x9744b6875911e6)))) (q (q (q (w 0x285c02d842d08a6 0x3444fa8739133e 0x3104206425d8d8a 0x2a16283852294cf) (w 0x976362871d04b9 0xd62574c8a910a9 0x12bc34e4b4d827e 0x119c2af4b6d8d46)) (q (w 0x18a4353870496e3 0x14cc3568628977b 0x106417580d29783 0x15543634bf3883a) (w 0x30062a786c697eb 0x1bcc35c82a50671 0x26405c4c098552 0x315e44888ac9883))) (q (q (w 0x18ea62cc7350d89 0x1ce46004c5f8bea 0x2166450885898c3 0x20745f748a18dde) (w 0x16cc29f481d8626 0x5344de4c678a1a 0xe8c1d9829298d3 0x31ae2e1870e8747)) (q (w 0xd6a636c209083d 0x120a637c05900b6 0x19dc56f4c719836 0x1ab43164c738cea) (w 0x31de520848298eb 0xcf263cc5f50c71 0x31ee086817f005a 0x18b263ec2ed0839))))) (q (q (q (q (w 0x20b4357884b10d2 0x107c1f183a2905b 0xe8c5d64c7f883a 0x31fc17c82ed0526) (w 0x14cc4168350975b 0x3206425885c905b 0x229a58acb150c0d 0x315c43248a7954e)) (q (w 0x107c17c8a72954f 0x22144334c578832 0x19cc229863e90cf 0x216e442885a9907) (w 0x32160be802b02f1 0x14f2643c7350d95 0x14f619e833b06d6 0x1072644c1090681))) (q (q (w 0xeb40698a730592 0x107c17b8a729917 0x26416d4c8d8832 0x322c53982eb191f) (w 0x322e64683ad01a6 0x14ca648c25906ad 0xf9c1ab4c7598ea 0x32562a487089927)) (q (w 0x325e015802d0681 0x1bca64cc1890355 0x2ba44124c9b8cbe 0x116c21c85330c16) (w 0xb2c58448258be2 0x2c262c9891095d3 0x14431d4c9d8212 0x212c4028484993f)))) (q (q (q (w 0x328635a870c900b 0xcf2651c6bd0671 0x1d340034ca58d7a 0xdfc1e484188e9b) (w 0x32a612d835a994f 0xfc2655c099039d 0xa341e243f187ee 0x32be11c833c995b)) (q (w 0xd6a658c2d306ad 0x32ce1898a29059e 0x18aa65ac6df0526 0x307c19e4cb78be2) (w 0x1fbe3f887ee983f 0xfd41ae82d1039d 0x32ee1f88a289973 0x6c265ec4f50175))) (q (q (w 0x17c43164cbf8062 0x32cc5cd4cc188b6 0x330e1f38a289737 0x1e0a662cbc30e19) (w 0x14c0584c819902 0x3343604053809e 0x7f4539841c998f 0x116c27d882c9993)) (q (w 0x21845fd84829997 0x2fee660843910c3 0x2192666c05706ad 0xe9414948659122) (w 0xa341e34891876a 0x17d431b43c7850e 0x18fe339863e999f 0xd72668c02f0a45)))))) (q (q (q (q (q (w 0x1a1c5e14cd387ca 0x102a66ac7110e1e 0x4fc5504cd78fde 0x2a4466a4cd98626) (w 0x107a548c67f06f6 0x1c3a66dc3ad05f2 0x33765e1829307e6 0x293a66fc43913fd)) (q (w 0xcc51c44d789ae 0x1b9e32986e69473 0x11b2347c64f0d1d 0x10b4238446d885a) (w 0x17de21885f688e3 0x113a226c42b0899 0x10ac228444f8856 0x19c6326867088a3))) (q (q (w 0x196a32ec6450cb9 0x85c123465b8c8a 0x92610b8248848f 0x1412188c2190621) (w 0x108c2214505884e 0x119621284648887 0x19f2111c2150445 0x191c33d467d8c8e)) (q (w 0x17ce32485f28cf7 0x892113c215044d 0x53c57d4225842a 0x2bee3208cc0949f) (w 0x3022660c72b17e9 0xa2c5db4c098776 0x32360fc8c8c976f 0x31ca52ac49d14a9)))) (q (q (q (w 0x7e46454c738c8e 0x2b661838ad89917 0x1a526c2151499 0x1d0c003474b8e96) (w 0x1e3a480068e87 0x9a3a4c757004d 0x1da406240278eaa 0x1d563d18284818b)) (q (w 0xa123abc7a50509 0x1ee418842858f52 0x1da63e983688623 0xda23d1c7d506d1) (w 0x202424643698fae 0x1ea6405848c8f4b 0x12323dcc80f0919 0x204c24647d39022))) (q (q (w 0x131e40a84c6891b 0x17ca282c8190a09 0x213c2f947d590a2 0x17ce42985f28faf) (w 0x1aca404c8890d65 0x222c359480b911a 0x203e44c86d88d67 0x1da236cc8970db1)) (q (w 0x227c3d147699152 0x202644f88088f47 0x9a3b2c8850ec9 0x22142634027910a) (w 0x1e0e4258782898f 0x3123a4c84b0e91 0x1fc43b340c59096 0x1f7644987dc8ecf))))) (q (q (q (q (w 0x1e923aac8930ea9 0x22543a147a59126 0x1d5e44a87568e87 0x1f5a3d4c8950f51) (w 0x223c3b647d7912a 0x1e5644787948edb 0x1fd23cec88f0f39 0x223c43747f1911e)) (q (w 0x1f5644787d48feb 0x1a3fbc87f0fed 0x21fc142400790fe 0x1ee643f87b8850b) (w 0x1e2a3afc83d0ebd 0x20f441a478b907a 0x1d2e41e874a9023 0x1e623e9c83d0fa5))) (q (q (w 0x1f8c3c647998fc6 0x1e863f187a08f1b 0x1eda3b8c7e30ee1 0x26e400947b78fc6) (w 0x125e24b80128fc7 0x4a217c42f0025 0x2484009442b8856 0x20564db80129027)) (q (w 0x4a210c4210025 0x10c4009442d885a 0x124624880128863 0x4a24ec49d0025) (w 0x26b40094819927a 0x20f64d18012906b 0x4a425c98b0025 0x2714009484f9382)))) (q (q (q (w 0x214e4d3801290a3 0x4a437c9730025 0x237c009487f9362 0x22264d58012910b) (w 0x4a445c9590025 0x2404009488d917a 0x46008849e8027 0x127a005c00b093d)) (q (w 0x86c2f9400f801e 0x17ce10d87d6893f 0x29523eac21b0fa9 0x190441247d78926) (w 0xc2c18487c4904b 0x307c016823a8f8b 0x444de488f867a 0x224e507800b001e))) (q (q (w 0x22560a181391379 0xd2a44bc2530c75 0x227e45888998fa2 0x1a9436f82f50781) (w 0x22a632f86f90de2 0xf1245ec53d06ad 0xcf430a83150cc6 0x237e1188ca50682)) (q (w 0x1a6e33084ef0d35 0x1b8c60f83c50675 0xc5c19e49018d72 0x24f61f883589243) (w 0x2f524acc45b12c5 0x14c429a850308ba 0x262e117833c92e7 0x13a42f149a38626))))))) (q (q (q (q (q (q (w 0x26ae285842a934f 0x28ba4d6c52714f6 0x4e444549b194ba 0xf8c20e49b78286) (w 0x270601a83389373 0x271627f84fd16d1 0x151a52ac21d0c15 0x2cf41964b698b3a)) (q (w 0x2c0a59ecb0b1546 0x2c0e37c86f50552 0xa4a670c6db0e1d 0x2f5217bc2f705d6) (w 0x168459a4ce38246 0x3396080883c966b 0x1bda061c0c30305 0xc546174ce78d72))) (q (q (w 0x171c2868b8899d3 0x52c06a4ceb8dba 0x4040c383170a1e 0x283c17b88ca99db) (w 0x4d4003877699df 0x33ce187834a99e3 0x18044044cf58246 0x33de2e288928c03)) (q (w 0x1bd267cc6b10695 0xa143ec4cfb8dbe 0xfb46704cfd873e 0x3406003876e99ff) (w 0x23f211dc2a50475 0x1482152c8bb03da 0x4642904d03822e 0x17342e388929a0b)))) (q (q (q (w 0x342606c874a9a0f 0x2c00780111095 0x343635583489a17 0x285c005800f10a1) (w 0x34461f6841a9a1f 0x254689c0850161 0x338e0938ce29a2b 0x296a67fc71b19fd)) (q (w 0x213442087d114d2 0x12cc019844e94b7 0x345e08b81b10a4a 0x34660a581511379) (w 0x1bfa634c15518d1 0x1c0a68dc2bd057e 0x5a268ec2bd057e 0x7bc6884d1f81ae))) (q (q (w 0x1e9443a865c9a43 0x191414d84a51a47 0x348e3228d22894b 0xaf415d8d0d1a35) (w 0x34463928d109a1b 0x205a692c7550f5d 0xa6c32e48178f4a 0x323e1fa8c8e9a4f)) (q (w 0x3382694c71716c9 0x1de42464d2b87f2 0x34be3db848c9a5b 0x34c615e82bb069d) (w 0x3442680cd0101f1 0x11c3164d1183de 0xafc15d8cb69a67 0x130426286289a6b))))) (q (q (q (q (w 0x34ce0228d329a6f 0x28723d9cbd50f65 0x19fc3514d398b9e 0x34f62f886069a77) (w 0x2fba69fc4dd180d 0x12ac3074d418762 0x1ae437a460f894e 0x191c37e4d43867e)) (q (w 0x1b5c3804d458c96 0x12ac3034d47879a 0x352e2f88d329a93 0x1bc26a6c5070a49) (w 0x12fc37e4d4f8caa 0x1bba6a8c5a70bb6 0x101a6a9c6590532 0x2fc6804d55879a))) (q (q (w 0x356601c842a9aaf 0x354a6adc4e5090d 0x1c4a5bdc65916f6 0x1e0c0b14d538cfe) (w 0x357e08c884e9abb 0x358628381170a49 0xd7a6b1c3c90e01 0x26646854d6582a6)) (q (w 0x21f643e867a9a17 0x181a6b3c5a70e01 0x1bfa6b4c6450c92 0x199c55b4d6b8dae) (w 0x13b405b4d6d8776 0x119c26c4d6f8136 0x173404d84ed0d02 0x1f4c43c865a89b3)))) (q (q (q (w 0x35ce441867a9ae3 0x18e26aac3851aa9 0x35b26bac68304b2 0x3c4294d778e2e) (w 0x35e64f080110016 0x121a6bdc3e3082d 0xf6a5b0c5db16c2 0x1ad438943db8fc2)) (q (w 0x35f61ca89108fc3 0x151a6bfcc690a81 0x347c6a64d818a0e 0x2d8442684330f0a) (w 0x351c56f4d1f8bb6 0x1dfc3f484069a8f 0x361661f81689b07 0xd2a6c3c6df0ded))) (q (q (w 0x309e5218a69184e 0x36263c08803090d 0xbe417683e11989 0x10f42414cc58e4a) (w 0x363653487009b17 0x106a6c7c6dd1125 0xa4a6c8c30303f2 0x1b7c31d863705a6)) (q (w 0x1be437a86670d6a 0x365658688929b27 0x33726cbc1050a41 0x35b46708b6505ae) (w 0x366e341863c9b33 0x113a6cec00f1ab1 0x1ad431c4d9f8016 0x368638e867f0e16)))))) (q (q (q (q (q (w 0x368e38586b50c6d 0x1c746d0867f01a2 0x36963e8886a9b43 0x101a6d3c3fb19a9) (w 0x16843e9489d913a 0x29141a74da98b4e 0x16846034dab82ce 0x2a8c28c4dad8b4e)) (q (w 0x285c0088d0e9b5f 0x36c62e789d69a1f 0x36ce283854b0a41 0x2c326dac8b10e05) (w 0x342a6dbc729077a 0x2a82685c5c70b9a 0x133c3894db982a6 0x2fcc16b80d29b77))) (q (q (w 0x2fce0fc8c8d1916 0xbe617c82ed0525 0x176a645cd6d07c1 0x18ea6b6c169144a) (w 0x26126dec5470d76 0x4640094dbf8b0a 0x290c1a54dc1822e 0x4146e04dc38fca)) (q (w 0x309e1e88c269b83 0x17da616c77f1859 0x309c56245f78ca2 0x270419d4ac587a2) (w 0x3716287842e9383 0x1c326dcc3131b71 0xbbc5e1829307e6 0x1a145df4dc785f6)))) (q (q (q (w 0x372604381b0977f 0x298a6e5c579063d 0x26405b4a638cca 0xfec3864dcd85de) (w 0xfd46484dcf8d0e 0x45c605833a9923 0x374e04a80b09ba3 0x1b0a6e3cdc70d45)) (q (w 0x34bc17146c38e3a 0x356e0338d5a9bab 0x137423f84c10bb5 0x34d669a840a9baf) (w 0x376621b86570c0d 0x176a6edc4b1089d 0x114c2404ddd9a6e 0x349669282e29bbf))) (q (q (w 0x37861e782430691 0x338c6f1c2450699 0x37963d587a70e96 0x379e25f84bb0c51) (w 0x1c44254ddd9bba 0x21ec33e4de980d6 0x2e401480b690f7 0x37ae170840c8053)) (q (w 0x18e26f6c24b06ad 0x97637d863704ba 0x1b1a6f7c38f0ddd 0x13942ed4df18aa6) (w 0xcea6fac1e31be7 0xb540514df78212 0x12642db81cb0392 0x37ee40488aa9bf3))))) (q (q (q (q (w 0x1b1a6fec72b0d8d 0x4f440c4dff8e3e 0x156c6fe4e01826e 0x381632f86f09c07) (w 0x3312703c4c9175d 0x195430c4cc58cfe 0x327e0278c9e9c13 0x2d8a705c55b1bfd)) (q (w 0x18fc3814e0d88b6 0xd6c027817a8c7f 0x384635485309c1f 0x71a709c71b1889) (w 0x1cb43634e158132 0x386651f8a2e9c2f 0x11c270dc7290d8d 0x150c70ec541099a))) (q (q (w 0x5f2710c50f1c3f 0x388e03481f3027a 0x389666d83e10831 0x389e0bc804d02fd) (w 0x1c4a579c72515e5 0x19b437b44d789ae 0x135e35c84d69c53 0x1852715ca5106ad)) (q (w 0x18e2716c663046e 0x1852068c63701a2 0x17d43094e2f8bea 0x26416480b09c63) (w 0x32c616b8cb09c67 0x38d60a4814f1031 0x317a71bc5070a85 0x33345144c5f84b6)))) (q (q (q (w 0x116c29a4ccd8626 0x38ee2fa80d09c73 0x1d3271ec29f1a45 0x12344b981250252) (w 0x2a6c3144e3f980e 0x2a6c3164e418a6a 0x1c4416683a29c87 0x2f440f783ed0832)) (q (w 0x1c3c6588bc29c8b 0x2c5a723c3f10e22 0x17c43208e498872 0x39362a48af49c97) (w 0x2f0651f8b311781 0x982727ce190ef5 0x22bc5164e518592 0x2a9e55386fe9ca7))) (q (q (w 0x2ffa58acb150a31 0x44c6574bff8772 0x395e15380b09cab 0x1b0272cc12b0a65) (w 0xc1c1964e5b8bea 0x35766ae87c29cbb 0x397e28f80370a41 0x3562540c0731501)) (q (w 0x39861a0833b062e 0x1492731c1e502c5 0x39c52b4e619cc2 0x16941e88a5c9ccb) (w 0x39a638e89c29ccf 0x1c42735cb110659 0xb640e74e6d8d0e 0x29ea737c71105b3))))))))) (q (q (q (q (q (q (q (q (w 0x13d42f44a7b8aae 0x73a739c72f1ce3 0x8c41a040a18142 0x39de33f870a9ceb) (w 0x2996283854d14c9 0x1c423e3c5b90f8d 0x17aa73cc6850b7e 0x17c24145eb8e46)) (q (w 0x39f6078832c9cf7 0x2d1a73fc3b70df1 0x7d40bc4e8185fe 0x3a160fa817e9d07) (w 0x282743c6110a49 0x170c38840a18b82 0x1a142e887109d13 0x226644c882e9d17))) (q (q (w 0x1062746c75b10bd 0x13342a14e8f83ea 0x83c0bc4e918a82 0x152c2a04e938ab6) (w 0x7cc03a81749d2b 0x3a666e184069d2f 0x200c2414e9b871e 0x3a7e10485e89d3b)) (q (w 0x150238fc71f0d89 0x152c750c53f00b2 0x5442a34ea38a0e 0x3a9e2a78c869d4b) (w 0x1852754cc21137d 0x7c42f34eab8cbe 0x26fc55e89889d5b 0x2e8445787290e6e)))) (q (q (q (w 0x109c21285a516fe 0x17042f14e699cd2 0x3ac603381669d5f 0x9d2759c5a51579) (w 0x11a42a34eb580da 0x3ae608585209d6f 0x105275dc5070a9a 0xc1c4044ebd94e6)) (q (w 0x3b060eb84069d7f 0x4f40ba4ec3872a 0x3b1e2e185e89d8b 0x185a764c50b0a41) (w 0x16cc59c4ecb8bea 0x2bc63998af09d9b 0x1bc2735ce6b0a31 0x12b4257851f0d6e))) (q (q (w 0x3b461e8834a9d9f 0x3b560958ed3860e 0xcaa76bcc591375 0x2c2c1954ed9871e) (w 0x1f446da4edb843a 0x3b7654687029b6b 0xcf2734ce690d89 0x39a44d44edf8a3a)) (q (w 0x2ea4b8c9711dae 0x3b862798e69810e 0x3b8e36d83bd1935 0x2692754c5851d51) (w 0x26824b8c97117ce 0x26a44b88ea99d52 0x247c69249719dae 0x1c5c6cc49b39366))))) (q (q (q (q (w 0x36660ef84069a4b 0x14fa76bc6850d45 0x153457a4ee588e2 0x25c44dd4af58222) (w 0x3b9e286854092e3 0x383a774c25304e5 0x1fbc2064e0f8286 0x3bb610181789dd7)) (q (w 0x1bc2777c4db0bd1 0x3bc636d865f0e2e 0x3aa2779c3251011 0x26a2754c9bb0e82) (w 0x3aa64dd8ea90eb2 0xcf277ac25306b5 0x7dc0bc4ef78222 0x3bee182832c9df3))) (q (q (w 0x3f419e4efd86b2 0x80c0ba4eff8462 0x3c0e1188b7c9e03 0x101a28ec51d0c2d) (w 0x3b45294f05871e 0x123c2748bbe9e0f 0x297c1a64bbf8e46 0x2c008883c9e13)) (q (w 0x33a2785c9d1001e 0x2f0c6058ce987e6 0x3c3617d82ef0526 0x15142a0846b1b89) (w 0x11ac04a8abe9b8b 0x2d4c2ec8b66957f 0xce2787c3d10d9e 0x2b42788c231062a)))) (q (q (q (w 0xba434e4ad185ca 0x3c4e37c83ab0d06 0x3c5612782e904e9 0x3c5e25585690919) (w 0x2b7a78cc67f0c79 0x91a78dc3d507ae 0x91e314862d0586 0x361a78ec5f5112d)) (q (w 0x1d326c3c2930756 0x221278fc0e101e6 0x23b4005800f0022 0x142c082874e9e43) (w 0x3b362868ecc9e47 0x31120cac3750329 0x297c1a5437587e2 0x3c9651f8a430256))) (q (q (w 0xacc793c36b0525 0xd72794c6f50de2 0xac1364f2b827e 0x1f141964f2d806a) (w 0x2c1609e8b048f8b 0x5e20cac1950391 0xbcc1384f2f8aba 0x2d0a798c0710456)) (q (w 0x3b62799c3d10b4a 0x2e6a79ac2150432 0x16144914f37925a 0x209627d88249e73) (w 0x116c57d8a9b0a69 0x35c0908f369e77 0x204a79bc16902ce 0x2dbc40e833b018e)))))) (q (q (q (q (q (w 0x28a466683570496 0x32ba79ec313125a 0x53c4094f3f821a 0x2074189833b018e) (w 0x24b41fa8b6f1e83 0x17dc1bb8cc69e87 0x94412982931026 0x331e189892d0452)) (q (w 0x20747a1835b122e 0xfd45b783390676 0x245a7a1c313125a 0x2dbc19c8f430462) (w 0x3d0e189892d07ea 0x3cf67a18f3d122d 0x3d0e0a781131025 0x3d1606381d711ea))) (q (q (w 0x58a7a1c0c71e85 0x35c0908d839b06 0x3d0c47a83951e8a 0x33341e48f3d1262) (w 0x3d1e1538f2c9e8b 0x4647a4c5931245 0x24c40638f451026 0x3d0e7a188f51e7a)) (q (w 0x9d43bf805f1e6d 0xdac2038ae90fd2 0xc4c49683570792 0x17dc5ba4f3786fe) (w 0x92c1298813159a 0x3c0c1178f3700ae 0x316449381e5122e 0xc4c7a18b7d0676)))) (q (q (q (w 0x3cde1f18dec96eb 0x247448b8f4101a6 0x2dd6189892d16ea 0x23d449881051e91) (w 0x34c5148c0b0a7a 0x2dd479e8cb3125a 0xac13b4f418626 0xd6c1288f411026)) (q (w 0x34c1898c0b0a7a 0xa4c15582a71e7a 0x2dd46598a2906d6 0x331a409c917125a) (w 0xcec19c89170462 0x32cc1ad8813103a 0x204e1898b751452 0x24b6409875911a5))) (q (q (w 0x204c46987411e71 0x24b44938f3d1262 0x24b621c860a9027 0x2b8a4c5c1191315) (w 0xac1394b7582aa 0xfd41ae4cc7845e 0x204c4974f3d8496 0x31e612c8c789027)) (q (w 0x83627a820d0171 0xcf2558cab10a61 0x4ac1a64f418d7e 0x2f1e5e385309e87) (w 0x24ba7a2c67f1889 0x1ac55f4f498d8a 0x3d2e610892e957f 0x1bfa166c2cd14a1))))) (q (q (q (q (w 0x3d3e1e88f4d8f96 0x3ce27a8c4b10899 0x3d2c49886c90a96 0x3ce475389269e73) (w 0x2da62298b689e73 0x86c10c84fb1011 0x86410b8f429ea7 0x1b3c2d286fc9e87)) (q (w 0x3d4c4558aba9eab 0x1c7449986cf0b4a 0x2494409891b0d8a 0x249c3a2891d1e72) (w 0x3d2e7a5893118b2 0x3d2e7a587411245 0x22c47998c171265 0x3d0c3e787d11742))) (q (q (w 0x24747a588d30256 0x249462c89270e8a 0x204e409891b1e72 0x151a6cdc24f1b35) (w 0x19fc5ee4f4b8242 0x7d475e4f538e4a 0x3d5e1d08f109d7b 0x31f27acc1d502d1)) (q (w 0x389466d80d307c2 0x204e409892e98fb 0x389631c84cf175d 0x3d6e0a1806d02e9) (w 0x15647aec7370d8d 0x248c79a891d125e 0x3d7e40989191616 0x3cd64098f351231)))) (q (q (q (w 0x1cdc17f81ef083d 0xdfc47a8917125e 0x2474197832b01ca 0x8647af88d31e6a) (w 0x2c2c4098919042a 0x1cc1158276842b 0x94c1e48e2a8433 0x3d5448d84070ce6)) (q (w 0x24cc1c78f4303ca 0x246439b871d123a 0x22ac3e487e71026 0x249c3628917042a) (w 0x248c49786c90aaa 0x10342c48dd491eb 0xe3c0f28df50a02 0x247433a85a516fe))) (q (q (w 0x155439b8933124e 0x9ec36486c5182e 0x2464495891f04fe 0x116c318845b1026) (w 0x86c10b88f51252 0x210c41387e71246 0x856497821510c6 0x24bc10a874111a5)) (q (w 0x19fc12e42159246 0x161439a8926842f 0x8567a4892f042a 0x149210dc5131705) (w 0x3084498425d8d6e 0x1a1c4484215842a 0x9fe1738c4084f7 0x2022409c4cb0bd9))))))) (q (q (q (q (q (q (w 0x128c2cd48d38daa 0x12ec3548b7e91eb 0xc6461749179aa2 0x246e26d85da9233) (w 0x854497491d8b3a 0x14d46418ab0842b 0x85479c8924923f 0x248e039817e842b)) (q (w 0x113210ac215125d 0x10cc30649258072 0x24a633386f8924f 0x24ae33284ef0d49) (w 0x127a46ecea911b9 0x10a43ea449f8852 0x10a621485f28fab 0x3d122f9c5071d29))) (q (q (w 0x1c5c771492f8e2e 0x24ce0a88abe9263 0x240255fc6451e2d 0x3471049018db6) (w 0x2efe24d8bbe9707 0x31f24d6c1111359 0x1c946454c2f8e4a 0x2dee14b8b7a98fb)) (q (w 0x365a641c3171dfd 0x1c545434c8b8a16 0x35061148d409b2f 0x37562bb85830919) (w 0x342610a80e31a11 0x1be46a186b71d0d 0x388608b83bd0dea 0x376a6cec0111b39)))) (q (q (q (w 0x1be435b85250072 0x45c1de8b011a86 0x3a1e0a9896e9c57 0xcba74acef30a31) (w 0x1c645b24ea98442 0x39c63918e709dc7 0x3bfe33382fb0d49 0x1b0278bc6dd1601)) (q (w 0x28fc7844f358bee 0x4942994f099486 0x182a79cc45b0a06 0x179a7a1c32f1d1a) (w 0x393c0b14f458ac2 0xb8c4d987b29c9f 0xd941a447b3842a 0x2e4431549b386c6))) (q (q (w 0x223c036842e9723 0x18a2447c6bf005a 0x3d7e2f88f4988b6 0x3d8633383bb0df1) (w 0x9ca7b1c1250a61 0x16ba7b2c06d04a2 0x14ca41cc7a91072 0x36941a64f6788b6)) (q (w 0xc3c1a64f6995f6 0x1dac07a4f6b825a 0x5e207ac2150e7e 0x3cea7b6c13b01fa) (w 0x83c0bf4f6f8242 0x1cc7424f718aae 0x283c5684f738222 0x17244494f75883a))))) (q (q (q (q (w 0x104413b4f778ba2 0x29ca208c22f1eea 0xb4c1364f75941e 0x3de632780d315a2) (w 0x262c7ba83150821 0x7d41178341075a 0x4440398f730ab2 0x3dce21585248823)) (q (w 0x444208813d026e 0x142c09e842e9eeb 0x2cea7bac4111eea 0xcf435f8f7300da) (w 0x10440888c830462 0x13dc3504f7b9eea 0x34c24a849b0c9a 0x103c209826d049a))) (q (q (w 0x1b40ba8f790416 0xcf435f83171ee6 0x82e1d084110222 0x2cea27bc559141d) (w 0x3dca59dcf750222 0x1492447c111111e 0x1c1c3604f73889e 0x1a7c2e982d88e0f)) (q (w 0x149425884ad0e4a 0x29cc20e8f73091e 0x223c2858f230322 0x2b4459d817300da) (w 0x3dec10584f701a6 0x4441d683a11eea 0x1c4a105c54d0822 0xb9475e42d98d1a)))) (q (q (q (w 0x82c1a08229051e 0x283c14944f78222 0x8a419d831509ee 0x1564088820b0682) (w 0x13de126826c8417 0x22222e9c26702e9 0x223a59dc13d026e 0x8c420882751d6a)) (q (w 0x103c135817e911f 0x9ac645888e84d7 0x1482135c1110416 0x44419e840f8d7e) (w 0x99c742488f8416 0x3a16447820b0222 0x148c21581f51c4d 0x44419d86bf062e))) (q (q (w 0x3a14135820b0822 0xa7c32e420b911e 0x9ae356860b0c0e 0x1046183838f1e1d) (w 0x3d2409c8130bcd 0x3d6095812d025e 0x37aa447c4ef0bd1 0x370c2024deb83c2)) (q (w 0x3c9a6e1c3d1060e 0x6a40d582d50562 0x4ca16ac1cb15aa 0x2b561a58349008a) (w 0x8542d485ab15bd 0x28ee1848a3a9d0b 0x13c627884eb0015 0x149275ac7191a55)))))) (q (q (q (q (q (w 0x128c2ed4f0f8d76 0x2f8e10a8be29e4f 0x1cfa639c21518e5 0x854003473f842a) (w 0x1d0e10a8742800f 0x1d324e2c2151389 0x8545ea474d842a 0x1d2e10a874a97ab)) (q (w 0x1eb23d5c2150f55 0x8543d347ad842a 0x1d5610a87548f4f 0xa123abc2150ead) (w 0x8544b94285842a 0x33c610a8cf092e7 0x2b7a6a3c2151a8d 0x85467e4adf842a))) (q (q (w 0x340610a8d0099fb 0x338a6abc2151aad 0x8546f24ce3842a 0x38fe10a8e3e9bcb) (w 0x1f1278dc2151e35 0x85478f47c5842a 0x3c7e26e8ade842b 0x3dce477854d13c5)) (q (w 0x3dcc2a5855911c5 0x3dd607d89bc9ee7 0x3de6036825104e9 0x3dee56f84370c0d) (w 0x3df64e3855311c1 0x26f27bfc72913a9 0x12327c0c0fb020e 0x1e7c1244f839e4e)))) (q (q (q (w 0x1ee44194f858e96 0x23c247ac8f51f0f 0x3dcc7be4f899842 0x3e2e0768bb49efb) (w 0x1a7a7c6c4e51199 0x1fbc2034f8f8d1e 0x92c1494f919162 0x3e4e35c86df06b6)) (q (w 0x1c0a6fec54f1bf9 0x1b40be4f958b4a 0x3e5e5408895137a 0x393a724c5f11c91) (w 0x3e6e0738f998256 0x44005800f1111 0x1d342464f9d93de 0x137422a847e9f3f))) (q (q (w 0x31b61d18c6c9f43 0x19dc1eb8f4d1725 0x5342a04f4d8486 0x9ec7094fa38a1e) (w 0x9d4016826e84f7 0x3e9e35c86f09f4b 0x3ea607680e51205 0x3eae15a82b30361)) (q (w 0x181a7d6cbf70c79 0x51c3844faf98e2 0x1e9441885968e13 0x371423885448b2f) (w 0xcb40108a4c9f63 0x1d0c0984a4d8656 0x954235863a8263 0x168c2cf8c069f67))))) (q (q (q (q (w 0x3ede15f867a9f6b 0xd645d4c24b1751 0x2ea449e4fb986ba 0xe3473e4ba986ba) (w 0x3eee21a8f9e9cfb 0xd2a7dec1190a49 0x252a7dfc3070256 0x249430a4fc185fe)) (q (w 0x194432684950c26 0x3f160288bae9f87 0x3f1e31c805b0c6d 0x11fa7e4c6510c9e) (w 0x4244764eef9dde 0x3a962358ea49f97 0xd6a7e6c2c30491 0x31c0bf4fcf828e))) (q (q (w 0x1e140b24fd182fa 0x3dc60878f709fa7 0x5fa024c04917a9 0x4ac29a4fd5821e) (w 0xd7c2298c149faf 0x3f6637b8a12982b 0x3f6e1a686b11cb1 0x5d27eec5031011)) (q (w 0x4b42984fdf820e 0x3f8e0a3817c9fc3 0x16940f2812b1589 0x16947338534958b) (w 0x243c1de8a129fcb 0x193c0688a0e9fcf 0x18527f4c9ef0ca2 0xa4414789fb1572)))) (q (q (q (w 0x243a55cc6510c9a 0x33e472c490f9f96 0x1b242a78bae9f97 0x193c5078fc90c6e) (w 0x3f267f486510936 0x194c1bf838f1fb1 0xf3c56f4fd98c9a 0x88e01082229fd3)) (q (w 0xa8614e82a10c11 0x283a7f5cc17141d 0xc044644fed98b2 0xc043948bda9193) (w 0x125432785851426 0x27444f7864d0936 0x1eb224acfed141e 0x2b0224dc3810716))) (q (q (w 0x4844b385351fb2 0xb741ab835d0626 0x287a560cfc11332 0x2f6e51f8a691466) (w 0xf242058fef8fca 0x79456289811582 0x278447685a508b6 0x27bc24a854b0ab2)) (q (w 0x3f044cc82dd1fda 0x285c5078fc9140a 0x1cd44f744959fd6 0x283c24a86c89583) (w 0x19d410a8abe892b 0x2aec19686ef048a 0x2c2c5258b930dfe 0x1f943f38a4314d2)))))))) (q (q (q (q (q (q (q (w 0x1b3c1e88307080a 0x16947064feb871e 0xe141c98ade9c1b 0xf24090835e9fdb) (w 0x118c0978c749fe3 0x125624a894a98eb 0x243a7f9c1e50815 0x4dc74b490f83be)) (q (w 0x28fc7b34ff581f6 0x13c13482609fef 0x193413286149ff3 0x11c27fdc4950ca2) (w 0x2ae44a54ffd80b6 0x44c61083c49fff 0x2df436080cd0fc6 0xa2c131831317de))) (q (q (w 0x1944148828f0ca6 0x283c1328fc91f82 0x16147f3428b892a 0x4ac53342918b0e) (w 0x2f9c3a089e111da 0x266416e829113a2 0x9444c08a0f1f82 0xdfc06b84950516)) (q (w 0x1f8e0f2890e8523 0xa467e089990522 0x274409586411995 0x27842ad855511da) (w 0x3f245028c010d96 0x285c1e88ab9047e 0x9444c08a0f0e3e 0x3f044cc84950516)))) (q (q (q (w 0x2b22365ca0f0e6a 0x9444c0823f05ba 0x3f044cc87e30516 0x27bc1488339060a) (w 0xa4624a82650d96 0x1b1414883d11819 0x9444c08fc11332 0xa4650784950516)) (q (w 0xb740f28add1819 0x260411f8fc11332 0x1b2c4f7828b04a2 0xa4419e86c5060a) (w 0x1b2e507849504ca 0x1f8e57d8eeb10d5 0x154c0ba89e103a6 0xdfc36486cb11da))) (q (q (w 0xa2c02b82910682 0x3f044cc82dd1572 0x3f247fc823f140a 0x12541328a0f051e) (w 0x27bc0f388c884cb 0x283c7e089990ab6 0x283a145ca0f0d92 0xc9c206428f987a)) (q (w 0x2a8c42b85190c16 0x17c443588630fde 0x27ec320843915f6 0xa3c4f084fb1ff6) (w 0xb743a089d10516 0x3f245028fc11332 0x259c24a8a0f047e 0x1b14507428b84ca))))) (q (q (q (q (w 0x16146108a12851f 0x27442a789ef0523 0x1f8a365ca0f17ce 0x281416e81e51fb2) (w 0x23b424a823f1f92 0x259c7e089990516 0x27847fd89fb04ca 0xa3c5078ac10d96)) (q (w 0x9943648a0e84cb 0x193430a42659296 0x2d247df428b8ca2 0x1b2e39b828e892b) (w 0xa3a3f1c1110675 0x227c381486b8e52 0x4ac1e88e6714be 0x1c7414748c98b4a))) (q (q (w 0x1d042c289d0921f 0xa3c560886b1426 0x91c3a5879e9297 0x2cc409581251303) (w 0x21045e2806100ca 0x17c422d86411c1a 0x169450284db0bb6 0x278406881e50d3e)) (q (w 0x193c2aa8be713de 0x9944da86510c9a 0x252c47686cb1332 0xa444e849b5942e) (w 0x2b0448786c9136a 0x2b02148cfff051e 0xa3c4da89d10b0a 0xcaa147c86b1426)))) (q (q (q (w 0xc1426d85db1566 0x1b040f2869f0b4a 0x2f9c28d89ef13c2 0x99432786530aaa) (w 0xe3c50b894b11da 0x1b2c4cc886b1426 0x87432686510c26 0x259c14789fb0516)) (q (w 0x3f0c48786c90522 0x1b24487828f13f6 0x297c3138b6684cb 0x23242d28e671fca) (w 0x31ca145c12b07a2 0x874199428f8af2 0x287c3568f488523 0x3d544568af710ca))) (q (q (w 0x3b459e464d8b4a 0x181c60d847e8c9f 0x297452f889e8ca3 0xf440958abd0ca7) (w 0x21ae54e832a8d97 0x146244fc05508e1 0x243e07688ed8872 0x10724a5c06519c5)) (q (w 0xdfc196496787ca 0x26d62d28fd69333 0x3e7a4e8c12302c5 0xc2419549e181b6) (w 0x169c33a86fc93df 0x3b421c8b3c93f7 0x16f42a485e4940b 0x14042d4852e9427)))))) (q (q (q (q (q (w 0x1d5443a4a1788b6 0x139e40b84e694cf 0x142c18d814916e5 0x13842538486902f) (w 0x2ae6010860a953b 0x1ec2560c4371a91 0xb8c03280610e86 0x2b761e68d6a9593)) (q (w 0x1d325a4c50317a9 0x1bba5b9c1250252 0x3c12600c6d30712 0x1047ed4c0d83ca) (w 0x148260dc12b0086 0x1d5c3cd4ccb8ac6 0x3bae0a98c949c1b 0x1eaa706ce0d0491))) (q (q (w 0x149a7a4c3d3079a 0x4546124fc1805e 0x3f0e0348b04984b 0xcaa7e4c0330361) (w 0x4247974fd7852e 0x3f6e353862a9fb3 0x2f527f3c0731fbd 0xf2c3d34ff9825e)) (q (w 0x3ffe2ae817c9ff7 0x18aa63ac24518e9 0x181a315c2c1058e 0x1c3bb44a5894a) (w 0xbc226400795aa 0x8fc10e826c8eef 0x15602a81c895ab 0x3ad2132c265141d)))) (q (q (q (w 0x1cbc5804a0f8b86 0x352621f8d48a003 0x16ac29784c31559 0x1ee44198598a007) (w 0x122e2458598a00b 0x23b2803c5c31ce1 0x1c8c388500989f6 0x19fc2e183f92017)) (q (w 0x403e32c86eea01b 0x1bba808cb731ba9 0xf4437f50138da6 0x1b6636c8886a02b) (w 0x1464299847502c9 0x206280bc4fb08eb 0x2a844b650198472 0xa143ec501b92a6))) (q (q (w 0x1d2c188439d873a 0x16ac2c7848c8623 0x87c19947d98b52 0x13ec487501d8716) (w 0x403e1c9900ea03f 0x3e7a809c3852025 0x32d2810c43b08aa 0x96c31d4cb584ca)) (q (w 0x1b346b18358a047 0xf741f182929ac7 0x221a812c26506b2 0x1232813c64b0c92) (w 0x1c0426190298daa 0x25402e502b8e06 0x40be25d85daa05b 0x1e92818c67f199d))))) (q (q (q (q (w 0x129c2cc883108aa 0x116c3e9849ea067 0x1f4c36c503588aa 0xfc236cc455206a) (w 0x15f460343f184ca 0xe244f750358b1e 0x1226244848a93df 0xd9e2b58367101d)) (q (w 0x4082162c2c50125 0x221a245c43508ba 0x4b406243238646 0x183c2b48598818b) (w 0x17d433f86388ad7 0x183e35a86128b33 0x33ca407c68d1dc5 0x6642034cf3825a))) (q (q (w 0x9941f04199833a 0xa4e1328292833b 0x2e6a1f0c26514e5 0x9945e84a7384ca) (w 0x2f461328bdc9737 0x302a1d5c2650755 0x9940694bdd84ca 0xe8e13283a281a7)) (q (w 0x315a605c26518fd 0x9945484c5784ca 0x2ba61328ae89523 0x332263fc2651919) (w 0x9944484c8d84ca 0x2dbe1328b6e9123 0x32ea664c26519b9 0x99449e4cbb84ca)))) (q (q (q (w 0x2e132800a927b 0xbda581c2651605 0x99400742f784ca 0x461328010801f) (w 0x364a66ec2651a49 0x9946cf4d2584ca 0x367e1328dd09b27 0xbe25f9c26517e5)) (q (w 0x9946e342f984ca 0x30be1328c2e9b8f 0x331263ec26518f9 0x9945d64cc584ca) (w 0x37461328e46975b 0x3ca2722c2651c89 0x9941ba4e4784ca 0x2b461328ad086eb))) (q (q (w 0x3c32771c2651e25 0x9946c34f0d84ca 0x13c613284f09b0f 0x3af216ac26505a9) (w 0x9946ce4ebd84ca 0x3c4e1328f529b3b 0x31b2794c2651f71 0x9947d64c6d84ca)) (q (w 0x2fde1328bf69ea7 0x2ea213dc26504f5 0x9947c94ba984ca 0x237405f813084cb) (w 0x3e4e09b884e8263 0x1eaa7d6c14f06b9 0x1a0c6474fb9879e 0x213a647c25905de))))))) (q (q (q (q (q (q (w 0x3c43f50218022 0x22d281bc00b0022 0xa9615281f903de 0x2b4a81cc3f906ad) (w 0x14ca81dc3af0412 0x336c646503d88a6 0x3d9a81fc73b05fe 0x7f44834a7d94fa)) (q (w 0x92c069504183de 0x344434383a2a087 0xfb439282ff0e22 0x107c178819ca08b) (w 0x198c30a50478832 0x198c30c5049845a 0xfe45d4504b845a 0x2a8435c870ea09b))) (q (q (w 0x73a827c13f07f2 0xfe45508e9709ae 0x105226bcf5b027e 0x414e1f0905195a2) (w 0x2062575cc7d15d5 0x107282ac00b0022 0xe940ce905795a2 0x411e38d9047076a)) (q (w 0x1c6e1d8871b15d5 0x2b42575c3b115a5 0x416620f841907ba 0xe944488ad11371) (w 0x373c66449b9a0b2 0x39b61fd8e6c9b9f 0x73a82dc3fb0525 0x65609e809f032a)))) (q (q (q (w 0x1ae418a8ae10e25 0xc640d9837c95c3 0x91a5d4cba90526 0x1fc01d505d9a66) (w 0x135e0f584d68077 0x4086005800f2041 0xcac52682970809 0xe041c587aaa0bf)) (q (w 0x418e1ca88f6a0c3 0x419647280ed12bd 0x14ca833c65f0c31 0x41ae097906988ba) (w 0x39ba836c5f10c15 0x3c446b4e6f87f6 0x17a25e9cbd311a2 0xfec16c506f83e2))) (q (q (w 0x7ac0fb890685b3 0x14a42898f2ea0e3 0x41ce2ea813f01ae 0x2bb283ac2311d95) (w 0x41de1fb83f117ba 0x2c283cc55d1501 0xeac543507b8132 0x3c744ac4a878e32)) (q (w 0x50c57c507d88a6 0x3ec083888895f3 0xba417a8292a0ff 0x420e0c48292a103) (w 0xeac0d881ab010a 0x421e09f8f2ea10b 0x20fc844c2150a31 0x15a441c85af094e))))) (q (q (q (q (w 0x20fe0fa90468ad3 0xa4a823c23117dd 0x4142845c3f507de 0x1b47ff50518312) (w 0x423635c90009fff 0x2ea26fbc3bd1bee 0xf9c20b82e505e2 0x4c607981309753)) (q (w 0x2fba7ecc1eb1fb1 0x27402e508f8452 0x61c16a5091849a 0x4040898884a127) (w 0x87c195509591a2 0x3b409850978716 0x426e7378a86a133 0x426a84ec80f150d))) (q (q (w 0x415284dc7190b86 0xf741495055801e 0x427e1898ef487bb 0xa4a850ca3f143d) (w 0x92264cc3ab1932 0x3dac67990a38582 0x429612983569ed7 0x374075906b0e99)) (q (w 0x6ac0c49052a14f 0x4236846833aa0a7 0x23b2575c73315d5 0x9447d650a99546) (w 0xdf61be8292a157 0x42b65b7908b1645 0x7f44dc50af8776 0x1cec81d50b18e66)))) (q (q (q (w 0x3b160368ec4a077 0xf82849c1372125 0x3a3e747841f05e2 0xe94859cad11919) (w 0x1ccc74790b5876a 0xf761f183dca16f 0x22221f1c43b1f75 0x27aa7ddc149029e)) (q (w 0x3eec85650b988b6 0xc4c4d18b07183e 0x374075874ca177 0x221285fc519217b) (w 0x422c8558b230292 0x268c5838c1f16de 0xf8a860c31311e2 0x422c79544238846))) (q (q (w 0x2dbc165826c9e57 0x431612a8272a187 0x431e42b85f11a91 0x42da5f0d07d17c1) (w 0x41c40ba507d83ee 0xcaa85bc0d701e2 0x3edc20250c9853e 0x13a42f450cb8dfe)) (q (w 0x2eb2867c72f219b 0x2f7c1494bad8e76 0xe8c82850d1a116 0x434e68d8404a0a3) (w 0x3840798bd52069 0x31dc29750d58a32 0x197c30750d788b6 0xfbc574460f9c0a)))))) (q (q (q (q (q (w 0x436657c8f651ef2 0x89a86dc5770915 0x3f3438150dd853a 0x16ac1f150df9726) (w 0x2e4c7e68704a1c3 0x3f3617283a28e0b 0x2c1a82cd0591816 0x156c4b490e397ba)) (q (w 0x80c09f8cb902f2 0x43962ad8b089973 0x22f277cc13f1df1 0x439477c48bd8626) (w 0x4fc5394cb99972 0x37b265cccb912be 0xcec60f8bdd2116 0x5244de4ded8626))) (q (q (w 0x2a6c57d50e7829e 0x31644b450e99ece 0x43b606b8ded21d7 0x23ba712ce250c75) (w 0x21fa877c91101ce 0x8fc129883521d2 0x8bc090814f0292 0x3c0c5be8a73117a)) (q (w 0x1ba41ff90ed17a6 0x35c2ce85a51972 0x39c48348bd89f6 0x22f44af88e51bda) (w 0x16942ce80d71972 0x32e6610896a917b 0x27ca876cded12d2 0x4a85dc95f2176)))) (q (q (q (w 0x28a4860814901ce 0x422c11790ab169a 0x35c1898c1f067a 0x2f4c701896aa1e3) (w 0x43b485d90f112d2 0x22f606b85a5117a 0x37b44b4871f12d9 0xd5c12590e28e3f)) (q (w 0x31641898a1b20ee 0x25b426b821aa0ef 0x16746f6871f12d2 0x286c66c90ee89af) (w 0x245407388f299b3 0x35c1a18a73168a 0x2d1438e8dd0968b 0x33645be8c1f045e))) (q (q (w 0x33662ce80d70626 0x25b45e9871d209d 0x22f426b8cd912d2 0x37b226bc0d70b3a) (w 0x353c50c48bd81ae 0x43942f086071ac6 0x5d40bd8857115e 0x14bc02f88271742)) (q (w 0xc4c22d843921ae 0x4fc84f8a070be2 0x5ee78189fd09f6 0x5ec2f0c58713e1) (w 0x135c45e891121de 0x524009417b81ae 0x14f42c98cd9999a 0xc4c5be822f0dd2))))) (q (q (q (q (w 0x213a6a7c3ff14e6 0x37460a181391c06 0x42ee4ff8cdf0c15 0x3362871c6a71842) (w 0x1c0486083c901ce 0x3c0c6a78dd121c6 0x22f45be822f043a 0x209c42b8ba1115e)) (q (w 0x35c5398121145e 0x164c2c2890699b3 0x37462c389f29a9f 0xfd41ab50c19226) (w 0x43045b7824b21c7 0xcec45e8cd91a9e 0x135c06b831302f6 0x2d8245ed0eb02f7))) (q (q (w 0x17c0f38b6317c2 0x7ac74b81751172 0x257c2c28cb897c3 0x5ee0bd8969117a) (w 0x287483b858513e9 0x2f74125835707ee 0x22f61898b210676 0x17dc36080cf085d)) (q (w 0x33341ab825319b3 0x2d144808cbb07e2 0x22f45be8c1f045e 0xffc06b83131e06) (w 0x1c7e06b871e917b 0x4fc74b8bf117c1 0x86c38f895f01ae 0x5ec45e89690e3e)))) (q (q (q (w 0x382c4b444d789ae 0x161c4af471f97a6 0x135c47c871f168b 0x5ee0bd88bd12da) (w 0x5241ab90431095 0x29cc189814f2116 0x2df419d8c1f045e 0x416226bc31301ae)) (q (w 0x302a38fc1ef0e72 0xc6c81282f10e6e 0x4fc0ba80731116 0x385a45ec2011eb6) (w 0x257c2c2896b0abe 0x14a428988bd0e3e 0x26da38fc95501ae 0x3a4c2ad820f1246))) (q (q (w 0x1c7c47c8bd3168a 0x35c26b896912aa 0x1c7e79b80d289af 0x423a0bdc17b09ad) (w 0x135e1fa908b17ba 0x26f412890e706ba 0x22f66f681010226 0x286419d8c1f2159)) (q (w 0x268c18990e70b26 0xcdc86149b79222 0x3f457189bc968b 0x2b8e189813f021a) (w 0xea412590811e59 0xc4c87389c116de 0xdf25e9c5931432 0x3248458cb51646)))))))))) (q (q (q (q (q (q (w 0x27045f7811d0452 0xc4c2898bd3215e 0x24442c98a1915c6 0xd5a064c8bd136e) (w 0xc4c5ee824b09ae 0x161462c888886fb 0x94c724887e917b 0x53c845883506ae)) (q (w 0x8a4189821d09f6 0x44c1be8bef208e 0x5ee0bd8ded0202 0x5ee0bd84d71451) (w 0xdf61898c1f2115 0x92c1298acd19b1 0x8bc1be8ccd06ae 0xc4c7818b7d0676))) (q (q (w 0x3e74395902086fb 0x125c36385870b26 0x5ac009849d0922 0x5ae0638143021a) (w 0x135e1aa8f472115 0x242c09090e91211 0x18645ca86c48d8f 0x1b1e27d85930d8e)) (q (w 0x161c4dbcc5913e5 0x2dbc3638acd9226 0xd5c11f824b04a6 0x8bc015803709ae) (w 0x31c0b5811d103a 0x324189851306fa 0x380c810416b82f6 0x125c2c385931f3a)))) (q (q (q (w 0x3f4009849d0922 0x3164483437d821a 0x135e56685930b0a 0x17dc0668cb50d81) (w 0x2fbc823811d0452 0xdf426b8b6f103a 0x32cc1ad825114e6 0xc4c289816b213e)) (q (w 0x1b02064c17b0192 0x14f20b5c431085e 0x40fa0bdc33b16de 0xc4c38f437d94fe) (w 0x43ac2c2895e89af 0x1c7e04581a68d8f 0x32e2566c2e91f49 0x3244b486c78d8e))) (q (q (w 0x2b8e0f58f5a8193 0xa4c17a8fc504e9 0x294444b82d7099e 0xd6c18c86bd06ba) (w 0x2f4e6108968972b 0x25a25f0cc1712d9 0x8b46194bf18e8a 0x93c8748a069817)) (q (w 0x2f74174826d047e 0x26f41178a2b00e6 0x32ee0908137027a 0x1462666c0671195) (w 0x2a8c3ec8ba1214e 0x336627d87c90f9e 0x37b609b813d1379 0x13403b84f50bc9))))) (q (q (q (q (w 0x2f741748fa504ea 0x35c58b4e0b83e2 0x385e19c833b043a 0xc14357823f1c16) (w 0x167466c834b069e 0x32ec47785610d96 0x144c21c85931222 0xf4409084fb0a52)) (q (w 0x414a705c98312e2 0x266a576c3af15da 0x16144f88e0b06fa 0x1a0c31c437d8192) (w 0x116c638860a9c17 0x99c7058a070be2 0xcec19e8bdd043a 0xc5c0c380d50d76))) (q (q (w 0x5d402f8073137a 0x18f2638c1091d8a 0x21543418a3f207a 0x874412860b140e) (w 0xba421c84fb04de 0x1abc11f8e1717ba 0x33641a5834f060a 0x31c4477812b0d96)) (q (w 0x7c41e884fb0872 0x27c266cc98312e2 0x32466c8e178b0a 0x27c21becb0906fa) (w 0xdf44cd85852076 0x1c8c2f3437d9612 0x170c65d856119b3 0x14a427d851303e2)))) (q (q (q (w 0x2f0c6744cbb9436 0xdf465d4ce98526 0x10e41018c709977 0x7c42e18cd898e3) (w 0x31c428985290ac2 0x2fac5294c719436 0x31c25f5c4fb0a32 0x232a1bec37d1976)) (q (w 0xba413b4c7185fa 0x33667218e589977 0x390e174824d04e9 0xdf6584837d1c2d) (w 0x17b2749c2df0811 0x144c2b0872f09ea 0x365279bcdf70a52 0x232a6cac6dd0b82))) (q (q (w 0x37dc47781e11e6e 0x2c3279bc1d31432 0x16dc04c889316de 0x1cbc27a81570b82) (w 0x232c47781579ce6 0x3cdc48881db03ae 0x3cde4f88a1903a6 0x3d127a3c5c11125)) (q (w 0xef4800872f1b2a 0x40126cac1f11432 0x37dc6ca443f887e 0x27c450c85290a26) (w 0x209456a90e89bef 0xba427d8f15140e 0x1a0c6268f5295ab 0xcf410e8825140e)))))) (q (q (q (q (q (w 0x1b44de831701fa 0xea41748ad500e6 0x433a56ac52916de 0x19944498c4d8b82) (w 0x2b5437a86f90dba 0x2b560fb872f1ec2 0x1241a74f9d93e2 0x301c52183d119e6)) (q (w 0x1304220877b1072 0x39947cd8beb02c6 0x15fc7ce90ef11de 0x3cdc6fb89110b22) (w 0x7dc0ab40499432 0xcdc27b89bc9bef 0xcde0ba80fd021a 0x224a0c8c1911bf1))) (q (q (w 0x1b44de81911256 0x2dbc174833700e6 0x64650c872f03ee 0x1be436e86651125) (w 0x1cbc62681910dea 0x37dc0c8c1f71432 0x124090812b11de 0x27c450c898312e2)) (q (w 0x28640ab81908093 0x28ac6f6415783ee 0x24420c8c3bd1fb2 0x17540c883378b0e) (w 0x26f20c8c5130a52 0x399c51744f780da 0x2c044884df78b4a 0x1b6c38b8b018b0e)))) (q (q (q (w 0x4ac6fb8df99436 0x260c024819111de 0x43bc6c140499432 0x646477837f077a) (w 0x266c4f88a7f15d5 0x2c044578ba695d7 0x16941e48a2f1742 0xbfc3988a1b082e)) (q (w 0x232a580c3b10e36 0x2c044cd4ba783c6 0x3a3a575ca1915d6 0x4ac47781f50e62) (w 0x1244cd83b115d6 0x3244c1837d1432 0xdf622d882c8093 0xf4450d85c32015))) (q (q (w 0xb4c1678a0706fa 0xba4137823f17ee 0xdf65ee83a70772 0x9bc416c04f1379) (w 0x28ac840810104ee 0x8c41be8f110682 0x2c065d0901686fb 0x1f243e78aa30f06)) (q (w 0x13ec1be8b089e6f 0xdf64f889fd1306 0x3b140ba80731379 0x7dc6418c9d1f3b) (w 0xdf4090812b11de 0xdf64fe898313e2 0xdf264ed0791bd9 0xdf602480c90b0a))))) (q (q (q (q (w 0x2c2268ac06b1a29 0xdf44cd8e172076 0xf4479b834a86fb 0x286c4778af11336) (w 0x35c08483050d72 0xef41a083391586 0x40063978e0495e3 0x27f4118833d0d72)) (q (w 0x4346f68156a00b 0xce2802ca19200a 0x6460c8834b060a 0x20ec0c883d10b5d) (w 0x13042c8857f0f72 0x75c7328f371f36 0x64687788ef1222 0x19b479682cf0525))) (q (q (w 0x1ae418b86f3023a 0x2b441a08339082e 0x266c1d88f570e66 0x175457890050322) (w 0x8c44c189710a26 0x32220c8ca1913fa 0x8c419b85af877a 0x286c49883368de7)) (q (w 0x20ee50c89fd1bee 0x37d4136806b1195 0x28ac14989bd049a 0x210437b89110cda) (w 0x23bc5178a3f0b0e 0xc5c35c8f5715a2 0x24c611883b10672 0x16742d28cff1435)))) (q (w 0x1bcc41d899b1262 0x27f44c1819113e2 0x314c23641919432 0x93404e9091168a) (w 0x6f396de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,51509329287318229683920247373133037572),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(19,128450877253388956818538501),(20,7674638256168252850309),(29,59243416400319521383055493),(36,5030485767080862629690033281081396),(41,6494006103054195196039),(42,8191250673024153862279),(80,8301967182757513920662),(97,1270064574820999191),(98,1062178850868946647605405974547),(100,6752269496495165317172),(104,1121527164602957921),(105,106115557138606),(122,215421516141055859897210675204),(152,25691666153874806527926278),(171,74961702666184629685502076),(181,1125997773176488068),(182,12950091770787864870978),(189,58035486812987758201766036),(200,41209759716065632576491521686429671446),(202,549711271537550547573542109319),(204,1441187619047448597),(206,140200686117036),(261,8265100717857529208985),(262,8301827550826086908040),(266,15089819494550180372486),(267,140204444541154),(268,792728653515661445),(269,1121519462718824533),(273,1315079681447600149),(274,1315106070263595045),(275,1315106069726666756),(285,1026918033095172228),(291,886453928013460644046087569414),(292,1324114368627269638),(302,138003005079700),(306,9335183005420361162902),(309,901327947572963502295234478148),(317,1148557006153957565),(319,7674633757517434462344),(322,1806001728584532012),(325,314473646016451012195346997273),(327,2576175538225075449386119186563116),(328,1387199398966370324),(329,12483674284),(336,13134550210374361653293),(338,88514981232656),(354,1216014784571498502),(358,1040429932092973222),(362,67101286653865320414101652),(364,1148555359436914863),(379,106115355779217),(380,12953534641),(392,163425616602537183589726994436),(399,311992929939422362203222278210),(401,124826092322162294972129317),(404,11363464595622852853780),(411,136349911621717),(424,215426352397781691466688806934),(435,1837537925522219069),(436,126941712344346214680379418),(441,9298023808193998979227),(442,9445881522748464226476),(444,124258908332187),(445,140203706269883),(446,5030485767081563614973682766225460),(462,307041168638452088749129302044),(465,106115557081245),(469,139100905914525),(483,1135011022027219100),(493,14757962747159199006766),(494,106115691372716),(496,12953575596),(497,262470492295739758674184388614),(504,140200551833772),(519,118761551454356),(520,38388006895667805359087654),(528,80273342496835),(529,32039855016569794759639046),(532,216060880781411),(533,108311694327940),(534,109411205955716),(535,116008275722372),(536,124804368744580),(543,20605184120177088583188296594428018716),(545,11953940565911115702276),(550,116561924366468),(551,125358017388676),(552,125358554259588),(562,12027736550504854511622),(566,126458200178887),(567,1400652473018236948),(568,126457663250566),(570,6937425968303602832920809016836116),(580,1567320846488952860),(581,262470492369558261266127536146),(582,15053020595190753755202),(584,112709740839044),(586,215421214167891416914290016281),(587,113809252466820),(589,15089914069593136472110),(590,120406322233476),(591,222108194734179),(594,484582695638971730457588180224453869322289),(611,128452427041132916653998094),(619,869298644213735593),(620,127008023109777),(627,262472305868950137102397882384),(632,1013429776952729733),(635,9150346253019401756804),(642,15052948535398095282194),(648,1400667318371532822),(654,8449626718586067517589),(670,76169411045732989051043988),(692,462804956503583053924932090697621801705478),(693,7221399462647875081333732549099548),(697,9371954918370892693659),(715,262472305868963647901279993884),(716,140203236565158),(727,1139510222534189209),(728,19647332212727234408218646),(745,51083277834420611336814740),(752,136354474926109),(757,1148541614534819993),(761,1121518367436087446),(763,15436906723),(768,126035018155287723565793317),(775,140754468774084),(789,13208337187768711503919),(793,1031448573240713380),(799,945856013818933400168695578686),(806,38388006954236044213231703),(807,15384967400829514850329),(808,32644834507279763107266628),(809,115759333124481663594061846),(813,1639370194458083372),(814,1639378441399271468),(824,1135037413527748780),(829,1648378493358686254),(830,1648386740299874350),(839,1144045712428351662),(845,1153052361860325581),(857,1927607717301207090),(865,17114800344),(867,136901277950004),(869,38388006882169101775986713),(876,37726416129349107297583975377290608824438042869810),(883,1144052860663316666),(889,344403974969772192582717489359853869662343),(898,520002970203373534781682071319324047876102),(899,9482775003198496850098),(900,8191327264458348617881),(909,1148557006153883817),(911,56825896815999337094086789),(912,1040437078246555702),(927,1751936540138848260),(928,16711852185),(929,1769950938648330244),(930,2040001),(931,138555176222784),(932,129659803073003585993244677),(933,1823994134176776196),(934,1842008532686258180),(935,7748447747163028619411),(936,15384967400829044949012),(937,1031448573777313925),(938,1751958533056086060),(939,1769972931565568044),(940,16711950489),(941,3547445),(942,18135842874288826065534996),(943,3318029),(946,3481873),(947,3547409),(948,124826092160020613624643610),(950,3252501),(952,3350805),(953,2629943),(954,3252503),(955,116561924366473),(956,3350807),(959,3449113),(961,3514649),(962,3547417),(963,3186971),(964,3219739),(965,3318043),(966,3350811),(967,3416349),(970,3252517),(972,3350821),(974,3252519),(976,3350823),(977,126035017979635242799349786),(978,14352044320389790793794),(979,1783483730447679532),(980,14499618272979467206722),(981,1819512527466643500),(982,1842030525603495980),(985,143615855595693014157250052100),(987,3350833),(988,14794766178158820032578),(990,7674638254518985392264),(991,3121461),(994,51177427936563469212387987540404125700),(995,8302007728900203405472),(997,3137847),(1000,3547447),(1001,14942340130748496445506),(1002,218259904036963),(1003,1153060607526371541),(1004,1010197460063806521014512951362),(1006,3187007),(1008,1148548762098712766),(1009,959370086871089305),(1015,3547457),(1016,3252549),(1018,3252585),(1019,3285317),(1024,3449161),(1025,3481929),(1026,1932101420115869704),(1028,1878068121400131634),(1029,1945622115810689074),(1030,1540278906014556182),(1031,9408979015306290380975),(1032,3318109),(1033,1153045214162182304),(1034,80273342496875),(1035,117110270566547),(1036,92368775725188),(1038,103366375415941),(1040,3514709),(1042,3800484190580992409622),(1044,19647258394216945212899336),(1046,1116984526607818884),(1050,1026900988382969956),(1052,311992929976338370547801489474),(1054,954843394345042004),(1055,1148557006153785497),(1060,3514721),(1061,864771401797632064),(1063,1134987379439861884),(1064,1143994578694602878),(1065,963850593599782998),(1067,3416421),(1068,3121509),(1069,3481957),(1072,1616849445528829960),(1074,3449191),(1075,3481959),(1077,1400652473018236964),(1079,819735405523927094),(1085,1765480330611507246),(1086,1783486482179801134),(1087,1035908187637710950),(1090,684627416702812184),(1091,1860053722890649650),(1092,1008886589873487968),(1093,810728206269186100),(1094,657604719426961424),(1095,1153045214564819104),(1096,139101174472878),(1097,136354073264332),(1098,1116993323170717828),(1099,1040455772025577641),(1100,1544768760739938326),(1102,37783433354935644885319712),(1103,126457663250575),(1104,1607853794636169276),(1107,3137845),(1108,633901773121750966090316718236),(1118,9187136147929091252309),(1124,38387453493357689371549721),(1129,15385156568508619440178),(1134,548888),(1135,76170776109298042581254292),(1142,1531279404348096532),(1146,2515281261345065992355733280669724),(1152,9408969986663605567636),(1159,12544240880419607060505),(1163,7748752081750438496603893685411872),(1164,9224227824150620070045),(1165,1585381974309847072),(1166,1585389678407458848),(1167,7748727289405614060789395989651478),(1168,99516809379987),(1169,7969754636150751002757),(1170,116561924366501),(1171,13134969048988199436324),(1172,140754468438189),(1173,1153060607928934576),(1174,13134550210374361849892),(1175,140204712976574),(1177,1040449722765156487),(1182,1148518522240204950),(1189,14647012062339038109705),(1196,1035926876180766772),(1203,1153027619761291424),(1208,1491011),(1209,119998505593084561080893444),(1216,59485062437019034444379789088444694532),(1221,959366238378991749),(1228,1387212592636117012),(1233,824258248953725061),(1235,1153045214564909263),(1237,959382732328190084),(1238,7969952806079227281540),(1240,38386863152510234679238678),(1241,1396149423549374502),(1242,103367843486942513972305945),(1243,138555176222816),(1244,9445872482560169549984),(1246,136349240836228),(1248,103366241173637),(1250,262468981064678267941168398340),(1256,10330424396850718212115),(1264,17614096554156082120614521895129235460),(1271,1387177408666705956),(1277,14093884496543895789647),(1282,15385039467769401614361),(1287,140204712927415),(1289,1013428127954239648),(1291,1540300898462031959),(1295,1540287703718486098),(1296,12618036870511105556559),(1297,139105000063037),(1298,2892057),(1299,99517413433477),(1300,104465887043734),(1301,846776247090651269),(1302,1720444885033271358),(1303,1540282755446382614),(1304,6383316631413488566420),(1305,1720444882952806462),(1306,1265563178176659478),(1307,28412966809682178847457288),(1308,108313439240333),(1309,11363577188362718978073),(1310,11363577188362450542617),(1311,3383639),(1312,2810185),(1313,3383607),(1314,2547993),(1315,18740379584583234373206036),(1316,25691961310803128658108438),(1317,3416445),(1318,6247229765882061438279230744051718),(1319,106115154387079),(1320,130857387319462),(1321,10330568524683647590420),(1322,13134824931601100324932),(1323,26297272838392927807021076),(1324,1265563178176757782),(1325,13023973324872827199510),(1326,12655038443398636167190),(1327,1540282755446104086),(1328,1396149973036736534),(1329,140754603188429),(1330,140202162692249),(1331,1643872141999194156),(1332,3383679),(1333,11363464594523139842073),(1334,11363568183911840456729),(1335,981885336094474395),(1336,1013428673683046536),(1337,100617461874836),(1338,7969682573058013659200),(1339,13208364209916567396422),(1340,140204712665276),(1341,1013427028241064089),(1342,1535784103621312534),(1343,136350247157824),(1344,7969754636151019479173),(1345,1157562001888608320),(1346,972895731307806868),(1347,1148557008301310109),(1348,2892119),(1349,3137889),(1350,1724931989905735712),(1351,1544781406935744532),(1352,1153061707843354796),(1353,1855536379099480096),(1354,1445708813008764960),(1355,240188780329896536974230421536),(1356,141295700901952),(1357,2941271),(1358,1477237858892357640),(1359,140200014823574),(1360,140200014921878),(1361,3416405),(1362,1860056472475123774),(1363,1616862093402554430),(1364,1589806406750928928),(1365,19647332235247982129479712),(1366,1720444885033402462),(1367,25692699239112873404039188),(1368,115465033918161135642271766),(1369,2892085),(1370,1720444885033402430),(1371,1153061709319864508),(1372,107598235323386771133341701),(1373,14093884496543291547703),(1374,14093884498192558989367),(1375,1837528577726857282),(1376,1603338648727339085),(1377,140204712927420),(1378,38386973832963681350451225),(1379,38387453479834795660148768),(1380,163422896224259102404061036553),(1381,7010469897823791005838),(1382,96218610188421),(1383,689132662241525788),(1384,106115355779241),(1385,1153027620096778400),(1386,42041865961407397902295326062438686742),(1387,11363577185613537116185),(1388,945882303675396962261567692846),(1389,140754468774076),(1390,1720444884026400827),(1391,262470492037476332793191841836),(1392,9408839381174900383916),(1393,6752269525636653154439),(1394,103366241001619),(1395,117110606307475),(1396,105015844151461),(1397,614072969614444169422204043286),(1398,7121258456903912235156),(1399,100617260548159),(1401,140200685994137),(1402,118211795656857),(1403,3449175),(1404,855784545856987271),(1405,1612345298226176038),(1406,59848580340445931772117127),(1407,13134550210372348305444),(1408,1062255322732092060519150829588),(1409,1153060605445677230),(1410,7969700589106596216967),(1411,103366375415956),(1412,136349911851093),(1413,3416373),(1414,140754468577468),(1415,45639163538459366680371220),(1416,2793781),(1417,25692699239113973116993556),(1418,267426484283635822124312592404),(1419,257522057164249056065618214932),(1420,7748434238013413949587),(1421,7748456756011550802067),(1422,959367336481177747),(1423,1071983718196240553),(1424,1139511323186667668),(1425,855784546259771542),(1426,3137857),(1427,1135023664531251224),(1428,106115154460822),(1429,140754468438125),(1430,68010047053911997807755400),(1431,1013428677844189334),(1432,3383655),(1433,2941285),(1434,1720444883154198590),(1435,116010759012502),(1436,1139532766213980314),(1437,1008890439305035872),(1438,15384967400829514850324),(1439,1040428282288341127),(1440,1153060606787821737),(1441,115465033918152339079282710),(1443,9445872482559699689625),(1444,14647106653327127003140),(1445,1860016886029533206),(1446,104465887019161),(1447,11437553318590417354790),(1448,1855518784765788192),(1449,38385793119740276106379296),(1450,1157562007659987028),(1451,954848891298914388),(1452,1017933926738911410),(1453,1121512865716158548),(1454,274854729019115366590001463342),(1455,3137879),(1456,31435650401713008196976648),(1457,31435650401713008331194376),(1458,1153061709319880926),(1459,38387896201690914952200230),(1460,968389378672681031),(1461,1873554624960053316),(1462,140753461944496),(1463,139100905971886),(1464,69823731201487537983512728),(1465,15089828501747556081668),(1466,968374537145360519),(1467,1855551774141546556),(1468,1387141674270367780),(1469,114861087508177387602190381),(1470,100617461989524),(1471,12618144956902162448454),(1472,1121519466880598168),(1473,1035946675980648595),(1474,1121512865649139799),(1475,792726454156796037),(1476,1126021967331868829),(1477,1148555359906676919),(1478,11806488200064608370720),(1479,2810165),(1480,886458763938104537795170590758),(1481,1396149973036736550),(1482,8523359632990726832278),(1483,9482657902458339401864),(1484,13134568226422340083780),(1485,140750441808029),(1486,26297162157928486757777430),(1487,3121495),(1488,3514711),(1489,2810167),(1490,10330415389651463372805),(1491,1116971878934913049),(1492,633902378359356468307472752801),(1493,11437553318590417379366),(1494,1013416031312674973),(1495,117661570228358),(1496,9445602264932790042685),(1497,1540282755446382662),(1498,19647332235247982129446932),(1499,9445804942310728138925),(1500,140753461969069),(1501,140754200223957),(1502,7748766872050519959116362566647870),(1503,1148556458747240655),(1504,124825649627337670324174870),(1505,140204578291884),(1506,29319919505397767626555414),(1507,28412966863738020437475350),(1508,28412966809694825110355993),(1509,62870636653085369849487502),(1510,3514697),(1511,8191210138978240086161),(1512,9445868003702573760684),(1513,16980017204),(1514,1787965337157812228),(1515,11364045576467592421401),(1516,1873515038850056200),(1517,15237582618667923464254),(1518,103915996954781),(1519,8191210155471317213334),(1520,136901278285876),(1521,7748194942241065255946334895611948),(1522,1481701871268839432),(1523,16711868629),(1524,1261090910939324436),(1525,26297272829385728552280084),(1526,1144031964371361887),(1527,103366375415972),(1528,12953485364),(1529,140750441848977),(1530,140754200305877),(1531,1040433780048076967),(1532,37781330218940160975093792),(1533,257522661737848336671119294472),(1534,846779545021554828),(1535,1031424932129906845),(1536,1711436585125765173),(1537,7674624745369370738828),(1538,1134992876326625365),(1539,14610298737421724516418),(1540,1153060604975915181),(1541,1139536614974136489),(1542,96718677692073663508422681),(1543,1157564758922084476),(1544,141303955308668),(1545,140202431103133),(1546,846811137941312940441556729943),(1547,2089209),(1548,2531609),(1549,103374594950219900188172295),(1550,756695457309204614),(1551,99517749108884),(1552,2072825),(1553,11363577184513824161817),(1554,1031443076219117701),(1555,15237582613718174720022),(1556,1121513969187749985),(1557,15237582613718174720038),(1558,1265547233580154912),(1559,140200686035104),(1560,92368640614409),(1561,1139536614974136484),(1562,1531332180906229780),(1563,869299194305052817),(1564,864776896871931929),(1565,1720444882952634419),(1566,16711868569),(1567,2629913),(1568,7674638264415596716168),(1569,9224227824150620070042),(1570,1153061709319880894),(1571,12618144956902162473030),(1572,8744621485983115149468),(1573,1261025489527668741),(1574,139103322103968),(1575,1121515618522431574),(1576,846771848238760081),(1578,92369446740065),(1579,140750441906336),(1580,2040033),(1581,1126024165952250003),(1582,846764701413179539),(1583,1040457421293019271),(1584,136904298913985),(1585,986391683225854100),(1586,1157564758922084416),(1587,1013430327178879174),(1588,1117010917370028164),(1589,1153061709118447806),(1590,9445746381770133455005),(1591,109413689344135),(1592,1116998822339616784),(1593,314470321470415540720478142508),(1594,108211478896886720403791879),(1595,1544791851490902024),(1596,1071983720276615343),(1597,7969808689242353901701),(1598,1148557006153965749),(1599,140750441906321),(1600,2924825),(1601,1031423831812808851),(1602,972865490711134341),(1603,16711950552),(1605,118761551470739),(1606,1153045212618424492),(1607,127005875363985),(1608,127005875388591),(1609,1148524020133937318),(1610,1013431976379195542),(1611,103366240837765),(1612,9334836222200934277268),(1613,1153060609606852796),(1614,5030592243528567645568295316430999),(1615,127008760733831),(1616,1153061708313157822),(1617,124807187701924),(1618,124806717800596),(1619,1153027618216861757),(1620,1040432131183132807),(1621,8191210148874247389329),(1622,9298023808193663434908),(1623,1031423832416747653),(1624,131403921899695),(1625,100617462079638),(1626,9335183005420965167254),(1627,13208364209916567396390),(1628,136901278269492),(1629,96218610172040),(1630,8301827554674377588872),(1631,6936718953624775065733),(1632,139104932864213),(1633,1148524020133961878),(1634,140203236270257),(1635,815244452427899013),(1636,1153061707238981804),(1637,74961665921339463050657940),(1638,136349105725449),(1639,130857387729094),(1640,7969952822021810364549),(1641,106115154362518),(1642,1153061707239112876),(1643,1950094376940470304),(1644,2109625644049759195788039638269977),(1645,1153027619627049120),(1646,140204712902837),(1647,1135032458745126981),(1648,1153061709319749822),(1649,14647012062339038109700),(1650,64079746868077093224218708),(1651,139104060145843),(1652,9408686253839297642653),(1653,139102919516317),(1654,118209647976595),(1655,1116998822943662096),(1656,25994340335139282386731012),(1657,1396163717401862163),(1658,1396149973036507155),(1659,9408956492909435797708),(1660,1396161518378606614),(1661,140754468438203),(1662,307041168527758110209454997532),(1664,207993875794555023565875363844),(1665,972894631594729629),(1666,972894631594729605),(1667,136354408882380),(1668,14942159953224739758086),(1669,1004420928095387712),(1670,14094708658021262041135),(1671,1144034165945630846),(1672,1148524020469465245),(1673,53199119357155448965939336),(1674,53199119397689495685046407),(1675,68916630976868551216070813),(1676,136353871487108),(1677,1720444884831576111),(1678,1720444882952527919),(1679,4361245458677495114858771834413064),(1680,9445881489759759892637),(1681,37480722203628425615786028),(1682,1153060608331530428),(1683,1639378441399271473),(1684,140204713033950),(1685,1153061709319749815),(1686,10293760624173689438274),(1687,11252991316006586122306),(1688,1396146124343336982),(1689,13208337187768711176199),(1690,7261894951168312449307894763348000),(1691,13208337187768711766095),(1692,1135029716073300092),(1693,1153061707843240112),(1694,13134568226422474448964),(1695,119687567288490562035482690),(1696,9334921796642577686697),(1697,9445872479811256221844),(1698,210015244607582),(1699,519972560299795235629690440237428496515116),(1700,13134550210374361849933),(1701,13208337187768912502791),(1702,118211795779732),(1703,123155772317781),(1704,115465402853049207104331808),(1705,1148555359436914878),(1706,11806488233050628382752),(1707,207993875794555024665588318212),(1708,108312969494662),(1709,12101532540045589946385),(1710,1391629878721429524),(1711,76170185763930494244798588),(1712,968391031027835037),(1713,115461676862978686790393950),(1714,968378385771675814),(1715,14093884496543492988990),(1716,1603340298196131908),(1717,1720444884026376251),(1718,29319919473846178935898120),(1719,932341890627543180),(1720,269902968788186869195566759980),(1721,1837529677708247086),(1722,127008761110703),(1723,140204712566957),(1724,981902380337037398),(1725,9445602263833748308143),(1726,1116978477883990077),(1727,74961592143371466979074180),(1728,999917329072046230),(1729,19647332235236435579551764),(1730,1445673074249859080),(1731,1139540459775164573),(1732,1265568675265019912),(1733,12101532542244747280389),(1734,1860056473280430142),(1735,1139548711078707404),(1736,1153027620231151761),(1737,1026940575633998021),(1738,614086269459063265426073124988),(1739,140204713124028),(1740,11806353092076257116189),(1741,127006881996969),(1742,981897982156251301),(1743,959366238379032733),(1744,1148554809681100897),(1745,9445881514501657575622),(1746,2941239),(1747,1153061707238989996),(1748,122408425186410819356295234),(1749,18740379517029239962648584),(1750,119688342092277903713206338),(1751,1878047779361161236),(1752,1004420928631717972),(1753,136903627808916),(1754,1400689310483333182),(1755,1139547608681193629),(1756,140202162446517),(1757,9408965499558397796542),(1758,8523395679381877997718),(1759,1135007168165748790),(1760,959366236432547868),(1761,38385793119740276307787798),(1762,8523395679932774531204),(1763,1153061708313002129),(1764,7564011834922329342097),(1765,2555893127110045134513300061126722),(1766,936844940499099788),(1767,1153061709118423212),(1768,1135030259721871389),(1769,6493974569610130817159),(1770,15053020599039514230850),(1771,106397573658627413702639648),(1772,13134644787616005505101),(1773,130307430326404),(1774,886471457437845056170932953120),(1775,1477290084553752584),(1776,11437445232199360462895),(1777,11437445226701466550279),(1778,3456759802610970293228846808983953707041439748),(1779,13208337187768711651407),(1780,7084310912915574169664),(1781,11806208974138261053457),(1782,136349710737540),(1783,14020088513050138124341),(1784,140754200223897),(1785,1585320401456857105),(1786,1585320401456799761),(1787,38386973832974677137874966),(1788,9335169493518879826005),(1789,1724945734069534770),(1790,139104932864215),(1791,140204444491992),(1792,92369245626500),(1793,139104932864153),(1794,140754468946149),(1795,117661771554950),(1796,125907236061293),(1797,127008761045158),(1798,32040297616812779986280454),(1799,7969817696441138839687),(1800,1540298698834763798),(1801,1148557009173881022),(1802,7010550965915685666961),(1803,136354475253845),(1804,1860038328989687830),(1805,16980582616),(1806,69521204589670402033369222),(1807,8486475169637499846790),(1808,9445872502353392214173),(1809,118757524643975),(1810,1040455773099180166),(1811,972865490711117959),(1812,1139548160047677613),(1813,9445872501803636400285),(1814,125909249466541),(1815,129757876101284),(1816,129757876101316),(1817,6457112614906776092808),(1818,100616589467780),(1819,972895731307823254),(1820,1540287703718486038),(1821,1121527164602982497),(1822,37480722203628425615786021),(1823,56826646987983072070380302455355416580),(1824,272378244514564324466885181462),(1825,96218609942663),(1826,1153061707239137437),(1827,1153060609606541486),(1828,31435871794169839821815828),(1829,3800484189481279455252),(1830,123709488275604),(1831,28412966877236173258014740),(1832,1035925232349929606),(1833,1927610467892314174),(1834,1031423832416821381),(1835,57128128270896396512624776),(1836,12617964804669589348377),(1837,1126026915805282482),(1838,1387141674270367764),(1839,118761551708293),(1840,7859258834688257720454),(1841,10330613566177009647636),(1843,103670074941846170930438166),(1844,62871706577752443885592712),(1845,25692699239116721896177684),(1846,140754602934447),(1847,9445881505701805949078),(1848,1148541614937079953),(1849,1139534415682338961),(1850,1031427680908943508),(1851,1153061709118496990),(1852,1153061707440578750),(1853,1477256001303920708),(1854,11363577191111095369757),(1855,1153060608667033757),(1856,9445872482559229927577),(1857,972883632652992660),(1858,2576128491667288936085707345477676),(1859,968379483134885942),(1860,1153061708313141438),(1861,140754602811582),(1862,2924853),(1863,9445602263832808652953),(1864,972895731106570390),(1865,96716463925156081618386961),(1866,8458606640825314068308624958464037),(1867,761192459732680849),(1868,19647332235249081641074710),(1869,309504657153557798708773650454),(1870,1914087020935282696),(1871,9445746397715199697053),(1872,999917878962176135),(1873,1121518367436087431),(1874,1040453574143393927),(1875,16711950551),(1876,11363649242107861958661),(1877,139103590695076),(1878,1153045214564909213),(1879,1153045214162190543),(1880,1261025489527685137),(1881,115457101809195093984813111),(1882,1148557008301703351),(1883,8191322758109539254407),(1884,972894631594533017),(1885,118211795460249),(1886,869298093988085913),(1887,15385134050509878386741),(1888,11806208975238779346969),(1889,11806479192865823236121),(1890,761196308224704647),(1891,1153061707440586912),(1892,118761551200403),(1893,127008962543780),(1894,1139534415481462938),(1895,9445872495206566863053),(1896,11437553318590417354774),(1897,11437553318590417379350),(1898,93696436884977388666396697),(1899,1153061706299728048),(1900,11363757335096190189604),(1901,1878091758349754418),(1902,38387453493361538668937248),(1903,8006846303024618815652),(1904,7563957791726800871560),(1905,9445872506202890772637),(1906,69521425955105635693084806),(1907,999919528296767638),(1908,1040432130579267720),(1909,1013431976379195575),(1910,8302007697010741919892),(1911,812166045325699516855491280964),(1912,17114833125),(1913,126035018141776923609833493),(1914,1040432131183288470),(1915,959366238378950809),(1916,1013428675696337044),(1917,1387207095547764756),(1918,93094298697315655289839636),(1919,1153060606787821713),(1920,8301741982433502462088),(1921,1031424932129874068),(1922,11806479192865823432736),(1923,84628017489329076144701465),(1924,15237433991081509568534),(1925,981901280825409620),(1926,1148517422661345425),(1927,124808865546388),(1928,1031427681311695017),(1929,77078319199902630703136940),(1930,127005338443912),(1931,1153060607526084765),(1932,140203236311206),(1933,2576128490155799620174094440783916),(1934,1040457421293019305),(1935,2150175605558518084890695901233196),(1936,981897982155882520),(1937,959366236768223379),(1938,15237433991081979469849),(1939,1585320401457225760),(1940,855784546058444950),(1941,100616858026137),(1942,792726454291046533),(1943,614085967227608350223638904980),(1944,779215655408902277),(1945,945889557857517472536567668758),(1946,1126026365982359730),(1947,11474266673745844420628),(1948,1540287703248216083),(1949,3800484194429417340950),(1950,100617059377302),(1951,1031423832416788613),(1952,116010624778388),(1953,257522057164172478927826354196),(1954,633900261816965557705730424984),(1955,1117016417613070540),(1956,14905541226988472623148),(1957,999917328870719511),(1958,4686022490505305563183),(1959,11474446838077608960055),(1960,130306356584580),(1961,8781690619463803961513),(1962,14093884498193632993367),(1963,1031430430090764457),(1964,10330307299411780313096),(1965,6752269527285920596103),(1966,16711876801),(1967,13208364209916567396439),(1968,140754468380845),(1969,12617996332616565071891),(1970,824251651548455047),(1971,1540287703248683030),(1972,31133566489222998084861974),(1973,93702598165064096694820870),(1974,7969961813278951940243),(1975,5571380636553549897766),(1976,8301994206003068993669),(1977,119311306506264),(1978,9150292209824074612868),(1979,140204377366732),(1980,824255500174696583),(1981,3969679664935341329451999059053977205614166060),(1982,1121515609998917656),(1983,1157562007659970644),(1984,1116979029519540358),(1985,8276094660117651752209828521984032),(1986,30830043577577798159613956),(1987,12876304794493026664514),(1988,136899399221272),(1989,210469454010749894714980565017),(1990,1134986279256858705),(1991,76775497444674020832575662),(1992,1724914395572043808),(1993,9297848146914723266684),(1994,14093884489946423287870),(1995,614083548232077333611588821138),(1996,28412966877248818111520788),(1998,74959636536263985746575506),(1999,262470492037476332790507159556),(2000,12101532540046865457220),(2001,999917878961954963),(2002,96768366002309),(2003,140754468831411),(2004,954848886466486293),(2005,1067448230181314708),(2006,104465886920839),(2007,32644834507279762436161544),(2008,67103352950438941372235908),(2009,1040455773166313607),(2010,119687567288493311217205314),(2011,1648378493358686257),(2012,122105418783589787358388268),(2013,1008906931979452512),(2014,959382182505652357),(2015,11437373172956055117849),(2016,972894627433619589),(2017,7969700589106596290695),(2018,117661570228361),(2019,130857387704455),(2020,7268863929742976516229),(2021,846844681832268996679970267158),(2022,869298643810984093),(2023,968374537145335961),(2024,972865490711109768),(2025,1950072384023330824),(2026,7969952794534355206277),(2027,11363464594523140005933),(2028,614085967227608361768779456662),(2029,13208422760010325221414),(2030,15385134050510213890067),(2031,5903665252851260653701),(2032,12617996332616565317651),(2033,7969961814378463568008),(2034,38386973832966430800666646),(2035,6235720159176139391109),(2036,17614096554156082120668585983862038572),(2037,2576175535806559587752570792615984),(2038,2535563670948496279326200072478766),(2039,11843381709105365966910),(2040,824256599484260375),(2041,11806353092076257017881),(2042,761194658957254801),(2043,1860043276791988246),(2044,119989097627488584571437060),(2045,119687567144360528807575596),(2046,126457663250599),(2047,5030592243528567645568295047970951),(2048,139105000005857),(2049,115465033918169381509677135),(2051,140202833346705),(2052,1531279404482338836),(2054,140203236532407),(2055,14020088513049668362285),(2056,2150175604651971303139510736576516),(2057,1711436585125814331),(2058,14093884496544365289527),(2059,846853755896435892686703214612),(2060,8449424029661579591814),(2061,6641629589740938772532),(2062,11363649248705133256724),(2063,12544240881519320014873),(2064,1135026966690889852),(2065,1040455772025577607),(2067,227056332455986),(2068,123315119627687931564097602),(2069,8276168942867201469388755357417534),(2070,7305658333200229924999),(2071,12986944728737727963168),(2072,140203236565190),(2073,2515281263158676109724310561112092),(2074,14610384314611207356482),(2075,1035947774888738918),(2076,140200014921894),(2080,106113677393948),(2082,1148539963723554973),(2083,1031427681043259561),(2084,125909249401001),(2085,125907236135081),(2086,1148518521837527190),(2087,1153061707239055513),(2088,58337681342873121942904987),(2090,119860593524904),(2091,9445602264933461205152),(2093,140200551858348),(2094,886453928013460644046087569431),(2095,435612606965043340591911241923478046261254),(2096,14905446628856040955950),(2097,756690507694350397),(2098,8264952076524132671509),(2099,139103590449316),(2100,1540278906819624967),(2101,1540278906819895303),(2102,13134550211474074664996),(2103,1153045214564843677),(2104,88520954478620),(2105,614073573745443193296905740309),(2106,1040457421158785193),(2109,6494042131851214160008),(2110,1139534413736255641),(2111,8264848494286016135264),(2112,12483698857),(2113,95669055627419),(2114,9334836215603663110289),(2115,614085967227608362868492411028),(2116,1012737713966424133435226759174),(2117,12819292332),(2118,9335065914579432480916),(2121,8191075030989351846035),(2122,6678405983748827086872),(2123,11363649248705133297709),(2124,3136189716049103593478),(2125,9408979012003392888982),(2126,9408979015306290380957),(2127,1040432131384615062),(2128,1860043277261791314),(2129,1324114369768120326),(2130,1040435979809603753),(2132,1878056575655624724),(2133,104465886945415),(2135,9334903782244068171926),(2136,1139534413736370345),(2137,9445746381770804527273),(2138,9445872500153026846889),(2139,46246947236024010383204373),(2140,1035951066040688711),(2141,881489478710100278512714424356),(2142,15089819494548301324294),(2143,1012737713966424133435226529798),(2146,1040424433662099591),(2147,15385052988466640101453),(2148,11363685274753373192237),(2149,63478060952964682481413056266532012092),(2150,1153045214564835488),(2151,1139534415682724000),(2152,67102135280663800793243798),(2153,945882908765622169971961856047),(2154,56494725384528362084999568864028565510),(2155,31435871762645741942112264),(2156,100616656593031),(2157,262472607989742586867183271954),(2158,1315106070867517444),(2159,63476925073653995207123740383540322310),(2160,21103644603739338064692769609220243462),(2161,100617260753062),(2163,136351724003460),(2164,3800484190580791099414),(2165,15100969012),(2167,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721090,get4 s2721090 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721090 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27413682cb039d 0x19b42ef8293049a 0xce435c86f70dea 0x431453886f31e22) (w 0x3e7408689bd00da 0x1bce1188c8303ee 0x178241dcc330525 0x244429481210de6)) (q (w 0x4ac47782310b5e 0x27f41be8a190322 0x12606489830092 0x2dbc7888ca31075) (w 0x64613982770592 0xdf6036813d14e1 0x261a2f0c7590091 0x16144bc46f3982e))) (q (q (w 0x20ee2f080c9130a 0x3b1444480731975 0xd045ee858503d6 0x24c6084833d062e) (w 0x27ac849859d21ad 0x17c13386bb1c16 0x2b940ba874f17ba 0x3b144448137030e)) (q (w 0x8bc08484fb03d6 0x178449885850872 0x24c660b89f48e9f 0x241a538cbdd19d1) (w 0x1d3c6a74af18b26 0x1b4427474f8bc2 0xc5c65d8b4580e6 0x4241a0833d17ba)))) (q (q (q (w 0x18ec0f585d29867 0x28bc2f784530242 0x215c57b860b16fe 0x267455d88ab115a) (w 0x169427d86c50e6e 0x5c07a4c53843a 0x13ec4128e4921ae 0x7ac2e9863c81eb)) (q (w 0x1c0c22981210ce6 0x28fc5348b7f145e 0x267485d83d110aa 0x1b1462987370d4e) (w 0x16942fc8cdf09f6 0x87407a8a09043a 0x337c4b885a51866 0x4240cb89f30bf2))) (q (q (w 0x174e60b8a1c81eb 0x1d3c4f98c0501ea 0x12406485e11076 0x1cc5cb86c48193) (w 0x320c7628ca51112 0x4244f481eb0462 0x305c50040f58b0a 0x1243ac80f48bc3)) (q (w 0x3d4430a40f58192 0x3d43ac8d4e8e9f 0x2f741a040f58092 0x1d646e8483b8212) (w 0x9cc164883b1226 0x8c46418b4504ee 0x12406480f513fe 0x3d65ea8fb48193))))) (q (q (q (q (w 0x3260248c210191 0x1220c8c2310321 0x8fc1394b9798b2 0x2a6e54d8f5e9867) (w 0x14a42898b971701 0x1232024c0c90092 0x1f241a540c9a17e 0x314e7e9882e972f)) (q (w 0x185c30a80371ea1 0xc346fd8d6a9913 0x8a41494ce98dae 0x33fe19d8341062a) (w 0xbcc68a4d4f97ba 0x374660d81669a2b 0x37ee0898101109d 0x257a732c12b1bed))) (q (q (w 0x235c2c289690eb2 0x3d4632c8e849e23 0x43a4619c21d1865 0x43aa7cdc4fb104a) (w 0x3c444b54fd38092 0x3f4c5c0496b8092 0x14a4289896b02b2 0x25a4610804912d2)) (q (w 0x16402a40498092 0x224c31e818b175e 0x7c4274869509de 0x25ae16186fe80ab) (w 0x31de835845d18ed 0x31aa6c4cd8902cd 0x369c6644c6b8db6 0x219c4578bbc9993)))) (q (q (q (w 0x19d4297882b1742 0x10c25dec4610b56 0x644755807300da 0x281a0c8c2311906) (w 0x16fc4494da79cee 0x167473b4f118b6a 0x39d46518c889fa7 0x337c73d8f9aa00b)) (q (w 0x20ac401845b13fe 0x2f4273dc4fb1ece 0x3e6e1d183b30d0e 0x402e1498bf71c15) (w 0x3a52812c6b50dbe 0x3d9c41288271546 0x3a562f8843909f6 0x202428c83250c15))) (q (q (w 0x3922192caa310ae 0x9cc246821d042a 0x34cc02f8de7047e 0x218c241847f15f6) (w 0x3a5422d83250ffe 0x10e402484fb0be2 0x3de47d289bc864b 0x3cac77a82f50636)) (q (w 0x1792431c253027e 0x209c517859d00aa 0x218c47785610c9e 0x7c4294851304a6) (w 0x2e8483590d480ab 0x1f243e785ab1546 0xc1c1e8834b1362 0x13ec02a89831a67)))))) (q (q (q (q (q (w 0x164c488838f1376 0x2e5202ac7231436 0x8845894b9584a6 0x12345ea82151c93) (w 0x3cae2be858f206a 0x115455e8b5f1765 0x4bc795903b8b56 0x2e544c18f2b825a)) (q (w 0xc9450380550242 0x14a421c858f0afa 0x286c36789bb09f6 0x3e9202ac0490e46) (w 0x1544fe503da102 0x34ce27d8d3280ab 0x3cae21c84fb1e55 0x1f1481fc3d321a5))) (q (q (w 0x1d6c199901d0442 0x2cf43f388ab1046 0x15450c50438a32 0x414e030816480ab) (w 0x2814821877d0252 0x416636784fb0872 0x3e4a66fccdf0a31 0x19cc31e4f93827a)) (q (w 0x2c5c191881aa0ef 0x118472043238a32 0x2dcc2464b178b56 0x15639a80549c83) (w 0x422a83cd0931f39 0x26f457c8f65045a 0x4fc83c80fb020e 0x3be2847c2030bbe)))) (q (q (q (w 0x80c8478f9701f6 0x3822847c5931222 0x292c3278def0866 0x3ba45034e09871e) (w 0x209c0b28f6700be 0x439c1198e090efa 0x3ba607684fb0242 0x209c3ad82911c11)) (q (w 0xa46076838f105e 0xf8c26d864f16d5 0x4a42ce85ab0bca 0xa447b38f390a5e) (w 0x3ba45ca8a0708b6 0x26ec29485130ac2 0x7c42be86cf071e 0x23bc02485931222))) (q (q (w 0x784465429189f6 0x154847829096d7 0x1c8c50d42919432 0x4342148c2911c13) (w 0xcb2774c2e905ea 0x3d9c3ea508f94be 0x16a44048ba1180e 0x1f243e784350b56)) (q (w 0x13ec1a58d331362 0x10d61e886cf060e 0x5e47ce85df2125 0x438428c4d3383e2) (w 0x1f0c5348821157a 0x35c196857d0f76 0x4bc09688ef1a66 0x13ec21a81210256))))) (q (q (q (q (w 0x164c488838f1376 0x1242fc8e09060e 0x1fbc3ad905e9a67 0x43542be83e29c13) (w 0x4b481d8e091046 0x13ec1e88435025e 0x260a1f1c307071e 0x31d410a44359a66)) (q (w 0x2e843e9832d093e 0x1f64404858f10ce 0x1f3c2d585a91616 0xd2c4d887c90f9a) (w 0xe3c27d86cf07a2 0x208480b449f860e 0x1eec3e18a3f0f06 0x286414884348fb3))) (q (q (w 0x94c712405580aa 0x10d68458f288523 0x281a02ac73500a9 0x31d611f825315f6) (w 0x34ce02a8e171431 0xb743e48edb04ed 0xf440398dc30696 0x25e44fa8889060e)) (q (w 0x4fc09e81370b0a 0x484024838f0e3a 0xc9276dcd3300aa 0x56446e858f0afa) (w 0x27d45ca86cf13d6 0xc962c2852913d2 0x202419585ff0ddd 0xd2a80bcb0b1496)))) (q (q (q (w 0xf4480b87c91e56 0x27a44fa83070d9e 0x23741c784fb12f2 0x124192858502b2) (w 0x34cc38e8edb00aa 0xe3c82c89f4864b 0x1c7402480551352 0x2a9c65b4edb9a66)) (q (w 0x27a476d88e4954f 0x12402a832120ca 0x2cf2192c585064a 0x435c413803f0262) (w 0x13ec21c8a1f1cf6 0x4c62d2815913fe 0xe046398a9b143d 0x160c2bb81310716))) (q (q (w 0xd0c4ff89bf09f6 0x4fc5ca8a090b4a 0x27cc0248529143a 0x34cc38e832500aa) (w 0x11540f38b628263 0x37547c688cd00be 0x35c10a8e9702ea 0x311a54dc9bf0092)) (q (w 0x22bc51f874d2056 0x2c4c410881b0442 0x13ec2c18a9b0a32 0x4841e885a5137e) (w 0x7ac6fb812f025a 0x10e402485871226 0x27fc02a89f3143a 0x4c61928131130a))))))) (q (q (q (q (q (q (w 0x117463b80411739 0x3e845208a2e996f 0x8545ea8dd51f6a 0x29062c180e101e6) (w 0xd2c7d083cb1fd1 0x207c10f87d11006 0x290428c8b131046 0x10e465b85830aee)) (q (w 0x2a6a520c4fb060e 0x26fc02480f301ea 0x1c7409840f58b06 0x2a8c66f41319a66) (w 0x3b409081630efa 0x23c40f2804909f6 0x15419289f30262 0x10e45478a1e9537))) (q (q (w 0x16945048cdf89f6 0x27fc2948a1d172a 0x4c4478804901da 0x2a6c02a832513e6) (w 0x2b7a54dcd330e3a 0xf2c1e78b0b203a 0x29243be84a70982 0x3c1c5f58a571f32)) (q (w 0x26fc54d89850256 0x124076857713fe 0x27cc09888f103ca 0x157a098c055064a) (w 0x1b242948513027e 0x2222192c0551a66 0x7ac57190931fce 0x17c85b44c18b3a)))) (q (q (q (w 0x13ec28b84c121ae 0x3ba47bc4a9b81ae 0x167426081eb20fe 0xf248258f288983) (w 0x22bc28c87010866 0x14bc4138ba11546 0x116c4838a9b0982 0x157c36784fb0b26)) (q (w 0x144c4fa8b9513d6 0x2222260c6c90a52 0x7ac5508fe70636 0x41341168f6515e2) (w 0x144c19284c10abe 0x4c436480490a52 0x3f9a192c0551a66 0x161419244c183d6))) (q (q (w 0xf8c38e89f4864b 0x1544bc80490bf2 0xc944b881311a66 0x2a6e1648262864b) (w 0xc92571c27704e6 0x382445843258b0a 0x9dc02f90d69cf7 0xbd4825822d0866)) (q (w 0x27cc50e85a5086a 0x2e545044edb8e3a 0x13ec294813f1db6 0x34cc19280550262) (w 0x5240a7884e9db7 0x1b2476d855e9dd3 0x15469985290a26 0x37dc38e8a1c9db7))))) (q (q (q (q (w 0x1eb46ea4f658242 0x1f441c583811bc2 0x4b4097882f1c12 0xf447f28c47177a) (w 0x116c024830709f6 0x3d402f8c76a057 0x35c070851702ea 0x1242c3891303d6)) (q (w 0x10cc6d740f589f6 0x1a443818e311156 0x13ec60885a507a2 0x3d9407a8e3b0ce6) (w 0x3b6c4c28d330262 0x3d6192805513e6 0x3d4504902b1821 0x3b6c4c289bf0bf2))) (q (q (w 0x4c4192805513e6 0x160c36c40f59a66 0x37dc524877b0796 0x4ac7838a570aee) (w 0x3d447880ed03ca 0x26fc76d8985060e 0x4c42fc832513e6 0x15602a804909f6)) (q (w 0x266a07ac1bd0355 0x1cdc4c841318e76 0xd346198ad6864b 0xc1c0768f370fb2) (w 0x1cd402a81308db3 0x4c419289f08263 0x161450c413180aa 0xc6c4de43258262)))) (q (q (q (w 0x295e533865a8fb3 0x154533c5851339 0x15619287370262 0x9441f7908104e9) (w 0x5d407d89bd15f2 0x4c64f882031fce 0xc9607d82032125 0xc942ee8fab0d49)) (q (w 0x2cdc1ac82692116 0x3ec0c3817901aa 0x4c403689bd0636 0x24444f882031fce) (w 0x15450c813f0b26 0xd2c80b87c88263 0x1b3c1c784fb093e 0xf8a134c3d1060e))) (q (q (w 0x4c44c182691e56 0x4c60248a191376 0x10e474a86eb0c0d 0x3d9c41388570be2) (w 0x170c827426989f6 0x4c450d89f100aa 0x18da1f1c99b11de 0x19fc5df86b5175e)) (q (w 0x17e41348a071cee 0x2a42134ca190a52 0x8cc571827705ea 0x4f4039826913fa) (w 0x12409085c31bda 0x4c450d89f100aa 0x9a647783e31336 0x3e7224fc3f317bd)))))) (q (q (q (q (q (w 0x10e473580d7064a 0x3f9c226904b13fa 0x80c44784fb0a26 0x13a4449432593e2) (w 0xb542f4818b0bbb 0xa4a571c203111e 0x170c737849f064a 0xe3c02a89f10406)) (q (w 0x244418381311436 0x266c1f189830b26 0x9a447780491432 0x224a098ca190b0a) (w 0x179c40985b709de 0xc962b085ed04d3 0x164c48881f102b2 0x154294851313e2))) (q (q (w 0x28642c281311432 0x164c5cd89108263 0x15450c813105fe 0xf8e6c284068263) (w 0xa420e2c1c5016d 0x1b140984291829e 0x10e4735405580aa 0x2f7e0c581a88263)) (q (w 0x2e6a619c22b2115 0x31de0fa8e8f1f9a 0x34ce23184611f3d 0x1f667f387d91de9) (w 0x27c26d7c45320ed 0x3b6e02a8e958e5e 0x281a795c7171435 0x2a0419b486390c6)))) (q (q (q (w 0x1cc44cd4f379bda 0x3cbc0368f749ecb 0x7ac5408ded02fa 0x17542ae85871222) (w 0x23bc29485131db6 0x3dd600c84829503 0x26f27cec0410909 0x3cbc7f380fb21b2)) (q (w 0x3e727d5c13f03d6 0x11744158b9d1006 0xe2c1134f9da0d6 0x14627e6c32d065e) (w 0x2c2c5518e7d087e 0x14648198532887f 0x2c2c5518ba11cfa 0x13ec1a587c90f9e))) (q (q (w 0x11047245017860e 0x28ba724c2150e9a 0x189c86f48999132 0x28fc5348c470e06) (w 0x1f443a18bab0f36 0x2c4c411881b0442 0x4bc1e884fb0a32 0x410a815cdf7025a)) (q (w 0xc8e35786ab0646 0x13ec28c84412021 0x3b6c2d28f2aa067 0x42a44134f2b80aa) (w 0xc8a821c4fb145e 0x3aa4808504d8872 0x3b481988230eb6 0x12480f8a80a023))))) (q (q (q (q (w 0x210c8178c46a03f 0x407c40d8aa3147e 0x393c50d89bb2022 0x79479580550e2e) (w 0x12454080ed1db6 0x286c7278129209a 0x26ec02a84fb0e2e 0x3b47958edb03ca)) (q (w 0x1547b280491502 0x41441328c42a03f 0x105459182f115a2 0x393a621c3e503de) (w 0x40be7b280ed03ca 0x5a462384790bb5 0x2a8c3c28a3f1086 0xd7a819c8231036))) (q (q (w 0x422c6c386bd0496 0x1464219904b0c26 0x1c5c32f8a1b2066 0x244407681e509f6) (w 0x260c09089fd0b0e 0x310a826d02f0256 0x260c826899b076e 0x407c81781210256)) (q (w 0x3cac76d85871222 0x2a0602a80491502 0x80c2ce813f20f1 0x13ec24485689887) (w 0x29f402a86e90092 0x13ec50d909d140e 0x27c42ce89bb00aa 0xc9c86544899222)))) (q (q (q (w 0x22c46a4856b0d4e 0x1f4442b90c70fca 0x12341a587c91486 0x12242d585a907a2) (w 0x3e7410a88371106 0x136c6218983060e 0x3c448882030bd2 0x1ba402484fb01ae)) (q (w 0x23bc54089bb00aa 0x218a244c9f10b3a 0x146440d8a3f1ece 0x122447784fb0872) (w 0xf4421f8b968ad3 0xc1c27d85ab0b52 0xd2c1e48ce0887f 0x10e428c88230fa2))) (q (q (w 0x4c22b5c30709f6 0x286a098c911071a 0x15a44c1843f0ad6 0x15437480490912) (w 0x10fe2ce8a811376 0x23bc244d07d1335 0x3c457189108ad3 0x15ae090859d01ae)) (q (w 0x146440f88031ddd 0x15ac0fb843913e2 0x27c42b4843f0a5a 0x2a0402a804909f6) (w 0x290221fc59d11de 0x286c69589831376 0x167454080550b4a 0x118c5ce45698092)))))))) (q (q (q (q (q (q (q (w 0x20fc4cd456b848a 0x26ec6ea483f91de 0x15a4097812d1c92 0x286c6958983107e) (w 0x167421f85a50b46 0x26ec02a804909f6 0x4fc85b443f9502 0x17c76989830ad3)) (q (w 0x20ac3e88803090e 0x10fc50d8a2f105e 0x80c21c85e909b6 0x23bc02480f11222) (w 0x3fea41fca8113e2 0x209444c8bd5043e 0xae45038307196e 0x3ad4543909d1306))) (q (q (w 0x26ec27d8439107e 0x15407980e1087e 0x27c402480f11222 0x1f6486b8a06907f) (w 0x15a409f87d980be 0x80c06b8f5b09f6 0x10e44f880f11222 0x20bc3e88ed31306)) (q (w 0x170c0248a1b145e 0x27c421f88ef107e 0x24422b4c43f2086 0x2906078883f9d02) (w 0x23bc02a85690911 0x1f640ba456993e2 0x234c41347d99eb6 0x116c5de8bb3091a)))) (q (q (q (w 0x19947718a070be2 0x2b8c2db88930942 0xf440978215189a 0x286c3ec8983060e) (w 0x10fc54089bb09f6 0x2444101805501ae 0x15a4090843901e2 0x1f6602488ef13e2)) (q (w 0x234e10181212135 0x234c3ec8a411335 0x15402480f11222 0x15a44f888ef1502) (w 0x3bd435e863e8fb3 0x116c1ae8a070792 0x29a42978c7508a6 0x146440d8a3f1662))) (q (q (w 0x18fe50d84fb0872 0x1a9c3824a418242 0x1e6c32a8de1162a 0x1d0c3a586f90f56) (w 0xdfc1c087d114d2 0x208c40d821f0442 0xc1c28c8b131cd6 0x4b44dd843907a2)) (q (w 0x286c5208983025e 0x2a0402a804909f6 0x1c163ec8569087e 0x1543828a0f13e1) (w 0xc1c46981309483 0x13ec3828a411306 0x27c447780550092 0x27c424487d90ad2))))) (q (q (q (q (w 0x421a098c8ef00aa 0x12262ea85290a26 0x161c2b4c1eb1221 0x3ec2ae8f968e0b) (w 0x3b4c4c187050912 0x161c41789110fa2 0x14a42898a1b145e 0x15a2244c5d50092)) (q (w 0x410c839804901e2 0x15ac4978a068ad3 0x13ec07080f30e96 0x18023ecc3071376) (w 0xcb4197851906ce 0x425c3d587ad0fb2 0xf2c1e7875b1546 0x226441788270792))) (q (q (w 0x15a44c18307145e 0x12427d84890df6 0x20fa1b3c0550dd2 0x1541b3899b0b0e) (w 0x4c421f88ef1502 0x3ec7ff89bc86cf 0x14a42898f2f1fce 0x10fe2c389110baa)) (q (w 0x10fa244c4392055 0x4842c3891103d6 0x15a61e58fb8887f 0x180634683fb1889) (w 0xdfc73b8b0d1eed 0x10e466f8e6b140e 0x415a3ecc6db09f6 0x3a3c1da83a507c2)))) (q (q (q (w 0x20fe4cd83a583ea 0x23bc098843f06cd 0x16a41e890168263 0x40042778d8e86cf) (w 0x1ad4755443f989a 0x1b7c84048d3a002 0x197c21f90010d4a 0x23bc54081f7087f)) (q (w 0x27c402a813113fa 0x29f61728b029483 0x1bd41d583fb0e1d 0x144c64e4a878db6) (w 0x23bc0f585290baa 0x2c4e52085871222 0xeac149866d156d 0x7ac5898e6f093e))) (q (q (w 0x169450d85871222 0x23bc54080550b3a 0x2c4e520813113fa 0x24444c185291f55) (w 0x29042ea85130b0e 0x39ec55d4b1591de 0x381456d86cd06fe 0x26ec02a83d1060e)) (q (w 0x2c4c09889fd1502 0x1246fb812d025e 0x3dda589cb151482 0x1b6c54386f10cd6) (w 0x24445898a1b0cd7 0x27f454080550b0e 0x23bc41f8a410262 0x3ab2098ca8100aa)))))) (q (q (q (q (q (w 0x14a4289859d0ac2 0xc960f88324907f 0x56454085290a26 0x1eb2520c9f10262) (w 0x407451d8f491d26 0x1df43c18b0b0fda 0x28ee0eb838d01da 0x58c0b4806316e5)) (q (w 0x164424687d31476 0x16a42d581d701da 0x232c0fd8f449477 0x14a4289859d1476) (w 0x28ee48881591376 0x224c27785610bd9 0x144c7a28c4d0b6e 0x19c5ec4b138a52))) (q (q (w 0xe3407684390c9e 0x2c4c0fd88cb03ae 0x27c40ac8a8100aa 0x4c452089110092) (w 0x40444018fa09627 0x10e428c8323103e 0x1694727812909f6 0xa4a191c0ed03ca)) (q (w 0xd7c35e83191c16 0x26ec191481fa116 0xc8e0988b130092 0x2c4e6958a631eed) (w 0x2a0402a83231436 0x13bc6ce43239306 0x22a430786dd09d2 0xc84454d00111a6)))) (q (q (q (w 0x1544fe83ff1502 0x1241918a4113e2 0x16946958a1a9483 0x40cc61a4b158b3a) (w 0x19ac50d84fb0c1e 0x2c544fe81e501da 0xc8c52083370c1f 0x4c454080551306)) (q (w 0x56441f43238092 0x1d6c51e466b93e2 0x28bc44c8401105e 0x4ac18380ed1f32) (w 0x39f460c8f068803 0x100241fc30703ae 0x19ae41f89110cd6 0x2c2c3d6838b1479))) (q (q (w 0x1df46ea83cb079e 0x79473185a31492 0x4ac200866b107f 0x3b454089bb0646) (w 0x152191c0490262 0x2906191899b2162 0x56429485131e89 0x2e5e4f881fd0b3a)) (q (w 0xe725d8c3c91761 0xb040cd8363053a 0x1d6c1a68a3d15ae 0x28bc44c882f0fa2) (w 0xc1c0958b971f32 0x1ba44f88a411306 0x4c40768a8100aa 0x66e191899b0092))))) (q (q (q (q (w 0xa764dc81ef066d 0xe764dc86db1751 0x16742d290451435 0xf24638841a9483) (w 0x3e6444c81d303c6 0x161c48883b71482 0xa744c183070256 0x3b4191899b0336)) (q (w 0x1540248a810262 0x66e02a87290263 0x308a44cc6e91821 0xeac6924a81843a) (w 0x308402a4ba99b36 0x169424440558262 0x2a265448a1e8913 0x3b41a18971107d))) (q (q (w 0x2f5a41fc12b0802 0x14c441786f50eb6 0x42d45694bbd89f6 0x242264ad383fa) (w 0x15ae097856a97af 0x14625ecc2cb1605 0x28fc4108b7f21b6 0x30d627d87bb0f86)) (q (w 0xd6a604cc0907c1 0x314c5174c43818e 0x314e39686c4945f 0x6ba638c6670339) (w 0x5920d7c1b10366 0x31c455b4c759832 0x2741494ab7925e 0x1064604841e813b)))) (q (q (q (w 0x23bc1d2894c9813 0xf821d2c7311842 0x2b4413a4c71876a 0x32de3468e12993b) (w 0x27f2346c68d0c71 0x16945cb4cdf8c32 0x28bc02f86d89a4b 0x1b66076812b1a4a)) (q (w 0xcda4dcca7f1371 0x2baa517cb971482 0xd5a520c6e90256 0xc4c1298d4107ba) (w 0xed40ce8cb695d7 0xa744dc4b979122 0x4ac5de429d9306 0x29f420d49b9945e))) (q (q (w 0x29f660c8332945f 0xa741d28c210db1 0x1cc46108969129a 0x1b661189004853b) (w 0x253414e8a410749 0x2bac4c14a419842 0x27f43208a071482 0x144c4a681310db2)) (q (w 0x3084506829d0762 0x1b664dc8982853b 0x1b641ce83e704f5 0x9ee36d8969129a) (w 0x286c13d871b1299 0xe9461086e91532 0x48440f427b853a 0xa4c5fb868c853b))))))) (q (q (q (q (q (q (w 0xe9633286a4873b 0x99635a8c0b04c9 0x9ee610827b1335 0x1b7c06886830525) (w 0x343a346c6670d6a 0xa4a36cc67f0d02 0x35d437c871b8cce 0x26e637a86b50dbe)) (q (w 0x3102520c3f30525 0x53c5d74aeb85de 0x964626863d103e 0x1a725dec3ab03e2) (w 0x1a1c1ba4c0b8592 0x302a1bac3ab077e 0x2c9461d4c0b85a6 0x32de0eb89069883))) (q (q (w 0x31ca687c23f1b5d 0x349638086fd079a 0x19421f9c3f320b5 0x34ae26d865508a6) (w 0xeac1df86831779 0x14bc09490e0977b 0x122e24584fb0a66 0x250a6a0d08b039d)) (q (w 0x30844a64d9d98b2 0x392615a81a69c27 0x4182737c13f02f9 0xdfc37a4e7b8e96) (w 0x79436d840d1cfb 0x3a3e30083aa9d03 0x1bd2749cba3143d 0xc2456f4e8f9d1e)))) (q (q (q (w 0xa4c18c8b4c9d5b 0x21c25b4b4da116 0x31066208bb49d6b 0x3cfa384c54d0e11) (w 0x1cbc4954edb8626 0x3bbe0fd90069257 0x2712509c1f11425 0xc3c06249c5884e)) (q (w 0xc3e1048bac818b 0xdd25d6c71714c5 0x340ca43758e2e 0x34ce2128d32832b) (w 0x358a16ac1eb05a9 0x147b54d638d72 0x33a61ea8ce89e0f 0x2f8a795c7251f35))) (q (q (w 0xef45724be39a8a 0x39840048dda9a8b 0x1bdc35f85250c22 0x45c1a0833b0d72) (w 0x38847154611877a 0x38ae3208f5e9c43 0x3452062c5030189 0x12640ca4d1583da)) (q (w 0x398607d9092832b 0x2b4a576c1ef15d9 0x1c947224ad38e66 0x3cae1db8f2a9e7f) (w 0x391a7a2cc6f18bd 0x1c6a407cce1101e 0x1c6e37a86f90dbe 0x113430c4ce18756))))) (q (q (q (q (w 0x192c324880a9eb7 0x10047df83670fa2 0x25c41e884fb060e 0xd9e0958df70686) (w 0x10060f0806702d1 0x3d1a7afc6b906bd 0xfe44974f478b6e 0x190477889fc9ed7)) (q (w 0xc8c50d8f6b140e 0x183a7b5ca0d04f6 0x40cc48888ed209a 0x7947b585a50b0e) (w 0x384c4b484fb13e2 0x183e61088ef04f6 0x3bfc0eb829d1c9d 0x232c4888a3b09ea))) (q (q (w 0x94c3978401064a 0x19044118a070f0a 0x13ec294851311da 0x2834477827b0646) (w 0xa766108a0f1436 0x27f439783251151 0x14a4289860f053a 0x9ec709896907fe)) (q (w 0x1c644f8429d9842 0xd9c41f866b1436 0x9ec6108a0d0dd2 0xc9414e8982864b) (w 0xa76610896911de 0x144c4f88fab066d 0xa747098c210a52 0xd9e3208862864b)))) (q (q (q (w 0xd9c4fe82652001 0xc8c14e813f064a 0x3084506827b1c26 0x1c5c7e987d884cb) (w 0x26ec2448a1b0db6 0x9944c189f1060e 0xc96610896904f6 0xc8c1928641140d)) (q (w 0x308413d8a0d1c26 0x3aac35a86f6864b 0xdfc10e865f06cf 0x4b461a832d065e) (w 0xc1c50689bb1bee 0x122661089fd04f6 0x1224307cef11435 0x25a44f8832513fa))) (q (q (w 0xc9661082651306 0x62c083808f0359 0x224c3338ae31ce6 0x2c3437c81211e8e) (w 0x1cbc62689111da6 0x208c1bf838d0fa2 0x7dc21c88ed1cd6 0xc1c13d8325053a)) (q (w 0x30844b482651306 0x19046d3426589f6 0x286c36d87190b86 0x9ec709832304ca) (w 0x9961928c21141a 0x9944fe872f087d 0x384c14e832503ee 0x48470c42659842)))))) (q (q (q (q (q (w 0x13ec476863f1036 0x411c1de8336853b 0x286c2d2829d13fa 0x27c44a682651842) (w 0x365214ecc211306 0x23bc0eb89110dd2 0xba47d290e6864b 0x27045b790af0496)) (q (w 0x1904503909f21ce 0x308413d8a0d0646 0x260c4a682650626 0x8c446943239842) (w 0x99419189fd1c26 0x434214ec29d1842 0x26c2191d08b1956 0x23bc50d812b07a2))) (q (q (w 0x1226610829d04f6 0x161c0908fd91221 0x144c29489f11bee 0x33fc72189bc8c7f) (w 0x19ae1de8a2b15ca 0x1694244863f04c9 0x30844f8827b1436 0x6444a6463f853a)) (q (w 0x122c5f547d993fa 0x1dec5218a3f19ea 0x122419285a914a6 0x2834289852911de) (w 0xa741e882651376 0x18fc6108a1b04f6 0x2b540908156853b 0x994374894d02af)))) (q (q (q (w 0x1f64610829d0c7e 0xa76610829d04ca 0x27f2192cda50c59 0x55e374819102ae) (w 0x373a0c8c5c319b9 0x35dc38b86db1eee 0x3084132829d175a 0xa760eb816284cb)) (q (w 0x101a244cb4b0ef5 0x794468448b9882 0x1abc5ce463f83be 0x5da3ecc12b19b2) (w 0x13ac2f4482380de 0x7c47a385e8907f 0x13ae275889290c7 0x26c67f98f250fc9))) (q (q (w 0x290c51f877f1ba1 0x378251dc7e50fd2 0x294e1e886771b6a 0x43bc7328b211305) (w 0x308413280d711de 0x1c1479b8f2e95ab 0x14a42ae89f101ae 0x99407688ef0a26)) (q (w 0x13da382cc211c26 0xef43358d451456 0x99406b8ad5066e 0x25a44f88e1304f6) (w 0x25a46fc8c210e0a 0x9ee61089f10e0a 0x326414686831ea5 0x19045038ee30cce))))) (q (q (q (q (w 0x313476289fd175e 0x14a43978203087e 0x3c44888a0d0262 0x23bc06b8e1304f6) (w 0x25a4610826501da 0xef484640f19842 0x3c413d826501ae 0x384c0ab827a8263)) (q (w 0x3c4132813121de 0x16dc2f340f19842 0x55e35e83588263 0xe72132c3d1126d) (w 0x15d213dd081176e 0xf2438141938326 0x18f435e867306be 0x14c422981210c76))) (q (q (w 0x169451f8a6916fe 0x10fe0908ef4873b 0x13de397865f1dc5 0x353a2bac14f10a1) (w 0x33ec149466b8212 0x3f147a9470596de 0x2b5614686831e2a 0x2932571c6b50de9)) (q (w 0x26e2526c27d0702 0x27244818b21977a 0x241c6478ce09697 0x2c844884beb9186) (w 0x75c5a58beb17ea 0x29640b14b2183c2 0x2d2e6ae832e94b3 0x2f8a5f5c30b024a)))) (q (q (q (w 0x49452c4c359aa2 0x142c58c4a598a06 0x28d651a81629633 0x407419982210f89) (w 0x31067a484068f8b 0x204c767813120a9 0x1c5474741318bda 0x40c7644c8f8db6)) (q (w 0x29e65cb8a789933 0x149a655c6830d45 0xbac5814cd9806a 0x245c2ed4b038836) (w 0x3376032874a922f 0x33ee03f81150361 0x62c0dd84f10165 0x73c26580b88377))) (q (q (w 0x2f6420f44f18136 0x1b1458a4bd98832 0x10fe35c843e962b 0x1dec51f8a69123d) (w 0x266c50d81e502c6 0x2c5436d843f0d8a 0x10fe1298ae30dea 0x9bc7d282af0479)) (q (w 0x8f4154908a847b 0x1af42fa86f706ae 0x14a45ca82910d6a 0xa141ed42a984a6) (w 0xaa61548e12850b 0xdac165c2cb0525 0xa4415386bd06ae 0x8741298b9504de))))))))) (q (q (q (q (q (q (q (q (w 0x14a4154837f0666 0x7b413f42a99c26 0x3e9c15982930782 0xf24465835f0632) (w 0xdfc20684070152 0x17c09084db087e 0x7940b481630bb6 0x94c58a86c51336)) (q (w 0x1694519839c84ff 0x7941ab8a990792 0x48414881630d7a 0x29a41298529172a) (w 0x1e0c42487e704fe 0xaa43dd87c31616 0x27c213fce130dd2 0x2f4c13f82a99842))) (q (q (w 0x29a43398ab084ff 0x114c420863d147e 0xf6e2d28bc50bb6 0x260a21fce47125d) (w 0x1b1213fc27f1842 0x13a46c7491f8e56 0xbd45a086f11256 0x94c4dc881f0566)) (q (w 0x41a258ac121123e 0x2c2c51f87c514da 0x1df43bd83d313fa 0x58c6c188a91222) (w 0x26e41bf8b21177a 0x26ec50685d50a52 0x286c58a89691336 0x22a6078891f141e)))) (q (q (q (w 0x361248fcbaf0c79 0xcc12e4b1580be 0x22a639788a89643 0x22a44c18cc112e9) (w 0x9fe70980f104fe 0x148c0178d5904d9 0xc645688f2d0ac6 0xd5c0a490e70d7e)) (q (w 0x94c52783e519a6 0x3c462989d30a52 0x314c4c148a995a6 0x9fe709827f1152) (w 0x75c14e8ff1080d 0x1d4a454c38d1df6 0x3052527c5f50466 0xf24339863d14a2))) (q (q (w 0xe743548a330dfa 0xe765348a3f0b4a 0x2b46218842d112d 0x338418084f51955) (w 0x7c40dd4b418e5e 0xe443d541bb80fe 0xe5c3d543918706 0x10f457f4387870e)) (q (w 0x2bfe256844e872f 0x203a5dec01b0c15 0x203e36d87190b86 0xcb25e9c2df1fe5) (w 0x30844774c158612 0x140c7c2427f84fe 0x334e6878ab09957 0x222a6a2c9b51e12))))) (q (q (q (q (w 0x40c62e4d5d8206 0x232c5a0891098bb 0x9fc095829d1982 0x363e660899a9b0b) (w 0x2d044814d859b0a 0x36144c688bf053a 0x3c4095816500ce 0x33044c64b4184fe)) (q (w 0x290c7698d859336 0x4ac0788b410ef6 0xc041384b4184fe 0x31744448d9584aa) (w 0xcbc1bf821d19f6 0x230c4838b0b065a 0x3b4c731829d0f92 0x74c0b2805f060e))) (q (q (w 0x212a6d2c12b02c6 0x87467d8c5d1b2a 0x3656196832f06fe 0x3c2429883d71955) (w 0xd0c4b88a3f1e4a 0x1eec6ca4cab8256 0x22ec2d28c391956 0xc1c30d8da51322)) (q (w 0x58c0e9816500be 0x7944c64d958256 0x1940338d951392 0x3c40b2816300c2) (w 0x36bc5584d958256 0x8fc4c885a5136a 0x28fc534834d1da6 0x2d046ca877b1486)))) (q (q (q (w 0x2d0613f83070256 0x275a6cac80f1435 0x3c46ca8cc1101e 0x27c464789f4901f) (w 0x4ac14e8e63120e 0xf244978a1a991f 0x323c3bd8a431f7e 0x365613f8b41101e)) (q (w 0x365e4fa89991b2d 0x92422e84a70901 0x1e9c56f879d09c2 0x10326d2c59f0b46) (w 0x369e1c58333052e 0x460d8da512e5 0x25c43d3879d0492 0x28526d2c12b0686))) (q (q (w 0x7946d38da5125e 0xc1c095834d0c36 0x3efc1e783cb0792 0x36546cbc3071b2e) (w 0x290c51f88030fda 0x1dec3c087831616 0x2d044078c8f0efa 0x3a3c61c4c8f84fe)) (q (w 0xf244974d958db6 0x1dec5218fbf125f 0x26444cf8d9502c6 0x2d044078c8f1532) (w 0x203e13f812b0dd2 0x4ac51f8a691a89 0x13ac05d4a998b4a 0xf8436e82b50cde)))))) (q (q (q (q (q (w 0x1ccc58186f90dea 0x1f44458870089d7 0x7340c080c48cdf 0x16741f080991f0a) (w 0x1f0c5218cab069a 0x22444cc82b90f76 0x232c17e84eb076a 0xc1c1a189710c36)) (q (w 0x58c0e9816500be 0x18403280670256 0x1ccc362812b02ca 0x29fc4cc8a2e818b) (w 0x2c2c5218fbf0792 0xc1c062877d0ef6 0x1ccc36285d507fe 0xf843988a2e818b))) (q (q (w 0x33ec62e89bd1a2a 0x78c48888cb076e 0x4ac0b181d303b2 0x3144f880f113a6) (w 0x13ae54c877a8303 0x31606289f10302 0x314c0628a791435 0x3692062c27f101e)) (q (w 0xd3c6c1830d0532 0x200c51f81e50696 0x1dec5218d310f02 0x3a04497812b1cc6) (w 0x2a643f6896d0e2a 0x257c731877b0f06 0x25946298cc112aa 0x186c062896912b6)))) (q (q (q (w 0x316078827f0256 0x365a0c0ccc1127d 0x200c51f877d1616 0x3b4c3c187ed0f02) (w 0x4ac731877b1486 0x9fc4a681811286 0x31449c80f1018a 0x203e062894c8303)) (q (w 0x24fc2aa81fd0261 0x203c0c080f10e5a 0x19bc7df4131818a 0x1bd458186cd0792) (w 0x76445b88f7076e 0x5940b1806703a6 0x1cb427585a50256 0x25445cb8ab689d7))) (q (q (w 0x314396894309d6 0x4c4407818104fe 0x2aea062c0c5126a 0x1b3436d88f30b4a) (w 0x60606288ee8263 0x13ae0788cc111c1 0x114c7548b8f16fd 0x8fc161863d1f0a)) (q (w 0x3b4c5d58cf3025e 0xc1c1a189710c36 0xcb2396c67307a2 0x1cb43e48b0b1cfa) (w 0x1c0c3398e3b11ce 0x169418381311466 0x1a3437c413187a2 0x1d6c196837f0dea))))) (q (q (q (q (w 0x236c09888b1060e 0x235c0c084eb11ca 0x604394827f018a 0x10fa098c18118a6) (w 0x1c5436d827f8c02 0x3140c0813111e6 0x93c67088fa818b 0x53c703413184a6)) (q (w 0xba4341881f0d46 0x26e45d48ce1077e 0x7ec739418184a6 0x13ae1038e72887f) (w 0x111400780110855 0x10bc29246018896 0x3c0058d930022 0x1c56129839c8d1b))) (q (q (w 0x197c11ec2e90479 0x23ec7718ce10262 0x4c40c089108263 0x253406280e50a52) (w 0x1094213852e8263 0x25cc261887c8303 0xd72396c5351562 0x117451b480f80b2)) (q (w 0x3a54098487d80c2 0xeac34886f6925f 0x1adc35d8e0b0c72 0x14a412989111996) (w 0x39406b89830baa 0x24bc4a680f113a6 0x4c64b480c50262 0x28ca43ec12910f9)))) (q (q (q (w 0x1cb45588531058e 0x24be2848b888e5b 0x93c11e49998dba 0x1cbc27b8ce11dc6) (w 0x13de0958f32847b 0x25324dcc5dd10c5 0x22c427b89f1047a 0x3b4c3e787d11742)) (q (w 0x4ac07289111336 0x4c609880c512d2 0x158c6ed82091f91 0x1bd435b85250a42) (w 0x24441db8e7f15b6 0x14a4072873113a6 0x4c406280d701e2 0x109c5bf413192d2))) (q (q (w 0x1f2c5a1423d884a 0x16941e88ed31cce 0x28fc534872c884b 0x1cb60f08eb089ef) (w 0x3a3a098cc210261 0xdd45864a2f8db6 0x244438b8a2e94f3 0x31407281311436)) (q (w 0x1c5c13f40c59842 0x4c4062896d0db6 0xcc01780b2818b 0x31606288ee8263) (w 0x16a413fc5010a61 0x1cfc3b580f6945f 0x2ade00b876b91ba 0x4212581c5031fc1))))))) (q (q (q (q (q (q (w 0x15ec69f4b4183da 0x3125a1cf270bb6 0xc6462440c59842 0x3d7c1af86f50de2) (w 0x2ce04a80b28de3 0x44217842b0a3d 0x1f5c277800f0016 0x1cbc2ab85ed1026)) (q (w 0x2e3e062881383ee 0x27c25cbc7ad1ae5 0x2e3e0628741171e 0x27243ac80f113a6) (w 0x2e3e06280f1171e 0x39725d4c5090a3d 0x1d72624c1631832 0xc1c09581d901ca))) (q (q (w 0x2c2c51f908e98a7 0x323e0b1877d0ef6 0x73a5ecc1ef17b1 0x26427881c70ae6) (w 0x15ce3588b7e89e3 0xd5c1ac823f1edd 0x29f653e816896ff 0xc925f2cbe50909)) (q (w 0xc965ce834d0d5a 0xc925cec067119d 0x39da192c7d90d62 0x174473647d98b6a) (w 0x1c6e448871a9957 0x3a2a1dbc3b717b1 0x4ac6244bd987da 0xc9609583249997)))) (q (q (q (w 0x46a69fc5011f3d 0x11bc7df4d45818e 0x35ce78d834a88df 0x3f2a6c9c4e91d5d) (w 0x18f45218a3f08a6 0x36ac0b3823f0ef6 0x3d843824d958256 0x365e18082748e0b)) (q (w 0x29026d2c2ed1121 0x166a520ce8b1956 0x1a40ba4cab9f0e 0x29a451f89169b5f) (w 0x36d65b98882922f 0x19ea6e7c07f089d 0xcb237ec6fd058e 0xbbc2784387870e))) (q (q (w 0x37460e9841c85df 0x1daa6fbc4e10919 0x4b47fc4df98042 0x191c7158a029c0f) (w 0x1ea4161887a9c33 0x21ee70c8e2b15f6 0x121423f801b0885 0x3a406d874c9c87)) (q (w 0x176c23c85349c9f 0x39ae5ea858b1f6a 0x2bb2543c717150d 0x267c48a896d022e) (w 0x2e941108bbc9ce7 0x15d60a48574977b 0x184a48dc91b0d45 0x1032257c4af095a))))) (q (q (q (q (w 0x3944544e7d9fae 0x39fe3a583909153 0xe42740c1fb0bd1 0x14246094e8b9a12) (w 0x33e667c8f669827 0x1e9c3a58e071bc5 0x22126f1c3cb0ad2 0x1946c54e8f8232)) (q (w 0x3a562818f629b17 0x260622d8f391301 0x30da526c3091499 0x312c3a54c3785fa) (w 0x12c437b4c4b9a12 0x3b3e05f876a9d5f 0x260277dc7291ec9 0x21044c0ca3f1662))) (q (q (w 0x2d8c2ed806100ca 0x1d543d74eff88b6 0x3304477475585c6 0x351e26e8d468f5f) (w 0x4ac1458e671c21 0x79c45a4e118b4a 0x9944a848b583be 0x1b5c1ea870084cb)) (q (w 0x1d5c1c0832a9e5b 0x9247c2879b0442 0x33cc1a5812f212e 0xc1c3e8875b1726) (w 0x18dc5db82929e5f 0x1ad437086e31aea 0x1c9433f8cc50e1a 0x81c2f443e787ce)))) (q (q (q (w 0x1c367fe835c8bd3 0x2eea799c119195d 0x30845084bbb8e3a 0x141c2a4853e9e6f) (w 0x25946f789969ea7 0x3d9659286fe9ec7 0x35a2658ccb10d41 0x1a046674d698872)) (q (w 0x3a7e39d8e9e999f 0x3dae4ef8ea71419 0x3cda7b7c4710a8d 0x28345f389cf0b0a) (w 0x3cde4ef8f6b13da 0x1daa7b5c6551bdd 0x2f5460390350b02 0x12a432d476b91ba))) (q (q (w 0x2e545ed89cc8953 0x274c7be85530b4a 0x305c4eb4f8782b2 0x14ec6378bae9f2f) (w 0x18e431d835b0d02 0xf5c1218aa698df 0x135402580a2954f 0x12e0b781cb1596)) (q (w 0x3234051c3a105f1 0x2c0217cccdb18ae 0x3912565c7831042 0x1f5c4e94b018b86) (w 0x3b340d98ee6991b 0x179c64680f113c6 0xfc0b441b39c36 0xff616b83fc991b)))))) (q (q (q (q (q (w 0x1be2722c05b06bd 0x9d21dac667076a 0x34f2766cfa500ee 0x133c3504f998872) (w 0x3e7607889409f37 0x1be428c86551731 0x24fa5cccaa310ae 0x3c44f14f9d9f3a)) (q (w 0x132400784709f43 0x1ccc6f8894c9f4f 0x16cc0d94733a0fa 0x314e1cd8c528367) (w 0x1a2e34584670c6d 0x3eae0b3801702c5 0x3ee612284630649 0x3f161c983851d09))) (q (q (w 0x1dfc67a8fab0e99 0x3f263f287e91486 0x21040b380a90bb5 0x3f2e0958f250ef6) (w 0x168c7e9c5890919 0xe1416f87ad1f96 0x15e4203840b0726 0x16240208f9e9f97)) (q (w 0xd3c2d18fab02ce 0x290c792877f19ea 0x15e47e587e50fd2 0xbc13840418256) (w 0x1662138c2330c2e 0x1d4a02dd03100b6 0xf127e5c239194a 0x15e4246418f831e)))) (q (q (q (w 0x393608b8e4c9faf 0x3f66216842f0a7d 0x163441e8d610025 0x36343f24fe18b0a) (w 0x3fc62728b629b1b 0x16742d2904f13ad 0x20f25aac5a516aa 0x3ca418d82f50432)) (q (w 0x86609f8af906b2 0x42047bc8fa51079 0xd4e18d831906a6 0x176c4208f871f2d) (w 0x1b2410c83c9027e 0xab40f980ba95f3 0x139445f807504ee 0x2d5457c42ad89b6))) (q (q (w 0x22fa156c93f055a 0x77c0f389031fea 0x240c7f3883c95f3 0x2be60e981df15f2) (w 0x10d457c82f50559 0x8641a9835b04a2 0x2632156c93f027e 0x8641a982ad1652)) (q (w 0x1d644e4813f127e 0x8647be86c88433 0x15b443d421982b2 0x28fc5988dd91ece) (w 0x1df43bd84bd10ae 0x186c51b816717ca 0xab622d86410be2 0xd4e10483a30831))))) (q (q (q (q (w 0x2ab22b6c2191709 0x272257cc6730b3a 0x422a2b6c56d18b2 0x2d567d28b2985ea) (w 0x18625c2c5ab157d 0xcb410e86ab1ed6 0x3e3a7bcc38f0666 0x11ba7c3c48f095a)) (q (w 0x29b47b3446f860e 0x1df43bd8b0b147e 0x33fa7c7c0e5053a 0x19c434f4fe781a6) (w 0x3fee6d08a1c9ff3 0x165a7fec65f1c5d 0x5b42d64fff8956 0x379c22b847e82db))) (q (q (w 0x1b6c38b8c9a8b5b 0x38407980069937 0x20144344007860e 0x21a62648470900b) (w 0x58c4a5c94b02d1 0x400622a85349bcf 0x30326b5c3d51ad5 0x1dcc7f950058792)) (q (w 0x16ec64a50078696 0x405e0a9835aa023 0x3b1e39381fd1d8d 0xc8a595cb2b0c0d) (w 0x504597501d82a6 0xc1c74d4b2f8aa2 0x374075874a9d37 0x40ae63089bca03f)))) (q (q (q (w 0x147a817c0990745 0x168c56f50338a92 0x1492821c5890af2 0x3bfa822c58d1b82) (w 0x14ae356852b0256 0x149a826c5590a3d 0x7dc0ca504f8aae 0x16cc75041958b82)) (q (w 0x1b8c13d8636a0a3 0x39dc33f86b50dc2 0x1aa4299427b8e46 0x3abe35a8eaea0af) (w 0xc4c66180571925 0x330e0848f009927 0x34023a1c0db0e85 0xd0c4b88cf31f7e))) (q (q (w 0x17c43158d3499e7 0xaf41e590428c57 0x34d620684070bb6 0x3c4780c5851439) (w 0x41663a089d6a087 0xd6a82dc59515bd 0x362c735505f8aea 0x1e0c5e6884902c2)) (q (w 0x116c32089c3142a 0x39ae79c81d90256 0x41a6305843710f5 0x13142808e6b10ba) (w 0x2cc45e08e590a6a 0x17c430d89c3147e 0x279c095845b0c82 0xa4c1ef8c369cd7)))))))) (q (q (q (q (q (q (w 0xbf413a824d01a6 0x267c02f8067119e 0x39ac3bd8e6302c2 0x279c0958a01007a) (w 0x15544fa81d90a96 0xb4c5f98ecc87bf 0xec4172873717a2 0x39ac3bd42d39fce)) (q (w 0xb4c4cf8e631f72 0x214408283170676 0x19042aa89f507be 0x279c479812b1402) (w 0x376443d42d38a96 0x15e42d188571662 0x398c51a877d0ef6 0x19042f8861b03ca))) (q (q (w 0x2874739812b08b6 0x270c16989150c22 0x28042aa89f512da 0xb4e2a589e711e6) (w 0x1394467873717e5 0xc9411f8c9c87bf 0x116c500864100be 0x3f9c146854b13ce)) (q (w 0x14048344bf381ae 0x2cc472c85351a6e 0x1ffc3fe8857147e 0x267c1ef8bf3090a) (w 0x15544fa896d1386 0x280432085f10c36 0x152c4f3812b08b6 0x167c598887a87bf)))) (q (q (q (w 0x28dc26e84e10ef6 0x190430d8be502ce 0x365c4674bf388b6 0x8fc5f9805f00ce) (w 0xb4c1ef81e5064a 0x27d447989c30256 0x116c50086410aaa 0xb4e4eb854b13ce)) (q (w 0xf7e03280611301 0x261c4c0c5750869 0x4112169c2d317e7 0x213469a8659124e) (w 0x1e0c3c288570fda 0x1cdc4cf81670efa 0x286c4e18a151822 0x249e1bf812b13ea))) (q (q (w 0x19645bd847b0c19 0x292c5218d3105c6 0x59c3be877b10ae 0x267c24688290f6e) (w 0x138460887370af2 0x270c50a892709ba 0xdfc09589f51436 0x7940ec8e7288f7)) (q (w 0x1ede6328a1a8c1b 0x17bc1a6823f1c49 0x1dec521847b0d5e 0x4ac50d86c502ce) (w 0x1ac59f447b93ce 0x2cfe2c68914924f 0x11ec02f8f151b3e 0xc0449388510a16))))) (q (q (q (q (w 0x286c36288cf1822 0x87419a88f313ea 0x15541188a01045e 0xcd650d86c90a96) (w 0x214403582551b2d 0x8bc467833515ce 0xcec1668cfe866b 0x67c4148a82859b)) (q (w 0x1e043b280af0b1a 0x35c08b8161122a 0x67e36282dd059a 0x45c48a858d1821) (w 0x327c0cf8274859b 0x33fc42886bd049e 0x34d20cfcae70676 0x1e0c3c287ed109a))) (q (q (w 0x20a417081671822 0xb340cf837f0f6e 0x183419a84e500ce 0x282c3628bf30256) (w 0x152c4fa89e705a6 0x8bc11486c90aaa 0x8744e18a150462 0x4164479896d13ae)) (q (w 0x119c667419f9436 0x67e0cf8950859b 0x59a169c03919b1 0xcd60958b791832) (w 0x2aaa23dc6610c25 0xb842b4460d871e 0x2a0e3a08a1a8f6f 0x2dee82f8c3306ad)))) (q (q (q (w 0x2f044248ddd0cf9 0x2de43dd87c31662 0x90c3a590611102 0x19042f88f691f72) (w 0x2fce22d812b060e 0x30ce2d184dd1789 0x914244c48902cd 0xafc3184c3780c2)) (q (w 0x1f3480386ad10ce 0x90c6f083cf06a2 0xaac1f043518256 0x7e463f82fd083a) (w 0x286c63286c48557 0x327639a89f498ff 0x32743624c9f83ca 0x19f46da82ac999f))) (q (q (w 0x38ac1ef8bbd1bba 0x17c459889c30c82 0x3eac06d8bf287bf 0x28541ef812b02c6) (w 0x36c7c243df9386 0x58c1a68fab1836 0xcd6183812b066a 0x94c5ca8fa50ae9)) (q (w 0xf7c5058335130e 0x28fc52189c313ce 0x5444284335871e 0x2f9c19a43df8296) (w 0xaf416e8a01043a 0x30441c78c0d081a 0x216c3c188490fce 0x1eec3e087c31616)))))) (q (q (q (q (q (w 0x333c47986c5193e 0x67c4a88a8318fe 0x214219ac9d71436 0xd6c48a8251163a) (w 0xcbc1998305071a 0x9441828b7a8f83 0x2c741c788510656 0x39444c8915143a)) (q (w 0x303a3e0c21d0f82 0x1f0242dcb79071e 0x87442d89870aea 0xe340d789148f83) (w 0x43a450541af86fe 0x1ac41ab823f04a6 0x4840d7832b060a 0x216c4c3908b1e52))) (q (q (w 0x1f04018822b006a 0x280419a8be713ce 0x31fc47986c5043a 0x286c0cf89511506) (w 0x1aa47b341af93ae 0x378c14d8c111bde 0xcd606d8c1b1f0a 0x58c0b38fab081a)) (q (w 0x1e0c3f388a5069a 0x2c2c3ad8a43147e 0xf3c5bc87bb0f86 0x4841ef89e7092a) (w 0xc1c47989c3142a 0x59c7d583348f83 0xc1c095834d02c6 0x1e0c3dd8a3f1486)))) (q (q (q (w 0xaf43ad88a50f86 0x2c2c3f38407081a 0x23cc4e18a1516f2 0x216e300851e866b) (w 0x141c2f985cd0b8e 0x1f0419a89e70a96 0x23cc3628c9f043a 0x26044c38a8318fe)) (q (w 0x25440d78233045a 0xcd650d89d7033e 0x33ac28f85cd0c01 0x152c28383df0be6) (w 0x36c0748e7a87bf 0x116c61b8b4b06a2 0x314505812b060e 0x287448a83df13ce))) (q (q (w 0x261c19a838f071a 0x6bc119822d1302 0x1b1463f8c9f199e 0x286c10e89c3142a) (w 0x2a0c47989510642 0x14fa0cfc9d7033e 0x59a0d7c63709a6 0x398219ac061008a)) (q (w 0xdcc0d8435183d6 0x1ab459541b18352 0x215c327851906fe 0x1cd42f143739546) (w 0x171c30043df89d2 0x1f0617f826e89a7 0xea44cc5031a7d 0x42c82749158896))))) (q (q (q (q (w 0xa6414b83329303 0x75c0728bb49507 0x131437f4b1d860e 0x114534876b157a) (w 0x16543f2802101be 0x101c3068bb51d32 0x2c74367830716a6 0x3ec206fc39507a2)) (q (w 0xbc4d54b1d8b7a 0x2604713817f0a42 0x1c8c69d49ab8406 0x22743558e989657) (w 0x2dee16b82929697 0x12025dec4f31b99 0x1a3a5f9c7811006 0x13cc1d24c0f9ade))) (q (q (w 0x306e0a98ef4874b 0x37140a8814b1fb1 0x327e004811a98ff 0x2e463e888651721) (w 0x2a8c42b826b11d9 0x1a8c1598b7a84d7 0x120a5bdc36b0d4a 0x32840684ccf88be)) (q (w 0x34d62e78f3e99b3 0x1bfc4588b911159 0x194e3298a2c9723 0xe8a69fc18b0399) (w 0x7bc176cc5705da 0x4ac3294d6f9736 0x15c43604db58b4a 0x148406380cb0a82)))) (q (q (q (w 0x38c22b8c5f50a0e 0x151a6e2c6010cc2 0x1845ea4de382a6 0x40bc0e64e2580ca) (w 0x16c5d741cd882a 0x2540e44e31a062 0x1060f280409cb3 0x18c056801d02d1)) (q (w 0x152c283853e803b 0x2b65108ade80c7 0x1c6a730c6c912d1 0x172c694471b8e62) (w 0x1bf43804d298d0a 0x1c0603480b28dfb 0x3eca731c1ed2039 0x5341ad4e6b8bea))) (w 0x2d246034e738636 0x2d262d28675143e 0x668c10f19a1 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,51509329334361160360861263421866418182),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(14,693328631907169929454030012421),(19,128450877253388956818538501),(20,7674638256168252850309),(29,59243416400319521383055493),(32,20771337609743961784390301034488209425),(36,6235476935654773530676),(37,4401753353801517744990785513848969),(41,6494006103054195196039),(42,761166618121920597),(45,140203236565127),(49,1121518367436087494),(78,102266125279367),(80,8301967182757513920662),(81,106115557138609),(86,3813571725788089097428966604677465285943738412),(89,7674566190327542120583),(97,1270064574820999191),(98,1139537711398584407),(100,462801633109047799366691630839095225425926),(104,1121527164602957921),(105,106115557138606),(111,314474552821352054828417941533),(120,16979255381),(122,7047503000858461921428),(152,7674732831760427630725),(171,124807321936022),(181,1125997773176488068),(182,262472306053458114634320543810),(189,58035486812987758201766036),(192,188022797295683),(199,76169411036720840517574803),(200,140204712927413),(201,1126021967331868859),(202,1013423726082072711),(204,1441187619047448597),(205,9482387620504831451221),(206,140200686117036),(207,139649050722388),(215,69823804983961882663182534),(216,623979814880775734392358338700),(217,9445872500154771898583),(221,68007870329103000978653317),(226,67405289149334536252956812),(230,549703715124060717428405125265),(261,8265100717857529208985),(262,8301827550826086908040),(266,15089819494550180372486),(267,140204444541154),(268,1121512867729973332),(269,1121519462718824533),(273,1315079681447600149),(274,1315106070263595045),(275,1315106069726666756),(285,1026918033095172228),(286,1540300898059345987),(291,886453928013460644046087569414),(292,1324114368627269638),(302,138003005079700),(306,1144014372185055295),(308,9445849982156433662112),(309,8458666062551884109357263060762644),(312,8449626696043126374533),(317,1148544913673797801),(319,1540282755714834454),(322,38085074311363111413989420),(325,314473646016451012195346997273),(327,2576175538225075449386119186563116),(328,8523413693229625057431),(329,12483674284),(334,10330469431197724491796),(336,13134550210374361653293),(338,88514981232656),(340,16980377696),(341,1153027618821677201),(342,20937876489859058136802284616439480328),(354,1216014784571498502),(357,105015844151468),(358,127008962699471),(361,118761551339653),(362,8191061518541202309268),(364,1148555359436914863),(374,1153027619358507165),(375,5152286701149666038394332898271368),(379,106115355779217),(380,1153045212618465440),(391,123708011634845),(392,163425616602537183589726994436),(399,311992929939422362203222278210),(401,67102135271650004267352209),(402,31435871731111196889497625),(404,11363464595622852853780),(410,1261029338288168967),(411,136349911621717),(424,122056328028307),(425,9445746381771072979101),(435,1139540463466283172),(436,126941712344346214680379418),(441,69291202203576370379077019215549636628),(442,1148557005885464733),(444,124258908332187),(445,140203706269883),(446,1013428674756812935),(451,1000348642941646050462498267156),(456,14905446628856040898589),(459,13134550210371207331845),(462,124830114095222515898785879),(465,106115557081245),(466,1153060606586519697),(469,139100905914525),(474,140754468479149),(475,140754468479133),(483,1135011022027219100),(493,571978473257269585834351525910),(494,106115691372716),(495,1121520017173315791),(496,12953575596),(497,19647332235236435579535368),(499,140203236270263),(504,140200551833772),(505,17114325164),(510,9372022455321329352886),(512,1261043631469527057),(519,118761551454356),(520,38388006895667805359087654),(528,80273342496835),(529,32039855016569794759639046),(530,38386973832963681350492182),(532,216060880781411),(533,108311694327940),(534,109411205955716),(535,116008275722372),(536,124804368744580),(538,100616858050710),(543,139103322226833),(545,11953940565911115702276),(550,116561924366468),(551,125358017388676),(552,125358554259588),(562,12027736550504854511622),(566,126458200178887),(567,26296424243129542303227924),(568,126457663250566),(570,6937425968303602832920809016836116),(573,125909249663172),(580,16624574865262901811396616),(581,314465182133603519358027694100),(582,15053020595190753755202),(584,112709740839044),(586,215421214167891416914290016281),(587,113809252466820),(589,15089914069593136472110),(590,120406322233476),(591,9408839379524223475862),(594,484582695638971730457588180224453869322289),(596,1639370194458026028),(599,125909249695949),(608,761194658957279365),(611,128452427041132916653998094),(617,8449613206687674122437),(619,869298644213735593),(620,127008023109777),(627,262472305868950137102397882384),(629,1139534415682314385),(632,42207532655818064223487422742362464392),(635,1022576859608056048777880059908),(642,15052948535398095282194),(648,1400667318371532822),(654,8449626718586067517589),(661,17282053273579747290263390357513510935),(670,76169411045732989051043988),(692,14905446628856175190060),(693,3800421137435417001991),(694,1121512867729432660),(696,69823915677937673894011027),(697,12618144956902162350131),(698,1144014920800567422),(715,262472305868963647901279993884),(716,140203236565158),(726,108210962388052657274740804),(727,1139510222534189209),(728,19647332212727234408218646),(745,138555176239228),(750,1117016417277452492),(752,136904499511396),(756,9445746397715199402129),(757,1148541614534819993),(761,1121518367436087446),(763,15436906723),(768,1031444175731146949),(774,37781330218939061262123040),(775,139104865788030),(776,139102516584605),(789,886461786031288140784654999584),(793,1031448573240713380),(799,702645111263600673),(806,38388006954236044213231703),(807,15384967400829514850329),(808,32644834507279763107266628),(809,38388006882169101574660118),(813,1639370194458083372),(814,1639378441399271468),(821,815247201408360601),(823,1400689311288639550),(824,1135037413527748780),(829,1648378493358686254),(830,1648386740299874350),(837,1148544913740849359),(838,8412697199442136760468),(839,1144045712428351662),(845,1153052361860325581),(857,1927607717301207090),(865,17114800344),(867,136901277950004),(869,38388006882169101775986713),(876,1076487319165960318),(883,1144052860663316666),(888,5192923314230155959457504298238102),(889,136901412503606),(894,115465919361883271307444302),(896,7674566194725924208775),(898,140754468380846),(899,9482775003198496850098),(900,999917329071923353),(902,8486430124843791212694),(906,124830114095224165166227543),(909,16980123822),(911,56825896815999337094086789),(912,1040437078246555702),(918,1261043631469543441),(921,1139534415212847257),(927,1751936540138848260),(928,16711852185),(929,118779396986059571631013892),(930,2040001),(931,138555176222784),(932,129659803073003585993244677),(933,1823994134176776196),(934,1842008532686258180),(935,8449626715836214706308),(936,15384967400829044949012),(937,1031448573777313925),(938,3910970979345934680080),(939,1769972931565568044),(940,16711950489),(941,3547445),(942,18135842874288826065534996),(943,3318029),(946,3481873),(947,3547409),(948,124826092160020613624643610),(949,2535563667321644799294094920695812),(950,3252501),(952,3350805),(953,2629943),(954,3252503),(955,116561924366473),(956,3350807),(959,3449113),(961,3514649),(962,3547417),(963,3186971),(964,3219739),(965,3318043),(966,3350811),(967,3416349),(970,3252517),(972,3350821),(974,3252519),(976,3350823),(977,126035017979635242799349786),(978,14352044320389790793794),(979,1783483730447679532),(980,14499618272979467206722),(981,1819512527466643500),(982,1842030525603495980),(983,1139534415078293528),(985,143615855595693014157250052100),(987,122105418783589787157012497),(988,14794766178158820032578),(990,7674638254518985392264),(991,3121461),(992,106114214838436),(994,51177428023221085793878941840464576518),(995,8302007728900203405472),(997,3137847),(1000,3547447),(1001,14942340130748496445506),(1002,218259904036963),(1003,1153060607526371541),(1004,9445881521098727366875),(1006,3187007),(1008,1148548762098712766),(1009,959370086871089305),(1015,3547457),(1016,3252549),(1018,3252585),(1019,3285317),(1024,3449161),(1025,3481929),(1026,1616849446199934984),(1028,1878068121400131634),(1029,1945622115810689074),(1030,1540278906014556182),(1031,896320791733649543),(1032,3318109),(1033,139103322153113),(1034,80273342496875),(1035,117110270566547),(1036,92368775725188),(1038,103366375415941),(1039,1040432130780610710),(1040,3514709),(1041,65287897906426778783719557),(1042,3800484190580992409622),(1044,19647258394216945212899336),(1046,1116984526607818884),(1050,1026900988382969956),(1052,311992929976338370547801489474),(1053,815247201072816281),(1054,954843394345042004),(1055,9445746397715132317841),(1060,3514721),(1061,864771401797632064),(1063,1134987379439861884),(1064,1143994578694602878),(1065,963850593599782998),(1067,3416421),(1068,3121509),(1069,8449590689239293116622),(1072,1616849445528829960),(1073,9445849982155896750237),(1074,3449191),(1075,3481959),(1076,126457864577158),(1077,1400652473018236964),(1079,819735405523927094),(1085,59487618077575848663061454480952885314),(1086,423386195876323335),(1087,1035908187637710950),(1090,684627416702812184),(1091,1860053722890649650),(1092,1008886589873487968),(1093,810728206269186100),(1094,657604719426961424),(1095,1153045214564819104),(1096,139101174472878),(1097,136354073264332),(1098,1116993323170717828),(1099,1040455772025577641),(1100,262469585527588075255755751428),(1102,37783433354935644885319712),(1103,126457663250575),(1104,1607853794636169276),(1107,3137845),(1108,6491133728864293958900754025783321),(1114,702640713217089569),(1118,9187136147929091252309),(1124,38387453493357689371549721),(1129,139103590686884),(1134,548888),(1135,76170776109298042581254292),(1142,1531279404348096532),(1146,2515281261345065992355733280669724),(1152,9408969986663605567636),(1159,12544240880419607060505),(1162,567040919343837847599174451333),(1163,1022644862607760090003017424928),(1164,9224227824150620070045),(1165,106394917931006581512323104),(1166,1585389678407458848),(1167,8781690628261239111814),(1168,99516809379987),(1169,7969754636150751002757),(1170,116561924366501),(1171,1040428282288414855),(1172,140754468438189),(1173,139103322087600),(1174,13134550210374361849892),(1175,1126021967331893405),(1176,136904231075936),(1177,1040449722765156487),(1182,1148518522240204950),(1189,983009018435182895615164211220),(1196,1035926876180766772),(1203,1153027619761291424),(1205,14093884496541143916583),(1208,1491011),(1209,119998505593084561080893444),(1216,1013427027301343385),(1221,959366238378991749),(1228,1139532766214004893),(1233,824258248953725061),(1235,1153045214564909263),(1237,8302007727797335957652),(1238,7969952806079227281540),(1240,240188780588150954005828599833),(1241,1396149423549374502),(1242,103367843486942513972305945),(1243,138555176222816),(1244,9445849982156567838877),(1246,136349240836228),(1248,103366241173637),(1250,32039670540121858879045636),(1256,10330424396850718212115),(1264,17614096554156082120614521895129235460),(1271,1387177408666705956),(1277,14093884496543895789647),(1282,15385039467769401614361),(1287,140204712927415),(1289,1013428127954239645),(1291,1540300898462031959),(1295,1540287703718486098),(1296,12618036870511105556559),(1297,139105000063037),(1298,2892057),(1299,99517413433477),(1300,104465887043734),(1301,846776247090651269),(1302,1720444885033271358),(1303,1540300897656692758),(1304,6383316631413488566420),(1305,1720444882952806462),(1306,28412966809682178847457300),(1307,28412966809682178847457288),(1308,108313439240333),(1309,97019507005258390101475335),(1310,11363577188362450542617),(1311,3383639),(1312,140754602811564),(1313,3383607),(1314,2547993),(1315,18740379584583234373206036),(1316,25691961310803128658108438),(1317,3416445),(1318,762601289780547599211818008582),(1319,1040457422299537541),(1320,130857387319462),(1321,38387195225417763256680495),(1322,13134824931601100324932),(1323,32947139744644019507281964),(1324,3468379716618840866835),(1325,13023973324872827199510),(1326,12655038443398636167190),(1327,1540282755446104086),(1328,1396149973036736534),(1329,140754603188429),(1330,140202162692249),(1331,1135012665723887680),(1332,3383679),(1333,11363464594523139842073),(1334,11363568183911840456729),(1335,981885336094474395),(1336,1148517422460141725),(1337,100617461874836),(1338,7969682573058013659200),(1339,13208364209916567396422),(1340,9445881522746249633949),(1341,1013427028241064089),(1342,18135842811238431282331656),(1343,136350247157824),(1344,11363937490076401287193),(1345,1387137825576951828),(1346,972895731307806868),(1347,140204712902813),(1348,1589827299619561554),(1349,3137889),(1350,1724931989905735712),(1351,1544781406935744532),(1352,1153061707843354796),(1353,1855536379099480096),(1354,1445708813008764960),(1355,240188780329896536974230421536),(1356,124830113842983000930181145),(1357,1035927981732978822),(1358,1477237858892357640),(1359,140200014823574),(1360,140200014921878),(1361,3416405),(1362,1860056472475123774),(1363,314473646274736963223181254703),(1364,1589806406750928928),(1365,19647332235247982129479712),(1366,1720444885033402462),(1367,25692699239112873404039188),(1368,115465033918161135642271766),(1369,2892085),(1370,1720444885033402430),(1371,25388475337673277540737030),(1372,107598235323386771133341701),(1373,14093884496543291547703),(1374,14093884498192558989367),(1375,1837528577726857282),(1376,1603338648727339085),(1377,140204712927420),(1378,38386973832963681350451225),(1379,38387453479834795660148768),(1380,163422896224259102404061036553),(1381,15827698275141298602004),(1382,96218610188421),(1383,689132662241525788),(1384,8523220013704153186436),(1385,139103321989289),(1386,8523359645635513254057),(1387,11363577185613537116185),(1388,945882303675396962261567692846),(1389,140754468774076),(1390,1720444884026400827),(1391,262470492037476332793191841836),(1392,9408839381174900383916),(1393,140754468757692),(1394,103366241001619),(1395,117110606307475),(1396,105015844151461),(1397,936844940499099784),(1398,869294245227503764),(1399,100617260548159),(1400,1008892086827352149),(1401,140200685994137),(1402,118211795656857),(1403,3449175),(1404,1720506464261365885),(1405,1612345298226176038),(1406,59848580340445931772117127),(1407,125358352932996),(1408,1153061707440464029),(1409,1540282755446136851),(1410,7969700589106596216967),(1411,103366375415956),(1412,136349911851093),(1413,3416373),(1414,140754468577468),(1415,45639163538459366680371220),(1416,2793781),(1417,1153061709319962807),(1418,1445730799080120340),(1419,314470019275912684101796749334),(1420,7859114702455671259283),(1421,7748456756011550802067),(1422,68010047315149913253265540),(1423,1071983718196240553),(1424,1130520614391619717),(1425,855784546259771542),(1426,3137857),(1427,1135023664531251224),(1428,105015642824873),(1429,1148544913673683120),(1430,68010047053911997807755400),(1431,123709488152729),(1432,3383655),(1433,2941285),(1434,1720444883154198590),(1435,116010759012502),(1436,1139532766213980314),(1437,1008890439305035872),(1438,15384967400829514850324),(1439,1144000075715813473),(1440,1139506373773656209),(1441,980554900497293909559236362269),(1442,9297920205609078169724),(1443,9445872482559699689625),(1444,3813600310836321025920709897248486133677998084),(1445,309517653216830649460676886550),(1446,100616992293017),(1447,11437553318590417354790),(1448,1855518784765788192),(1449,38385793119740276106379296),(1450,860288145484464261),(1451,954848891298914388),(1452,1017933926738911410),(1453,1121512865716158548),(1454,274854729019115366590001463342),(1455,3137879),(1456,31435650401713008196976648),(1457,31435650401713008331194376),(1458,1153061709319880926),(1459,38387896201690914952200230),(1460,968389378672681031),(1461,1116971876787429401),(1462,140753461944496),(1463,139100905971886),(1464,69823731201487537983512728),(1465,15089828501747556081668),(1466,968374537145360519),(1467,1855551774141546556),(1468,1387141674270367780),(1469,1153035866635477168),(1470,100617461989524),(1471,57430728741723228793978967),(1472,1121519466880598168),(1473,1035946675980648595),(1474,15053115181229429940290),(1475,792726454156796037),(1476,1126021967331868829),(1477,1148555359906676919),(1478,11806488200064608370720),(1479,1139537711398125655),(1480,314473646274736963220564008998),(1481,1396149973036736550),(1482,1040449173949063318),(1483,33551602663459632861003820),(1484,8458398706494355216313654517989396),(1485,140750441808029),(1486,1143993478645227529),(1487,3121495),(1488,3514711),(1489,2810167),(1490,10330415389651463372805),(1491,1116971878934913049),(1492,120411020501188),(1493,11437553318590417379366),(1494,17114833101),(1495,117661570228358),(1496,9445602257235134111805),(1497,1540282755446382662),(1498,19647332235247982129446932),(1499,9445804942310728138925),(1500,140753461969069),(1501,140204444410069),(1502,923334141616988300),(1503,1148556458747240655),(1504,124825649627337670324174870),(1505,140204578291884),(1506,29319919505397767626555414),(1507,28412966863738020437475350),(1508,28412966809694825110355993),(1509,62870636653085369849487502),(1510,3514697),(1511,8191210138978240086161),(1512,9445868003702573760684),(1513,96717644530288697423372305),(1514,1787965337157812228),(1515,116561924366471),(1516,140754602811585),(1517,15237582618667923464254),(1518,103915996954781),(1519,986376289861664908),(1520,136901278285876),(1521,945824577910268267328631742508),(1522,31435023104301719850500104),(1523,16711868629),(1524,1261090910939324436),(1525,26296092093637178211598355),(1526,1144031964371361887),(1527,103366375415972),(1528,12953485364),(1529,1265555480454397960),(1530,140754200305877),(1531,1040433780048076967),(1532,37781330218940160975093792),(1533,257522661737848336671119294472),(1534,846779545021554828),(1535,1031424932129906845),(1536,1711436585125765173),(1537,7674624745369370738828),(1538,1134992876326625365),(1539,14610298737421724516418),(1540,9445872482560505192608),(1541,140753327480999),(1542,96718677692073663508422681),(1543,628945781760990156851004973196),(1544,141303955308668),(1545,140202431127709),(1546,1387141674538803220),(1547,2089209),(1548,2531609),(1549,1040449723704950953),(1550,756695457309204614),(1551,99517749108884),(1552,2072825),(1553,11363577184513824161817),(1554,1031443076219117701),(1555,15237582613718174720022),(1556,1121513969187749985),(1557,15237582613718174720038),(1558,1265547233580154912),(1559,140200686035104),(1560,92368640614409),(1561,3579060206902641426454),(1562,63477776521383864298703544457057632288),(1563,31131869222122384531832839),(1564,864776896871931929),(1565,1720444882952634419),(1566,16711868569),(1567,2629913),(1568,1000352270494106844473351045152),(1569,824256599484965011),(1570,1153061709319880894),(1571,12618144956902162473030),(1572,18135916674775919785852948),(1573,1002816059063645395572853194758),(1574,139103322103968),(1575,1121515618522431574),(1576,846771848238760081),(1577,37782510923150869070585881),(1578,92369446740065),(1579,140750441906336),(1580,2040033),(1581,1126024165952250003),(1582,959370085461631123),(1583,1040457421293019271),(1584,136904298913985),(1585,986391683225854100),(1586,1157564758922084416),(1587,1013430327178879174),(1588,1117010917370028164),(1589,1153061709319774398),(1590,9445746381770133455005),(1591,8523413694878892572838),(1592,139101174489277),(1593,314470321470415540720478142508),(1594,1391626030229389320),(1595,1153027618821611673),(1596,1071983720276615343),(1597,7969808689242353901701),(1598,1148557006153965749),(1599,1040453574210543748),(1600,2924825),(1601,1031423831812808851),(1602,972865490711134341),(1603,16711950552),(1604,1031448573710205077),(1605,118761551470739),(1606,10330320810210863775751),(1607,232759023736076107084845989908),(1608,127005875388591),(1609,1148524020133961863),(1610,1013431976379195542),(1611,103366240837765),(1612,118761551274131),(1613,140204712960188),(1614,1157564758922084448),(1615,6641530511650192507015),(1616,1153061708313157822),(1617,124807187701924),(1618,124806717800596),(1619,1153027618216861757),(1620,1040432131183132807),(1621,307041169597786374370585231388),(1622,9298023808193663434908),(1623,1031423832416747653),(1624,77379960255388397843382447),(1625,100617462079638),(1626,9335183005420965167254),(1627,8264843959344669401113),(1628,136901278269492),(1629,96218610172040),(1630,8301827554674377588872),(1631,6936718953624775065733),(1632,139104932864213),(1633,8301850071023783952520),(1634,140203236270257),(1635,815244452427899013),(1636,140754602934444),(1637,26296350433634148407255060),(1638,136349105725449),(1639,12101532543344124690439),(1640,7969952822022145908869),(1641,7748727289401961281181636551303190),(1642,1153061707239112876),(1643,1950094376940470304),(1644,77380661416341023655182433),(1645,1153027619627049120),(1646,14942159951025246642182),(1647,1117022463114641508),(1648,140754468323485),(1649,14647012062339038109700),(1650,64079746868077093224218708),(1651,139104060145843),(1652,4685968444562810036279),(1653,139102919516317),(1654,118209647976595),(1655,1116998822943662096),(1656,25994340335139282386731012),(1657,51509349614293674749765282574907785220),(1658,1396149973036507155),(1659,9408956492909435797708),(1660,103374595022295088895549462),(1661,7859159740101682143365),(1662,307041168527758110209454997532),(1663,846776247426293908),(1664,207993875794555023565875363844),(1665,972894631594729629),(1666,972894631594729605),(1667,136354408882380),(1668,14942159953224739758086),(1669,1004420928095387712),(1670,14094708658021262041135),(1671,127001042673703),(1672,1148524020469465245),(1673,53199119357155448965939336),(1674,779215654804922503),(1675,68916630976868551216070813),(1676,136353871487108),(1677,1720444884831576111),(1678,1720444882952527919),(1679,4361245458677495114858771834413064),(1680,9445881489759759892637),(1681,37480722203628425615786028),(1682,63473212966837899587181743815665393708),(1683,1639378441399271473),(1684,140204712845519),(1685,71636566447463096424087620),(1686,10293760624173689438274),(1687,11252991316006586122306),(1688,1396146124343336982),(1689,262474421489161483201370275844),(1690,140202162528413),(1691,13208337187768711766095),(1692,1135029716073300092),(1693,1153061707843240112),(1694,13134568226422474448964),(1695,8191340761509778399374),(1696,8191178622027588354190),(1697,9445872479811256221844),(1698,6641530511650326749316),(1699,4259615213975983427414382317690649456322920492),(1700,13134550210374361849933),(1701,13208337187768912502791),(1702,118211795779732),(1703,815247201408360596),(1704,115465402853049207104331808),(1705,1148555359436914878),(1706,11806488233050628382752),(1707,207993875794555024665588318212),(1708,108312969494662),(1709,12101532540045589946385),(1710,64381941429492603098791988),(1711,76170185763930494244798588),(1712,968391031027835037),(1713,14094442976435948740702),(1714,968378385771675814),(1715,14093884496543492988990),(1716,1603340298196131925),(1717,1720444884026351671),(1718,29319919473846178935898120),(1719,17181450397),(1720,269902968788186869195566759980),(1721,421971238626555051005072979392653101989910),(1722,127008761110703),(1723,140204712566957),(1724,981902380337037398),(1725,9445602263833748308143),(1726,1116978477883990077),(1727,74961592143371466979074180),(1728,999917329072046230),(1729,19647332235236435579551764),(1730,1139534413668450368),(1731,1139540459775164573),(1732,31435023095294520595759112),(1733,12101532542244747419653),(1734,1445725307562344510),(1735,1139534415078621248),(1736,1153027620231151761),(1737,140752589619407),(1738,589329277375936477927898816520),(1739,92919873806472),(1740,11806353092076257116189),(1741,127006881996969),(1742,16711483488),(1743,959366238379032733),(1744,1148554809681100897),(1745,9445881514501657575622),(1746,139101174472881),(1747,96725429056282854917668884),(1748,122408425186410819356295234),(1749,18740379517029239962648584),(1750,119688342092277903713206338),(1751,5903647236803349586055),(1752,1004420928631717972),(1753,136903627808916),(1754,38388006895679900456771609),(1755,1139547608681193629),(1756,140202162446517),(1757,9408965499558397796542),(1758,8523395679381877997718),(1759,1135007168165748790),(1760,959366236432547868),(1761,38385793119740276307787798),(1762,8523427206229543993549),(1763,1153061708313002129),(1764,7564011834922329342097),(1765,2555893127110045134513300061126722),(1766,936844940499099788),(1767,8412634140247971733645),(1768,1153027620231053345),(1769,6493974569610130817159),(1770,15053020599039514230850),(1771,106397573658627413702639648),(1772,13134644787616005505101),(1773,130307430326404),(1774,886471457437845056170932953120),(1775,1477290084553752584),(1776,11437445232199360462895),(1777,999917328870719671),(1778,3456759802610970293228846808983953707041439748),(1779,119996218070701037062397972),(1780,7084310912915574169664),(1781,11806208974138261053457),(1782,136349710737540),(1783,14020088513050138124341),(1784,140754200223897),(1785,1585320401456857105),(1786,1585320401456799761),(1787,123314344747334449559617602),(1788,25388807397082652290990086),(1789,9297974251003831173244),(1790,139104932864215),(1791,140204444491992),(1792,92369245626500),(1793,139104932864153),(1794,140754468946149),(1795,14647106643980540108804),(1796,71946493676246669305866396131615981574),(1797,127008761045158),(1798,32040297616812779986280454),(1799,7969817696441138839687),(1800,38387195238940657437827097),(1801,2072744),(1802,7010550965915685666961),(1803,136354475253845),(1804,1612415117617307735),(1805,16980582616),(1806,69521204589670402033369222),(1807,8486475169637499846790),(1808,1153060607123431581),(1809,118757524643975),(1810,1787965337627672585),(1811,972865490711117959),(1812,1139548160047677613),(1813,1612349146651205719),(1814,125909249466541),(1815,129757876101284),(1816,1148544913942167758),(1817,6457112614906776092808),(1818,100616589467780),(1819,972895731307823254),(1820,1540287703718486038),(1821,1121527164602982497),(1822,37480722203628425615786021),(1823,56826646987983072070380302455355416580),(1824,2150158273491163044391430960373764),(1825,812186592599971418776158175302),(1826,7342659925882862485639),(1827,1153060609606541486),(1828,71635791567149200395419796),(1829,3800484189481279455252),(1830,1013428127954018461),(1831,15089733919008555704326),(1832,1035925232349929606),(1833,1927610467892314174),(1834,1031423832416821381),(1835,57128128270896396512624776),(1836,8191075029339883053191),(1837,1126026915805282482),(1838,1387141674270367764),(1839,118761551708293),(1840,14496989236),(1841,8191322743263783526545),(1842,38386973832974677137874969),(1843,103670074941846170930438166),(1844,62871706577752443885592712),(1845,1040457422433755271),(1846,140754602934447),(1847,972878135564640392),(1848,1148541614937079953),(1849,118209782268051),(1850,1031427680908943508),(1851,1153061709118496990),(1852,1153061707440578750),(1854,792374714829100677082189766688),(1855,2150098845719558013830938960642052),(1856,1153045214564843665),(1857,972883632652992660),(1858,2576128491667288936085707345477676),(1859,968379483134885942),(1860,1153061708313141438),(1861,2150098845719558013830939430526982),(1862,2924853),(1863,64381978300462753186365464),(1864,972895731106570390),(1865,1400676115270000722),(1866,1540282755445891091),(1867,761192459732680849),(1868,19647332235249081641074710),(1869,37781330218940160975044630),(1870,1914087020935282696),(1871,1013431975909269661),(1872,999917878962176135),(1873,1121518367436087431),(1874,1040453574143393927),(1875,16711950551),(1876,11363649242107861958661),(1877,139103590695076),(1878,2150158270771006118239079124811820),(1879,1139535514053419196),(1880,1261025489527685137),(1881,115457101809195093984813111),(1882,8707800064226497896593),(1883,8191322758109539254407),(1884,972894631594533017),(1885,118211795460249),(1886,869298093988085913),(1887,15385134050509878386741),(1888,11806208975238779346969),(1889,11806479192865823236121),(1890,761196308224704647),(1891,140202833739969),(1892,118761551200403),(1893,127008962543780),(1895,25388475337674377253666820),(1896,11437553318590417354774),(1897,11437553318590417379350),(1898,93696436884977388666396697),(1899,1153061706299728048),(1900,11363757335096190189604),(1901,1031424932129742981),(1902,38387453493361538668937248),(1903,8006846303024618815652),(1904,7563957791726800871560),(1905,9445872506202890772637),(1906,69521425955105635693084806),(1907,999919528296767638),(1908,1135007721545826428),(1909,1013431976379195575),(1910,8302007697010741919892),(1911,17114603665),(1912,17114833125),(1913,126035018141776923609833493),(1914,1040432131183288470),(1915,959366238378950809),(1916,1013428675696337044),(1917,17249050688),(1918,93094298697315655289839636),(1919,141574580437472461531079393264546506604569),(1920,1144052852273717333),(1921,1031424932129874068),(1922,11806479192865823432736),(1923,11438305440071300866067),(1924,15237433991081509568534),(1925,981901280825409620),(1926,1148517422661345425),(1927,124808865546388),(1928,1148554259522642124),(1929,77078319199902630703136940),(1930,127005338443912),(1931,1153060607526084765),(1932,140203236311206),(1933,2576128490155799620174094440783916),(1934,1040457421293019305),(1935,2150175605558518084890695901233196),(1936,981897982155882520),(1937,959366236768223379),(1938,15237433991081979469849),(1939,1585320401457225760),(1941,9408866404422468894877),(1942,1720444882952609847),(1943,589386673847065438610858665177499052711982),(1944,779215655408902277),(1945,1031441424804364421),(1946,1126026365982359730),(1947,876630),(1948,1540287703248216083),(1949,3800484194429417340950),(1950,100617059377302),(1951,140202632290461),(1952,116010624778388),(1953,257522057164172478927826354196),(1954,1040457420286345351),(1955,136354543165644),(1956,14905541226988472623148),(1957,999917328870719511),(1958,4686022490505305563183),(1959,11474446838077608960055),(1960,172884213794315999365151217887529065201710),(1961,1013431976379195590),(1962,14093884498193632993367),(1963,1031430430090764457),(1964,10330307299411780313096),(1965,8707894643667500302468),(1966,16711876801),(1967,1130507972356915350),(1968,140754468380845),(1969,114855037223830736656498795),(1970,1445725307562475582),(1971,1540287703248683030),(1973,14020592917858610585653),(1974,7969961813278951940243),(1975,69521425950599287017750662),(1976,8301994206003068993669),(1977,119311306506264),(1978,12101532525202183069701),(1979,140204377366732),(1980,940927525594490895379565289492),(1981,3969679664935341329451999059053977205614166060),(1982,1121515609998917656),(1983,1157562007659970644),(1984,1116979029519540358),(1985,8276094660117651752209828521984032),(1986,30830043577577798159613956),(1987,76775497444672370961154222),(1988,136899399221272),(1989,210469454010749894714980565017),(1990,1134986279256858705),(1991,31133049881308641494245398),(1992,1724914395572043808),(1993,1134991228871409788),(1994,14093884489946423287870),(1995,136903425769556),(1996,13134568226422474448981),(1997,9445795929614452318384),(1998,139102583947432),(1999,262470492037476332790507159556),(2000,139104865665109),(2001,999917878961954963),(2002,96768366002309),(2003,1035947775090065607),(2004,954848886466486293),(2005,1261025489527685125),(2006,104465886920839),(2007,32644834507279762436161544),(2008,67103352950438941372235908),(2009,1040455773166313607),(2010,119687567288493311217205314),(2011,1648378493358686257),(2012,3837386685925652897799),(2013,1008906931979452512),(2014,959382182505652357),(2015,11437373172956055117849),(2016,972894627433619589),(2017,7969700589106596290695),(2018,21104029996757999467943174895263260718),(2019,130857387704455),(2020,8296300305348318085153005750108166),(2021,1031441424804118661),(2022,762659319474267695125717221380),(2023,968374537145335961),(2024,972865490711109768),(2025,123315045764145496063590466),(2026,7969952794534355206277),(2027,123315045764145495258267714),(2029,13208422760010325221414),(2030,15385134050510213890067),(2031,5903665252851260653701),(2032,532373460936253588940776251489),(2033,7969961814378463568008),(2034,38386973832966430800666646),(2036,17614096554156082120668585983862038572),(2037,2576175535806559587752570792615984),(2038,2535563670948496279326200072478766),(2039,11843381709105365966910),(2040,31435650401707508222795784),(2041,11806353092076257017881),(2042,761194658957254801),(2043,1860043276791988246),(2044,76171108312835801694470316),(2045,76171514154723913533194337),(2046,139103724937380),(2047,269902968640612919904559448092),(2048,1540282755446333462),(2049,115465033918169381509677135),(2050,96721112788409775122980889),(2052,1531279404482338836),(2053,1040455771220181161),(2054,140203236532407),(2055,14020088513049668362285),(2056,1148541614467752086),(2057,1711436585125814331),(2058,14093884496544365289527),(2059,118209782366374),(2060,8449424029661579591814),(2061,6641629589740938772532),(2063,14942245541958624911366),(2064,1135026966690889852),(2065,1040455772025577607),(2066,1139548709937578153),(2067,227056332455986),(2068,123315119627687931564097602),(2069,8302003213201853956228),(2070,7305658333200229924999),(2072,140203236565190),(2073,1013428127954256068),(2074,14610384314611207356482),(2075,1035947774888738918),(2076,140200014921894),(2077,38388006850642805812371511),(2078,102265924141189),(2079,115464222261428487545389103),(2080,106113677393948),(2081,1143983581094928469),(2082,64383048409795003325325409),(2083,1031427681043259561),(2084,125909249401001),(2085,125907236135081),(2086,1121513419298078873),(2088,8302021240249378291847),(2089,1261021641035644935),(2090,119860593524904),(2091,1540298698364862486),(2093,2535563670948496234285804477055005),(2094,886453928013460644046087569431),(2096,14905446628856040955950),(2097,756690507694350397),(2098,8264952076524132671509),(2099,139103590449316),(2101,1540278906819895303),(2102,13134550211474074664996),(2103,1153045214564843677),(2104,88520954478620),(2106,1040457421158785193),(2109,6494042131851214160008),(2111,8264848494286016135264),(2112,12483698857),(2113,95669055627419),(2116,1012737713966424133435226759174),(2117,12819292332),(2122,6678405983748827086872),(2123,11363649248705133297709),(2124,3136189716049103593478),(2127,1040432131384615062),(2128,1860043277261791314),(2129,1324114369768120326),(2130,1040435979809603753),(2132,1878056575655624724),(2133,104465886945415),(2137,9445746381770804527273),(2139,46246947236024010383204373),(2140,1035951066040688711),(2142,15089819494548301324294),(2148,11363685274753373192237),(2150,1153045214564835488),(2151,1139534415682724000),(2152,67102135280663800793243798),(2158,1315106070867517444),(2161,100617260753062),(2163,136351724003460),(2167,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721090 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cb273dc10f1f81 0x4546ae4b2d8216 0x17cc063842c9abb 0x327a031c0631d46) (w 0x338c60345f3801a 0x94c798881e993f 0x3ac60f18eb09d47 0x2da766cdad1685)) (q (w 0xe4447a4f29812a 0x2ff2798c7d30726 0xbae17582f70746 0xbde730854b12d1) (w 0x2d925fec44b1a99 0x1b6c3878e4705ae 0x397c0318db28db7 0x1b6a5b2c5070a96))) (q (q (w 0x54475b4e478e2e 0x3ade7b985209cc3 0x3da601984b30899 0x245a3a1c0e90e85) (w 0xa9c16549178b4a 0x331c5be42a786d6 0x21ea165c22f04a6 0x13247fc487b8c36)) (q (w 0xba46cd8ad5091e 0x34435e8d9f198f 0x352c5a44fc197ce 0x287c29a843d0a02) (w 0x2bdc4328dd90c16 0x169445588ad10ae 0x1904326845b0be2 0x2d2421e8f748c17)))) (q (q (q (w 0x14d46ec80450a02 0x190457d8a1f1c56 0x215c2d2845b0c16 0x21944008af71156) (w 0x3864305c5f1115a 0x22b443288dd0c36 0x386603a8d969a97 0x14d429786ad20b9)) (q (w 0x36ea7bacb31147e 0x12da6ddcbaf099a 0x3d0a041c4470106 0xb5c1af4fd98d5a) (w 0xcea16bc25918f2 0x28a263cc31306d6 0x3360668c79019e 0xddc58380c71451))) (q (q (w 0x17d406686c106e2 0x41464440c78626 0x8dc30a82b3067e 0xc4c2fa82590526) (w 0xc4c62140cd818e 0xacc19f40cd819a 0xb5a067c2370c2a 0x33406782930292)) (q (w 0x31e18985f5018e 0x33611c8c89195d 0x17d411b8c89019d 0xc4c7a240cf8626) (w 0xb5c568881885af 0xc4c2fa80cd018e 0x180423d800e819b 0xd7c1bb86c10a12))))) (q (q (q (q (w 0xc4c31a8baf00b2 0x17d46ba8e2d0526 0x10aa16bc681019a 0x206223dc6170ea6) (w 0x96c23d82391e3a 0x17d406382d70c76 0x8e423d42d7819a 0x18e431b825b085a)) (q (w 0xb5c06680c70bea 0x11ec1189018819b 0x408a16bc5f5018e 0x1a04005447b88d6) (w 0x185a583c42b0892 0xa4c5ac8b072032 0x3c7431b8259019e 0xb5c06383130c76))) (q (q (w 0x9662fa80cd08f6 0x2c5ac8d750525 0x10b411c86170892 0xb5c0638313019e) (w 0x96423385f508f6 0x3c447140c7819a 0x180430940cd91c2 0x8e67d089d2819f)) (q (w 0x3a3a12cc31915d1 0x3947ac42d7820a 0x18e41278bdc960f 0x8c46448e7511be) (w 0x4f46d748df8bea 0x17a627a85e89887 0x3c7a63cc2071ce1 0x36be79385db0af2)))) (q (q (q (w 0xd32738c58915bd 0x1bba73ac34b2146 0x3a3e1c984050536 0xb1e51682c71559) (w 0x39be0fb855b1cdd 0x13ec0958511069d 0x2f663928bd88a23 0x3572775c5bd1dd5)) (q (w 0x44416b4d5d822e 0x3c7608c8fca85af 0x2cb278fc50d20a1 0x1cc41db4b2d8aae) (w 0x245608a8914876f 0x2dea0d7c467035d 0x191c5cb4b7b854e 0x2c5e33a8b16972f))) (q (q (w 0xbe2191c1ed0645 0x12c47c342f98e76 0x30ce22a8c328963 0x25ca175c20505d5) (w 0xa1c56a41818302 0x2b5606d8bea92e7 0x30da47ac4a311e9 0x23740034beb824e)) (q (w 0x109e213852a800f 0x1f021b9c0ed06e5 0x38b41188f5717ee 0x19147b1452b8bea) (w 0x1c8c37087d88f83 0x2fde2db906e8fb3 0x37aa61bc3f119a9 0x409c2464cd58726)))))) (q (q (q (q (q (w 0x4940958b730622 0x192c1418def0252 0xa0e5b9848d0c8a 0x1ad45e182c90c71) (w 0x41d4118874e8623 0x16a437e474f8bea 0x9da5e1c883091a 0x237c30a802f0d26)) (q (w 0x17d483a82310e9e 0x40a45e1452b8a56 0x237e1438cac8e9f 0x2f0e4ed80f11395) (w 0x5a40b381272179 0x1d3485e89d0995b 0x2746656806500c2 0x32b60468669096d))) (q (q (w 0x36006814d1edd 0xd2a535c39b14d5 0x3a821b1c36506c6 0x3e4480a43658b76) (w 0x179a750c1d707a2 0x14458e45e78b7a 0x15440fb8c8502fa 0x13aa58ec141165e)) (q (w 0x3c3c30b44eb8b7a 0x41241494f0f8896 0x1bda7abc6bd0632 0x38946674f598756) (w 0x13fc2d68c07138a 0x2a3c7b344fd89fa 0x17544db4a8f89f6 0x3d8e0a0817c999f)))) (q (q (q (w 0x31ba7b7c0711dd1 0x19045044c6f84a6 0x1e1442689169f0f 0x333c50c4f918ef6) (w 0x16742d28ffa999f 0x3e8650c8ccf13e6 0x18f450e86731f29 0x29a45d984531e32)) (q (w 0x3e8466789f3147e 0x27cc0848c049f2b 0x19fc66c4fa1999e 0x17243874cd98e3a) (w 0x3ec6024fcb8dc2 0x5d27f3cccf13e6 0x3f9e4788fe7026e 0x48426d84f71525))) (q (q (w 0x27fc0ba80bb0c82 0x5411980350062 0x1694508819b137e 0x9dc66789f31822) (w 0x253c47880750602 0x3a4c5d540319432 0x94412a89851412 0x8fc7f38031109e)) (q (w 0x253c27d80751c32 0x169439b899d11e2 0x333c4f98a191822 0x11cc844874e8063) (w 0x160c6238a1f08aa 0x21045518a3f14d2 0x13ec27285db1086 0x2844212812f0b4a))))) (q (q (q (q (w 0xd666789f3137e 0x3e345048a890bb5 0x27cc27d8529172a 0x261409f894f199e) (w 0x169401888cd006a 0x1cdc608819b133a 0x23c466789f31422 0x2862018ca19129e)) (q (w 0x244a018c0310d8a 0x333c4f9858703d6 0xaaa018c8f10062 0x1d417e82770e6e) (w 0x77c0ee899d119a 0x28644a788f10062 0x109201acccf13e6 0x213c4c284c10242))) (q (q (w 0x253c7fa825504a6 0x27cc0f388cd11e2 0xd44898031199e 0x10d45d589848337) (w 0x8cc11687d11f26 0x190450f89ff105e 0x13ec2d2819b1412 0x28444a7805511e2)) (q (w 0x66e11f8ccf13e6 0x174a0eecf8713fd 0x386418082770336 0x23c40f388cd00ea) (w 0x333c4f98a19129e 0x1cdc63b40318062 0x253c4788031133a 0xc601a89131432)))) (q (q (q (w 0x56450c8ccf0435 0x5642af40318062 0x66e3a28a18806b 0x19044208f951411) (w 0x27fc0f385db04ce 0x320c4668f8d067a 0x2d1403a80fd062e 0x12473283d111e2)) (q (w 0x16940cd899d1422 0x253c65c8c17143a 0x333c4f98a190062 0x5bc0b88a728437) (w 0x86c4c286c90abe 0xc465c85130a52 0x244a10dcccf1432 0xd6c12885871bf6))) (q (q (w 0xc4c4a78ccf13e6 0xaae50c80311972 0x161c48981131dd1 0x333c4f98cb90556) (w 0x3ba2155ca190062 0x32e41558a731346 0xaae4a78a190062 0x26147328fa111e1)) (q (w 0x32e460b8a1d0556 0x333c4f98a190062 0x7720cdc19b133a 0x77665d8f150462) (w 0x66c0ee8d4f1809 0xc465c80490436 0x333c4f98a19129e 0x1d044ea40319422))))))) (q (q (q (q (q (q (w 0x31ea0cdca190062 0x34ea0eeccd10d7e 0x333c4f9421b8e4a 0x66c57a89e48557) (w 0x13060f98c428337 0xc44f28c3d1431 0x139a0cdc19b13aa 0x19c2544c57d0b1e)) (q (w 0xb1a15ac2b5096a 0xbdc4ad42c78b4a 0x169436544b58b0a 0xe141868e989527) (w 0x28ee0958a3a968b 0x290c51f880d0695 0x310e2238526901b 0x1eaa2f6c1f10bd9))) (q (q (w 0x12d465c4c47a03e 0x148225acc5912be 0x1f4a031c50700c6 0x212448b4c778b12) (w 0x256a63dc7e50fda 0x320e36485590d8e 0x24d4148c2911729 0x85c4b68a9312a6)) (q (w 0x257c46b8cb912ba 0x32ee5f8895518b2 0x32ea667c9d10919 0x11dc52a4cbb896a) (w 0xc0429a843d04de 0x301c45c8af70302 0x162442a84e5115a 0x1c541ed8a2d0af2)))) (q (q (q (w 0x25b41e48c330b4a 0x2e5438e90a50242 0x255c4b286c504a6 0x257465c8c5912be) (w 0x137422a8b6287b7 0x7941ed893494ab 0x255462c895f11ae 0x246a1edc96117e2)) (q (w 0x26c479282dd1082 0x19fc66c859d0792 0x2a4c4b6871d1b42 0x32e44ae83db12a6) (w 0x31644af88d703ca 0x17d425a8bf112aa 0x320c65d86bd0bde 0x28b41e48b7e87b7))) (q (q (w 0x2a4c2d2860b12a6 0x1b1c4ad82f712ba 0x31644af895712ca 0x235c5f889551972) (w 0x25841ed89631906 0x1b1e598887a85ef 0x195c328491b8ffa 0x219c43d465789c2)) (q (w 0x175c5f2487b9056 0x2dcc3a68e2510fa 0x256c43d8f3892b7 0x19045f8895503ca) (w 0x25942c4848d180e 0x31644af857912ae 0x246c6c5487b9972 0x15e4320895710f6))))) (q (q (q (q (w 0x31644af8cb90b12 0x484095901a90f7 0x246c619887a9237 0x320c46b81e512b2) (w 0x2fc44aa8c5912be 0x257243dc3db12c6 0xbdc43d891b896a 0x216469e42f792c2)) (q (w 0x182c6928659201e 0x216632086cf0b4a 0x259432b857917c2 0x31644af8cb912ae) (w 0x19042f88bf112aa 0x12d44ae895912c2 0x403a32bc3db12c6 0x19346928b49173e))) (q (q (w 0x2f8436785a50c16 0x149447c8d5d007a 0x255c4b285790b1a 0x32e45f8895512be) (w 0x1afc1ed89630c82 0x12d42af895d05ee 0x10cc64186c918b2 0x258432b843d086e)) (q (w 0x222c40b88f885ef 0xd6c22582510b1a 0x3cf421a8f572096 0x10d665c8c5912be) (w 0x8cc45c8301170d 0x5245e2888b09ca 0x169421a8121029e 0x254c49a8c5912be)))) (q (q (q (w 0x305c4b686cf0516 0x32e429489590abe 0x320c46b81e50d92 0x2fc44aa8c5912be) (w 0x246c17b83db12c6 0xe141c98c728517 0xf6e0428c0285ef 0x176a21acf69056d)) (q (w 0x41c411443789ba 0x182e0f38df2896b 0x18ba32bce910e19 0x34ca317c2bb057e) (w 0x2d72386c5351f56 0x13c13148238af2 0x1b94824900a90f7 0x49c829488b8bea))) (q (q (w 0xa2e14589689173 0xcea268c4d1113d 0x107244fc31701fa 0x28e39b84190146) (w 0xa2a0eec1dd1359 0x16fc86648d7985e 0x34e069828a91f3 0x357a48dc3b10515)) (q (w 0x17d47164935820a 0xc341ea87a292a7 0x14741a049558dae 0x161c4ea451d9946) (w 0x178e39785e292af 0x41ea4acc1e7080d 0x3a624adc3a305d6 0x79473385a514be)))))) (q (q (q (q (q (w 0x257e095842492bb 0x7b40d28e150745 0x258e10e82b692c3 0x1bfc6f784c51ae1) (w 0x1d6c53488a5145a 0xfa41d149658f76 0x172e2e58cf692d3 0x25b614e81d71859)) (q (w 0x3bda480c9010515 0xbb45cd49ad8626 0x26c66a58a2c85db 0x297e4f2803113a9) (w 0x26d21d8c3b11811 0x3e7452f4b9f8c4e 0x2fc66718dac97c3 0x3b9a5c4c5b71711))) (q (q (w 0x394483d4c038b8a 0x13540e3426184c2 0xc2c7ee4c098396 0x13c026835c985b) (w 0x95c04b82da985f 0x95e0cd88f0812f 0xa3a16dc58516ad 0xacc724428f8b12)) (q (w 0x73a518ca310c2a 0x31644bc4c8380b2 0x32e46108dbe9973 0xc1476c4cbb92ea) (w 0x8c44458e5b0516 0x33c3ad851b043a 0x1a4445886130c2a 0x26144c38f550d02)))) (q (q (q (w 0x32e406886731842 0x32ec2a589770bea 0x305c3a2896f0d92 0x222e07489e08a37) (w 0x1d6c57b85730655 0x15ce7aa88b1115a 0x146e49b851b0d89 0x1b243a0855314bd)) (q (w 0x31be7ab8c6e93c3 0x17d46ba894f0d92 0x17d46ba8c6e9973 0x96c4078c5e98df) (w 0xc6c3068d590792 0x874063828b060a 0xf247b28c0c84b7 0x3d14215814906b2))) (q (q (w 0xe40cf86cf04b6 0x19cc34886130c2a 0x16142fa80d1042e 0x1b14063828b03ca) (w 0x203e2ac88d484b7 0x1614407821911c1 0x1b2465c8c6f04b6 0x203e4f088f084b7)) (q (w 0x96e28d8c2104b5 0x24e44f0cc6f0d91 0x96e28d874504b6 0x37ba62fc54f1285) (w 0x3c44ec4c6f8d56 0x32ee2aa89429973 0x3672668c7bf1bdd 0x96e28d89e104b6))))) (q (q (q (q (w 0x1af444b853b0521 0x1b24129835706ba 0x146e367889c8523 0x27860b48b990ef9) (w 0xcb25ccc3930f59 0x3c44824c6f98de 0x30cc6034cf79206 0x34ee06d815d1c4a)) (q (w 0x357623385cd0a8d 0x2b426afc3e51f59 0x230c49981531d46 0x4194502877d0802) (w 0x272461e832111ca 0xe3c1298be71ce6 0x3eea499cc21136e 0x24cc5ca829116aa))) (q (q (w 0x250c129825b13d2 0x1d144c8493392f2 0x427a499c9331aeb 0xa2c4a182cb1f76) (w 0x271a165c9791266 0x19fc65049338ada 0x31641654ca1842e 0x37ce2c289748597)) (q (w 0x37ee16588d90e82 0xf343e28ab31b5d 0x2ace1c7848b07a6 0x12347a48c7b1819) (w 0x3a406d874d0e96 0x169443e85891566 0x2d72559c1e50af2 0x29a44248f551aa2)))) (q (q (q (w 0x9e4807889b1146 0x9e62c485791566 0x16144ba8be712ee 0x1b3c0f2897f12e2) (w 0x245c2c488229567 0x226c5348f55058e 0x37ca411c8a31092 0x3f0248bc2cb17ce)) (q (w 0x353c1438df38d06 0x163447d8e15822e 0xa2c36489170abe 0x175430d86f31566) (w 0x24dc12d897b0dd2 0x25bc1658dfb02b2 0x79413c49178e8a 0x2ace2c688fa84f3))) (q (q (w 0x26126fdc0671ad9 0x245e48b8e499842 0x30d642188ab1869 0x394634084670c79) (w 0x32461898c911b3d 0x22ec6cb81491bd1 0x1c542d288411bea 0xb2c5f38b95131e)) (q (w 0x1b1439b89390e42 0x30a41654de9922e 0x1a5c7d2842c9853 0xb2c068889708f6) (w 0x11ee48b8e730d8a 0x2b4458f86971f49 0x1b2477a8b750a76 0x30a4739847b0d7a)))))))) (q (q (q (q (q (q (q (w 0x245c49c87211bd2 0x14ee0ac86c50e6e 0x1c863a085850431 0xb2c4ce853b11b6) (w 0x1b1439b8729122e 0x225e2c282ca8a77 0x11ee60d86bd08f5 0x225c58fcbe7127d)) (q (w 0x2d5456848979282 0x2e540a4814f0522 0x94c23d891704a6 0x11ea44bc897122e) (w 0x225c4f2894f04a6 0x11ee3628729122e 0x37d44668f6f1b2d 0x94c38a8b951082))) (q (q (w 0x11ec294880f0b4a 0xb2c3628729122e 0x225e3628729129e 0x1b3c4a482791289) (w 0xa443f2900484f3 0x14ec48b82cb0e2a 0x9e238ac89708f6 0x96c30d87151276)) (q (w 0xb2c23d88970a76 0xb2c39088d484f3 0x221238ac897122e 0x5240a783ef207a) (w 0x1614148856d0e82 0x14a448b8253172a 0x9e4165847b112e 0x157a13cc2790e2a)))) (q (q (q (w 0x1b2416585d51922 0x1c84165456d922e 0x370238ac917112e 0x1c861898a731952) (w 0x10f423b8ab902c1 0x6042ed8e250d5a 0x212474a85310a6a 0x22b4457878515ee)) (q (w 0x15e46038be31162 0x215c39081211866 0x1624411900f186a 0x234447f8909121a) (w 0x18fc36785a50c36 0x1c542af856d0b1a 0x225c13c828b0d92 0x175412d847b0a52))) (q (q (w 0x96e29d89170596 0x9e6481811319c9 0x10f66068b251459 0x2ca414844778b4a) (w 0x2544129819f04de 0x245c362871d04b6 0x1b1412d8c110b0a 0x410c4f3425b8596)) (q (w 0x382a148c6c5193a 0x3a9c14842cb849e 0x1b142c28c108523 0x19c2148c29113ea) (w 0x41419f447b8566 0x2e74414453b862e 0x12222b6c2dd0602 0x9dc137805f047e))))) (q (q (q (q (w 0x28741c7856d0913 0x7941908307018a 0x23cc09589f5133e 0x12d4034842e8ce3) (w 0x26c72b417782ee 0x167c13f44b58362 0x1c56348861484ff 0x147e283854b0a3d)) (q (w 0x1c861488be713ad 0x1222411c12b0539 0x122618283152102 0x21442b6825504dd) (w 0xcf44c5837f020a 0x19c414584890672 0x27d40cf83ff03ca 0x1564479812b0aaa))) (q (q (w 0x279c14889d70d92 0x31944a8825b0e42 0x400471f42918d8a 0x15b6621800a8913) (w 0x1cb2338c38f1cb9 0x2d12390ccd5187e 0x305c14848298796 0x4bc22e8534912f)) (q (w 0x2ed40108e06922f 0xd0c4b8860d1d32 0x14724c5c38f060e 0x38544684ab98462) (w 0x17e461082570b1a 0x2384364855511ca 0x38ec118871495a3 0x2b444738b298bea)))) (q (q (q (w 0x1b242aa88e50d8a 0xaec7974ad191c2 0x4b43f78e09080a 0x104421288b1008a) (w 0xa4446d83d11d66 0xc1c4788c170e6e 0x2394568828b018a 0x1b1436488e30aaa)) (q (w 0xd0c4b8861b17ce 0x2b4647088eb04b6 0x2d6a5a2c5cf18fd 0x2d561c78ad10e82) (w 0x38643f78959117d 0x1044759823f1162 0xf441c787351392 0x2b443a0825b16aa))) (q (q (w 0x225e44b86c5071e 0x353c1438683198d 0x1ba42c68acf1206 0x27243648f7d0a52) (w 0x225c14588e10eb2 0x225c14586e90a56 0x93c35e8e0a8a57 0x234408b8d4f0676)) (q (w 0x1d04568837f072a 0x14ae44b828b0a56 0x14ac44bc7411f11 0x2b4661089d492b3) (w 0x2632295c52b12b2 0x2d5629589598e8a 0x1d04362873711b5 0x3cba295c52b16aa)))))) (q (q (q (q (q (w 0x202c3f388ab207e 0xc1c1a189711d7e 0xf44367838f09f6 0x17ec6688b7896ab) (w 0xe3c3678b550bfa 0x16ac4558abc8bf7 0x1fd421490351d7e 0x1542fd864310da)) (q (w 0x27b41a189710c36 0xa4436784fb04b6 0xd4424b4055982e 0x25cc6cd8acd099a) (w 0x4243358ec5049e 0xa2c2c9890720e2 0x23944ec899100aa 0x1563a2852b18b2))) (q (q (w 0x3c4066875913b1 0x14ac2898055136e 0x1542c2852a80ab 0x1e022800680ab) (w 0x1d6c7698bab065e 0x11618383d10fa2 0x154214cc2114bd 0x3f3202ac52b0a26)) (q (w 0x1f2c76944cd91da 0x150c2ce81210e06 0x3c8229fc3d10a7e 0x19941278e5119d6) (w 0x1543948ee319c2 0x16142c388f111a2 0x3a9c02a452b8a56 0xd22295c52b11ca)))) (q (q (q (w 0x1e183834b000e 0x15602a8c3d0a55 0x250a1a4c1f9039d 0x32e44e4452b80aa) (w 0x17ee02a88d48a87 0x1da2150c2a11ef5 0x13145cb8b5d0ade 0x17ec3ac852a8adf)) (q (w 0x17f62c2893e8a57 0x1c02335c5090a41 0x18cc765470183e6 0x1da619d828a8c67) (w 0xf443faccd90521 0x17f2436c25b0792 0x17ec29580550e82 0x17ee2ac8be08a57))) (q (q (w 0x386c2958055129d 0x250c2a985fa9287 0x15446a852b00aa 0x14ae005842e80ab) (w 0x3d022fdd063129d 0xb4e682811905a6 0x1024a1c6731d41 0x20a461985791fd2)) (q (w 0x252449c894f116e 0x106095834312e2 0x24e25aac46b0c79 0x1d8404945fb8bf6) (w 0x18ce2fa86328127 0x2d6e4c680f1131d 0x36aa5cacc5f0d91 0x8fc35d8b9d9e96))))) (q (q (q (q (w 0x5b25f0c63d0c6e 0x2af480a84c50b1e 0xd0c4b888b10afa 0x35c2004c1b8d9e) (w 0x249c35e88c30676 0x2b9451588891f66 0xb741bf8395120e 0x1fbc3c2840b080e)) (q (w 0xf444f685291836 0x22241178b869457 0x230c6768301124e 0x28ac0eb81e1120e) (w 0x96c5ca8c170522 0x1b242a7828b00aa 0x27244c88c21136e 0x152493c6c90a9e))) (q (q (w 0x316449386c9006a 0xf446508290806b 0xd2493c25b0792 0x3b7a515c6c91976) (w 0x41d4118900b06da 0xdb62fa89531572 0x12342038a3b1f91 0x2f74483859503ae)) (q (w 0xa2c1a1897106fe 0x16ac1e8812b13da 0x1544c886cb0b52 0x15542a589d904b6) (w 0x250a55cc6c9006a 0x22244838fc7072a 0x2b9c67f8119022e 0x96c4c882cb1572)))) (q (q (q (w 0x305c14886cf00aa 0xa2c36480350aaa 0x75c1ca8d829287 0x2e1e06b8117120e) (w 0x123c264847b0d3d 0x366c174868312e6 0x1af45c3833b1572 0xa441e8836d1286)) (q (w 0xa2c3748a2b182e 0x152c4ec812b1322 0xd42aa825b00aa 0x30844db40358d92) (w 0xd63a280350677 0x24e44a78a930fe9 0x96c3a2828b0c22 0x1540ac85290abe))) (q (q (w 0x11ee01a85d50d92 0x37ca3fac1e51271 0x45c6a7828706da 0x564294855f0c22) (w 0x1b2401a85d500aa 0x11ee23d836d8516 0x253a4a1cc4f0d91 0x11ec4a180350bfa)) (q (w 0x16144c649439842 0x1b244c7899d0a96 0xd4610847b0e8a 0x157c676843088f7) (w 0x3c545668fc100a2 0x93c6cd82cb0d06 0x17543648159050e 0x250c02a828b1842))))))) (q (q (q (q (q (q (w 0x9545aa4973806a 0x2a92515c0d10862 0x5a46de877b0b3a 0x11ac13a805f009a) (w 0x3f844274aa584aa 0x28ac3398697154a 0x44c080855f08a2 0x25cc6a780d7022e)) (q (w 0x1b142ea86c902b2 0x1540f2828b1842 0xa4412d847b07a2 0x11ee01a894319b2) (w 0xa2c3628b290069 0x11ee4a1847b12e7 0x44c0808a2b0abd 0xa2c02a8159022e))) (q (q (w 0x250e01a85d50d92 0x152c4c68c2114cd 0x1d1401a86c9131e 0x33b4515436d86da) (w 0x307c7e0822f0abe 0x3444a186bd194a 0x1754364805502b2 0x25cc1458c21006a)) (q (w 0x157c552816a9287 0x35c08b81130202 0xff46a7831506ee 0x250c33986830d2e) (w 0x5641a1871d0522 0xf243a285d50d92 0x96c14586c508f6 0x15401a836d03ca)))) (q (q (q (w 0x1f3c5d08b0282d7 0x144c0b18cf31a02 0x21f42af877b00ca 0x14a40958f251b2a) (w 0xdb60ac834312e2 0x7941b685cf1281 0x65c2ea86c91272 0x1540b5847b0792)) (q (w 0x167433f825b0e8a 0xd21b6c0351b42 0x157a1bbc0550fea 0x14aa34bc5090a1a) (w 0x152c2fe452b801e 0x5ac36489410feb 0x5ac4a74943806a 0x30c45f049439286))) (q (q (w 0x2dc434084d90b9a 0x184478b855f20aa 0x5644a187291b6e 0xd42ea86c90516) (w 0xddc12d80550792 0xdde3a2847b02d6 0x36d42af8611129d 0xdb414883770a52)) (q (w 0x96c23d83c902d6 0x1b24145805502b2 0x30120b5c0350baa 0x2d5c7bf436d8b0a) (w 0x11ee2c6890486ef 0x16344ce494393ca 0x176c23c8fe511fa 0x16943bd884102ce))))) (q (q (q (q (w 0x152c4a1812b1532 0x3084148836d06ee 0x30e4364825b182e 0xd402a874502d6) (w 0x1fbc7f940358d8a 0xdb616f87a682d7 0x2e341c58d0d1c19 0xf445a784070702)) (q (w 0x3aa21bbc30703ca 0x250e0328ba51832 0x39d427f90a90f91 0x25c43ce8ce317aa) (w 0x3f6455749738686 0x2a9633c8edc9457 0x301c3d38aaf89ba 0x1e0c0b24ab99b5a))) (q (q (w 0x3b4c0308acd8f9e 0xd0c4b88ce312e6 0x36824b9c0ed060e 0x250a594c2911b62) (w 0xe045da494381d2 0x48c0748f8496ab 0x25c41e88e99176a 0x2eaa5b8c3070686)) (q (w 0x1f9c1bb4b879c1a 0x75c06f437794d2 0x2f862c289c6972b 0x3b4a383c7070521) (w 0x255a602c6cf1e9e 0xa4260dcc210b1a 0x26340eb80df1bfe 0x273c4e3854f18c2)))) (q (q (q (w 0x306c4db85931392 0x15412d80351842 0x3d745ca89909837 0x321c4f686c30522) (w 0x26dc01a805504b6 0x152c4ec4b959842 0x2e5660d8b950aaa 0x2e54610858d13c9)) (q (w 0x397a5cacc1b17ce 0x2ae260dc5070a96 0x15dc2c183810716 0x25c41e889731f16) (w 0xc1c0f289430686 0x34e4608870a92e7 0x25cc14880d10d6a 0xd46108a1113fe))) (q (q (w 0x19fc30d825b00aa 0x186c4ce89730522 0xd402a8a1104b6 0xbb2068cc2113fe) (w 0x344176c1ef0e6e 0x3465f38c2113aa 0x1eec5858a4306ed 0x9c431a854686ef)) (q (w 0x408434986970b8e 0x3b2c3198615089a 0x253c1bb8ad7043a 0xf445248121024e) (w 0x186c10b86810522 0x28442ea825b02b2 0x1b2401a8c2113aa 0x1540f28e3b0bea)))))) (q (q (q (q (q (w 0x2f9c0688745133a 0x1614068cc211226 0x9c45f3898c84e3 0x127429f86d886ef) (w 0x19cc64c842d0922 0x180428f453f8a0e 0x6bc29f80130ae2 0x96c2a58507149e)) (q (w 0x6be73585f5006a 0xa4c1e8831d0e0d 0x185410e822d1556 0xc1c41e850f0d22) (w 0xb2c735825b006a 0x8cc38a42cb8bea 0x249c28d8290863b 0x185432a831d042e))) (q (q (w 0xd41c781e50466 0xc7602a8e3b0bea 0x6bc18e82cb0d89 0xe3c02a81e504e2) (w 0x38ec068803506ee 0x6be5ca8271163e 0xb2e0b380db1c49 0xd3a18ec6cf1651)) (q (w 0x301c3a68ce3066a 0x18142bc8dd7091a 0x25c418e889d0b12 0x18344a189cf0686) (w 0x7941c78bb501b6 0x1f94521825b060e 0x21243f4877f1002 0xd402a8c0d0fda)))) (q (q (q (w 0x180c18e889c8a37 0x96c183860d0a36 0xd41c7805503ca 0x2d1218ec9cb10da) (w 0x2eec148451b9836 0x36ca28fc25b07a2 0xc7428f8bb501ae 0xddc0f2838f035e)) (q (w 0x15412d830704e2 0x34601a8b9501a2 0x3420d7c54b1eb9 0x2f9c4e440d18e8a) (w 0x403c2b7901484e3 0xc7655e858f207e 0x35c55d88a71cb9 0x306c03185210b3a))) (q (q (w 0xe3c12d854b0a0e 0xc72031c6cf006a 0x1d6c3f388ab114a 0x272451e8a050f76) (w 0xa4436783d100c6 0xc1c1a189710c36 0x27a44f6805504b6 0x26dc01a8991071e)) (q (w 0x8fc78c40639842 0x249c73b8b930a6e 0x1b0c10b871d0d6a 0x15412d8a050f92) (w 0x26dc01a838f13d2 0x152c28d431d9842 0x2644031831d1392 0x85a031c7451d4e))))) (q (q (q (q (w 0x3a3a10bc0630bea 0x1d6c4b287e7114a 0x28f42c7857d1616 0x1b3c1c7834312e2) (w 0xa44138831d87a2 0x96c4f68991042e 0xd461089b700aa 0x3a9c03185f90e8a)) (q (w 0x2c94606406381a2 0x34636783d1202a 0x3a64161812716e1 0xe3c068841107a2) (w 0x263a068c30703ca 0x305c14880d105da 0x279412d80350c36 0x27645ca89051842))) (q (q (w 0x18e031805518b2 0x34637787bf1cb9 0x383210bce2502cd 0x1dec521834d0582) (w 0x1406d8a4702c6 0x31d45354005860e 0xe6c068427181ca 0x10943a340d181ca)) (q (w 0xd44db8c170522 0x154031812b1842 0x2e8c73a42c184b6 0x4ac03280610302) (w 0x19cc25c891e86ef 0x3d543a78411847e 0xf422e88af1792 0x1e9c0c08bd51742)))) (q (q (q (w 0xd0c4b8861b0f5a 0xf5c1ea812b0a52 0x36c2d285891b6a 0x4324377451b81d2) (w 0xddc0b2451f8732 0x1694095861b0a36 0x1d5c3cd87a70ef6 0x2a6444d87bb0a3e)) (q (w 0xf541eb83070d9e 0x1d1454989971b6a 0x18c02a825b006a 0x208423a43778582) (w 0x20243598785104e 0x273c07684fb1016 0x19244f6873517ea 0xd412d812b060e))) (q (q (w 0x37ba23ac05500c6 0xafc5258b5d0956 0x30143e485a90b56 0xe3c6e18ed50d96) (w 0x4ac1a189711322 0x186c62c87450d9e 0x11d402a825b006a 0xb0414886cf06ee)) (q (w 0x248201acc1700c6 0xf4474d4055820a 0xc1c1e88bb480c7 0x1fc130835684b7) (w 0x53c71a908b183a 0xd45be8a73183e 0x64a130c1ed0626 0xa2a0c9c50d0b8e))))))))) (q (q (q (q (q (q (q (q (w 0xdc43734291875e 0xdde3e88b928583 0xebe22082211e85 0x39a2220c1411d05) (w 0xa2a23ac2050606 0x147c56f451ba08a 0x15be4e0828a8a7f 0xd3a291c6b70a45)) (q (w 0x91462345718486 0x369420c46058486 0xecc0474633883a 0x124c0f78c6317be) (w 0x2e40148078811f 0x2c4028886880f3 0x2c626880851796 0x18d6268886900f1))) (q (q (w 0x192667d8c5d1031 0x16405c891d039d 0x1a32349c09500a2 0x35345fe844717be) (w 0x1032346c1ed00fe 0x1a5e6d782e3070a 0xb740f686930c69 0x3cc4203840d0792)) (q (w 0x24e40f281590d2e 0x23dc2c280350e8a 0x1ed427288b70b1a 0x162449d84dd0fa6) (w 0x3dd231ac5791292 0x3934145469388b6 0x1b0e08b828a8d2f 0x24e437485fb071e)))) (q (q (q (w 0xf7e2dc83de8bf7 0x33222f1c4ef0bc5 0x11144a246d98b9e 0x253c3fa86c88dcf) (w 0xa2c08b8c548e0f 0x17c78687bc822f 0x4ac7088951146e 0x7941458035128e)) (q (w 0x1c5647b87451272 0x21c38a8261126d 0x136c22d8df5116e 0x251c2c685db11ee) (w 0x56408b828b006a 0x25043a2893903ca 0x4ac53989368e2b 0x3a5438647478242))) (q (q (w 0x21344208785147e 0x1d1c2bc89490e2a 0x251c14584a1022e 0x1d1449c81e5006a) (w 0x305c5f6470d9282 0x1c36383894f0e1a 0x1c36386874111a9 0x11145f286411289)) (q (w 0x13e471285250bae 0x30cc7b38535180e 0x116c25089491276 0x11147bc47159e72) (w 0x1df41108b0b128a 0x38940748ba514fa 0x24ec2468c0716e6 0x8861c784a11292))))) (q (q (q (q (w 0x109c29286410dcd 0x88451084dd09f2 0x1d1449c81e50e2a 0x109e01a89471e72) (w 0x301c5b98e251749 0x168c21b46e7891a 0x301c37382168e2b 0x228c3c288490e2a)) (q (w 0x24ec79c8427114a 0x7942bc84a11292 0xd44a387451272 0x58c69d8166842f) (w 0x109c0928220884f 0x1e1452588410e2a 0x85c4178827147e 0x12844a4893b0af2))) (q (q (w 0x85e3a2893903ca 0x2ca110c93b1c49 0x2a445b808703da 0x8847da85db09b6) (w 0x49425089491276 0x2884141442780be 0xccc2bc86b10032 0x28fc5858a4b065a)) (q (w 0xa0e1c787e50fce 0xcb454183090f4d 0x109c110884d0eb6 0xa0c606840d057a) (w 0x163447b8035128e 0x1d1449c838f03ca 0x49449d89490942 0xc2415e80ac8443)))) (q (q (q (w 0x15e4606840d0d62 0x28fc3f6832d1b4e 0x1df43bd87831616 0x5a2056c1e5071e) (w 0x206405681630442 0x85c06b81150206 0x24ec0f2858d11ee 0x128401a89471292)) (q (w 0x206210bc7451272 0x42c2b68c99160a 0x124c247858d11ee 0x88610b88d50ab2) (w 0x168c363442780be 0x13942418b610ffa 0x22dc2bc864110b2 0x1114034845b128a))) (q (q (w 0x326429388190866 0x88447b810b0ada 0x252449d84270b1a 0x128424787451272) (w 0x156401a89470926 0x1a64a0821711aa 0x148464c8e0102ed 0x23dc45b810b0ada)) (q (w 0x1a40e981df03ce 0x1c3410b88d50ab2 0x123c3a28939129e 0x17f438389410926) (w 0x4241454069929e 0x85e2c2894e8213 0x85c49f810b18a9 0x28a41454217929e)))))) (q (q (q (q (q (w 0x24fc6098c548443 0x68c0e744278b0a 0x125449b41a383a2 0x27c0d183c907f2) (w 0x23dc08a81031032 0x45c2e881e50b1a 0x250449c842720aa 0x1d142c2893f0bf6)) (q (w 0x109e2c480ac813f 0x251c4a4893b022e 0x24fc4a08939006a 0x124e3a280d70b0a) (w 0x125614d8cd11b4d 0x1d2c23080190ae5 0x12547a48adf051e 0x15e42c48283081a))) (q (q (w 0x45c23b83cd07a6 0x49404f89510d9e 0x58c0b481210252 0x161449f85fb0926) (w 0x251c4a4893b1282 0x24e40f280d7006a 0x85c46a87070e8a 0x30da04fc069129e)) (q (w 0x45e38e8313183e 0x38d446a86cb126d 0x16744a089511c02 0xa3e18b828a842f) (w 0x156471381dd02fd 0x24e40e981e511aa 0x1720eec28b0e8a 0x192431a81bf0382)))) (q (q (q (w 0x97c5ee8de10356 0x7b41308aeb126e 0x1d1449c8035128e 0x163447b88d50b3a) (w 0x1fbc3e8884109b6 0x30c44178a3f0182 0x28d4603805f1c4a 0x16245e28a370a6a)) (q (w 0x1d1c2bc845b1866 0xa2c0ee874111aa 0xd44a389491276 0x34ec51b405d8b3a) (w 0x2b40b440c1991e 0x110c24040ad83ca 0x6fe42286411002 0x123426e871514aa))) (q (q (w 0x3a439f874d0fe6 0x304092887d015a 0x116c0f285790b12 0x2d244a8425f871e) (w 0x211c26385c9147e 0x1c5404890551082 0x301c15e84b909ba 0x3894606840d0ec6)) (q (w 0x1940ae828300ce 0x1624060812504be 0x116c0f2857910fa 0x252449d855911aa) (w 0x144c2ce8035128e 0x2463a28939071e 0x2b414184950819 0x2b7c2468b7301d2))))) (q (q (q (q (w 0xf341e985790b12 0x17444a886cf08ee 0xd44a389491276 0x24e40f284b9071e) (w 0x34cc06042838e8a 0x323c06d80e90b12 0x24ec0f282830af2 0x167401a89471292)) (q (w 0xa0e3a28939071e 0x89c36985f11859 0xc2c195829715be 0x12343b8879901ee) (w 0x2de47078936852f 0xa5c00a80211032 0xd44a389491276 0x23543a28939071e))) (q (q (w 0x369c756832c852f 0x103415e8297062f 0x209c3f7875b080e 0x14c42c68589105e) (w 0xe3c4a4893b0af2 0xc5a14bc7451272 0xaf6203840d057a 0x24ec15e90a10f75)) (q (w 0x24e401a89471292 0x13e42ce89410e8a 0x42843f243178a42 0x148427c8035128e) (w 0xe3c2bc8941062e 0x16242ce87451272 0x262c2e88264862f 0x5440c8e0f126e)))) (q (q (q (w 0x301c2c6877101ee 0xc5c05f8589091a 0x252449d82970af2 0x1d1449c85130b3a) (w 0xa0c46a84b90d7e 0x250429084f90a16 0x4c410b8176817f 0x79c47b88b70ba2)) (q (w 0x235405f81d303be 0x415426a84cb0506 0x149c29085090a16 0x24e44a7805d0122) (w 0x250404f80690e8a 0x1764a785fd0e0e 0xf241fc898b126d 0x301c38e86850e22))) (q (q (w 0x24ec60990550972 0x15e43a289391292 0x23dc2c2893f0b12 0x2f6c5a840918b1a) (w 0x287c358851e817f 0x1f9c51f8b0b1496 0xa471a41318fca 0x7b404d84ed0646)) (q (w 0x103416e82e1116e 0x1f4c7a482950262 0x15e44a4893b0972 0x1b3c2c688f70b12) (w 0x251c3a28939017e 0x4845e74131806a 0x235412f80c11862 0x4154335818b0ab2))))))) (q (q (q (q (q (q (w 0x2fc1e482650262 0x24ec048895117da 0x15e43a289391292 0x24fc2c688f70b12) (w 0xd44a3845b0b0a 0x98461840919282 0x2fb43658a37126e 0x116c3a2893912a2)) (q (w 0x23544a08035128e 0x1a142768dc68183 0x45c49b41318e3a 0x253c45b87210082) (w 0x17404f87451272 0x4c4020c7071282 0x1d1c0608c1320aa 0x244145874111aa))) (q (q (w 0x1c1c4a0805d00d2 0x163447b8589013e 0x2464a78585127e 0xae45388c510081) (w 0x1d1c0608c3315be 0xe14145874111aa 0x2441bf838f0726 0x1d1449c89491276)) (q (w 0x15e404f87071282 0x24fc2c688f70b12 0x12d2020c94f0b0a 0x192482a8e7b0066) (w 0x3f0c293866b1032 0x2354190855906a2 0x79c0f281dd116e 0x24fc47b804103a6)))) (q (q (q (w 0x1d1449c85850b1a 0x253c04f805d00d2 0x17640e828a8083 0x1a62ab810f1885) (w 0xed2048c3f91f95 0x3946d3409f8e62 0x37341d540c183ae 0x2fdc7858b0d010e)) (q (w 0x7ec27a872f189a 0x4c61dc828a822f 0xa2a0bbc2350515 0xce414541dd8452) (w 0x8a619e828a842f 0xa2a11aca270515 0xeb4145425f8742 0x446088828a84c3))) (q (q (w 0xa2a132c33f0515 0xc8408d42838682 0x47e190811e8237 0xa2a089c1130515) (w 0x3f414541018202 0x416082828a81fb 0xa2a086c10d0515 0x8bc14541198232)) (q (w 0xa5e189828a845f 0xa2a189c3210781 0xe9c1454315862a 0xce61d4828a862f) (w 0xa2a118c2310515 0xc841e14237846e 0xcfe1de828a867b 0xa2a1a0c3bb0515))))) (q (q (q (q (w 0x29cc14543a197de 0xea65ee828a874f 0xa2a1d6cb7d0515 0x325c14543b599b6) (w 0xeee60f828a8773 0xa2a1dec53d0515 0x32cc14543c196de 0x1186657828a8787)) (q (w 0xa2a23bcca30515 0xc841e34493994a 0x1256676828a878f 0xa2a25acd770515) (w 0x322c14544c79a2e 0x13566a1828a8997 0xa2a298cd9f0515 0x31f4145453d9b82))) (q (q (w 0x17ee6dc828a8ba3 0xa2a2fecbff0515 0x3954145463594f6 0x1b1e77b828a8c93) (w 0xa2a373cf230515 0x2bd414547079e06 0x1c867b0828a8e1b 0xa2a105c20b0515)) (q (w 0x3884145473f9eda 0x1d3e7de828a8e8f 0xa2a3b1cedb0515 0xc84832479b996a) (w 0x1efe570828a8f7b 0xa2a26bc4d70515 0x29c414547f5a12a 0x5ee0bd828a9017)))) (q (q (q (w 0xa2a40ccae50515 0x2bb4145481da08e 0x20ee41d828a90b3 0xa2a2d7c5af0515) (w 0x64414546118c22 0x1bc619086f08323 0xa2a436c321171d 0x3c7414547058e0a)) (q (w 0xbe617c828a9147 0x3512062c3210189 0x330c14548a78642 0x1f8e3f1828a916f) (w 0xa2a0d8c3210361 0x324c14548d595ce 0x1f0619087c091ef 0xa2a48ece2d0515))) (q (q (w 0xc842f942d785ae 0x17ce799828a8643 0xa2a063c0c70515 0x3584145419b8336) (w 0x24864d1828a923f 0xa2a493c9ad0515 0xec4145425784ae 0x28e051828a8763)) (q (w 0xa2a28ec51d0515 0x24d4145453b8a76 0x9e613c828a926b 0xa2a44fc89f0515) (w 0xb4c145493792a6 0x24e6681828a85a7 0x308a02ac0550515 0x6c00c85190d62)))))) (q (q (q (q (q (w 0x274c01a89cc8037 0x24ee2db8d788517 0x28b40b6c4c502d9 0x214a37fc6cf0dfe) (w 0x2c1a49fc14f0292 0x12b430c494180ce 0xd324a2c6610d4a 0x3c44ee4947959a)) (q (w 0xc5436049498516 0xc5c13246e38dc6 0x141c42d494f862a 0x124c30b485b8a92) (w 0x254e2ab89aa92a3 0x31e24b2c3851731 0x36452c45b58b6a 0x2c2c5258c6e92e7))) (q (q (w 0x223e0f8888e9317 0x28fc7848cd30a69 0x171438549a394d2 0x3c9c603470b8dc2) (w 0x56e074815b17aa 0xd62018c0f10061 0x344a4d5c2930632 0x26b614488cb19de)) (q (w 0x124203cc4f500f1 0x38324e0c10701f6 0x1d6c5268e090716 0x3b4c1b18cfc9443) (w 0xf443f787d1080e 0x3a643558ea086c7 0x12ac32d4a2787a2 0x36a46d74a299bde)))) (q (q (q (w 0x293e6a88ade949b 0x1cc43198c7118ad 0x29663ac89e28c67 0x3df2538c8671fb5) (w 0x27640ac86c90b0a 0x278a52cc9e314b2 0x29644f28a739842 0x279661089e494b3)) (q (w 0x29ee62282a70d39 0x2c62538ca710f99 0x4240bf4a83851e 0x243e4e2890e9533) (w 0x39120fec1fd05f1 0x8dc30c405980b2 0x422c1ae42378cc6 0x68400f833285f3))) (q (q (w 0x2ac200fc78f1616 0x6865348a3f0b4a 0x1d323c7c7231cf1 0x5dc13240438086) (w 0x155464341778262 0x25340208d9c938b 0x253627a8e808083 0x1b6a020ce130081)) (q (w 0x100236dc7190b76 0x14345c4471981da 0x3b40034aab8dc2 0x319c78f8470800f) (w 0x2b7255cc54f1563 0x13166b88a57098a 0x2ae2566c5930061 0x96a55cc0350932))))) (q (q (q (q (w 0x5342a34ad7871a 0x9045c94add8a1e 0xf446cc4ae187ae 0x2b9e2c2803095cb) (w 0x20fa172c2e50081 0x38e44f145c18b82 0x2b4e5698040907f 0x2bb64498035206d)) (q (w 0x27e257ac5b31125 0x8bc14149f99ad2 0x208c7458ec0960b 0x1cb445f81171206) (w 0x25c440687e50ef6 0x3c44e7812b0686 0xf4463589d6822f 0x3ee412181170792))) (q (q (w 0x45e078845b064a 0xf241e88c6b13cd 0x2c7e61082389633 0x1bd435b863511dd) (w 0x39fa58fcc21163e 0x25b46c1803d1a62 0x14ec3a780d7137a 0x874012843309aa)) (q (w 0xd2c35786090c0e 0x1adc1a1897119ea 0x24440eb8a0d0dea 0x18474540258e8e) (w 0x59c7608b8d1a36 0x1e0c3f288b11046 0x25c43e78a430fa2 0x75c1e8812b0686)))) (q (q (q (w 0xcd46868e8a89ab 0x29a47608b8d1046 0x217c42a87ef0f0a 0xd3c0eb834312e2) (w 0x4092303c12b07a2 0x943208a070e42 0x24441e884d50c0e 0x28344cd89fd1436)) (q (w 0x1bd436687470256 0x1be4561865513c6 0x8e458f8c2115a6 0x8e2012c72f1842) (w 0x64450d44d59f2e 0x3b041e884d51982 0x1ade3d780cc8c0f 0x289c67c85ab0cf5))) (q (q (w 0x64450d83d1184e 0xdfc66083c10572 0x28fc52181d70256 0x13541e88cf88323) (w 0x342444081910516 0x290c51f877f1046 0x181c3f287e91476 0xdfc1a1897103ae)) (q (w 0x33da0c8c0f10256 0x1ada26ac9111982 0x9419f84d50322 0x64656980f11b0a) (w 0x23b4032859109f9 0x2cc45e6882102d2 0x217c42a885d0f0a 0x39c21c85f10c82)))))))) (q (q (q (q (q (q (q (w 0x4204605826e89ab 0x3e644968655043a 0x271c32085f109aa 0xd43958cc113ba) (w 0x75c4ef834312e2 0xf044f18ad3131e 0x6444ed890511c6 0x96012833f0672)) (q (w 0xb4c265837d085d 0x8e20c8c5570c6a 0x9601281911c06 0x28d20c8cd8f16b5) (w 0x3e3c48842d38256 0x23bc27785ed0256 0x281c6c988131126 0x175439787d710da))) (q (q (w 0x2eb47888e6c86fb 0x16744a644fd8e5e 0x2e8439685351196 0x3b5440687cf0ef6) (w 0x338427e8a1b07a2 0x3e3c22d89110e5e 0x3144778a070256 0xdf6660837d0aae)) (q (w 0x941be8cc113c5 0x45a1becad30322 0x313449d41178e56 0x42040fd894d074a) (w 0x379438c83611182 0x1f243be8de119ea 0x277c1a1897106e6 0x28ac10f85f1075e)))) (q (q (q (w 0x3b432083070872 0x33408b89c71632 0x1cac4a486410eb2 0xdf45e18239006a) (w 0x1040128ad30322 0x33633286a0804b 0x232c08bce970081 0xd8603a8e128323)) (q (w 0x2e4a1becfb30081 0xf5c5218a6912d6 0x1c403589bc874b 0x45434643af8082) (w 0x34942d2859689fb 0x1b3c715900f0cea 0x18d638380408c0f 0x102346cd470bb5))) (q (q (w 0x4124020422d845a 0x207402046b78bea 0x94e12980408e0f 0x9ee2dd827b0081) (w 0x10a390c6411f31 0x5e243847f002e 0xa2a021cdbf12e9 0x186c01a8a190b0a)) (q (w 0xb6c4ab89128e57 0x275c07889e68e8f 0x154410789228e9f 0x1d603a80408f5f) (w 0x17fc3b5856b0fa9 0x2de46f7857d180e 0x2c2c525858f1d7e 0xc1c27d838f0d9e))))) (q (q (q (q (w 0x12022b5c0e101e6 0x108c0f484e3014e 0x16a42968791180e 0x3b4c8358abb1c0e) (w 0x209c4558407080a 0x15ac3f387c90ffe 0x13ec1c780f301c2 0x40ec2c286cf0b26)) (q (w 0x37bc74784a8814f 0x229443a88ed0a32 0x1d6c3d288210fce 0x15f42c787c31616) (w 0x1b3c81d80a71cba 0x3b32053c4fb071e 0x58c2c5806519c6 0x3ce3c1884902d2))) (q (q (w 0x11020f4c0ed0eb9 0x8bc0204441821a 0x9de13b8040845f 0x27c2254cb050081) (w 0x110652c84410aa6 0x43422087af0081 0x1cfc815444194b2 0x102271c551041e)) (q (w 0x104c39f451983ba 0x27c42a98df1113e 0x296422084e31112 0x1b603680408827) (w 0x7d40a2844182fa 0x102296c55309c7 0x8c4020425584aa 0x296429689f08463)))) (q (q (q (w 0x1544220452d8826 0x104c0a2852d041e 0xa3c114441394b2 0xec22b5c0fd0a5b) (w 0x42442c43b18e62 0x1dae2c389d28bff 0x17fc48885d50416 0x26f2105c4130e8a)) (q (w 0x1020a2c13b028a 0x9b4020420b8416 0x93e127804084db 0x2442209c10d0951) (w 0xa4450c84a98b1a 0xbfc75e45ff9236 0x776020828303ba 0x1cec12f82612165))) (q (q (w 0x27c23c8c1dd0082 0xf8405145ff8bfe 0x1e440ee82610bfe 0x135c02041dd83ea) (w 0x1d1c0fa83b089af 0x4440fe89c90212 0xb6c01843b183ba 0x28c1da83e08bff)) (q (w 0x17fa051c73703ea 0xec40ee81110212 0x7f405189f10416 0x7762c9819a8147) (w 0x154c01a813b1705 0xec608589528417 0x1021dacefb0fad 0x1324351427384e6)))))) (q (q (q (q (q (w 0x40c433f8e31198a 0x8476747918e4a 0x19be3378a608f5f 0x1bfa3eac03513b9) (w 0x77c00947d794d2 0x32dc47240139112 0x13c1ad463f8c7e 0x10240ec13f052e)) (q (w 0x232c410c09515fa 0x2074737891103b6 0x6546548b1d08da 0x224a0cac13f052e) (w 0x124424b849d0eb2 0x642236c10d01fa 0x3be42ad891103b6 0x64609f819508da))) (q (q (w 0xe9a0cad08b0441 0x6460c88109027e 0x22d446181db120d 0x1bc01683c31076) (w 0x6440e9810d02ea 0x4241d3406f827e 0x76c08b88c2821b 0x64409f810d120e)) (q (w 0x27242a181dc822f 0x11b65ba804083bb 0x44407e801303ba 0xa5c0868907022e) (w 0x436037813f0322 0x24442a985ff1209 0x2b3c45a80131c46 0x644084811101fa)))) (q (q (q (w 0x4341d381df00de 0xa5c2364013827e 0x3f6591804080df 0x1fc1dc81bb034d) (w 0x22cc0f288c2821b 0x7840f388e4822f 0xe8457480528323 0x4041d480851112)) (q (w 0xf0c84583ef0226 0xa5c11083a706b6 0x14c11d83a0834f 0xea42fe80851a2a) (w 0xf0c84581130fea 0x79411083a706b6 0x65c0e98297034e 0x14e0098191022e))) (q (q (w 0xea40168e3306ad 0x1da4114807f2116 0x1fd444281a78776 0x69a0ddc197052e) (w 0x6ec0f28fbb0226 0x45c029814f0292 0x4c0e982970322 0x92c164807880a7)) (q (w 0xfd41ab8099029e 0x44c0864079852e 0x43462c90e6821b 0x4c0e980790752) (w 0x2484020407980a6 0x53c0a487f5110a 0x24ca086c1970026 0x87439a8bf5104a))))) (q (q (q (q (w 0x44c23083ad118a 0xd4460888d118e 0x232c0a9814f0292 0x48403c810d03c2) (w 0x10203cc053052e 0x404446810d84a2 0x7841d3835b0226 0x1fd20d3c079052e)) (q (w 0x69c1d3835b021a 0x1e40cb8013052e 0x6ee62c8052834f 0x30bc7a380870165) (w 0x2541ed908b0646 0x20644de40b389ea 0xfd484583a9046a 0x69c0dd80b30442))) (q (q (w 0x14e0e9805300f2 0x1e648881d711dd 0x102059c10d06b5 0x14641d041a7a156) (w 0x18fc62c80788377 0x165a009c01300a6 0x2cc431540538946 0x1684655423b8fde)) (q (w 0x25046fa8ac11bba 0x224a128c5f103c6 0x1244427849d1842 0x4429542c9892e) (w 0x9e629e82788773 0x24fa0c9c6e50325 0x64408b43c382a6 0x64632587c0822f)))) (q (q (q (w 0x2c6a230c72311f1 0x4542b6446d8292 0x14f62478dc48a57 0x170223ac4f308e9) (w 0x163c018454383f6 0x15b63938b008ab7 0x295a006c50f0019 0x19dc55345978c8a)) (q (w 0x17f63238b5c8b83 0x25722ffc6451ae1 0x168c52a462b87a2 0x192e4b489608c8b) (w 0x262a393d03b0061 0x3bc00f47c1871e 0x12e0b9804a803f 0x40fa0b9c5851511))) (q (q (w 0x7e44ad481d8d9e 0x209638b8a7a9047 0x6a0e6c1f90399 0x1bac779401b81d6) (w 0x10402485f10e42 0x41b454785f913f2 0x13ec7b3882710ae 0x12621c80310c82)) (q (w 0x102178c2f10081 0xbd402042f385e6 0x8ae115804085eb 0x10217ec2fd0081) (w 0xc0402042ff85fe 0xba617480408603 0x102173c2e70081 0x1c4020407380e6))))))) (q (q (w 0x1ae035804080e3 0x102125c24b0081 0x8cc020424d849a 0x99e13380408467) (w 0x102137c26f0081 0x48c002404184ea 0x9d61188616800b 0x18ea427d08b06b1)) (w 0x2ccc496485984a6 0x436c5f115f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150187975286545047489690795712531),(3,93694924242954495960981525),(5,119860593524869),(6,8486502191234995904659),(7,119860593524871),(8,119860593524883),(9,100609676443681),(11,1012734087889932557149410598930),(13,102770058244427991996243973),(14,693328631907169929454030012421),(15,126032730542822310992363525),(18,1139536065151549495),(19,128450877253388956818538501),(20,7674638256168252850309),(24,8322211925),(26,2040039),(29,59243416400319521383055493),(32,11812520072),(33,1135023666544517174),(34,8782597821146193141130257970266136),(36,463926292795531286),(37,537323407446460821657103761545),(41,262472305868963649550681653276),(42,117108995416116),(44,896320791733747847),(45,140203236565127),(46,103366375022644),(49,38388006751547119590703126),(52,1013427027905290373),(53,9731907719),(54,10268778631),(55,118209782014004),(56,9731907717),(57,10268778629),(58,10268844169),(60,1116978479695929377),(65,8707822583874506072197),(71,8080543185334462185604),(72,140754602909879),(73,1765453937969848326),(75,71938096854073946101915783),(78,102266125279367),(79,16980123821),(80,8301967182757513920662),(81,12953264180),(83,172884213733421723995930073463560170020888),(86,1393940871747516479141375800033539079272562696),(88,69520577224711166858862737),(89,100617260548231),(95,314467903286721401288892317728),(96,96725429056282854917644313),(97,1270064574820999191),(98,1139537709519003701),(99,127008962437172),(100,462801633109047799366691630839095225425926),(102,9445872507300859191472),(103,8707894651365021622478),(104,37783433354930146722947097),(105,106115557081140),(111,314474552821352054828417941533),(120,16979255381),(121,71282427402458384661454701247846359060),(122,7047503000858461921428),(126,104465886994582),(128,86321663205428),(130,117107988783156),(132,86321931657268),(134,12282290311),(136,117108257234996),(137,86321663090740),(139,1008889889078911009),(140,117107988668468),(141,5756068780064155664437),(143,7822104116319625445429),(152,103915459944500),(162,1117010915356762244),(171,124807321936022),(173,32154218092820564943392167222132992806042644660230),(181,15975317252734615683097),(182,274854728797776962301364633666),(185,37782842955551291916959760),(187,6567820099297731452980),(189,58035486799474759088373812),(192,14648255077280829849604),(199,76169411036720840517574803),(200,1711473419906539573),(201,14698602683),(202,100616857894964),(204,1441187619047448597),(205,138548733771828),(206,140200686117036),(207,139649050722388),(208,15237582622516415488022),(209,8191210138977971642510),(211,12752183431),(215,136903627808961),(216,623979814585573784367605579829),(217,9445872500154771898583),(221,103366375350324),(223,58658757074719537222296114013885497348),(226,67405289149334536252956812),(230,67102504287605067844108433),(238,67707742059730021556584477),(244,25691887514817985297719318),(254,15101075508),(261,136903627317395),(262,8301827550826086908040),(266,15089819494550180372486),(267,103366039732276),(268,1121512867729973332),(269,1148544912532709552),(272,104465886789684),(273,1315079681447600149),(274,1315106070263595045),(275,1315106069726666756),(276,97867541938228),(277,11611185285),(278,15369347237),(279,11074052148),(280,15369281588),(281,15369281669),(282,95118292983860),(283,125907236134964),(284,139104865665236),(285,1072180899449401222147835551776),(286,1540300898059345987),(291,886453928013460644046087569414),(292,1324114368627269638),(293,12282355879),(294,11745419399),(295,15503581351),(296,17979801907220895514604059300710803192514627563055896923938833),(297,15503646887),(298,15503515783),(299,138546787024920),(300,860288146155643045),(301,38385793119740276307656724),(302,138003005079700),(303,106115557187636),(304,106115557072948),(306,846774597487591476),(307,11208532105),(308,9445849982156433662112),(309,8458666062551884109357263060762644),(310,96768164659336),(311,11812520100),(312,37780887443024900887068680),(313,11141415048),(314,125909249589300),(315,11812503688),(316,671110017394835484),(317,140203236532439),(319,1540284404982276118),(321,103365100077108),(322,38085074311363111413989420),(325,14227914836),(327,12013690932),(328,106115556941876),(329,12483674284),(331,12282388532),(334,10330469431197724491796),(336,3969679664935341329451999059053977205815590958),(338,88514981232656),(339,12819341489),(340,16980377696),(341,16912449632),(342,20937876489859058136802284616439480328),(346,138554371768461),(350,3568538477255042852988783921808678113652244500),(352,1144052860663316669),(354,1216014784571498502),(355,14093884498192760496175),(356,80273342496892),(357,983009018435173888415909462037),(358,127008962699471),(361,28412966809694823700963348),(362,8191061518541202309268),(363,959348643239198744),(364,1148555359436914863),(365,116558702551137),(370,12953460911),(371,11879702673),(372,1450159),(373,869292045398843532),(374,16711688349),(375,5152286701149666038394332898271368),(376,12953460909),(377,11879686289),(378,1450157),(379,2576175538225075417860921795027005),(380,100616858026134),(382,12953460881),(383,1581233),(384,1450129),(391,123708011634845),(392,9408970011955728621740),(393,7084401006900166230069),(394,12550823988),(395,103916399468596),(398,2576175536713807440354146880233497),(399,311992929939422362203222278210),(400,702645114753835061),(401,8191178622027387027601),(402,31435871731111196889497625),(404,11363464595622852853780),(410,1261029338288168967),(411,136349911621717),(412,139100906020916),(413,16711123040),(414,9298023808194401632309),(415,139100905775156),(416,139100905906228),(420,8191223667918795579534),(424,122056328028307),(425,9445746381771072979101),(432,139098489757833),(433,589390163516779758046256718972248668733462),(434,9408852906269715611783),(435,1139540463466283172),(436,126941712344346214680379418),(438,119687567144357779625836561),(441,8458398706491256149789675197210649),(442,1148557005885464733),(443,1950092727203307558),(444,124258908332187),(445,140203706269883),(446,127008761372807),(451,1000348642941646050462498267156),(456,14905446628856040898589),(459,13134550210371207331845),(462,124830114095222515898785879),(464,103366375276596),(465,106115557081245),(466,15237582629110666403887),(467,100615381483572),(468,103915527053364),(469,139100905914525),(470,100616321007668),(471,136349240926345),(472,123709353599129),(474,1139531116745236544),(475,16980123805),(476,119860929085644),(477,97868145918004),(478,76169411045731338307141684),(480,139100905914420),(481,100615448461398),(483,1135011021691519029),(493,7674624745370176069774),(494,106115691372716),(495,1121520016770654415),(496,12953575596),(497,19647332235236435579535368),(499,140203236270263),(504,140200551833772),(505,17114325164),(510,9372022455321329352886),(512,1261043631469527057),(519,118761551454356),(520,8523359606048798924839),(521,103364361756724),(528,80273342496835),(529,32039855016569794759639046),(530,38386973832963681350492182),(531,382498151756759435198178190410558245904404),(532,136903560691836),(533,108311694327940),(534,109411205955716),(535,116008275722372),(536,124804368744580),(538,71334445664062866655125668),(539,1585320401457242144),(542,314474552489441271389002047513),(543,139103322226833),(544,972865490711134343),(545,11953940565911115702276),(550,116561924366468),(551,125358017388676),(552,125358554259588),(560,140202833731744),(562,12027736550504854511622),(566,945856537599049875),(567,26296424243129542303227924),(568,126457663250566),(570,923344037020311688),(571,124807187562548),(573,963856090553655382),(580,56826646987983072070371289755791048708),(581,314465182133603519358027694100),(582,15053020595190753755202),(584,112709740839044),(585,124805576818740),(586,118208037281844),(587,113809252466820),(589,15089914069593136472110),(590,120406322233476),(591,9408839379524223475862),(594,484582695638971730457588180224453869322289),(596,136349911851105),(599,125909249695949),(600,9371981930071911170222),(602,140204712501300),(608,84122572824711),(610,4259615214474626482376950595803867541219426348),(611,68916630976868549806759988),(613,118761551192116),(614,56498437525999524954790058430921080836),(616,15436669071),(617,8449613206687674122437),(618,7241082702925541322189292259483673),(619,106115557154868),(620,127008023109777),(625,972895729965277319),(627,262472305868950137102397882384),(629,1139534415212552337),(632,42207532655818064223487422742362464392),(635,1022576859608056048777880059908),(638,7933059331675972051077),(642,15052948535398095282194),(648,26297272838396777641328665),(652,11611185204),(653,64383048409769164197863476),(654,8449586183988720205876),(655,114859316620756203868667949),(657,1130522268021588116),(661,8043753310768690602117),(662,90169886793780),(664,959364588843016244),(669,959370085729984564),(670,1040457422635442381),(671,34714098371530974360864533747380914579881737994286),(673,140752589545617),(685,5839167565),(692,14905446628856175190060),(693,90170222338100),(694,140202833617053),(695,103366039478324),(696,11437445230550092996630),(697,2576175537922622588514282166984740),(698,1144014920800567422),(715,4021840609816753848364),(716,140203236565158),(726,108210962388052657274740804),(727,1139500876215558196),(728,19647332212727234408218646),(730,1148541614735728785),(736,38387896246749454301323311),(741,1148554259388358860),(744,1148557006153965620),(745,138555176239228),(750,1117016417277452492),(752,136904499511396),(753,1139534415682797773),(755,1153045214162247840),(756,1153045214564425873),(757,1148541614534819993),(758,1153045214162190493),(761,1031441424602669108),(763,15436906723),(765,140202162446388),(766,33551455035463848864268334),(767,32946918338680239438708780),(768,1031444175731146949),(770,17614360242809067532637432951517421589),(771,2341937568904152678801177276535323497832916156355015352348),(773,1585320401457127441),(774,37781330218939061262123040),(775,139104865788030),(776,139102516387892),(789,314466089639638480372145266710),(791,13208337187766832341039),(793,16980123808),(794,125906363514932),(799,1008892088639037473),(802,3837359664329499344904),(804,1031422181739896884),(805,7121294479103190245517),(806,38388006954236044213231703),(807,15384967400829514850329),(808,32644834507279763107266628),(809,38388006882169101574660118),(811,569517707998579933460045422742),(813,1639370194458083372),(814,1639378441399271468),(821,120411020501140),(823,38387896201690914952224790),(824,11363757335096324431892),(829,1648378493358686254),(830,1648386740299874350),(837,1148544913740849359),(838,34897276695311305196193266727460345541034722557984),(839,1144045712428351662),(841,124832438029156795909070902),(843,1013428127953821748),(845,1153052361860325581),(857,1927607717301207090),(859,15504023725),(865,117108525670452),(867,959364588171894836),(869,38388006882169101775986713),(876,140754602877100),(877,140204712927447),(881,1148542163887808564),(883,959351393092788276),(888,5192923314230155959449807045705781),(889,136901412503606),(894,115465919361883271307444302),(895,63473212974266446591045718230008610878),(896,936832844864520327),(898,140754468323380),(899,125906699345972),(900,999917329071923353),(901,1153061708313092311),(902,118211795427380),(906,1585320400987480096),(908,10330559522983360274449),(909,16980123822),(911,56825896815999337094086789),(912,1603340847884836949),(915,4685864854624353656887),(917,138553968984161),(918,1261043631469543441),(921,1139534415212847257),(927,7969961801733610037300),(928,16711852185),(929,14499438108649850052614),(930,2040001),(931,138552693456993),(932,129659803073003585993244677),(933,1823994134176776196),(934,1842008532686258180),(935,1144053407936053374),(936,15384967400829044949012),(937,1031448573777313925),(938,3910970979345934680080),(939,1769972931565568044),(940,16711950489),(941,3547445),(942,18135842874288826065534996),(943,3318029),(945,1031424930250530868),(946,3481873),(947,3547409),(948,103366039601204),(949,136353669718045),(950,3252501),(952,3350805),(953,2629943),(954,3252503),(955,116561924366473),(956,3350807),(959,3449113),(961,3514649),(962,3547417),(963,3186971),(964,3219739),(965,3318043),(966,3350811),(967,140202833731774),(968,1148544913942167745),(970,3252517),(972,3350821),(973,9335183005420361007156),(974,3252519),(976,3350823),(977,126035017979635242799349786),(978,14352044320389790793794),(979,1783483730447679532),(980,14499618272979467206722),(981,1819512527466643500),(982,1842030525603495980),(983,25388807397082652425232390),(985,143615855595693014157250052100),(987,122105418783589787157012497),(988,14794766178158820032578),(990,8264825944947502260245),(991,9408839381174766108724),(992,15385147566805177770004),(994,51177428023221085793878941840464576518),(995,8302007728900203405472),(997,3137847),(1000,3547447),(1001,14942340130748496445506),(1002,136903559790678),(1003,68623971457932995598547970588594946110),(1004,140203236532443),(1006,3187007),(1008,1148548762098712766),(1009,959370086669557812),(1015,3547457),(1016,3252549),(1018,5608481308422950846488),(1019,3285317),(1024,3449161),(1025,3481929),(1026,1616849446199934984),(1028,1878068121400131634),(1029,1148513574035103796),(1030,15237402456538739040278),(1031,138555176222744),(1032,3318109),(1033,139103322153113),(1034,80273342496875),(1035,117110270566547),(1036,103364630306868),(1038,115464222261430136812830767),(1039,1040432130780610710),(1040,7305734894393895223431),(1041,7121294479102854660232),(1042,1148557009174233277),(1044,4611978784842451255318),(1046,1116984526607818884),(1050,1026900988382969956),(1052,311992929976338370547801489474),(1053,783716505653289012),(1054,954843394345042004),(1055,12618689956779578343446),(1060,3514721),(1061,864771401797632064),(1063,100617260728470),(1064,1143994578694602878),(1065,963850593599782998),(1067,3416421),(1068,127008761233591),(1069,8449622215536330580174),(1072,1616849445528829960),(1073,9445849982155896750237),(1074,3449191),(1075,3481959),(1076,126457864577158),(1077,1400652473018236964),(1078,31435871794170939534786596),(1079,819735405523927094),(1085,1035927981531652233),(1086,423386195876323335),(1087,1035908187637710950),(1090,684627416702812184),(1091,1860053722890649650),(1092,1008886589873487968),(1093,2150158270771006118239077379776518),(1094,657604719426961424),(1095,1153045214564819101),(1096,139101174472878),(1097,136354073264332),(1098,1116993323170717828),(1099,136903492861976),(1100,262469585527588075255755751428),(1102,37783433354935644885319712),(1104,1607853794636169276),(1105,125908376657972),(1107,5756068781163868618805),(1108,6491133728864293958900754025783321),(1115,8301741982433502363700),(1116,1261038133911388167),(1118,9187136147929091252309),(1124,38387453493357689371549721),(1129,139103590686884),(1130,117110606028852),(1131,140200685862964),(1134,548888),(1135,1135012671898640540),(1142,1531279404348096532),(1146,307041169597786376019986890780),(1147,1148524020133584948),(1152,9408969986661927780404),(1159,56494340006366492162824743079242678276),(1162,69218862224589580804358277),(1163,1540282755446136839),(1164,9224227824150620070045),(1165,139101174472756),(1166,125909249400884),(1167,968391031027638324),(1170,116561924366501),(1171,959367336950964276),(1172,140754468438189),(1173,139103322087600),(1174,13134550210374361849892),(1175,1126021967331893405),(1176,136904231075936),(1177,1121513969188003924),(1178,9298118361792853803060),(1179,127008962355252),(1180,972894631594532916),(1182,1148518522240204950),(1184,1261037034668236817),(1185,3726481021159518445573),(1186,1153047412446986404),(1187,16624574865259053319356424),(1189,983009018435182895615164211220),(1190,140752589668497),(1191,842263300809064500),(1192,1031432077814431796),(1194,15385156547615750807578),(1196,136903425425472),(1199,38386973832963681350492185),(1201,8707709976289488240677),(1202,15089999660526313381934),(1203,1153027619761291424),(1204,106115691421853),(1208,1491011),(1209,3468379716619109343251),(1216,1013427027301343385),(1228,1139532766214004893),(1233,124830113842981351662739478),(1235,1153045214564909263),(1237,855784546192687254),(1238,614076596539639133972722679824),(1240,2576175535807150023190463012913176),(1241,1396149423549374502),(1242,103367843486942513972305945),(1243,138555176222816),(1244,9445849982156567838877),(1246,136349240836228),(1248,923324245542609030),(1250,16711950549),(1256,123622995615119366364069913),(1264,348491184375758212094174777731960084267016),(1266,136903559970902),(1271,1387177408666705956),(1277,14093884496543895789647),(1282,15385039467769401614361),(1287,140204712927415),(1289,1013428127954239645),(1291,1540300898462031959),(1295,1540287703718486098),(1296,39553070138614904739403911506344128523107070787590),(1297,139105000063037),(1298,2892057),(1300,940944446718709452740103675948),(1302,1720444885033271358),(1303,1540300897656692758),(1304,69219341880469543971930260),(1305,1720444882952806462),(1306,28412966809682178847457300),(1307,28412966809682178847457288),(1308,108313439240333),(1310,11363577188362450542617),(1311,3383639),(1312,140754602811564),(1313,3383607),(1314,2547993),(1315,18740379584583234373206036),(1316,25691961310803128658108438),(1317,3416445),(1318,4516380041379105864276142906638129327247818784),(1319,34897276695313963834733950632306899248481648869408),(1320,130857387319462),(1321,38387195225417763256680495),(1324,14362550358),(1325,13023973324872827199510),(1326,12655038443398636167190),(1327,138552828133500),(1329,140754603188429),(1330,140202162692249),(1331,1135012665723887680),(1332,3383679),(1333,11363757328498918924313),(1334,11363568183911840456729),(1335,981885336094474395),(1336,11474428817081627369510),(1337,16980295766),(1338,7969682573058013659200),(1339,13208364209916567396422),(1340,9445881522746249633949),(1342,18135842811238431282331656),(1343,136350247157824),(1344,11363937490076401287193),(1345,7859020123015071555636),(1346,972895731307806868),(1347,140204712902813),(1349,3137889),(1350,1724931989905735712),(1352,1153061707843354796),(1353,38388006895679900658098201),(1354,1445708813008764960),(1355,240188780329896536974230421536),(1356,7969714102104837128244),(1357,1035927981732978822),(1358,1477237858892357640),(1359,140200014823574),(1360,140200014921878),(1361,3416405),(1362,314466089897960461844319952928),(1364,1589806406750928928),(1365,1148541614736203933),(1366,1720444885033402462),(1367,38386973864496575793192992),(1368,8486515704233572622542),(1369,819740902477799478),(1370,1720444885033402430),(1371,25388475337673277540737030),(1372,136904298946775),(1374,14093884498192558989367),(1375,1837528577726857282),(1378,38386973832963681350451225),(1379,38387453479834795660148768),(1380,163422896224259102404061036553),(1381,15827698275141298602004),(1382,5839167517),(1384,136903425753172),(1385,16980385985),(1386,3209972179399069605907),(1387,38385793097221177249865748),(1388,945882303675396962261567692846),(1389,140754468774076),(1390,999917328065290387),(1391,262470492037476332793191841836),(1392,11437553313092724973575),(1393,140754468757692),(1394,96718751479049958212427805),(1395,6510272597),(1397,936844940499099784),(1398,119860593524838),(1399,100617260548159),(1400,1008892086827352149),(1401,140200685994137),(1402,9150598493086072553676),(1403,3449175),(1404,1720506464261365885),(1405,1612345298226176038),(1407,125358352932996),(1409,1540282755446136851),(1411,10330415388002196004872),(1412,136349911851093),(1413,3416373),(1414,140754468577468),(1415,45639163538459366680371220),(1416,2793781),(1417,1153061709319962807),(1418,1445730799080120340),(1419,38387232159456451411697686),(1422,123709488218265),(1424,1130520614391619717),(1427,1135023664531251224),(1429,1148544913673683120),(1430,8301994186211859808392),(1431,123709488152729),(1432,3383655),(1434,1720444883154198590),(1435,116010759012502),(1436,1139532766213980314),(1437,1008890439305035872),(1438,15384967400829514850324),(1439,1144000075715813473),(1440,1139506373773656209),(1441,980554900497293909559236362269),(1442,1148544913069760644),(1443,9445872482559699689625),(1445,309517653216830649460676886550),(1446,100616992293017),(1447,11437553318590417354790),(1448,1855518784765788192),(1449,38385793119740276106379296),(1450,19647332230744382502076436),(1451,954848891298914388),(1452,1017933926738911410),(1455,3137879),(1456,31435650401713008196976648),(1457,31435650401713008331194376),(1458,136904097587413),(1459,38387896201690914952200230),(1460,968389378672681031),(1461,1116971876787429401),(1462,140753461944496),(1465,15089828501747556081668),(1467,1855551774141546556),(1468,1387141674270367780),(1469,140751448563901),(1471,57430728741723228793978967),(1472,1121519466880598168),(1474,15053115181229429940290),(1475,421971238626584757636342782444356638179334),(1477,1148555359906676919),(1478,11806488200064608370720),(1480,314473646274736963220564008998),(1483,4095636594410358423596),(1485,140750441808029),(1486,36890438121090861197796418195944579080),(1487,6936898554770341732061924385153049),(1488,3514711),(1490,10330415389651463372805),(1491,1116971878934913049),(1492,120411020501188),(1493,11437553318590417379366),(1494,17114833101),(1495,117661570228358),(1496,9445602257235134111805),(1497,1540282755446382662),(1498,19647332235247982129446932),(1499,9445804942310728138925),(1500,140753461969069),(1502,923334141616988300),(1503,1148556458747240655),(1504,124825649627337670324174870),(1506,29319919505397767626555414),(1507,28412966863738020437475350),(1508,28412966809694825110355993),(1510,3514697),(1512,9445868003702573760684),(1513,96717644530288697423372305),(1514,1787965337157812228),(1515,116561924366471),(1516,17114456257),(1517,15237582618667923464254),(1519,986376289861664908),(1520,963886876879233110),(1521,945824577910268267328631742508),(1523,16711868629),(1524,1261090910939324436),(1525,3800277004653611393031),(1528,21103644608692608973194863281422131204),(1529,1265555480454397960),(1530,140754200305877),(1532,37781330218940160975093792),(1533,257522661737848336671119294472),(1534,1031442526463230085),(1536,1711436585125765173),(1537,1148538315999994006),(1538,38388006954214600514904086),(1539,14610298737421724516418),(1540,932349587209011350),(1542,96718677692073663508422681),(1543,628945781760990156851004973196),(1544,141303955308668),(1545,140202431127709),(1546,1387141674538803220),(1547,2089209),(1548,2531609),(1552,2072825),(1554,1031443076219117701),(1555,15237582613718174720022),(1557,15237582613718174720038),(1558,15385134050510213914643),(1559,104465886683271),(1561,436896997912608790),(1563,1153061707239055532),(1565,1720444882952634419),(1566,16711868569),(1568,1000352270494106844473351045152),(1572,18135916674775919785852948),(1573,1002816059063645395572853194758),(1577,37782510923150869070585881),(1580,2040033),(1581,1126024165952250003),(1582,959370085461631123),(1585,986391683225854100),(1588,1117010917370028164),(1590,9445746381770133455005),(1593,314470321470415540720478142508),(1594,1391626030229389320),(1595,122408351399434524182560834),(1596,1148541614937055377),(1597,11843381705806361255968),(1599,1040453574210543748),(1600,2924825),(1601,8191250689517230866567),(1602,972865490711134341),(1603,16711950552),(1604,1031448573710205077),(1606,10330320810210863775751),(1607,232759023736076107084845989908),(1610,1013431976379195542),(1612,118761551274131),(1613,140204712960188),(1615,2150158270771006118240176891420676),(1619,1153027618216861757),(1621,307041169597786374370585231388),(1622,936861435589664925),(1624,77379960255388397843382447),(1630,8301827554674377588872),(1631,6936718953624775065733),(1634,140203236270257),(1637,26296350433634148407255060),(1638,136349105725449),(1639,46525130010744942251767831228198420505),(1642,11806479192864682352657),(1643,1950094376940470304),(1646,14942159951025246642182),(1647,1117022463114641508),(1648,140754468323485),(1649,14647012062339038109700),(1651,139104060145843),(1652,4685968444562810036279),(1653,139102919516317),(1656,25994340335139282386731012),(1658,1396149973036507155),(1661,7859159740101682143365),(1662,307041168527758110209454997532),(1667,136354408882380),(1669,1004420928095387712),(1670,14094708658021262041135),(1671,127001042673703),(1672,1148524020469465245),(1676,136353871487108),(1677,1720444884831576111),(1678,1720444882952527919),(1679,4361245458677495114858771834413064),(1680,9445881489759759892637),(1681,37480722203628425615786028),(1682,63473212966837899587181743815665393708),(1683,1639378441399271473),(1684,140204712845519),(1685,71636566447463096424087620),(1686,10293760624173689438274),(1687,11252991316006586122306),(1688,1396146124343336982),(1689,262474421489161483201370275844),(1690,140202162528413),(1691,13208337187768711766095),(1694,13134568226422474448964),(1695,8191340761509778399374),(1696,8191178622027588354190),(1700,13134550210374361849933),(1701,948300458099523999769880616984),(1702,118211795779732),(1705,1148555359436914878),(1706,11806488233050628382752),(1707,207993875794555024665588318212),(1708,108312969494662),(1709,12101532540045589946385),(1710,1040449725517127830),(1711,106115154362503),(1713,14094442976435948740702),(1714,968378385771675814),(1715,14093884496543492988990),(1717,1720444884026351671),(1718,29319919473846178935898120),(1719,17181450397),(1721,421971238626555051005072979392653101989910),(1722,136904230830144),(1725,9445602263833748308143),(1726,1116978477883990077),(1727,74961592143371466979074180),(1728,999917329072046230),(1729,19647332235236435579551764),(1731,1139540459775164573),(1732,31435023095294520595759112),(1733,12101532542244747419653),(1734,1445725307562344510),(1736,1153027620231151761),(1738,589329277375936477927898816520),(1740,11806353092076257116189),(1745,9445881514501657575622),(1747,96725429056282854917668884),(1748,122408425186410819356295234),(1750,119688342092277903713206338),(1751,58488567378209363114481932416573603872),(1753,136903627808916),(1754,38388006895679900456771609),(1757,9408965495159814340742),(1758,8523395679381877997718),(1761,38385793119740276307787798),(1764,7564011834922329342097),(1765,2555893127110045134513300061126722),(1766,936844940499099788),(1767,8412634140247971733645),(1768,1153027620231053345),(1769,6493974569610130817159),(1770,15053020599039514230850),(1772,13134644787616005505101),(1773,130307430326404),(1774,886471457437845056170932953120),(1775,1477290084553752584),(1776,11437445232199360462895),(1777,999917328870719671),(1778,3456759802610970293228846808983953707041439748),(1779,119996218070701037062397972),(1781,11806208974138261053457),(1782,136349710737540),(1783,14020088513050138124341),(1786,1585320401456799761),(1787,123314344747334449559617602),(1788,25388807397082652290990086),(1789,29319919473846178935898129),(1790,139104932864215),(1794,140754468946149),(1795,14647106643980540108804),(1797,127008761045158),(1798,32040297616812779986280454),(1800,38387195238940657437827097),(1803,136354475253845),(1805,16980582616),(1806,69521204589670402033369222),(1807,8486475169637499846790),(1810,1787965337627672585),(1812,1139548160047677613),(1813,1612349146651205719),(1815,129757876101284),(1819,972895731307823254),(1822,37480722203628425615786021),(1824,2150158273491163044391430960373764),(1825,812186592599971418776158175302),(1827,17114833118),(1828,136901412487222),(1829,3800484189481279455252),(1831,15089733919008555704326),(1832,127008023109798),(1833,1927610467892314174),(1836,8191075029339883053191),(1838,1387141674270367764),(1839,118761551708293),(1840,999917328870793351),(1841,8191322743263783526545),(1846,140754602934447),(1848,2535563673064559194516768942309420),(1849,118209782268051),(1851,1153061709118496990),(1854,792374714829100677082189766688),(1858,2576128491667288936085707345477676),(1859,968379483134885942),(1860,1153061708313141438),(1862,2924853),(1863,114859759342613973703311405),(1869,37781330218940160975044630),(1870,1914087020935282696),(1871,1013431975909269661),(1872,314473646274561299195126587417),(1874,1040453574143393927),(1875,16711950551),(1877,139103590695076),(1879,1139535514053419196),(1880,1261061223655587857),(1881,115457101809195093984813111),(1882,8707800064226497896593),(1883,959382179283648536),(1884,972894631594533017),(1885,118211795460249),(1887,15385134050509878386741),(1889,11806479192865823236121),(1891,140202833739969),(1892,118761551200403),(1894,8032705751221024314995692940820509),(1896,11437553318590417354774),(1898,93696436884977388666396697),(1899,1153061706299728048),(1902,38387453493361538668937248),(1904,7563957791726800871560),(1906,69521425955105635693084806),(1909,123709488275639),(1910,8302007697010741919892),(1911,17114603665),(1912,17114833125),(1916,1013428675696337044),(1917,17249050688),(1918,93094298697315655289839636),(1919,141574580437472461531079393264546506604569),(1920,1144052852273717333),(1922,11806479192865823432736),(1923,11438305440071300866067),(1924,15237433991081509568534),(1927,1031441423663267973),(1929,77078319199902630703136940),(1932,140203236311206),(1933,2576128490155799620174094440783916),(1936,981897982155882520),(1939,1585320401457225760),(1940,7674638256168252833927),(1941,9408866404422468894877),(1942,1720444882952609847),(1946,1126026365982359730),(1947,876630),(1949,3800484194429417340950),(1951,140202632290461),(1955,136354543165644),(1956,14905541226988472623148),(1957,999917328870719511),(1958,4686022490505305563183),(1960,172884213794315999365151217887529065201710),(1961,1013431976379195590),(1964,1139548160517324957),(1965,8707894643667500302468),(1966,16711876801),(1967,1130507972356915350),(1969,972895727750684808),(1971,1540287703248683030),(1973,14020592917858610585653),(1976,8301994206003068993669),(1977,119311306506264),(1978,1022627332334852472087108960310),(1979,140204377366732),(1982,1121515609998917656),(1984,1116979029519540358),(1985,8276094660117651752209828521984032),(1986,30830043577577798159613956),(1989,210469454010749894714980565017),(1990,1134986279256858705),(1991,31133049881308641494245398),(1992,10367642179909597126688),(1995,136903425769556),(1997,9445795929614452318384),(1999,262470492037476332790507159556),(2001,999917878961954963),(2003,1035947775090065607),(2004,954848886466486293),(2007,32644834507279762436161544),(2008,67103352950438941372235908),(2010,119687567288493311217205314),(2011,1648378493358686257),(2013,1008906931979452512),(2015,11437373172956055117849),(2018,21104029996757999467943174895263260718),(2021,140754602909886),(2023,968374537145335961),(2024,972865490711109768),(2025,123315045764145496063590466),(2026,7969952794534355206277),(2027,123315045764145495258267714),(2031,5903665252851260653701),(2033,7969961814378463568008),(2037,2576175535806559587752570792615984),(2038,2535563670948496279326200072478766),(2039,11843381709105365966910),(2040,31435650401707508222795784),(2041,11806353092076257017881),(2043,1860043276791988246),(2046,139103724937380),(2047,269902968640612919904559448092),(2049,115465033918169381509677135),(2052,1531279404482338836),(2054,140203236532407),(2055,14020088513049668362285),(2056,1148541614467752086),(2057,1711436585125814331),(2058,14093884496544365289527),(2059,118209782366374),(2070,7305658333200229924999),(2072,140203236565190),(2073,1013428127954256068),(2076,140200014921894),(2080,106113677393948),(2086,1121513419298078873),(2091,1540298698364862486),(2093,2535563670948496234285804477055005),(2096,14905446628856040955950),(2099,139103590449316),(2102,13134550211474074664996),(2104,88520954478620),(2109,6494042131851214160008),(2111,8264848494286016135264),(2113,95669055627419),(2117,12819292332),(2123,11363649248705133297709),(2124,3136189716049103593478),(2139,46246947236024010383204373),(2140,1035951066040688711),(2142,15089819494548301324294),(2151,1139534415682724000),(2152,67102135280663800793243798),(2158,1315106070867517444),(2161,100617260753062),(2163,136351724003460),(2167,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721090 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146a44fc6c51379 0x146e21782c90856 0x301c06b8e250159 0x15cc2c486750a4a) (w 0x15e428d838f15aa 0x214428dc1e508b6 0x1cdc38e88891096 0x2f9c429889f0e6a)) (q (w 0x10ac16488150842 0x1274576842f043a 0x15ce4de8491092e 0x212c428851b10a5) (w 0x1c745f3887f1e42 0x108401a904d0e6e 0x874164842b102a 0x125c24e8491085e))) (q (q (w 0xa5c3f144919112 0x146e36489bc892f 0x146c2a98ae710a5 0x1d64444904d107a) (w 0x146e4de842f0856 0x215c39086ed1409 0x22d62c282c8913f 0x26f445a8ea71111)) (q (w 0x22d45f3883c916b 0x2316129835c916b 0xd7420a824b0745 0x26f2463c15307ca) (w 0x321c4de48f9916a 0x248e17f841c9243 0x3354620493b87ca 0x15544de493f83c2)))) (q (q (q (w 0x1d144de49219242 0x226c7b549499096 0x1e841808f750d3e 0x1394339848d111a) (w 0x3bfc32684db09ba 0x185c41a85f10c82 0x16942c486c50922 0x305c42886cf1c22)) (q (w 0x2054210845b0af2 0x22140f284310856 0x248444489490a36 0x214c01a887f0592) (w 0x1d347e9442191f2 0x3a406d8beb1866 0x108621089bc8923 0x108441e88bd0591))) (q (q (w 0x4ac0244421937a 0x14a428d8b80902b 0x9ba446cc590a26 0x8fc34e8bd1055e) (w 0x19043268f3b0ce6 0x169442582ff0e6e 0x305c41a88511c22 0x1ba4218842b04ea)) (q (w 0xd443f84210592 0xabe28d88850256 0x20f415789c51111 0x15cc1d042af911a) (w 0x10bc24e86c10582 0x21bc14b86c50e3a 0x10c4446883d055e 0x146c44282c90dd2))))) (q (q (q (q (w 0x214a157c421137a 0xabe4de82af116a 0x32f2160cd1b0ea9 0x1fc164c301040e) (w 0x59400c832e885f 0x94c136401981d2 0xbd4116826c8863 0xb473982ae893b)) (q (w 0xbcc03880ba805b 0x43415740818102 0x55c1ae8c5b0ae7 0x1ae408981768d83) (w 0x6f4098871e82ef 0x6f608981b707e6 0x1c7e2ed85a71ba9 0xa4a41ac67514ed))) (q (q (w 0x2bd241ec2f505d2 0x1c5c53c484b8b72 0x111c08a852490a3 0xf7a223c9d30a0e) (w 0x111430c43df8a9e 0x141c819486f8cc2 0xbfc39d86a490ff 0x3ca2442c4ef0cc2)) (q (w 0x1cc7b842eb85d6 0x5f40a182ae911b 0x1b415748bd9fa2 0x4340aa835c9243) (w 0x141c32b8e3682ab 0x252607f82ae8caf 0xcbe06d830b065d 0x50e0a18139055d)))) (q (q (q (w 0x254e09e8137055d 0x195a222c4450a4d 0x8bc4934657828e 0x255e1808276924f) (w 0x1d4a4adce1d1c6d 0x229a4aec5f50466 0x112c54249619cbe 0x25b60368a7492d7)) (q (w 0x3f3c02083191079 0x22f67ea88bc9317 0x256a4fcc3011dc1 0x14471b495b8a0e) (w 0xf242454a27809a 0x8fc5fd89c89457 0x4e418d835b0e82 0x17c03680731112))) (q (q (w 0xd44f5864108b6 0x29563a089c89477 0x77608481dd120d 0x5e40be806d20fd) (w 0x9dc54d827294af 0x4f459d823314c3 0x5bc02489e9027e 0x272401a89eb0242)) (q (w 0x10253ac6c90ab2 0x9661ae835b04b2 0xd7453bc24b0525 0x24f649e83f10632) (w 0x15ca53cc2f504ed 0x29ee5508a9f0636 0xd4131806d14f1 0xbd41374a85850e)))))) (q (q (q (q (q (w 0x11b2542ca851513 0x198c48386150d76 0x5c451d89e9159a 0x2a24086888914f2) (w 0x1b242ac89c9150a 0xa4c12682ae82e3 0x7741148315051e 0x29e053803083bb)) (q (w 0x29a147c24b1699 0x26a40ee846d87a2 0x26440ac852913da 0x1b242ac89c90e8a) (w 0x24c40b8828f12f2 0xabc036827283bb 0x27d251dc1dd0ad6 0xba47f5804b07e6))) (q (q (w 0x22240c3826f05ba 0x241c139806d00ea 0xd44f589a90b26 0x272401887451322) (w 0x7740b886c90ab2 0xbe44bc404b9476 0x29d40b881dd0096 0x12484c8e4a8097)) (q (w 0x8b415789e9007a 0xd6c84582970636 0xd44f5897906ba 0x24b20b8c21d09f6) (w 0xcac2f886411d1a 0x8b41c7830713d2 0xaba0eec21d0a32 0x73c0c38189013a)))) (q (q (q (w 0x29c4fa409d8396 0x167404e83c907e6 0x41c43dd8a3f1766 0xc1c2c9832b120e) (w 0x5644f689a9071e 0x27ac22d87451322 0x20e2053c031006a 0x1b4423f85ad0946)) (q (w 0x221c5e68bb30d9e 0x21741a38a3f1662 0x10e4496886d10aa 0x27a42f886410092) (w 0x26a40ee80a70462 0x116c3a2899113da 0xc427d803513d6 0x29d436485591392))) (q (q (w 0x27a2053c04b043a 0x8b40eed0b71c96 0x5c4133828f0a32 0x12c10e80a712f2) (w 0x272427d803513d6 0x12e53a86c90ab2 0x874117823303b9 0x272427d803513d6)) (q (w 0x1cc53a86c90ab2 0xa3c13940a78096 0x29c025807314f2 0x2403980a714c2) (w 0x9ca025c0350096 0x12c4f840a78466 0x5c612980408097 0x165a0eec3891829))))) (q (q (q (q (w 0x3eec0ca42678956 0x374a0cac22f0a32 0xbcc042828f80d6 0x7b440b8323055e) (w 0xe2612c827285f3 0x128e1ab82a704dd 0x2ad22cbc07112ad 0xcca368c3d30cee)) (q (w 0x87c304483998ea 0xe6432c88a10cb2 0x21b62648f9a843f 0x1512443c2ff168d) (w 0x22262388d810aca 0x1c8483685ad1c79 0x146413b48a18be2 0x28ee126804f0526))) (q (q (w 0xaba53ac24f1c15 0x2e005800f0022 0x184c755892b1249 0x38141b886b5107a) (w 0x269a007c65f15b6 0x34ac35140118b72 0xba431e85ef0d3a 0xdc6127868314ea)) (q (w 0x1a922f7c929186d 0x1862492c66305ea 0xd9477249a78462 0x2ee41884a858b76) (w 0x2a12188c67f1656 0x15247a98711099e 0x1da544c5bb0a0e 0x28ec1374a8f849a)))) (q (q (q (w 0x2db4274800a9537 0x19fc3ec82ff0436 0x1a841e3868e8437 0x8444b343c78836) (w 0x179e2a485e68837 0x19b6336822d0c29 0x1a8603680730841 0x96612c822b0ae5)) (q (w 0x6ea4b3c31b0d41 0x12c4ec41bb8682 0x38428b80168097 0x38628c883a802f) (w 0x89e113879510ed 0xd0658683bf0db1 0x1b641f986910e25 0x9d44d382370d6a))) (q (q (w 0x1cc15742378b9e 0x253c1748a9b04ee 0x8c42b581091076 0x89e1138a2887e7) (w 0x1c8c3c78fcb0015 0x20ee04d800a8e27 0x251400584e91dad 0x1e8a43bc7230462)) (q (w 0x1d5c0c186d3061a 0x60e17187b10f12 0x202a369c10d1ebd 0x1a847ef40e181c2) (w 0x3d6a3c4c14711f2 0x1c447c47a38cc6 0x7340d2828f1046 0x73610282fd082a))))))) (q (q (q (q (q (q (w 0xdd400585c50bdd 0x81638b8d2910a2 0x2a6217ec51914f1 0xba413b43758406) (w 0xd54153826c8b8b 0x1074172835286ab 0x12c47242098412 0xd4e350817c8097)) (q (w 0x10761298a511f9d 0x17be1298a51202d 0x4de0bf81370d41 0x1c5c531870b0015) (w 0xc54114470b9a52 0x8c453a8c890526 0x85a428c5f5126e 0xbcc05d48f9862a))) (q (q (w 0xb62179c1ed010a 0x10216cca750d6a 0x40e2514c2e9049e 0x5448164a6384a6) (w 0x11ae235825500d6 0x2a446d1883d176d 0x1f6433f85c306f6 0x7fc6e44a918e46)) (q (w 0x1b8e371829283ff 0x2d6254cc4771911 0x1b840054a9f862a 0x16ec391878f0e1e) (w 0x1c2c34383c08dc3 0x1a6c005470f9936 0x1a6e33f87230fb2 0x195a3c7c0671591)))) (q (q (q (w 0x61c21046578a9a 0x21c03580710352 0xa3a210c3011dc2 0x13f400582af010e) (w 0x1f662258236851f 0x134550c23104d9 0x15e234854700ae 0x11c2234c1ed051d)) (q (w 0x2452553c4d11906 0x6d405a49158466 0xa944fc41b58102 0x1b8a55dc8fd1176) (w 0x16642fa8937049e 0x9f42ff8c008b33 0x40440db8a8884fb 0x6de13d87230bce))) (q (q (w 0x146a058c0b11bc5 0x231432b410f821e 0x18046a6451b828e 0x12142298adc8caf) (w 0xcba371c05f0d42 0x243c3ca8e2521ba 0x18400d85a71b5a 0x262c73986a08037)) (q (w 0x1cc4443432f84a6 0x23160a38174910f 0x7b4770883b0171 0x243e03a83011077) (w 0x2a319c1f50c65 0xc04770883b09da 0xd6418d87889513 0x61c350478982aa))))) (q (q (q (q (w 0x1b8c4624ac18356 0x2b2635081749587 0x2242567c5670f51 0x422c77e48918496) (w 0x361a56ac2950716 0x2ef40054adb8cda 0x398c0e385cd034a 0xeac1df83f50132)) (q (w 0x69667581ed02a6 0x26c1ed85cd1a81 0x71e0f6815309da 0x13cc0ff87011381) (w 0x71c0d2800b010e 0xc245aa41a599d6 0xa5418c8a7683ff 0x2b7a184c35906ba))) (q (q (w 0x18ba1dfcb0b15aa 0x1e14432816908f2 0x137445888ad15be 0x31cc76e8ac70e06) (w 0x7940ff848b0716 0x154c105835288f3 0x3d8a1a9c1eb0282 0x82c350862f83d6)) (q (w 0x27445228de08417 0x36a46ea90610e03 0x79423c825b0b4e 0xc1c2c1857701da) (w 0x1d431749c187a2 0x2b1c26f87548c5f 0xf442d38edd14a6 0x1fbc3ad8da689bf)))) (q (q (q (w 0x29de0f68a88948b 0x1fb415e4ad580be 0xaf63be87831616 0xf442038773000d) (w 0x13747128d6c8ee7 0x418456f87a71b52 0x3a7256ec38b03ca 0x1fec712878108ca)) (q (w 0x1ea4603842313a2 0x108e2c185771baa 0x2b7421185a7155d 0x3e2c2c185771382) (w 0x48c07681ff060e 0x7941e88a49024e 0x22c415d83768847 0x169c33c8703158e))) (q (q (w 0x14a4211437787a2 0x108e61089bb141a 0x2d8c3e8803f170d 0x31cc261884d14b6) (w 0x36a426e8edd0e3e 0x7fc24d906115be 0x119612d838b07a2 0x37841218a711e99)) (q (w 0x1332261c30718e6 0x102c3f38b0b1546 0x1a8454488cb05be 0x4cc05e800309fe) (w 0xe477830703d6 0x2f632f85f515b5 0xfc0238e9d0f99 0x33ac001403f95c2)))))) (q (q (q (q (q (w 0x10e41e88529007e 0xd2c13587c88007 0xc1c37484390006 0x2f44fe400387a2) (w 0x21e42618a070006 0x37543e987990ef2 0xe2c23282b906ee 0x26ec506825b03fe)) (q (w 0xf442bb85831842 0x213438f40038846 0x126c56f804509ba 0x3472022c3810716) (w 0x200c45880170bae 0xfc3e687d10b62 0x375410a8ae10482 0x1dcc193804506ee))) (q (q (w 0x283429480030a2e 0x15dc2c18c211376 0x2a22001c42307a2 0x79c465807519d6) (w 0x31cc26f403f83a6 0x23bc01f8002808f 0x224a001cc210846 0x1c5c6948ceb0682)) (q (w 0x30844c180031436 0x5a456a88ca8007 0x87483340bd8802 0x2cf419989fd0866) (w 0x4ce58580ed140a 0x2b7c3d684dd0e3d 0x2c2c3f6884d1b4e 0x2f43be87830f0a)))) (q (q (q (w 0x26ec50683cd19d6 0x4cc3f3421581da 0xb8c0b54241880e 0x35b42ed8067109a) (w 0x1d5c6d484dd0f62 0x9041c5906115be 0x26ec506821503fe 0x6c242416b81da)) (q (w 0x114c5858aa31006 0x2f42a2877d0f02 0x160c2ce85d702a6 0x6e07689bb141a) (w 0x29a415b8c3b1501 0x1dec17a808d1616 0x54c05e881f0efa 0x94c728889301da))) (q (q (w 0x94c72888930cca 0x3b400d8479140e 0xf4c12082b90756 0xc1028a1b02d6) (w 0x160c6108a0d1376 0x5642b28ceb0aee 0x6e61085130baa 0x51c1e481eb0f11)) (q (w 0x1f9c2d383be842b 0x26ec50684070916 0x1074503424183fe 0x137476e867318e6) (w 0xe2c8308adf1b52 0x51c4dd8a0d0482 0x4344c5424183fe 0x16743718ac31f02))))) (q (q (q (q (w 0x1fb440088490bb6 0x139416f840b0fd2 0x8540d281eb1196 0x286c10a824104d7) (w 0x160c6108003040a 0x139400b42418aee 0x1fa40d288011196 0x26ec506849b080e)) (q (w 0x137433a8edc802f 0x9ac00b41a58b4e 0x281c0d28dd50482 0x81450d8215065e) (w 0x30844dd8a0d0006 0x3e0456088c48007 0x199c6738fcf021a 0x1e241fa908b0756))) (q (q (w 0x23ba00bc14703d6 0xe610801b0006 0x6e0f2803f11dd 0x1fa409a877f1919) (w 0x2ed42038d830616 0x308400d8002807f 0x20943418a068007 0x199458686410756)) (q (w 0x34a467589fd1126 0x23b209acef10e2e 0x21045518a691466 0x11c2ed86431086) (w 0x2b7c4398da909ba 0x7fc1c5849b20c2 0xc1c4dd8a0d04b6 0xc9c022404787a2)))) (q (q (q (w 0x26ec50680470ee6 0x38a432f8d86808b 0x3d3432086cd13fa 0x335a023c2b90756) (w 0x176c76e884d1f6e 0x139448788ca828f 0x1c476421589b6 0x290c1d28aa30d52)) (q (w 0xb7c20587e50fce 0xd443508a891196 0x190c10a81470b3a 0x220467581eb008e) (w 0x1141bb87d310e2 0x160c2bb852911de 0xf4400d89bb141a 0x260c00181351436))) (q (q (w 0x21c44a18642800f 0x11c6ea87d30e9a 0x5ac091812706ee 0x286c1e880071492) (w 0x15dc4c18307026a 0x6c4dd8a0d0b06 0x5c47740078006 0x160c2bb816b002f)) (q (w 0x1c1028a1b0036 0x5e00b8006808b 0x1bdc6c386b50cd9 0x11e1d589fd0cbe) (w 0x1df404689630ea1 0x2f444982f50cce 0x39440a98ceb103e 0x6c00b80ed04a6)))))))) (q (q (q (q (q (q (q (w 0x281c21c83ab000e 0x11415c80470c82 0x1dcc12d40038006 0x694696803e800f) (w 0x12bc00540179e6e 0x1a9434e86b50d12 0xe61080028037 0x1167238bad0b95)) (q (w 0xe04046c0e90f65 0x102c30580bd0716 0x1fbc3c28849080e 0x19bc45888af0246) (w 0x168436a8b3514a6 0xc1c5f583d10ace 0x1e3c54e413583ca 0x102c6f08cf5212e))) (q (q (w 0x1fbc3e8875b179a 0x79469e885f10ba 0x3d2c6c44147860e 0x13b47d3816b999a) (w 0x341c44986890d3e 0x197c02382e919d6 0x129c255814713fa 0x4d465588f50942)) (q (w 0x65c3748a07034a 0x79428389bb141a 0x286c1e88ebb11de 0x4d600189d3008a) (w 0x20dc2ed849b1551 0x166c2d384dd06ee 0x2320a3c3d11956 0x182c1c583810576)))) (q (q (q (w 0x2124203840b017a 0x48c09387ef0f0a 0x19bc5b388b1115e 0x159c2d086d5166a) (w 0x2361e8830703ca 0x224c26c846702d5 0x1384091cceb1a0e 0x2340a384a1094e)) (q (w 0x28340cb86e9026a 0x286c0f285071376 0x274c75d88ef008a 0x20d472141358006) (w 0xa5440f416b88ae 0x28342038f4902a6 0x126c7a48aa4840b 0x281c12982050716))) (q (q (w 0x2cc4400816b040b 0x213442088450fde 0x20dc40885db0fee 0x166c2d384dd1066) (w 0x5ae4dd8a0d1956 0x182c1c583810ea9 0x1fbc42484070816 0x168459a88b1115e)) (q (w 0xc040e384688483 0x139468f426b902e 0x9ac15dc8cb199a 0x286c0f285670b42) (w 0x274c75d88ef008a 0x2ff412889fc864f 0x1e1442b8b31108e 0x1ffc3fe8803022a))))) (q (q (q (q (w 0x39846ad82af100e 0x9ac68388931196 0x28343748ceb102e 0x3aec47785071376) (w 0x9464e980451436 0x281a197c2bf172d 0x129c27082510246 0x260c193816b0942)) (q (w 0x141c0cb86e9026a 0x286c75d88ef03ca 0x48e00189d3008a 0x3d2456c849b1cf9) (w 0x1fbc0d2867507a6 0x2104534884d0eb6 0x81426e85a70bb6 0x176c3ee884d0fde))) (q (q (w 0x137441888371022 0x32ac2cd89830b4e 0x4d64dd8a0d028e 0x188c3f488010901) (w 0x51e1e88b53080e 0x3aac30980391a31 0x51c51186b50a8e 0x1a7c2768fa7199a)) (q (w 0x11c32f82e90d12 0x141c503864113fa 0x11450d8ebb11de 0x33ac4498d07060e) (w 0x333411f8b9c8073 0xe426c84671ca2 0xf446758d071126 0x7940228a1b0a0e)))) (q (q (q (w 0x1a7a01ccebb11de 0x224c2a386890992 0xba467581531a0e 0x19044fe80470cbe) (w 0x33ac44941478a0e 0x51c50382531ca2 0x129c27080391306 0xc4e981230942)) (q (w 0x33c24781468073 0x9041e48d650d7a 0x11c32f82b90496 0x286c506864113fa) (w 0x3aec47781e5008a 0x1ad47ac41478ace 0x207c157828706fa 0x19942238c69102e))) (q (q (w 0x281c1298e511126 0x159c0468983028e 0x286c0918039026a 0x7940cb86e9008a) (w 0xc4e98ebb11de 0x3df431740039842 0x79c0f288bf11c2 0x3cc3f640398a52)) (q (w 0x122a046c1df15ca 0x48e18d8a1b15de 0x48a09ac06b1041 0x3592091c911071a) (w 0xaba0a3c2531456 0x13cc04181350246 0x14dc29c82bb0cca 0x260c0ef859d1a0e)))))) (q (q (q (q (q (w 0x14a47b980e5011a 0x26ec1c680451436 0xd7a091c911141a 0x29bc1bc82930496) (w 0xf247a481d1052a 0xe3429485f7002e 0x260c0a980e503be 0x1f4c24c8a071222)) (q (w 0x4d650689bb0972 0xc0417a82131a81 0x4d432f869e82d7 0x13442388869099e) (w 0x2a9a09ac9831bc6 0x5c05a83c90426 0xffc57f844f0966 0x77c1c689bb0baa))) (q (q (w 0x1344503891101ca 0x64c18986f6816b 0x197c32b849d0dba 0x4340288d4d016a) (w 0x4d400483211cc2 0x175429484d102d6 0x2344c18de302a6 0x26ec1c683ff01ca)) (q (w 0x11450d8507141a 0xc6c6b240519222 0x13cc04183c9055e 0xfa041c2bb0916) (w 0x36a46d68f490eea 0xac403881b4807f 0x294467382af0d2a 0x1bc46b28b390636)))) (q (q (q (w 0x122c04183c91126 0xbd4333803f0576 0x3a94233881f052a 0x54c6f1805104a6) (w 0x39404689830246 0x28342948f730a9a 0x141c0ef838d1376 0x24440228a1b07fe)) (q (w 0x146c0dc8fe2816b 0x260a091c25b1306 0x1a840918d7f04b6 0x141c0ef838d01fe) (w 0x1994041412381ae 0x256c2ce8d0704a6 0x46c04689831f46 0x35c09188ef0642))) (q (q (w 0x2d472f85211a32 0x77c1c689bb141a 0x24440228a1b0a0e 0x1e143ad88a88107) (w 0x20c4e940b58fde 0x216435e8d648107 0x122c50383c904a6 0x1af442741358c82)) (q (w 0x27f443780cf045a 0x171c2e68665026a 0x54c2ce8d070a6e 0x22c41e9868c819f) (w 0xfc05a848b109a 0x144129881f052a 0x2344c18153019e 0x14a47b9854d01ca))))) (q (q (q (q (w 0x77c1c689bb141a 0xfe48880451436 0x3e8c70f859d028d 0x26ec506808d1306) (w 0x32c28381df071a 0x48c477811b0642 0x397c2908d1901ae 0x24440228a1b007e)) (q (w 0x15ec4e980830a0e 0xc48885870b16 0xc844ad40039842 0x2994477403f914e) (w 0x306405e404593a6 0x20243ff40518ce2 0x1904328847f0dd6 0x115c32b89fd0be2))) (q (q (w 0x141421984b909ba 0x2f543a68d4d180e 0x14406d80d701d2 0x260c1838beb1826) (w 0x16244dd8a0d0a52 0x79448889d30af2 0x16142c68045140e 0x360a041c0031432)) (q (w 0x12e444440b58596 0x36c678831f007a 0x2f47588ba51bea 0x201c4018785108e) (w 0x13946a684330902 0x68c0f688cb199a 0x378c22984d1039e 0x304c2e783f902a6)))) (q (q (q (w 0x26ec50685d50a52 0x7940ac8a1b0a0e 0x15e42c480830686 0x286c02289d31222) (w 0xc50c85850b1a 0x9bc11f8bf88107 0x794183860d043a 0x10cc5f981668197)) (q (w 0x338c71284dd08b2 0x1e9c56f874b04ba 0xf3c1e585691aa6 0x35c06d80cb0792) (w 0x260c18380511286 0x79450c89bb141a 0x1adc4fe85ef1826 0xb6441e8293052a))) (q (q (w 0x20c33f85cf06f6 0x15e42c48a1b008a 0x1634488858513a6 0x3ae2022c0031432) (w 0x141c29488ef1ee6 0x6940748c9e8107 0xe3c1e8825b00c6 0x35c32b40cb83ca)) (q (w 0x13943208d6d13fa 0x9ac4658ccd0576 0x281c2ce85cd0b8e 0x18b2067c08303ca) (w 0x2f542f88641066a 0x301c2ff8b310efe 0x3a406d87e50fd2 0x30340d2889d052a))))))) (q (q (q (q (q (q (w 0xe3c1e4908b002e 0x46e06581e50d9e 0x2f54436803d08e1 0x3a406d8c070caa) (w 0xe3c00b81a5113a 0x48e06581e50d9e 0x29a44238cd5149d 0x201c3fe88030fde)) (q (w 0xf4c6a684330902 0x33342728123079a 0x6240f6883d1196 0x46c0e881cf0346) (w 0x33c2a3845309a2 0x794065898302a6 0x28342948a070106 0x32e36785071376))) (q (q (w 0x18c21e80e917e1 0x7941c783d104b6 0x35b406b8d4c819f 0x136c25684f3199a) (w 0x167468386690d4a 0x10c40178d4c8237 0x3a9415781150456 0x54c40f82f50236)) (q (w 0x33c4c18253102e 0x2834065808303ca 0x1bec39e85071376 0x16242ea83ff008a) (w 0x274c2c689110af2 0x1160018a190b0a 0x3e5a041c35311e1 0x32e022858517ce)))) (q (q (q (w 0xa546928a8b1b5d 0xd7418c824b0526 0xf241e683d306b2 0x3d2208dc6cf087a) (w 0x110a091c3c90612 0x4d624284810c82 0x38945ea880108be 0x303407480db0fd2)) (q (w 0x36b43f88123002e 0x54c08d85d71b52 0xe3c29480cf12ea 0x26844e785790b12) (w 0x3df4105411b8b0a 0xa2c01c811b11c2 0x14a40658be70e8e 0x32e2c280450006))) (q (q (w 0x198c11684350c31 0x17c53c411b85ea 0x22d41498d6d0456 0xc6c18c824b09ba) (w 0xd641ae8da90fa6 0x7941e4812302aa 0x217c11d8854828f 0x422c4d541558e42)) (q (w 0x27fc320815482d7 0x2b7c15c816b0236 0x7fc1bf838b1a46 0x54c0a38017034a) (w 0x28444df8529130a 0x3b40f280351412 0x1c0456f411b93aa 0x6940ff838b1baa))))) (q (q (q (q (w 0x46c18383d1000e 0x27542bb858301da 0x26fc29481e517ce 0x174c01a8a091422) (w 0x2f9c0418746800f 0xc02280cb000e 0xb3429e88928007 0x1162e684d2800f)) (q (w 0x152c6d98e5f007d 0x17b201fc0350a0e 0x1cd455c800b09de 0x2724041c54f07be) (w 0x9b2065c00317ce 0x47c0d8411b8466 0x12dc258844905f6 0x198427980871b9a))) (q (q (w 0x47e0e381ed0016 0x13cc04381c506b1 0x47c005800d0636 0x71c0f68153006a) (w 0x171c0588e62823f 0x5aa058c1ed0a1a 0x1c46e68451195a 0x2a2408f84f3010e)) (q (w 0x7b40e380b10016 0x2c60a980350602 0x369c08fc43b044d 0x227c59e81478fda) (w 0x1df43c18b0b1496 0x45c033871914fa 0x144c1ff80b11186 0x1ef401a89eb071e)))) (q (q (q (w 0x26dc36786fb11ca 0xf443eb87ba8163 0x14a405889790ce2 0x26dc3de89a913da) (w 0x24c44db858f0afa 0x55658a84068163 0xc0658c210161 0x7ac0a08a568163)) (q (w 0x2c600180b10aa6 0x19c2065cd8d080d 0x22ac3ad8ebf0a2a 0x20c05841899162) (w 0xfc75389c88107 0x19b4125816a8163 0xcea0c9c15706ba 0x2c475389070b26))) (q (q (w 0x2952058c0830006 0x386c4db41a38eb2 0x1d642a989070b26 0xc04180b10346) (w 0x13a455888928107 0x152430d8a1309de 0x20c00189f113a6 0x16f472f8c7e8163)) (q (w 0x141c0588a070347 0xc4f889d30a92 0x433c00540b18106 0x1cbc2de81f1111e) (w 0x1c6427588ca836b 0x29d467041b991de 0xdfc3208ae3140e 0x6e43be813306e6)))))) (q (q (q (q (q (w 0x1cbc00789fd0872 0xc4f8851311de 0xaba007c0830162 0xbcc04081b980d6) (w 0x360e38e63001a 0xf442f881890dfd 0x1b3c2c7857d063a 0x16f427a800c8313)) (q (w 0x28140a3400d83e2 0x1e0c5858a4b0c9e 0x78438c8a7d0efa 0xe3c07688cb199a) (w 0x340c48982828f 0x26ec5068529140e 0x1b3c00189f1028e 0x23bc058800f1432))) (q (q (w 0x12f40b9400d8106 0x1ffc45584810e06 0x337a0b9c38f0c9e 0x19cc0b984330872) (w 0x6b41e482b30d3e 0x114c18d81871aca 0x36f4016805f055e 0x94c1798081010a)) (q (w 0x26ec50681531cc6 0xc0427a80a50b7a 0x7c40a3800d08d6 0x2864367800313e2) (w 0x20c47780b1001e 0x281445586fe801b 0x344c1831d07a2 0x26ec50680030a52)))) (q (q (q (w 0x163c2be838f11de 0x20c0078a190162 0x1c8c447800a801b 0x2aac007c1f108c2) (w 0x3450d802d8b76 0x36001808313e2 0x154459787c71639 0x1d44fc40b18406)) (q (w 0x27c4058800c828f 0x260a006c0030106 0x164c06f89d31dd6 0x2444506800313e2) (w 0x2a058c083001a 0x1cbc2f181b30022 0x3403c80b08023 0x274c0db8a1b0106))) (q (q (w 0x24440088a190b26 0xc4f8800d0b7a 0x10fc46540b18106 0x2864099877d0e32) (w 0x2c42a489d30b26 0x16f448888ef071a 0x20c00189f1001a 0x4ce4b085208163)) (q (w 0x2c42a885bd0021 0x5ce001808313e2 0x20c00185bd13e1 0x179427a88ca8313) (w 0x260c06f81d303b6 0x154450681890e12 0x274c00189f10162 0x24440b98a190b26))))) (q (q (q (q (w 0x274a0b9c083001a 0x1b6c50c859314ca 0x244405881731436 0xc04189f1001a) (w 0x13940f18dfa8007 0x236c6858abb001b 0x6bc513859d1322 0xfc64c80d7116a)) (q (w 0x20e2838db31cbe 0x20c48182ed1319 0x1d1c4e440838006 0x386c0418197007e) (w 0x20e5338990807f 0xc70d803f1eba 0x2c6041898c807f 0x241a0b9c2ed0e8d))) (q (q (w 0x6264db859305da 0x308405881731392 0xfe001803f0a96 0x6e702865f0035) (w 0xc05881731391 0x6b40b98188835b 0xfc5b28c210162 0xb9c83d403f8006)) (q (w 0x28242c289cc82e7 0x7741cc8ade8313 0x3c044eb41ad9cba 0x115c22f888a835f) (w 0x6de1728d7a8367 0x71600183b71335 0xbfc70286dd0035 0xe1a00dcefb0e36)))) (q (q (q (w 0x12e43be87d31616 0x232c6668893160e 0x1be46c886dd0cca 0x3944dd8a0d0dea) (w 0x27c1f0871b0572 0x73c2798d06838f 0x17c0fc809915d6 0x1e0c4a081691196)) (q (w 0xcb43ae87c30242 0x7641f081c706fe 0xc1c38d809f01ca 0x3bec2bd858b1336) (w 0xc1458740998006 0x92c1bf835706ba 0x2644c183dd036e 0x244407289f103b2))) (q (q (w 0x27c77d88ef038a 0xc01f899b0e36 0x31744b481ca8133 0x27e0f7814b030e) (w 0x141c752895d055d 0x1f0c3c18de68297 0x2fac7a68e4f035a 0x1234367814b140e)) (q (w 0x52e1838a0d1376 0x312452383991e35 0x290c28f8d72836f 0x1df43bd8b0b1496) (w 0x6dc06d8e2502ce 0xc1c367894319c6 0x260c0a589fd038b 0x36b40f788c7013e))))))))) (q (q (q (q (q (q (q (q (w 0x266c2ce85d90b4e 0x16244dd8a0d0006 0x24442c289d30af2 0x2a344fd414b8b1a) (w 0x252c0db41c789ba 0x393c0d687c30f06 0x3d340e3848d180e 0x6b618386cf17d6)) (q (w 0xf842e38d190139 0x7bc35b800712ba 0x28b41e481cc800f 0x9f429f409d813e) (w 0x22c4455875b1496 0x1b3c4dd8a0d013a 0x62c72c409d860e 0x13f41478d19055e))) (q (q (w 0xbfc04f809d0972 0x281c7a685f903de 0x3ad204ec6cf000e 0x341c022866109e6) (w 0x6b40f188cb013a 0x26ec5068007140e 0x1160e28c06800f 0x2767128ce302cd)) (q (w 0x147c79680050f4e 0x1d6c5258a69074a 0x213442188410f0a 0x6b402284dd0bb6) (w 0x1618386cf1286 0x33ec03f80711045 0x192c0d4404583de 0x7bc081818718ba)))) (q (q (q (w 0xf846838d3e813f 0x1ac4d684751512 0x346404f82af012a 0x140f188cb008a) (w 0x28340f7800713fa 0x7bc46340059376 0x232c6668ff0800f 0x140038982813f)) (q (w 0xbfc50c89f113a6 0xc4cd82ff0296 0x163448885790b12 0x164f88a190b0a) (w 0x7bc279808705d5 0x26400288ee800f 0x11d46664005807e 0x34d4488410380be))) (q (q (w 0x27c404c8a190b1a 0xc4cd80051436 0x29fc3e34005807e 0x4cc19085451f62) (w 0x141c2ea8e5f0a42 0x24442c989d30a92 0xc4cd8ad31432 0x16e442d403f800a)) (q (w 0x16f401f40998b66 0x1439d8b9b000a 0x3a9c001899b05fe 0x138c4a44005800a) (w 0x141c7b98eb71cbe 0xcdc0ac852913a6 0x266c0028a19110e 0x1a8201fc9f10006))))) (q (q (q (q (w 0x140bf81790276 0x3dcc08582010267 0x16142c689d31222 0x56429489f1007e) (w 0xfe001899b000a 0x1544271888d1291 0x3e040a284408277 0x274c2c98911020e)) (q (w 0x83c2a881330276 0x1401f87331432 0x267201fc0031336 0x26442a9858d1c36) (w 0xc002803f0e8a 0x41c10588fc820f 0xfc3a280030aa6 0x1401f8759000a))) (q (q (w 0x161ff801a8007 0x6e1ae8891082d 0x106a01fc58d1431 0x26400841078e76) (w 0x3fc35040998a92 0x4ee1f084188267 0x5f40bc80fb0d41 0x7bc178813a81f7)) (q (w 0x8644ba413b9736 0x52e1c68ae4828b 0x9dc30c84b10eed 0xa1c17a8663045a) (w 0x6de610899c835b 0x716137887b04ed 0x4ee09d89690411 0x232c66681d502c1)))) (q (q (q (w 0x2e8400c848882c3 0x1f243e78b0b0f06 0x232c0f1809e8397 0x12347278c8e813f) (w 0x58a0e6c87d1866 0x393c05641cf884e 0x168c7da848d1c4a 0x1ac47fb41d18af2)) (q (w 0x28d44f141d58ef6 0x2eb444941ff8006 0x7fc2d28a1b17b2 0x24441da80e503b2) (w 0x2b4c1db89f10ac6 0x266c477800313c6 0x18946168de483ff 0xd34796851f0032))) (q (q (w 0x2ab452586cf060e 0x2a2456787de8033 0x5940ee805f07b2 0x302404b90828403) (w 0xf6c01490e7137a 0x2f7a014c4ed0136 0x105444990e70c96 0x35c0148421008a)) (q (w 0x644c188170402 0x232c33983c90606 0xb1c5568a2d13f6 0x22bc0f785891bea) (w 0x1f443c2875b1082 0x209c51f8ba11222 0x169441f858d105e 0x23bc4cd8a0d1376)))))) (q (q (q (q (q (w 0x116c0ff8a190d9e 0xa600189e3140e 0xf2427a8543078d 0x9c42378655199a) (w 0x2444072839b01a2 0x1cec50c8a1b0d9e 0x278c47782ff060e 0x2ec472e40978006)) (q (w 0x1df43bd8b0b101a 0x13a4431409b82ca 0x87c6f24201891e 0xf542f886410fa2) (w 0x20fc33789fd105e 0x3a7c431859d110a 0xc1c39d8a0d1376 0x3a400186cf1e9a))) (q (q (w 0x24ba102c8ef01b6 0x224c0478bdf1642 0x35c10284ef1e8e 0xbfc22d8ccd0136) (w 0x80400189e311de 0x40c04d408f8e76 0x23c27a8863040a 0x116c47782ff012e)) (q (w 0x286400189e3140e 0x9c2047c73b1436 0x278c666816103aa 0x41a04bc0e50006) (w 0x41e47780970606 0x260c083830f1221 0xa44f88a7f011e 0x116c0ff8a191336)))) (q (q (q (w 0x286c00189e3140e 0x40c7a385e88053 0x3bbc4f8408f999a 0xe6c04b8ccb03b2) (w 0x23bc00189e301ca 0x28dc2108ba6812f 0x3a242ce80d713e2 0x40c3438e6d0136)) (q (w 0x304c68888930746 0xbfc04b891103de 0xc4f1845b11de 0x25e1f68bd90e4a) (w 0x2e9a083c4ef1d8d 0x16744de8a37000e 0x205c79f81030a56 0x27c42b1858d1222))) (q (q (w 0x260c0488893020e 0xa43928bd9012e 0x281c22d81ff1432 0x23bc001899b13c6) (w 0x3ac45128df4800f 0x2f1c28081ca8053 0x22e428f8e0d069a 0x226c3bd87bb0b12)) (q (w 0x1b3c183861b1346 0x36d41ea83d70b4a 0x1bf42088aac8123 0xf422e88af1792) (w 0x6045ea88831742 0x1eec28f87a70f5a 0x3a406d84f71136 0x36d41eb83d50122))))) (q (q (q (q (w 0xc1c30d86cf0b4a 0x33147958d208123 0x24450d87250f22 0x26ec4c18c531222) (w 0x31450c88ef141a 0xaba048c00313c6 0x94c0b88d5f00e2 0x205c01488cb0606)) (q (w 0x286c2d2858d1222 0x278c0628a1911de 0x266c00380910006 0x1c4cd809107ce) (w 0x195427a86a48123 0xc1c13880d1199a 0x147c706409791de 0x2c2c52583a503ba))) (q (q (w 0x59422e877d0ef6 0x2444047809b128e 0x1cec4f18a0d012e 0x23bc4c183070006) (w 0x286430d82ff0d9e 0x23e00189e3018a 0x23bc0728d6f1221 0x23c50d40978e76)) (q (w 0x24ec39d80970436 0x2444f88a7f0e76 0x329a003c99b000e 0x29fc7df8a3d0e76) (w 0x16143e787c313e2 0x3b44cd89831596 0xc4f1803111de 0xc57389e2811f)))) (q (q (q (w 0x29fc39d89228123 0xf94048809793e2 0x266c00389d3011e 0xbfc77d801a800f) (w 0x7bc1d184148037 0x92c00d8a190952 0xf9409082ff06ba 0x23bc003812b1306)) (q (w 0x25c00189e31336 0x1c095898307ca 0x266c00189e311de 0x6e1e48db4800f) (w 0x2c2c51f8a6d143d 0x2f6a047c77d0ef6 0x21344208a451e92 0x5a46258e251686))) (q (q (w 0x3940f285a5011e 0x23e7c781250252 0x23c50d87171625 0x4ac4c18a0d1376) (w 0x278c47780071f1e 0x16247da40918006 0x246048803e812f 0x439c04dc3f501f9)) (q (w 0x8e42fc8c25008e 0x3b846e78ba8808f 0x136c1d7883b0176 0x17c404f8eff03da) (w 0x26ec02389fd0c82 0x8e464c89e308b6 0xfbc48c40479306 0xba441e83ab0dbe))))))) (q (q (q (q (q (q (w 0x38442d28983008e 0x2a1a023c1e513c6 0x286c068cbad1eee 0x2e92023ca19008e) (w 0x2dcc7278065084e 0x21f42c4848d039a 0x79436785a5038e 0x4ac24840fd871e)) (q (w 0x286c609830700a2 0x278c0f2857901fa 0x274c4dd8a0d0006 0x244447780070b0a) (w 0x73a028ca070122 0x439c369410383ca 0x2e2c291844b0856 0x304c22288930d0a))) (q (q (w 0x3332083c81707f2 0x41a0b0c05f14ee 0x28dc06b89fd0b3a 0x28344dd8103055a) (w 0x5844f1845b03ca 0x16144e98a1b1826 0x1c0018563008e 0x23bc4f880911222)) (q (w 0x6062c481d082e3 0xc4f18a0d1376 0x2f20e5c8ef000e 0x278c50689bb084e) (w 0x244447781e50006 0x41a05ec0070122 0x29da083c4451eee 0x190404f81cf875e)))) (q (q (q (w 0x2f406b810713fa 0x5c409481250396 0x304c0288983102e 0x274c2bc80fd1436) (w 0x24448880470b0a 0x27c42b18a0d1376 0x281c22d88ef000e 0x36ba023c00313c6)) (q (w 0x484420881f052a 0x162412981cd073a 0xf4c1e689830af2 0x26ec54985a5087a) (w 0xe3c47781e5141a 0xc4f180c51432 0x31dc2b44051800e 0x26ec4c1812b1d36))) (q (q (w 0x79400189e3141a 0x18e2048c00711de 0x24412983f90fc2 0xb641bd8293052a) (w 0x28642ce859f0b46 0x19fc00189e3018a 0x27e2c481cc8123 0x28344dd89830256)) (q (w 0xe3c0f2857913c6 0x2f64778003000e 0x294402c86b51b75 0x94c1fc8f190c72) (w 0x286c33f8091017a 0x278c0628a1900a2 0x11e4f880470006 0x1e2c3a58185003d))))) (q (q (q (q (w 0x286c7a485a9079a 0x2c2c3f68a0f0182 0x4943be87831306 0x25041f1812b0252) (w 0x26ec1c680e51f1e 0x278c0628a07141a 0x10fc46581e1199a 0x23bc02380030b3a)) (q (w 0x223c4dc401f800e 0x8e400f89111332 0x1674023872f0006 0x29b4297401f9432) (w 0x1df43bd8b0b147e 0x1a3c0668f4680a3 0x150c180843f15d6 0x232c02f81fb09ea))) (q (q (w 0x283c028894102d2 0x3947c7812b1306 0x23bc003891100f2 0x281c22d80470e5e) (w 0xc4f18a19018a 0x2664449401f803e 0x804174892b1e8e 0x1cbc11c801f19c2)) (q (w 0x7e0018a19008e 0x1e4072805102d1 0x1c00189e31222 0x30482d405191de) (w 0xe3c2d485ab103a 0x1e0c3f6877b14d2 0x1df458580e503ba 0x249471589fc80b3)))) (q (q (q (w 0x1c4c38884ef0ce6 0x1c8c61b83f9140e 0x2cc402c8a1b1522 0x11c50689bb0ef6) (w 0x39466589830b3a 0xc03c89e31222 0x1c00f838f11de 0x16ac2ca8c0680b3)) (q (w 0x22438940918b52 0x286c3918c3707f2 0xc0471280bb0122 0x49402f81fb09ea) (w 0x25040b181691196 0x11c50689bb00b2 0x39466589830b3a 0xc03c89e31222))) (q (q (w 0x1c00f838f11de 0x226609800e80b3 0x7a403189d31436 0x278c4c183070256) (w 0xe3c02388ef0006 0x1eb2048c007003e 0x2ee2068abf0536 0x1fb437786d11aaa)) (q (w 0x1dec3c18a4b14d2 0xcf205ec6cf0efa 0x2f7c63186e50562 0xfd405040c1925e) (w 0x3d2455f889c8143 0x224c05090d1052a 0x1d2c24684a10182 0x4840948b7313a6)))))) (q (q (q (q (q (w 0x2e9406b80ed01b6 0x28344dd816902ce 0xe3c37488ef07fe 0x1674048804703e2) (w 0x16a400f80070d9e 0x28600189e30b56 0x1bbc6aa881d0175 0x1e0c5258a690fda)) (q (w 0x16ac050877d0ef6 0x278c50689bb0d9e 0x1c00f838f0006 0xfe444787128143) (w 0x439c86840bb8e46 0x13d4062c2f315d6 0x28402f8ccd085e 0x23bc04880bb1436))) (q (q (w 0x11c02c81f10b3a 0x36c28f81828143 0x11bc15f8b0b1496 0xf446e18c050f92) (w 0xe3c183812b1daa 0x3040e740cd8d9e 0x35c07689d3102e 0x41e00383ff11de)) (q (w 0x2afc14f881d0f59 0x1f0453487ed03ba 0x1df43bd87831616 0x5c61c781651072) (w 0x20417c85610bc9 0x5c409080818646 0x16ac0668983020e 0x278c50689bb0b52)))) (q (q (q (w 0x167400f86e90006 0x13d402c81f1032e 0x2840f088cb008e 0x3120b8c00711de) (w 0x33402f8983085e 0x31e450d85a902e2 0x2840f088cb09ea 0xc4f18a0d03e2)) (q (w 0x7c023800711de 0x16602c81970b3a 0x2863678fff0ddd 0x2ec63c8b6b0121) (w 0x286c14a8be28123 0x94c8068455103e 0x287c3558a0700a2 0x28fc5348a6d14d6))) (q (q (w 0x4843be877b1616 0x332c64781691306 0x278c488807901ca 0xe3c02388ef0006) (w 0x14602c8007003e 0x1fb46d387c504cd 0x1df43c18b0b0f82 0xb1205dc38f02d2)) (q (w 0x2ab405580af097e 0x1f943f58a690eca 0xf4c3d5893f05c2 0x2ae36780cb079a) (w 0x232c08384211e8d 0xa540d8807b0156 0x1d0c3a587610f56 0x2ec06b80e901b6))))) (q (q (q (q (w 0x21f406583d3079a 0x1ba41ff8a0d1376 0x11c02881f1071e 0x16436589830d9e) (w 0x278c00388ef003e 0xebc217407b8006 0x202055c14921ce 0xa7c08f408183e2)) (q (w 0x1f0459e8a050666 0x2be1c78b0b1496 0x287c80185fd1559 0x1f9c41388ab103a) (w 0x31406b80ae818b 0x6a44e984fb0afa 0x2dc1d781c1102e 0x3d1c25080871dc2))) (q (q (w 0x13d418080ab0102 0x260c03d81e11196 0x278c4dd86cf0d96 0x7c1c788ef0006) (w 0x1440f88059000e 0x170c048407b808e 0x1c477807b1436 0x1a7a028c051008e)) (q (w 0x1bbc55686550ce6 0x3d2452288a51162 0x3944b980cb0e96 0x28344dd891100f2) (w 0x1940308059071e 0x3334180804709ea 0xc4f188ef00a2 0x18600f80070d9e)))) (q (q (q (w 0xbcc05585b70645 0x1b2c4c1806114ee 0x1c00f800313c6 0x333427a805f00b2) (w 0x1e02388ef00a2 0x23bc0288eef1999 0x1e02380071436 0x18a200fc38f0579)) (q (w 0x19f46f789ef0c06 0x22045b99057050a 0x123469982df0ad2 0x30342068deb0fa6) (w 0x28fc59887ed0b12 0x1dec3c18b0b1496 0x17c40f2838f0efa 0x393c13f8f82808f))) (q (q (w 0x3e442318a3f109a 0x59c51b877b0f0a 0x266c319800680a3 0x37b2030ca1900b3) (w 0x18746164045808a 0x1fc419880f71c86 0x301c32c829f0ee2 0x2ab44fd8f1b091a)) (q (w 0x200c45786ef145a 0x20ac5d0875b1496 0x116c41f882f104e 0x1c0ac8a0d1376) (w 0x1b3c00189e30b4a 0xe8c65f407b860e 0x1ec5038a2904ee 0x162402288cb09ca)))))))) (q (q (q (q (w 0x542898a1b0af2 0x5d409f89831bda 0x2bcc2c689110216 0x11600381f505fe) (w 0x14940d483b31471 0x1d40c3850b18ba 0x42c022807b8d42 0x1c2c6891103ea)) (q (w 0x20657389d2808b 0x266c00189e3008a 0x1ec0ba404580c2 0x16344e989110216) (w 0x1ee00381f50b0a 0x266c022812100c2 0x1862788b40808b 0x244408580f500f5))) (q (q (w 0x7d420a89d30736 0xdfc4cd82ff000e 0x2b9c02c8a19008a 0x52a022c00313c6) (w 0x3e7a02cc1df152a 0x31ec27080ef0daa 0x52c02c8ad70196 0xf442d281df071a)) (q (w 0x166212812f025a 0x1ee0f38aa90c15 0x1ff41948ab70901 0xf4422d8bdb0f76) (w 0xc1c4358baa810f 0x11fc51088068123 0x9243d088730c86 0x281c31e84530122)))) (q (q (q (w 0x17e4136821d010e 0x14242928433089e 0xff4167807f09b6 0xae40b98aeb14ee) (w 0x51c03a8061051a 0x1ec46583011682 0xc1c1a185a502b2 0x4b4090803107a2)) (q (w 0x8e40858425025e 0x16448881eb1432 0x278c2ea89bb141a 0x286c02283ff0006) (w 0xb7c7064061800e 0x1f445ed840b1756 0x182c42688410fde 0x1a8453b88cb03ce))) (q (q (w 0xe2c1c08c5d18c6 0xf442d2806106fe 0x8e40858425025e 0x16448881eb1432) (w 0xc4f189bb141a 0x1660038a1b008a 0x19c4195812f0f5d 0x22c4573875b084a)) (w 0x1641c78eb30b1a 0x1140038159060e 0x16600189e31436 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1761333),(2,16980418753),(3,16644243509),(5,14631420108),(6,436900842579329041),(7,1148541614937555101),(8,1139534415682797783),(9,100609676443681),(11,778584817371575149464630724529676515719234111232553459732),(12,171563034824164040804667458654726058591083395172888051938576506902),(13,57730893922596550892511257),(14,693328631907169929454030012421),(15,382498151756727243014353298984300678742036),(18,1139536065151549495),(19,128450877253388956818538501),(20,436900842579345425),(22,140202833797277),(24,8322211925),(26,2040039),(28,616559127149050268944202997793),(29,59243416400319521383055493),(31,138555108892701),(32,11812520072),(33,1135023666544517174),(34,136345951928373),(35,115603023236691092694945293487470007705527300898000809039243649028),(36,463926292795531286),(37,123159664394264),(40,11601851326022018003905713063947442415175295213576),(41,262472305868963649550681653276),(42,117108995416116),(43,567043641308738599251115827252),(44,1144050651303960629),(45,140203236565127),(46,103366375022644),(49,38388006751547119590703126),(52,1013427027905290373),(53,9731907719),(54,10268778631),(55,118209782014004),(56,9731907717),(57,10268778629),(58,10268844169),(60,1116978479695929377),(61,3579091724402914983953),(64,136353669718103),(65,1135030264285274176),(68,1148541614937514141),(70,21103644608683843855147266000799604756),(71,21103644623548494313357609015846346777),(73,1765453937969848326),(75,119688268305301608875089986),(76,1139536614907371733),(77,12282355862),(78,983009018435182895615164170244),(79,1393940870750534642504842722038115824266584086),(80,517250301749823222766139517874676651491356),(81,12953264180),(83,125905222566021),(86,1393940871747516479141375800033539079272562696),(87,1032479776197258502118721134612),(88,1135030265628328000),(89,100617260548231),(90,65968618528943205178475574864378011670),(93,1393940865599187889721348694366627921947328518),(94,382498484449131593350447798069839689908256),(95,314467903286721401288892317728),(96,5111716931694211457332210042044469),(97,1270064574820999191),(99,127008962437172),(100,462801633109047799366691630839095225425926),(101,38387896201692564689485856),(102,172884213733429152240591757023430844817424),(103,21104029996758603524979576041539805209),(104,140204713115805),(105,106115557081140),(111,314474552821352054828417941533),(112,1148513573028438068),(120,16979255381),(121,71282427402458384661454701247846359060),(125,7969714102104837242933),(126,172884213733461341704850207273174021087257),(128,86321663205428),(129,170158797820741757707318536198358858645524),(130,117107988783156),(132,86321931657268),(134,12282290311),(135,959350843269857414),(136,117108257234996),(137,86321663090740),(139,1008889889078911009),(140,117107988668468),(141,1031421082832273541),(145,122108259965018294549225535),(152,103915459944500),(153,959350843269783605),(154,6653432566276144093883673836847108),(155,7969714099905679753269),(157,140752589430941),(161,100615582834820),(162,1121512865716142134),(170,41408107677786795868889108),(171,124807321936022),(173,32154218092820564943392167222132992806042644660230),(176,1117012564891607049),(181,100616992293014),(182,274854728797776962301364633666),(187,1130498624762978356),(189,58035486799474759088373812),(192,1393940871747516498951740974603563707888975878),(196,1135033564162474081),(199,76169411036720840517574803),(200,1711473419906539573),(201,1139536612558299286),(202,1008906932918681652),(204,1441187619047448597),(205,138548733771828),(206,140200686117036),(207,139649050722388),(208,15237582622516415488022),(209,8523409190731657158866),(210,4685936918815461326880),(211,12752183431),(214,1144040764558966957),(215,1144052858045317217),(217,2150190460838805019495259122638869),(218,1139534415414354077),(219,136902083575872),(220,80274080735364),(221,139100503253044),(222,9408699751442496397364),(223,58658757074719537222296114013885497348),(226,1035927981665927332),(227,38387896242242555669504032),(230,1182071540700742933386845876225243530068697110),(231,1117012564892598417),(254,15101075508),(260,1153045212618539165),(262,8301827550826086908040),(266,9150566931600635600977),(267,103366039732276),(272,104465886789684),(273,1315079681447600149),(274,1315106070263595045),(276,97867541938228),(277,11611185285),(278,15369347237),(279,11074052148),(280,15369281588),(281,15369281669),(282,95118292983860),(283,1148543813490868276),(284,139104865665236),(286,1540300898059345987),(291,886453928013460644046087569414),(293,12282355879),(294,11745419399),(295,15503581351),(297,15503646887),(298,15503515783),(299,138546787024920),(300,6752287544433007804552),(303,106115557187636),(304,106115557072948),(306,846774597487591476),(308,9445849982156433662112),(310,96768164659336),(311,11812520100),(313,11141415048),(314,125909249589300),(315,11812503688),(316,671110017394835484),(317,140203236532439),(318,7707625164623922361790234163109941),(321,103365100077108),(325,14227914836),(328,106115556941876),(329,12483674284),(331,12282388532),(334,10330469431197724491796),(336,3969679664935341329451999059053977205815590958),(338,88514981232656),(339,12819341489),(340,16980377696),(341,16912449632),(342,20937876489859058136802284616439480328),(343,9798992004),(346,138554371768461),(349,5030569960303120003857050715291673),(352,945824577910286261933985595408),(356,1013396237553074312),(358,127008962699471),(361,28412966809694823700963348),(362,8191061518541202309268),(363,959348643239198744),(364,140203236507823),(365,116558702551137),(370,12953460911),(372,1450159),(374,16711688349),(375,5152286701149666038394332898271368),(376,12953460909),(378,1450157),(379,2576175538225075417860921795027005),(382,11610947636),(383,1581233),(384,1450129),(392,9445881521648483180752),(394,12550823988),(395,103916399468596),(402,31435871731111196889497625),(407,4095636594410358448172),(411,136349911621717),(412,139100906020916),(415,139100905775156),(420,8191223667918795579534),(424,122056328028307),(426,7047507517102942773384),(432,139098489757833),(433,589390163516779758046256718972248668733462),(434,9408852906269715611783),(435,1139540463466283172),(436,126941712344346214680379418),(438,119687567144357779625836561),(440,9445773393467460591684),(442,8302007697010741805108),(445,140203706269883),(446,127008761372807),(452,100616455241864),(456,14905446628856040898589),(459,13134550210371207331845),(464,103366375276596),(467,100615381483572),(468,103915527053364),(470,100616321007668),(471,136349240926345),(472,123709353599129),(476,119860929085644),(477,97868145918004),(478,76169411045731338307141684),(480,139100905914420),(481,100615448461398),(496,12953575596),(497,19647332235236435579535368),(504,140200551833772),(505,125904618725428),(512,1261043631469527057),(519,118761551454356),(521,103364361756724),(530,38386973832963681350492182),(532,136903560691836),(534,109411205955716),(535,1013396237553041541),(539,1585320401457242144),(542,314474552489441271389002047513),(543,139103322226833),(550,116561924366468),(551,125358017388676),(566,2576128489249363464843607927070744),(567,26296424243129542303227924),(571,124807187562548),(573,963856090553655382),(582,15053020595190753755202),(585,124805576818740),(586,118208037281844),(587,959370087005102132),(590,125905692573832),(591,9408839379524223475862),(593,851280946833703076),(594,484582695638971730457588180224453869322289),(596,136349911851105),(602,140204712501300),(608,84122572824711),(610,4259615214474626482376950595803867541219426348),(611,68916630976868549806759988),(613,118761551192116),(618,7241082702925541322189292259483673),(619,106115557154868),(627,262472305868950137102397882384),(648,26297272838396777641328665),(652,11611185204),(654,8449586183988720205876),(655,114859316620756203868667949),(662,90169886793780),(664,959364588843016244),(669,959370085729984564),(685,5839167565),(693,90170222338100),(694,140202833617053),(695,103366039478324),(696,11437445230550092996630),(697,100616522317956),(698,1144014920800567422),(715,11007041669),(716,1148544913942134836),(726,108210962388052657274740804),(727,1139500876215558196),(730,1148541614735728785),(736,38387896246749454301323311),(738,11745394824),(741,1148554259388358860),(744,1148557006153965620),(745,138555176239228),(750,1117016417277452492),(752,136904499511396),(755,1153045214095122592),(756,1153045214564425873),(757,1148541614534819993),(761,1031441424602669108),(763,15436906723),(765,140202162446388),(768,1031444175731146949),(770,17614360242809067532637432951517421589),(771,2341937568904152678801177276535323497832916156355015352348),(773,1585320401457127441),(775,139104865788030),(776,139102516387892),(789,314466089639638480372145266710),(794,125906363514932),(799,1008892088639037473),(802,3837359664329499344904),(804,1031422181739896884),(806,38388006954236044213231703),(809,38388006882169101574660118),(813,1639370194458083372),(814,1639378441399271468),(821,120411020501140),(824,11363757335096324431892),(829,1648378493358686254),(837,1148544913740849359),(841,124832438029156795909070902),(843,1013428127953821748),(845,1148544913942257870),(848,84122438541365),(857,1927607717301207090),(859,15504023725),(864,9224331408041292513412),(865,117108525670452),(867,959364588171894836),(869,38388006882169101775986713),(872,14093884498193162969135),(876,140754602877100),(880,1148541614467678398),(883,959351393092788276),(889,136901412503606),(895,63473212974266446591045718230008610878),(898,140754468323380),(899,125906699345972),(901,140204713033943),(902,118211795427380),(903,1148557008570081332),(905,140202833707198),(906,1585320400987480096),(908,10330559522983360274449),(912,1603340847884836949),(915,4685864854624353656887),(917,138553968984161),(918,1261043631469543441),(927,7969961801733610037300),(928,16711852185),(930,2040001),(931,138552693456993),(932,129659803073003585993244677),(933,1823994134176776196),(934,1842008532686258180),(935,1144053407936053374),(937,1031448573777313925),(939,1769972931565568044),(940,16711950489),(941,3547445),(943,3318029),(945,1031424930250530868),(947,3547409),(948,103366039601204),(949,136353669718045),(950,3252501),(959,3449113),(961,3514649),(962,3547417),(963,3186971),(966,3350811),(967,19949084011750378711433225),(970,3252517),(973,9335183005420361007156),(974,3252519),(976,3350823),(977,8449563661041774395524),(978,14352044320389790793794),(979,1783483730447679532),(980,14499618272979467206722),(981,1819512527466643500),(982,1842030525603495980),(987,122105418783589787157012497),(988,14794766178158820032578),(991,9408839381174766108724),(997,3137847),(1000,3547447),(1001,14942340130748496445506),(1002,136903559790678),(1003,68623971457932995598547970588594946110),(1004,9408870920118334431284),(1009,959370086669557812),(1015,3547457),(1018,5608481308422950846488),(1024,3449161),(1025,3481929),(1026,1616849446199934984),(1029,1148513574035103796),(1030,15237402456538739040278),(1031,138555176222744),(1033,139103322153113),(1034,3800484190580992565273),(1035,117110270566547),(1036,103364630306868),(1038,115464222261430136812830767),(1044,4611978784842451255318),(1046,1116984526607818884),(1054,1523889),(1060,3514721),(1061,1117016417613045964),(1064,127008962674740),(1065,963850593599782998),(1067,3416421),(1072,1616849445528829960),(1074,3449191),(1075,3481959),(1076,126457864577158),(1079,125908377247908),(1083,9408870925616228466740),(1086,423386195876323335),(1087,123709488275652),(1094,1013427027099984005),(1095,1153045214564819101),(1097,136354073264332),(1098,1116993323170717828),(1099,136903492861976),(1100,262469585527588075255755751428),(1102,37783433354935644885319712),(1104,3992318007128340062201930750295545948561506370),(1105,125908376657972),(1115,8301741982433502363700),(1118,7969952807179208827016),(1124,38387453493357689371549721),(1129,139103590686884),(1130,117110606028852),(1131,140200685862964),(1134,548888),(1135,1135012671898640540),(1142,1531279404348096532),(1146,307041169597786376019986890780),(1147,1148524020133584948),(1148,103366643712052),(1152,9408969986661927780404),(1162,8449568138800999235717),(1163,1540282755446136839),(1165,139101174472756),(1166,125909249400884),(1167,968391031027638324),(1168,84122438541444),(1171,959367336212602932),(1172,140754468438189),(1174,13134550210374361849892),(1177,1121513969188003924),(1178,9298118361792853803060),(1179,127008962355252),(1180,972894631594532916),(1182,140200014872726),(1183,8194885799888424430850827299790865),(1186,1153047412446986404),(1190,140752589668497),(1191,842263300809064500),(1192,1031432077814431796),(1193,10268893316),(1194,15385156547615750807578),(1195,11007041672),(1196,136903425425472),(1198,127008962683013),(1199,38386973832963681350492185),(1202,15089999660526313381934),(1203,824257148368265269),(1205,8449581681490282053765),(1206,7969682573057946550336),(1208,1491011),(1216,1013427027301343385),(1235,129757741613108),(1240,2576175535807150023190463012913176),(1241,1396149423549374502),(1242,103367843486942513972305945),(1243,138555176222816),(1246,136349240836228),(1250,16711950549),(1256,123622995615119366364069913),(1264,348491184375758212094174777731960084267016),(1266,136903559970902),(1277,14093884496543895789647),(1291,1540300898462031959),(1300,15503581320),(1302,1720444885033271358),(1303,1540300897656692758),(1304,69219341880469543971930260),(1306,28412966809682178847457300),(1307,28412966809682178847457288),(1309,837766298922442804),(1311,3383639),(1312,140754602811564),(1313,3383607),(1317,3416445),(1318,4516380041379105864276142906638129327247818784),(1324,14362550358),(1325,13023973324872827199510),(1326,12655038443398636167190),(1327,138552828133500),(1328,1035927980860309638),(1329,140203236188338),(1332,3383679),(1337,16980295766),(1338,15503999151),(1339,119857304707208),(1340,11611177096),(1341,140200014692484),(1345,7859020123015071555636),(1346,77077507516135194125549774),(1349,3137889),(1351,6457112610508662448260),(1352,17114652897),(1353,38388006895679900658098201),(1355,240188780329896536974230421536),(1356,8449563652245077270580),(1357,837766298721116212),(1359,1017933926738911284),(1360,1031421082832273460),(1361,3416405),(1369,819740902477799478),(1370,1720444885033402430),(1374,14093884498192558989367),(1375,1837528577726857282),(1378,38386973832963681350451225),(1380,5903647236803349594165),(1382,5839167517),(1384,136903425753172),(1385,16980385985),(1391,262470492037476332793191841836),(1395,6510272597),(1397,936844940499099784),(1400,1008892086827352149),(1403,3449175),(1404,1720506464261365885),(1405,1612345298226176038),(1407,125358352932996),(1409,1540282755446136851),(1412,136349911851093),(1413,3416373),(1416,2793781),(1419,38387232159456451411697686),(1427,1135023664531251224),(1430,8301994186211859808392),(1432,3383655),(1434,1720444883154198590),(1435,116010759012502),(1439,1144000075715813473),(1442,1148544913069760644),(1445,309517653216830649460676886550),(1447,11437553318590417354790),(1448,1855518784765788192),(1451,954848891298914388),(1455,3137879),(1456,31435650401713008196976648),(1457,31435650401713008331194376),(1460,968389378672681031),(1467,1855551774141546556),(1468,1387141674270367780),(1469,140751448563901),(1471,57430728741723228793978967),(1472,1121519466880598168),(1474,15053115181229429940290),(1478,11806488200064608370720),(1480,314473646274736963220564008998),(1483,4095636594410358423596),(1487,6936898554770341732061924385153049),(1488,3514711),(1494,17114833101),(1495,117661570228358),(1503,1148556458747240655),(1504,124825649627337670324174870),(1506,29319919505397767626555414),(1512,9445868003702573760684),(1513,96717644530288697423372305),(1514,1787965337157812228),(1515,116561924366471),(1517,15237582618667923464254),(1519,986376289861664908),(1520,963886876879233110),(1523,16711868629),(1524,1261090910939324436),(1525,3800277004653611393031),(1530,140754200305877),(1537,1148538315999994006),(1539,14610298737421724516418),(1542,96718677692073663508422681),(1543,628945781760990156851004973196),(1544,141303955308668),(1545,140202431127709),(1547,2089209),(1552,2072825),(1555,15237582613718174720022),(1557,15237582613718174720038),(1559,104465886683271),(1561,436896997912608790),(1566,16711868569),(1573,1002816059063645395572853194758),(1577,37782510923150869070585881),(1580,2040033),(1581,1126024165952250003),(1582,959370085461631123),(1585,986391683225854100),(1588,1117010917370028164),(1590,9445746381770133455005),(1593,314470321470415540720478142508),(1595,122408351399434524182560834),(1600,2924825),(1602,972865490711134341),(1604,1031448573710205077),(1610,1013431976379195542),(1612,118761551274131),(1621,307041169597786374370585231388),(1624,77379960255388397843382447),(1637,26296350433634148407255060),(1638,136349105725449),(1639,46525130010744942251767831228198420505),(1642,11806479192864682352657),(1646,14942159951025246642182),(1649,14647012062339038109700),(1652,4685968444562810036279),(1653,139102919516317),(1658,1396149973036507155),(1662,307041168527758110209454997532),(1667,136354408882380),(1670,14094708658021262041135),(1671,127001042673703),(1676,136353871487108),(1677,1720444884831576111),(1678,1720444882952527919),(1682,63473212966837899587181743815665393708),(1683,1639378441399271473),(1687,11252991316006586122306),(1688,1396146124343336982),(1691,13208337187768711766095),(1700,13134550210374361849933),(1701,948300458099523999769880616984),(1705,1148555359436914878),(1706,11806488233050628382752),(1707,207993875794555024665588318212),(1708,108312969494662),(1709,12101532540045589946385),(1710,1040449725517127830),(1713,14094442976435948740702),(1715,14093884496543492988990),(1717,1720444884026351671),(1719,17181450397),(1722,136904230830144),(1726,1116978477883990077),(1732,31435023095294520595759112),(1733,12101532542244747419653),(1738,589329277375936477927898816520),(1740,11806353092076257116189),(1748,122408425186410819356295234),(1750,119688342092277903713206338),(1751,58488567378209363114481932416573603872),(1764,7564011834922329342097),(1765,2555893127110045134513300061126722),(1768,1153027620231053345),(1770,15053020599039514230850),(1772,13134644787616005505101),(1773,130307430326404),(1774,886471457437845056170932953120),(1775,1477290084553752584),(1776,11437445232199360462895),(1778,3456759802610970293228846808983953707041439748),(1782,136349710737540),(1783,14020088513050138124341),(1786,1585320401456799761),(1787,123314344747334449559617602),(1788,25388807397082652290990086),(1790,139104932864215),(1795,14647106643980540108804),(1800,38387195238940657437827097),(1803,136354475253845),(1810,1787965337627672585),(1815,129757876101284),(1824,2150158273491163044391430960373764),(1827,17114833118),(1828,136901412487222),(1829,3800484189481279455252),(1831,15089733919008555704326),(1833,1927610467892314174),(1846,140754602934447),(1848,2535563673064559194516768942309420),(1849,118209782268051),(1851,1153061709118496990),(1858,2576128491667288936085707345477676),(1859,968379483134885942),(1863,114859759342613973703311405),(1872,314473646274561299195126587417),(1874,1040453574143393927),(1875,16711950551),(1877,139103590695076),(1879,1139535514053419196),(1880,1261061223655587857),(1881,115457101809195093984813111),(1889,11806479192865823236121),(1892,118761551200403),(1894,8032705751221024314995692940820509),(1896,11437553318590417354774),(1902,38387453493361538668937248),(1904,7563957791726800871560),(1909,123709488275639),(1910,8302007697010741919892),(1911,17114603665),(1916,1013428675696337044),(1919,141574580437472461531079393264546506604569),(1922,11806479192865823432736),(1923,11438305440071300866067),(1924,15237433991081509568534),(1927,1031441423663267973),(1929,77078319199902630703136940),(1939,1585320401457225760),(1942,1720444882952609847),(1946,1126026365982359730),(1947,876630),(1949,3800484194429417340950),(1955,136354543165644),(1958,4686022490505305563183),(1960,172884213794315999365151217887529065201710),(1961,1013431976379195590),(1966,16711876801),(1971,1540287703248683030),(1977,119311306506264),(1979,140204377366732),(1984,1116979029519540358),(1986,30830043577577798159613956),(1990,1134986279256858705),(1991,31133049881308641494245398),(2004,954848886466486293),(2007,32644834507279762436161544),(2010,119687567288493311217205314),(2013,1008906931979452512),(2018,21104029996757999467943174895263260718),(2027,123315045764145495258267714),(2038,2535563670948496279326200072478766),(2039,11843381709105365966910),(2041,11806353092076257017881),(2046,139103724937380),(2052,1531279404482338836),(2055,14020088513049668362285),(2057,1711436585125814331),(2058,14093884496544365289527),(2072,140203236565190),(2080,106113677393948),(2096,14905446628856040955950),(2104,88520954478620),(2117,12819292332),(2139,46246947236024010383204373),(2140,1035951066040688711),(2142,15089819494548301324294),(2161,100617260753062),(2163,136351724003460),(2167,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721090 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1862d28fef1b31 0x94c1ad89670711 0x24607f810e810f 0x2e40ba80ab812a) (w 0x232c26d81f300ea 0x102430585db05ba 0x16945ed87e51082 0x64c4fe40b79436)) (q (w 0xd7411f8b3115f6 0x2440ba40b9827e 0x182c46581f300ea 0xd7408680b91082) (w 0x21c50380b70792 0x16344e98a19027e 0x1140ef838d159a 0xc4f18a1b0b4a))) (q (q (w 0x2de00380591306 0x4fc0f588171591 0x278c57389d30216 0x1c02c89830006) (w 0xbba02cc0b71222 0x3ddc72340b787ea 0x16401fc03f175a 0x4fc53c893c8173)) (q (w 0x29ec49e80730456 0x1edc20640c5827e 0x3c1a072c38f1e0a 0x381c07b85031ece) (w 0x2c2c3388b790042 0x1f943f38a43147e 0x1f4c3b6879d01ca 0x168c2cf838f1f6a)))) (q (q (q (w 0x39603a8a768043 0x2de458189171bf1 0x21043ad8a3f0ce2 0x232c01085db109a) (w 0x304c10a858901ca 0x56450689bb0a26 0x2e44888059000e 0x11400189e3071e)) (q (w 0x3be2c289d28043 0x1640688a190042 0x864c180b91222 0x1c0728c130101) (w 0x2e448889e300b2 0x840f388cb0006 0x3140034021808a 0x5e2010c02100b2))) (q (q (w 0x83c6f6896d0122 0x266c4f8888d0aae 0x1662c989d2808b 0x2b4c4888a19008a) (w 0x266c01089f1000e 0x27c44cd873b1ade 0x1cc6f640458042 0x5e205cc1790123)) (q (w 0xc0403a820d0156 0x17aa055c1f70aae 0x7dc2ab872304d2 0x2ac0e185e4818b) (w 0x13d41808075041a 0x286c06f81db1196 0x7dc4098a19018a 0x155c0228983141a))))) (q (q (q (q (w 0x2ae003802113e2 0x3d1c5ef85dd0bc9 0x80c2ab80690066 0x1a82019c10b1302) (w 0xcc6f68b2d1932 0x1c01089f10aae 0x1862019c0ab1222 0x8b4331826317ae)) (q (w 0x2c448044069893a 0xb52055c0310ce2 0x35c2e1800f0316 0xa4c03489fd0156) (w 0x39b45489071093e 0x286c39185c3111e 0x26ec003815908da 0x244401089f1141a))) (q (q (w 0xc44c180450b26 0xc4f1803313a6 0x98c05389fc801f 0x4846f6813d0092) (w 0x39b45488a07001e 0x11b450d87230b86 0x27c44dd800702b2 0xc4f18a0d0042)) (q (w 0xcc4e98983008a 0x3c1a886a0801f 0x286c2e185931222 0x26ec003815908da) (w 0x260c0228031141a 0x844f8803313a6 0x22f2007c00313c6 0x155c0fb8ef90266)))) (q (q (q (w 0x1c007802113e2 0x8b472589fc8067 0x422c17a826d043a 0x5d47c0810d06ba) (w 0x2b3483890b71222 0xcc4e984fb0042 0x1c0078087140e 0x3c09f800313c6)) (q (w 0x218457d4045800e 0x28c44fe84390c82 0x2cdc1ac823f2116 0x61c7c080d50d76) (w 0x8456690711222 0x1b402f803313a6 0x21c503845b0636 0x3c02286a10272))) (q (q (w 0x1e00189e3000e 0x266a007c9450f45 0x2822010ca1915a6 0x238a019c8e918a6) (w 0x4dc07d404594b2 0x42c2ac808783d6 0x21e0858086814f 0x185a055c14f055d)) (q (w 0x316119844b02ae 0x30cc5e28e4f1bed 0xc1c09582d317d6 0x2fac06d818081a3) (w 0x7941c783071996 0x37e39c820881ab 0x191c0c88bc11135 0x16a40f080cc81eb)))))) (q (q (q (q (q (w 0x33609586cb00c6 0xaba07dcbe113b1 0x29ec0a78a7b0292 0xfac1788c6c81ff) (w 0x5144704107833a 0x1ce408380de8217 0xc3a2898e81bf 0x11ec4f24107800e)) (q (w 0x47e0018007021f 0x71a067c589019d 0x2fa409141338b4e 0x15e43e98017003e) (w 0x4cc067838f0b12 0x4d200bc6cf03ca 0x139449f87e91002 0x1fc5ef8a76803f))) (q (q (w 0x23040f6807f80e2 0x389401e8853003e 0x123460387f31c9e 0x15e40d987d30f4a) (w 0x47c40b838f0b12 0x35c36781e50266 0x25dc00b80db01d2 0x27944e38107019e)) (q (w 0x277c003803513ba 0x276200bc003134a 0x271c0038017138a 0x305c4f340178006) (w 0x1c0018017003f 0x17a457c86a2802f 0x1c6446084f50602 0x2bc482877d1156)))) (q (q (q (w 0x1cd407686cf0b26 0x2794289810701f6 0x7c00b80070006 0x1a00bc0070006) (w 0x1cdc4ce401f8d8a 0x1c00f80af8e52 0x6845cf8f08819f 0x3742076c5a5147e)) (q (w 0x3ee2378ccb0792 0x107c20b801b2081 0x6200dc37f0736 0x1dec3dd87d1115e) (w 0x3b441788271742 0x16947a6812b136a 0x9640b540198d9e 0x2de1808277016e))) (q (q (w 0x2dc076c0710371 0x41e03f82ae816f 0x22ec15280b7029e 0x2da08fc8fd102e) (w 0x47c15281150156 0x47e47e88171176 0x264c1e480c50d81 0x19045348bdb1ac6)) (q (w 0x2f145b188410242 0x19c0f184e51bea 0xd44ca845b0b4a 0x116c00c896f023e) (w 0x26544cb89890006 0x267c2c68007006a 0x1cdc4c68991002e 0x33c003801f0e3a))))) (q (q (q (q (w 0x3ec1768fa88033 0x1c00b82ff0036 0x240c1cd80fa8037 0x6c4eb80df1f52) (w 0xbfc2aa893312ea 0x1cd400b80031eba 0x2fd44c6401b800e 0x33c00c87350036)) (q (w 0x1cdc0414019800e 0x64078801f0e6a 0x233200cc017000e 0x6e02f806714ee) (w 0x3540f2857901a1 0x282c50a89f508b6 0x2d404b40c592e2 0x79460687e90efe))) (q (q (w 0x6fc3224097871e 0x1fe424684dd0e2a 0x2d60748e4f02ba 0x33e4c2895f136d) (w 0x27ac4be80330199 0x33c01a81591406 0x6400f87290e6a 0x18a019c007002e)) (q (w 0x15e407e40638256 0x25c4031897f12f2 0x7c3948735019e 0xcc00c8007002e) (w 0x27b406689788067 0x33c01981e503ae 0x7c39a87290032 0x261a019c007002e)))) (q (q (q (w 0xd40198c11018a 0x7c39a871d0032 0x2da019c017000e 0x48446681ed102e) (w 0x79452f8a35001a 0x23d2031c9130b4a 0x1445e2801b0ace 0x26fc50880311866)) (q (w 0x6e489845b0b4a 0x56c68e8b5f142d 0x1f9442090610816 0x48c5ed81a5017e) (w 0x36c074874b0242 0x6c2d281e510fa 0x79422d808f00c6 0x26dc5048a11137e))) (q (q (w 0x1c7400c80350006 0x5c00f87350e52 0x1b0200dc0070066 0xd643a586b9002a) (w 0x73409081250246 0x15e443e85890792 0x280c4f585a5087a 0x1461c78035135e)) (q (w 0x28fc534823d1a49 0xcb414987bb052a 0xd7418283190496 0x169451a812106b2) (w 0x37bc14d82c080c7 0x1fbc52588af081a 0x20bc4138ba101ea 0x14d451b802908fa))))))) (q (q (q (q (q (q (w 0x1b3c1c783ff178a 0x169421e83cd08b6 0x8ac0178276811f 0x1b04292883d0526) (w 0x1ae435f83190496 0x23c090835906ba 0x16241e4806301ae 0xe3c2d28579087a)) (q (w 0x6c028845b0d9e 0x6400f87350066 0x2f2031c017000e 0x23e51a81630b56) (w 0x17c0f680c114ed 0x2f439681671186 0x241c1ff859d0b56 0x27b404780d71f1e))) (q (q (w 0x3061c7845b1352 0x403c7dd891513d1 0x1e9c0918a4b1186 0x1d2c413805f00ce) (w 0x28dc1e983cd17aa 0x30405f887d0a6a 0x241c04780e901b6 0x26a422d86cf1f1e)) (q (w 0x2272047c38f13da 0x1d2c60381230956 0x2f40b480651c4a 0x19636785a90b56) (w 0xf340918cdd0175 0xe3c03280bf07a6 0x2fc5c2889c80cb 0x3a4727874b0246)))) (q (q (q (w 0x484092812900ca 0x18c4d489ed011e 0x7c39a872900a2 0xe3c0038033002e) (w 0x2e0400d86cf0032 0x7c39a81590006 0x54157401b800e 0x3eec08a807e80a3)) (q (w 0x45c5c08817016e 0xcc0e981590c7e 0x1c7400d81e50006 0x64003801f0e6a) (w 0x28040238eb08037 0x1b042cb8753119e 0x67c1ac81570d72 0x3a40f28c330af2))) (q (q (w 0xd4505810301b6 0x16144eb80970792 0x27d450a8c110066 0x1c7400d89c30e6a) (w 0x5c00c8007003e 0xab47878a00808f 0x7942cb88cf00ce 0x35c2c2819f13ae)) (q (w 0x18e4e18a150206 0x282c0318575008d 0x6c60889f5006a 0x7c38e87350066) (w 0x27c00b80070032 0x15e41c78a151386 0x1cd44fa81e51822 0x7c38e801b0032))))) (q (q (q (q (w 0x233a019c017000e 0x2b4006805f12ae 0x16140cf8a151386 0x6042c480b50b12) (w 0x15e401981250252 0x28542c281e508b6 0x30444e189f51416 0x7c38e87350036)) (q (w 0x5c00380350032 0x214607869c802f 0x6614382fb0cc6 0xd447487411399) (w 0x23f200dc007002e 0x156404380338b1a 0x1c39b80af11b6 0x1c4ac86c5002e))) (q (q (w 0xcb46fc8b78808f 0x5c4074063860e 0x18a032c0070e52 0x2f6c096812f0f76) (w 0x16341c783d1084a 0xc00b80450b4a 0x236405388fa80c7 0x5c003858d00c6)) (q (w 0x1fc3a088f280ff 0x11c00f8065000e 0x14203fc0170036 0xccc18580f7029e) (w 0xa7c28f876f0246 0x9f456f87b90fa6 0x27ec40e8a2d0af2 0x292c45786ef0b12)))) (q (q (q (w 0x209c5d087ef0eb6 0x16941c788dd105e 0x1b3c0018017008a 0x74c05b811680a3) (w 0x4cc63b8122810f 0x14d40908087017e 0x169422d85d5142e 0x15e430340878d9e)) (q (w 0x292c43388af0b12 0x209c4158ba100a2 0x16344688817010e 0x1fc3a088eb11e6) (w 0x237400f8065071e 0x114023801b000e 0x2b4200fc003002e 0x7c4eb810b00c6))) (q (q (w 0x1c00b801b008e 0xaba00dc007182e 0x2714025401f9d92 0x6c0038003002e) (w 0x1463ac88e0808f 0x1c00d804b008e 0x11200dc003002e 0x6c001801715ce)) (q (w 0x6c62c804a8037 0xe00b80070006 0xd0c4b881d901e5 0x5e1258356800f) (w 0x5a200dcd0d1f09 0x9ba023c06703c6 0x33ac0da40638602 0x1fe39d813a80cb)))))) (q (q (q (q (q (w 0x18e11f8063119d 0x1f4a008c5490021 0x162c2bd8da9086e 0x16247eb408783be) (w 0x2262e18088811f 0x13a42df83111ced 0x39204bc7230d36 0x2b9c4c6409f9826)) (q (w 0x2b63139014814f 0x2be2c7857d0dfd 0x2a05ac4670771 0x3aaa05bcc631b92) (w 0x2ee00182310926 0x2f6001833f0ded 0x66c00181110175 0xc54f40bb8006))) (q (q (w 0x29d413a86010526 0xc2fa8937059a 0x1664285842c817f 0xc02d903112ba) (w 0x24d429682ae80b7 0x228c1378277009e 0x306001823105fe 0xba4126806b1541)) (q (w 0x41415740c58006 0xa5c03786350be6 0x2f9c50c40cd8006 0x3467b986c8819f) (w 0x35629480bb11de 0x2cd42c5809d180d 0x3640718a690efe 0x366404687e50fd2)))) (q (q (q (w 0x2f437b891106fe 0x3aac50386b5034a 0x7941e8865f017e 0x25c41188a0d1336) (w 0x1c3c50d8003019a 0xc0668be71306 0x33608c896a817b 0x1406780bd01a9)) (q (w 0x2644f840bd819e 0x2660678be7017a 0x4141748a9b1379 0x18d42f983c10672) (w 0x38444c182970e0e 0x281a05ec0030462 0xc11880bd1ffa 0xc11888d2817b))) (q (q (w 0x23bc05e89f1019f 0x286404c89e30176 0x144cd8a190c1e 0x43449a40059432) (w 0xa5c38386350946 0x174a05ec0030462 0x26dc01a8a091c22 0x354060899c81ab)) (q (w 0x2644f280bd130a 0x26600280bb11e2 0x1604c8c210009 0x2a3a04cc0030e19) (w 0x9bc0e282770422 0xbfc39d85e71146 0xc04c8231017e 0xfcc48e83c48177))))) (q (q (q (q (w 0xc0fe40bd8006 0x3560018a828183 0x36e31e84db1bbd 0x124c14183150179) (w 0x1437482310d8e 0x23bc00180a30222 0x112c038803a817b 0x6414980c5055e)) (q (w 0x1b0c24a894f03da 0x33200cc0030462 0x1b443d5403b8006 0x29a43e98d551d1e) (w 0x1ff42c487ef1496 0x356c2d088070ffe 0x11c6ab802316c2 0x644658ccd09ca))) (q (q (w 0xd0c4b88513024e 0x4cc1e886fb141a 0x2fc50386cf03ca 0xc48880bd000a) (w 0x37e00c8ccc819b 0x1bec05f80cd02ce 0x33648880bd03ca 0x2cd46aa8e8f1ce1)) (q (w 0x292c53487ed0da2 0x3343be877b0f06 0xf44506834312e2 0x281c36781e50266) (w 0x33605e8005017e 0x2cd420385891fd9 0xb7c3ab809281cb 0x2e346aa8cd5003a)))) (q (q (q (w 0x405200ec7ef0ece 0x201c45884810c3e 0x11c6ab8023003a 0x644658ccd09ca) (w 0xd0c4b88513024e 0x79409986fb141a 0x1405f8a070d9e 0xc0668911017a)) (q (w 0x2fc06f80bc8033 0x640b3401d8df6 0x244400e80bd03ca 0x1fb436880e48033) (w 0x4cc3bd878314d2 0x163400c401d8d9e 0x7941e8873d003a 0xd0c4b886e907fe))) (q (q (w 0x2fc50380bd141a 0x664f880050df6 0x3464683834900ed 0xa341f48a3b05a2) (w 0x71413788a304ee 0xd0c00c899b05fe 0x8c443780bd02b2 0x224a00cc003017e)) (q (w 0x1f6460989bd00ae 0x1b0c4a7883d092a 0x21bc2e585071222 0x2a8200ec0030462) (w 0xc02f8ccd0602 0x142c6801c8047 0x664f880191436 0x9a00ec1211929)))))))) (q (q (q (q (q (q (q (w 0x10cc06b829f0546 0x1484262874d0046 0x2afc11f824510fe 0x2d2c1a785810b2a) (w 0x290c5348cf5003a 0x19d433b87e50fd6 0xf4475084070196 0x28344b885f90d9e)) (q (w 0x21bc42585490a0e 0x2f40ac80790462 0xd0c05d899b072a 0x6434b8911000a) (w 0xc4f180bf140e 0x21a45bd853a803b 0x1b841b28f53137a 0x212c00e8a1b0e46))) (q (q (w 0x141c118886f017e 0x278c00c85490076 0x13e449c40198006 0x59c3bd8a3f0a66) (w 0x2444361866b02c2 0x7940ac85290ac6 0x7600189f10256 0x16c503845b0b1a)) (q (w 0x640028a931436 0x152013c9f1017a 0x20b4137403b8006 0xec17f88a304ee) (w 0x11e4cd80030462 0x318c0b04027804e 0x1dec203816706fe 0xf4440681f10fca)))) (q (q (q (w 0x15600186c30256 0x15602a80891435 0x286a02bc80d16a1 0x16e1e483d10e26) (w 0x4ac02a8d7d00ad 0x14ec63181ce80ab 0x28203bc0030d86 0x16ac2d4807706fe)) (q (w 0x75c0448a1b0ca6 0x144c02a81d300f2 0x28340ac834312e2 0x1cb4465889b0baa) (w 0x4ac22d880d0ef6 0x16c05e8019000a 0xc013823110de 0x26f412a863a8127))) (q (q (w 0x2d2c229837f0a76 0x156001812b00aa 0x20343fe80530901 0x93c011863d08a6) (w 0x253403b86910752 0x78403c81d71196 0x16ac2d4805503a6 0x286c21986530b3a)) (q (w 0x257404b86170caa 0x24c50385f51c5e 0x14289886f00b6 0x8c40ac834312e2) (w 0x2f400c812b141a 0x11c00180270baa 0x228c02782ae8033 0x30ba013c27704de))))) (q (q (q (q (w 0x4341378273054e 0xec17f8026808f 0x26f2013c0030462 0x1c1c01d85f3008e) (w 0x644c182970462 0x13e06880198006 0x62029cbe70031 0x1a6454d40558d92)) (q (w 0x8a43628615062a 0x38941f180d70926 0x290c67a85891b5a 0xf4406584070fca) (w 0x277c60b89e70d9e 0x228c15781e5000a 0xc11880190076 0x25c4118851d06fe))) (q (q (w 0x1542aa89d912ee 0xc02780530032 0x34c1728a9a809f 0x1b2428e805384be) (w 0xec4c788a3055e 0xc00c823117ce 0x3141d4404f809e 0x1ec46888b300b7)) (q (w 0xabc1e885a500c2 0x14741bf88a30076 0x1d0401a88e90462 0x642aa85290096) (w 0x305c47940618006 0x1d0402788d900c2 0x45a030c01900aa 0xabc3a0863f00b6)))) (q (q (q (w 0x6445182310076 0x42e402b405b8006 0x15e09583d10c56 0xea418b82e91535) (w 0x27d459f80778006 0x155428e8005182e 0x8c401d82af00aa 0x15c00180191146)) (q (w 0x1841bf804f006a 0x8c428e855500b6 0x13e001801900aa 0x25e42c6807711f5) (w 0x228c2aa82af009e 0x8c402a803b0a3a 0x13e0018019000a 0xabc28e80770065))) (q (q (w 0x9c01d88a300aa 0xc02780050462 0xabc0298990800b 0xec28e88a30aaa) (w 0xc00c823100aa 0xaba002c04f000a 0x8c4383803b008e 0x1400182970be6)) (q (w 0xabc0398a60800b 0x1b42e283c08033 0x3ff4755801908ee 0x6600182310ad6) (w 0xd9a013c577199d 0x161450c865f067e 0xc118800513a6 0x13e54c82828067)))))) (q (q (q (q (q (w 0xcc48880050ed5 0xc61082568067 0x9da02ac03300a7 0xfcc5ab40578d32) (w 0x1545738003000a 0x16e0198c3d14b2 0x16c3748005164d 0x14568405580aa)) (q (w 0x2b7c11f89b280b7 0xb74686829904de 0x29a43f68ff3080e 0x27443bd87831486) (w 0xf440f285831baa 0xc18b88f880c3 0x44c017895080ef 0x20f454d8277055e))) (q (q (w 0xc118849500ee 0x2341bf804e80f7 0x284403d891301ce 0x8c43628c211822) (w 0x16c01889e5000a 0x39243a281b70006 0x13e019805512e2 0x1b242af807b16ad)) (q (w 0x161400281590baa 0xce0198055009e 0x1fa43bf8583004d 0xc44f2402783ca) (w 0x274c0028050809f 0x14601980051392 0xcc00c80cf11c9 0x15600181308033)))) (q (q (q (w 0x8a202dc003042d 0xc11a408d8006 0x25e00182208127 0x98205dc0030ed1) (w 0xc13240bd8006 0x3160018282817f 0x412066c0030d85 0xc08c40d18006)) (q (w 0x39600180f881bf 0xa5a074c003073d 0xc18a40f38006 0x3de001822481eb) (w 0xcfa07cc0031235 0xc1d040fb8006 0x40e00183a681fb 0xeb2082c0030751))) (q (q (w 0xc02e41158006 0x34e00180d280bb 0xef208bc0030775 0xc1e041198006) (w 0x48e0018494823f 0x12d2092c0031201 0xc26341298006 0x4be00184ca825b)) (q (w 0x355a098c00319f9 0xc29841338006 0x4de00188d6826b 0x174209cc0030add) (w 0xc2fd413b8006 0x4fe0018648827b 0x1cfa0a2c0030dcd 0xc3b141478006))))) (q (q (q (q (w 0x52e001879a8293 0x1fd20a7c0030f7d 0xc40541578006 0x576001817a82b7) (w 0x16ba0b5c0031031 0xc38241718006 0x5ee001869682e7 0x22da0c0c0030c21)) (q (w 0xc3f141838006 0x61e00188d4830b 0xb5a0c8c00311ed 0xc06341938006) (w 0x66e001891e818f 0x9e20cec00304ad 0xc08041a18006 0x42600181088203))) (q (q (w 0xa42088c0030221 0xc08941a98006 0x6c6001894e8227 0x28a0d9c0030461) (w 0xc11740a38006 0x4e0018012836b 0x15aa0dbc0030a31 0xc1f941b98006)) (q (w 0x7060018876837f 0x18d20e1c0030e0d 0xc24b41c58006 0x73600184128397) (w 0x3820e8c00306e9 0xc0dd40e18006 0x75600182fc8377 0x2a6a0cac0030329)))) (q (q (q (w 0xc11b41d98006 0x776001827483b7 0x88a0f4c003134d 0xc03741f58006) (w 0x7ee00184d680df 0x249a0dec0030379 0xc0bb41fd8006 0x7fe0018a3a82ef)) (q (w 0x672001c00310a1 0x30f44f840198032 0x1d6458442018096 0x6fe01981bf0402) (w 0x6fc4728c5911dd 0x6600c80510066 0x14650380050005 0x30844f9807b15e1))) (q (q (w 0x27c400280331392 0x116c288407b8066 0x20f41e8826f047e 0x6cc60b807713ea) (w 0xd44f580051392 0xcc4e48acd120e 0x1ec4ec8d75000a 0x1de00c803313e2)) (q (w 0x1ee00280cf13a9 0x1dc75380cf1431 0x22ac5258e8e819f 0x24fc20286ff05c6) (w 0x1f4c24687b112ca 0xf4433b86750f52 0x1e1c43a41bf8d9e 0x2554100c65b0186))))))) (q (q (q (q (q (q (w 0x80e52583852026 0x10ec03e80f70e91 0x37943af84010f2a 0x80c3d586050f4e) (w 0x90c1e88cf5068e 0x594186860480fb 0x8fc011807d0696 0x274c50683d10bf2)) (q (w 0x11cc0644023800a 0x1abc358863108ae 0xd3c5a78b91024e 0x292c4328e8f0046) (w 0x22bc3e887851546 0x2ad445888ab115a 0x25c42c7857d037e 0x65c50686cf0066))) (q (q (w 0x33c1e8800513a6 0x1dc75380190a52 0x1f9453480ae8047 0xf4401989710046) (w 0x33c506800513a6 0x2c2403b8ea70a52 0x1dc753800513a6 0x8041b44023819e)) (q (w 0xc341c290130696 0x2514017806880fb 0x76c73682f5001e 0x16ec0d980050db2) (w 0x186c0118a1b0e46 0x3a9c02880771d4e 0x44c157400f80ee 0x29cc078807a8047)))) (q (q (q (w 0x3a12028c00514be 0x1f442ad8e8f00fa 0x2bdc12187e51136 0x3d9c288880d105e) (w 0x4ac36783d108b6 0x1b2c2d48acd09f6 0xbc127811a80d3 0x6c4226883d0526)) (q (w 0x38bc0ee8c890cc2 0x1a450385f50d6e 0x274c50689e31612 0x142fc81b318b2) (w 0x1dc007805112e2 0x16d40e0402f8032 0x1e1439688cb0602 0x281c4888f67105e))) (q (q (w 0x4ac27d8003159a 0x31644e989e31436 0x64007802f000a 0x31644cd400380ee) (w 0xe03b80030182 0x2ea007c071085d 0x31644c140198352 0xe019800312f2)) (q (w 0x3b42017c0051701 0xe144aa878d0186 0xce56f848d061a 0x8e2028c0f50525) (w 0x278a034ca5f009e 0x92c25140718faa 0x144ea8077823e 0xc0e181b301e6))))) (q (q (q (q (w 0x3cc03b8a1880f7 0x1de00181c30366 0xa4c1b58153012d 0x1c74125807d835a) (w 0x1403b86c50946 0x70c0d980c701e6 0x1403d80690006 0x5240dc82ae80ef)) (q (w 0x23bc03dc0030366 0x1f2064c00300de 0x65c46f80c9182e 0x14037807b02ae) (w 0xc0e281c3018e 0x1f603b86e907fe 0x6cc477804700f5 0x2e02064c0030386))) (q (q (w 0x324023807b18b2 0x70c0d9800500fa 0xb6c4e4407b8006 0x6840cb89d318b2) (w 0x7140d98005008e 0x1f603b80030386 0x7a2064c0771c2e 0x47401b802b00ae)) (q (w 0xa4c1b58097029a 0x3243628c17035a 0x14251824b020a 0x70c0d980c701e6) (w 0xc03d8159038a 0x92c0828b088057 0x70c07981b30946 0xac75380378006)))) (q (q (q (w 0xba015c07d00ee 0x1f40158e1702b2 0xaba015c07700f6 0x714079813f0202) (w 0xdc03b402f8006 0x15e62c803780fa 0x92c137402b8056 0x25a03dc2ff01a6)) (q (w 0x6b4149836b1d0e 0xd0c0028037182e 0xbc37488df018e 0xc0e181fb00de) (w 0x2642002c0770056 0x6cc03d898f15ce 0x1f401580030386 0x29da001c057000a))) (q (q (w 0x25403581c90316 0x5d2002c1ed02a2 0x4240f581b51242 0xae0a081710246) (w 0x1144e9809911dd 0x1af46ac80be805f 0x167433986371d4a 0x1204305901508a6)) (q (w 0x141c403884d1162 0xcba01bc4e50866 0x1eb404740579ace 0x1de36781a50b82) (w 0x15e36780571569 0x1ee2c48a4d0f55 0x232c6ae81ed016d 0x1ec69882df0242)))))) (q (q (q (q (q (w 0x22c445787d11092 0x1dc503805780ae 0x101c6aa829906fe 0x283428381e5171a) (w 0x27f42c68911019a 0x39203bc00307a2 0x5a45a781f5072e 0x1dbc3c98e250586)) (q (w 0x1ee43d28c070066 0x2ad46b3900f0b12 0x292c3bf8cf5166a 0x1fa45218a6910ae) (w 0x79403b87e50fce 0xf444fe858d141a 0x15a03bc0030d9e 0x101c6aa829906fe))) (q (q (w 0x283428381e5171a 0xf442c68911019a 0x540724057940e 0x38947528169055e) (w 0x1ee4603859d0ede 0x2cd455e8d670b12 0x290c534877f19ea 0x281c02b87e50fd2)) (q (w 0x244409180770c82 0x141c0f286cf0b1a 0xc1e889fd141a 0x113c00a813280af) (w 0x49c3c284a102d2 0x169c6c488071956 0xaec2728d5b0b42 0x58421981ed1196)))) (q (q (q (w 0x65c675819b025a 0xc50c8a0d0a0e 0x59c0008ce280ef 0xe443c787a71896) (w 0x1f443c28cf51a1a 0x101c1c18b8d0532 0x7d4304400187a2 0x343435387cf000e)) (q (w 0x21e41c8865d1a36 0x217c043858b0f2e 0x2e3414c8001109a 0x1ee1e881e5080e) (w 0x1f64578199000d 0x283403b891100f6 0x101c1bf805713fa 0x1de00183d103ca))) (q (q (w 0x2c1578eaf06f9 0x49c7c28d5d002a 0xd8c67a89b30242 0x4c436b80370fa2) (w 0x5840f688cb05be 0x48c675819b025a 0x141c0f28197019a 0xdfc14c8a19141a)) (q (w 0xf444fe8641140e 0x1f400040158006 0x272000c3d103ca 0x1e0c00380e301b2) (w 0x343468e87cf1b5a 0x22c4043858b0722 0x544888001109a 0x7945c6840700ee))))) (q (q (q (q (w 0x602b83d1141a 0x162c071809d1d99 0x1202003c849000e 0x484272860b16d2) (w 0x10cc0f681671196 0x33ac0cd812d02c2 0x33d4003891101f6 0x290c400877f1092)) (q (w 0x43f287e90fda 0x28341e880571432 0x7944b885071306 0x278c4e98003005e) (w 0x1408340019336 0x27c2003c123019a 0x4e415740018002 0x37c1574015830e))) (q (q (w 0x1bc081802f81a2 0x6d4046403782a6 0x40a03bc0df00af 0x1dc63482af01a2) (w 0x407989d300de 0x43408f80148003 0x6ec845835d0496 0x44f1401581e6)) (q (w 0x1ee0768a768003 0x23bc01585850339 0xae4f88001066e 0x1f60ba80731241) (w 0x176c20580a902cd 0x309c52d87e50ef6 0x102a043c1e507a2 0x1f445348c2b0036)))) (q (q (q (w 0x37409386410fde 0x2d84426884101d6 0x13946fa800d0052 0x3621c81e507a2) (w 0x58400681cf1195 0xc4fe812319d6 0x35ac390867a801b 0x3a442b8a690502)) (q (w 0x349c14c877d0ef6 0x2204205840713a2 0x9c6ea87db10f2 0x286400685a71b52) (w 0x27f450685850b06 0xc0cb81e507a2 0x3cb2006c98312e2 0x27c200dc5db1516))) (q (q (w 0x27c40158337001a 0x422a006c99b0002 0x48c1ac82af0126 0x9e03780f302a6) (w 0x400689f1066e 0xf8420a400193c6 0x105a006c1a903de 0xae07c82ff0e62)) (q (w 0xabc046c1b50189 0x23204ac1870326 0x62046c2af01be 0x61c0464019819a) (w 0xac49483e0811b 0x8a054c0f90e62 0x76415740238202 0x48c14481b70126))))))))) (q (q (q (q (q (q (q (q (w 0x286425482ff001a 0x3600089e313e2 0x600680a90001 0x2cc440186411141) (w 0xabc0da8596801b 0x2f9c59340b7800a 0x16144ff40c7987a 0x33e00189cb0193)) (q (w 0x215c1c286ed0541 0x22ac06585c10af2 0x17c432081a50d9e 0x27544e78abd07a2) (w 0xd0c4b8898d0516 0x320449640d1819e 0x3754069c21d13a2 0x17c432081a500c2))) (q (q (w 0x161405881891422 0x33c1a189710aee 0x33c1e88082819f 0x20e000803501a2) (w 0x2f9c04181e50161 0x2f9c0218001018e 0xca041c001004e 0x1f943f386591486)) (q (w 0x12344b28407113a 0x1b3c067c5890b82 0x273c01c83d10c82 0x263414589d51396) (w 0xc0138971032e 0x32600180c88073 0x17c432080d300c1 0x160c0c48a11091a)))) (q (q (q (w 0xe406485850162 0x20c2d085a717ce 0xd4063802712e2 0x48c05b40398002) (w 0x1860f281e31176 0x167403080390085 0x2f9c06380270106 0x37846d740398002)) (q (w 0x1f4442480bb060a 0x22bc1bf83850726 0x269455e80cb1162 0x279436781e513be) (w 0x296447183d100e2 0x169c32080ce8087 0x65c06680430b42 0x1b3c0f289df134a))) (q (q (w 0xf444ed807113ca 0x2f840018a5911c6 0x25a021c00113ca 0x1740db83c32116) (w 0x92c871405d81fa 0x3cc02e810500c3 0xe44c7804312ee 0x45f387468073)) (q (w 0x43401740438072 0x43a02ec10306b6 0xe600080390086 0x219480785ad0065) (w 0x22b43e88a4b1002 0x163c37f88b11156 0xf4421c85f10afa 0x25e436786410b82))))) (q (q (q (q (w 0x27b44d48197004e 0x27a44ec8be71392 0xc000803513d6 0x27645f389c915e2) (w 0xe44c889b70002 0x1d140008c210002 0xc4fe40018002 0x2bac08f80948073)) (q (w 0x232c1b081f30982 0x21042ed860b09b6 0x266c0ef83d117b6 0x169408881811222) (w 0xc44e988ef0002 0x3aca021c001033a 0x10c4cd80011a96 0x38444cd40438072))) (q (q (w 0x612021c0010086 0x75408f829301ea 0x12e45d740719452 0x1a0c170863d172e) (w 0x3b7454b82b9049e 0x13941bf811f0036 0xd8403688cb012a 0x281c0ef83d100e2)) (q (w 0x14a40c089111336 0x23bc00080430b4a 0x4018819d13a6 0x75402881348037) (w 0x5bc06a40519452 0x1cc036801f055e 0x232a00fc11100a2 0x12a402880750c16)))) (q (q (q (w 0x281c55e88af1092 0x14600085a51336 0x144038cae70515 0x10c00d88ef0002) (w 0x28bc25f8d2e8037 0x29742ed82e31e4e 0x21c14c82bf14b6 0x23241e881e50c56)) (q (w 0x1694506899b158a 0x6c095834312e2 0x50c00a401b8002 0x23bc4e9898303fa) (w 0x6c000819d0062 0x1461e489b08087 0x1d62d2824b06ba 0xdbc1ae81450ae5))) (q (q (w 0x1d4149813502ba 0x7f40e581170286 0x23bc07780f30222 0x1d6001898313fa) (w 0x22540da807304e5 0x1d4503825306b6 0x10c477898301e6 0x8e2021c01b0002)) (q (w 0x439c0008529002a 0x14a411c80f300ee 0x6c50c89830002 0x376c57f8cb080eb) (w 0x4d417485630a4e 0x42948077019a 0x2444077800301e6 0x1ba439e89830b1a)))))) (q (q (q (q (q (w 0x6c021815900ea 0x10e029801b8df6 0x30844ce8e111411 0x6c01a80010086) (w 0x14e44b810a8087 0x1d607983f50269 0xbc086806b0081 0x3e3418080750232)) (q (w 0x17c43208b7f1dfe 0x26fc50481e501e6 0x16944ce89ff130a 0x46108003006a) (w 0x14a4027804300a6 0x14a421480010036 0x23a2021c01b0002 0x1b242ac88e71a96))) (q (q (w 0xd400085a5157a 0x1d0446d404f8006 0x13e021801b009e 0x28b41a288990d65) (w 0x200c4578dd91b16 0x209c4158ba110ae 0x3cec58b89b5048a 0x26542f8864108b6)) (q (w 0x4ac5498993132e 0xd400085a5009e 0x25c402186cf0036 0x30a027c0030686) (w 0x12341c289550f1a 0x403c33a8c730a6a 0x1904326845b142e 0x2b9c14589cb139e)))) (q (q (q (w 0x22b45258af70b12 0x169455e858d1156 0xc1a189710d9e 0x10c0278001014e) (w 0x3cc0288b7e809f 0x169447388e911b2 0x1463a08003006a 0xd5c5d083c91ca5)) (q (w 0x4d4090824b0a6a 0x25ec079810308b6 0x14e00180cd13ee 0x1a7c349865516ed) (w 0x23c26d86730f42 0x19040e38eff0c9a 0x25c44bf897d0be2 0x184035c6cf0b4a))) (q (q (w 0x4d405d82e906fe 0x1862d28053019a 0x1ac326857905ed 0x25c44be883d0c82) (w 0x162403080f301ea 0x16940f2803500a6 0xc2c6890880a7 0xf4432824680c3)) (q (w 0x28b4017879f115a 0x15e41e481190fa6 0x116c5bf81c70be2 0x23fc485890d0c82) (w 0x3cc03085890b1a 0x16940f280531566 0x14436786e9006a 0x14d450b8e40807b))))) (q (q (q (q (w 0x1ff457b85891b16 0x19d45168bdb115a 0x116c5bf864d0792 0x25bc4ca80f30c82) (w 0xf44c98989132e 0xd400085a500a2 0x13c021801b0006 0x1462c2810a807b)) (q (w 0x14a402881591701 0x10c027803d0002 0x2a450c401b8036 0x28c477403d8036) (w 0x642b1840e8087 0x14a42c68911019a 0x6c01e80010146 0x6c3a280010102))) (q (q (w 0x6e0d3802e8033 0xf600c82a913e5 0x29a440680ad069d 0x64025812b1486) (w 0x13e1e880010a52 0x2ec02080f503fd 0xdfc06b805f011a 0x101c0b1816705ba)) (q (w 0x14a4025812b171a 0x644c883d10002 0x37642e08fc48083 0x1040eb80a10c82) (w 0x17c428989ed1352 0x1b2c2d485ab13d2 0x1f9400085290096 0x13c42a877b1136)))) (q (q (q (w 0x644c8803513d6 0xf6001803d0d9e 0x3eec020c0f300b9 0x25e4079801900ee) (w 0xf600c89f1007a 0x27c2027c5951ea1 0xf601e87450032 0x27c401a804913d5)) (q (w 0x27a4294804b0256 0x400c803d1392 0x8c483404b8006 0x45407e80470b26) (w 0xc40258979032a 0x64000803d1392 0x5fc03989528003 0x155c0fb801982f2))) (q (q (w 0x26a01ec1110002 0x1dc09a88170156 0x3164000404781e6 0x14600189fd0097) (w 0x51c0be8c851241 0x14e2a881f70282 0x424776405d8002 0x17475388ee80c3)) (q (w 0xaba022c001008a 0x3cd2002c00f000a 0x534739814b04a6 0x6ec09c82af0a1e) (w 0x3e00180f300de 0x1762a485070345 0x16f46fe843f1999 0x1ab425d84a480d7))))))) (q (q (q (q (q (q (w 0x100c47684870906 0x2a8c42b88030fda 0x1e043c1837f0afe 0x1ac0b489e10efa) (w 0x1e44e980e70872 0x16f403280111222 0xaac39781591bfa 0xf441a189710baa)) (q (w 0x46000804500a2 0x44037cc211335 0x42ea82ab15a6 0x164426a800c8023) (w 0x281c3bd87810afe 0x10e40908371053a 0x274c04d891121de 0x3c01b811f01f6))) (q (q (w 0x37f44dd89830026 0xaac397815900a2 0x1ba006c0010baa 0x4479b800d15a6) (w 0x42ea82ab008a 0x93c06d86a2801b 0x200c0b982e90d06 0x43bc21c81690f02)) (q (w 0x19403589d300f2 0x5643208a0700ba 0xaac569899b0e5e 0x340008ea70baa) (w 0x42ea82ab14e6 0x6aa006c04500a2 0x414149800b031a 0x21434f86830d02)))) (q (q (q (w 0x13d41648ee1056a 0x3e00182070602 0x15f42c787d70ef5 0x25c400085d502d2) (w 0x12008c3d10686 0x2ba002c1230b7a 0x17543e880379162 0x1761a189710002)) (q (w 0xdb2032c0591221 0x35545c68cd5013a 0xdc0f087ef0f0a 0x7840088cf501d6) (w 0x232c66683d100ba 0x266c01380051306 0x17540bd89d300fe 0x283400680450002))) (q (q (w 0x16040b640059376 0xf4475080cb0b2a 0x42ea8079072a 0x26ec50686cf02b2) (w 0x162008c9831222 0x3044cd80111dd6 0x11400080051222 0x160008ea7001a)) (q (w 0x16002804b13c5 0x7dc2ab81110031 0x4601e88ee801b 0x660e8809100c1) (w 0x19643e8857d0065 0x120c7d788070ffe 0x124090818300be 0x42f885c108b6))))) (q (q (q (q (w 0x1b3c2c78439032e 0x14393803100a2 0x60c0b58920804f 0xaba019c1cd1bda) (w 0x1b42ef803786a2 0x1a0c5148bd100e6 0x260a01ec00305d2 0x12401381210136)) (q (w 0x41402a803d140e 0x14400080190066 0x14a411c8a0d11ba 0x274c47780a31336) (w 0xc458480050022 0x9e002801113a6 0xcc08280550079 0x19045038b090032))) (q (q (w 0x274c11c8031004e 0x14400088ef0022 0x32a008c0050a52 0xe54414889d009e) (w 0x2834002891100f2 0x14436783d11376 0x2846ec8fc48033 0x16a4406889b10aa)) (q (w 0x65c3658b1708b6 0x17542f885c10032 0x26ec50681590002 0x1b3c1e880050256) (w 0x3a00cc51300a2 0xdfc4658c5d075e 0x226c3bd80a10e5a 0x28644dd8a0d0baa)))) (q (q (q (w 0x3340f881970a26 0x343c55a400f8002 0x290c534880d069e 0x3c7618910804f) (w 0x16ac2d480270fca 0x2ad2007ca070d96 0x29a4406834f0c4e 0x24fc17140319486)) (q (w 0x3f143e984050f6a 0x226c42a900f1a92 0x17c42e080310fca 0x1b3c1e8812b00a2) (w 0x1436585a90b56 0xf632080508067 0x116310861f0a21 0x22c474287d10ae1))) (q (q (w 0x163c022901519d2 0x17c4018889b201e 0x14436783d10256 0xc600286cb09f6) (w 0x42f4273845d0901 0x116804872d02be 0x3cc03b90e70029 0xaac11c80251306)) (q (w 0xc29480010baa 0x3c01e8018802b 0x54374812b07a2 0x2442007c0050022) (w 0xdfc1ca80bb019a 0x45c0c781448033 0x1dc046802f055e 0x35c0aa826c804b)))))) (q (q (q (q (q (w 0x422c08c81b705ea 0x9408681a70792 0x1dc00c804721ce 0x3c4c180f30026) (w 0x4400a83ff0dd2 0xc4019400f800a 0x346c3e58d308027 0x101449f82e30033)) (q (w 0xf44002812b0d9e 0x10e402240258f6a 0x947e28019171a 0x163c80787d3091a) (w 0x226c3bd87fd1036 0x4c50380270fca 0xf4436585ab0b52 0x14400085d50256))) (q (q (w 0x5436789bb141a 0x44002800f13a6 0x25c0da90e68023 0x4e0d38023018a) (w 0x41404d805721cd 0x3cc0d380130046 0x439c05980228027 0x6dc02a8093018a)) (q (w 0x260c07980132116 0x3c4e98b090022 0x266a002c005002a 0x12c00080050182) (w 0x1605c817e8003 0x232007c0431335 0x1724723401183f6 0x1c5c0948a410016)))) (q (q (q (w 0x286c50c8013975a 0x37746e540158002 0x6600081e70c16 0x23bc00a809901dd) (w 0x14c4f8402593c6 0x9647789e3004a 0x9e1c283cb080d 0x34da018c3cf17a5)) (q (w 0x23c15d8457100a 0x335401887ad141a 0x9c50680a509ca 0x7b4003402783ca) (w 0x58401380079196 0x17c44b88c130b9e 0x278c4c18a1b002a 0x401280390c82))) (q (q (w 0x642e78006804b 0x1f943f68b311092 0x286c5068971004a 0x19042f8858913c6) (w 0x3bc00080150072 0x1e00a84a9002a 0x15245428003177d 0x54374861b0a0e)) (q (w 0x286c4f1800713e2 0xb44f140198002 0x400389f11436 0x1e00a801900ca) (w 0x7ac08480d500f9 0x2f142ce814e8033 0x27c10a88cb03ce 0x304c07083fb050e))))) (q (q (q (q (w 0x37b403b80011436 0x157447780190242 0x14a42ea81eb000a 0x23bc084800708b6) (w 0x1b42e18036800b 0x124090818300e6 0x144f883b113a6 0x23bc50d80070072)) (q (w 0x3447740058002 0x14488858d13e2 0x144888059002a 0x19c1564005802a) (w 0x72006c00103c2 0x274c0cb845b0baa 0x1409580390092 0x27c200cc0071306))) (q (q (w 0x274c50d80190112 0x144c1812b0092 0x660008039000e 0x27c40008eef1435) (w 0x232c00c89110b1a 0x144c1812b001a 0x25c401c8015000e 0xabc0928c5a800b)) (q (w 0x3cc1fb8016800f 0x1e0178006802b 0xfc40db835501f9 0x4341ad8357009a) (w 0x3cc03b8135000e 0x4140624007802a 0x4f44f140178046 0x6600080051436)))) (q (q (q (w 0x400280ff1435 0x5c56689108047 0x640118009036a 0x286c00a800713a6) (w 0xffc30d85f7000a 0x1caa002c0030002 0x19fc38588ef0132 0x286c4f1827b13e2)) (q (w 0x260008005140e 0x1af4334868b0015 0x6d404580bf056e 0xabc0ad8105107a) (w 0x48c75282d906f6 0x19fc06685cf1826 0x141c50d8005140e 0x2864254800113c6))) (q (q (w 0x9ec4f8867f0e16 0x145038a1b13c6 0x300c05a400b8002 0x6f433485450a82) (w 0x5dc0458d53056e 0x6d4082815b107a 0x173c5a282d906f6 0x2c00481590aca)) (q (w 0x14503867f04f6 0x2c240008a1b13c6 0x1c2c50c800b0516 0x286c0028a070cfe) (w 0x23ba004c00113c6 0x2e0028a07003e 0x2c488803f1435 0x2400280710002)))))))) (q (q (q (q (w 0xa42ce8d528017 0x365446586b50792 0x114c0b0807b0c6e 0x4ac488801d1826) (w 0x14503867f03ca 0x158c0978a1b1306 0x5642ea80090a52 0x28642c680010016)) (q (w 0x1c40008a1b0026 0x281a004c0050012 0x27c450d80051522 0xd52004c0010012) (w 0xec02d82af009a 0x298c503400b81e6 0x1400480f31436 0x1d3c0d740058002))) (q (q (w 0x1d644fa8c3d0e82 0x305c00088f3000a 0x308450e4009800a 0x18a009c001000a) (w 0x190422d8325001a 0x25c45f389e70256 0x280400280351416 0x67c0098009130e)) (q (w 0x305c001800113ae 0x305c009400d800a 0x16140064013800a 0xc2f040138026) (w 0x20544f340158002 0xd450589f51d4e 0x1bcc00a8c170002 0x2400680130002)))) (q (q (q (w 0x2c00d4009800a 0x67c0208077022a 0x400480f313ae 0x6ba004c005182e) (w 0x1400485131842 0x260028c170002 0x244fa8c590009 0x160028c170002)) (q (w 0x105a004c0011435 0x1c941f686d9017a 0x144cd800905fe 0x4e09d802a801b) (w 0x27f40958ccd0559 0x74c0fc80030002 0x6dc0ec808c802b 0x281c7898289017a))) (q (q (w 0x278c0098a19002a 0x260c09b82ff001a 0x24002800f1336 0x3e4e9800312e2) (w 0xd6c1f881b70015 0x3cc03b825306ae 0x1c0c880108017 0x274c007800b0bee)) (q (w 0x385c001c0030012 0xc289800d00d2 0x266c2b68b08800f 0x2400180070042) (w 0x3800a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,127),(1,248),(2,65),(930,2040001),(1547,2089209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2721090 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (w 0x140018c17133d 0x1d1400140018002 0x2 0x0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h46 h58 h59 h64 h79 h81 h92 h100 h116 h120 h122 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721090 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z815,Z4147,Z815,Z815⟩,Z1609,Z2551⟩,⟨⟨Z285,Z3824,Z285,Z285⟩,(R u21 Z1050 21),(R (R u36 Z1840 36) u44 44),(R u120 Z2838 120)⟩,⟨⟨Z491,Z3948,Z491,Z491⟩,(R u120 Z1227 120),(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,Z1501,(R u46 Z2339 46),Z3436⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,Z903,Z1659,Z2601⟩,⟨⟨(R u79 Z346 79),Z3876,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1085 21),Z1905,(R u120 Z2909 120)⟩,⟨⟨Z512,Z3990,Z512,Z512⟩,Z1288,(R (R Z2166 u110 110) u122 122),Z3297⟩,⟨⟨Z692,Z4081,Z692,Z692⟩,Z1527,Z2385,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,Z953,Z1732,(R u36 Z2650 36)⟩,⟨⟨(R u1 Z414 1),Z3908,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u79 Z545 79),(R Z4024 u20 20),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1340 u92 92) u122 122),(R Z2219 u123 123),Z3318⟩,⟨⟨(R u79 Z765 79),Z4100,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1547,(R u79 Z2417 79),Z3568⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3784,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z985 u81 81),Z1782,(R u120 Z2791 120)⟩,⟨⟨Z469,Z3929,Z469,Z469⟩,Z1196,(R u36 Z2022 36),(R u121 Z3143 121)⟩,⟨⟨(R Z587 u44 44),Z4042,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1447,(R Z2273 u100 100),Z3384⟩,⟨⟨Z794,Z4128,Z794,Z794⟩,Z1583,Z2480,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z819,Z4152,Z819,Z819⟩,(R Z1630 u64 64),(R Z2563 u58 58)⟩,⟨⟨Z289,Z3835,Z289,Z289⟩,(R u85 Z1062 85),(R u37 Z1873 37),(R u120 Z2842 120)⟩,⟨⟨Z497,Z3953,Z497,Z497⟩,(R u57 Z1242 57),(R u121 Z2096 121),Z3241⟩,⟨⟨(R u79 Z647 79),Z4065,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1507,(R u46 Z2343 46),Z3443⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,(R u37 (R u1 Z1678 1) 37),(R Z2615 u59 59)⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨Z521,Z4003,Z521,Z521⟩,(R Z1309 u28 28),Z2170,(R u120 Z3301 120)⟩,⟨⟨(R Z719 u110 110),Z4085,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1533,Z2394,Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z959 u20 20),Z1757,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3913,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z550 79),(R Z4028 u20 20),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1363 u28 28) u59 59),Z2250,Z3323⟩,⟨⟨(R u79 Z772 79),Z4115,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1553,(R u79 Z2424 79),Z3574⟩⟩,⟨⟨⟨Z172,Z3791,Z172,Z172⟩,Z1021,Z1809,(R u120 Z2795 120)⟩,⟨⟨Z473,Z3933,Z473,Z473⟩,(R u120 Z1215 120),(R u120 Z2045 120),Z3158⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4047 u60 60),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1470,(R u46 (R u37 Z2278 37) 46),Z3408⟩,⟨⟨(R Z799 u15 15),Z4133,(R Z799 u15 15),(R Z799 u15 15)⟩,(R u79 Z1587 79),(R Z2485 u110 110),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z823,Z4158,Z823,Z823⟩,Z1647,Z2586⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z3861,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1073 85),(R u101 Z1890 101),(R u120 Z2887 120)⟩,⟨⟨Z501,(R Z3958 u60 60),Z501,Z501⟩,Z1256,Z2112,(R Z3262 u123 123)⟩,⟨⟨(R u79 Z657 79),Z4070,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1514,(R u46 Z2347 46),Z3471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u101 (R u65 Z1704 65) 101),(R Z2620 u59 59)⟩,⟨⟨Z400,Z3886,Z400,Z400⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨(R Z533 u15 15),Z4013,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1313 u58 58),(R (R Z2193 u44 44) u59 59),(R u120 Z3305 120)⟩,⟨⟨(R Z723 u110 110),Z4090,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1539,(R Z2408 u15 15),Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R Z1762 u100 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z449 65),Z3918,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z556 79),(R Z4033 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1367 u59 59),Z2256,Z3331⟩,⟨⟨(R u79 Z776 79),Z4119,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1560,(R u79 Z2428 79),Z3579⟩⟩,⟨⟨⟨Z179,Z3799,Z179,Z179⟩,(R Z1038 u116 116),(R Z1814 u100 100),Z2804⟩,⟨⟨Z478,Z3938,Z478,Z478⟩,Z1219,Z2052,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z606,Z4051,Z606,Z606⟩,(R u85 Z1482 85),(R u101 Z2316 101),Z3420⟩,⟨⟨(R u79 Z807 79),(R Z4138 u60 60),(R u79 Z807 79),(R u79 Z807 79)⟩,Z1592,(R u57 Z2490 57),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3706,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4165 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1655 u92 92),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u79 Z334 79),Z3872,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1078 21),(R u101 Z1895 101),(R u120 Z2900 120)⟩,⟨⟨Z505,Z3983,Z505,Z505⟩,(R u121 Z1274 121),(R (R Z2141 u44 44) u58 58),Z3293⟩,⟨⟨(R u46 Z684 46),Z4074,(R u46 Z684 46),(R u46 Z684 46)⟩,Z1518,(R u46 Z2353 46),Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,Z929,(R u36 Z1726 36),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z404,Z3901,Z404,Z404⟩,Z1129,Z1958,(R u121 Z2941 121)⟩,⟨⟨Z541,(R Z4019 u20 20),Z541,Z541⟩,(R (R Z1336 u92 92) u122 122),Z2203,Z3309⟩,⟨⟨(R u79 Z760 79),Z4094,(R u79 Z760 79),(R u79 Z760 79)⟩,Z1543,Z2413,Z3560⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3778,(R u65 Z129 65),(R u65 Z129 65)⟩,Z980,(R u36 Z1772 36),Z2771⟩,⟨⟨Z460,Z3924,Z460,Z460⟩,(R u85 Z1171 85),Z2009,Z3129⟩,⟨⟨Z565,Z4037,Z565,Z565⟩,(R (R Z1390 u92 92) u123 123),Z2265,Z3337⟩,⟨⟨Z790,Z4124,Z790,Z790⟩,(R Z1574 u15 15),(R u46 Z2439 46),Z3602⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3816,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1044 21),(R u36 Z1825 36),Z2826⟩,⟨⟨Z484,Z3944,Z484,Z484⟩,(R u120 Z1223 120),Z2064,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R Z614 u92 92),Z4056,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u85 Z1490 85),(R u46 Z2332 46),Z3430⟩,⟨⟨(R u79 Z811 79),Z4142,(R u79 Z811 79),(R u79 Z811 79)⟩,(R u79 Z1598 79),Z2541,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z816,Z4148,Z816,Z816⟩,(R Z1627 u28 28),Z2554⟩,⟨⟨Z286,Z3825,Z286,Z286⟩,(R u21 Z1057 21),(R (R u36 Z1842 36) u44 44),(R u120 Z2839 120)⟩,⟨⟨Z492,Z3950,Z492,Z492⟩,(R u120 Z1228 120),(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4062 u60 60),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1503,(R u46 Z2340 46),Z3437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z904 u20 20),(R u37 (R u1 Z1666 1) 37),Z2604⟩,⟨⟨(R Z349 u69 69),Z3878,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1086 21),(R u46 (R u37 Z1907 37) 46),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z515,Z3995,Z515,Z515⟩,Z1293,(R Z2167 u122 122),(R u120 Z3298 120)⟩,⟨⟨Z698,Z4082,Z698,Z698⟩,Z1529,Z2387,Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,Z954,Z1737,(R (R (R Z2669 u20 20) u56 56) u60 60)⟩,⟨⟨(R u1 Z417 1),Z3909,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z546,(R Z4025 u20 20),Z546,Z546⟩,Z1341,(R Z2220 u123 123),Z3319⟩,⟨⟨(R u79 Z768 79),Z4101,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1548,(R u79 Z2418 79),Z3569⟩⟩,⟨⟨⟨Z152,Z3786,Z152,Z152⟩,(R Z988 u81 81),Z1785,(R u120 Z2792 120)⟩,⟨⟨Z470,Z3930,Z470,Z470⟩,(R (R Z1205 u20 20) u56 56),(R u36 Z2024 36),(R u121 Z3144 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4043,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u21 Z1449 21),(R Z2274 u100 100),Z3385⟩,⟨⟨Z795,(R Z4130 u60 60),Z795,Z795⟩,Z1584,(R Z2482 u110 110),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z820,Z4153,Z820,Z820⟩,(R (R Z1631 u28 28) u64 64),(R Z2565 u58 58)⟩,⟨⟨Z290,Z3840,Z290,Z290⟩,(R u85 Z1064 85),(R u37 Z1879 37),Z2849⟩,⟨⟨Z498,Z3954,Z498,Z498⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R Z3258 u123 123)⟩,⟨⟨(R u79 Z648 79),Z4066,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1511,(R u46 Z2344 46),Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,(R u101 (R u65 Z1692 65) 101),(R Z2616 u59 59)⟩,⟨⟨Z374,Z3882,Z374,Z374⟩,(R u85 Z1107 85),(R u46 (R u37 Z1913 37) 46),(R u57 Z2925 57)⟩,⟨⟨Z522,Z4005,Z522,Z522⟩,(R (R Z1310 u28 28) u58 58),Z2183,Z3302⟩,⟨⟨(R Z720 u110 110),Z4086,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1536,Z2399,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,Z967,Z1758,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z440 65),(R Z3915 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨(R u79 Z551 79),(R Z4029 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1364 u28 28) u59 59),Z2252,Z3325⟩,⟨⟨(R u79 Z773 79),Z4116,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1554,Z2425,Z3575⟩⟩,⟨⟨⟨Z173,Z3792,Z173,Z173⟩,Z1027,Z1811,Z2796⟩,⟨⟨Z474,Z3934,Z474,Z474⟩,Z1216,Z2046,(R u46 Z3166 46)⟩,⟨⟨Z595,Z4048,Z595,Z595⟩,(R u85 Z1475 85),(R u46 (R u37 Z2284 37) 46),Z3412⟩,⟨⟨(R u79 Z804 79),Z4134,(R u79 Z804 79),(R u79 Z804 79)⟩,Z1588,Z2486,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3670,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z829,Z4159,Z829,Z829⟩,Z1648,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3866,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1891 101),(R u120 Z2889 120)⟩,⟨⟨Z502,Z3959,Z502,Z502⟩,(R u121 Z1265 121),Z2117,(R Z3263 u123 123)⟩,⟨⟨(R u79 Z660 79),Z4071,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1515,(R u46 Z2348 46),Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,Z925,Z1712,Z2636⟩,⟨⟨Z401,Z3895,Z401,Z401⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z534 u15 15),Z4015,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3306⟩,⟨⟨(R u79 Z751 79),Z4091,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1540,Z2409,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,Z971,Z1765,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3920,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z557 79),Z4034,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1378,Z2259,Z3333⟩,⟨⟨Z777,(R Z4121 u60 60),Z777,Z777⟩,Z1562,Z2429,Z3589⟩⟩,⟨⟨⟨Z181,Z3800,Z181,Z181⟩,(R (R Z1039 u92 92) u116 116),(R u36 Z1821 36),Z2806⟩,⟨⟨Z479,Z3939,Z479,Z479⟩,Z1220,(R u120 Z2053 120),(R Z3206 u122 122)⟩,⟨⟨Z609,Z4052,Z609,Z609⟩,(R u85 Z1484 85),(R u101 Z2317 101),Z3424⟩,⟨⟨(R u79 Z808 79),Z4139,(R u79 Z808 79),(R u79 Z808 79)⟩,(R u79 Z1595 79),Z2511,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4166 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1656,Z2594⟩,⟨⟨(R u79 Z335 79),Z3873,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1080 21),(R u101 Z1896 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z506,Z3985,Z506,Z506⟩,(R u121 Z1277 121),Z2145,Z3294⟩,⟨⟨(R u46 Z687 46),(R Z4076 u60 60),(R u46 Z687 46),(R u46 Z687 46)⟩,Z1519,(R u46 Z2354 46),Z3500⟩⟩,⟨⟨⟨Z87,Z3754,Z87,Z87⟩,(R Z932 u81 81),(R u36 Z1727 36),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z405,Z3903,Z405,Z405⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨⟨Z542,(R Z4020 u20 20),Z542,Z542⟩,(R (R Z1337 u92 92) u122 122),Z2205,(R u120 Z3310 120)⟩,⟨⟨(R u79 Z761 79),(R Z4097 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,Z1544,Z2414,Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,Z982,(R u36 Z1773 36),(R Z2776 u56 56)⟩,⟨⟨Z462,Z3925,Z462,Z462⟩,Z1180,Z2011,(R u121 Z3132 121)⟩,⟨⟨Z566,Z4039,Z566,Z566⟩,(R (R Z1391 u92 92) u123 123),Z2268,Z3339⟩,⟨⟨Z791,Z4125,Z791,Z791⟩,(R Z1579 u15 15),(R (R Z2460 u44 44) u64 64),Z3603⟩⟩,⟨⟨⟨Z247,Z3820,Z247,Z247⟩,(R u21 Z1045 21),(R u36 Z1830 36),(R Z2829 u56 56)⟩,⟨⟨Z486,Z3945,Z486,Z486⟩,(R u120 Z1224 120),(R u57 Z2067 57),Z3211⟩,⟨⟨(R Z615 u92 92),Z4057,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1493 85),(R u46 Z2333 46),Z3432⟩,⟨⟨(R u79 Z812 79),Z4143,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u79 Z1599 79),Z2542,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3658,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z817,Z4149,Z817,Z817⟩,(R (R Z1628 u28 28) u64 64),Z2560⟩,⟨⟨Z287,Z3830,Z287,Z287⟩,(R u21 (R Z1059 u5 5) 21),(R (R u36 Z1843 36) u44 44),(R u120 Z2840 120)⟩,⟨⟨Z495,Z3951,Z495,Z495⟩,Z1235,Z2086,(R Z3237 u59 59)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4063,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1504,(R u46 Z2341 46),Z3439⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z905 u20 20),(R u37 (R u1 Z1672 1) 37),Z2607⟩,⟨⟨Z353,Z3879,Z353,Z353⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z516,Z3997,Z516,Z516⟩,Z1296,(R (R Z2168 u110 110) u122 122),(R u120 Z3299 120)⟩,⟨⟨Z705,Z4083,Z705,Z705⟩,Z1530,Z2388,Z3519⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R u1 Z102 1),(R u1 Z102 1)⟩,Z956,Z1755,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z429,Z3910,Z429,Z429⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z547,(R Z4026 u20 20),Z547,Z547⟩,Z1352,(R Z2221 u123 123),Z3321⟩,⟨⟨(R u79 Z770 79),Z4102,(R u79 Z770 79),(R u79 Z770 79)⟩,Z1550,Z2420,Z3570⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3787,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1016,Z1791,(R u120 Z2793 120)⟩,⟨⟨Z471,Z3931,Z471,Z471⟩,Z1213,(R u36 Z2029 36),(R u121 Z3150 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4044,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1452 21),(R Z2275 u100 100),Z3395⟩,⟨⟨Z796,Z4131,Z796,Z796⟩,(R u79 Z1585 79),(R Z2483 u110 110),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z821,(R Z4156 u60 60),Z821,Z821⟩,(R (R Z1632 u28 28) u64 64),(R Z2566 u58 58)⟩,⟨⟨Z293,Z3841,Z293,Z293⟩,(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),Z2850⟩,⟨⟨Z499,Z3955,Z499,Z499⟩,(R u57 Z1248 57),(R u121 Z2102 121),(R Z3259 u123 123)⟩,⟨⟨Z654,Z4068,Z654,Z654⟩,Z1512,(R u46 Z2345 46),Z3449⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,(R u101 (R u65 Z1698 65) 101),(R Z2618 u59 59)⟩,⟨⟨Z375,Z3883,Z375,Z375⟩,(R u85 Z1108 85),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z528,Z4006,Z528,Z528⟩,(R (R Z1311 u28 28) u58 58),Z2188,Z3303⟩,⟨⟨(R Z721 u110 110),Z4088,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1537,(R Z2404 u15 15),Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,Z968,(R Z1760 u100 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3916,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1159 85),(R u101 Z1995 101),Z3105⟩,⟨⟨Z554,(R (R Z4031 u20 20) u60 60),Z554,Z554⟩,(R (R Z1365 u28 28) u59 59),Z2253,Z3327⟩,⟨⟨(R u79 Z774 79),Z4117,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1557,(R u79 Z2426 79),Z3577⟩⟩,⟨⟨⟨Z175,Z3794,Z175,Z175⟩,(R Z1036 u92 92),(R Z1812 u100 100),Z2797⟩,⟨⟨Z475,Z3935,Z475,Z475⟩,(R u120 Z1217 120),(R u120 Z2047 120),(R u46 Z3178 46)⟩,⟨⟨Z598,Z4049,Z598,Z598⟩,(R u85 Z1478 85),(R u37 Z2287 37),Z3415⟩,⟨⟨(R u79 Z805 79),Z4135,(R u79 Z805 79),(R u79 Z805 79)⟩,(R u79 Z1589 79),(R Z2487 u110 110),Z3618⟩⟩⟩,⟨⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨(R u21 (R u1 Z836 1) 21),Z4160,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1653 u92 92),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1076,(R u101 Z1892 101),(R u120 Z2893 120)⟩,⟨⟨Z503,Z3960,Z503,Z503⟩,(R u121 Z1268 121),(R u46 Z2124 46),Z3291⟩,⟨⟨(R Z669 u69 69),Z4072,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1516,(R u46 Z2349 46),Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3747,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,(R u36 Z1723 36),Z2639⟩,⟨⟨Z402,Z3896,Z402,Z402⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨⟨(R Z538 u15 15),(R Z4017 u20 20),(R Z538 u15 15),(R Z538 u15 15)⟩,Z1319,(R (R Z2195 u44 44) u59 59),(R u120 Z3307 120)⟩,⟨⟨(R u79 Z752 79),Z4092,(R u79 Z752 79),(R u79 Z752 79)⟩,Z1541,Z2411,Z3550⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3775,(R u65 Z127 65),(R u65 Z127 65)⟩,Z972,(R u36 Z1770 36),Z2753⟩,⟨⟨Z455,(R Z3922 u20 20),Z455,Z455⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R u57 Z3117 57)⟩,⟨⟨Z558,Z4035,Z558,Z558⟩,Z1384,Z2261,Z3334⟩,⟨⟨Z788,Z4122,Z788,Z788⟩,Z1566,Z2435,Z3591⟩⟩,⟨⟨⟨Z184,Z3810,Z184,Z184⟩,(R (R Z1040 u92 92) u116 116),(R u36 Z1822 36),Z2823⟩,⟨⟨Z480,Z3941,Z480,Z480⟩,(R u120 Z1221 120),(R u120 Z2057 120),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R Z612 u92 92),Z4054,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1487 85),(R Z2325 u110 110),Z3425⟩,⟨⟨(R u79 Z809 79),Z4140,(R u79 Z809 79),(R u79 Z809 79)⟩,(R u79 Z1596 79),(R u121 Z2516 121),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,Z4167,Z883,Z883⟩,(R Z1657 u92 92),Z2595⟩,⟨⟨(R u79 Z343 79),Z3874,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1081 21),(R u101 Z1898 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z507,Z3987,Z507,Z507⟩,(R u121 Z1280 121),Z2158,(R u120 Z3295 120)⟩,⟨⟨(R u46 Z690 46),Z4077,(R u46 Z690 46),(R u46 Z690 46)⟩,Z1524,Z2382,Z3501⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,(R Z934 u81 81),(R u36 Z1728 36),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z406,Z3905,Z406,Z406⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z543 79),(R Z4021 u20 20),(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1338 u92 92) u122 122),Z2214,Z3313⟩,⟨⟨(R u79 Z762 79),(R Z4098 u60 60),(R u79 Z762 79),(R u79 Z762 79)⟩,Z1545,(R u79 Z2415 79),Z3564⟩⟩,⟨⟨⟨Z139,Z3782,Z139,Z139⟩,(R Z983 u81 81),(R u36 Z1774 36),(R Z2777 u56 56)⟩,⟨⟨Z463,Z3926,Z463,Z463⟩,Z1182,(R u36 Z2016 36),(R u121 Z3137 121)⟩,⟨⟨Z567,Z4040,Z567,Z567⟩,(R (R Z1392 u92 92) u123 123),(R Z2270 u100 100),Z3341⟩,⟨⟨Z792,Z4126,Z792,Z792⟩,Z1580,Z2466,Z3606⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3821,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1046 21),(R u36 Z1837 36),(R Z2830 u56 56)⟩,⟨⟨Z488,Z3946,Z488,Z488⟩,Z1225,(R u57 Z2070 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z616 u92 92),Z4058,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1496,(R u46 Z2335 46),Z3433⟩,⟨⟨(R u79 Z813 79),(R Z4145 u60 60),(R u79 Z813 79),(R u79 Z813 79)⟩,Z1601,Z2545,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z818,(R Z4151 u60 60),Z818,Z818⟩,(R (R Z1629 u28 28) u64 64),(R Z2562 u58 58)⟩,⟨⟨Z288,Z3833,Z288,Z288⟩,(R u85 Z1060 85),(R (R u36 Z1844 36) u44 44),(R u120 Z2841 120)⟩,⟨⟨Z496,Z3952,Z496,Z496⟩,(R u57 Z1239 57),(R u121 Z2093 121),Z3239⟩,⟨⟨(R u79 Z645 79),Z4064,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1506,(R u46 Z2342 46),Z3441⟩⟩,⟨⟨⟨Z61,Z3718,Z61,Z61⟩,(R Z906 u20 20),(R u37 (R u1 Z1677 1) 37),Z2613⟩,⟨⟨Z370,Z3880,Z370,Z370⟩,(R u85 Z1104 85),(R u46 (R u37 Z1910 37) 46),(R u57 Z2923 57)⟩,⟨⟨Z520,Z3999,Z520,Z520⟩,Z1305,(R (R Z2169 u110 110) u122 122),Z3300⟩,⟨⟨Z718,Z4084,Z718,Z718⟩,Z1532,Z2390,Z3521⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z957 u20 20),Z1756,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3911,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1144 21),Z1983,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z548,(R Z4027 u20 20),Z548,Z548⟩,Z1355,(R Z2222 u123 123),Z3322⟩,⟨⟨(R u79 Z771 79),Z4114,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1551,(R u79 Z2421 79),Z3572⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3789,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1018,Z1808,(R u120 Z2794 120)⟩,⟨⟨Z472,Z3932,Z472,Z472⟩,Z1214,(R Z2035 u56 56),Z3155⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4045,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1456 21),Z2276,Z3399⟩,⟨⟨Z797,Z4132,Z797,Z797⟩,Z1586,(R Z2484 u110 110),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z822,(R Z4157 u60 60),Z822,Z822⟩,Z1646,(R Z2567 u58 58)⟩,⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1068 85),(R u101 Z1889 101),Z2858⟩,⟨⟨Z500,Z3956,Z500,Z500⟩,(R u57 Z1251 57),(R u121 Z2106 121),(R Z3260 u123 123)⟩,⟨⟨(R u79 Z656 79),Z4069,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1513,(R u46 Z2346 46),Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,Z923,(R u101 (R u65 Z1703 65) 101),(R Z2619 u59 59)⟩,⟨⟨Z379,Z3885,Z379,Z379⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨Z532,(R Z4011 u60 60),Z532,Z532⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),(R u120 Z3304 120)⟩,⟨⟨(R Z722 u110 110),Z4089,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1538,(R Z2406 u15 15),Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,Z969,(R Z1761 u100 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z447 65),Z3917,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z555 79),(R Z4032 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1366 u28 28) u59 59),Z2255,Z3328⟩,⟨⟨(R u79 Z775 79),Z4118,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1558,(R u79 Z2427 79),Z3578⟩⟩,⟨⟨⟨Z178,Z3795,Z178,Z178⟩,(R (R Z1037 u92 92) u116 116),(R Z1813 u100 100),Z2799⟩,⟨⟨Z476,(R Z3937 u60 60),Z476,Z476⟩,(R u120 Z1218 120),(R u120 Z2051 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z600,Z4050,Z600,Z600⟩,(R u85 Z1481 85),(R u37 Z2291 37),Z3417⟩,⟨⟨(R u79 Z806 79),Z4136,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u79 Z1591 79),Z2488,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4161,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1654 u92 92),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z332,Z3871,Z332,Z332⟩,(R u21 Z1077 21),(R u101 Z1894 101),(R u120 Z2894 120)⟩,⟨⟨Z504,(R Z3981 u20 20),Z504,Z504⟩,(R u121 Z1271 121),(R u46 Z2135 46),(R u120 Z3292 120)⟩,⟨⟨Z671,Z4073,Z671,Z671⟩,Z1517,(R u46 Z2351 46),Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,Z927,(R u36 Z1724 36),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z403,(R Z3900 u20 20),Z403,Z403⟩,Z1128,(R Z1957 u110 110),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z539 79),(R Z4018 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1331,Z2201,(R u120 Z3308 120)⟩,⟨⟨(R u79 Z756 79),Z4093,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1542,(R u79 Z2412 79),Z3551⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3776,(R u65 Z128 65),(R u65 Z128 65)⟩,Z979,(R u36 Z1771 36),Z2770⟩,⟨⟨Z459,Z3923,Z459,Z459⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u57 Z3118 57)⟩,⟨⟨Z562,Z4036,Z562,Z562⟩,(R (R Z1389 u92 92) u123 123),Z2262,Z3336⟩,⟨⟨Z789,Z4123,Z789,Z789⟩,Z1571,(R u46 Z2437 46),Z3593⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3813,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R Z1041 u92 92) u116 116),(R u36 Z1824 36),Z2824⟩,⟨⟨Z481,(R Z3943 u20 20),Z481,Z481⟩,Z1222,(R Z2059 u100 100),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z613,Z4055,Z613,Z613⟩,(R u85 Z1488 85),(R u46 Z2330 46),Z3427⟩,⟨⟨(R u79 Z810 79),Z4141,(R u79 Z810 79),(R u79 Z810 79)⟩,Z1597,(R Z2537 u81 81),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,Z901,(R Z1658 u92 92),Z2600⟩,⟨⟨(R u79 Z344 79),Z3875,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z509,Z3989,Z509,Z509⟩,(R Z1282 u81 81),(R (R Z2164 u110 110) u122 122),Z3296⟩,⟨⟨(R u46 Z691 46),Z4078,(R u46 Z691 46),(R u46 Z691 46)⟩,Z1525,Z2383,Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3757,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,Z1729,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z408 1),Z3907,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z544 79),(R Z4023 u20 20),(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1339 u122 122),(R Z2217 u123 123),Z3317⟩,⟨⟨(R u79 Z763 79),Z4099,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1546,Z2416,Z3566⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,(R Z984 u81 81),(R u36 Z1775 36),(R u120 Z2790 120)⟩,⟨⟨Z465,Z3927,Z465,Z465⟩,Z1190,Z2020,(R u121 Z3138 121)⟩,⟨⟨Z576,Z4041,Z576,Z576⟩,(R Z1393 u123 123),(R Z2271 u100 100),Z3378⟩,⟨⟨Z793,Z4127,Z793,Z793⟩,(R u79 Z1582 79),Z2467,Z3608⟩⟩,⟨⟨⟨Z284,Z3823,Z284,Z284⟩,(R u21 Z1049 21),(R (R u36 Z1839 36) u44 44),(R u120 Z2837 120)⟩,⟨⟨Z489,Z3947,Z489,Z489⟩,(R u120 Z1226 120),(R u57 Z2074 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z617 u92 92),Z4059,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1500,(R u46 Z2336 46),Z3434⟩,⟨⟨Z814,Z4146,Z814,Z814⟩,Z1606,Z2548,Z3653⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
