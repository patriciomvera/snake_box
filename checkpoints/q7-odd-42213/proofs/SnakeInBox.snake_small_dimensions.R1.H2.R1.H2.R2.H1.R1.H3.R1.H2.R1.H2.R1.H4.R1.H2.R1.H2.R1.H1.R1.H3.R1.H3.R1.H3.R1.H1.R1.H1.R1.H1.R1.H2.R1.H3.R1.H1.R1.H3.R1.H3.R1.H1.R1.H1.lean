import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2720985 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139648580960286) (lf 286725) (lf 286725)) (lf 7449468967) (lf 1744981) (lf 17114816731)) (node (node (lf 918828891648401540) (lf 15302418532) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819341499) (lf 105181121517887267174711324) (lf 3522841)) (node (lf 10404368998033204142098) (lf 55530505183301) (lf 141302345441489) (lf 3473749)) (node (lf 10773348923200854310916) (lf 5436448781) (lf 7315693645) (lf 3506559))) (node (node (node (lf 2483134469) (lf 12080971828) (lf 2483134469) (lf 2483134469)) (lf 4362477615) (lf 990910679573102740) (lf 1153060609606779068)) (node (node (lf 114910844559501) (lf 136352864600136) (lf 114910844559501) (lf 114910844559501)) (lf 68723570810909) (lf 139103053652125) (lf 3326247)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 128108474425509) (lf 3490145)) (node (lf 11745419399) (lf 5436465223) (lf 8523735119) (lf 10603446296))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (lf 1532083) (lf 136904298930389) (lf 141304359002361)) (node (node (lf 46732801122323) (lf 138552827412566) (lf 46732801122323) (lf 46732801122323)) (lf 69823350956063) (lf 52232641437727) (lf 3211583)) (node (lf 1318945) (lf 44535120453701) (lf 13208364209916231598118) (lf 3285391)) (node (lf 483363) (lf 8781650092566125265038) (lf 1657384043480219696) (lf 17046683672))) (node (node (node (lf 9739988966106397196292) (lf 15033172032) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 846776247694688404) (lf 53332555817045) (lf 3416479)) (node (node (lf 954848892909928580) (lf 16913358972) (lf 954848892909928580) (lf 954848892909928580)) (lf 35738356260897) (lf 140202699514015) (lf 3293511)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 136904835899561) (lf 3506553)) (node (lf 7315234829) (lf 123709085556881) (lf 25233924200) (lf 138548935098396)))) (node (node (node (node (lf 1106053) (lf 548899) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 1531274456545771540) (lf 68727732019293)) (node (node (lf 87420906365063) (lf 16643981379) (lf 87420906365063) (lf 87420906365063)) (lf 16845889723) (lf 139103053766869) (lf 3440925)) (node (lf 120407194837147) (lf 55531042086981) (lf 9445746396616225063072) (lf 3408215)) (node (lf 99517145063557) (lf 7315628109) (lf 68726792429645) (lf 11275468816))) (node (node (node (lf 10000343173) (lf 13423149128) (lf 10000343173) (lf 10000343173)) (lf 97318524493969) (lf 188022327492678) (lf 1720444884832075870)) (node (node (lf 7674638256168252850316) (lf 123159530176596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 139100906021045) (lf 53332690034775) (lf 3309867)) (node (lf 52231030431771) (lf 5302198343) (lf 130307497435301) (lf 3391845)) (node (lf 128104447402149) (lf 6375989319) (lf 140203773255855) (lf 524312))) (node (node (node (lf 1122439) (lf 123157382692916) (lf 1122439) (lf 1122439)) (lf 3557187605) (lf 1117015867454570708) (lf 141304291885304)) (node (node (lf 46732801155093) (lf 15772418144) (lf 46732801155093) (lf 46732801155093)) (lf 11732696719620923932702) (lf 123710025195735) (lf 3350935)) (node (lf 53328528793625) (lf 12101532526851584983048) (lf 1908841) (lf 3457393)) (node (lf 1532077) (lf 6510223439) (lf 811091) (lf 98966515908636))) (node (node (node (lf 110512261111941) (lf 16643981376) (lf 110512261111941) (lf 110512261111941)) (lf 1564839) (lf 51133398294557) (lf 3547567)) (node (node (lf 1761427) (lf 139654620758136) (lf 1761427) (lf 1761427)) (lf 11806208975238779502624) (lf 53332690051153) (lf 3457353)) (node (lf 123705863954589) (lf 1794253) (lf 128108407095464) (lf 3375485)) (node (lf 12684992677) (lf 1008921229322190992) (lf 17181909208) (lf 98966650126366)))) (node (node (node (node (lf 1597575) (lf 14362001443) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 119311307530389) (lf 1711436586065559612)) (node (node (lf 113811198713999) (lf 17046683715) (lf 113811198713999) (lf 113811198713999)) (lf 68723839311931) (lf 139103322218709) (lf 3178789)) (node (lf 85835946946058649289785356) (lf 97926681115943859833552900) (lf 1876069) (lf 3539287)) (node (lf 125906229502117) (lf 15906513101) (lf 139104127590573) (lf 116557896908816))) (node (node (node (lf 11074117765) (lf 15302197348) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 999917878962176198) (lf 141304358985951)) (node (node (lf 1812111379) (lf 136353669906516) (lf 1812111379) (lf 1812111379)) (lf 139100905971869) (lf 69825498701911) (lf 3277107)) (node (lf 14966595743) (lf 5839118407) (lf 1062975421309026468) (lf 3539301)) (node (lf 792726454291169416) (lf 7449731087) (lf 7449747505) (lf 14227767320))) (node (node (node (lf 1368199) (lf 136351522422836) (lf 1368199) (lf 1368199)) (lf 33538661720085) (lf 6376087635) (lf 3162371)) (node (node (lf 99516339626131) (lf 15301697636) (lf 99516339626131) (lf 99516339626131)) (lf 140200551866527) (lf 123710025162911) (lf 3473729)) (node (lf 18143888220177) (lf 128107668906183) (lf 991337) (lf 3359091)) (node (lf 128655344124076) (lf 6510223433) (lf 2056419) (lf 109961632350236))) (node (node (node (lf 42333143965709) (lf 13423370312) (lf 42333143965709) (lf 42333143965709)) (lf 8120606745) (lf 53332555767837) (lf 3244301)) (node (lf 1761415) (lf 680003) (lf 12986944728738600452128) (lf 3244363)) (node (lf 303139) (lf 1925327) (lf 876643) (lf 3473789)) (node (lf 15906349229) (lf 5704933395) (lf 8523849851) (lf 116558836432926)))) (node (node (node (node (lf 872488965) (lf 1925155) (lf 872488965) (lf 872488965)) (lf 16040583343) (lf 990910679573217476) (lf 141304224653501)) (node (node (lf 44533509398543) (lf 123158724870216) (lf 44533509398543) (lf 44533509398543)) (lf 68723839311925) (lf 139103322218653) (lf 3211559)) (node (lf 121506572230797) (lf 117111478853765) (lf 13134568226422340206660) (lf 3375457)) (node (lf 1368103) (lf 15906611405) (lf 1957999) (lf 9664552976))) (node (node (node (lf 13221798021) (lf 16912810108) (lf 13221798021) (lf 13221798021)) (lf 11289668610479358230546) (lf 123709622509769) (lf 1153061709118554302)) (node (node (lf 1728659) (lf 125358687682646) (lf 1728659) (lf 1728659)) (lf 1135011022429847708) (lf 69825498701855) (lf 3522869)) (node (lf 12819095695) (lf 927851487757353094) (lf 7449894983) (lf 3457383)) (node (lf 1044931881915941000) (lf 14027448463) (lf 1657385143260479568) (lf 876568))) (node (node (node (lf 40133852209159) (lf 1597504) (lf 40133852209159) (lf 40133852209159)) (lf 103915996881045) (lf 14967070931) (lf 3260675)) (node (node (lf 117108525670533) (lf 139653278580836) (lf 117108525670533) (lf 117108525670533)) (lf 140200551768223) (lf 140202699612375) (lf 3227973)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 7047258185) (lf 3408249)) (node (lf 4094009381) (lf 123709085573321) (lf 1859763) (lf 125354795368476))) (node (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 4228358203) (lf 51132995575837) (lf 3375385)) (node (lf 1269787) (lf 1728707) (lf 1585320401323032608) (lf 3178833)) (node (lf 1351717) (lf 1679437) (lf 1925347) (lf 3383707)) (node (lf 4228259887) (lf 14698586323) (lf 8523833403) (lf 10604077086))))) (node (node (node (node (node (lf 286727) (lf 1376291) (lf 286727) (lf 286727)) (lf 7449600047) (lf 51132995624981) (lf 17114816699)) (node (node (lf 918828892453707908) (lf 1925187) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685107355) (lf 123709890978005) (lf 3277083)) (node (lf 10404369013426366930962) (lf 55531042054213) (lf 9445746397716005191888) (lf 3490133)) (node (lf 99517413531813) (lf 6241755205) (lf 7315693613) (lf 3539327))) (node (node (node (lf 4630683653) (lf 1376320) (lf 4630683653) (lf 4630683653)) (lf 4362477613) (lf 1761367) (lf 1139548160517701820)) (node (node (lf 114910844690577) (lf 138551887888456) (lf 114910844690577) (lf 114910844690577)) (lf 68723570745373) (lf 9298167940976811344076) (lf 3162411)) (node (lf 8117414157133615939724) (lf 7822338331541218279556) (lf 125909316706469) (lf 3514795)) (node (lf 95668787273862) (lf 6376005711) (lf 8523735087) (lf 286744))) (node (node (node (lf 2617368583) (lf 109963242962996) (lf 2617368583) (lf 2617368583)) (lf 1466515) (lf 136903762026697) (lf 141304359002337)) (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (lf 69823216705567) (lf 69825364418591) (lf 3277119)) (node (lf 18144022470681) (lf 44535120453641) (lf 1612345847780524070) (lf 3375473)) (node (lf 876603) (lf 1712209) (lf 1007715) (lf 86871887822876))) (node (node (node (lf 92918464454791) (lf 15301640256) (lf 92918464454791) (lf 92918464454791)) (lf 103366241058964) (lf 68725987057755) (lf 3449251)) (node (node (lf 954862087049461892) (lf 17046683755) (lf 954862087049461892) (lf 954862087049461892)) (lf 4362592305) (lf 8265145767599913156766) (lf 3375433)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 128108474212521) (lf 3539321)) (node (lf 11879686309) (lf 123709085524113) (lf 141303956185305) (lf 139648446742556)))) (node (node (node (node (lf 1204357) (lf 1597475) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 1531270608053633044) (lf 68726792364093)) (node (node (lf 113809185431687) (lf 16644595832) (lf 113809185431687) (lf 113809185431687)) (lf 9224227824150620029082) (lf 121510733455517) (lf 3522845)) (node (lf 981886983952621714) (lf 55531042021381) (lf 1859683) (lf 3424599)) (node (lf 125906229469349) (lf 7315496973) (lf 68726792429613) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 14228455508) (lf 11074084997) (lf 11074084997)) (lf 97318390276241) (lf 188022797295686) (lf 1720444884832075838)) (node (node (lf 7674638256168252850312) (lf 125358553464916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139100906021021) (lf 69825498701915) (lf 3326251)) (node (lf 10551960982613844549658) (lf 5839069255) (lf 1062977070778040516) (lf 3424613)) (node (lf 128104984289447) (lf 7449731143) (lf 131407344681134) (lf 548888))) (node (node (node (lf 1171591) (lf 125356405981236) (lf 1171591) (lf 1171591)) (lf 29140480991253) (lf 1117015867454570696) (lf 141304291885280)) (node (node (lf 46731190509573) (lf 136354475212896) (lf 46731190509573) (lf 46731190509573)) (lf 11732696719620923834398) (lf 140202833862875) (lf 3375425)) (node (lf 35736342749201) (lf 12101532530700077023240) (lf 860261) (lf 3482023)) (node (lf 1532079) (lf 53331750395977) (lf 811059) (lf 10469507100))) (node (node (node (lf 110512261177481) (lf 16912449600) (lf 110512261177481) (lf 110512261177481)) (lf 12752142502) (lf 68725718605853) (lf 3383707)) (node (node (lf 1302663) (lf 139654889193596) (lf 1302663) (lf 1302663)) (lf 1597507) (lf 53332690051105) (lf 3490121)) (node (lf 123705863954577) (lf 1925325) (lf 1925227) (lf 3391869)) (node (lf 11611185293) (lf 1728595) (lf 16712007896) (lf 10603724830)))) (node (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (lf 11745419407) (lf 121510330785941) (lf 1711436585126035516)) (node (node (lf 927837191354310790) (lf 17047249022) (lf 927837191354310790) (lf 927837191354310790)) (lf 68723570860085) (lf 123709890928797) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 117111747322053) (lf 59930162520133) (lf 3277149)) (node (lf 125905692565637) (lf 14027432077) (lf 130307497500845) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 1376363) (lf 13221601413) (lf 13221601413)) (lf 3959857203) (lf 123709622509781) (lf 141304358985919)) (node (node (lf 1220755) (lf 138552693194836) (lf 1220755) (lf 1220755)) (lf 139100905906333) (lf 53332690001951) (lf 3375413)) (node (lf 10671579279) (lf 5839052807) (lf 1062977070777794724) (lf 3359079)) (node (lf 1044931881915957412) (lf 14027448519) (lf 7315726417) (lf 14362001432))) (node (node (node (lf 1630343) (lf 138550545711156) (lf 1630343) (lf 1630343)) (lf 11363464594523139899412) (lf 8255168603) (lf 3187075)) (node (node (lf 117108525670547) (lf 15772450916) (lf 117108525670547) (lf 117108525670547)) (lf 12819226783) (lf 140202833862863) (lf 3522881)) (node (lf 35736342732825) (lf 119310502109321) (lf 860233) (lf 3391859)) (node (lf 1417261) (lf 5436416017) (lf 2056403) (lf 116558702215196))) (node (node (node (lf 9887797121270329483268) (lf 14227767363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8120705049) (lf 68725987057741) (lf 3326221)) (node (lf 117658348568710) (lf 811075) (lf 1585320401457348640) (lf 3260747)) (node (lf 319523) (lf 1794243) (lf 1007723) (lf 3506557)) (node (lf 15906218125) (lf 6107619411) (lf 8389615707) (lf 117658348077086)))) (node (node (node (node (lf 1409359877) (lf 16643981347) (lf 1409359877) (lf 1409359877)) (lf 16040452239) (lf 990910679573217428) (lf 141304224522429)) (node (node (lf 26939175837705) (lf 125357748158536) (lf 26939175837705) (lf 26939175837705)) (lf 68723839311917) (lf 139103053717709) (lf 3227943)) (node (lf 103914654638229) (lf 125907571875973) (lf 13134568226422340206628) (lf 3408225)) (node (lf 1324083581831888902) (lf 15906480269) (lf 1040495) (lf 136349106503696))) (node (node (node (lf 7231862348606289805445) (lf 17047027838) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1482931) (lf 136904298930391) (lf 1153061709118423230)) (node (node (lf 1220629) (lf 14362173526) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 69825364451415) (lf 3227961)) (node (lf 14966579343) (lf 963880284776317062) (lf 7449894951) (lf 3506535)) (node (lf 368675) (lf 13893165199) (lf 1657385143260479536) (lf 1925144))) (node (node (node (lf 13745036271621) (lf 13422362688) (lf 13745036271621) (lf 13745036271621)) (lf 103366241173668) (lf 14967070875) (lf 3293443)) (node (node (lf 117110136348821) (lf 16643981419) (lf 117110136348821) (lf 117110136348821)) (lf 1144019321196232862) (lf 140202699612319) (lf 3162439)) (node (lf 53330676293661) (lf 8560226109437932765320) (lf 66527500738633) (lf 3424633)) (node (lf 3020201997) (lf 123709085573265) (lf 1728691) (lf 10469859356))) (node (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 4094124083) (lf 68725718556701) (lf 3408153)) (node (lf 17044376608787) (lf 1859779) (lf 123710025212121) (lf 3375445)) (node (lf 55528894341157) (lf 5436448837) (lf 2056427) (lf 3408255)) (node (lf 7449485359) (lf 14295916691) (lf 17114833147) (lf 15771877406))))) (node (node (node (node (node (lf 286739) (lf 12080021539) (lf 286739) (lf 286739)) (lf 7449468943) (lf 51132995510293) (lf 9372081034554964132026)) (node (node (lf 9961593097067841052678) (lf 1597547) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 16845873339) (lf 139103322218715) (lf 3326235)) (node (lf 87421711769747) (lf 46734143692805) (lf 8302034753247350751392) (lf 3539285)) (node (lf 95119098552453) (lf 7315497029) (lf 8389501005) (lf 9663873040))) (node (node (node (lf 4630814725) (lf 1376323) (lf 4630814725) (lf 4630814725)) (lf 4362477585) (lf 1540282755446358086) (lf 1153060608667254972)) (node (node (lf 6493974569610265067656) (lf 139651399532616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 95507501207548606221221916) (lf 8265136760400524181660) (lf 3195179)) (node (lf 8117414157133615890572) (lf 8412634141899923931268) (lf 130307766132901) (lf 3539297)) (node (lf 97318121824421) (lf 7449747535) (lf 8523735119) (lf 1376280))) (node (node (node (lf 4765048839) (lf 116560312827956) (lf 4765048839) (lf 4765048839)) (lf 1482805) (lf 136904298930377) (lf 141304358969569)) (node (node (lf 46731190542357) (lf 125359358771296) (lf 46731190542357) (lf 46731190542357)) (lf 69823216607263) (lf 69825364353055) (lf 3309887)) (node (lf 35736342749213) (lf 44535120437257) (lf 1612349146718060582) (lf 3408241)) (node (lf 10994736881380318609442) (lf 53331750412361) (lf 1007699) (lf 10469269532))) (node (node (node (lf 110512261111943) (lf 876608) (lf 110512261111943) (lf 110512261111943)) (lf 1564851) (lf 53332555816989) (lf 3482023)) (node (node (lf 1302675) (lf 17047576702) (lf 1302675) (lf 1302675)) (lf 4362592289) (lf 9371954918371161129118) (lf 3408201)) (node (lf 87046200935750735069642768) (lf 1695949) (lf 136904835670185) (lf 3187075)) (node (lf 12685025453) (lf 1008921229322191048) (lf 140754200363224) (lf 10603487262)))) (node (node (node (node (lf 1597573) (lf 13422362659) (lf 1597573) (lf 1597573)) (lf 11879702671) (lf 12544200348022960848916) (lf 1711436586065690716)) (node (node (lf 96217938927759) (lf 16912449603) (lf 96217938927759) (lf 96217938927759)) (lf 1548349) (lf 139103053766813) (lf 3522847)) (node (lf 1286173) (lf 97926090784102505085681668) (lf 827491) (lf 3473751)) (node (lf 125905424130181) (lf 14027432133) (lf 110016824868412175078228012) (lf 9664200720))) (node (node (node (lf 13221568645) (lf 14362673238) (lf 13221568645) (lf 13221568645)) (lf 97318457409704) (lf 14564384979) (lf 1720444884831944766)) (node (node (lf 7674638256168252833928) (lf 14227955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996946589) (lf 53332690034719) (lf 3522863)) (node (lf 10551960982613844549646) (lf 47833655336967) (lf 1062977070778040484) (lf 3457381)) (node (lf 128104984289445) (lf 5302181903) (lf 7449976913) (lf 1597464))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 4094074901) (lf 6376104027) (lf 141304291852512)) (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 12819325087) (lf 123710025162959) (lf 3408193)) (node (lf 53328528793617) (lf 12101532530700077006856) (lf 8121032805) (lf 3506545)) (node (lf 1925295) (lf 5436448841) (lf 679987) (lf 10469531676))) (node (node (node (lf 900812293645844612) (lf 17046683712) (lf 900812293645844612) (lf 900812293645844612)) (lf 4362510361) (lf 53332555767885) (lf 3293449)) (node (lf 14429708423) (lf 565315) (lf 53332555735073) (lf 3162443)) (node (lf 123705863938193) (lf 1695939) (lf 893035) (lf 3416479)) (node (lf 15906218149) (lf 5839167571) (lf 140754200363224) (lf 13087522846)))) (node (node (node (node (lf 106662426886276) (lf 15301640227) (lf 106662426886276) (lf 106662426886276)) (lf 16040452263) (lf 121510599237781) (lf 141304224768221)) (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 68723570860061) (lf 139103322218701) (lf 3309861)) (node (lf 85837127663781805736230924) (lf 125907840344261) (lf 59930162520101) (lf 3211615)) (node (lf 125906229436549) (lf 14832738501) (lf 1067481769849749676) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 1925288) (lf 11074183301) (lf 11074183301)) (lf 3557187603) (lf 119311441764553) (lf 140204578693311)) (node (node (lf 14161191059) (lf 139652204838996) (lf 14161191059) (lf 14161191059)) (lf 851282596235411612) (lf 69825498701903) (lf 3424565)) (node (lf 12819095707) (lf 98530627489893313900199942) (lf 7449944135) (lf 3408231)) (node (lf 1044928033423917192) (lf 14966989007) (lf 7315529777) (lf 15033171992))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 103915996995749) (lf 6376087579) (lf 3227907)) (node (node (lf 117110136283283) (lf 136354743648356) (lf 117110136283283) (lf 117110136283283)) (lf 17114325167) (lf 123710025097375) (lf 3547567)) (node (lf 53328528777241) (lf 128107668906121) (lf 8121032777) (lf 3252619)) (node (lf 3288703013) (lf 6510223377) (lf 2056371) (lf 117658213859356))) (node (node (node (lf 86321394720901) (lf 14228676692) (lf 86321394720901) (lf 86321394720901)) (lf 171531867521076) (lf 68725987057693) (lf 3293455)) (node (lf 2214797321) (lf 1614019) (lf 12986944728738600452128) (lf 3293515)) (node (lf 417827) (lf 1925339) (lf 1941739) (lf 3539325)) (node (lf 1433647) (lf 5839151123) (lf 8389615675) (lf 123155906297886)))) (node (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (lf 8781505959783715618958) (lf 972894631594852500) (lf 1153060609606910172)) (node (node (lf 44531361882121) (lf 13422649416) (lf 44531361882121) (lf 44531361882121)) (lf 68723839311901) (lf 121510330736797) (lf 3260711)) (node (lf 6936696433977169445004) (lf 125908377247941) (lf 13134550210374361710628) (lf 3440993)) (node (lf 11745435815) (lf 8707854109071898083468) (lf 909391) (lf 139647641436176))) (node (node (node (lf 1105927) (lf 12080119860) (lf 1105927) (lf 1105927)) (lf 12550840499) (lf 136903762043081) (lf 1153061708313116862)) (node (node (lf 15944596496403) (lf 15772336214) (lf 15944596496403) (lf 15944596496403)) (lf 69823350956091) (lf 52232909938719) (lf 3440955)) (node (lf 14966841503) (lf 963883583311200390) (lf 1612349146718289990) (lf 3309933)) (node (lf 385059) (lf 16040845519) (lf 1657385143260282928) (lf 16643981336))) (node (node (node (lf 40133852209157) (lf 14227767360) (lf 40133852209157) (lf 40133852209157)) (lf 103366241173652) (lf 9224371956933029675162) (lf 3326211)) (node (node (lf 117110136283269) (lf 16644923512) (lf 117110136283269) (lf 117110136283269)) (lf 4362592317) (lf 140202699579599) (lf 3211591)) (node (lf 35736342700049) (lf 8560262138234951729288) (lf 8121032777) (lf 3449251)) (node (lf 7315234853) (lf 123709085556937) (lf 137454121795762) (lf 15771861020))) (node (node (node (lf 95118293049477) (lf 15033983072) (lf 95118293049477) (lf 95118293049477)) (lf 8254906427) (lf 68725718491165) (lf 3424537)) (node (lf 32437673631771) (lf 1613893) (lf 141302345490653) (lf 3391829)) (node (lf 55528894275589) (lf 6241787981) (lf 1941613) (lf 3441023)) (node (lf 4228243495) (lf 14698602707) (lf 16980599003) (lf 136350046027806))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 524323) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 91277957943850287122137102) (lf 1531274456545771588) (lf 2072701)) (node (node (lf 9961593105863934074886) (lf 1925315) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819325083) (lf 123709890977949) (lf 3391773)) (node (lf 102815008792731) (lf 55530236715013) (lf 9445746397716005126304) (lf 3359063)) (node (lf 125905692598437) (lf 5167947789) (lf 8389500973) (lf 86871082516496))) (node (node (node (lf 9463472261) (lf 1597608) (lf 9463472261) (lf 9463472261)) (lf 11215908654132681342992) (lf 188022797295698) (lf 2089087)) (node (node (lf 7674566190327676371080) (lf 117661971955796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103916399665309) (lf 1826911) (lf 3244331)) (node (lf 1302559) (lf 1630279) (lf 128108474179749) (lf 3375461)) (node (lf 92919941079177) (lf 5436465167) (lf 8523735087) (lf 12080021528))) (node (node (node (lf 9597689991) (lf 117659824472116) (lf 9597689991) (lf 9597689991)) (lf 3557187621) (lf 1008925627905638600) (lf 141304224751841)) (node (node (lf 46730922074117) (lf 15033262176) (lf 46730922074117) (lf 46730922074117)) (lf 11732417495893935505438) (lf 105785658228184424664121374) (lf 3326271)) (node (lf 35736342749209) (lf 12101532530700077023300) (lf 1612349146315407398) (lf 3441009)) (node (lf 1433773) (lf 5436465225) (lf 1007667) (lf 11275567132))) (node (node (node (lf 92918464454789) (lf 1925184) (lf 92918464454789) (lf 92918464454789)) (lf 1466535) (lf 68725718605909) (lf 3514795)) (node (node (lf 14429708435) (lf 138555109113976) (lf 14429708435) (lf 14429708435)) (lf 4362575921) (lf 1843297) (lf 3424585)) (node (lf 88521357631633) (lf 1679555) (lf 136355080077512) (lf 3219847)) (node (lf 15906250925) (lf 941365585509941392) (lf 17181909224) (lf 11275583518)))) (node (node (node (node (lf 1204359) (lf 14227767331) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 1531274456545656852) (lf 1711436586065690684)) (node (node (lf 113810124972175) (lf 16913031292) (lf 113810124972175) (lf 113810124972175)) (lf 35738222026805) (lf 123709890928845) (lf 3326241)) (node (lf 51131384569883) (lf 97926681079912863791333380) (lf 128658163130562) (lf 3490135)) (node (lf 99517413499013) (lf 14832771277) (lf 139104127590605) (lf 13087408144))) (node (node (node (lf 10000375941) (lf 15033761888) (lf 10000375941) (lf 10000375941)) (lf 97318457409680) (lf 14967054551) (lf 1720444884026638398)) (node (node (lf 1204243) (lf 15772319828) (lf 1204243) (lf 1204243)) (lf 139100905971885) (lf 53332690001999) (lf 3309873)) (node (lf 12819112095) (lf 4899528711) (lf 1044961022799544484) (lf 3506533)) (node (lf 128104447385737) (lf 7449862223) (lf 7449944145) (lf 13422362648))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 3557072917) (lf 6241869851) (lf 141304157634784)) (node (node (lf 46732801122309) (lf 139653010145376) (lf 46732801122309) (lf 46732801122309)) (lf 17114325179) (lf 140202833862871) (lf 3440961)) (node (lf 53330676293663) (lf 119310502125765) (lf 7047258185) (lf 3539313)) (node (lf 1925307) (lf 6510223437) (lf 1666398938913718322) (lf 13087506460))) (node (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (lf 8120705077) (lf 68725987057749) (lf 3178765)) (node (lf 1761439) (lf 581699) (lf 1585320401457348688) (lf 3195211)) (node (lf 123156108132508) (lf 1794255) (lf 909419) (lf 3441021)) (node (lf 12684992653) (lf 6107603027) (lf 2056315) (lf 109961766567966)))) (node (node (node (node (lf 1089541) (lf 876579) (lf 1089541) (lf 1089541)) (lf 12819226767) (lf 119311307415701) (lf 141304224768189)) (node (node (lf 44531361898505) (lf 117661166649416) (lf 44531361898505) (lf 44531361898505)) (lf 35738221977645) (lf 123709890863261) (lf 3326245)) (node (lf 103914386186389) (lf 125908377215173) (lf 55531981545509) (lf 3318163)) (node (lf 1026915284316102788) (lf 15906480325) (lf 1135037413930401964) (lf 125353990062096))) (node (node (node (lf 13221666949) (lf 16644374648) (lf 13221666949) (lf 13221666949)) (lf 3959840787) (lf 136903762043093) (lf 1153061709118554334)) (node (node (lf 1269907) (lf 123159664394326) (lf 1269907) (lf 1269907)) (lf 1135011022429913260) (lf 53332689936415) (lf 3506485)) (node (lf 14966579355) (lf 118211393167559) (lf 7047012391) (lf 3424615)) (node (lf 1044931881915957384) (lf 16040730831) (lf 7047094321) (lf 15301640216))) (node (node (node (lf 13745036271623) (lf 548928) (lf 13745036271623) (lf 13745036271623)) (lf 103915996995733) (lf 14832853147) (lf 3252619)) (node (node (lf 99516339626117) (lf 138553766936676) (lf 99516339626117) (lf 99516339626117)) (lf 17114325151) (lf 140202833862815) (lf 3178821)) (node (lf 35736342732817) (lf 8560262142083443769540) (lf 8121032805) (lf 3375481)) (node (lf 7315267629) (lf 101553310987325458780586000) (lf 1859795) (lf 123155772080156))) (node (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (lf 171531867422744) (lf 68725718556749) (lf 3326223)) (node (lf 1261025489527668744) (lf 1630403) (lf 1585320401457250336) (lf 3342667)) (node (lf 811043) (lf 1053962173398220994) (lf 1958123) (lf 3359103)) (node (lf 3288719399) (lf 14430150867) (lf 8523833435) (lf 125354929586206)))) (node (node (node (node (lf 4630585349) (lf 17046683683) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 990909030104334484) (lf 1153060609606910140)) (node (node (lf 97316511015053) (lf 15772221512) (lf 97316511015053) (lf 97316511015053)) (lf 68723570810925) (lf 139103053717661) (lf 3309863)) (node (lf 8117288054694580748428) (lf 117111747289221) (lf 13134568226422339960868) (lf 3473761)) (node (lf 11342766215) (lf 1695823) (lf 909359) (lf 10469212184))) (node (node (node (lf 1006706695) (lf 12080144436) (lf 1006706695) (lf 1006706695)) (lf 12148170899) (lf 123709622493385) (lf 1148555359906676926)) (node (node (lf 46730922074131) (lf 136353804124246) (lf 46730922074131) (lf 46730922074131)) (lf 69823350956079) (lf 69825364418639) (lf 3178813)) (node (lf 8191210140627843104910) (lf 1646665) (lf 1612349146718289958) (lf 3342701)) (node (lf 483375) (lf 16040714383) (lf 1657385142991847472) (lf 16912449560))) (node (node (node (lf 40133852274697) (lf 14362001472) (lf 40133852274697) (lf 40133852274697)) (lf 99517749035156) (lf 1810525) (lf 3350935)) (node (node (lf 810733704834072708) (lf 16912449643) (lf 810733704834072708) (lf 810733704834072708)) (lf 35738356260913) (lf 140202699579551) (lf 3227975)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 136904835899593) (lf 3473785)) (node (lf 7315365933) (lf 114912724066449) (lf 2039929) (lf 136349911810076))) (node (node (node (lf 112710479093893) (lf 15301640259) (lf 112710479093893) (lf 112710479093893)) (lf 94905178124558541550665754) (lf 105181121531399715726917660) (lf 3473689)) (node (lf 50029859676187) (lf 46734412161093) (lf 123710025179345) (lf 3424597)) (node (lf 10773132750418740527108) (lf 7315529805) (lf 8389501029) (lf 3473791)) (node (lf 3154436111) (lf 8043744303020015894674) (lf 16980598971) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1092476c32b0849 0x1c72477c331095e 0x98a478c67d0eba 0x63e06b818f055a) (w 0x23ce06b818904c5 0x109a47ac5f10c59 0x7ac08e48f787da 0x171420348f983d2)) (q (w 0x1dbc38088fb8c1a 0x1cac39686630cca 0x15fc18185590a3e 0x23f62e2862c8ccb) (w 0x1d1447fc76d0e51 0x240e259842a9203 0x1b8c482c7790e0d 0x24263b6876a920f))) (q (q (w 0x2436306890b8e36 0x1624239890f89e6 0x244e2cd862a9223 0x42a48ac5d30c6d) (w 0x245e08f81250506 0x246630e85d30835 0x102248dc5fb0c39 0x1de43bb491d87da)) (q (w 0x18b4490c769123f 0x248e2f884c30c22 0x1834492c9090e89 0x1d0434e49278b72) (w 0x24a6320891a8d3b 0x21ac495c64710c1 0x24be286853c925b 0x214442184431089)))) (q (q (q (w 0x1ebc22187b09263 0x11143da49338f7a 0x1a1a49ac7bd0f5e 0x1de43ab46878eda) (w 0x1de437d49378eee 0x173a49dc7071273 0x1b323a8c66b0ea2 0x1904435493d8eda)) (q (w 0x18824a0c86d127f 0x1de438c49438bf6 0x13dc4a3c777128b 0x17ec15786209293) (w 0x19042f2494b8c86 0x253e2a885be929b 0x2546333872109ed 0x1c324a9c94110d1))) (q (q (w 0x17b24aac7390e96 0x1db437e49578aca 0x218a4adc71b12b3 0x257641188690ac2) (w 0x208c42d856310c5 0x25164a2870692bf 0x19844b0c71b09f1 0x251421249638dfa)) (q (w 0x19ac3bb862e92cb 0x1c8c39049678e32 0x13d63c084f50e43 0x1bfa4b4c5f10c51) (w 0x103434486ff8eba 0x17143144689822a 0x25b64a4862c92d7 0x18aa4b7c3130831))))) (q (q (q (q (w 0x17ec30f49718be2 0x62c46981d092e7 0x1de436549758306 0x25e6321894292ef) (w 0x7424bdc7790ed1 0xc4c210497d8306 0x25fe1cd86228627 0x1d0a4c0c59b0c5d)) (q (w 0x261639989838ef2 0x1bd24c3c5650bd5 0x7141b186a90e2e 0x262e2f488a09313) (w 0x3544c6c23f04b9 0x26460c18262931f 0x1aae0e2865f0d55 0x18824c9c3f70835))) (q (q (w 0x127c20d49958562 0x266611d825c932f 0x524cdc1e303a1 0x1d2c380488b9116) (w 0x1474205899d8e5a 0x26862ab87b6933f 0x36c4d1c2b104b9 0xb3e16781d0934b)) (q (w 0x103a4bbc9770eed 0x1c8c38149a792c6 0x26ae32085e69353 0x1d6a312c57d0c49) (w 0x25643ac49ad8eba 0x26c63bc8732935f 0x7124d9c5f70c59 0x260c3bb46a98d52)))) (q (q (q (w 0x26524dac62b1307 0x7940e849b78932 0x26ee4d785e09373 0x4523f6c7ed0029) (w 0x8ec4d149bd88ea 0x26fe3ae876e9347 0x18424e0c57f0c25 0x127418949c388ea)) (q (w 0x2716490860e8627 0x165a49ec93d0ed5 0xc5c29749c7872e 0x272e22185ea9393) (w 0x1c2a4e6c14f0f41 0x27463be89cf8eba 0x1d7437349d3884a 0xd2c4ebc71d13ab))) (q (q (w 0x18da4edc4f713b3 0x1d5432a49dd8bf6 0x14bc0f6859693bf 0x7b40dc49e18a56) (w 0x7424f1c59703ce 0x1bc2154c2a9055e 0x277e1b1800713be 0x1842486c90d09dd)) (q (w 0x279e27c89e59216 0x1bc24bec97d04bd 0x170c28d49e98eaa 0x27b611d825e93d7) (w 0x1b924f7c4b10849 0xd1c4f8c6fd0eda 0xaac15981d093e7 0x27d64a3862c8557)))))) (q (q (q (q (q (w 0x25b616084b912d9 0x271a32ec65f0cb9 0x14b40dc852f03ce 0x172428c465f8316) (w 0x1bf43948407138f 0x1c8427747298cc2 0x1c8c38749f78f02 0x2636068898c8e1f)) (q (w 0x268a4fcc0d11345 0xb8447a49fb81ae 0x1da43be84f30c22 0x1c2c33586630e32) (w 0x17c41f684250e0e 0x17c430642e188de 0x11c406684088e17 0x27fe2f8861093fb))) (q (q (w 0x13e2500c3d109ed 0x25942794a039216 0x218c181885a92cb 0x281e1e884f8940b) (w 0x1792504c9e509e5 0x180c0e84a0b886e 0x283e2218828941b 0x1baa508c5870c1d)) (q (w 0x19a43404a138e46 0x28561ea84f68d03 0x1f2250bc303080d 0xf0c27c4a19818a) (w 0x287637f876e9437 0x287e30885c50811 0x198c333876f0e06 0x1a331c6b50d6e)))) (q (q (q (w 0x184232ac6570caa 0x15fc44d4657851a 0x210c181884a8d6b 0x28861c2860c8d6f) (w 0x1ae2511c23b04b5 0x64451146698cd2 0x289617e852e8d73 0x712513c26d10b5)) (q (w 0x287420446a78d4e 0x1462515c60d1453 0x1bc41b14a2d8b86 0xab415381d08de3) (w 0x28c643387cb145f 0x25f249ec93d0c25 0x25f62bd85d5050a 0x1d22519c5c50c21))) (q (q (w 0x28d638f87498e96 0xd1a51bc4f90b82 0x28ee27c8a3993ae 0x28f61e883030ab2) (w 0x28fe1818559068d 0x290646b864111b1 0x180426d810908b9 0x290e1e889a688bb)) (q (w 0x1f42522c8ff0dc9 0xd412e4a47818a 0x292e0f4825c9493 0x19fc526c74b0dd1) (w 0x28660648a188cff 0x102a527c5910a59 0x1f2a528c52f05fa 0x19ea529c16102aa))))) (q (q (q (q (w 0x11b42034a5592b2 0x194c328800694af 0x194e05c85dc8ca3 0xb8252cc47109e5) (w 0x15ec50642e18962 0x295652a8408941b 0x10a252dc2fd080d 0x1bec335c66b0e0e)) (q (w 0x19f252fc40914bb 0x904145467d8eba 0x298e2fd863894c3 0x14ba4f7c3ed13dd) (w 0x199c3b94a658642 0x19843b5860c8ccf 0x1dae16b863e8cc3 0x2a2533c1050241))) (q (q (w 0x251427b4a6980f2 0x12c441d4a6b8856 0x90c2ee4a6d905a 0xb4431f4a6f87f6) (w 0x29ce21b85ea94e3 0x147a53ac4710f8d 0xf9253bc7230e5e 0x29e605580a50726)) (q (w 0xfb4238896313f9 0x29ee2bf860c93fb 0x29f62c3829f0c1d 0xada53fc9cf0849) (w 0x180c53842838506 0x2a0611282e894e3 0xae2541c77314f5 0x2e41ff4a8583d2)))) (q (q (q (w 0x18a44c185ba950f 0x184c50e84069513 0x1de43934a8b8606 0x130c160862c8ef3) (w 0x247450e8610951b 0x2a3e15080cd08f6 0x16ea548c2130125 0x2a1c2ee49b5936a)) (q (w 0x15ec1ba8579110e 0xcac261842a950f 0x10a42e4853c9527 0x2a5e23d891c952b) (w 0x2cc0704a99818a 0x2a7621d85e89537 0x1ba43a5870d0851 0x2a7e1e9834a8dd3))) (q (q (w 0x1022550c59b0c51 0x3fc4c44aa388f6 0x1de43bb4aa581fa 0x2aa64c185be954f) (w 0x17a2555c75d0ef9 0x7241164aad8882 0xb6a557c20b05b6 0x3ca558c1c70392)) (q (w 0x1caa559c00b0012 0xa0415c4ab5937e 0x2ade01a80d71446 0x8ec524ca491445) (w 0xff426484309573 0x2af6074888a9577 0x2afe47b893b0811 0x18ea391c7230e75))))))) (q (q (q (q (q (q (w 0x1a0407b4ac189ae 0x295652a80f69587 0x1cca562ca050815 0x15fc29f860f12f6) (w 0x157c2f547338a1a 0x28a4308497b888a 0x17c4563c47b1453 0x2b2e4aa84289593)) (q (w 0x1c8c3754acd8a8a 0x1c8e0628ac88dd7 0x72411e819704b5 0xd2c33f80f6959f) (w 0x2b463b687348cff 0xd22569c17904c5 0x169c4c44ad5948a 0x17242a145a58b4a))) (q (q (w 0x2b66483834895af 0x16ec3a3c75d0e8d 0x1cca56dc53f0e6e 0x297a56ec5f10b36) (w 0x16ea52fc3ed0656 0x170c29e4adf9202 0x12541ee850895c3 0x1cae3ae872a892b)) (q (w 0x1462571cab50a35 0x3fc0894ae5933a 0x2aae555873695cf 0x1ce23bbc9390eed) (w 0x2b4437e47398e96 0xfb435b840a8dfb 0x15fc3074939867e 0x23ac26187fe95a3)))) (q (q (q (w 0x29dc3814ae99182 0x1d2c3964a778afe 0x9741408a848e5b 0x1d1c373474b84be) (w 0x1d1e2ea825c8dcf 0x102c22f80bb0c42 0x26fc3ad4a85880e 0x1d5a3adc5e10c22)) (q (w 0x178421589bf920a 0x24dc2f04aeb8656 0x17844df8426926f 0xa2a576c3ed137f) (w 0xbf41ac4aef820e 0x2bce4e888f695e3 0x98a57ac93711e9 0x2b4a57bc0290056))) (q (q (w 0x26bc2044af98176 0x1de438349af8bc2 0xc0c214851d0e0f 0x266a3bcc50d0656) (w 0xa344e2499b8416 0x2bf6569851e95f7 0x97a57fc5d904b5 0x19740034b018bb2)) (q (w 0x2c0e39a853e8cbb 0xb3a491c2c11245 0x11ec30842cf85aa 0x2c1e0e582b8960b) (w 0x18e2584c19504bd 0x8541354b0b8b32 0x17ec16a8639042b 0xba44bb862e961b))))) (q (q (q (q (w 0x1b9c1a549778b36 0x2c3e1e9859b0b7e 0x2a8a588c50d0a7d 0x2c4e1f689bb9376) (w 0x1782525ca4b04bd 0x166c2dd4b158eb2 0x2b4e1468ad2962f 0x248a578caf11141)) (q (w 0x1b4a58cc29d08f6 0xb0417446d38daa 0x2c7615d826a9637 0x150a58fc3d30b81) (w 0x109a590c32b0a1a 0x17c42618a8d13a2 0x166c1958acc9647 0x8ec58682a8964b))) (q (q (w 0x2c9e18b8196961b 0x382391c3ed0e45 0x9aa594c00f0012 0x2aac3174b2b80a2) (w 0xcac2cd8545165b 0x29de53b840a965f 0x2afa39bc75d0e6d 0x130c53f475d87da)) (q (w 0x24f41744a7f8efa 0x199c309493d8afe 0x1b5434646678e06 0x1c0e4e288f48d1b) (w 0x1f424e2c5f11519 0x1b6255fc8a3053a 0xc3c36cc36313d2 0x744168863a861f)))) (q (q (q (w 0xc0c46b49e9941a 0x130c47a4b319146 0x1360268a909667 0xcf2302c57b0c09) (w 0x15dc2d5433d85ee 0xce617b83388b57 0xffa287c2fb0a1d 0xbd419143ff85f2)) (q (w 0xc9617a83248647 0x165219dc2f70675 0x15d42cb45958aea 0x16362b6858c8b2f) (w 0x8e20cdc1730335 0xbb4188417582ea 0xc4617783348473 0xc320bfc17102fd))) (q (q (w 0x5c40c0430d85da 0xcd62a78b208303 0x2b724f1c57513c5 0x154c5974a918a96) (w 0x2c862a98b2495bb 0x1cca2d2c56f0b49 0x154c58747338a96 0x196e32d8006961f)) (q (w 0x712003c659000d 0x1a940e246598d46 0x81e3568206838b 0x9fa0bac6b102e9) (w 0x1bb41b1427f8d7a 0x1a9637783628d47 0xd8a356c6f306c5 0x1bdc1b146b18dea)))))) (q (q (q (q (q (w 0x1db43a985ce86c7 0x1a2e36a868a8b9f 0x1b6a103c6d5040d 0x1d9432c46bd8eca) (w 0x1a8e3b286a28cb3 0x1a920e2c7670389 0x1d5434946a58ece 0x1a6e3aa869a8d27)) (q (w 0x1b7a35dc7550d75 0x1d0400346d58eaa 0x1ab63a086ac800f 0x19d2336c7170cd9) (w 0x1c5c37046758e2e 0x196e38b865a8db7 0x1b1a358c7170d61 0x1b2433b46c78d92))) (q (q (w 0x1a5e36486968cef 0x1a82342c6c90d09 0x1b2433946a18d92 0x1a3e364868e8ce7) (w 0x52364c8870029 0xbe400a436d86da 0xbd617a801485f3 0x5236fc80b0029)) (q (w 0xbac00a46e1910a 0xbde17b801485d7 0x5217dc2fb0029 0xdcc00a436786ce) (w 0x1bb6413801486e7 0x52377c8810029 0x21d400a46f390e2 0x1bde42c80148deb)))) (q (q (q (w 0x5238bc88f0029 0x21e400a47419126 0x1d563d680148ea7 0x523b2c87d0029) (w 0x1e3c00a47679082 0x563e780148edb 0xdda009c01306ed 0x441bb400d801a)) (q (w 0xdde0a7896c8023 0x197a3c7c55515d5 0x153c3bc465f8ac2 0x44009888a8ef3) (w 0x9aa3d6c8dd001a 0x7c431047cf8e96 0x174c413c5951017 0x82c1174841872e))) (q (q (w 0x292c15c825c90b3 0x97a438c5d50c06 0x2c7a43ac18b047e 0x262243cc2250afe) (w 0x14742b681d7070a 0xcac421487d8a36 0xfd419686549103 0x1ac2442c4270856)) (q (w 0x2292443c4c1097a 0x97a447c8d90606 0x25b611d88938312 0x1f22575c5571155) (w 0x187258fc299053a 0x1cb428d4827904e 0x2cbe0b08a06964b 0x96a59ac3c30159))))) (q (q (q (q (w 0x2b3e567823d006a 0x1832186c6d70619 0x23fc484851b0b86 0xfc41f789de966f) (w 0x2ce6062840e93bf 0x2cee23880c5134d 0x172413181790a39 0x2cf620784070176)) (q (w 0x2cf259fc1ed0b29 0x17a259ec95911fe 0x17ec31d4b41886e 0x8f4567825c9687) (w 0x26ce25589b2959f 0x2d161e483cf06c5 0x16e25a3c0d10de9 0x12b42794b498b02))) (q (q (w 0x2d2e11e8aee895b 0x2d362cc84a70c6d 0x1cf6358873d0b19 0x26cc5a7c94709e5) (w 0x1ff25a8c4610956 0x12ac2794b5381de 0xb2a5abc46116ab 0x12b20dfc2c9037e)) (q (w 0xe642ca42c988c2 0x247c47e84088597 0x13cc38d871912b2 0x144e289875096b3) (w 0x2d525adc5ff0c41 0x59c3e54b5588ca 0x36c20d4b5d8f1a 0x2d861cc862096bf)))) (q (q (q (w 0x14f2373c6e70699 0x1bda5b1c50d0b36 0x2d9600680110026 0x13e25b3c57d0b71) (w 0xb0c3164b69879e 0x15b42b785b88587 0x5dc28d881496d7 0x5e45114b6d82e2)) (q (w 0x2dc607787ea96df 0x22345b9c57f0a31 0x2dd617682f310fe 0x237a5bbc46f09f1) (w 0x2de62b685730c1e 0xa925bdc5f115a1 0x11bc59b42a58d7e 0x11545a246bf8afe))) (q (q (w 0x31408984f309f2 0x15cc306445588e2 0x2dfe2fa861096fb 0x18aa55ec0f11579) (w 0x101a5c0c1f903f6 0x2d0a5c1c2f105da 0x15c428d4b8585ae 0x2df62b68b7c970f)) (q (w 0x21b25c4c29116fd 0x2c425c5c7eb09be 0x14f25c6c1fb03ee 0x143428c4b8f875e) (w 0x2fc05e84809723 0x1bc435686550e26 0x15cc2b78628817b 0x2e561c485189727)))))))) (q (q (q (q (q (q (q (w 0x18725cbc1030255 0x15b45c34b998afa 0x182428a8750970f 0x2e6e516860e8a2b) (w 0x2d7a5cec03905e9 0x443774b9f87ee 0x1c5a5d0c00d0026 0x36c20f4ba381ba)) (q (w 0x219c5b24ba587ee 0x15b42b8851896cb 0x2ea62fc862a974f 0x1d4a5d5c7390ebd) (w 0x22f4009800d0022 0x13dc4eb834c975b 0x2ebe14689fe93af 0x13e25d8c5d10c7d))) (q (q (w 0x17fc31149d993b2 0x2ed618383489767 0x146248ac9150861 0x2cf438d4bb7956a) (w 0x2eee39a85429773 0x106c20e83950649 0x2ef600580d5072b 0x65a5a7cb4f11e9)) (q (w 0x28225dfca231572 0x48a5e0c4b90be2 0x12ac358412388be 0x12ac3784bc3896a) (w 0x3145ac4bc5896a 0x137c3f84bc788e2 0x10dc20d44df916a 0x23fc5d34bc987ee)))) (q (q (q (w 0x25ce32089729797 0x18842be845f0e51 0x17025e6c5fb12e6 0xecc1f24bcf8afe) (w 0x2f4e23784f297a3 0x97a5eac47509e5 0x15fc3944bd78baa 0x37400a4bd988de)) (q (w 0x23fc28c4bdb81b6 0x2f7e5a284f897bb 0x18325f0c0d505ed 0x3545ed4be38be6) (w 0x2f964ad840e97b7 0xd5a5f3c5790a1d 0x17721afc35f005a 0x3a421882fb0c62))) (q (q (w 0x2fa614686128c63 0x13cc4adc95b0811 0x288c15880e097d7 0x247c3154bed93da) (w 0x2fc610c85aa97df 0x25ca5f9cb4313ba 0x251c3144b6196c2 0x2c345df494789e6)) (q (w 0x36c517825c97eb 0x2fe604480a497ef 0x2fd430f81ed1445 0x2fd632085fb161a) (w 0x14625fdc0c51545 0xc425fec3010b12 0xc2447d4bff808a 0x300648489590b12))))) (q (q (q (q (w 0x300e1d283a10a79 0x301603180670ded 0xbbc176834710dd 0x2ac01380a8980f) (w 0x30260ce826a804f 0x5fa605c4d90861 0x31c20741dd83ba 0x166429f4c0d8616)) (q (w 0x17bc2e1863f181f 0x17143ad4c118c22 0x1c744d685e08eb7 0x183a609c4f3135b) (w 0x12cc5044c158532 0x18cc1448604982f 0x181605c83fe8513 0x296260cc3d109dd))) (q (q (w 0x17c44934c1b82b6 0x17c45444c1d8b36 0x191c2f44a898b36 0x30864848ad0983f) (w 0x19142f44c238ef6 0x15fc2f889b4984b 0x26be1f689ae936b 0x1782613c1a304d5)) (q (w 0x1e043174c298aaa 0x30b648f89129857 0x2414617c32b0851 0x20c2619c7571863) (w 0x30d62be857f0a62 0x1bfc39589c70819 0x21e2206c6130ede 0x2c52373c3d30dce)))) (q (q (q (w 0xcac5874c3791fe 0x30e648288ec961f 0x24561d983b71229 0x1c6461dc905084d) (w 0x30fe2e28426987b 0xa642bf8bb70c25 0x30f661e84f29883 0x15741e889ad09ed)) (q (w 0x310e1958a6a8abb 0x310a622c90511ed 0x30e438c4c4787a2 0x89458d883a9873) (w 0x270258dc5e90c82 0x20c4279871b1212 0x312e1ea85c09893 0x28da339c67300e5))) (q (q (w 0x310a626c22507aa 0x14f2621c3d10966 0x2602627c59d0652 0x19c2628c2c10972) (w 0x28d427c4c538d26 0xc0c4d34c558b7e 0x29664d68a5898af 0x13e262cc45f1879)) (q (w 0x149c0cb4c5b935a 0x2ad430945278072 0x1774291819698bb 0x30f20cbc25f1496) (w 0x14f2291ca090b8a 0x317e19588ed169a 0x14ba593c319164d 0xf0c1ad4c619602)))))) (q (q (q (q (q (w 0x280e501861298c7 0xeac2d185f91311 0x247c212862f0c5a 0x22143784c65920a) (w 0x30e661c84ee910b 0x30ae2cd870f1855 0x319e0a784b309ed 0x1782634c2d70c75)) (q (w 0x8240524c6b8eae 0x2c9c20e4c6d811a 0x109c41483eb0886 0x27b4525842b0656) (w 0x11d441587c701b6 0x8ec0b084f308de 0x9cc41b826d1042 0x31be38d87090f4a))) (q (q (w 0x3940758b9d083d 0x2a3421387e707d6 0x20b2638c83b0be2 0x1f1c06d8bc918de) (w 0x20ac279845f08ea 0x20840b0871b17a6 0x1e94139883704da 0x85610c821498df)) (q (w 0x16940ca858b1061 0x18a447a86ed057a 0x1c3c3f3878101ca 0x209440184271646) (w 0x192c2f342198be2 0x139c20f852718e7 0x3ac3f3452793da 0xfac591821918eb)))) (q (q (q (w 0x20ec2f8860f0a4e 0x118c63789090c0e 0xa3452589ed08e6 0x2f24416823b04ba) (w 0x117c23a87c701b6 0x9cc41b826d1042 0xc408f42198f4a 0x3cc37681370262)) (q (w 0xc62e983fb0c7e 0x106c22183d11051 0xb5413581a10062 0x27b40b084f70432) (w 0x85422f80db1792 0x20d423a87c717ee 0x20dc13688210476 0x106a098c7a504e6))) (q (q (w 0x684018832b141e 0x20b44f682d504d6 0x2fdc10a80db1792 0x9b4410823b106a) (w 0x31c43d28273106e 0x1c64482891f0856 0x27b45e4882d0262 0x117c23a87c701b6)) (q (w 0x9cc41b826d1042 0x2ebc12e40318f4a 0x1e9413688210476 0xa744ff41319076) (w 0x20ec09880db0f8e 0x4c63d2826d1042 0x4de05980dd0dd9 0x1f9c61e85c5182d))))) (q (q (q (q (w 0x86607480e5105a 0x654293c9c11061 0x97414682190dda 0x9ac0d0813713da) (w 0x8ec0b0813105aa 0x24243d2826d1042 0x149a098c03118de 0x1f1c14e80dd1612)) (q (w 0x68641a823b17ee 0xa740b082190dd9 0x20d411d8bf70f8e 0x242401881310342) (w 0x1e94136882118de 0x26c05287888343 0xba407b821f0137 0x454369868100de))) (q (q (w 0x1d2c27980bb0e4a 0x124135816f0576 0x684028804b01d6 0x1a1c303816109ce) (w 0x1f1c14e803118de 0x20d411d813117ee 0xc63d2826d1042 0x20ec05d8a4b059d)) (q (w 0xfb415d8b330812 0x3ac416826b0fce 0x8ec41a80f100a2 0x31bc4ac826d1042) (w 0x2f4c38c891f08de 0x1e940b080311056 0x1bb45848c488263 0xa3447b882d01d2)))) (q (q (q (w 0x9b4410823b04ba 0x2f4c38c890508de 0x1e940b080311056 0x195c55c41a18262) (w 0x2cc20486ed0b8a 0x9b441081a10176 0x1e94637890912b2 0x4c4018882b08de)) (q (w 0x1f1c06886ec8063 0xa3414e8ab90263 0x2ec20485c50c22 0xba40b7809a8343) (w 0xaec16982170416 0x20a204dc06f00aa 0x1e2402f8b1b087a 0x3bc3f3816f014a))) (q (q (w 0x84c10488f7105a 0x1bc04dc09b04d6 0x241407b811500aa 0x1c6436986810d16) (w 0x139c06284f30e4a 0xa344d187c702c2 0x20d411d825d0552 0x9cc41b80311072)) (q (w 0x1be3d2826d1042 0x84e5a0861b1791 0xfac20f8039032d 0x20b430d8617187a) (w 0x20a201cc25d0426 0xe42f484430656 0x13cc38c89050856 0x974109882d13da))))))) (q (q (q (q (q (q (w 0x584037882b0476 0x9b441080311072 0xe63d28273106e 0x1be2218b270841) (w 0x20b40378c471051 0x117c238882b0426 0x97452587c70072 0x8ec0b089a313da)) (q (w 0x9cc41b826d1042 0x1be01888390f4a 0x241407b809b0229 0x1c6436986810d16) (w 0xaa423884f30e4a 0xa401787c7051a 0x139c41a89fb1572 0x8ec139883702c2))) (q (q (w 0x20ac05d80311072 0x9b4410806f026e 0x2cc376402f8f4a 0x2caa017c06f005e) (w 0x3ac558409b8476 0x26c41a8bbf17ea 0x1c3c3c08c50832f 0x20b43f3821391ee)) (q (w 0xb3c41d80f101d6 0x20d412c81970322 0x20842008bed0136 0x20dc018883904da) (w 0x3c00487a504e6 0x29d401c4191805e 0x9b441081911346 0xe601888390f4a)))) (q (q (q (w 0xf0c1ea80ab0f11 0x190458686208323 0x171461d41978bf6 0x13dc1bb87190433) (w 0xddc557819086ef 0x12441687e702de 0x139c078804b01d6 0x2694017809b02c2)) (q (w 0xc441c80391056 0x1e9413688210476 0x20e441a81971076 0x208413988370062) (w 0x143a017c7a504da 0x185451185dd0a42 0x104c2f585e90c36 0x20ac037802f082a))) (q (q (w 0x20d401888390072 0x20dc13688210476 0x2ce2017c7a504e6 0x1440d140318606) (w 0x2cc02886ec8073 0x27d4279406f84d6 0x104e2d086288323 0x10ac20ac9550a79)) (q (w 0x1c6448f8aa08a1f 0x149e1e8852189ee 0x150a30ac50d16e5 0x9ac0cc842b12aa) (w 0x1a1e1b284a48caf 0x2a844c1c9830b71 0x10f42f549a58b36 0x208a507c55f13eb))))) (q (q (q (q (w 0xf44ef402f805e 0x256448484090342 0x269c38d82ff060a 0x2094401846f140e) (w 0x2ec1e881611066 0x2c3435c8bf48343 0x20d452581a11072 0x2d0441584b70476)) (q (w 0x12cc416843d1052 0x9b441085e9005e 0x1e944118273106e 0x18ec10a8a0c904b) (w 0x309a53ac2cf0c7a 0x20943f382d70136 0x129c41a8a75038e 0x9b4410823b005e))) (q (q (w 0xd6a412c7a51046 0x71c0d14a1b9436 0xb5c04d823b04d6 0x1e94411826d1042) (w 0x30d43338408955f 0x4dc01a80371056 0x8ec6134b1b8176 0x208416b8b278136)) (q (w 0x2ce63d2882304da 0x152c2868ae315a1 0x20c40bc8ae38afe 0x17bc5b9cb0904be) (w 0x85415c863f01ae 0xa345578b390396 0x26c07286ed1572 0x8ec01784a705ae)))) (q (q (q (w 0x190441c826d1042 0x208c1398837104a 0x35c5b94aaf8f4a 0x17bc55c828d0572) (w 0x854074863f0dda 0x8ec0e381cb05aa 0xfac58d4b399072 0x17ac2af8be70bba)) (q (w 0x11bc0d08829087a 0x4dc55c882b051a 0x18cc0748a4b0dda 0x2ce40d1826b059e) (w 0x208411d84a7106a 0x2094320883904da 0x1e944118273106e 0x1f9c259882d096e))) (q (q (w 0x20b4078802f155e 0xbc55787e70966 0x12de181899e8343 0x29b425c80ef0fcd) (w 0xbe01781a11076 0x6863e38bfb1071 0x8ec524806f1331 0x2096078882c80df)) (q (w 0x29b621f83170831 0x264a557c05f161d 0xfec37649938866 0x2c3e09b8b090836) (w 0x2a5258dcbef0ed1 0xd2a54ac9051362 0x2dce54a8b398dc6 0x2a825d7c0530861)))))) (q (q (q (q (q (w 0x2fb61f6842713a2 0xc0c5f7cae50815 0xfb452e840a982f 0xcac3358b3894bb) (w 0xfb42f3854907a6 0x20a402f8aad1056 0x2a7441685e9088a 0x1e944118273106e)) (q (w 0x1de2335c02f105e 0x297405d89ed02f2 0x2ce619583ed0606 0x297c53a80bb1495) (w 0x309e11d845f09f6 0x2aa35cc2ad0d71 0x134559820900da 0x135c26984ff0346))) (q (q (w 0xb3c53a809b04d6 0x8ec41a816d0d72 0x2ce4418866b0f12 0x2ab441584451052) (w 0x20bc54e882d0bd2 0x20841398837005e 0x1363d2882304da 0x309c02681970341)) (q (w 0x10a43848959106a 0x17a422288290656 0x20b4556882b07da 0x20dc1368821153a) (w 0x20bc3d2882304e6 0xaec489404d805e 0x14f40cc85c304d6 0x13441d859b1642)))) (q (q (q (w 0x1c3438787390f02 0xcac1f6823b0852 0x2ab441584451052 0x20bc54e882d0bd2) (w 0x20842f38549005e 0x208c139883704da 0xa345b7404d8f4a 0x9b4037882080db)) (q (w 0x2082037c7a51046 0x1e94411826d164e 0x68e1f68b208343 0x2b72269c0d71611) (w 0x20b43f382c10986 0x134c37680e901ca 0x2a44418897b1052 0x6840e381cb0572))) (q (q (w 0x9ac0378199051a 0x9b4410823b0136 0x191c41c86451076 0x208c1398837009a) (w 0x1be017882f0f4a 0x20ac22f8441161d 0x1f9c59183ed1246 0xa3407480e5105a)) (q (w 0x134c37680d104ba 0x20e4322883b0476 0x9b4410804d0c8e 0x1e944118273106e) (w 0x1da20d0c02f105e 0x11ec30884ff985a 0x1d2c14e81371056 0x208411d81a10f8e))))) (q (q (q (q (w 0x191441d85f104da 0x20dc02686471072 0x20bc3d2882304e6 0x4de03782bb005e) (w 0x25ec4148a9318e9 0x4dc489877d139e 0xaec32388390be2 0x134322883b00de)) (q (w 0x1e944118273106e 0x4dc412802f105e 0x271457d8bbe826f 0x20b407587e71562) (w 0x17c4136882101e2 0x15fc03786451076 0x191c41c81371062 0x208c1398837009a))) (q (q (w 0x686017882f0f4a 0x191441d85f109fd 0x20dc02686471072 0x20bc3d2882304e6) (w 0x1be03782bb005e 0xa7455c813104b9 0x9b4410823b051a 0x20dc02686471072)) (q (w 0x20bc3d2882304e6 0x102a098c1a1005e 0x1bc30741a1938e 0x4dc418857f0262) (w 0x191c41d88390be2 0x9cc41b804d0c8a 0x1e94017882f1046 0x136181840e805f)))) (q (q (q (w 0x1be286854b0a35 0x4c6503890b0c25 0x102209bc4730b0a 0x2dd2228c44d08a2) (w 0x13fe43f8557186e 0x19ae20c80370835 0x103a3c4c15509f1 0x306a3d2c0c508e2)) (q (w 0x1fc48b47c78962 0x1f9e18b841c80ff 0x26da412c4d70c79 0x2a9c28c482d8c8e) (w 0x248e3208b429063 0x14f24dbc14f09e5 0xe5c2ca4a938b32 0xfdc21b8bae954f))) (q (q (w 0x146448085b895bb 0x18dc5f8863a9203 0x2c3e2b289ca95f7 0x1082593c5d3175d) (w 0x15342f04b6f862e 0x7ce0f9859696eb 0x18f25dfc3fb0fcd 0x28421dac3b5076e)) (q (w 0xf4c2df4a118536 0x7c42cb4bf1844a 0x309e1fe8bae9837 0x301a616c485104d) (w 0x154c29e873b1426 0x30ee4ea86ce986b 0x301a624c43d0bd1 0xf444768553120e))))))))) (q (q (q (q (q (q (q (q (w 0x30d2603c2f110de 0x21bc17982ef0b36 0x25264a4862e85e7 0x13ca5eecbdd0e11) (w 0xce42184c358966 0x156e2ad85e098df 0x117c25383c30a0d 0x31d632085e898e3)) (q (w 0x2e6628c845f1731 0x178263bc24b0b9d 0x124420c4bab9756 0x31ee1b484e498f3) (w 0x18da63ec5490bd5 0x62c4f64c7f899e 0x320e03481b49903 0x4400680130de9))) (q (q (w 0xb445a54c85915e 0x62c11e825a9697 0xe242268362990f 0x179622085e49913) (w 0x322e23785f1121d 0x66a646c2b10f95 0x323e29e85430402 0x30de2bf8c370a31)) (q (w 0x324611d80db04bd 0x324e23785f1128d 0x2732627c553189d 0x33c32e49cd82c2) (w 0x4c3aa4c958182 0x325e3dd800d0022 0x74264cc2cf14c5 0x188430e81f10502)))) (q (q (q (w 0xd401481b09937 0x302e1fe8c0a993b 0x270e2f882a11385 0x16aa4b7c48f12dd) (w 0x30f264fc21b077e 0x328e1f68ca188de 0x32964018c811029 0x1de2653ca91103d)) (q (w 0x2554215477987da 0x2a42654c32b066a 0x15944014cab82e6 0x11d414e8a08995b) (w 0x32c65fb87c4995f 0x32041468cab1029 0x203c3e280db04ba 0x8ec2798bd308ea))) (q (q (w 0x32ae01781610962 0x9ac23a819d1961 0x203c15d82dd13fe 0x241448f88f711ea) (w 0x32ac38d87191212 0xbc258823b1032 0x1b7c1548ab89957 0x26c13580e5033a)) (q (w 0x23f454682bb0fca 0x241448f84270b8a 0x1b7a658c23b1032 0xaa455c825d0166) (w 0x206404d826b033a 0x16bc5b64cb38476 0x96c311818b0afa 0xba25b6c8190552))))) (q (q (q (q (w 0x21c081810f0132 0x1f94096812b0133 0x19dc3468b6d05a6 0x1ab41b187110d06) (w 0x26cc2f783a5084e 0xc316862f11fa 0x20240e081bd000a 0x32cc15d823b102e)) (q (w 0x13dc1be87270d96 0x32c438c84f308be 0x19dc04c41038962 0x113c35683630d06) (w 0x13dc279837d074e 0x7040de80050006 0x4b409588171012 0x1e04369868d0e42))) (q (q (w 0xe25c814f0f06 0x2032002cc9d12d9 0x130c40a80999952 0x6dc40885610aca) (w 0x43e0b9804901e2 0x2660b985650131 0x191c40980030205 0xe26180990bce)) (q (w 0x20443d18815028e 0x1b7c07480b310ea 0x207c4018005021e 0x82c16a88070fca) (w 0x1615d82d30422 0x51c16d8003159d 0x1f943d188150576 0x1b7c078881101d6)))) (q (q (q (w 0x2ae411d825d0166 0x189c40c80050552 0x60c5fa4003900e 0x14154825b059e) (w 0x207a04cc23b1032 0x382001c0990006 0x62c4014099816a 0x14154825b0006)) (q (w 0x200a001c23b1032 0x1b7a001c0031966 0x1f943e280eb01ae 0x16059814702a6) (w 0x200a081c4451849 0xb3c156825b0306 0x20441f68b23103e 0x3ac04d80f10fca))) (q (q (w 0x36c06b880f0dbe 0xc40e823b1032 0x43c40f41bd8166 0x20640c181ad059e) (w 0x3ac3f280510136 0xa0410589b8821f 0xbc0878a230362 0x14402488190bd6)) (q (w 0x7940d8410f8136 0xbc16781831446 0x11044098cab103e 0x1440708811021e) (w 0x2404d804901e2 0x20740de80b31032 0x79464e410f8006 0x7061348ab7035b)))))) (q (q (q (q (q (w 0x159440a86651019 0x4c20b8c1710ac2 0x204c5f385330afa 0x2044216843b0bba) (w 0xe04339413194be 0x26f422a84f9012a 0x2564345871b045e 0x204c1f68aa30e0a)) (q (w 0x203421e84451022 0x79415c82850262 0x6740b885eb0372 0x6ec00081c104d6) (w 0x2ec11d88171012 0xdc55c829d000a 0x203c23d8029006a 0x2cc08786df01ba))) (q (q (w 0x6f43e28003103a 0x191465340019006 0xc40e8ca502e6 0x1611d825d051a) (w 0xfb41958acb0a85 0x1114408880f101a 0x17a454e8aad0a92 0x5dc0b980050bce)) (q (w 0x11bc0b88802800b 0xc40e80051026 0x195a04ac5e70002 0x207c1678a75094e) (w 0x2d044088cab0656 0x5dc40c8095101e 0x8ec00288131496 0x15240008003103a)))) (q (q (q (w 0x179c656880d0bce 0x9ac167864a812b 0x43e40188190352 0x1b7c4be8be70ca5) (w 0x8ec12e8051033a 0x4c64f681891902 0x12440880e90dbd 0x266c40f81b71956)) (q (w 0x4c41358281059e 0x2064087802f0312 0x97400288131496 0xc40e89ed0476) (w 0x2762000c0950002 0x4403400387a2 0x161e88c388003 0x2472000c0010f45))) (q (q (w 0x37444940958176 0x4c6181851c821f 0x6d20b8c2730f45 0x206a0b9c1890052) (w 0x6403800102e2 0x97a0b8c96b084d 0xa3431141778bb6 0x2cb429f41bb8afa)) (q (w 0x7061cb8322837b 0x2a8216dc43b1849 0x19142f34323894e 0xe9623a84f88703) (w 0x107a1d3c46f1239 0x52461a442d862e 0x195e136880688ab 0x107a332c46d16d1))))) (q (q (q (q (w 0x195c3d146838ba6 0x2bba000c001100a 0x2aac55046578482 0x7ce1cd81f28dbf) (w 0x32221cdc54d1621 0x152c5b147a38ada 0x1f962ac88788f8b 0x3002401c5fb10e1)) (q (w 0x17ec5b0480588ee 0x1cf62b6873c900f 0x2cea404c557186d 0x1564373480d82aa) (w 0x203e0aa8bc68dcf 0x2f321bbc4b106ed 0xfec5de48118c82 0x201e32088069027))) (q (q (w 0x205641b806b0f35 0x205e41b80651115 0x36c15887471329 0x31dc2054819893e) (w 0x207624c87ca9037 0x10a2284c3e30a11 0x6ca40fc32b07ea 0x15fc50148718ac2)) (q (w 0xcac29e487987a2 0x2e8247ec50d1127 0x17ec2ee496b91a6 0x26ce1968428932b) (w 0x131a4dcc0410335 0x1462263c6a50e2a 0x172418087158b02 0x2ade06e8be0937b)))) (q (q (q (w 0x2adc20f834f0835 0x11dc5108406869f 0x43a510c90912b2 0x12cc461410f8476) (w 0x12c44004acb8972 0x1572565cacb0fe6 0x1724213455d8966 0x2bbe4a2842a959f)) (q (w 0x1ba4f5c9eb15a1 0x19044ee4b2d98ba 0x13bc4a288f693bb 0x8042df4b3b88de) (w 0x75c39e4b6183ee 0x204a39ec5b90b7e 0x18ba5b1c0d510ea 0x160c4c44aa99552))) (q (q (w 0x428e851b070a 0x17dc25d862896d3 0x5c6261817096db 0x425d84bf1311) (w 0xf841ed800c9743 0x2f1e3218b84977b 0x13ca5e6c5d7083d 0x2a925f0c4f706fa)) (q (w 0x42d24aa58002 0x21f6000887c8b4b 0x1a328c0010ca1 0x44ef40078002) (w 0x1976000865c93bf 0x196a32ac0010ca9 0x4354465b8002 0x1aae00086aa8d53))))))) (q (q (q (q (q (q (w 0x1962353c0010d4d 0x40e246598002 0x26260008988838b 0x319205ec0010179) (w 0x44424bf58002 0x60008c94910b 0x1eca600c5610bd5 0x146261ac7bd086e)) (q (w 0x1c4a61bc9890602 0x30043ec4c398d5a 0x2c6058812a98bb 0x31962ef8c350f61) (w 0x2802644c3d1112d 0x28043d74c958972 0x1e0439084b90aca 0x53c628802f04da))) (q (q (w 0x5e411982529403 0xccc0dc86ab0002 0x1ecc0358b4513de 0x89421e878509ee) (w 0x11842f582210446 0x32543d789cb0f62 0x1df44e786690972 0xba410f87810e42)) (q (w 0x1ee450087ab005e 0x31443c186d304da 0x1c84279814f0582 0x12e40a78c510f02) (w 0x8ce137826d0f7a 0x14342cd854b0379 0x1a9c34d819a837b 0x28062b289f48d4f)))) (q (q (q (w 0x2aa264ac43b183d 0xf442df4ca587a2 0x2d662588b58994f 0x32ae254846117d5) (w 0x1d9225bc50d096d 0x2324009800d0022 0x32c632e8362995b 0x1236250848d192d)) (q (w 0x6ca5eac15b17a9 0x1462659c1b70056 0x64c2994ad595aa 0x18a41d185b88327) (w 0x1d243ab891f0b42 0x72c15a43a38ebe 0x12a437842b5838e 0xb3c31f4cb5895e))) (q (q (w 0x32e617f8cb0996f 0xc64210802906b1 0x15d42bd861e8633 0x104620885dc86b3) (w 0x9742ee80b50d91 0x2d62bc857b1492 0x26d2364c5f11225 0x15842f349b58b36)) (q (w 0x32f6064884e9977 0x31be56e83f718dd 0x129265fc5871311 0xc9c6314cc19682) (w 0xe601c826a98c7 0x17b2661c32b068d 0xfd42e74cc58876 0x18fc16b87fa998f))))) (q (q (q (q (w 0x15dc2bd84a70966 0x234c4ba852c9993 0x15e42ba81cf039a 0x73e13987ba839b) (w 0x7660ec81df0a35 0x25d62bb857b18fd 0x213a543c23b150d 0x152c4da4c7f84da)) (q (w 0x332e14d8988936b 0x1904469857f11c1 0x119c3064ccd8ac2 0xb5c5604ccf8be6) (w 0xb0407787fa99a3 0x22bc1f68a168ff7 0x6942994cd38922 0x167c4c441a58356))) (q (q (w 0x33562f8860e8357 0x224a66bc32b14b9 0x148438c85c31362 0x166c1e8855309ee) (w 0x2ee45034cd98962 0x15ec158862308be 0x227a5dcc3030aea 0x29cc4e588bd19b2)) (q (w 0x23240b0864111ca 0x1eec43385e70c8e 0x213c2118a8699b7 0x336c3dd886704da) (w 0x2ee440687dc950f 0x280444f83d10606 0x336c4578a87117a 0x20d442781cd0a96)))) (q (q (q (w 0x219c3dd816104da 0x2a1e2f386471192 0x22f444f8cc9188d 0x23240b08a731396) (w 0x1eec43385e70c8a 0x22f46648bd29397 0x227c3b9843d0e42 0x1c6a545ca8b0c26)) (q (w 0xffa66dcb2f17b2 0x2a2a66ec0d101e2 0x15fc3dd886702c2 0x179c32288c908de) (w 0x1f72545ca8711c2 0xa744cc80b519ba 0x22bc1f58a8b051a 0x8ec0e689cb0bba))) (q (q (w 0x17ac1368835109e 0x219c2bc83750af6 0x2d63dd8a8711c2 0x323c2bcc65b0d3d) (w 0x179c220864a9397 0x139c3254a8b950e 0x227c59c88bc99bb 0x337446484450876)) (q (w 0x213c0e68a8b115e 0x179c2f5826d106a 0x2d43dd8a8710ce 0x12e40a48520816b) (w 0x17c4611862a839b 0x33042714a878b36 0x9b442782d70562 0x18e463a84fb0f76)))))) (q (q (q (q (q (w 0xdc41b5857715f6 0x18741ac886706ea 0x13ba271c57b0aea 0x232227dc3d10962) (w 0x256439084fb19a6 0x117c47e87350e76 0x32f44d344fb8b36 0xc0c15883d102c2)) (q (w 0x22bc25288c90f76 0x13ec45e8b41153a 0x187422f84e311ca 0xdd41b5857b06b2) (w 0x234c43385490aea 0x2d42b2889f0ac2 0x317c1f9888486b3 0x16744578b41117a))) (q (q (w 0x14642dc8303060e 0x24144d8874917fa 0x1c6c38c871f11fe 0x15ac1e8816109ee) (w 0x159444f85491106 0x23842bf88670a1a 0x129c2b088d306b2 0xdc405a857b15f6)) (q (w 0xc0c5ee88f686d7 0x25d455688bd115e 0x227c2a4836b1192 0x23842bf850d0aca) (w 0x129c2b088d306b2 0xdc405a857b15f6 0xb7c489436b8f76 0x1d0c3bf8ad10b76)))) (q (q (q (w 0x1cd44d887391212 0xb7e2f8859b0afe 0x22bc36483031061 0x23f445e8b410ff6) (w 0xdac472859b05be 0x15241ac88e10afe 0x14342b2889f10ce 0xd6605a856111a6)) (q (w 0xf440b08cc914d5 0xd1a1b5c89f0656 0x1eea1bac519148a 0x26221b5c86706d6) (w 0x117c4868b890be6 0x16742cf82230832 0x14642dc85c105fa 0x23fc484874917fa))) (q (q (w 0x129c27b871b0e3e 0x15ac1b883f718de 0x143405a85491106 0x129644f816107a2) (w 0x336a271c71b165d 0x1294457830308de 0x1eec44f80b50a92 0x2324470836b117a)) (q (w 0x219c3228c75199a 0x178c2b2856111a6 0xdae05a883506b2 0x18ba252c1610f75) (w 0x13dc38c891f0ff6 0x1f745dc8c7e89f7 0x1eec18183d1101a 0x13ec2538c6f115e))))) (q (q (q (q (w 0x1584469854906e2 0x336445e83d10b36 0x232443385e3094a 0xd641b588e50c8e) (w 0x2d441a8565113e 0x14641a085b886b3 0x1dec3bf88ff0e92 0x23f445e87fb0d92)) (q (w 0x23842bf82df0f8a 0xdac472859b06b2 0x1594469889f0a1a 0x2d42a488350ac2) (w 0x16044c440b590ce 0x287450b43598b06 0x2a821b8c60d06d7 0x1cdc44944a593a6))) (q (q (w 0x2a84252877d0b92 0x281a27dc32b0b36 0x13c19c456b8e42 0x15d6181840a809f) (w 0x77428c45778192 0x12d420941dd8a3a 0x15ee34a817e8827 0x14123ddc2bd1751)) (q (w 0xa4c30747dd87c6 0x73c46e47fb8bea 0x17c455040b5816a 0x2d605a8866839f) (w 0x202628683031011 0x20c62df81d70b71 0x13e241ac2210d51 0xdf42dc484f88da)))) (q (q (q (w 0x1d6448485850c1a 0x1aa2433c75f0e92 0x244a441c2bf057a 0xfb4510488595c2) (w 0x22be2e1853e913f 0x14fa45ec59b1542 0x1bba464c1fd0406 0x2f1a469c0d701a2)) (q (w 0xa7458248dd89ae 0x1974199842891c3 0xc245ca840691cb 0x70c0ba8750921b) (w 0xcc45c741758ae6 0x19540ba86f111ee 0x26c448283ed000e 0x1ab4389847e800f))) (q (q (w 0x70e2c5860e82eb 0x21b42fd8b670c45 0x1ab62fa860e88ff 0x12fc2f8889f06c5) (w 0xa6c0e147138976 0x25d614886ac8387 0x11fe4358c8d08fd 0xeae1d083ab0b71)) (q (w 0x18b2161c5f90585 0x32624e9c5f904f2 0x2d41674a21816a 0x11dc23386f0859f) (w 0x207640e8860948b 0x2a2e436864310c1 0x2d9e2fd876b0fd5 0x10a25c7cb850fd5)))))))) (q (q (q (q (q (q (q (w 0x41b18b958752 0x14aa000c7ab07da 0x2d40e8452b8ba2 0x197e05a865e83a3) (w 0x28ba155c0b50555 0x2d44f04a2f816a 0x266e05a899a93c3 0x27a2154c0b50551)) (q (w 0x2d458649e9816a 0x3605a800c961b 0x4a008c0b50021 0x2d45fb4013816a) (w 0x65e05a81969773 0x326a53ac0b514e9 0x2d45de4bc7816a 0x2d605a8cb6977b))) (q (q (w 0x184a5fbc00d0ecd 0x144a569cb3715a6 0x196415245138c12 0x2d410a82a8854b) (w 0x17ec611ca4b04ba 0xb3c31d4c5f8476 0x190c2fd894b18df 0x1ed43e087bf1297)) (q (w 0x4c38b4c7f8f4e 0xc2447283629933 0x10242038b83017e 0x256448283ed181a) (w 0x2e0e2f087590eae 0x326e3d484a9095e 0x101c1848b95098d 0x1d5c4ac8857120a)))) (q (q (q (w 0x2e561f685e10eb2 0x1d644848a7b10d5 0x326c5ca84530bc2 0x2b4e4848ad288a7) (w 0x12f42608b830f51 0x9c43d4445388a6 0x2b4c3ac4b83907a 0x30ba569c57f0bc2)) (q (w 0x143428e493b9276 0x4c0088bf6972b 0x326e617895e97ef 0x2e0c41180bb1901) (w 0x114e4d7845310c6 0x1f2a1c2c3850b71 0x1ea405d80c51346 0x114e22989af1706))) (q (q (w 0x6645c1c18d0369 0x32f616c81d0996f 0x16aa660cb0d1331 0x3243f44cc9876e) (w 0x1d401d4ccd8f42 0x336e14c861299a7 0x31860c5856318c1 0x326600680111931)) (q (w 0x2b4e6408ad30f6d 0x2b4c66fc27308a5 0x2b4e4d780bb005e 0x33863da80c91091) (w 0x338e139826f0f4d 0x1e9a569cad308a6 0x28bc4794ce584e6 0x3ac072819d0e2e))))) (q (q (q (q (w 0x339e11d82d704d6 0x2b4e5698cdf0f7d 0x17ec4d780bb1845 0x129c139823b0f82) (w 0x1e9a569cad308a6 0x286650c879f019a 0x212c611c0c90f6d 0x1e403d859499bf)) (q (w 0x2674c1250c46 0x2b4c67140018666 0x339c3f0445388a6 0x16645b34ad38ffe) (w 0x67c135447f88fe 0x1654167836716cf 0x288c31181830316 0x8ec15889f913f6))) (q (q (w 0x9cc3cf45958bf6 0xbc569847f0b2a 0x11bc259845f094e 0x1d7c3a484e908e2) (w 0x147a23fc4530bc2 0x9cc43045958afe 0x1faa673c47f0f6a 0x1f2a675c7a104e6)) (q (w 0x1bda676c79f04e6 0x23cc3aa8cef84e6 0x9ac072819d145e 0xbc67582d701d6) (w 0x114c23d8ced0476 0x33c61678c0899d7 0x33ce11d82ad1462 0x3dc02d817f00dd)))) (q (q (q (w 0x1d8c3ac868111fe 0x1ae4431857f0bc2 0x67c13582cf03a6 0x266405d80d10dee) (w 0x1ea43c68cf311e6 0x28ba02dc1410476 0x33d64cc82ad19e2 0x1a4c5224cf78476)) (q (w 0xbc42b805b19f3 0x33ac260845308f6 0x16ea02dcce702da 0xba430582910356) (w 0x74c0c181b1043e 0x12413582bb059e 0x1b4c11d80f3033e 0x17843af87490ec6))) (q (q (w 0x256420582ed19f7 0x34402d85e10eb2 0x11341f68cf70176 0x1304229802f08ee) (w 0x5042118ceb024e 0x9ac0cf86f680b7 0x98c0f582cf016e 0x23cc11d81250242)) (q (w 0x5fc29c851a83d7 0x87c2bf830b0b76 0x60c35c81b110c6 0x9ac02482cf03a6) (w 0x34420586f7033e 0x1d2421481eb0176 0x1d7c4ac88ff120a 0x1a542f087590eae)))))) (q (q (q (q (q (w 0x215c679888711e6 0x33b402d823b07da 0x11ec23b8ceb005e 0x26420f5c45308be) (w 0x14e616a82cf145e 0x3cc51780b70241 0x14e4135819f033a 0x52c3c249918476)) (q (w 0x60c0d8822b19f6 0x67c1358049059e 0x35c13987ab0eaa 0x16c0f5899101a2) (w 0x33ac09384c119da 0x11dc11d844d0846 0x114c22f847b005e 0x7ae139886a80b7))) (q (q (w 0x339c02d8c7f1296 0x114c22f84a708fe 0xaac11480a480b7 0x1d408f81250266) (w 0x11fe04680a488a7 0x16c4a5cce51079 0x2646139883c80b7 0x18ec63fc2d5178d)) (q (w 0x33ae13787a899cf 0x16e02d8ced84e2 0x1faa67bc0eb0e2d 0x14545cd4cfb82d2) (w 0x33fe0c58a2299fb 0xb3616982cd03a1 0x16c4364d018d72 0x16e02d87c104e6)))) (q (q (q (w 0x33a24f9c9f30815 0x97413185d50316 0x16c5764ce98562 0x340e0c18a2280b7) (w 0xd6a682c1631429 0x1d52683c9e30722 0x34263cf80d101ae 0x6c2685c70f0849)) (q (w 0x145c3a84d0d8092 0x343e2cf85ba8a2f 0x2ec06289a30fc5 0x16c2588aec9a23) (w 0x2042ea897e9a27 0x49412e8ce90306 0x2bf2040c8f304c6 0x2b4453d828d080a))) (q (q (w 0x2ec64087b70afe 0xbbc472871292ff 0x2fc3ab890507da 0x23fc484897f018e) (w 0x17843ac802f0be2 0x24141f6842900b6 0x1bda4bfc5e10eae 0x4840828afd81d6)) (q (w 0x8dc472412191e6 0x7d4289858b1742 0x4841468a310c1e 0xfb464088630616) (w 0x117c17689050be2 0x4863e584c30fd6 0x48406880d715f9 0x21843f587cb19f6))))) (q (q (q (q (w 0x102458982ed0e26 0xbc1f6897f0816 0x24244ac84c31a26 0x1d5c2f88759113e) (w 0x48641e805b0bc2 0x20743e58cfb0101 0x1ea443580c5191a 0x1bda040c0bb10c2)) (q (w 0x25b411bc0eb01ca 0x1c4402b8ac28a27 0xc2c1b188e50cba 0x2bc286899f0612) (w 0x2924431817901c2 0xfb42008cff1446 0x8ec02d84bf0976 0xe6a02bc8570f52))) (q (q (w 0x3dc64d869f1372 0x1a0448289b10d62 0x26bc3b1875708f2 0x3840b9859b0bc2) (w 0xaa40fa819d0166 0x5ac3e5878d00ae 0xfb4200814102d2 0x1ea428984bf0976)) (q (w 0x16c26187eb10ae 0x3ac05986f680af 0x253a40ec23b1492 0x1d2407b8111013a) (w 0x1d8c3af86810d16 0x166c0a880f90bc2 0x8a4106878d027e 0x2cc0708c9d043e)))) (q (q (q (w 0xabc15482cd033a 0x20741468c8d0562 0x21ac3f5851300ae 0x100404088610f52) (w 0x130c2538d13005e 0x2bb441e812100b6 0x2060cc88bc80af 0x32e204ec5ff03a1)) (q (w 0xb3460440f9860a 0x23cc0c78111945e 0x3ac3b241218476 0x8364b6815181ca) (w 0x1d9605f80c70cb9 0x207607580e50ea9 0x253e3d0889f92da 0x130c017805704e6))) (q (q (w 0x3ac684497f80b6 0x2c4c1398a318f42 0x2c4e02d80bb0986 0x66c5d0c59b0735) (w 0x38452482a903ea 0xc3c11d865d015e 0xbb4358869f06c6 0x100400b8a9a815f)) (q (w 0x12ec19980ae9537 0x10042148c2f097e 0x2a6c4d8890507da 0x434139805b0f7e) (w 0x12c43ab8b1302ea 0x12fc25d89af0706 0xfb405d840b05da 0x16c2f0875912b2))))))) (q (q (q (q (q (q (w 0x18aa02dc05712fe 0x82c0d840af8b46 0x16c576497f8552 0x2564286890c80b7) (w 0x339402b490d91fe 0x16e137805780b6 0x16c3d4827100ad 0x16e2d185ba80af)) (q (w 0x30406786551489 0x10924d7c40b080e 0x1bc254dc32b15b2 0xd1a56cc19b0d36) (w 0x9cc4324aed86fa 0x15e02b87b91627 0x15b4307829910c9 0x9c43dc4c098ae6))) (q (q (w 0x1f3e11d87ce991b 0x8ec12e8a4b0221 0x3ac072888a8223 0x1bfc50b88429937) (w 0x21c43b780691096 0xa340f289ff0362 0x1f408f811d08be 0x9ac166813511f2)) (q (w 0x23e607580e50ece 0x32e661789550669 0x166c5664ce59086 0x2c42674c97b1102) (w 0x33a4425859b05be 0x5a41f688f90332 0x212a689c05710a2 0x344a68acce91972)))) (q (q (q (w 0xd2268bc0bb0222 0x1642b0818d144a 0x2934286865d1096 0x1c2438685cf0e26) (w 0xfb419f8881185e 0x20fc02b88510be2 0x159422285ea8e27 0x3ac3898766944b)) (q (w 0x289442180c7017e 0x1764121805710a2 0x4443d38d170462 0x1de43f747138176) (w 0x320451281790fee 0x345e3fe87e913da 0x34663ef80c50f79 0x6643798cb90ddd))) (q (q (w 0x28940c480eb01ca 0x320468c89ed0f9e 0x181c68b87131432 0xfb402b80bb0986) (w 0x44406287d68e27 0x1c4c42487f50f6a 0x1c4e26184b10176 0x1adc1a386eb0f89)) (q (w 0x15841e188811096 0x28942f385071086 0x214442986470932 0x1bae02b81690222) (w 0x346e3f489a30ffd 0x346c375820d1091 0x3940628014841b 0x97c0c480eb113e))))) (q (q (q (q (w 0x253a375c0bb0476 0x286437587c3018a 0x130c389820d0176 0x83625380bb0962) (w 0x1bae11d8cf511d1 0xb5446c87791149 0x5e4517819d04d6 0x1bac4f6825d144a)) (q (w 0x1c4e02b823b1902 0x22044978955185d 0x11144ab489f867e 0x2f765ee8c2e99eb) (w 0x212c35b857f0a1a 0x210c1f683810ac2 0x15c428864519ea 0x347e2b083809a3b))) (q (q (w 0x34863898d1d10a9 0x292c475864514e9 0x348e11d89a30dd6 0x190c2fd849918fd) (w 0x214442a88531246 0x31fe02b8d211a46 0x9ac16a8acb119d 0x44412e8a2f033a)) (q (w 0xbf41ad4d218476 0x3496600884a9a47 0x108c19f8cb9088e 0xffc1b785aa9a4f) (w 0x296a1ffc5dd0c7e 0x1f43b7803b0dfe 0x17bc5068a7b030a 0x10042888be707fe)))) (q (q (q (w 0xea52dc3ed0846 0x6340f9c53303e6 0x1a452d884b0636 0x1d9c69388430aca) (w 0x9ac0728199033a 0x11bc07583ed0802 0x1fa416b892310a6 0x212402b885110aa)) (q (w 0x220454a4a5b98fe 0x349e19f8b2f0e32 0x6d410781e303a1 0x210c2b280691966) (w 0x1d9c12082671a4e 0x16fa0f1c5990486 0x78c31f4d27946a 0x214c2378a5b0baa))) (q (q (w 0xb5c3d3892301d6 0x215442484b30fd2 0x108c63f8d2110a2 0x1f020f1c4a700ae) (w 0x3143e04a5b9a22 0x194c1ff4c7f8fc6 0xb3c05a821517ce 0x32045258c7f1006)) (q (w 0x2ec21184010476 0x8340f18a19094e 0xfb4591420d8176 0x2ec4d188e70ca7) (w 0x44468b4d1180ae 0x1ff40908c9a9a43 0x15c68c80571a22 0x1efc22a88cc8243)))))) (q (q (q (q (q (w 0x14742028b31144a 0x18b468d88d70b86 0x67413582bb11ea 0x32044d18111145e) (w 0x27b40bc823b04ba 0x39400a4d118176 0x1d2c68b847b0136 0xfb43038b2313fe)) (q (w 0x97414689ed0312 0x2cc428e4d298476 0xda46164d2b91ae 0x191c5f385dd0c0a) (w 0x10042f785c31a56 0x3943e14c2d8476 0xaec062809b002a 0x30b4546862d129e))) (q (q (w 0x32042118a251a52 0x24244f6818902f2 0x1c6438787811a22 0x23dc38488ff120a) (w 0x1f5a616c0bb00ae 0x34a64ff847b08de 0x34ae3f087c71199 0x34b63e187c70fe9)) (q (w 0x34be3eb80c50f69 0x273463385b105d1 0xb4c3178d2d1a5e 0xaa40ce826b0576) (w 0x34446168d291a56 0x23fc48487190f02 0x1c24482870f0da6 0x97414688f70e22)))) (q (q (q (w 0x83405d823b0242 0x210c29d8d148243 0x25a411885cf144a 0x1c3c68b87811a26) (w 0xfb447b8b230e12 0x2ec2f8805710a2 0x1f12118c121041a 0x2204425842512aa)) (q (w 0x289432385e70ac2 0x8341f6823110a6 0x8c602b812110a2 0x328c29dc1610f4d) (w 0x59c22987668b63 0xb0c5cb4c2d81ca 0xf461687e90582 0x2f4421868500d6))) (q (q (w 0xf441e48b450f16 0x13dc50a8b5708be 0x31c0b08c3d17c2 0x1c643c087a7017e) (w 0x1c44482870f0d1a 0x20fc05d83ed11ee 0x21242d88853021a 0x2864090820d0462)) (q (w 0x58465041218242 0x23ac38987c1119e 0x28bc0ce826b05aa 0x8ec1f689a304ba) (w 0x177405c82f88463 0xb3c04d871397ce 0x292c0c48c7f1006 0x8ec640823113da))))) (q (q (q (w 0x15e44dc4b578176 0x32e454d820100b2 0x2fc063883f113e 0x1adc42183ed0f4e) (w 0x347c322884b19ea 0x2a6e42a805710a2 0x212a5cbc14f1879 0x15842378881147a)) (q (w 0x111c63a85eb10a6 0x212421184011086 0x1904651885297c3 0x5845f085650bce) (w 0x215454d88490f4e 0x8340908b5710a2 0x4443f5412180ae 0x1f0c06287a0841b))) (q (w 0x27b40c4820d046e 0x18b254dc0bb0986 0x23dc15d870f0f02 0x21ac0ce85f104d6) (w 0x8ec12e89a3145e 0x16af 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,465523892145839736004465362558001415913493),(1,31435650392701960785756168),(2,3579091739247999860809),(3,4605245457246081369784733994073714077789634564),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(19,7674638256168252850309),(23,168),(24,102762421323924269040902169),(28,104465551442088),(38,12544240884268099248148),(39,113263121064079),(43,66527433515093),(45,13577375654783513657391),(54,12147204133),(55,195720318328868),(63,4462669916623847844076646281920645),(64,14094924852798440669278),(74,1531305793096966229),(76,954879129949479044),(77,12752167047),(78,139105066664108),(87,1720444884831682607),(88,86441664369572614550757395),(90,1148555359906676908),(94,168797668150216573936684183442075429158916),(124,2150158272886700121074969509773318),(129,140204444491977),(135,117110136447109),(136,815244451958202516),(144,418455773649992947821808353301),(145,6936696433977169379421),(152,107598235323386772274618404),(155,4612122909927339950112),(168,123155973701728),(184,14094852773213029195807),(185,8560104494653659848837),(186,2515281263158786803703400460992540),(187,116010624778388),(191,1315079681447600132),(192,1315106069726666756),(199,99517413433477),(200,38387896215219308503482400),(201,8707908163811694452869),(203,1148557009912299701),(205,161631296610310),(208,881516070650823149021578166292),(209,572004987136712742),(210,8707894634869595381927),(213,274854728576339464525260996652),(214,6973648475517619445893),(221,1139548159443050557),(222,572012684321996838),(223,1432213955031851038),(224,1067469673342738564),(225,14020088513049668362285),(226,1769972931565568044),(230,4686022487208448221209),(231,210015244755038),(232,12483674284),(236,13134550210374361653293),(238,881501563393400308432514744324),(241,28083126115732457756490563186665726004),(245,138546787590169),(249,623991905946860888497117528197),(259,130870278536229392593764366),(262,6678482549341478715422),(265,38386973864500975383355423),(266,16040476847),(268,227057406296151),(280,30077211520614645996733362041038479425),(281,4685909879624235917343),(283,10671390784),(284,11953940565911115702276),(319,126941712344346214680379418),(321,1135011022027194523),(324,1157563659545428159),(338,262462633392378466706752110620),(340,139100905971886),(341,139100905914525),(346,103915929854108),(353,1720444882952609823),(356,12986944727088862855199),(357,130307430523052),(358,12819202207),(359,17114325164),(365,140204444491991),(367,13245334270802590998593),(368,38388006895679902000398401),(373,80273342496835),(377,109959686258755),(378,108311694327940),(379,109411205955716),(380,116008275722372),(381,124804368744580),(390,14315051745353585434628),(391,2150183033198643116711202311913476),(392,12027664488512367419398),(393,7969952819276588228756),(396,66498890031625530464845957),(401,210021687222394),(402,1026932878649892996),(410,1612344197774909478),(412,113263121064070),(413,117661167575174),(414,117661570228358),(423,66498779337646440900370566),(428,269902968825080357342314709038),(431,8560262142083443769477),(433,15053020595190753755202),(435,112709740839044),(437,14056873898312282554441),(438,113809252466820),(440,309521886043794948981476966473),(441,120406322233476),(442,267426484283635819374929559620),(443,38386973832971928358617119),(448,140204444549345),(450,13577299091389214728261),(458,68916741670855888258367620),(461,1612355194434920486),(465,13909417055807135875151),(466,12987070831176628568093),(467,12544348973408069525524),(469,1657384043480211527),(474,1153061706366836926),(511,42374213527661107402556664167099908242),(518,2535568626940742411793932019531796),(520,9224389969681868800149),(521,1720444884831969359),(522,1544795152307732550),(534,8449599694789079015572),(552,1531276106215890964),(553,42041297915282864026091046714267992197),(554,12986944727638752878617),(558,9408830389920510238877),(575,53199193144132843315757192),(582,1139532215585316888),(586,77380587521266241387438240),(594,4686022485559650959430),(598,12986944727639021322271),(603,31435797935134301074259988),(611,2555846082366163931527589801771038),(617,1031423832416821381),(623,8228216247351033626654),(625,15348127969072636239897),(634,14130642861308592652320),(637,4686022491057678901321),(639,138553766912067),(644,77379554481080115246923921),(647,4058752124459726594118),(649,815244451958128704),(650,1022576255403432186992226877477),(651,124826092335673094391087141),(656,4686022487209388146720),(657,37782510954696409709248544),(659,4686022487209388089376),(661,1130533264413204676),(668,9408699764637844086932),(669,810701263603138593),(685,206716307021897),(686,4464548962835221446687),(693,1932097572630503456),(698,12544240880419607224340),(699,102762421292397422382063641),(700,1328598175166021636),(701,1819482839713095684),(710,13429788191944442740780),(714,13134644787616005259300),(715,138554371571884),(722,38387490355314592152240172),(725,16040706222),(728,445696196653691592624480722996),(743,1878068121400131634),(754,1153058409375604949),(770,119861130461395),(778,1603350193800781892),(786,1153060607593250925),(792,5213210682848442147901098020618372),(808,1751936540138848260),(809,4686035992510108016671),(810,1787965337157812228),(811,9224227824150619873437),(812,1751958533056086060),(813,1823994134176776196),(814,1842008532686258180),(815,76171514145718916993065096),(816,1878069772278399068),(817,11400650838089163833364),(818,1585320400853245984),(819,1535796199658586172),(820,3547445),(821,990910679573217413),(822,3318025),(825,15089778950056423038980),(826,3318031),(827,3350799),(830,3449113),(831,257515709381291294091886362632),(832,3547417),(833,1130524467044843668),(834,3350811),(835,8265136760400524206236),(836,1866192158128120523177374324523020),(837,3547421),(838,3547423),(839,3350817),(841,3252517),(843,3350821),(845,3252519),(846,3285287),(848,3350823),(849,14352044320389790793794),(850,14499618272979467206722),(851,3910970977696532979718),(852,1819512527466643500),(853,1842030525603495980),(854,1711436585125773371),(856,14942340130748496445506),(858,1026930674592751688),(859,8412616116498780954676),(860,125906229502109),(861,3252537),(862,3187015),(863,126035128849273411945013284),(867,3350847),(868,210015244755006),(873,3547457),(874,3252551),(876,11990861078954968186946),(877,3318087),(879,197370861011038),(880,80273342496875),(883,37782658434060211594600456),(884,180875501912134),(885,74960079298656350311006328),(886,92368775725188),(887,1026900988382969956),(888,14610298737421724516418),(889,900800198816596040),(890,954843394345042004),(891,80273342496832),(894,2941269),(895,3449173),(897,38388007008281438160666684),(899,2924887),(901,1711437685778645084),(903,3514711),(905,1126025263114666116),(906,13134550210374361784388),(907,1134987379439861884),(912,3514721),(913,38388006850642804537008153),(916,126034501659974905484714052),(917,3449189),(918,3481957),(921,4612235518061845119014),(923,3449191),(924,3481959),(926,61147003097275227364555517762478899266),(928,1143994578694602878),(931,138001327235220),(932,3481969),(933,9298019300196190748820),(936,1860053722890649650),(937,963850593599782998),(938,80273342496792),(941,4612231011163079073852),(942,423388948346871828),(946,15089819494548301324294),(947,810728206269186100),(949,1148555359906676895),(950,657604719426961424),(955,3137877),(956,454911396825079844),(964,12986944727638283100185),(967,66526762426441),(977,15053034108739421585474),(978,12544222866020157857817),(982,1117012568181407864),(989,1720444884026400827),(994,196821105025094),(995,106390158035979087915786269),(999,1135006623041028244),(1006,68010268698602296885641361),(1010,13577366643733887983633),(1011,8449581680390569533588),(1014,711649014467035166),(1021,1711436585125765173),(1025,1148555905836744852),(1026,1878069770868924493),(1027,1148557009912176828),(1028,563016480653484105),(1029,9445872513899875238061),(1030,3579051200253008257049),(1031,38386973864499874327928857),(1032,8458396230616527526634116325482564),(1033,8412688192242479177875),(1034,1117003217701371920),(1035,9150490364358582894712),(1036,1153060607123431581),(1037,8458606640825314068308624958464037),(1038,10671390744),(1039,188022327418899),(1042,9445881514501254660255),(1043,9445872513899271258316),(1046,9335178538108174377117),(1048,1657385142991847469),(1050,14905446628855839596588),(1056,77380587575316034992365765),(1063,12986944723789992796192),(1068,105015240130704),(1075,13909408048608015351885),(1080,9187509969790390550692),(1082,1031423831812767891),(1084,37782658542159797328248864),(1086,484579372508127609298420768501293839138852),(1088,900818887359651892),(1089,14905541226988472623148),(1090,115465624213971495018872894),(1091,122407650373614628820762655),(1093,1116972980930379896),(1095,9371972920119111884869),(1097,13208364209916231737417),(1103,445691663440153979994199629876),(1111,1612356293946572838),(1118,14094924830806664527910),(1124,1612345847780466735),(1129,8412530535465772695652),(1134,140204712927391),(1136,14020088513048594620445),(1138,123625283020400502434316292),(1142,1540282755446358089),(1143,1540284404713799759),(1144,2892057),(1145,846776247090651269),(1146,1720444885033271358),(1147,188022797295701),(1148,186340364618458505027771669191658637295096076559859764),(1149,114860497212369227316109380),(1150,13208364209916433064009),(1151,3416421),(1152,33249445004552116728627268),(1153,1540284404713701407),(1154,3383639),(1155,2810185),(1156,3416445),(1157,3121505),(1158,15385052987366054707277),(1159,37783433354953239219109920),(1160,37783433323428041827393568),(1161,210015244730430),(1162,77380661294731738014687439),(1163,544759509646406076895413289100),(1164,77380587570808037050065044),(1165,1153061709319864540),(1166,1531274456680013844),(1167,3383679),(1168,3137917),(1169,1148557009912316094),(1170,3121521),(1171,37783433363966486458892368),(1172,1148557009912430812),(1173,1157564209166024768),(1174,1157562001754161216),(1175,1612349146718314566),(1176,8006697641899207491636),(1177,977347095474798616),(1178,977347096280104984),(1179,25703686248),(1180,841868142126996347231526092820),(1181,187472571678793),(1182,309515538592784015738666352672),(1183,1157565308677881920),(1184,1157562001888608320),(1185,1153061709319733436),(1186,2892119),(1187,38387896273767753061204000),(1188,38387453493361538668937248),(1189,12080586804),(1190,1148557009912398040),(1191,815244451218964504),(1192,1932097572764778528),(1193,1157494381789249600),(1194,2941271),(1195,1153058408301666473),(1196,3416405),(1197,1589821251701587988),(1198,128101158518848),(1199,128099816112192),(1200,1873550777474744352),(1201,1535780805421957152),(1202,29319919527919614859722784),(1203,1589840494832894014),(1204,1720444885033402462),(1205,1026940575633997924),(1206,99517144924293),(1207,8302007727800893153481),(1208,1720444885033402430),(1209,1148557009912430780),(1210,1711436585125814331),(1211,38386863053418398359093280),(1212,1148557008301686972),(1213,136904567431369),(1214,9261116804849248575636),(1215,626455393059973521956687609992),(1216,210015244501054),(1217,1724939137671037008),(1218,3023207),(1219,136903694819497),(1220,262470492037476332793191841836),(1221,1153040265285402696),(1222,103366241001619),(1223,117110606307475),(1224,98964167098393),(1225,1013430876867567764),(1226,1148557008368713906),(1227,9335025395928627650708),(1228,12617949332),(1229,105015844151461),(1230,2924885),(1231,257522057164249056065618214932),(1232,125352446599192),(1233,139100368904340),(1234,4686022493257373302864),(1235,29319845709414273399390228),(1236,3514709),(1237,140204713124072),(1238,23690420328),(1239,56494725384528362084999568864028565510),(1240,3383655),(1241,1540278906820042759),(1242,572025878931292208),(1243,12986944728738600329247),(1244,161631296610313),(1245,37783396443444095414935572),(1246,13134550210373355151433),(1247,544992735825420370),(1248,1711436584656273468),(1249,14020097521897922011165),(1250,14093884498192089227295),(1251,13134568226422340083780),(1252,8560320698775009566884),(1253,886396503815519383892395081732),(1254,86867928686625),(1255,3449175),(1256,3137879),(1257,1720444882952626235),(1258,3449161),(1259,257520848090832965900827885576),(1260,257520848017045989606123896840),(1261,257520848090832965900962103304),(1262,1148557009912447198),(1263,262468981064678267941168398340),(1264,9298203974172413624516),(1265,9298226493818341236872),(1266,1589839396126556220),(1267,37783433305410893599178784),(1268,9445881505701738938527),(1269,940942028867007175288410308644),(1270,12148048020),(1271,12618144956902162473030),(1272,2793801),(1273,257517220870652264244409040916),(1274,136904768676041),(1275,1724931989905834064),(1276,139100368904339),(1277,139100368904325),(1278,29319661241973535297241117),(1279,1711437685778513980),(1280,136903627710633),(1281,37782916796576829731733536),(1282,1026930671908069440),(1283,1585320401322975264),(1284,37783433305411993916112928),(1285,1153058409375523029),(1286,140204578291884),(1287,136904567349449),(1288,1711436586065338413),(1289,3514697),(1290,1585320401456857105),(1291,12544240884268099321929),(1292,98966516178965),(1293,7139982645419444634745590923362336),(1294,3121493),(1295,114860497212360430753120276),(1296,1153061709319880876),(1297,12617949348),(1298,136904298799273),(1299,109955995050009),(1300,37783433282889047305846804),(1301,37783433354950489835978772),(1302,13134635782615975370820),(1303,103915996954781),(1304,815233448183824408),(1305,1711436584052219964),(1306,3023201),(1307,32644834489262066062721056),(1308,13023869734385554604100),(1309,257520848017045989606124191776),(1310,30528956027997586176131104),(1311,12101519022650443767878),(1312,9482747975546707083364),(1313,29319845709410425108693012),(1314,119688268305299409180672066),(1315,7379400237759766667285),(1316,103366241173637),(1317,99517749108884),(1318,3481929),(1319,9335097462319832473764),(1320,841869352861222924863956205588),(1321,85768416796697),(1322,27808430166941764950327304),(1323,12544222866021097775172),(1324,36573843403010710727557149),(1325,9372085499664435683349),(1326,391859901523591188),(1327,414379000178745364),(1328,1126004373065261210),(1329,1153061709319880894),(1330,8560320698775009263749),(1331,66497856775239681491239059),(1332,62870636653085369849487502),(1333,3579091736498750930976),(1334,8449622216635707965641),(1335,137454121820307),(1336,1148548761762881695),(1337,136904768676053),(1338,1153061707239014572),(1339,309516445619280203025519771668),(1340,554659404659050867546205044872),(1341,1711436586065633372),(1342,1711436586065240109),(1343,14130777965448451899423),(1344,11806208975238779371537),(1345,1927609368179417180),(1346,841876607301413200737071677508),(1347,572025878931292220),(1348,4686036004056255414320),(1349,1157564200911634496),(1350,14093884496542821785631),(1351,4612235505416387600413),(1352,572025878931275814),(1353,1612420065218281542),(1354,1860047126223577158),(1355,12544348967910376710164),(1356,12544348967910376710169),(1357,448185376023087262117401198613),(1358,140754200305879),(1359,12101532526851584565256),(1360,210015244730462),(1361,12544348966810663755796),(1362,2150128559605231334346751075393563),(1363,130307430326444),(1364,38387453524886736060530736),(1365,3137895),(1366,140754200305877),(1367,4685864848025203187729),(1368,139650795937950),(1369,14362591365),(1370,3121509),(1371,959376134184804486),(1372,12617949317),(1373,1013430327178879174),(1374,136353871331448),(1375,9298059818841827450941),(1376,9445881521098324426911),(1377,1950076232515354632),(1378,102767107283307751627292692),(1379,37783433251362199170162708),(1380,38388006841633956014825492),(1381,1144031963700273247),(1382,4058752118411607195686),(1383,188023132897367),(1384,1711436586065633340),(1385,77078318974690209109884956),(1386,267426484283635815526437519368),(1387,1612345846773891110),(1388,262470492037476332792386478086),(1389,4058770142157039075366),(1390,1121518367436087431),(1391,1607845547359404080),(1392,1612356293946572870),(1393,563017030409093156),(1394,12581165904211053658180),(1395,703177750965524787600768081940),(1396,9372081014208897974367),(1397,1026937271394050132),(1398,99135754550044025355288644),(1399,194070111248454),(1400,614083549154545128489636921413),(1401,210562785665109),(1402,4686036011203080994878),(1403,103366240837765),(1404,103366240018453),(1405,1153061709118423246),(1406,87420973383744),(1407,124807187701924),(1408,124806717800596),(1409,1873557925105778726),(1410,14020088513048594579485),(1411,1135011021691650204),(1412,1031423832416747653),(1413,1153061709118161007),(1414,1153061709319479477),(1415,136903493492905),(1416,1612349146718314534),(1417,8121049113),(1418,27918278760),(1419,1657394489109315632),(1420,38388006850642804872568861),(1421,1715941285204705342),(1422,11946737727),(1423,810733703222796349),(1424,572004986935386150),(1425,4686035992509906690079),(1426,15680218908594258329636),(1427,1130525566757953671),(1428,116558702747783),(1429,12752142471),(1430,4612172462718655627300),(1431,12986944727637813633049),(1432,9298185943824139460677),(1433,14093884498192089202719),(1434,6493974569610130817105),(1435,126035128867289459990429732),(1436,815207063730430025),(1437,4612122919274128515152),(1438,1032498818955718821412696924228),(1439,130307430383781),(1440,140754200223957),(1441,1153061709319749822),(1442,15053020599039849799746),(1443,64079746868077093224218708),(1444,13577299091390624038989),(1445,77078245219249011094184093),(1446,1153061709117513823),(1447,38388006895683750760792096),(1448,4685909893919564873760),(1449,136353871233054),(1450,12987079838376621506589),(1451,3671534609450030033396217082978368),(1452,314466089824205014045408100372),(1453,1153060607593251003),(1454,725166955476254736),(1455,8117540287063797440669),(1456,1657381842846081063),(1457,7969952816526467080339),(1458,119860593524800),(1459,104465551401095),(1460,484579704875981214396874133141171615416356),(1461,202317321011280),(1462,1720444884026613847),(1463,8449599696438547783828),(1464,14428930078),(1465,33249297354026786837020680),(1466,25233924197),(1467,12987070831176964505632),(1468,208924121587772),(1469,1711437685778587708),(1470,208915598762076),(1471,1711436584052031547),(1472,1720444884831576111),(1473,8560320667435773526149),(1474,1153061709319749791),(1475,1603340298196131876),(1476,1711436584052072507),(1477,1004420922859847710),(1478,1612345847981678639),(1479,9445881522747389509662),(1480,1603340847951945796),(1481,210015244607582),(1482,1603338648727093284),(1483,29319919527919614859681823),(1484,7221171720673890716718013046562884),(1485,940942028867007175288410374204),(1486,108312969494662),(1487,8117540288163510395037),(1488,1612358493708001318),(1489,76170185763930494244798588),(1490,8117535783463230546077),(1491,1603340298196131908),(1492,1720444884026376251),(1493,24093073512),(1494,981902380337037398),(1495,999917878962176135),(1496,1148548762098712766),(1497,1139540462862303419),(1498,99135754586070623149162501),(1499,14056905430107817787460),(1500,959366238379032733),(1501,1873554626168012838),(1502,1013429776952729733),(1503,8449581680389965119635),(1504,38388006895682649101434911),(1505,122408425186410819356295234),(1506,119688342092277903713206338),(1507,9445872513898734149806),(1508,1121517267924459668),(1509,1878059875465732164),(1510,1022438075987951764),(1511,13577366645385034596400),(1512,1008921229187940551),(1513,12987070831177568526368),(1514,12987070831177568362525),(1515,138000857333908),(1516,126035128849273411945013316),(1517,959366236432547868),(1518,267426484283635823223824261188),(1519,1010265461440143035058914607136),(1521,1711436585126035547),(1522,1589821251701473300),(1523,1868003),(1524,1711471770639106140),(1525,29319919527918515347783700),(1526,572024229194293333),(1527,267426484283635822124312592404),(1528,13577299091388744867857),(1529,1153061709319749838),(1530,562167573797991605099480959979389916266540),(1531,981897982156111924),(1532,53198639737299335484866695),(1533,12544348966810663755801),(1534,107599010100150317097787465),(1535,12027664488512367419431),(1536,136904567357609),(1537,1612345847780614223),(1538,761188611106349120),(1539,900773258096992323),(1540,208915598762037),(1541,1148538315999994054),(1542,12544240884268098854917),(1543,1612420065218281510),(1544,63145591533838133689800915740856385574),(1545,4464580493531580956704),(1546,14020088513050138124341),(1547,267426484283635822124312633364),(1548,1585320401457348681),(1549,138554371571901),(1550,4686036004056255397968),(1551,139104932864216),(1552,1878069772278341692),(1553,1026875696326549525),(1554,140204444491992),(1555,999919528296767623),(1556,25233924169),(1557,188574767759422),(1559,188022327492681),(1560,227054990278729),(1561,207263780978761),(1562,977398225181523992),(1563,32519615815150316170870776291770212797987491790892),(1564,12876304794493026664514),(1565,2695489),(1566,3579091739247999860768),(1567,188024743510103),(1568,309516445619338755318233964597),(1569,436896997509955615),(1570,227055460081749),(1571,436900846740512800),(1572,140754200223945),(1573,13577290084191100600337),(1574,32644834489262065055957009),(1575,196819158687817),(1576,1720444883153985567),(1577,2400525),(1578,33249297399069380650074144),(1579,250093207781356229803358027796),(1580,8153897781426362400800),(1581,4464580493531446640672),(1582,9187451419146071080988),(1583,1148557008100040852),(1584,8449514117048363720852),(1585,8560194581487600410695),(1586,1121515609998917656),(1587,12986944724889504325663),(1588,1153061709118423199),(1589,27649843304),(1590,52896666541324006669254792),(1591,1153061709118423212),(1592,9445746363622755115089),(1593,1144052860529213664),(1594,140204713124056),(1595,126035018141776923609833493),(1596,9335065929974743187652),(1597,9371954918370355814558),(1598,16711876713),(1600,125906229469332),(1601,8560194566646207381637),(1602,981901280825409620),(1603,1031427681311695017),(1604,963880277930328145),(1605,38388006945224996063715360),(1606,8121049141),(1607,13209192872247667769350),(1608,117110136406173),(1609,38388006954232195318456352),(1610,139104932864215),(1611,119860593524760),(1612,1135026966690889852),(1613,136350113235064),(1614,792726454291046533),(1615,1958031),(1618,314470019275885660304069607472),(1619,13577299091390355546160),(1620,454915245249994790),(1621,29319808824936074953621524),(1622,1008926177124515936),(1623,37783433305411992103944221),(1624,262470492037476332790507159556),(1625,1044931881915957381),(1626,119687567288493311217205314),(1627,8560320667433760235559),(1628,454911396623753254),(1629,140754200338601),(1630,1148522920823586975),(1631,2535571103424878000936832075251758),(1632,1153061709319413908),(1633,12101532534548837507140),(1634,1153058409375604951),(1635,15385134050510213890067),(1636,16040730798),(1637,20771337592410081520240230993746149422),(1638,810734800049782805),(1639,1711436585126027349),(1640,1153061709118447775),(1641,59243416400319521383055493),(1642,1711437685778645052),(1643,391859901724917780),(1644,572010484829069344),(1645,14020088505352482988085),(1646,141304291885153),(1647,1026919677798555669),(1648,1008905279020638229),(1649,12080586817),(1650,60452932263509390797471782),(1651,9445881522749269852380),(1652,41376866597732166802903277606969704486),(1653,8120606744),(1654,991285),(1655,657599221734514713),(1656,1148515773259808937),(1657,77075994684936923921252380),(1658,1153058408905646249),(1659,1134994527070748796),(1660,88558428450222707931988034),(1661,1013398437381013534),(1662,4605621171847474876342859935495687360074891301),(1663,125906699329705),(1664,1031429330176303261),(1665,103366241132713),(1666,1585320401457127441),(1667,623993417214838407918899241096),(1668,815233455163146264),(1669,1932095923027591238),(1670,792726454291169415),(1671,1657384043479957551),(1673,168381432498936368805749419182879951168154118591619124),(1674,41376785356663129544800671906790801446),(1675,4563960632312934955424507616460830),(1676,1116978477548609557),(1677,5829878273805897859102),(1678,5172571576356751824392614239182900),(1679,1148554809546907817),(1680,37388208916060208955421440741650890782),(1681,8560226109437932273733),(1682,9187451425194257449012),(1683,1589831148581290032),(1687,1008892084881104917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720985,get4 s2720985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f863d480c50f95 0x2a6e05d8a9b16ae 0x179a0efc1df0549 0x2a6c41e42a58aca) (w 0x434679886c9537 0x8ec12e8be1185b 0x48454d883d0176 0xafc15e8cca8243)) (q (w 0x32ac5ac8a091222 0xb840b0846f0662 0x2c8c69088cb0962 0x235447385f10f7a) (w 0x4841f68c811346 0x1ff2170c0571112 0x5d254dc4c31936 0x18bc1d8844f0706))) (q (q (w 0x1e04096812b0816 0xb040a3868d12b2 0x1c44384870f1646 0x326c3ae88f70ffa) (w 0x340a5f0c88907da 0x31fe16982cd145e 0x15c2738a9b17c1 0xd145784be1821a)) (q (w 0x25641e180f70816 0x1c4438483770d02 0x12402988f70ffa 0x58425883ed1936) (w 0x222c5f088cb0892 0xb8406880d70f7a 0x15c09084230802 0x1f1c238895a85c3)))) (q (q (q (w 0x25b464d434587da 0xec42e1887c8893 0x2a34161862f0f8f 0x23fc3c082e9025a) (w 0x5e40fa86d30d1a 0x1c44384870f051a 0x97412f82a908d2 0x2c64473875d11ee)) (q (w 0x11243fe84c30582 0x320446a87bd02a6 0x15c3ef88890476 0x256e12c897e90fb) (w 0x25fe2f8829d158d 0x19f429f89b901ed 0x19f636586cf1362 0x2b6c3a789b91585))) (q (q (w 0xba444185830b76 0x1a6c2cd850d0cfa 0x1a2233ec6f10d62 0x1c623c830900e2) (w 0x1a2625d84bf0cf9 0x143c23483310cf9 0x143403886890eba 0x2abc450856311aa)) (q (w 0x87c114879b0b36 0x7d40ce8173193a 0x326c524828d0552 0x1ef40a988890476) (w 0x15c1f6897f11ce 0x32c2038c0570fbe 0x7c07d83b1007e 0x4ac096840b0c5e))))) (q (q (q (q (w 0x1a344ac878101ee 0x1c44384870f0d02 0x1d7447b847908d2 0x1c43fe84c30582) (w 0x1f7c43e87bd02a6 0x222409083ed05c2 0x17c373407180ae 0x60c12d42e18606)) (q (w 0x9ac16a82cf145e 0x34406b888b033e 0x1c4474823b0dd6 0x15c224467d80ae) (w 0x6419980068893 0x10a430980fb0716 0x24143b98113022a 0x1bec4d484bd0d16))) (q (q (w 0x2a8c52a875d0e0a 0x1812003c3ed08f6 0x239c2ee8c5f08b2 0x143422487fd000e) (w 0x8ec211840117ce 0x15c64088d51112 0x54c4018999051a 0x3042003c0570fbe)) (q (w 0x26a425389b10ee6 0x11ec551875d0df6 0xa3415488e70033 0x674524805707da) (w 0x2acc16b826b0332 0x108c20080b301c2 0x1c02b87df0476 0x1c4474867d0f7a)))) (q (q (q (w 0x2d62003c12100ae 0x1fd4038c16108de 0xfb45918d170f42 0x18bc22787c68893) (w 0x4ac0968a8d0586 0x1a3447f878105d2 0x1c44384870f0da6 0x346c3ae88f7028e)) (q (w 0x1efc46b888d15d2 0x67413582bb0892 0x5e41468a2f03ea 0x268c4f6825d0222) (w 0x15c11d84231902 0x343407941118c4e 0x6741358c7f0416 0x96422cc23b145e))) (q (q (w 0x19f60688423097b 0x2cea344c0eb0f41 0xd6c0a883c30962 0x69c25b86f3144a) (w 0xbdc377826b0352 0xfb407582cd173a 0x12dc3f741a782f2 0xaec03887f5144a)) (q (w 0x69c07987f70136 0xfb42118b231462 0x1c60c181790476 0x9ac2ee819d0139) (w 0xb3417d871705f2 0x16845b4409d81d6 0x18bc2e185f70b46 0x23fc3c08a8d0586)))))) (q (q (q (q (q (w 0x130c47b87090e1e 0x69e3d587b70f42 0xf0c10f84b11551 0x28941ad81b70fea) (w 0x1fbc2cd82fd0aca 0x1fdc28684b7133e 0x25c04346cf87da 0xd8c0ba867706ee)) (q (w 0x8141d882ed0706 0x4b4205862f089e 0x25643c080f70256 0x1c2438786810d1a) (w 0x51c3ae88f70e22 0x1b3c04bc3ed0986 0x14c02482bb034e 0x3cc01e809b033e))) (q (q (w 0x5e40c18071013a 0x35c33e8a2319fe 0x484211811101a2 0x1c6003810d0476) (w 0x12f204ec1e30461 0x674506411181a2 0xbec17c826b0bba 0x5d607582cd0e82)) (q (w 0x22942b28a2518e5 0x284091875c8463 0x216456582870146 0xd6c0db88cf1336) (w 0x229417e8565144a 0x108c28684b7133e 0xb3c46c817907da 0x26c0cf80530092)))) (q (q (q (w 0x33fc0c1817501e6 0x8ec21181111446 0x274050c0d701a2 0x1c6003812100e2) (w 0x1b3c2618af31519 0x179c2b281af0676 0x2f9c2ee85ef0c2e 0x8ec12e8c810846)) (q (w 0x3cc05c89ed02f2 0xbb4658409d8846 0x18bc00f80fb0762 0x3dc095812d0816) (w 0x1a0434689590f02 0x11a438887090e1e 0x25c3ae88f708f2 0x12436784c3028e))) (q (q (w 0x69c04e803d00a6 0x9a4166874b0892 0x320402b83ed0576 0x27b40bc823b1496) (w 0x276090800700e2 0x28e0ce897d0e25 0x62404e809b04d6 0x8ec64089ed04ba)) (q (w 0x4460d682cc813b 0x2a443ec412384d2 0x142c2cd8ada82eb 0x6e4297857d043e) (w 0x25fc0ba85610a66 0x228a0bac28d07da 0xd144668a250346 0x67415481750fc2))))) (q (q (q (q (w 0xdc091826b0332 0x2ae455981890052 0x100404e80b301c2 0x1c11d81210846) (w 0x2aac2a2409d80e2 0xa920bac59b0d92 0x12dc2ee88a50c2e 0x2e446c823b17ce)) (q (w 0x9ac3e782cf0e82 0x292c12e8c8107da 0x27b40c481790476 0x8ec12e8c810146) (w 0x2292051c9ed0312 0x23640db8565096e 0x12414082cf1336 0x5e4051809b033e))) (q (q (w 0x32044f6825d1496 0x3ca051c23b07da 0x68e05980e10246 0x288c3a08183059d) (w 0x8ec13581a31572 0x100407041a38166 0x11ec52f8230834f 0x111a0d6c7e311d6)) (q (w 0x32e43ec8c5d1a3e 0x100400c84230fa2 0x142c607401987da 0x1bec1ff8a711362) (w 0x8c620481af894e 0x1f5c0b0846f187a 0xfb421184010f3e 0x2a8c0d7875c850f)))) (q (q (q (w 0x744506828708f6 0x159451281b903ca 0xfb421184010032 0x347c4664019851a) (w 0x32e452f88d708e2 0x283411841af87da 0x7942388c3d03a2 0x159451281b9119a)) (q (w 0x2b4c0a981af1146 0x49c0d680190f7e 0xaa40d38ab30052 0x2cc11d83ed04b2) (w 0x68c134819d0332 0x1c404e81210146 0x662008423000e 0x2cc00c8ab9034d))) (q (q (w 0x1c038809d0146 0x10040518b290242 0x27403880070242 0x974154874a800f) (w 0x1c602b88688033 0x83461684c316ad 0x260204ec23b04ba 0x30ac47b41a38f02)) (q (w 0x1fac0d6c4c3034f 0x1bdc04d80eb0576 0x27406b80d10142 0x276003812100e2) (w 0x21844ac8a251589 0x1d7447b84710e12 0x62411b87eb0986 0xfb464089ed0146))))))) (q (q (q (q (q (q (w 0x294c50d40a18f96 0x28942148861064e 0x216c482871b0aca 0x2a8c52f86fb12b2) (w 0x674154886b08f6 0xa401b812304d6 0x1ea407980e11572 0x1f2c05080b31652)) (q (w 0x8ec1f684230802 0x484003809d00e2 0x15fc2868ad4800f 0x159442186b71102) (w 0x11bc3ae409d80aa 0x4b2050c8490962 0x1a0434680f7007e 0x130c04b88f70e22))) (q (q (w 0xb3430387e9028e 0xfe14082bb056e 0x2ac4429812f11f1 0x189c13282690566) (w 0xfe01f87a68147 0x28e08683ed0146 0x6c40d9809d1095 0x7a40f2885310e2)) (q (w 0x2154167809d8566 0x15c42882690146 0x2942051c121000e 0x212c37d8561031a) (w 0x210c440889f152a 0x6be02b885107da 0x1e2c47b89451429 0x212411484b102c2)))) (q (q (q (w 0x6bc2b28a251966 0x25a106c05710a2 0xf407587e90582 0x8362cd820c812f) (w 0x181c3d380970ece 0x1c09082b703a2 0x90412185d9021a 0x8de44f88428463)) (q (w 0x21c42b2884b0b36 0x8c40f481e50366 0x15c42883ed04d6 0x2820f4c0a3000e) (w 0x28659187e91a26 0x67413382ab10a6 0x1c09083ed03d2 0x166411b884a83d3))) (q (q (w 0x179c51085610aca 0x90404e82b70c82 0x15c42883ed04d6 0x347c51286b6813b) (w 0x2564424840b046f 0x1d74384846f04b3 0x674155885311ee 0x7a40f18855013a)) (q (w 0x214409083ed0146 0x38a051c057000e 0xfa091c0b30246 0x189c20081231562) (w 0x79464e80e2807f 0xfc13582310247 0x28c059810d0802 0x31ca01fc121000e))))) (q (q (q (q (w 0x2a44425856119d2 0x6640ce82ab10a6 0x21441f68627007e 0xfe003828d00ae) (w 0x100404e8123059d 0x327c09f409d8166 0x11bc3ae84a7016a 0x212a091c3811092)) (q (w 0x7a62b0856519ca 0x6e40f28a0d0245 0xa401a80f303d2 0x9a4155876710a6) (w 0x2740cc819d033e 0x46c08b803f10aa 0xfb421180a30166 0x1c02b88510242))) (q (q (w 0x1d9c03e811c807f 0x3941668135025e 0xaec0d687e901d6 0x83203ec03f000e) (w 0x1594641409d8bb2 0x28c2cd81ae8147 0x1d9c04e81d1030a 0x1fa407587a7013b)) (q (w 0x15c42883ed1646 0x45e12082430bb2 0x45c3d380970139 0x9ac2ec82430482) (w 0x1c428812100fa 0x250a03ec10d00ae 0x11bc42980978c82 0x256420582371092)))) (q (q (q (w 0x23dc3ae870908be 0x78c42a809d87da 0x2144090807d022f 0x1f601f8057000e) (w 0x22f2050c3ed0141 0x1c3438787390f02 0x48e42484b111ee 0x28442985e70c8e)) (q (w 0xfb402b885103d2 0x1f40cc8267022e 0x15c00388510242 0x2abc3c5407d807e) (w 0x28c10f822b1086 0x1e9c0718185193a 0xaec0d687e9059a 0x15c42880b30802))) (q (q (w 0x28c0d740a1800e 0x9ac2ec80e3006a 0x1004059859b0142 0x15c428812100fa) (w 0x28c42140a1800e 0x11bc0718a5f006a 0x21442008d1d1092 0x38a08bc0b300ae)) (q (w 0x214c3208b851566 0x215404e8117094e 0x48421184010142 0xfc02b800710a2) (w 0x111a01fc07d0166 0x27621188431a2a 0x17ac04e8a250245 0x15c42881e90802)))))) (q (q (q (q (q (w 0x318c27c409d87da 0x2564482871b0852 0x58423784090df6 0x1904424844710a6) (w 0x21542f585e70702 0xdc0f487a7013a 0x6640cf87670052 0x100403e80b3007e)) (q (w 0x214409083ed0846 0x271201fc057000e 0x1bf43e2407d94fe 0x1584440884b1272) (w 0x191c51285e71086 0xd144bf884910a6 0x1dcc4e0409d87da 0x96438440a19352))) (q (q (w 0xfb452f8c2f08e2 0x214404e88551086 0x232417440e380ae 0x7844c485b50b86) (w 0x19945c486110c26 0x1dcc08a88ef09f2 0x1a2c48289b10e36 0x1bec4ac89a90da6)) (q (w 0x32ac2048b1f0e0a 0x19040a9847110a6 0x28942f387a71092 0x20fc1f680e30aca) (w 0x21443e4809d10aa 0x484003803f00ae 0x205a003c007107a 0x158c0b981b50166)))) (q (q (q (w 0xfe0ce818b1902 0x2760c5845919fd 0x38e0598b2901e5 0x65c66088dd0932) (w 0x45e46b8a4111b2 0x347c2f3864711d5 0x111a08bc1170ac2 0x179c2f481218aca)) (q (w 0x4be08b8a410247 0xf7c0d6c33d06b5 0x794117859706ca 0x6740dc81a50552) (w 0x3840b98069006e 0x2cc04e84471652 0x32040c58cff0bd6 0x27608b812f0ac2))) (q (q (w 0x228467f803f0551 0x293a01fc8e711aa 0x249456840e1830e 0x7445068b4a822f) (w 0x5ce2598b96825f 0x69650b83d112c5 0x6be1f6893b142d 0x7420f1c59b15c1)) (q (w 0xaa46438aff149e 0x7a60da81b90412 0x29ea106c36b0c21 0x56c0d24231945a) (w 0x62c0f441a588e2 0x8de4aa88fc83d3 0xf44121c57f06e9 0x16e5c0805a84b3))))) (q (q (q (q (w 0x99661789d11225 0x1f4441682b10e8d 0x702133c0bb018a 0x706297852d006e) (w 0x12bc1e4833114d5 0xcee0a48c3c850f 0x33d21b5c585197d 0x21d417a43ff8c8e)) (q (w 0x125c009444998c2 0x2b942034459890e 0x26a42e18a8288d3 0x15fc23cc40708d2) (w 0xcee259833a896f 0x11e225ecb99080d 0x18fa23cc5890612 0xc0c23445898b52))) (q (q (w 0x1c244ac881a88d3 0xc0c1f68c2f0ef2 0x92c28e467d8a1a 0x256447f85cf0816) (w 0x147613687bc8497 0x8d425f88e50f45 0x1bec0be851511ee 0x102c4cf8bef0e12)) (q (w 0x14342f883ed0496 0x170c5ee417d8192 0x15fc1f683030cfa 0x15c28e80068a2b) (w 0x1f042f88ae28b9f 0x91c28b840a8d9f 0x1dbc37f86cf049e 0x1f042f88ad10ed2)))) (q (q (q (w 0x91e14c83ed04da 0x1914123424f800e 0xb040d34247800e 0x145e19587c4834f) (w 0x1b3e25f83310a1d 0x1c373c26d0f7d 0x91e2e782470dd7 0x12fc484836b1829)) (q (w 0x13ec38482bf057a 0x9962f88c2f04ca 0x1bf6003826d0f6d 0x1bf2389c26d000d) (w 0x1045664247848e 0xd241e385ad135e 0x30543088405068e 0x24244ac832b0532))) (q (q (w 0x30bc3868a4d0e12 0xc6c29946fd87da 0x14723a3c563031a 0xcb4658474f80ae) (w 0x13ec25d8264865b 0x17ac2f887ab126a 0x15c1f687130ac2 0x1f02132c4e7000e)) (q (w 0x1f02132c2650e26 0x99412347c784da 0x1c37385cf0c8a 0x99625989b6848f) (w 0x31323e7c6e5147d 0x9b43da481b82c6 0x21660038247105b 0x23dc20484a90001)))))))) (q (q (q (q (q (q (q (w 0x1dbc48286ff0852 0x9b42bf8cdb0ed2 0xfb42378479000e 0x21f60bc806e8003) (w 0x216413680010f6d 0x8144c44001800e 0x8de11b88ec840b 0xd12029c05305ed)) (q (w 0xcac4f94345819a 0x227e1f6830307a2 0x1a000c0010dd5 0x1042a148e5905a) (w 0x293439c85c30692 0xfb44d9870d0dfa 0x241c1a340418656 0xd8c26083c7084a))) (q (q (w 0x119c20280410cba 0x30419583ed08ee 0xe440d64041819e 0xc6c3a389e306ca) (w 0x394075875500d2 0x108c20084470f42 0x5cc13685610bd6 0x442c83ed08de)) (q (w 0x600382470b9e 0x1baa0b9c0e519ed 0x130c5f640018002 0x145400341ad8be2) (w 0x166c1958b72848f 0x16844c443d387a6 0x2ccc31482c3058a 0x119c484878114fa)))) (q (q (q (w 0x1d74384870f08ee 0x17c406484c311ee 0x1096395887c880b 0x218a038c00100e1) (w 0xfb433e8b21196e 0x19f44ae44c18be2 0x30141e9878c8a2b 0x39437b84c100aa)) (q (w 0x15c2f8851501d6 0x191443684050fd6 0x400388570f52 0xd741ec833c87a7) (w 0x28ac0be82fd06c2 0x25ec03488630afe 0x108c07580e50dee 0x17c4064885707da))) (q (q (w 0x5f6222856510da 0x130623b84671311 0x1fac1e9817d10b5 0x215c3d4886d080a) (w 0x400380710c8a 0x239a0bec00110c2 0x402b817d125a 0xf4e18184b682fb)) (q (w 0x1ea2202ccdd02f9 0x7d466445158002 0xa7c1ad86ab0c7e 0xbf41b185ef0bea) (w 0x12dc23c8a7b0c26 0x341a23cc0690afe 0x11e443187470636 0x297c42d856500d2))))) (q (q (q (q (w 0x3ac07282d70dee 0x26a43b9807110ae 0x4435846f0812 0xc9c00383ed02fa) (w 0x10a425384af0952 0x1bec482840511ee 0x256438d84550fd6 0x1c1f680c90812)) (q (w 0x14540be886b08de 0x170c20a40018002 0x1c627d832b11da 0x13e20bec59b0962) (w 0x21a2202c15f07aa 0x105600380570e9e 0x1f2a22ac26d10d9 0x11543e0447984da))) (q (q (w 0x7be0f7811e88ab 0x32ec3d4824f0f6d 0x2a52127c001082a 0x166456887690656) (w 0x18f43d787b70bde 0x33d426b82d71582 0x1041e944b79976 0x1eac1f687af0f42)) (q (w 0x32ec67a8c23000e 0x10540038299096e 0x1dcc67e40418002 0x1c044d485cb0e5a) (w 0x102c53b8bef0df6 0x1edc1e9857f0606 0x33d41f680410f5e 0x105400382991976)))) (q (q (q (w 0x1efc12787a90002 0x93e003826d0083 0x28142bf850d17dd 0x32ec67a824f10c6) (w 0x32420a800107da 0x21aa127c0070082 0x10412783d384da 0x91c3d74041800e)) (q (w 0x1edc20a8001054a 0x91e00084151976 0x29ea127c89f10c1 0xa9442d44b78be2) (w 0x32ec431824f054b 0x1c12380c90e26 0x602084150002 0x4435826d0f7e))) (q (q (w 0x24d42f44001800e 0x91e23d879e8083 0x2cc2127c17904a5 0x32c228ac40b1976) (w 0xd22375c3330662 0x7f456c46fd803a 0x22f43678b6d0666 0x166c48687c51302)) (q (w 0x1ce438483ed0a1a 0x23dc38787810e1a 0x8ac11481d08e27 0x216613688688e9f) (w 0x7c1e883c9061d 0x16ea44fc0f709ee 0x89462548f98442 0x24361268232920f)))))) (q (q (q (q (q (w 0x25da49cc2c11301 0xa34092493b844a 0xc54295861c9287 0x2394496452b8b1e) (w 0x105400086470c0e 0x12c432087c091cb 0x12c44a0800704da 0x23940008607082a)) (q (w 0x258e136894092ab 0x25de4aa87ab0e25 0x3940cc8b830ea9 0x111c03588bd01d6) (w 0x337c3c285610bd6 0x914211840112ee 0x420a8647000e 0x1c3c3c0870d0e72))) (q (q (w 0x34143d0895511ee 0x1c472824d0466 0x255447b89050e32 0xf2410249778f52) (w 0xb0c14b812d0c5e 0x53c11982c106ee 0xb0e0be87ae840b 0x114c01a80810145)) (q (w 0x3ac072875500ce 0x1e843c282c302ce 0x1c3439c83ed0f3e 0x3414102870f0f02) (w 0x117c3d58001082a 0x1d74230846d08e2 0x1c64388868d11ca 0x23dc3878781120a)))) (q (q (q (w 0x1ea44bb800712aa 0x8946938d04806b 0xd43e0408187aa 0xd620a80010c82) (w 0x1b3a102c00704da 0x2a84389873d0b86 0x11b43a188570b36 0x311437d840908c2)) (q (w 0x1c1f680350192 0x23dc387878111ca 0x15c102895312aa 0x227a161c0010c0e) (w 0x215c16184ed0e26 0x11b420587190cf2 0x311437d840908c2 0x814303805712a6))) (q (q (w 0xd4064800112aa 0xd6472800707da 0x12f2038c59b00e1 0x1c242f7895911fe) (w 0xc0c1f68c2f0cfa 0x17bc25e42058a1a 0x92e4ac88ff0496 0xb0e1028cbb1845)) (q (w 0x1cd451f85ad125d 0x14345f7824b0dca 0x32ec3db424b8606 0xfb419582c30496) (w 0x420a803504da 0x139c0904001800e 0x100402085e70bd2 0xd420a80570846))))) (q (q (q (q (w 0x6003826d0002 0x13da020c4e113d1 0x102090c5b9146a 0x188430f848d0b22) (w 0x14aa020c5fb0556 0x136c2708c97091a 0x10602082d91246 0x218c01a8205000d)) (q (w 0xa9401a85e70ac2 0xa341274205806a 0x816102802e8497 0x17ec31c83bd1685) (w 0x3e617680f8849f 0xa9641385fd16c9 0x2342161c4b117d9 0x32ec0174377982e))) (q (q (w 0x8164328204877b 0x208a229c5651065 0x1ddc317448d8246 0x6e40c686f6897b) (w 0x15f42de821f01ca 0x188c125853289b7 0x1fac03580eb09b6 0x57c0a484ed0f1a)) (q (w 0x1c6420582fd113e 0x1a0433489590e92 0x11b423085c70bde 0x1c24386890508be) (w 0x23dc3ae82c30e22 0x12c442b854907da 0x216c411859b0192 0x8142a588630aa6)))) (q (q (q (w 0x186457f424b8f52 0x17ac1a9852f0a66 0x218c2f3818b03d2 0x154c2a5882310b6) (w 0x8142a4824b107a 0x108c200848c8497 0x181c125894109ce 0x92c49585e68497)) (q (w 0x81643282050a92 0x14ba125c5a31311 0x13ba161c31b032a 0x247c45e448d8e36) (w 0x154402b44db9362 0x14ae2a588d489db 0x4c00680110de5 0x15362a688628b47))) (q (q (w 0x81610284ed10d1 0x1f5a2fec65703a1 0xb4465e465782a6 0x19f62d58a6285a3) (w 0x17f2367cadf00dd 0x16463118591059a 0x2542127c24f0cf9 0x329c652874d05ca)) (q (w 0x16740d545fd87a2 0xf7c03d839c8357 0xe762c783150942 0x26f222dc45b0215) (w 0xbc44ef44a18ab2 0x1c4e2a88b168cfb 0x4ba16fc54b05bd 0xbb4187412f945e))))))) (q (q (q (q (q (q (w 0xdae2b6836a861f 0x1baa1acc56d06b1 0x15bc0d546eb85de 0x1dde1f98caa8357) (w 0x1c227dc55309f5 0x152c36740718aa6 0x1062af80408d9f 0x2a9a411cb8716d1)) (q (w 0x176c20f852903da 0x127c12e85d50c46 0x14a615880db04c6 0x23f2311c6471559) (w 0x1904020489f8a9e 0x164615585908083 0x215245ec89d0001 0x100409186410f8e))) (q (q (w 0x2472c2050846 0x179c44e88fd8a92 0x814472864707fe 0x159445e48e5805e) (w 0x1ac69148bd8a92 0xc9c4ac87990816 0x12943bd83c307aa 0xfb42b98b930a42)) (q (w 0x3840e847998962 0x3862c885d10bfe 0x179a2c8c26d0409 0x63405145ff8c8e) (w 0x3ac07287670147 0x84a495c0e1033a 0x24ac3e442138962 0x117c10984710fd2)))) (q (q (q (w 0x1c2a58beb1096 0x213442184b102c2 0x17fc1f685911092 0x1d524a8c205117a) (w 0x67407580e50146 0xb9425e40a381c2 0x28a172cbeb0812 0x152c3db82e508be)) (q (w 0x425883ed0b36 0x27ba051c2050f72 0x18bc193877d139e 0xf0c2d7806b06b6) (w 0x341463382fd0f0a 0x2fd437d87190816 0x1ddc5f5829708da 0x1e844e682330582))) (q (q (w 0x1ee43cf80010146 0xd1425887ab07da 0x254445e87af040a 0x24d42f540a3840a) (w 0xb9405187a685cb 0x81401788bd12a2 0x152c04e40a391ca 0x100430388e3000e)) (q (w 0x22f44d582450846 0x3ac469409d840a 0x1e6400342e58fee 0x33fc10982e50a96) (w 0x58412282b11346 0x11c43ec4213840a 0x12c41f6854b17d6 0xd161a9853285cb))))) (q (q (q (q (w 0x33fc0f4818b0c32 0x2fac23887da8817 0x84c20582e5000e 0x9141f685e70bd6) (w 0x84e10281610962 0x2312172c4470bd5 0x17ac003840b0a96 0xb941098123118e)) (q (w 0x9142118401013a 0x27610288bd0bfe 0x1c205854b0f6d 0x9143dc85e70bd6) (w 0x81445e809d0f5e 0xdda04ec02f0146 0x28e000856d0ae2 0x2109c5590001))) (q (q (w 0x191c22343778aa6 0x108c20085eb0bce 0x1584051440b867e 0x81420583ed0a92) (w 0x24e204ec02f013a 0xffc3da40a38986 0x16443de43ff8f5e 0x12f604e840b90a2)) (q (w 0x236c017854b0b9d 0x20da2b8c205013a 0x12f4303833f007e 0x173a01fc09d0ae2) (w 0x81446d88370aa6 0xfe04e803f1142 0x1e7a04ec5f71311 0x162225ec15b02c2)))) (q (q (q (w 0x1eba16cc4e105b2 0x22f42f34571948e 0x1a2c4c02f040a 0x1646064884d0a96) (w 0x16443dc854b12ed 0x23942c4803f005e 0x1a2c4c03f19be 0x1646017884d0a9e)) (q (w 0x164406487b90425 0xbc01f8cdf0b12 0x31644954589840a 0xef432088550962) (w 0x28641f680c902c2 0xbc2b08205007e 0x16be25888f68b23 0x9ac0db82410e9d))) (q (q (w 0x117c1e784ee8483 0x6742a380e10dd6 0xaec03582410332 0x26045b687850b86) (w 0x1c643c08d050c52 0x1c34482870f0e72 0x1f04258859b0b5e 0x1e9c02080c1019e)) (q (w 0xfc50c85910f72 0xb940178561040a 0x100421185890ac2 0x10601f8ce1005e) (w 0xbc00385491355 0x30601f80c9109a 0x15244d5890d0f81 0xbc3dc87a70002)))))) (q (q (q (q (q (w 0x33840208ccd040a 0x69c42a40e1807e 0x333425982050182 0x3840648ce10082) (w 0x15242f34041807e 0x32442680070183 0xfc0208647005e 0x1ee4060800081c3)) (q (w 0x814020864701c2 0x260c5c94041805e 0x15bc46384b107a2 0x210a060c0010ada) (w 0xaec0d140e18aa6 0x12c4213826b0e1e 0x268c1548d2f033a 0x2ec1f689990476))) (q (q (w 0x296c0178041007e 0x81445e89ab007e 0xbd20d1c02f0082 0x21d40f4831b00ca) (w 0x31f406041a798c2 0x31d4102803f14b6 0x10040d1833f088e 0x30601780410846)) (q (w 0x139c01f826707fd 0x304323804119ea 0x17fc0604041805e 0xc0c5e587348347) (w 0x42b788d1113e 0x32ec02081a30a92 0xbc10280c10c8e 0x1aaa060c40b0083)))) (q (q (q (w 0x14aa0d1c2230442 0x2ec45080c1034e 0xbc20a8549007e 0x10542a9804111b6) (w 0xfe02088db005e 0x742020c0eb0e81 0xfa060c2a916b6 0xf6c282403f89da)) (q (w 0x81669384f6834f 0x99e06983fb132d 0x1a7a172c45f140d 0x202c48d43ff8cea) (w 0x10fc284440b8bf6 0x1d406c8124882b 0x4cc5de80a68a13 0xc7429841338212))) (q (q (w 0x82c0e8452b8b1e 0x163e13688608b13 0x20f21b0c3dd06c1 0x5a4099459184e2) (w 0x130c61f413380ea 0x34c3b345af951a 0x17fe0698a668b9f 0x246230cc43f16dd)) (q (w 0x127c4cb84211082 0x4400982f48c53 0x216218ec321063a 0xc04196462f84e2) (w 0x2082196c34d0696 0x18643144675930e 0x2fda30cc49f087e 0x29a314c4890936))))) (q (q (q (q (w 0xc94016c033005a 0x1bae1ac85ba8067 0x22823a7c5db04d5 0x20823ccc79b00be) (w 0x2514481480b9976 0x9ac0cc8ca89083 0x22f6221895690b3 0x2642469c89f0f5d)) (q (w 0x9cc3aa48e584e2 0x313c1f98cb091ef 0x140a486cc2f103e 0x37a48cc43f07b2) (w 0x46c30c491b8166 0x140a08dc43f092a 0x216a24ac43f07ba 0x23fc43e46198aa6))) (q (q (w 0x1772495c1b110fb 0x87c05546058c0a 0x2a8413e82c6928b 0x864550427d9302) (w 0x13ec2e280708433 0x86648f821880e3 0x9f40cd869d0d85 0x26040b8833303fa)) (q (w 0x9f62cd87c50736 0x12021cdc599113d 0xcc449744819872 0x2e4c47144fb8b3a) (w 0x13cc2328b448d3b 0xfac4df446589ee 0xd1c00f82388d87 0x8643ab401f8696)))) (q (q (q (w 0x158c0f449518bc2 0x2f9c361899483d3 0xabc67882a88d87 0x33fc36149538476) (w 0x1b0e11d802f12a6 0x1e824aac0d50ea9 0x43c2d7881d903a 0x1ea42d7c91f120a)) (q (w 0x1e9c36187c1005e 0x1ea24bbcc6b19d6 0x3ac4aa497d99c6 0x1e844be810f129e) (w 0x253e01789770966 0x253c139883d04e2 0x21b2361c6c312ab 0x253c13986c312a2))) (q (q (w 0x144c06a8afc8d87 0x25de3f5810f0a27 0x25da4bec5631391 0x255436184b304e6) (w 0x102361c94f005e 0x15543d7404181ca 0x1b0e2a886c28aab 0x218222ec3f908b9)) (q (w 0x2eac469494f8d86 0x1646122859091a7 0x25e42c889531079 0x164636188610922) (w 0x216c48c84950549 0x21b413e8517094e 0x1b0c43084910b22 0x1d5c48f89b1120a))))))))) (q (q (q (q (q (q (q (q (w 0x2b6213ec8630bc2 0xa962dc8b610b02 0xc6413885131079 0x1fac21f82a50786) (w 0x2db442d83270666 0x145c3e28b1102e2 0x13ec13e8a8b0b36 0x24144d8891f0e92)) (q (w 0x12442f087570ebe 0x218442b886510c6 0xbc36187a90aa2 0x9f636187b482e3) (w 0x234a18cc0dd0ea9 0x254c2cc82b50236 0x28841678827049e 0x17ec32189790816))) (q (q (w 0x124401787b70f82 0x5ec3d3411b84fa 0xafc2d786a71046 0x93e3dc87ab057a) (w 0x89417481bb0e25 0x14140a0816b0f0a 0x244c4c085ef094e 0x1e8415283c3049e)) (q (w 0x2c440518b6d0666 0x247c3a487c509f6 0x1d7c36988ff1362 0x17843b187590eae) (w 0x14343dc84910f56 0x166c469843f0b36 0x5c4017811b0f6e 0x2ed208dc55104fa)))) (q (q (q (w 0xccc21541bb80ba 0xcac40f89ca849f 0xad60b687dc854b 0x46e0b882730235) (w 0x2a520b8c2230b75 0x25f224ac32b0b36 0x1a22289ca6d0bae 0x1d543e080710986)) (q (w 0x43c67f80d512a6 0x62c28987af1902 0x33ac13e84910f4e 0x33fa13ec11b005e) (w 0x9cc4a7459192a6 0x20f42c8886c8b5f 0xbc08d827d04e2 0x35457e87ea8b23))) (q (q (w 0x1c4640810f0986 0x144a361c271107a 0x1b0c41e885b0316 0x16bc24882710b22) (w 0x9cc017811b04fa 0x1c442d411b84fa 0x26c415242718962 0x17438c827d920a)) (q (w 0x276c27b849180b2 0x188c3de45138656 0x15641818bd88b23 0x1b0e1e88b6a8b5f) (w 0x2c22369ca011065 0xf4444e47dd81ba 0x9b4432482396d6 0x234e36988ba9067))))) (q (q (q (q (w 0x11d44568b9f0fb5 0x1c84503845f08de 0x22741e88b6b0e9a 0x17ac46f854911a6) (w 0x3bc3fc814918ea 0xf44493474d9176 0x190446f846f0aa6 0x24662b785730ada)) (q (w 0x117c237819711bd 0x2df42b58772832f 0x149459f4197832e 0x2c345118973100e) (w 0x65c46f45258bce 0x227445689190a4a 0x5243a6843d086e 0x20cc42680ef0ff2))) (q (q (w 0x2c4c46d82db118e 0x25ca0cbc8e31176 0x65c3dc474d8566 0x1b0c229889c832f) (w 0xc0c5d344538a92 0x201e07787f88d87 0xa3455c82991099 0xb0458d8b789067)) (q (w 0x237c2b785731066 0x20ce07787f910ca 0x20cc48cc0f10dc1 0x3a448c483381d2) (w 0x253e58988da9233 0x20ce45d8833032d 0x22ec3dc8c95129d 0x2ae448c48339066)))) (q (q (q (w 0x29cc23888ac9233 0xac422987db140e 0x24243a4872116f2 0xa343bd877f0f02) (w 0x12e4403445382c2 0x234c44e84530d3a 0x236c313891910ca 0x1ee446388bb1626)) (q (w 0x114c646884c88a7 0x149a229c833032e 0x1fe40a484b90ae6 0x236c369889d01de) (w 0x1ee441988c708a6 0x28220cbc8bb032e 0x69a229c4750542 0xe2c03941a789aa))) (q (q (w 0x135623a88788717 0x1bc44f817b0355 0x1c2438688ff0e72 0x1ab42e285f30852) (w 0x2ff4195857f0c1e 0x217a293c7690e4e 0x1ec22b9c85d0236 0x684425469d84e6)) (q (w 0x51c3c341a18d6e 0xfc42346ad82ba 0xfc37a46d3908a 0xcdc21848078236) (w 0x234e47f8b909067 0x20ca48cc3031721 0xbe2419c4cd0872 0x20cc07880e906be)))))) (q (q (q (q (q (w 0xd7e21c83d9066e 0x253e5d6803f1909 0xece1d980110671 0xba4a9c563005d) (w 0x19401749558362 0x1176245845c92e7 0xbd24bbc5531985 0x23b24bcc0f101d2)) (q (w 0x1c1e1f689190e0e 0xc7618e848f0831 0x123e0ca8b0114c9 0x10c24bec0db1325) (w 0x524c8c2f705f2 0x11bc23a86f5174a 0x15c42f499388be 0x1aac39f858c932f))) (q (q (w 0x1cfe1e78b488b1b 0x267e3be89cf0855 0x2f524d1c4b100e1 0x6ac2dc49af95de) (w 0x153c28685269367 0x26de13687b08a4f 0x6a4399828d1445 0x9ac2f785990332)) (q (w 0xb5c26b8ac10c7a 0x942bd47338476 0x146c28c81d3110e 0x129c3938a7517fa) (w 0x153c286850f152a 0x164486457b8656 0x1cac07b8bfd00ba 0x1dbc34089051362)))) (q (q (q (w 0xa3456887750ed2 0x60c2f780bb1446 0x143453a86371496 0x1812443c23b0a9e) (w 0x129c26588590c6a 0x51c2bd8599110e 0x22cc2bf87330fe2 0x8ec2f385250ad2)) (q (w 0x22b443989b7108a 0x1ec421188ab067e 0x15a642e8be70c8a 0x241454a8b4d0855) (w 0x18d605980f28af7 0x1cd42e2828d1841 0x6a419a8cb91446 0x8ec13585eb0332))) (q (q (w 0x1fc416b826d108a 0xf4441585130966 0x190442e88b302c2 0x153c28687b110e6) (w 0x108c091882a8e67 0x15a445484470e66 0x15a621188ab067e 0x6741548a911165)) (q (w 0x9aa399c28d0332 0x6244f687330222 0x1bd2088c23b1572 0x44608880eb01ca) (w 0x1fc4399c4c300e1 0x22d4455882b0222 0x9b442e41118ad2 0x44442287b10ad3))))) (q (q (q (q (w 0xe0e1c18aec8223 0xe92415c3a91311 0x24dc4b443a587a2 0x11bc2d7848c910f) (w 0x2f94277448d87a2 0x37e06f841c921b 0x23ee17f858511f5 0x24de29f8bff0a79)) (q (w 0x2c924dec46317c5 0x45c2dd49bf8b86 0x15fc2a5859b0be2 0x2716139888a822f) (w 0x26ee23d875b1375 0x14624bec49312f9 0x18962e4845f0c4a 0x222a4e4c43b0861))) (q (q (w 0xbdc17c89c911ee 0x1fb40a38c969397 0xdb41b989cb09a2 0x58464b49d186ce) (w 0xdb41b989d1195a 0x119c30849d186ce 0x272e26789ca93bf 0x253621e85651299)) (q (w 0x1d5413685250ecd 0x9cc64b49ef8c82 0xdb41b989ef1116 0x8ec31849ef86ce) (w 0x9b464b46318bd2 0x25ac1468cfe93e7 0x1c6c48485af0c22 0x1bcc37a8a070dda)))) (q (q (q (w 0x177421e84370bde 0xbe417d823b0c62 0x1d9c17a899313a2 0x32b44f7871713e6) (w 0x23dc3d682f71396 0x18c61b3837306da 0x24e2164c2c917bd 0xf4427b8719123e)) (q (w 0x13944c8843d0de6 0xdb41b984e70972 0x18c43a087ed13a2 0xd061a0851889cb) (w 0x15fc3e2850d134a 0x15942b086f30dde 0x1cdc2f585f10a92 0x24e43bd877d11fe))) (q (q (w 0x129c64a87170dda 0x1394656843b1392 0xdb417b83730fda 0x18c43a082f906ce) (w 0x23ea272c9c501de 0x139464b463188ee 0x13961b9836d06ce 0x196a47bcc4f1311)) (q (w 0x2d9205fc0bf018e 0xd9c1b9836d09ca 0x155c4f0896a818f 0x8ec2ee465b8a92) (w 0x26462e28a7a91f7 0x27824abc957005d 0x124c20c455f8abe 0x28ac4df87009327))))))) (q (q (q (q (q (q (w 0x1ac1f449bf8812 0x27821abc35706ba 0x9b45b2435d8ac6 0xdb41b383730eaa) (w 0x27162a5800087d3 0xbdc17a8a2506ad 0xdb41b985a30aca 0x152c377435786ce)) (q (w 0x1bd44a780070abe 0x1b8417d83570886 0x168c0638bad05ea 0xfa41b3836d06e6) (w 0x11d45ed841e86af 0x1b4309455f88be 0x1bbc036c57f166e 0x1d6448489e1129f))) (q (q (w 0x10fc65682f90abe 0x178437080070dea 0xbd41f487670cb6 0x2eb4403871705f6) (w 0x168c1ab888b018e 0x272e1b3836d06e6 0x157c4e58563129d 0x178465687591212)) (q (w 0x1c5c2d182f9087e 0x201c32d80070dea 0xbec17a83571116 0xd9c1b680c7175a) (w 0xfa43b386e106e6 0x1b6484806c929f 0x1d64036835d12d5 0x253c20c845f0bc2)))) (q (q (q (w 0x196c38b80070dea 0xbec1ab888b100e 0x2eb417c82f50dc2 0xdb41b985a3018e) (w 0x1bb41f4876706ce 0x30921aec55306af 0x15844f043e98882 0x1b432f896a8b47)) (q (w 0x281c4ec871b00aa 0x5845b2406d87a2 0x1c5c2af806d0cb7 0xbec4d18741132a) (w 0x1c37a87550656 0xbe41ae82450dc2 0x31c5d6835705ea 0x8ec1b9836706da))) (q (q (w 0x157e0cc8a9080db 0x158414e826b0dde 0x1bdc144874117b6 0x1c5c612841d0bd6) (w 0x32b43118441155a 0x1bd411d85dd00da 0xbd437082fb000e 0xdb40638bad05f2)) (q (w 0xd74122837306ce 0x45b2406d8dda 0xdb40638bad0dc2 0xd5c2a9837306ce) (w 0x143412142898dda 0xf442d787ce8487 0x147c1288b9a8f9f 0x256447f89090aea))))) (q (q (q (q (w 0x30c429342518606 0xdb40638bad05d6 0x168c377835706e6 0xbec17a83670c0e) (w 0x1b43b386f70532 0x209c22f80048a3f 0x190457d8cbb094e 0x32b40be87410bf6)) (q (w 0xa2437a85530c46 0xd9c1b680c7175a 0x147c38b835706e6 0x32b42208c7882fb) (w 0x11044c980de8a3f 0x1b94275866081bf 0x195402c832d0cfe 0xfd42e284af196a))) (q (q (w 0xdd4183830107e6 0x15fc2ac8c470b92 0x2762196c3d10656 0x197420f805908be) (w 0xa1c19683630176 0xc0418387550cb6 0x172417586e106ea 0x15fc2ac83f307ea)) (q (w 0xf440638bad0656 0x168c37780df195a 0x1bd40be871705f6 0xbd417c806d0512) (w 0xd5c1b9836706da 0x129c32d8c4680db 0x17ec3208afb0eaa 0x2eb403689a30e82)))) (q (q (q (w 0xdcc1b3836d018e 0xdcc036851f06ae 0xbe41b3836d05ea 0x1b637682890dea) (w 0x262206fc59b1125 0x11ac14a82a300b6 0x33bc445417d88fa 0x2eba036c75500da)) (q (w 0x171421442878992 0x101c4f889768513 0x67c0d8429587da 0xbe61ef835a85d7) (w 0xbee2e285c308d1 0x1c2c1d1817d15a1 0x1d64484857f0be2 0x1d7c3a48757123e))) (q (q (w 0xcb617d860c82fb 0x19f21abc2730f65 0x17345144367865e 0xdb633182530b8e) (w 0xa921b9cacb188d 0x26c450982a58376 0x1434393872f120a 0x1ba44bb43df8656)) (q (w 0x233c21083d105fa 0x15fc47586230c36 0x230c19583df0a36 0x176c1f583f704ba) (w 0xe542f4850d1122 0x22945b18741007a 0x17ac46c85490aca 0x1041b988c287bf)))))) (q (q (q (q (q (w 0x188c0a988cf01e2 0xa921b9c8eb1282 0x224407888c30656 0x26c4509803d0a1a) (w 0x146c393872f120a 0x159445283730afe 0x31f428681790bd6 0x3543f187410bd2)) (q (w 0x6240bc83df01b6 0x9f2152c18b11b2 0x21a13ec05d00b2 0x16402f819b07fe) (w 0x66c0588578810f 0x293402180f70376 0x4b41d880870d02 0x1c3415d82010d1a))) (q (q (w 0x2164654850f0e22 0x200456581491206 0x153c195823b0082 0x21543e088910a1a) (w 0x233c22188a511b2 0x22d421b88c30882 0x22d40c58189054a 0x20ec47487c110aa)) (q (w 0x2b41dc80a48083 0x21e32585e88087 0x102058c5c715a1 0x1a843d1404188aa) (w 0x2dc08e42a5991e 0x115c08543738166 0xa8c2c386128763 0xee621f85048547)))) (q (q (q (w 0x106020827310d9 0xa0e08f82830249 0x8e2020c0410f81 0x2c4129437b86f6) (w 0x1cc439686690ee2 0xee2058c57f00de 0x158441043b98926 0xf841ed8bf687bf)) (q (w 0xf7e1ef85ea87eb 0x1fe1b4849700fd 0x2462049c21b0125 0xdc210dc76f0e56) (w 0xb7c3e242fb85f6 0x214c3208b4086d3 0xffe63a885286e3 0x2204286854f0a1d))) (q (q (w 0x16641ff89310886 0x177c4918a63094e 0x211c20088530c82 0xb3a1ffc84b06e2) (w 0x21043f444578816 0x11a625384e109e6 0x166444f856b0e75 0x1f240aa846913ba)) (q (w 0x115c22f849f0c52 0x110c42487a71102 0x19042ef84411262 0x214c1b888470802) (w 0x214c63a83ff1096 0xdc642986411016 0xffe42986411015 0x214c1b88c950da5))))) (q (q (q (q (w 0x117c40884e288af 0x19042fd8bc70556 0xaac40687c88557 0x20f442583d10ab2) (w 0x211435b88430f4e 0x214c369894d07fe 0xb5422b884906e2 0x10bc63a42ab9042)) (q (w 0x1b4c155892307ff 0x2082155c85306e2 0x100436988431402 0x17dc550437190a6) (w 0x1b7436a86a5178a 0xdc4498867488af 0x21521b8c5df1086 0x11a61b882ab1346))) (q (q (w 0x211c16080ef0fd1 0x11ae155885508d2 0x1fa423480ef108d 0x166c23589490972) (w 0xaac42a837107a2 0x214a155c83d0a76 0xdc61558849192a 0x214c1b886230da5)) (q (w 0x2aba155c2ab1092 0x20cc5fb4371844a 0x11a622283f712de 0x160c38981d500dd) (w 0x1cac1a0892e88d7 0x14343b4876f1362 0xd3407a84f08683 0x2e42271c6e50e36)))) (q (q (q (w 0x2faa278c57f0a96 0xba287c46f07da 0x11bc19d451f961e 0x2794277452787da) (w 0x15e638d8a068ad7 0x17145f545a38b5e 0x115c49b45c7921e 0x17364d8891f08af)) (q (w 0x2eda10dc21b0659 0x156450b8a7b0b92 0xcfc42586b70afe 0xc7618e8bf68c37) (w 0x18a66058c270671 0x1952049c3bf0125 0x20f232dc05d00b2 0xfdc218453b8a76))) (q (q (w 0x161411c465d886e 0x170c28686d70c1a 0x16402e827d0ca2 0x1c6c48489d9068e) (w 0x241440f871d13aa 0x19860b084f90e32 0x2f441b7865d0945 0x21421c7c38f07ca)) (q (w 0x247c44244a391ca 0xc3a331c59b1362 0x166c49b40238046 0x1ae035802e861f) (w 0x8e20380230811 0x101e25c814909ed 0x172421883270a79 0x114353466987d6)))))))) (q (q (q (q (q (q (w 0x1b761b28c7a8da7 0x1fa2370c2ff14ad 0x12a401146e981d6 0x34c20f402387da) (w 0x1d12376c31707f6 0x1f942bf870b91a6 0x26142dc47118a9e 0xb7c2a5892e8e27)) (q (w 0x20841938d250e5f 0x192c41e83f71392 0x189c15586071682 0x23fc30a47318b36) (w 0x1dec070884b05fa 0x73c234831d0832 0x129c26484cd09fa 0x189c1fb864b0e62))) (q (q (w 0x3865a082ab0c0e 0xbda18ec0d90b9d 0xbde32e8add0166 0x384234c94b10a1) (w 0x262414d82c681c3 0x18b44b4820313a6 0x173e35886c50be2 0x132626484cd17ed)) (q (w 0x210c4d683d1080d 0x10dc4288551086a 0x38421988490f4e 0x2bea070c0ef0fd2) (w 0x25e420c44078c02 0x10d621b866b0867 0x128c30ac3f708be 0x17ec67344a38f4e)))) (q (q (q (w 0x19ac17b8bc88c5b 0x2142362c3f7086e 0x1cc6671802f161e 0x2e6a229c5f108a5) (w 0x16ea3a0c8ff1212 0x166c385c54b0e16 0x212c2bf81a0900f 0x15d20d0c8ff12b2)) (q (w 0x2564181857f138e 0x2aac3e2480b91fe 0x1af437c48119272 0xe8411283d70622) (w 0x1cbc4d28a89008a 0x166c2a582df0a7e 0xc462bf85f10a1a 0x1bd21d0c2731161))) (q (q (w 0xf5e05980290092 0x162614081e50b11 0x56c65741b18362 0xcac258899e8d7b) (w 0x5b424984148deb 0x217414e87d2882b 0x14bc53282f48df3 0xbd40ca806c85eb)) (q (w 0xbd60a387c2832b 0x1cbe06880d700d9 0x209e3d8803f0f65 0x20ce458803f117d) (w 0x77a18cc0d50631 0xfc42ba41df84f2 0x1a4434a8651017e 0x31a328c05900ba))))) (q (q (q (q (w 0x18fa34ac0e901e2 0x20ee2f785c31526 0xe2a083c107027d 0x36c18e41e183c2) (w 0xe2e06e848e863b 0x2452143c3fd050d 0x190429243fd89ba 0x14962b6858c891f)) (q (w 0x37a005c00b00fd 0x15b40ef407f8aa6 0x77e2a7834081bf 0x173a0bec55702f9) (w 0x32442943419726 0x34036456d8f7e 0x42608481050b1b 0x18420e3c1c7160d))) (q (q (w 0x22aa2e7c5f3089a 0xf2c4274841807e 0x72c2d580b4909f 0xac409248518392) (w 0x13b442f44998932 0xce2442c86910ba 0x140c593843107ba 0x14ba469c5d306ca)) (q (w 0x634190852f979a 0x9ac0ce8a2e91cb 0x1512481c23b19fe 0xd220fec1fd0406) (w 0x33121bdc34b06f6 0x32428a45458c8a 0x1c2401a800712b2 0xfb446f8c2f0aa6)))) (q (q (q (w 0x1efc01ac8b31146 0x2ab4460883919ea 0x43c13688528a2b 0x3ac072871710a7) (w 0x24b441c807115d2 0x145432288eb09ce 0x230441c80351182 0x20e451287bf1146)) (q (w 0x139c429892c806b 0xbdc27e84328a2b 0x28941fb8515072a 0x10ec2f58561153a) (w 0x2f21cac839006a 0x15d450b812b089e 0xde433e868d12b2 0x51c16087830ef6))) (q (q (w 0x1ffc49c8c99002e 0x3bc25384cd018e 0x2aec4e480e901e2 0x237c1938329065e) (w 0xb6c475843b111a 0x19f42bb81dc817b 0x16041e380590ca2 0x24640dd8a3f0692)) (q (w 0x1cec4ac88ff1426 0xd26286892f0e6a 0xde605d896d0ad9 0x1ffc1a1814701ed) (w 0x160c35380ef16c2 0x1d2458887bb1232 0x1a044d8891f0e5a 0x15d438286fb0e02)))))) (q (q (q (q (q (w 0xfac07880c706f2 0x2a7449680bd01d2 0x2cc41a4832f09ce 0x23ac2cd83951166) (w 0x15242b088d705b6 0x10ec46f888d0bd6 0x20e401a8a251146 0x120c53640358f7e)) (q (w 0x13b447340bd87f2 0xbe21a1c035018f 0x268c45142f9862a 0xd262a988a2862b) (w 0x278a1bcc3d30f7d 0x129c3a3885106ca 0xcec3ff8c3d02e6 0x1efc3f084bd08e2))) (q (q (w 0x2bfc51781e50572 0xfb4325865f0ba2 0xd241a188cd10d6 0x62c0dc81b50412) (w 0x31c155854b11ae 0x20e41bc80070a92 0x179c063417391be 0x20e41bc80070a92)) (q (w 0x2cc22442b991be 0x5cc034806506ba 0xd242a588d70572 0xde415588df000e) (w 0x3e2063c0c71072 0x103c20483ef07e2 0xa340bc8b2c82e7 0xae62bf825d04be)))) (q (q (q (w 0x335219dc5ef18d1 0x242447f858b03b2 0xf540a684f88687 0xd266198c28829b) (w 0xce65fb83391575 0xc321aec1ab1125 0x5845bb430d8d46 0x11bc251884486f3)) (q (w 0x22041b4884a872b 0xaac4c385eb0ac2 0xf4e2208821107a 0x11041e98c2510a9) (w 0x210c4bd884a87a7 0x208400385530a96 0xf4e42683d3108a 0x211a219c2150071))) (q (q (w 0xce2224c3d3153a 0xfd41f083db050e 0x211c21d83de850f 0x287425b433987a6) (w 0xf7e42585f10c36 0x13440b582870a09 0x23d426284c082d7 0x247c5088975015e)) (q (w 0x28fc37286e31212 0xf0c1fa8abb064e 0x15fc2f8883f109a 0x117c0b587e90582) (w 0x212c170878b07be 0x21143d388430672 0xf4c423843b01c2 0x191442a883d0556))))) (w 0xaf8892 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6235476935654773530689),(1,31435650392701960785756168),(2,3579091739247999860809),(3,6235476935654773530676),(5,68009641239055924328562821),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,7047471485557815869588),(15,6653432566578965862614287772098630),(17,462801633311901609893676656335716558143560),(19,7674638256168252850309),(22,7674732831760427630725),(23,168),(24,102762421323924269040902169),(25,564563529583925776382690467982),(26,138555177050236),(28,104465551442088),(31,16979255381),(32,139649050722388),(33,7637744768020833730696),(38,12544240884268099248148),(39,113263121064079),(41,13355860100),(43,66527433515093),(45,115465993148859566548385839),(53,13490069641),(54,9798992004),(55,195720318328868),(56,69825297309769),(62,38388006850641155940950047),(63,1612358492164382793),(64,4058752123909970599953),(67,1144052860529148120),(73,131402243891334),(74,1531305793096966229),(75,1148557009912299708),(76,954879129949479044),(77,12752167047),(78,2576170584952838601561957374214188),(80,1535796199188824124),(81,1720444882482896927),(87,9187491973535903416372),(88,4612140914978658222100),(90,1148555359906676908),(94,1031448024424554697),(95,14942245541958624911366),(96,9445872497403442348204),(99,138546787311701),(111,32945590051500394952376348),(112,968391029953650740),(113,963886879094309013),(124,262470492295739760873408970758),(129,140204444491977),(131,67102393593621030745907342),(132,7600977380114030616710),(135,117110136447109),(136,9187505485976468881481),(139,572025878931275824),(141,139102516093015),(144,33249445004549917436936224),(145,9445854485206171025577),(151,9408654724793481027741),(152,107598235323386772274618404),(153,68007944125088694094856325),(155,4612122909927339950112),(166,1585320401322631185),(168,123155973701728),(181,4564086919728838672669649887436852),(184,13577299093589848498221),(185,841831266642862133021270769670),(186,4686036001854950195238),(187,116010624778388),(190,933445177628180504013431128093),(191,1315079681447600132),(192,1315106069726666756),(199,99517413433477),(200,38387896215219308503482400),(201,8707908163811694452869),(202,70126147164364877029589126),(203,876630),(205,161631296610310),(208,8458329365833593071796485691441172),(209,1842030526073356337),(210,30528955996470739517055005),(211,68010194893606652984156305),(213,4095582550115855319084),(214,572025877991956511),(215,454914145738465353),(216,7047507509406495703176),(221,99135754586070623149301765),(222,572012684321996838),(223,1432213955031851038),(224,70126147164364328548991125),(225,14020088513049668362285),(226,1769972931565568044),(227,138551150108828),(230,4686022487208448221209),(231,210015244755038),(232,12483674284),(236,13134550210374361653293),(238,881501563393400308432514744324),(239,14056914439506095644745),(240,1207024624592855044),(241,1612358493842243654),(244,9335083936124767641736),(245,138546787590169),(247,66497893727275173822021780),(249,623991905946860888497117528197),(254,1612345845901418543),(258,33249297399070480161701920),(259,130870278536229392593764366),(262,309521885785499995704404811836),(265,51081027043373105881358401),(266,16040476847),(268,227057674731607),(269,37782916828106975731163209),(280,940942028867007175288410570820),(281,4685909879624235917343),(283,33249297417084879141224521),(284,11953940565911115702276),(288,8560145027050306150536),(289,37782769240632041025355844),(291,702630267588354072),(293,2576140874392338483305826174320684),(295,188022797295623),(296,8458074322377402419127344983253045),(300,309516445619338758067348619332),(306,12986944727638753157151),(307,1139529467276009619),(312,900789750972735552),(318,1022569908136987779176476123145),(319,126941712344346214680379418),(321,623988277361513036796581281932),(324,188024743452742),(330,3394592769464752218180),(337,1711436584051908637),(338,59485163851542933703761483447545643014),(340,139100905971886),(341,136901278269492),(346,68010268698602296885616785),(348,6678523076788779524188),(353,8560320698774204096645),(356,8276094660117651743199879682588703),(357,130307430523052),(358,12819202207),(359,17114325164),(360,140200551743647),(364,1148555357825917087),(365,140204444491991),(367,1616862093603807297),(368,37782658488106155902181393),(370,1585388571379441696),(373,792726454156722311),(377,109959686258755),(378,5829873724570430832665),(379,9187478466036428349572),(380,70126147069782688925884552),(381,309517654655852345189689081929),(390,2150158272584468679683760567369732),(391,886463600268572292070825902152),(392,2576175535202502632427213663305793),(393,7969952819276588228756),(394,9298059802902398771287),(396,959366236432547864),(398,959353042293014580),(401,210021687222394),(402,1026932878649892996),(406,940872212773717115899065573449),(410,1612344197774909478),(412,1121522216397602868),(413,1153061707238858875),(414,117661570228358),(416,63473212974262819592171896764212158494),(417,126035202730826948493983789),(418,71335183677956947709296777),(420,66526292623433),(423,66498779337646440900370566),(427,117655865049153),(428,32946955232168386186657838),(430,59485062424637216827121102032084615212),(431,1044958823038181577),(432,70125999545371894375547016),(433,15053020595190753755202),(435,262468981064678267941638692868),(436,572025878931357761),(437,37782953658532082238308398),(438,37782326446705681499455508),(440,4685864848026344038417),(441,846764701413171340),(442,267426484283635819374929559620),(443,6235476926308790378561),(444,106390084249001693230407705),(445,6653432566578965862610439078215684),(448,140204444549345),(449,12101532537847171063878),(450,13577299091389214728261),(453,1044961021927006341),(455,623997043697243934864904429768),(458,7932910668354020941876),(461,1612420065016864841),(462,9335083938325132976273),(464,1117009261458104345),(465,13909417055807135875151),(466,12987070831176158806045),(467,12544348973408069525524),(469,1657384043480211527),(472,995397782834733202),(473,981899631423717575),(474,1153061706366836926),(476,68010268667072701447536797),(478,17181909221),(489,1121520014353686580),(491,116558232887380),(495,564555064262052058925749575732),(500,140204444491989),(510,9445881502405955821775),(511,1148557009912324311),(514,1585320401322582033),(515,1153061707239350478),(517,1153061709319733421),(518,2535568626940742411793932019531796),(520,9224389969681868800149),(521,1720444884831969359),(522,9445746392766927315089),(530,231458271494245),(534,8449599694789079015572),(537,131404391661736),(538,1121517267924459730),(548,1153058408905474100),(552,1531276106215890964),(553,38388006895683748143300637),(554,17046683701),(555,34897343597547565584627031444828849370168161796162),(556,1013431426018943123),(557,1004404982089474194),(558,1148538315798208669),(562,1010265461440143036156815343645),(564,16644472884),(565,13578406989544683249709),(572,85765463965721),(575,53199193144132843315757192),(576,2515281262251981731506388558430236),(582,4612140935322375200841),(583,140204713124021),(584,874017103422742146188581216265),(586,1860056472072413257),(588,76472859940697968619978892),(592,1603336998251765833),(594,4686022485559650959430),(598,12986944727639021322271),(603,1711437685778587740),(606,85768417058849),(611,2555846082366163931527589801771038),(612,8302039254097393516596),(617,1031423832416821381),(618,37782658542149351095140381),(621,1860056472072470566),(623,8228216247351033626654),(625,8437739915967185783375001517850649),(626,968354193227153473),(630,8120885333),(632,195721459179588),(634,14130642861308592652320),(637,1612345847981989967),(639,138553766912067),(644,66498779238544706290983045),(647,37782510954693660795731988),(649,17281951861533844799669552662561685529),(651,1612358492365709385),(654,136347495440437),(655,16711852233),(656,4686022487209388146720),(657,37782510954696409709248544),(658,37480722248663321169739820),(659,4612122915425703157785),(660,139102516584605),(661,9335083949870810767524),(663,70126147137343280272146580),(668,9408699764637844086932),(669,98962556485665),(674,1148554809748234455),(678,125352446599232),(682,109959283810328),(685,206716307021897),(686,4464548962835221446687),(687,752170965148672060),(692,116553870123033),(693,37783433305411993916276796),(696,900805693085909013),(697,1139528361589768256),(698,12544240880419607224340),(699,102762421292397422382063641),(700,1873550777474687008),(701,124831036756731552491823174),(708,12819341489),(710,981897982155833478),(711,123151745196057),(712,1139534415078031384),(714,13134644787616005259300),(715,138554371571884),(721,37782658542159798133661728),(722,38387490355314592152240172),(725,16040706222),(727,15385147562959034818633),(728,445696196653691592624480722996),(739,309517654397566402960363356180),(742,4605276765218004650448295980090105824186794050),(743,1711436584253612092),(754,1153058409375604949),(766,314470019275885660304069632048),(767,66498779238544706425299091),(770,9224389970231692001458),(778,136903627808861),(780,13422633024),(785,139104932864213),(786,7221171720671603320452872726536260),(788,77077212341208417008468168),(790,1153061709319749852),(791,16643432473),(792,14021056788617746817097),(794,117658348593286),(809,4686035992510108016671),(810,1787965337157812228),(811,8264843959344669401113),(812,1751958533056086060),(813,14647043593583743614985),(814,1121518367436087494),(816,1393938148491558702749381298190806061496672281),(817,1860056472072273982),(818,1585320400853245984),(819,1535796199658586172),(820,108207052182773762571960403),(821,990910679573217413),(822,3318025),(825,15089778950056423038980),(826,1121515067961409588),(827,3350799),(830,32039670540121858879045636),(831,257515709381291294091886362632),(832,3547417),(833,1130524467044843668),(834,3350811),(835,8265136760400524206236),(836,9059942424),(837,3547421),(838,3547423),(839,3350817),(841,3252517),(842,1761412),(843,3350821),(845,3252519),(846,116556353404993),(848,3350823),(849,14352044320389790793794),(850,14499618272979467206722),(852,1819512527466643500),(853,1842030525603495980),(854,711647910324084761),(856,14942340130748496445506),(858,1026930674592751688),(859,8412616116498780954676),(860,125906229502109),(861,3252537),(862,4612235510914549817373),(863,126035128849273411945013284),(865,13134563722822712729673),(866,1121518367771648213),(867,3350847),(868,210015244755006),(871,495455339417042980),(873,3911029531088892821543),(874,3252551),(876,11990861078954968186946),(877,3318087),(878,1144037465621373086),(879,197370861011038),(880,12544222866021097775177),(883,138546787131445),(884,98965106622494),(885,61146719128684588706391375862647095342),(886,8449599694788474675347),(887,1026900988382969956),(888,14610298737421724516418),(889,900800198816596040),(890,1724948482781536329),(891,80273342496832),(892,954848891298807869),(894,99135754459968184181366789),(895,3449173),(897,38388007008281438160666684),(899,32644834507277564553896009),(901,495455339417206832),(903,3514711),(904,4612140922126490673169),(905,1616852746614145104),(906,13134550210374361784388),(912,3514721),(913,38388006850642804537008153),(916,126034501659974905484714052),(917,3449189),(918,3481957),(919,99516339626118),(920,959377233628635188),(921,69824827432991),(923,3449191),(924,3481959),(926,61147003097275227364555517762478899266),(927,13577299091390624178253),(928,126035128867289459990233148),(932,3481969),(933,9298019300196190748820),(934,9408979025202632827037),(935,14161526950),(936,1860053722890649650),(937,963850593599782998),(938,80273342496792),(941,4612231011163079073852),(942,423388948346871828),(946,15089819494548301324294),(947,810728206269186100),(949,1148555359906676895),(950,657604719426961424),(955,3579078225700204052500),(956,454911396825079844),(964,12986944727638283100185),(967,66526762426441),(972,9150485859658302169097),(977,15053034108739421585474),(978,12544222866020157857817),(982,1117012568181407864),(989,1720444884026400827),(994,196821105025094),(995,139646432976949),(999,4612140935321771122758),(1006,1031441424804364421),(1010,13577366643733887983633),(1011,8449581680390569533588),(1014,711649014467035166),(1021,1711436585125765173),(1025,1148555905836744852),(1026,1878069770868924493),(1027,572016533082505264),(1028,563016480653484105),(1029,126035128849273411139608596),(1030,3579051200253008257049),(1031,38386973864499874327928857),(1032,4685927909966335189023),(1033,8412688192242479177875),(1034,1117003217701371920),(1035,9150490364358582894712),(1036,1153060607123431581),(1037,3984965147614998175761),(1038,8858615832),(1039,188022327418899),(1041,1657434621216620641),(1042,9445881514501254660255),(1043,139102583947288),(1045,2150170653798176453410861072367660),(1046,123151745294389),(1048,1657385142991847469),(1049,1139547059529613432),(1050,14905446628855839596588),(1053,108208269694890482143658054),(1056,1139536064278200407),(1063,12986944723789791436832),(1068,7010564444274947711049),(1075,13909408048608015351885),(1080,9187509969790390550692),(1082,1031423831812767891),(1084,37782658542159797328248864),(1086,229259248238693),(1088,900818887359651892),(1089,14905541226988472623148),(1090,136353804877888),(1091,4686036011203483730014),(1093,1116972980930379896),(1095,9371972920119111884869),(1097,13208364209916231737417),(1103,1612349146516873289),(1111,1612356293946572838),(1118,1153058408100339881),(1124,1612345847780466735),(1129,633901168511330271976415224013),(1134,140204712927391),(1136,14020088513048594620445),(1138,70126147137343278460076165),(1142,1540282755446358089),(1143,1540284404713799759),(1144,2892057),(1145,846776247090651269),(1146,1720444885033271358),(1147,59485102989456423724620065657267273772),(1148,13577299093589848498223),(1149,137454121795765),(1150,8596943904965632106561),(1151,3416421),(1152,33249445004552116728627268),(1153,1031428780420571293),(1154,3383639),(1155,13577290084191100739601),(1156,3416445),(1157,3121505),(1158,29319919527918515213860884),(1159,37783433354953239219109920),(1160,37783433323428041827393568),(1161,210015244730430),(1163,544759509646406076895413289100),(1164,13134568226422340100169),(1165,98966516703364),(1166,1531274456680013844),(1167,3383679),(1168,3137917),(1170,3121521),(1171,37783433363966486458892368),(1172,1148557009912430812),(1173,126037010709938642843697253),(1175,1612349146718314566),(1176,8006697641899207491636),(1177,977347095474798616),(1178,977347096280104984),(1179,886463599641382993564701147208),(1180,1720444882952658975),(1181,38386863053418398358962193),(1182,309515538592784015738666352672),(1183,1157565308677881920),(1185,8117288054694178029629),(1186,7674566190327676338225),(1187,38387896273767753061204000),(1188,38387453493361538668937248),(1192,572023680109625431),(1193,15638241481),(1194,96768164659336),(1195,140754200232137),(1196,3416405),(1197,626455393059973521956687487112),(1198,128101158518848),(1199,128099816112192),(1200,1873550777474744352),(1201,9482747919471479267353),(1202,29319919527919614859722784),(1203,1589840494832894014),(1204,1720444885033402462),(1206,99517144924293),(1208,1720444885033402430),(1209,13490004103),(1210,1711436585125814331),(1211,1477228511902638148),(1213,136904567431369),(1214,1013428127954018461),(1215,38388006841633956350369812),(1216,210015244501054),(1217,1724939137671037008),(1218,3023207),(1219,136903694819497),(1220,262470492037476332793191841836),(1221,1153040265285402696),(1222,103366241001619),(1223,117110606307475),(1224,1711436584656273491),(1227,963836847690784832),(1228,12617949332),(1229,105015844151461),(1230,2924885),(1232,125352446599192),(1233,69825498636361),(1235,29319845709414273399390228),(1236,3514709),(1237,140204713124072),(1239,37782510954693659789369373),(1240,3383655),(1241,7464194160627692442395349006893100),(1242,572025878931292208),(1243,116553870221365),(1244,161631296610313),(1245,37783396443444093938540564),(1246,1711436585126076507),(1247,2535568626940742411793932958859284),(1248,1711436584656273468),(1249,14020097521897922011165),(1250,6235476934005506089025),(1254,86867928686625),(1255,3449175),(1257,1720444882952626235),(1258,3449161),(1259,257520848090832965900827885576),(1260,257520848017045989606123896840),(1261,257520848090832965900962103304),(1262,1148557009912447198),(1263,14020088513048997437500),(1264,9298203974172413624516),(1265,9298226493818341236872),(1267,37783433305410893599178784),(1268,9445881505701738938527),(1269,940942028867007175288410308644),(1270,12148048020),(1274,136904768676041),(1275,1724931989905834064),(1276,139100368904339),(1277,139100368904325),(1278,29319661241973535297241117),(1279,1711437685778513980),(1281,37782916796576829731733536),(1282,1026930671908069440),(1283,1585320401322975264),(1284,37783433305411993916112928),(1285,1153058409375523029),(1286,140204578291884),(1287,136904567349449),(1288,1711436586065338413),(1289,3514697),(1291,12544240884268099321929),(1294,3121493),(1295,114860497212360430753120276),(1296,1153061709319880876),(1297,12617949348),(1298,136904298799273),(1299,109955995050009),(1301,37783433354950489835978772),(1303,103915996954781),(1305,1711436584052219964),(1307,32644834489262066062721056),(1308,13023869734385554604100),(1309,257520848017045989606124191776),(1310,30528956027997586176131104),(1313,29319845709410425108693012),(1314,119688268305299409180672066),(1316,103366241173637),(1317,99517749108884),(1318,3481929),(1321,85768416796697),(1322,27808430166941764950327304),(1324,36573843403010710727557149),(1326,391859901523591188),(1327,414379000178745364),(1328,1126004373065261210),(1332,62870636653085369849487502),(1335,137454121820307),(1337,136904768676053),(1338,1153061707239014572),(1340,554659404659050867546205044872),(1341,1711436586065633372),(1342,1711436586065240109),(1344,11806208975238779371537),(1346,841876607301413200737071677508),(1347,572025878931292220),(1348,4686036004056255414320),(1351,4612235505416387600413),(1354,1860047126223577158),(1355,12544348967910376710164),(1356,12544348967910376710169),(1357,9150179605537792712791),(1359,12101532526851584565256),(1360,210015244730462),(1361,12544348966810663755796),(1362,2150128559605231334346751075393563),(1363,130307430326444),(1366,140754200305877),(1370,3121509),(1371,959376134184804486),(1372,12617949317),(1374,136353871331448),(1375,9298059818841827450941),(1380,38388006841633956014825492),(1381,1144031963700273247),(1383,188023132897367),(1384,1711436586065633340),(1387,1612345846773891110),(1388,262470492037476332792386478086),(1389,4058770142157039075366),(1395,703177750965524787600768081940),(1397,1026937271394050132),(1402,4686036011203080994878),(1403,103366240837765),(1404,103366240018453),(1405,1153061709118423246),(1407,124807187701924),(1409,1873557925105778726),(1410,14020088513048594579485),(1412,1031423832416747653),(1413,1153061709118161007),(1414,1153061709319479477),(1416,1612349146718314534),(1418,27918278760),(1422,11946737727),(1424,572004986935386150),(1425,4686035992509906690079),(1428,116558702747783),(1429,12752142471),(1431,12986944727637813633049),(1432,9298185943824139460677),(1434,6493974569610130817105),(1436,815207063730430025),(1438,1032498818955718821412696924228),(1440,140754200223957),(1442,15053020599039849799746),(1443,64079746868077093224218708),(1447,38388006895683750760792096),(1448,4685909893919564873760),(1449,136353871233054),(1450,12987079838376621506589),(1454,725166955476254736),(1455,8117540287063797440669),(1456,1657381842846081063),(1457,7969952816526467080339),(1459,104465551401095),(1461,202317321011280),(1464,14428930078),(1466,25233924197),(1469,1711437685778587708),(1470,208915598762076),(1471,1711436584052031547),(1472,1720444884831576111),(1474,1153061709319749791),(1476,1711436584052072507),(1477,1004420922859847710),(1478,1612345847981678639),(1479,9445881522747389509662),(1482,1603338648727093284),(1488,1612358493708001318),(1489,76170185763930494244798588),(1492,1720444884026376251),(1496,1148548762098712766),(1497,1139540462862303419),(1500,959366238379032733),(1501,1873554626168012838),(1502,1013429776952729733),(1503,8449581680389965119635),(1504,38388006895682649101434911),(1505,122408425186410819356295234),(1506,119688342092277903713206338),(1508,1121517267924459668),(1510,1022438075987951764),(1511,13577366645385034596400),(1513,12987070831177568526368),(1515,138000857333908),(1516,126035128849273411945013316),(1517,959366236432547868),(1523,1868003),(1524,1711471770639106140),(1525,29319919527918515347783700),(1528,13577299091388744867857),(1529,1153061709319749838),(1532,53198639737299335484866695),(1533,12544348966810663755801),(1534,107599010100150317097787465),(1536,136904567357609),(1537,1612345847780614223),(1539,900773258096992323),(1540,208915598762037),(1542,12544240884268098854917),(1545,4464580493531580956704),(1546,14020088513050138124341),(1548,1585320401457348681),(1549,138554371571901),(1550,4686036004056255397968),(1551,139104932864216),(1554,140204444491992),(1559,188022327492681),(1562,977398225181523992),(1563,32519615815150316170870776291770212797987491790892),(1565,2695489),(1567,188024743510103),(1568,309516445619338755318233964597),(1569,436896997509955615),(1571,436900846740512800),(1572,140754200223945),(1575,196819158687817),(1576,1720444883153985567),(1577,2400525),(1578,33249297399069380650074144),(1579,250093207781356229803358027796),(1581,4464580493531446640672),(1586,1121515609998917656),(1590,52896666541324006669254792),(1591,1153061709118423212),(1592,9445746363622755115089),(1593,1144052860529213664),(1594,140204713124056),(1595,126035018141776923609833493),(1600,125906229469332),(1604,963880277930328145),(1605,38388006945224996063715360),(1608,117110136406173),(1609,38388006954232195318456352),(1610,139104932864215),(1613,136350113235064),(1614,792726454291046533),(1615,1958031),(1619,13577299091390355546160),(1626,119687567288493311217205314),(1628,454911396623753254),(1629,140754200338601),(1635,15385134050510213890067),(1639,1711436585126027349),(1640,1153061709118447775),(1641,59243416400319521383055493),(1643,391859901724917780),(1644,572010484829069344),(1645,14020088505352482988085),(1654,991285),(1658,1153058408905646249),(1660,88558428450222707931988034),(1661,1013398437381013534),(1663,125906699329705),(1664,1031429330176303261),(1668,815233455163146264),(1669,1932095923027591238),(1671,1657384043479957551),(1676,1116978477548609557),(1679,1148554809546907817),(1682,9187451425194257449012),(1687,1008892084881104917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720985 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68456880bb1285 0x210c42585591212 0x6843bd89808343 0x141425384c900f6) (w 0x5b43f482c1015e 0x117c23d87c902d6 0x212c170878b07be 0x1e9c41e88430672)) (q (w 0x211415585f10876 0x1124322885501c2 0x261a057c3d3108e 0xf4c42388210876) (w 0x12e40c840af815e 0x14ec424416b829e 0xe541554191815e 0x5aa0d0c0af1092))) (q (q (w 0x3bc3f4816b8582 0xaaa143c8550be2 0x64405788490b46 0x210c0d08c011096) (w 0x21e41738a3685c3 0x15241e8857f0673 0x210c170884514e6 0x2124600884b130e)) (q (w 0x68441e82ab015e 0x2d9a0c8c8210322 0x1fa42ed831d05ae 0x12cc20c84210f92) (w 0x1984289845f08ea 0x1524286884507a2 0x2204325884b0d6e 0x210c2f48c010bd6)))) (q (q (q (w 0x20fc17e88210cea 0x64442382ab0c0e 0x20f4057884902c2 0x22042a4824285c3) (w 0xaac60085eb1096 0xcfc1708191108e 0x2084057884907a2 0x1c744ea89768487)) (q (w 0x1c398884485c3 0x210c41e884d0a96 0x64442388210486 0x13520c8c8211a4a) (w 0x1e9a121c15b053a 0x1c6c42741918322 0x6842d18844872b 0x5840c882ab086e))) (q (q (w 0xf4e41e80af1092 0x1fa420080ef088d 0x17c40c8846f02d6 0x20f405788490556) (w 0xe56402839487bf 0x1bd447a82bb10b1 0x211407088470962 0xaac057884907be)) (q (w 0x28ea070c84b1086 0x25921efc3c50652 0x32e21f9c4a907e6 0xc740cc841f07d6) (w 0xbf416b80eb04d6 0xdd43e487e908be 0x15fc1218c430cc2 0x2204223840107a2))))) (q (q (q (q (w 0x5840c8883f0846 0x20f405788490f4e 0x210c2a7850d0556 0xf4c42343f590aa) (w 0x212c3d380e107ea 0xf4c3d340e19086 0xaaa1e9c8431096 0x1434057884904b2)) (q (w 0x2204421884b0a9e 0xce21fac3d3108e 0xf442a7883d02c2 0xaac2bf80af1092) (w 0x144c25986e88673 0x2bc4248161107e 0x117c20f831d107a 0xf4412187c90672))) (q (q (w 0x211c22383f505fa 0x153c07085db07a6 0x644155884b0a1a 0x2bc42487a71086) (w 0x23943b340e1907a 0x11d43e480e5063a 0x19842b080eb08be 0x20f4155883f1042)) (q (w 0x2bc42483d10802 0x310c3f442438aa6 0x2bc42481610486 0x220422387a7107a) (w 0x2bc42181910846 0xa1c424424381c2 0x211c0d0883d015e 0x1392143c2ab0486)))) (q (q (q (w 0x14cc078818d01d2 0x18fa18ec56113c6 0x9040ce85ab141a 0x14ca120c2cf085e) (w 0xd9412081870b26 0x1e2c1a382fd063a 0x1c7402a805f13aa 0xf442a98a0713b2)) (q (w 0xaac3038561050e 0x1e9c0b088430322 0x38441e80af1092 0x208412188470342) (w 0x1aa42cf8c5481c3 0x17cc4f38a1105ce 0x2e243b280bf06c6 0x256448481730c62))) (q (q (w 0xf442a98a070e36 0x2114070832f0652 0x90c42384370342 0x20fc42687a702c2) (w 0x20f415580af1092 0x20f2070c8430322 0x2bc42482ab0b62 0x211c2ef833f1262)) (q (w 0x61e0c880e1087a 0x10242de80bf1069 0x1c7c14d89590e92 0x16143328a030e36) (w 0x2fe0b0846f079e 0xa6c16e82071311 0x16cc2db80850c26 0x1c6c3b98379080a)))))) (q (q (q (q (q (w 0x19dc38289591352 0x11bc05f83630046 0x8a042c4a907da 0x279c3b783cf0dfe) (w 0x2142fa82911712 0x149c0b0846f0a96 0xcc429b8535030e 0x2084003883f0666)) (q (w 0x10f442387a7109a 0x644070833f1262 0x177c41e80af1092 0x199401140858556) (w 0x1c2448289590e32 0x25942a58429095e 0x5841f6846f010a 0x20f43d38821000e))) (q (q (w 0x24c405788490556 0x10f442385df067e 0x8e426819101c2 0x1e22042c4c3159d) (w 0x8c23440af88ea 0x13bc1bf860c8047 0xfec21640bf88e6 0x61e10089b881c3)) (q (w 0xee20c8c1d70a49 0x101a0d0c4d702d2 0xeec02741d786de 0x20e1c98082809f) (w 0x22ca103c0d51745 0x46c420424188e2 0xa1614281d08487 0x1d407280eb0ddd)))) (q (q (q (w 0xaae1368022850f 0x8a0f1c1e31541 0x31c459431d9006 0x13640eb43339182) (w 0xdfe23784088673 0x34e06c80d300d9 0x143a1dcc5f10e05 0x8d466343bb8962)) (q (w 0xfd6074806c87a7 0xcde19b84cd0781 0xf063ea84ed0fa5 0x1e82203c7fb1311) (w 0x3a43aa442d81de 0x11d43e9444981e2 0x15c454446988de 0x90c45c4483916e))) (q (q (w 0x71436082c68487 0xb1e600802e838b 0xf920c6c18d005d 0x3241d344a3876e) (w 0x131601a88cc8983 0x1eca264c03f116d 0x194c3fb44cd84da 0x2252268c8b911b2)) (q (w 0x17fc03641118222 0x287419644d58a12 0x15fc2ac82fa865b 0x129c1f5843085f7) (w 0x1f3c24682fb064e 0xe4c251448d88de 0x17cc254890e8727 0xa6e14d86aa8947))))) (q (q (q (q (w 0x15fc23d832d0061 0x1f4c01f87d48063 0x139624f8bc8865b 0x15fc47f890913d5) (w 0xec61d8811c89df 0x32088c111114d 0x2d1a006c497090e 0x31a27ec7d301ae)) (q (w 0x8c21d3c03f074e 0x8c62bf88ff1212 0x14161fb84370831 0x142623185f30ad5) (w 0x942203ca7d080d 0x15fc118880b0806 0x132445442318ab2 0x15fc181874084a3))) (q (q (w 0x7660ec8c368807 0x1cac28c85c905f5 0x97401144c98ede 0x144e2f8816a84bb) (w 0x28aa28ac6410c59 0x1c8a28cc47b018a 0xa743ea4535853a 0x442c6453790be)) (q (w 0x125c22c84870023 0x46009801088b3 0x4e2bf84c9096d 0x1b941e383ab068d) (w 0x1d41f343ab8e8a 0x4260048109023e 0x217a1f3c5a11291 0x2be224bc85d007e)))) (q (q (q (w 0x100c4058595051a 0x100e2ac830311fe 0x1326430843b10bd 0x4e18185590025) (w 0x228a018c5590061 0x225a29dc333087a 0x229a2b5c443086e 0x15ae2b58895087a)) (q (w 0x228a2b6c96709e5 0x217a29dc53b0886 0x128433e458d84da 0x122424d80108943) (w 0xf761ee80108913 0x226c44b89c510b5 0x225444e8cbb0a8a 0x191467a86450bca))) (q (q (w 0x225c00088948937 0x152432282db155a 0x151624d8565113a 0x216a2c9c5df1315) (w 0x126e24d85650a8a 0x15160e7892116f5 0x16ec2e0837d0355 0xaac680890286fb)) (q (w 0x152c3f787d11136 0x22740008b230a6a 0x216c452889507da 0x167e44a803f006a) (w 0x10ec2208935112e 0x168624d84e70bbe 0x220a2cfc49b0b3d 0x1bc2dd86db03aa))))))) (q (q (q (q (q (q (w 0x1cac3a489370d92 0x1dbc3b88c03123e 0x143425b89270ed2 0x152c2bf859b05be) (w 0x1b5452241d58be2 0x11dc18883a9126e 0xda42cd854b03aa 0x191c42d803505be)) (q (w 0x143444e886f09ce 0x168424d88a50b26 0x7563d788950b3e 0x75444d85a11801) (w 0x1dec10f892a83ab 0xaec36489b50092 0x1ad4379809b033e 0x2d8c600810f1136))) (q (q (w 0xd42d0849b114a 0x216c15581d50c46 0xaae51281d58f5e 0xb7e286854b1881) (w 0x39e07380ed0ded 0x1732188c14916e1 0x29ec4938769079e 0x14342cd857f0a96)) (q (w 0x12e45b8449b8be2 0x13a438984568b27 0x73c209849b08e6 0x15fc2f8854b0a1a) (w 0x115e07787f68827 0x31a209c59b0825 0x64a24dc03f152e 0x132c0eb419383ce)))) (q (q (q (w 0x13a64fb81ce8997 0x7e2bf8585003d 0x104e2098921096d 0x5ca107c20f004d) (w 0x251a0b9c5c9189e 0x2924011459f8b8a 0xf4e2fa83d28b47 0x8a2d8c97d0045)) (q (w 0xae401140db81b6 0xfce23183f28573 0x16de1e785851405 0xdbe1b784d90c51) (w 0x8a2dec3d11471 0x118c504423f847e 0x162405245cd8be6 0x256437045e5827e))) (q (q (w 0x183655c80228bff 0x186e3828775143d 0x452314c563106d 0x18b623d861b0d16) (w 0x8a156c2ad0045 0x96c01141838306 0x97e12f802284b7 0x8a0c7c18f0045)) (q (w 0x98c011426184c2 0x1946479802284c7 0x8a06bc0d70045 0x35401140d181a2) (w 0x37606e802281ab 0x8a0c4c1890045 0x954011423b8476 0x95e12b802284ab))))) (q (q (q (q (w 0x8a11ec23d0045 0x62c01142a7854e 0xade12282b68317 0x8a158c2b10045) (w 0x288c01142af855e 0x197e4fd80228ca7 0x8a330ca2f0045 0x2bdc011467593da)) (q (w 0x1a9e54280228cef 0x8a355ca4b0045 0xaa401146b78e96 0x1b0658680228553) (w 0x8a36acb090045 0x25b401146e195fe 0x1bbe59e80228dd3 0x8a379c8750045))) (q (q (w 0x204c01146f59332 0x1c165dc80228e07 0x8a389cbdb0045 0x1ae4011409b8136) (w 0x1c5e59c80228d73 0x8a269c4d30045 0x324401147319902 0xd3e1a780228e83)) (q (w 0x8a3a3c8190045 0x43c011474b956e 0x1d966848022821f 0x8a3b3c95b0045) (w 0x64011412f825e 0x1e2667f80228033 0x8a29cc5390045 0x14a4011478b931a)))) (q (q (q (w 0x1e9e4fc80228a53 0x8a161c2c30045 0x7a401140c18182 0xe2e1c5802283d3) (w 0x246a247c48f0045 0x91414147c9848a 0xa0e47d8022848b 0x8a3e7c98f0045)) (q (w 0xc640114195832a 0x1cbe39780228633 0x8a3eec7dd0045 0x2f5c01144998932) (w 0x5de0bb80228fd3 0x8a103c2070045 0x100c01144fd89fa 0x8e5af80228807))) (q (q (w 0x1d4a187c50d061d 0x423a9c0eb01ca 0x75a245c48b093a 0x1fc2085c10b08b6) (w 0x1fca0ebc11b007e 0xba22dc7f1007e 0x202e19f88038556 0x1b21ecc3d907b9)) (q (w 0x9ac32880b700a2 0x16aa028c5390476 0xa4414d43dd842a 0x16de23985b68537) (w 0x1b2317c62f0f79 0xfc06348138166 0x20661508b04818f 0x4921e0c3c10fbd)))))) (q (q (q (q (q (w 0x62c29943b18762 0x2ea404e48218ac6 0xf1c1e6891f1226 0x240439382210446) (w 0x14341818919100e 0x86a04ec59b0a9e 0x11bc10dc5530afe 0xf7c19784a0906b)) (q (w 0x12861818a3d142e 0x104a41cc72d1729 0x194a41ec46f106a 0x322462d483f8552) (w 0x15de33e85769083 0xba421c4b916a5 0x1cc401748458316 0x21263c4802e908f))) (q (q (w 0x19d2425c0d504bd 0x18e2426c0f70176 0xe743244639859e 0x10540d381a10022) (w 0x10fc05e849307b2 0x232c3ef879b0ffa 0x5840a9815d028e 0x2f60a087bd10d2)) (q (w 0x9720d0c0b3177d 0x20dc18b88211836 0x8fc24e849f034f 0xe7631780db0dda) (w 0x127c4f085d9034d 0x18bc06d8317093a 0xb0c40b441586aa 0xd541ce8415179a)))) (q (q (q (w 0xd5631780db062e 0xc4c24f85db034d 0x36c1aa84210fce 0x3820d3c3170c5e) (w 0x1a4202806d08be 0x1ef4017881500ca 0x1a40d0881680cb 0x1a401740e1805e)) (q (w 0x3dc478806480d3 0x232c02a80bd0f92 0x30c0708069087e 0x1963de81a70fbe) (w 0x19406a86f3106d 0x1b2032c069102e 0x2402940bd81aa 0xd440ca400f801e))) (q (q (w 0xd3c2108bcd07f6 0x3e18b800f0e96 0x20840f4839113c5 0x18a41ad8837062e) (w 0x3e0078065062e 0x20840f4839913c5 0xc5c00788370ac6 0x14e317800f80ca)) (q (w 0x2522032c4f51271 0x492070c16107a2 0x16e2092c07501ae 0x2d844574195878e) (w 0xbfc1e583468343 0x140c46983b2834f 0xd2a0f4c5d30862 0x7dc45743139372))))) (q (q (q (q (w 0x232447b41f79702 0x17141918668862f 0x1a1c28a43238b36 0xce6320833917e6) (w 0xd1e238815b1485 0x23420eac1d51051 0x1a9a1a7c89d0d86 0x256418186ef0c4a)) (q (w 0x1644413435191fe 0xcb6311832c86ab 0xba1c8c6df0f89 0x20e438043998312) (w 0xe7602683030a9e 0xb2e30f82cb0c41 0xc741fd8be70505 0x67c18c87550e62))) (q (q (w 0xece087823b04d6 0xd5a1e5c29d1375 0x9bc087811b0892 0x8ec29c826a87f7) (w 0x32742c4826a882b 0x1efc154819d0d2a 0x154402b83571376 0x8ec0178789051a)) (q (w 0x9bc3b280bb0f62 0x1d9c13544318f52 0x168c01482a9033a 0x1efa21fc23b0d2a) (w 0x15c1ab843f0796 0xbc3b284311342 0x2ec3d887a904de 0x6c60d8826a8797)))) (q (q (q (w 0x3c41e586e90891 0xbc3d8805706ae 0xf2e3d4826f0aa2 0x5e43df84ef1629) (w 0x97c3db828d07f6 0x154411d873104ba 0xbc3d4826f0796 0x60c0d8865287f7)) (q (w 0x8ec1d982cf0092 0x220c36443b3833e 0x242448f86b11422 0x1d5c43384bb097e) (w 0x17c42f089510eb2 0x1efc1d987c10b36 0x36c07887b30236 0x15441e583fb0632))) (q (q (w 0x1ee43d5802f04de 0x22bc489426f8f52 0xece2cd89b1123e 0x277a15ac4390569) (w 0xa0415b43cb8be6 0xfee2a789188503 0x1f82218c2990f51 0x230a120c4690482)) (q (w 0x13e201fc8b5007e 0x2faa0acc3d502b2 0x133442f443f8b3e 0x62c4384449891e) (w 0xd640cc88b909eb 0x2ea40fb85b9115e 0x26c448f87490c56 0x12ac38c871f043e)))))))) (q (q (q (q (q (q (q (w 0x154c4a48a0718aa 0x225c1cf83d102aa 0x22f424488b70faa 0x1ecc43b86230a52) (w 0xbc22488c30b36 0x48c017439f88be 0x158e15d839f0913 0x32ec5f3823b0c09)) (q (w 0xbc1cf8563090a 0x27445c439f8576 0x21dc45d82ab1976 0x11244618123114e) (w 0xb345654123805e 0x22f445b889701c2 0x15f40f881230c46 0xe7c30e862110be))) (q (q (w 0x1124461859b0f66 0x2b62070c2bb005e 0x2c4439f832f16c2 0x12d439b87490f8a) (w 0x25243be877f0956 0x1f541e881550c56 0x22ec3118529116e 0x230c2cd87b310ee)) (q (w 0x15242f782bb0892 0x159444b8cbb1172 0x48e01780e10bce 0x5e416680e30ce9) (w 0xd4409882af0562 0x229c489877b11fe 0x22e444b850d0246 0x179c65d85490aca)))) (q (q (q (w 0x230c15d80e10bde 0x20fa070c02f0892 0x8ec135819d0352 0x260c31540e38bce) (w 0xbc07080e28247 0x1fcc306875281c3 0x39431a40e38582 0xc3a098c09b00da)) (q (w 0x1a9436d844f165e 0xeb40cd86990d3e 0x1cfc095812d03fe 0x1a3439b87490e42) (w 0x1df43bf8781008a 0x314440881bd0f06 0x4c416687f31596 0x1bd445c81830a96))) (q (q (w 0x22ec3c486530c1a 0x1ecc0b0859b10ee 0x191c45b88c301c6 0x38442f802f0892) (w 0x2ac04180a4808b 0x24ec07987930092 0x2e415d8589042e 0x17741358acb02de)) (q (w 0x9545f3819d0ea6 0x217c0b088c30316 0x62414688b70f66 0xb3402486348107) (w 0x95c0ce81310362 0x29401481b0814b 0x20c33a8257033a 0x185c15782a90562))))) (q (q (q (q (w 0xbc0708647008a 0x1163d9858d0892 0xba041c1b9005d 0x158401740a58306) (w 0x225423887d081c3 0x62e11e828a81c7 0x97200dc01b00c1 0x13b445540618baa)) (q (w 0x6e623d821a8353 0x1f8a029c05311a9 0xba10bc7d11346 0xfb4564423d930e) (w 0x95e2b2802e84ab 0xa2e15084750c25 0x2ea20dac1b5005d 0x3144dd427984f2))) (q (q (w 0xd46208825e861f 0xe7e23a815513cd 0x1fec53e83170d91 0x1d0c48489b1123e) (w 0x16e423984630e8a 0x17c42bf850d183a 0xc5e2a9859b07a2 0xa4154819d0361)) (q (w 0x62411d86e90b46 0x9ac0ce86608313 0xac63641b18476 0x1aac3aa812f00ea) (w 0x9ac3b280e50cea 0x12f416b823b0136 0x56c0b189cd0f0a 0x43c017412f8282)))) (q (q (q (w 0x15240008432875b 0x1ef43228381104a 0xb5c3dc823b09da 0x168c0e380388003) (w 0xeb43d840398476 0x3943d987550002 0x4bc3da80ef01d6 0x1e41b983b08003)) (q (w 0x62a097c1c9055a 0x1840e88755016e 0x6c40ce812f0ca2 0x1e7c3b28539082a) (w 0x8ac0c182ea8317 0x67c031826b059e 0x52c3c2802f0316 0x8ec00087a1028a))) (q (q (w 0x6c432840018282 0x1fd40a882d7105e 0x194403641838fae 0x39401782d70362) (w 0x84c3fb418b81d6 0x40c68f85a10222 0x1fcc3fc8c2507d2 0x1c140ce84148393)) (q (w 0x1ff427687f101b6 0x8ec3f9802f0392 0x1404049820e8393 0x42c300836f0c7e) (w 0x47c48b8661054e 0x35c2678125056a 0x14c43fb410b80ea 0x2ec43f7802b0436)))))) (q (q (q (q (q (w 0x16a419b802d014e 0xb616784cf0122 0x144049822d004d 0x1984506811d0c7e) (w 0x345de8597005a 0x1ffc085845f090e 0x4bc0058499059e 0x1fc43f680d700ea)) (q (w 0x16c426780e901e2 0x60c0c586ad0392 0x40b0814702a6 0x23f401c400b8282) (w 0x1f6c3e983c10702 0x39400a83ad0faa 0xb5c46e80ef01d6 0x54c0c1800b0f86))) (q (q (w 0x60008161028e 0x2e0a981450f41 0x2e00582f50f3d 0x27343fa81470f69) (w 0x12f432b87b4801b 0xb61f6897e802b 0x1d433b81330239 0x246139826e80a3)) (q (w 0x1e52049c1b1005d 0x1ed2053c78502c2 0x9aa085c15d02c6 0xb34330802b18da) (w 0x1aac12e825f00ea 0x8ec3b28755023b 0x35c08e411f821a 0x39408f816102a2)))) (q (q (q (w 0x3408580a701d6 0x422006c1410476 0xf6c1f083e308b2 0x1b404680d7004e) (w 0x9ac07280eb0412 0x142013c23b05a6 0x3ac330806d01ae 0x1342013c02701ca)) (q (w 0xbc3c482ab0ef2 0x1fb407887f3018e 0x1fc4329878b02f2 0x24400081470ffa) (w 0x198411d8705001a 0x1ff40a387bc80a3 0xbc1bb87ee811b 0x266c3f980ab07c6))) (q (q (w 0x12c024809b0fe2 0x1fb406d81cb01e2 0x194c12e878b00a2 0x51c3fc823b0c1a) (w 0x12e0a0800d004e 0xbc54384f50fed 0x200415d82110416 0xac401a80930002)) (q (w 0x51c025828d0cc2 0x5040068027011a 0x1d94374404b8122 0x1ccc3d980f10d2a) (w 0x1e843e0802f0556 0x504013808d0096 0x34048810d0002 0x1d54374802e804f))))) (q (q (q (q (w 0x1e8407580e50eca 0x9c08687850296 0xa342af826a8097 0x168c3cb8035059a) (w 0x35c36a865f031e 0x1e7407580e50eda 0x12c0ae86ad0f36 0x244000823b004e)) (q (w 0x67c017400d801a 0x1f7c0a987bc804f 0x34075800a8097 0x236052865280a3) (w 0xd43d880bb04a9 0x1ecc1aa810f0dd2 0x24e11d85a3051a 0xc6431186b70071))) (q (q (w 0xa42f241098476 0x4f409a813900ee 0xe40e382cd0032 0x168c0498109104e) (w 0x1e1407780e50eaa 0x8ec3e0879f02ae 0x5400580010282 0x34048804b00a2)) (q (w 0x300422087d28033 0xda42a987d9000e 0xd401782ab0656 0x3bc3ed87d5065a) (w 0x12c00c81530fc6 0x3400580150122 0x62434a40018002 0x1fba005c7ff005e)))) (q (q (q (w 0x20043fa8cd90a3e 0x75c3fe848f0c46 0x400587f308b6 0x1374008400b8ffe) (w 0x173c2e6400d89b2 0xe638984fc8033 0x1d4a025c6450995 0x2a64063405181de)) (q (w 0x29e08580a68127 0x31a084c54b09f5 0xeec063410b8982 0x47654780c6821f) (w 0x1c1a08fc723018d 0x143c06341258a9e 0x4ce29380c6825f 0x8da09ac535018d))) (q (q (w 0xbb418641398a9e 0x51e0b384d4827b 0x9620a5c1fb03ed 0x118c25141538ab2) (w 0x5762a8895082af 0x1754355828500c1 0xfec3048c7680c3 0xbc003850d035e)) (q (w 0x335c19f8511069e 0x30bc38488ff172a 0xc0c063854f07da 0x58e115802e800f) (w 0xba0c1c185005d 0x19c01741858452 0x18e031802e80cf 0xba0c4c19d005d))))))) (q (q (q (q (q (q (w 0x6dc017418b8366 0x67623184ac805f 0x1fda0cfc0270ded 0x19c05641af81ca) (w 0x2b9a0d8c07702c6 0x78a0d9c7df1a32 0x336a0dbc7810e76 0xc6c0f941c788de)) (q (w 0x1e6454f41c9831a 0x14ba0e5c8a10f36 0x652015c02b0052 0x1244aa41958b3a) (w 0x11c05441d78b12 0x2b5c1a44047815a 0x1efc08d87b08153 0x7de06c82f683c7))) (q (q (w 0x44a0fdc0e114e5 0x1f220a2c145154a 0xc8c3a842098cd6 0x1fd2105c9b1123e) (w 0x364036420f81de 0x1c42109c4e504ce 0x154c0ba42298606 0x10a41d4842682eb)) (q (w 0x1b4167809a8457 0x1952116c399014a 0x1bc419581bb103e 0x1b423e8899007a) (w 0xd4406e87d7047a 0x29bc11686750e82 0x184c46785ef0be6 0x4243b88b7b15a2)))) (q (q (q (w 0x1b9438487350e5a 0x231c43d84ef0a36 0x2f9c286823b0f6a 0x15fc465854b0a22) (w 0x75e01381d68377 0x35406e806d0262 0x6ec0bc86750ca6 0x26414141bb8846)) (q (w 0x4c416a86330cc2 0x6aa04cc6530cea 0x26fc20681db070e 0x18b456d85f30bea) (w 0x66410f851908f6 0x35c0da80830fae 0x19d405d809900d2 0x14343da842310f6))) (q (q (w 0x15fc2a5851117ce 0x95c2f388a907da 0x62403082828133 0xb3c098826b0172) (w 0x2641cc80a5045a 0x226412b85e70c96 0x108c0dd88a90e2e 0x14445f386070476)) (q (w 0xb3c46740999196 0x9744da80a50262 0xb74173860d0ca6 0x42118099051a) (w 0x1ed4139826d0476 0x2e61cc81508133 0x24c23d857d0ccd 0xdc45487d70a66))))) (q (q (q (q (w 0x35e3da838b09a6 0x14cc1a98417088d 0x1624167808303e2 0xa3432580d70262) (w 0x211442485eb0bce 0x26446280e1108e 0x9cc46584230c0e 0x2663da826d0476)) (q (w 0x2e40a880dd0ce9 0x226403884c30fea 0x123c12888cf0a3e 0x9cc4658099119a) (w 0x2663da842304da 0x1e405cc06317f1 0x16240c540d782c6 0x169c4b8418b84d6))) (q (q (w 0x232441541bb857e 0x1694315892f12d2 0x146a11bc5f10a1a 0x20a128c58b02f6) (w 0x25520f3c1e703da 0x316a0f6c02700c6 0xabc04642558292 0x168c409825c811b)) (q (w 0x9ac0c482a9004e 0x33b411d808d059e 0x10a12cc5df0c9e 0x265c42e426780f2) (w 0x23442482ca8507 0x2102142c5fb0d82 0x1fc2153c05708de 0xa9c44a88a70aba)))) (q (q (q (w 0x68e0d183628557 0x1fac23783d104a9 0x21ac42e885b0f52 0x3bc14285510122) (w 0x1cbc18787d684ab 0x23144248847051a 0x22643da88cd1012 0x154407882551152)) (q (w 0x95612c8ced050a 0x9ac19581990151 0xa9c16b8895114e 0x17843ab89b10556) (w 0xa0c00084830aa2 0x8ec14282550666 0x2a62a8825919da 0x2ac03d808b0021))) (q (q (w 0x190c1424047808e 0x3c4397884680f7 0x202418788630f96 0x15443d4807b10d6) (w 0x202442488628117 0x22c146807b10d6 0x2a42ef8091110a 0x24442d408b99da)) (q (w 0x24442e408b8116 0x3e2045c08b0153 0x3bc3ff4255989e 0x7264a981c884b3) (w 0x9ac2d181890551 0x8ec04682cf0d2a 0x1afc606817e850b 0x2940b1808312be)))))) (q (q (q (q (q (w 0x129c34b8a7503a6 0x1e340358bd30592 0x21ac327846f029a 0x215c19f85df050a) (w 0x1fac0a489590476 0x1c843d4886101de 0x2442f087590ec2 0x15c676808b032e)) (q (w 0xa9e1848714829b 0x534141c3570505 0x16ac5d8414d80ae 0x133c4a982c306be) (w 0xaae11d826b0312 0x212415585890105 0xaae1cc806912a6 0xab6233860b06f9))) (q (q (w 0x3c407482ab00d9 0x2d410a86608557 0x1cbc0c787e904c6 0x11ec4c840b58476) (w 0x1f2c4ac890917f6 0xe642f080b50eb2 0xaac3d4806d10c6 0x2d626780f101d2)) (q (w 0xf2c37885850c25 0x2d4435418f948a 0x53467682850122 0x15e02b82830116) (w 0x25644848a3306fd 0x154402b408b88de 0x9a42c4895480af 0x15e02b80a8816b)))) (q (q (q (w 0x2a63d7848d0f6d 0x218a0a6c3030461 0x2b210ac85b091a 0x2b60b3807902c6) (w 0x2cd2118c16304cd 0x99e2dd85b9043e 0xa0e5c581490f51 0x2dfa142c46706f9)) (q (w 0x58c53442ab8526 0x18dc04783b705a2 0x1b2157cafb0c76 0x20a158c06300ce) (w 0xad60348953031a 0x1eda161c05512a9 0x1ed43d787bf10f2 0xa0e0b082828593))) (q (q (w 0x1fc2165c4b90859 0xbb625c82eb81de 0x200217ac0ef0fdd 0x3bc3e142f781de) (w 0xcb61ff8514861b 0x9b422f87c10f7a 0xcde237826d0f7e 0x10b21a7c4b507cd)) (q (w 0xd3c125435184da 0x53c4a48297051e 0x11841a884b90466 0x1eac211819708da) (w 0x10b2125c3d104da 0x9b412583518582 0x95c4fa424b866e 0x1b4a1a9c7bd066f))))) (q (q (q (q (w 0xd4c3d7435596c2 0xf9a125c24b04da 0x1eba1a9c4b5078a 0x1664510435f84da) (w 0x190444a83d10242 0x137c159814f1892 0x25c320857d094e 0x25e45a89290a2a)) (q (w 0x12d41a782e30bf9 0x1482159c3d10902 0xf4415984ab0bee 0xe2417681208567) (w 0xf4443988ad0566 0xd3e0b087b08567 0x43430382b31129 0xd3c22f80970b36))) (q (q (w 0x147419b824b0a3a 0x3b607686dc812f 0xace27383971252 0x1414159800d0f8d) (w 0x189c076400d8d8a 0x3b40fd832481db 0x16f427b40ed89ce 0xcdc07642b387a2)) (q (w 0x10dc3358213001a 0x25c1fb86c50a0a 0x17aa006c45f0a3a 0x152421185530ad6) (w 0x3b62a987ae812f 0x92c28e80970019 0x108c1368c34801b 0x25c3358abc812f)))) (q (q (q (w 0x228204bc8b107ee 0x14e2a9854b00a6 0x117c3ef8471012d 0x9b43cf4097801a) (w 0x9b400687b108e2 0x10dc1048bc88497 0x25c125820987ee 0x10d2006c45f001a)) (q (w 0x11bc4db409787ee 0x34373851d0c2a 0xff40f48afa801b 0x12c267850307b2) (w 0x34416404b8c8a 0x2a1a125cc9503d3 0x9b43d087b70582 0x10ec0778299058e))) (q (q (w 0x12e21d804a869f 0x13140f4834f0f8e 0x36006845f0496 0x14720f4cc950989) (w 0x11bc435400d801a 0x1b72125c85d10c2 0x189c19f832501ce 0x824078821281cf)) (q (w 0x15da104c45f086e 0xcbc02e871b12b2 0xacc4eb84f70652 0x164c02ec55307a2) (w 0x218c188846d10ca 0x1ea419f82c7140a 0x216a109c85d10c2 0x642109c213047a))))))))) (q (q (q (q (q (q (q (q (w 0x48410285f9058a 0x166c0a481cd1292 0x61423f41918972 0x14440c88b70847b) (w 0xf4430c846d0c0e 0x646430843d10b6 0x172159c12716e1 0xacc3f584b90292)) (q (w 0x216c0c88a0510c6 0x1ea42368213087a 0x176430885d10ca 0x172091c59b0245) (w 0x257202ec00d0412 0x2a843bd88ff09e2 0x141450584a705fa 0x92c32585f10d8a))) (q (q (w 0x189c006845f10d6 0x136c36981b68323 0x7360e682ea8413 0x642109cb8d0da5) (w 0xcb4436405d80ba 0x92a0c8c00d08be 0x340c8845f012e 0x9411c405d80ba)) (q (w 0x6460068868812f 0x7e4104405d80ba 0x1c6439085f90b06 0x148409082051292) (w 0x4862a5859b09ee 0x1740c884e703d1 0x81621d82c683f3 0x1cd45c681df080d)))) (q (q (q (w 0x53440383ab1202 0x218c502850d0afe 0x219442d8619040a 0x21b42f8859b10ae) (w 0x217423b84670096 0x536405845f0d8a 0x2c4454487fb0425 0x218c2a5857f0722)) (q (w 0x242439b8a7d058e 0x129c0e7877b0efa 0x166c0fc85f1029a 0x10ec006886d10ca) (w 0x117c02e81910096 0x12e12387b0801b 0x262202ec4b90241 0x1d2462781ab0342))) (q (q (w 0x17cc2fa85871362 0x280c38c871f0b86 0xf44503813713ce 0x53644488db1142) (w 0x165a0c8c9bd1365 0x254c15a85330326 0x72603481c88327 0x1960a784b900c9)) (q (w 0x1c6c2d385ff1311 0xa5c14783530b8a 0x5ac5a884f30ada 0x53c25c82330582) (w 0xaac318898882d7 0x10fa0e7c9591212 0x2dc40fcc4b90292 0x89a104c0c90b36))))) (q (q (q (q (w 0x2c442df86af16c2 0x16044d887491786 0x1ea4104885c8427 0x21b421d8861086e) (w 0x166c627873c844f 0x17241f7826d01da 0x25644d887490812 0xbfc38d87190e3e)) (q (w 0xf4417989a709f2 0xf4403282ea8467 0x18bc21b800d112a 0x58462b82328473) (w 0x10b2119c3d10192 0xbcc11987b902d6 0x8e41af860707a2 0x18bc21d882d001a))) (q (q (w 0x18bc00682270f8e 0x89e150839e82d7 0x22cc1e885f10399 0x1cf20e6c7b1112a) (w 0x52c5b58831039e 0xbfc4d8891f0e92 0x1c7c25a84ab0606 0x269c62a871b0e32)) (q (w 0x166c1e88a07087e 0xb2c274414b8aa6 0x7341e882090f7e 0x7e417a41cf886e) (w 0x1ebc06481f98b36 0x3421b81cd039e 0xef43db41cd8c5e 0x1ee43df8317039f)))) (q (q (q (w 0xd7c1e882f304da 0x18bc21d81cd0c96 0x16433f416b82d6 0x163c3da41cd865e) (w 0x5ae317843b02d6 0xfbc1f881cd04a9 0x25644d884090b92 0x281c4d3871b0e32)) (q (w 0xf442a980c911c6 0x8240a482f68413 0x1f0446788a5116a 0x10ec21b800d02d6) (w 0x1d34637416b8c5e 0xfec253857d0672 0x1c044ac872d09c6 0x15244ae8a05009a))) (q (q (w 0xf4413689ab077a 0x19042fd800d0ad2 0x18bc21d84370c5e 0x15f4493420982d6) (w 0x17141f785330356 0x103c20482fd05fe 0x8cc0c686948467 0x242404582ab053e)) (q (w 0x2574431871b12b2 0x21ac30c8835140e 0x9b41e8800d10ae 0x10dc2b4826d0622) (w 0x15a2104c2090c5e 0x18bc21b82090192 0x269c18181ce8413 0xf44317800d0c82)))))) (q (q (q (q (q (w 0x1c6c218808a8467 0x3411987bf09f2 0x3bc4e6423387a2 0x8ce11982398f52) (w 0x12843178641039d 0x13e438d895911fe 0xf442a987b9001a 0x22bc1aa853c839f)) (q (w 0x279c00c81ab0b86 0xaac66d82990b0e 0x26c43a487a90c62 0x1c6438f89591212) (w 0x73c3df84f90e36 0x154c3dc87ab001a 0x8cc067823907a2 0x18bc211820918ca))) (q (q (w 0x289c3d7401982d6 0x132200cc019019f 0x2674278416b84da 0x1ed20e7c303081e) (w 0x10ec211801902d6 0xb1c31740198c5e 0x364073841882d7 0x2dc2073c49f03ee)) (q (w 0xf44136886300ba 0x294c07384e48413 0xfdc273820902c2 0x65c3038b4112c6) (w 0x18bc0b585690846 0x84c38040e78032 0x2434480817b0df6 0x57c286839d009a)))) (q (q (q (w 0x9b40a58863140a 0x154c1e8859b05e6 0x5844d3404d8192 0xb1c026888f10da) (w 0xf440cb80e70192 0x3431780190846 0x139c00c862f010e 0x18bc00c82c6809b)) (q (w 0x39e3dd86d2810f 0xf443d480650859 0x136006804d0f82 0x13400c8c750c5d) (w 0x1d245fe819080cb 0xa4c14f88ff1212 0x281c43c871b0e3e 0x52e2bf850d07a2))) (q (q (w 0xe3c02780330839 0x1b1432e81f7093a 0x57c52982830f1a 0x1864431814b0282) (w 0xfdc273885710d6 0x2172019c62704da 0xcc136886b042a 0x64317800d010e)) (q (w 0x1e7a019c065009a 0x7b4069842d028a 0x5e410f82210f0a 0x1bc5e787e5032a) (w 0x1cac3a480bb04a2 0x1dbc3b8841d0d16 0x336c17e83010eea 0xfdc3d4829905be))))) (q (q (q (q (w 0x2a4286857f0f62 0x1943df80870f6e 0x1eac3dc855307a2 0x33c00c800d0066) (w 0x1ed464a858e8067 0x1363178033192a 0x15fc25b81df1839 0x218c436804f8b36)) (q (w 0xb1c13680658aa6 0xb043644087898a 0x1da4077891f0f42 0x1f043d4829913fe) (w 0x163a043c4c5010e 0xcc026808705b6 0x2a6317800d0032 0x21c05482db0f69))) (q (q (w 0x3400c8033009a 0x3240e7400d8c5e 0x226200cc85d10c6 0xcc317800d03aa) (w 0xce045871a801b 0x3600683370c5d 0x1360c080970df9 0x2b443fd805b03b1)) (q (w 0x1da439387430efe 0x125422684bf0e72 0x17c403885170a1a 0x1c3c47740878afe) (w 0xcc41c881b70b8a 0x12fc25240978962 0x12fc1c840a98662 0x342a0a2c5f10662)))) (q (q (q (w 0x5ae1c881b70b8a 0x284c3a1838512ed 0x6461e6873b1362 0x7141b583cd0245) (w 0x4f2091c5f11312 0x5540a64025804a 0x4f6450855308ea 0x11d44e1890b1831)) (q (w 0x7c2ce86d8829b 0x184200fc5c10b7e 0x1c644848905187e 0xf920dbcc190e36) (w 0x60c021803b063e 0xee0b181b100ee 0xa64237814f0a45 0xd840c94077818e))) (q (q (w 0x60e4a9831b031a 0x230429d89a311d5 0xa8423a89e68363 0x73e4d187ae838b) (w 0x230c3ea814d112d 0x9c413681ce829b 0x18bc006804508aa 0x76604c8860839f)) (q (w 0x18bc0068045039e 0x114c0db88a4839f 0x53410b82a108ea 0xf440e241df801a) (w 0x12c42f887d5112e 0x8260ec88b683ef 0x230c46081f70299 0x12c40ef8314829b))))))) (q (q (q (q (q (q (w 0x23620efc00d029a 0x154c23a814b058e 0x77c44888a511d6 0x18bc006814d042e) (w 0x1ecc0aa814c8297 0x170c248414d8faa 0xe7c50381f78006 0x11d419583d10aa6)) (q (w 0x1f0444888a50542 0x85c0a581df0362 0x18bc00681cf029a 0x1ebc4d187c08297) (w 0x53410b814b02aa 0x3da0a5c1cf001a 0x13412982350cb6 0x1a8c37886970dae))) (q (q (w 0x29f45bd847d0f46 0x1acc37186110c1e 0x30c24a87690cf2 0x12ec2f8832b0aa6) (w 0xa8408f8071097e 0x542026c8c710f6 0x3d436b837b002e 0x18445bd847d0d46)) (q (w 0x13424a87690dc6 0x12ec25f811f0fea 0xcac15085f10986 0x1f5c262855300e2) (w 0x233c43d88c7116e 0x73c0a587b51132 0x21b2026c62f001a 0x12cc5c740f584e2)))) (q (q (q (w 0x1434431414b894e 0x276c38c827d077a 0x1ea442b814b09ee 0x1e1a0a5c32b0c82) (w 0x87c11280550156 0x5bc1db8c550006 0x2bec2cc83bf08be 0x12cc4ee8515170a)) (q (w 0xf442fd8641094e 0xcac2a9814b188e 0x34317804507a2 0x56c3d44003809a) (w 0xe00180ab82aa 0x129c38c82e50a29 0x17ec3208c470af6 0x1140a5c5530656))) (q (q (w 0x1e7c529862f001a 0x764067804d0006 0xe317800d008a 0x89a026c2c710c5) (w 0xf440aa80af03ee 0x2be23a85530656 0x313c1b581ab0341 0x17d42c389b10e92)) (q (w 0x1c6438f85c30be6 0x13e40e28a03026e 0x154c0aa82a108ea 0x21dc3d988c107a2) (w 0x215c0574137801a 0x14fa057c26d10d6 0x6ac4d8874916c2 0x1c6438f84af06d6))))) (q (q (q (q (w 0x170c2fa85870b0a 0xfcc50184f9036e 0x1efc1508475038a 0xcac2a980af0f56) (w 0xe6a057c0ab07a2 0x2bc09b414d9362 0x11e43cf40038006 0xe0678003015f)) (q (w 0xe001800d0411 0x1332067c00d10bd 0x217209bc0cf001a 0x18bc06381518a3e) (w 0x147c3d841a184da 0x18bc06381a1038b 0x19ca0d0c1370006 0xf3c5a2802103b6))) (q (q (w 0x1ddc316836d07aa 0x11d415080cd13fa 0x16b4177853c8043 0xa2c01085c30b66) (w 0x1cd43b98b7d1032 0x42c4fe808b1352 0x54406184750542 0x1dcc60440c384da)) (q (w 0x3341d380211352 0x18bc06187ab038a 0x2ac0d081370006 0xe0068209015e) (w 0x31c262862310b9 0x21c436402189ce 0xb1c612895d00ca 0x219442b84410bd6)))) (q (q (q (w 0x19141de40658c5e 0x47c00c886d0157 0x1864032885d08f6 0x33c01082a110b6) (w 0x863d480030c5e 0x188c08840c384da 0x31c08fc647077a 0x343d984e7098a)) (q (w 0xda43db41a18c5e 0x11041638c250f82 0x8041b541c58656 0x224c2a18c4f19b6) (w 0x17cc2fa89b10ee6 0x47437d89a90b86 0x1ec4066847b0936 0x18bc1958553038a))) (q (q (w 0x200c00687b30f56 0x8400181a10c5e 0x202c31740218186 0x2bc00180210187) (w 0x8602288c08007 0x2be01080f510c1 0x1fac2dc82d11615 0x52c2bd81490e86)) (q (w 0x1ea42fd832b07a2 0x127c494840b0afa 0x218442d886b0c32 0x8400180af127e) (w 0x31c0a8800d0c5e 0x2174006862f0042 0x343178021018e 0x18f41c98046815f)))))) (q (q (q (q (q (w 0xb440a38185047a 0x59c22e82b713d2 0x34c1c6841e819b 0x58c02180b90022) (w 0x180c0668079015a 0x59c22e82af0ba6 0x11c1c9821c8023 0x41c0e88185047a)) (q (w 0x35c044816705a2 0x27c083404382ce 0x1d401d8244808f 0x2ba03ac0d90077) (w 0x166431c407984da 0x102c2be87430b72 0x17ec32089290af6 0x154c4d183d10f82))) (q (q (w 0x1eba044c49f0656 0x84044851f00f2 0x1e43da862f0006 0x22603c87bf001a) (w 0x27e22382c70221 0x8406388271165 0x22403c862f001a 0x47c222895680f3)) (q (w 0x31c03c80350c8e 0x1e6006862f0042 0x634190802b03e5 0x3ac036402b81b2) (w 0x2182056c0e50113 0x147c06780af84e2 0x7bc15b40b98c5e 0xac40698147020a)))) (q (q (q (w 0xabc008860300c6 0x74402382448023 0x58c06981470502 0x11740178043030a) (w 0x92413f81aa808f 0x57c33f8a95049a 0x17c1a589d50dc6 0x6fc0808a7d0656)) (q (w 0x1b1c342881f1076 0xd8c48489051362 0xd2c23986e50dc6 0x4340af805f13b2) (w 0xcac16b80790006 0x67c069803a80c7 0x106a01dc2b1004e 0x10c02380d30bc6))) (q (q (w 0xb5c008803b0e9e 0x4607282b108ba 0x41c0e881190479 0x122c0478231027e) (w 0x1e345ae82b10022 0x1fac16b80e500c6 0x219407a861910b6 0x2e4303810d10ae)) (q (w 0x129c317800300f2 0x33c25984af0952 0x10e1e8885a8077 0x4ec53c403b8076) (w 0x4400f84e1043e 0x306422f847308c6 0x241452687490e32 0x219420086070e1a))))) (q (q (q (q (w 0x394158885b0c32 0x57c3f5878d0856 0xcac62381410292 0xec60380f510b6) (w 0x18bc0018079019e 0x25cc03640118086 0x147c008401f80d2 0x208a008c8610c5e)) (q (w 0x1d201dcc09124a 0x59c07280890562 0x10e03c86070006 0x154c08489850329) (w 0x461368010808f 0x15403380a713b1 0xc8401581f308be 0x39404480d9031a))) (q (q (w 0x1e430387b701c2 0xcac3d080ed0f52 0x18bc00187b30966 0x1ed4200893307a2) (w 0xd2a015c00d0022 0x275444f8335030e 0x336c3b4876f1362 0x15fc1e8832b09d6)) (q (w 0x1d0c0a6876a80ab 0x1e1406c87e50d06 0x117c07280430112 0x32d434d80550592) (w 0x14340a982fd0602 0x1f04195802b0a22 0x24cc3dc80ed0f42 0xa643d584010c0e)))) (q (q (q (w 0x1ed425984b10f52 0x44253800d0f66 0x34a015c0790006 0x21e422f84210d12) (w 0xc0465a869b00aa 0x1edc286815305fa 0xcac14c87ab058e 0xac3d785530076)) (q (w 0x1ed425987a90c5e 0xc008800d0f66 0x53c623402b80f2 0x311c02180a680ab) (w 0x6dc22f80550f42 0x100449987a90532 0x443da80790f66 0x1eda021c02b001a))) (q (q (w 0xf4c0d54055858e 0x4e40bd86550e12 0xfac058803d11da 0x108420c80bb01a6) (w 0x11c17e83070de2 0x154286857f02a6 0x154c22f84730076 0xf4428481b70656)) (q (w 0x1ea43d782990f56 0x1e43d980030c5e 0xac00680110f6a 0x46317851f0086) (w 0x3442f806500f1 0xae008861910b6 0x7143d7403b84da 0x34015803b0f66)))))))) (q (q (q (q (q (q (w 0x4600880790c5e 0x46008851f0c5d 0x225c41a82c71171 0x1e431788b7114e) (w 0xae008800d088e 0x34223804d0c5d 0x26742ba403b8022 0x27c1f680c907f6)) (q (w 0xac01d857f001a 0x216c31780790022 0xee136802b8f52 0x6043b98587038d) (w 0xa641d3836d1352 0x170c1ae404388de 0x71c30882ab0b0e 0x1c2438689090e72))) (q (q (w 0xa5417f85530532 0xfb400284a907a2 0x1ec41f68c2f08de 0xac00887af0f56) (w 0xec3d987b500f2 0xbe40c94005801a 0x1b4193831b031a 0x1ac07580e50852)) (q (w 0x2e342dd402b84ae 0x94415381ab1312 0x15fc286854b137a 0x1fac3c6802b10c6) (w 0x10145be82ab10ae 0x1d2438d877311de 0x26a448289b10e5a 0x4cc37d870112b2)))) (q (q (q (w 0x21741f6810b08de 0x1400886070c5e 0x1ea443080cf00f2 0x1ec201dc26d0057) (w 0xec40e40478022 0x15fc3498043002e 0x23bc13281c7031e 0x26a4384871b0ee6)) (q (w 0xfb414c83a70116 0x1ecc015804708de 0xec3d5800d0f6a 0x1094669404380f2) (w 0x206c17e876f0f0a 0x15fc2a582df19b6 0x2b403481c90f6e 0x2ec23786070f42))) (q (q (w 0x11c00180790086 0x14015803b0f6a 0x10e2598076800b 0x11c02187b90009) (w 0xec00687b50f66 0x4442e40058056 0x17541da83dc801b 0x334416b85070c7a)) (q (w 0x48a015c64509ae 0x172c0fe82530526 0x1ce43c0807f0d92 0x604617870d0e1e) (w 0x29743498a7d060a 0x125452287690d66 0x21b42f880870152 0xfb467d87eb0056))))) (q (q (q (q (w 0x215c064832b0aa6 0x218a015c46708be 0x6b4003886d0156 0xe0424a886c8077) (w 0x6448e80e10df6 0xaa00cc0c90aa6 0x4401d801910ca 0x1e4002800d019e)) (q (w 0x7543d4862f0006 0x12006c0050c5e 0x9b4006c00d0186 0xc4a00cc0470023) (w 0x5d417482210b6a 0x63c34d86b11106 0x594604802b8aa6 0xe0c5f887a30d1e))) (q (q (w 0x1d0c4ff8c1514fa 0x125436587690dc6 0x1c403e80a90976 0x139c08685530656) (w 0x17c41f687ab0532 0x4400c88030b36 0x1e4002800d026e 0x1eda01dc62f0006)) (q (w 0x1e1432283bd0452 0xdd2021c16d0f82 0xc0c09282fb18e2 0x154c1f6857f0a1a) (w 0x19141de87b70656 0x4400c80430f82 0x1e4002800d026e 0x200c01d862f0006)))) (q (q (q (w 0x1eba001c0050c5e 0x1b4c29f40058a3e 0x624135400d8a7a 0x662e4827c8023) (w 0x16e42dd83c31289 0x16ec1e381a28077 0x33b400140438b72 0x225c06388948007)) (q (w 0x13602b88b4808f 0x21aa02ac0c703c5 0x1f7405e40638122 0xc11d80f1108e) (w 0x21144a9818a80cb 0x19e00188490476 0x46c03283570ae5 0x326a031c40100c6))) (q (q (w 0x130c3fe823b0fba 0xc00788a100e2 0xbf41708b2e80d3 0xf4420d841d08be) (w 0x1eb416c82a880eb 0x175c1fc82610a56 0x3c45080750bb6 0x81a03ac0030bf6)) (q (w 0x2124423818b004e 0xc07088450476 0xaa4108818a80ef 0x8ec42488470262) (w 0x1e600180e1108a 0x18c0328069117d 0x1d406e80ac80d3 0x311c25987fd10d2)))))) (q (q (q (q (q (w 0x1a447488a1108a 0x14a43ef8155117e 0x139c22587bd11ce 0xc031800f00ca) (w 0x1d403d88ca80eb 0x18c473806911d2 0x1a603b80638006 0x7ec070838b00f1)) (q (w 0x18e001806300d2 0x212a034c6e10a59 0x19a03ac003047e 0x211c3d78319004e) (w 0xa9430740778006 0xa242e4875b075e 0xcac1a4803d152a 0x155414683190f1e))) (q (q (w 0x24144d88849108e 0x18c3ac87571212 0x1ecc03b833f0f56 0x178201ec00300ca) (w 0x1dc19f803d0aaa 0x9c02481b4807b 0x1de07587ea80c7 0x50c1a480191099)) (q (w 0x217c42d885700ee 0x1d8c3ab86810f96 0x1b401380670bc2 0x19442387dd01b6) (w 0x211403a82730476 0x1b200cc003007a 0x15241c5803d80c6 0xc42280750032)))) (q (q (q (w 0x2a02033c7bd0033 0x7b43cd81cb1876 0x152459582bb0b12 0x1d4146888b00c6) (w 0x1f7400088451092 0x22fc19580670476 0x6400788a100ca 0x3e00c88690006)) (q (w 0x6600184930045 0x1f7442280750079 0x3c07080030476 0x39404d806c801f) (w 0x742011c00305ae 0x79c034403d9766 0xc422808303ca 0x19e063802080cb))) (q (q (w 0x216c50380c50065 0xce2378a530f96 0x97a034c00304b5 0xc12e40778006) (w 0x1ee001826280f3 0x35203ec00301b5 0xc06e407f8006 0x23e001817e810f)) (q (w 0x9d2053c00304ed 0xc11d40ab8006 0x2e600186528163 0x198205ec0030cbd) (w 0xc33a40c38006 0x336001860c8193 0xc72067c0030551 0xc38140d38006))))) (q (q (w 0x35e001870481ab 0x168a04dc0030135 0xc35c40d98006 0x37600184d281b7) (w 0x1d92072c0030e8d 0xc3c540ed8006 0x41600187a68203 0x123a060c0030181)) (q (w 0xc29441078006 0x42e00187ce8213 0x77206fc00301bd 0xc15c41198006) (w 0x47e0018176823b 0x34201cc0030071 0xc39740d18006 0x247)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4362502177),(1,53),(2,136903492435992),(3,55531176370249),(5,711636915207962654),(6,886398317499549850997711290412),(7,1876181),(8,12752142511),(9,4686036000207159337033),(10,123155771826209),(12,1013428677710069917),(13,9739988968855646052358),(15,13490077833),(16,136903559970902),(17,17114062980),(18,262470492258846274375459053605),(19,1368199),(21,1280732414133514773012865002210183963450918924471273972023199942410272),(22,38388006850642804872552468),(23,127555161342088),(24,4612140928723895689241),(25,495223168433239994822245711897),(26,138555177050236),(28,81922609545244),(29,911172231297019834789773803624),(30,9335115471767989502124),(31,1144053407936053374),(32,139649050722388),(33,500913923183326172729440822118557961166906),(34,139104932773974),(35,963886881912619080),(37,954848891298881560),(38,116556689252436),(39,4686036001857030815817),(40,10671390806),(41,136353737015401),(42,68177841807384),(43,17114497145),(45,115465993148859566548385839),(46,38387305937424996769202207),(48,138000387440692),(49,15570600071),(50,127558718169224),(51,136903559970901),(52,12617924772),(53,13490069641),(54,9798992004),(55,195720318328868),(56,69825297309769),(58,14295531667),(59,11946721428),(60,12617924756),(61,12617810068),(62,14295474325),(63,14295408787),(64,4058752123909970599953),(65,127555161325704),(66,1540300898193563679),(67,14295408773),(68,10671505540),(69,15385147560759206051860),(70,16979959860),(71,160531650748420),(72,991297),(73,1531271707766267929),(74,1531305793096966229),(75,4685941424615320117327),(76,123151745474625),(77,1556615),(78,2576133446752508630917346513920062),(79,9187487472685860585556),(80,1535796199188824124),(81,1720444882482896927),(82,11611185204),(83,20938948632),(84,572024228724490319),(85,20938948672),(86,1302660),(87,1008916276217307200),(88,179),(90,105016045371528),(92,1540260),(94,16979828869),(95,114860939934234693262360653),(96,1153060607593136300),(97,12685000861),(99,8322211925),(100,1343636),(102,1540229),(103,16980091054),(104,10537312403),(105,140204578144404),(106,1026939476592099475),(107,117109935161501),(108,12617924741),(109,15369347229),(110,125906028044421),(111,4021678473083544256540),(112,16712016101),(113,7822320292946741272648),(114,140754468642973),(115,7748194938614287657474913856749607),(118,81922609086488),(122,1144024263025156160),(124,262470492295739760873408970758),(128,12617752723),(129,140204444491977),(130,16979828883),(131,17114833145),(132,16980287645),(133,14295728275),(135,4685909891720541372436),(136,9187505487084370067540),(139,572025878931275824),(140,107605171312670936087953412),(141,139102516093015),(142,801722105921839196),(143,14161313940),(144,38387305937424997709119520),(145,10537312390),(151,3579091736499086163988),(152,963874783862226996),(153,436896998315253785),(154,4685864854623413837849),(158,614078710388755851521714003993),(162,572025878931497039),(168,136902687227968),(171,4612172460519565484064),(172,1585320401322614801),(174,69827109306455),(181,4685941424615118790726),(184,13577299093589848498221),(185,7261944469373940873908886010232838),(186,4686035984812519964710),(190,933445177628180504013431128093),(193,76170776257936073885286533),(194,11879702673),(196,1433767),(197,1044939029345517732),(199,980563363679048014214071861308),(200,13245257698062912561225),(201,76170776163352235037982853),(202,1657384043480211529),(203,876630),(205,161631296610310),(206,12987070831177366765599),(209,262470492037476332793661702193),(210,30528955996470739517055005),(211,99135754568062822179741766),(212,1026937271394009175),(213,4095582550115855319084),(214,572025877991956511),(215,125354191388702),(216,76776087826057720797036641),(217,47192624274219782528588158063958294559),(218,127554490237064),(220,563005484463366173),(221,1720444885033033775),(222,572012684321996838),(224,70126147164364328548991125),(225,14020088513049668362285),(230,31435023117812518732595207),(232,12483674284),(235,105016045371527),(240,1207024624592855044),(244,1121520016702799968),(245,138546787590169),(252,4361213279187797148751294420426772),(258,136904567431383),(261,1022603762376655272967083409458),(262,309521885785499995704404811836),(263,123159731503134),(268,227057674731607),(269,563005484933226569),(277,188022327492687),(278,140198806700084),(283,4259929638372809800673721810122877106903269420),(286,6457081089159628685448),(288,1135023664799686749),(289,1139536064412590180),(293,1135030265627516992),(295,188022797295623),(299,16712016073),(300,138552894521374),(307,911172231297010827590519062632),(311,991256),(316,1720444884026368059),(322,61147023374733070600807477882139312172),(323,8412431456273702166628),(333,15089999660526313381934),(337,1711436584051908637),(342,61147023364826225445287019131663941676),(344,9799082121),(353,96768164659209),(355,16711983320),(356,623990696836591807941031755800),(358,12819202207),(359,17114325164),(365,140204444491991),(373,118211727753246),(374,7933054784641608441940),(378,118210922348574),(380,70126147069782688925884552),(390,118207969214492),(391,37783396443444093938540569),(401,115465624614849587759087699),(409,138552828133500),(411,16711868617),(413,1153061707238858875),(414,117661570228358),(416,63473212974262819592171896764212158494),(417,126035202730826948493983789),(418,71335183677956947709296777),(419,29319587400947448666103828),(424,968343743235612696),(427,117655865049153),(428,32946955232168386186657838),(433,15053020595190753755202),(435,262468981064678267941638692868),(436,572025878931357761),(437,37782953658532082238308398),(440,4685864848026344038417),(444,106390084249001693230407705),(448,140204444549345),(458,37782658542155949306093600),(460,11074052148),(464,1117009261458104345),(465,13909417055807135875151),(466,12987070831176158806045),(467,1531277205459083284),(473,1860056472072208422),(476,4686036004055584063548),(480,1117010369560412188),(485,1711436583985127484),(491,116558232887380),(495,31435650392705259522261024),(500,140204444491989),(506,14429503620),(513,15385147562958229413940),(514,1585320401322582033),(518,2535568626940742411793932019531796),(521,2576175536713844387900335315288130),(552,1531276106215890964),(555,125358754791454),(562,1010265461440143036156815343645),(564,954848891298914397),(565,13578406989544683249709),(580,1153058408838643924),(586,1860056472072413257),(587,139102583947328),(606,85768417058849),(610,138555176222816),(611,2555846082366163931527589801771038),(630,8120885333),(632,195721459179588),(639,138553766912067),(649,4686035998008135917599),(651,1612358492365709385),(652,37783433354946641343520793),(655,16711852233),(658,37480722248663321169739820),(667,963856090553565245),(669,1135044009858662472),(674,572025878931554364),(678,125352446599232),(685,206716307021897),(693,1121515609998917704),(696,900805693085909013),(700,1873550777474687008),(708,12819341489),(713,968343745383358528),(714,13134644787616005259300),(727,15385147562959034818633),(731,563003284903133216),(739,309517654397566402960363356180),(781,15938549880221713530900),(785,139104932864213),(790,37782068079683264107937804),(792,14021056788617746817097),(794,117658348593286),(812,1751958533056086060),(813,14647043593583743614985),(817,1860056472072273982),(818,1585320400853245984),(819,1535796199658586172),(822,3318025),(830,32039670540121858879045636),(832,3547417),(837,3547421),(838,3547423),(841,3252517),(842,1761412),(846,116556353404993),(848,3350823),(849,14352044320389790793794),(852,1819512527466643500),(858,1026930674592751688),(861,3252537),(862,4612235510914549817373),(871,495455339417042980),(873,3911029531088892821543),(885,61146719128684588706391375862647095342),(888,14610298737421724516418),(892,954848891298807869),(895,3449173),(901,495455339417206832),(912,3514721),(916,126034501659974905484714052),(917,3449189),(921,69824827432991),(932,3481969),(942,423388948346871828),(955,3579078225700204052500),(978,12544222866020157857817),(989,1720444884026400827),(1026,1878069770868924493),(1027,572016533082505264),(1028,563016480653484105),(1029,16711950537),(1030,3579051200253008257049),(1031,38386973864499874327928857),(1032,4685927909966335189023),(1034,1117003217701371920),(1049,1139547059529613432),(1050,563005485268770889),(1054,314474552821514207506962489410),(1057,9150553404306864480351),(1058,15369281588),(1059,15369142324),(1060,15369470004),(1062,10330915300205687676936),(1075,13909408048608015351885),(1084,37782658542159797328248864),(1086,229259248238693),(1090,136353804877888),(1091,4686036011203483730014),(1136,14020088513048594620445),(1148,13577299093589848498223),(1151,3416421),(1152,33249445004552116728627268),(1154,3383639),(1155,13577290084191100739601),(1156,3416445),(1160,37783433323428041827393568),(1167,3383679),(1177,977347095474798616),(1182,309515538592784015738666352672),(1193,15638241481),(1194,96768164659336),(1196,3416405),(1200,1873550777474744352),(1209,13490004103),(1210,1711436585125814331),(1213,136904567431369),(1216,210015244501054),(1220,262470492037476332793191841836),(1233,69825498636361),(1236,3514709),(1239,37782510954693659789369373),(1240,3383655),(1242,572025878931292208),(1246,1711436585126076507),(1247,2535568626940742411793932958859284),(1248,1711436584656273468),(1255,3449175),(1257,1720444882952626235),(1258,3449161),(1279,1711437685778513980),(1281,37782916796576829731733536),(1282,1026930671908069440),(1283,1585320401322975264),(1287,136904567349449),(1288,1711436586065338413),(1294,3121493),(1310,30528956027997586176131104),(1321,85768416796697),(1322,27808430166941764950327304),(1324,36573843403010710727557149),(1327,414379000178745364),(1328,1126004373065261210),(1335,137454121820307),(1338,1153061707239014572),(1347,572025878931292220),(1348,4686036004056255414320),(1354,1860047126223577158),(1357,9150179605537792712791),(1360,210015244730462),(1361,12544348966810663755796),(1363,130307430326444),(1370,3121509),(1374,136353871331448),(1375,9298059818841827450941),(1380,38388006841633956014825492),(1381,1144031963700273247),(1397,1026937271394050132),(1402,4686036011203080994878),(1409,1873557925105778726),(1422,11946737727),(1424,572004986935386150),(1428,116558702747783),(1429,12752142471),(1431,12986944727637813633049),(1432,9298185943824139460677),(1440,140754200223957),(1447,38388006895683750760792096),(1449,136353871233054),(1450,12987079838376621506589),(1466,25233924197),(1469,1711437685778587708),(1488,1612358493708001318),(1501,1873554626168012838),(1504,38388006895682649101434911),(1506,119688342092277903713206338),(1513,12987070831177568526368),(1516,126035128849273411945013316),(1523,1868003),(1524,1711471770639106140),(1539,900773258096992323),(1542,12544240884268098854917),(1545,4464580493531580956704),(1551,139104932864216),(1572,140754200223945),(1577,2400525),(1578,33249297399069380650074144),(1586,1121515609998917656),(1593,1144052860529213664),(1605,38388006945224996063715360),(1609,38388006954232195318456352),(1610,139104932864215),(1613,136350113235064),(1615,1958031),(1619,13577299091390355546160),(1639,1711436585126027349),(1660,88558428450222707931988034),(1671,1657384043479957551),(1676,1116978477548609557),(1687,1008892084881104917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720985 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2132092c0030805 0xc42241378006 0x4c600181308273 0x182005c0030015) (w 0xc1cc40618006 0x600180008277 0x2122052c0030149 0xc423413f8006)) (q (w 0x236001808c8283 0xb1a001c0030459 0x2a8a0a1c00f088e 0x239a0a3c47b02e6) (w 0x25ec458414b898a 0x20ca0a6c00f112a 0x22c20a7c33300ce 0x15c461404d809a))) (q (q (w 0x39c1d94153917e 0x39e48f859b0cc6 0x1eca0aac26f0f79 0x344036415f89da) (w 0x3460a080b101ba 0x68a06ec00f0d39 0x6ac65385410652 0x184c07f80fd0b0a)) (q (w 0x26c43a481130546 0x1c7c3f8868b1212 0x3bc392871b0e32 0x33c4598241074a) (w 0x154c0cc81890a16 0x283c2b5818b0382 0x37445882c701c2 0x3c43980391152)))) (q (q (q (w 0x4fc14681390162 0x65c00081410176 0xe607880d10846 0x2af406ec0290169) (w 0x239c067818904d6 0x4fc09c80b10122 0xb045a941638282 0x29d417488e902cb)) (q (w 0x20540418065043e 0x254c5e98159094e 0x22c09e86cd0e36 0x9cc46587df08e2) (w 0x58c303864f02aa 0x4fc14681390162 0x34400081410176 0x65209ec03901e2))) (q (q (w 0xbf407c85330afa 0x44c3d280ff01f6 0x1c7c34589590e92 0x2cbc0e687250e36) (w 0x96423883d10aa6 0x1efc262853b0fc2 0x40a080bb051a 0x3c40688423032e)) (q (w 0x62406782c70072 0x4fc05881390316 0x15e207cc13d01c2 0x1ed402587af0116) (w 0x4a40d182e882b3 0x1fbc089819d01fa 0x281c1e4886f0fa2 0x1c6c345837917a6))))) (q (q (q (q (w 0x22c2db861b0d9a 0x1714470408b88de 0x4a64ac89091546 0x327c3ca857d0075) (w 0x18fc02f85330b32 0x10bc09b80370052 0x4a43a2869504d2 0x11ec2a9861b0d02)) (q (w 0x56404587d71132 0x192c077816f01f2 0x7040c485d1019e 0x3842f38a0f0316) (w 0x3c01c813d058e 0x4fc14681390162 0x65c00081410176 0xa607880d10846))) (q (q (w 0x62413583d70169 0x4fc09c80b1001e 0xe843d840398282 0xa4102803b801e) (w 0x2af400f81828117 0x8140a084390166 0x184c50e814681f3 0x16432d867103c2)) (q (w 0x2af409b801700be 0x44c07d80f91142 0x186c33d87350d16 0x3bc3fe862d0252) (w 0x9cc44487df08f6 0x22c0b1860702aa 0x65c0688029040a 0xa3409c842301e2)))) (q (q (q (w 0x40a080bb027e 0x4fc01c80ce8053 0x15442588c1280b3 0x22a445388b1009a) (w 0x1940f8834480bf 0xbe2032c13f0272 0x8bc0c98365067a 0x4c401bc083006e)) (q (w 0x192c03282cf07ae 0x3842f3809f1652 0x30c234805f058e 0x50409c88a90072) (w 0x22cc0148001027e 0x10a01cc00f00b2 0xafc15e819106d6 0x151c3a184bf0976))) (q (q (w 0x664285859b02ea 0x154c195849500e2 0x5340c581c1116a 0x177c070897b0702) (w 0x16445980390076 0x3c4568873114e 0x50409f81390162 0xd5c0a740398052)) (q (w 0xe4014800f018e 0xa4139815e8077 0xcec30840438072 0x129c25987730ffa) (w 0x4bc23789a911d2 0x22fc46583a7021e 0x4fc146864f0086 0xa400081410176)))))) (q (q (q (q (q (w 0x16601c803b0c0e 0x30c09182d31655 0x4d40d683c10ffa 0x4fc0a080b1001e) (w 0xa445f803b0072 0x2caa02fc0430f7a 0x2c406d8123059e 0x10c02f88e90282)) (q (w 0x8ac09384c68107 0xfb405d86350eba 0x1dcc1e586130b0a 0x11ec09489a90e12) (w 0x20c1e08b290126 0x22fc46d87bd00be 0x16427380431112 0x2ec09f828d001e))) (q (q (w 0xe401d80290282 0x4c400f80368087 0x50c03282cf0166 0x181c01481410c96) (w 0x18c2f382c70076 0x4e4070818b0312 0xde02180b1027e 0x1ecc076802d0f81)) (q (w 0xe401481410176 0xe0409c80630076 0xb602180e1006e 0x166c09485531605) (w 0x16646187d5112e 0xfb409a8b210fa1 0x154c1958bba80bf 0x17c3f188a50252)))) (q (q (q (w 0x704285802d00b2 0x66401b897b0702 0x384031818b01a2 0xa401c803b0086) (w 0x4fc09c80b1001e 0x1a52014c1410176 0x2c40c4826b01ba 0x21a42a8830e805b)) (q (w 0xcc430403790d6 0x21ac01b8205141e 0x21743e5802d019e 0x3c07880d10f52) (w 0x4fc14681410272 0x3c24b40338052 0x217201bc0330052 0x21a201cc029001e))) (q (q (w 0x3c442403b80ae 0x2aa021c0330052 0x1dcc115818f0d76 0x24c37d89a9120a) (w 0x3441f687a90f96 0x18c42b886510be 0xe402185df01c2 0xa401980370666)) (q (w 0x3c09c813f051a 0x1fc043806c801f 0xce09d80768053 0x22c455e8037810e) (w 0x22fa01cc0b10122 0xe601c804386ae 0x2c4078803707e9 0xe442e885f00af))))) (q (q (q (q (w 0x10e021885e8073 0x16608280bd00d9 0x322c5a7820301bd 0x52425c8bc11926) (w 0x1643f5824b10d6 0x2184200810d01de 0x153452c405f81e2 0x294c3e58593001e)) (q (w 0x24443087a900be 0x11bc5a7405f8072 0x1ff447382c10972 0x3c400080ef00b2) (w 0x594421880e80b3 0x232c3de80590fbe 0x10c01c805f10d2 0x21c09d807a8073))) (q (q (w 0x4ec1fa404380da 0x10a02fc0f100b3 0x160439440438216 0x16406440638612) (w 0x29a02cc0f10246 0xe5435e8bc50d76 0x31943db87af0f3e 0x65c21e85df0f56)) (q (w 0x19600780010be2 0x3c120851308ad 0x1f442d7871a80ff 0x20e35e84f30fa6) (w 0x21e21e85f105da 0x1bfc3958c0d0231 0x1a4c14d89ff0ede 0x12d42558bc506c6)))) (q (q (q (w 0x1f3414e820c8117 0x1dec0dd409f85e2 0x14342a78bd90116 0xbd41ca809f0606) (w 0x1fc04184b9010e 0x10f4120800100ca 0x142032c5f1032e 0x482028c0b1006e)) (q (w 0x1442b58acb07a2 0x58441e88a70bd2 0x8445c88bb0f66 0x189c02c885f10ee) (w 0x3141a34051801e 0x22cc59888a30fc2 0x19403fc00f0f7e 0x21ac027885a80cb))) (q (q (w 0x9042a4806510c6 0x2d0462485e70bd2 0x104a032c00f00a2 0x1f542a58475009e) (w 0x21dc01088b91176 0x189c325805100ca 0x201a027c00f0072 0xaf423384770346)) (q (w 0x27400983030652 0x2d0462488a91132 0x1314325857f06d2 0x22dc430887b118e) (w 0xe4313804f118a 0x15c0224013801e 0x6a027c0390026 0x1e941a6840f065e))))))) (q (q (q (q (q (q (w 0x1aa417f81a70cda 0x1d243dd85b90a4a 0x1c7c4ac891f13aa 0x88c38d87190e3a) (w 0x315427c82250442 0x1643ec815b08e2 0x226c2cd855307a2 0x181c46888631156)) (q (w 0x11200dc00f066e 0x14601c801300b2 0x4c02283370f5d 0x16041b340658072) (w 0x240451e83df0196 0xc0c0d28471068e 0x65c25e87b10f3e 0x152c2cd806507a2))) (q (q (w 0x114027801b0a1a 0x19602880390026 0x2254071857103f1 0x20341864083866e) (w 0x65c02e82eb0606 0x6c0b0808307a2 0x4c0278065008a 0x1ea200dc0510072)) (q (w 0x28143e583d1101a 0x14400d885d10b6 0x4c0228337009e 0xb0a00dc00f0072) (w 0x19e42c480f70276 0x624073826b0d2a 0x13e05880cf03ea 0x160c02780cd07e9)))) (q (q (q (w 0x34bc0788559013a 0x16400a80571152 0x218443d88c70f6a 0x6c19b8899118a) (w 0x3c01c8013008a 0x54160820e802b 0x4c022801b10c2 0x33c02140138072)) (q (w 0x21aa00ac189004e 0x1ef200dc8690236 0x7ac473403980aa 0xe601c80128087) (w 0x3c46a824311ad 0x1df44e7824e808b 0x13e0de89810336 0x13c15e82e30dd5))) (q (q (w 0x1a8422f80c103ea 0x1d0c2328b5509e6 0x166c10c80970e32 0x23400084b10a96) (w 0x39444488db0fbe 0x193401c80430236 0x108c00d80450c4e 0x57445840398026)) (q (w 0x4c25880c70072 0x12c40ae88d48073 0x70c3d44043801e 0x26f44e980bf1312) (w 0x1c84101856f16f6 0x2bd44438909123e 0x1d643ab87610746 0x17c42588b750aae))))) (q (q (q (q (w 0x10c3de857f0f56 0x218a021c0390026 0x11600788d504e6 0x26241a080850685) (w 0x2dec4de89d3017e 0x247c39082030ade 0x2bd44438909120a 0x1d643ab87610746)) (q (w 0x12c427f8b750aae 0x3c2bf85f10c0e 0xa3458e83b880a3 0x35c03e818900f2) (w 0x21a435e80b10fbe 0x10c022857f00a2 0xe42f880130962 0x3c0d488d48087))) (q (q (w 0x22c40008c8a808b 0x1142bf805110d2 0x4c01c80430962 0x147c4d1889a8073) (w 0x268c0024043801e 0x192c0d885e8800b 0x1462a5816a808b 0x13c34681ff0259)) (q (w 0x260400586a10f06 0xaec1668465037a 0x23410c826b0e32 0x22743e880b1002a) (w 0xbbc4d181090a3e 0x2e258804300a2 0x2c0098151015d 0x1140848a530802)))) (q (q (q (w 0xe400286270846 0x26c01440058026 0x17b412b87ae8017 0x268c20085df1266) (w 0x227414881a2802b 0x15142a581451512 0x15fc25889a3180e 0x3d40b0891102ae)) (q (w 0x10c2bf85e90886 0x542f884b10c4e 0x189c00286070c96 0xf2002c0390026) (w 0x6140174015819e 0x117c55380150312 0x1c6403584f306b6 0x8641e183270f22))) (q (q (w 0x409080510102 0xccc2588257011a 0x152c2cd88ad10ba 0x19c4d180471156) (w 0x1400984230072 0x108c2444015801e 0x192c00280390026 0x1631380150c0e)) (q (w 0x218400280990025 0x3641fa4005800a 0x2172009c0b101e2 0x6c42e401580ae) (w 0xcc64d401b89da 0xbe05880eb0246 0xce4da82e7150d 0x325401a87b706a2)))))) (q (q (q (q (q (w 0x3c00287b302aa 0x4ec0168076806b 0x2c400980cf157a 0x14273814b192a) (w 0x8445f402d84e6 0x8601a8273005a 0x9cc0b2803311a9 0xb8c08b402d801e)) (q (w 0x1cd43bd83228073 0xa7406281291592 0xf600788ab0fb2 0x10e17382dd1369) (w 0xce02180390065 0x152402b8059007a 0x14016843b0bd6 0xb401988b8805b))) (q (q (w 0x8600780350042 0x23a016c00f10c5 0x1ea201ac6590d22 0xc43e540398042) (w 0x5419b805910b6 0x8401c802d10d2 0x7c09d80b48073 0x624074826b0d2a)) (q (w 0x21ac0588013019e 0x17c0c5401f8042 0x2e840cc80b10026 0x159c2ad87571362) (w 0x177c016801f10b6 0x21a200fc00f0042 0x139c00f814b192a 0x8da00fc0050042)))) (q (q (q (w 0x82c5bd8ccf04f6 0x24241a189b1123e 0x17843ac875710ce 0x1434404885b0872) (w 0x219442b85f10b36 0x7c431857f0a9a 0x3c0108005002a 0x8442f801f0072)) (q (w 0x6c1398055002b 0x1f2a00dc5df002a 0x7e058807900fa 0x86007809110c5) (w 0xa34432817d003d 0x17843ac890916f6 0x181c010855709fe 0x7e00780910036))) (q (q (w 0x143423582790019 0x26c447f88ad0b36 0x16c3ac890916f6 0x15fc2f8875f0e92) (w 0x17843ab891f1156 0x13b400f8aeb0036 0x2dea006c00f002a 0x15241468595156a)) (q (w 0xbf42f5807902f2 0x6421085db023e 0x14220849300fa 0xd640b886d28033) (w 0x4b407f80fd03fe 0xcc434687490256 0x20440de87830efe 0x236c029859b0146))))) (q (q (q (q (w 0x1f7c00088d51112 0x21a416084c30212 0x2c401b8c9b0ffa 0x139c0a580c71162) (w 0x3c00a800d000a 0x1dec43e80b88037 0x17c42a28aa1051a 0x3446a801b0afe)) (q (w 0x3400a8a9b001e 0x5200fc0b1006e 0xf02010c01b035a 0x1ff43de8519005e) (w 0x15fc2f884230042 0x22c41f688d50036 0x3c00a800d003e 0x49439a85168037))) (q (q (w 0x307c2228110803f 0x139c063814b0c46 0x3400a8423000a 0x1fda006c00f0036) (w 0x3c00a889b0e66 0x2a1c1958abe8043 0x34303801506d2 0x26c15d80210032)) (q (w 0x110428f80d501e6 0x6c00a8423000a 0x1fda00cc00f001a 0x3400a88ab035a) (w 0xcc0064021801e 0x6600c8021005b 0x147c3f5873310b5 0x8600c801b002a)))) (q (q (q (w 0x3400a81ad10b9 0x1faa010c0210032 0x22200cc0210032 0x110401b851f01aa) (w 0x6400d80b1000a 0xb43db4021801e 0x202c002402f801e 0x25403c40338036)) (q (w 0x8f401580c30c16 0xac43188a1104ce 0x1b8c37d8743050e 0x6bc3cb86cb0ed2) (w 0xcac24a81690976 0x1f642a9807106e2 0x2a443f88d11136 0x2c4002859b005a))) (q (q (w 0x3400c81270be2 0x44409a800107da 0x6c01084230066 0x16007802f002a) (w 0x14431801f10b5 0x108c01080330222 0x3c006801b002a 0x1c6c031867c800b)) (q (w 0xf7c27c80cb065e 0x11c40d28347147a 0x361e883030a96 0x562578331135d) (w 0x6603680d314dd 0x4605882d50021 0x2e200cc0290031 0x12416780a5016a)))))))) (q (q (q (q (q (q (w 0x35c00c802704d6 0x6600880b1006e 0x2af2009c0cf0025 0x30c03d401b8276) (w 0x2af40a9401f8246 0x2f9c04888e90032 0x23e2010c00f000a 0x3f40ed80350356)) (q (w 0x6cc08981150a36 0xc24345872b0e92 0x10343ba876f0ee2 0x42a5857f0c26) (w 0x2354286888911b6 0xa7468c80ef0ffa 0x6c00f87df08f6 0x54c00988e701e2))) (q (q (w 0x23a400c804d0022 0x8400b8be70122 0x1ef2009c00f000a 0x33e4047401b8122) (w 0x1c2c36783310616 0xab40d58743152a 0x11dc233857f0522 0x25d41424021818e)) (q (w 0x1b3436889090e92 0x31c2bf802105d2 0xd43a48d0e8043 0x26fc380801d0522) (w 0x842048a55127a 0x2ec10f85490afe 0x29403d8955036a 0x9ac15d82cf03a6)))) (q (q (q (w 0x4058802712e6 0xfb4063888911b6 0x4c00388a10036 0x23a400c804d11aa) (w 0x3c002809117ce 0xb3c53081d0803b 0x7c03080b7014a 0x30c00e863500da)) (q (w 0x23a405684230022 0x7600280130122 0xa7423d80a10125 0x31c46a801d0fbe) (w 0x23a400c804d0036 0x140098be70122 0x270446a401d801e 0x31c23d829d001e))) (q (q (w 0x1f7c04989a90ee6 0x74004813b003e 0x23a400c804d0022 0x6c0098be70122) (w 0x1c6a004c00f000a 0x1b2009c665100a 0x2c403a806903ae 0x11bc09489608037)) (q (w 0x226c46287d907a2 0x1bfc1d3401d801e 0x7e30980bb0ede 0x86007811d1135) (w 0x2292013c099116d 0x1400488b50a3e 0x2e408080028053 0x146a001c0110186))))) (q (q (q (q (w 0x1dbc39584f1004a 0x90400a85b70c26 0x55c00187d30df2 0x152c2bf8337114e) (w 0x22b445588950a1a 0xa408380191166 0x3c004800117ce 0x95c01f8c728023)) (q (w 0x1400488a5066e 0x4742bf801e804b 0x1ecc3cf87b7053a 0x1a4c047401f801e) (w 0x114428d86f103b6 0x1dbc18586ff0e56 0x171c316840d0792 0x152c0628a030c26))) (q (q (w 0x14dc2bf80130a1a 0x21dc45c88bb0faa 0xcdc033801f0002 0x9400181070482) (w 0x2c400884e70802 0x1ca009c00f0012 0x1014151866f002e 0x1c6c3b986a30046)) (q (w 0x1ddc31685b70fee 0x5409989591352 0x1f6404980c5053a 0x904000887f11a2) (w 0x3c0338401020e 0x1dcc5f480b8802b 0xe9c4df89a902f2 0x2c42a5811d0176)))) (q (q (q (w 0x24a00bc57f07da 0x5c00a40238cce 0xcdc033801f0026 0x41c00182410162) (w 0x100400484e7004a 0x314c03940138022 0x1bc48381db011e 0x1a2c3958749022a)) (q (w 0x1dbc3b883090616 0x2ec309840d0eea 0x1ad43e88abf0a96 0x4c451889b0042) (w 0x9408380030482 0x2c400480110802 0x4600784e70002 0xdc064801b0015))) (q (q (w 0x1405888b50082 0x1be412088788017 0x6400188b31156 0x245f3800b020e) (w 0x4e00780110002 0x20d43f1805900cd 0x2447188d9001a 0x1400980110002)) (q (w 0xa74164400d801e 0x49400e87d9018a 0x1fc1e884f90e36 0x3408380030482) (w 0x4419f80130802 0x3c004800109ce 0xb6c08181108003 0x2f9c00580191152)))))) (q (q (q (q (w 0x2e00780010012 0x19a006c80b0011 0x2c000800903d2 0x16400388c28023) (w 0x1f0400880310fc6 0x2364467800d114a 0x3c002800b0002 0xcdc0818026801b)) (q (w 0x460008009001a 0xb6c23d8023112d 0x1ebc35a87d1157e 0xc00580111132) (w 0x177c00681070296 0x4600780010012 0x3c46281b90fad 0x1edc025821a8027))) (q (q (w 0x297a00ac00f0802 0x1f6445c847b018a 0x1c3ea401b801e 0xb6c00a801b0062) (w 0xc0a580110026 0x4005800d020e 0x21b4000c0090bbe 0x2f9c00c4003800a)) (q (w 0x140078003009a 0x24200803a8013 0x217a001c0010006 0x20d442d8337002e) (w 0x64435824b10ba 0x218c5f38861020e 0x14000800310da 0x1c42d4009801e)))) (w 0xfa4081885f10ba 0x218c436800905b6 0x3c00280030002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h51 h56 h58 h59 h64 h75 h76 h81 h91 h96 h115 h120 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720985 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3980,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1142 21),Z2117,(R u121 Z3143 121)⟩,⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1475 85),Z2354,Z3439⟩,⟨(R Z640 u5 5),Z1724,Z2478,Z3712⟩,⟨(R Z906 u20 20),(R u37 Z1909 37),(R u56 Z2765 56),Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4017 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u56 Z1191 56),(R Z2169 u122 122),(R Z3207 u122 122)⟩,⟨⟨Z395,Z4111,Z395,Z395⟩,Z1519,Z2375,Z3506⟩,⟨Z720,Z1758,Z2571,Z3762⟩,⟨(R u91 Z979 91),(R u37 Z1959 37),(R u56 Z2814 56),(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2261,Z3291⟩,⟨⟨Z469,Z4131,Z469,Z469⟩,Z1563,Z2400,Z3608⟩,⟨Z777,Z1819,(R u51 Z2617 51),Z3823⟩,⟨(R u21 Z1053 21),Z2009,(R (R u56 Z2885 56) u64 64),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4070 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1339 u122 122),Z2330,Z3331⟩,⟨⟨(R Z507 u76 76),Z4159,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1609,Z2428,Z3649⟩,⟨Z796,Z1870,Z2688,Z3863⟩,⟨(R u21 Z1086 21),Z2052,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3989,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),(R (R Z2140 u44 44) u58 58),Z3166⟩,⟨⟨Z331,Z4097,Z331,Z331⟩,(R u85 Z1488 85),Z2361,Z3454⟩,⟨Z648,Z1729,Z2487,Z3718⟩,⟨Z923,(R u37 Z1913 37),Z2770,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4022 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1214,(R (R (R Z2194 u11 11) u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z403,Z4115,Z403,Z403⟩,Z1533,Z2383,Z3524⟩,⟨Z740,(R u51 Z1771 51),Z2586,Z3776⟩,⟨Z1019,(R u37 Z1969 37),Z2852,(R (R Z3925 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4041,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u28 Z1291 28),(R Z2272 u76 76),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z475,Z4136,Z475,Z475⟩,(R Z1576 u27 27),Z2409,Z3613⟩,⟨Z784,(R Z1842 u44 44),Z2647,Z3829⟩,⟨(R u85 Z1062 85),(R u56 Z2019 56),(R u57 Z2926 57),Z3944⟩⟩,⟨⟨⟨Z183,(R Z4076 u96 96),Z183,Z183⟩,(R u91 (R u75 Z1384 75) 91),Z2336,Z3339⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4166,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R Z1630 u64 64),Z2437,Z3656⟩,⟨Z807,(R u101 Z1891 101),(R (R Z2696 u115 115) u120 120),Z3873⟩,⟨(R u85 Z1107 85),(R Z2061 u120 120),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1166 85),Z2147,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z336,Z4101,Z336,Z336⟩,Z1504,Z2367,Z3488⟩,⟨Z692,Z1737,Z2541,Z3724⟩,⟨Z927,(R u101 Z1934 101),Z2797,Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4026 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,(R Z2217 u123 123),Z3240⟩,⟨⟨(R u1 Z411 1),Z4121,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1545,Z2388,Z3559⟩,⟨(R u75 Z757 75),(R u51 Z1782 51),(R Z2592 u122 122),Z3783⟩,⟨(R Z1036 u92 92),(R u37 Z1974 37),(R u56 Z2869 56),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4047,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1305,(R u37 Z2287 37),Z3317⟩,⟨⟨Z491,Z4142,Z491,Z491⟩,Z1595,Z2415,Z3617⟩,⟨Z788,Z1852,(R u56 (R u51 Z2652 51) 56),Z3833⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u56 Z2028 56),(R u121 Z2939 121),Z3949⟩⟩,⟨⟨⟨Z262,Z4080,Z262,Z262⟩,(R u28 Z1410 28),Z2342,Z3375⟩,⟨(R u91 (R u75 Z558 75) 91),(R u37 (R u1 Z1677 1) 37),(R Z2457 u44 44),Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37),Z3877⟩,⟨(R u85 Z1111 85),(R u57 Z2074 57),(R u57 Z3106 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4006,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1170 85),(R Z2164 u122 122),Z3199⟩,⟨⟨Z363,Z4105,Z363,Z363⟩,Z1513,Z2371,Z3500⟩,⟨Z706,Z1753,(R Z2562 u58 58),Z3758⟩,⟨Z936,(R u101 Z1939 101),Z2806,Z3912⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4032 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1256 u27 27),Z2254,(R Z3259 u123 123)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4125,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R Z1550 u96 96),Z2392,Z3570⟩,⟨(R u75 Z767 75),(R Z1814 u115 115),(R u51 Z2606 51),Z3789⟩,⟨(R Z1041 u92 92),(R u101 Z1988 101),(R (R u56 Z2880 56) u64 64),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z150,(R Z4066 u96 96),Z150,Z150⟩,Z1331,(R u101 Z2313 101),Z3323⟩,⟨⟨Z503,Z4147,Z503,Z503⟩,Z1599,Z2420,Z3635⟩,⟨Z792,Z1866,(R u56 Z2659 56),Z3859⟩,⟨(R u21 Z1081 21),Z2042,(R u121 Z2943 121),Z3953⟩⟩,⟨⟨⟨Z287,Z4084,Z287,Z287⟩,(R u21 Z1449 21),Z2347,Z3432⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),(R (R Z2461 u44 44) u64 64),Z3689⟩,⟨Z883,Z1905,(R u101 (R u85 Z2745 85) 101),Z3881⟩,⟨(R u21 Z1131 21),(R u121 Z2096 121),(R u57 Z3118 57),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3981 u20 20),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1144 21),Z2124,(R u121 Z3144 121)⟩,⟨⟨(R Z298 u69 69),Z4092,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1481 85),Z2356,Z3446⟩,⟨(R Z643 u5 5),Z1726,Z2482,Z3713⟩,⟨Z920,(R u37 Z1910 37),(R u56 Z2766 56),Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4019 u20 20) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u56 Z1197 56),Z2170,(R Z3209 u122 122)⟩,⟨⟨Z399,Z4112,Z399,Z399⟩,Z1520,Z2376,Z3517⟩,⟨Z721,Z1760,Z2577,Z3763⟩,⟨(R (R Z985 u81 81) u115 115),(R u37 Z1960 37),(R u56 Z2815 56),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4038,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2263,Z3293⟩,⟨⟨Z471,Z4132,Z471,Z471⟩,Z1569,Z2401,Z3610⟩,⟨Z778,Z1825,(R (R u51 Z2618 51) u59 59),Z3826⟩,⟨(R u21 Z1057 21),Z2011,(R u57 Z2923 57),Z3940⟩⟩,⟨⟨⟨Z173,(R Z4071 u96 96),Z173,Z173⟩,(R (R Z1340 u92 92) u122 122),Z2332,Z3333⟩,⟨⟨(R Z509 u76 76),Z4160,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u28 Z1611 28),Z2430,Z3652⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),Z2689,Z3864⟩,⟨(R u85 Z1103 85),Z2055,Z3095,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),(R (R Z2141 u44 44) u58 58),Z3178⟩,⟨⟨Z333,Z4098,Z333,Z333⟩,Z1496,Z2362,Z3458⟩,⟨(R Z670 u69 69),Z1732,Z2488,Z3719⟩,⟨Z924,(R u37 Z1915 37),Z2771,Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4023 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1220,(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z404,Z4116,Z404,Z404⟩,Z1536,Z2385,Z3525⟩,⟨(R Z747 u11 11),(R u51 Z1773 51),(R Z2588 u122 122),Z3778⟩,⟨Z1022,(R u37 Z1970 37),(R (R Z2855 u115 115) u120 120),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4042,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1296,(R Z2274 u76 76),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z477,Z4138,Z477,Z477⟩,(R Z1578 u27 27),Z2411,Z3614⟩,⟨Z785,(R Z1843 u44 44),(R u56 (R u51 Z2648 51) 56),Z3830⟩,⟨(R u85 Z1066 85),Z2022,(R u57 Z2927 57),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z186,(R Z4077 u96 96),Z186,Z186⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2339,Z3341⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4167,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1659,Z2439,Z3658⟩,⟨Z812,(R u101 Z1892 101),Z2700,Z3874⟩,⟨(R u85 Z1108 85),Z2064,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1167 85),Z2150,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4102,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1507,Z2368,Z3491⟩,⟨Z694,Z1749,Z2547,Z3746⟩,⟨Z928,(R u101 Z1935 101),Z2798,Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4028 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1242 57),Z2250,Z3241⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4122,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1546,Z2389,Z3563⟩,⟨(R u75 Z761 75),(R u51 Z1785 51),(R Z2593 u122 122),Z3784⟩,⟨(R Z1037 u92 92),(R u101 Z1985 101),(R u56 Z2871 56),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4048,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R Z1313 u58 58),(R u37 Z2290 37),Z3318⟩,⟨⟨Z492,Z4143,Z492,Z492⟩,(R u91 Z1596 91),Z2416,Z3619⟩,⟨Z789,Z1859,(R u56 (R u51 Z2653 51) 56),Z3835⟩,⟨Z1076,(R u56 Z2030 56),(R u121 Z2940 121),Z3950⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4081,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 Z1413 28),Z2343,Z3380⟩,⟨(R (R u75 Z560 75) u76 76),(R u37 (R u1 Z1678 1) 37),(R (R Z2458 u44 44) u64 64),Z3666⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37),Z3878⟩,⟨(R u85 Z1112 85),(R u57 Z2076 57),(R u57 Z3111 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4011,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1171 85),(R Z2166 u122 122),Z3200⟩,⟨⟨Z365,Z4106,Z365,Z365⟩,Z1515,Z2372,Z3501⟩,⟨Z709,Z1754,(R Z2563 u58 58),Z3759⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1941 101),(R u56 (R u51 Z2811 51) 56),Z3915⟩⟩,⟨⟨⟨Z87,(R Z4033 u20 20),Z87,Z87⟩,(R u121 (R u91 Z1265 91) 121),Z2255,(R Z3260 u123 123)⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,Z1553,Z2394,Z3583⟩,⟨(R u75 Z768 75),(R Z1815 u115 115),(R u51 Z2607 51),Z3791⟩,⟨(R u21 Z1045 21),(R u101 Z1997 101),(R (R u56 Z2881 56) u64 64),(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z4067 u96 96),Z152,Z152⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2317 101),Z3325⟩,⟨⟨Z504,Z4156,Z504,Z504⟩,(R Z1603 u96 96),Z2424,Z3642⟩,⟨Z793,Z1867,Z2661,Z3860⟩,⟨(R u21 Z1082 21),Z2046,(R u121 Z2944 121),Z3955⟩⟩,⟨⟨⟨Z288,Z4085,Z288,Z288⟩,(R u21 Z1452 21),Z2348,Z3433⟩,⟨Z619,(R u101 (R u65 Z1704 65) 101),Z2462,Z3707⟩,⟨Z901,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101),Z3882⟩,⟨(R u21 Z1133 21),(R u121 Z2100 121),(R u121 Z3132 121),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3983,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1145 21),Z2135,Z3155⟩,⟨⟨(R Z322 u5 5),Z4093,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1482 85),Z2358,Z3449⟩,⟨Z645,Z1727,Z2483,Z3715⟩,⟨Z921,(R u37 Z1911 37),(R u56 Z2767 56),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4020 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 Z1202 56),(R (R Z2191 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨Z400,Z4113,Z400,Z400⟩,Z1521,Z2377,Z3519⟩,⟨Z723,Z1761,Z2580,Z3764⟩,⟨Z1016,(R u37 Z1961 37),(R u51 Z2823 51),(R (R Z3922 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1288,Z2266,Z3296⟩,⟨⟨Z472,Z4133,Z472,Z472⟩,Z1573,Z2402,Z3611⟩,⟨Z780,Z1831,(R (R u51 Z2619 51) u59 59),Z3827⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2016,(R u57 Z2924 57),Z3941⟩⟩,⟨⟨⟨Z177,(R Z4073 u96 96),Z177,Z177⟩,(R u91 (R u75 Z1379 75) 91),Z2333,Z3335⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4161,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,(R u28 Z1612 28),Z2432,Z3653⟩,⟨Z799,(R u101 Z1889 101),Z2693,Z3866⟩,⟨(R u85 Z1104 85),(R Z2058 u120 120),(R (R Z3099 u122 122) u123 123),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3993,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1158 85),(R Z2142 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,Z1500,Z2365,Z3467⟩,⟨Z671,Z1734,(R u57 (R u51 Z2490 51) 57),Z3721⟩,⟨Z925,(R u101 Z1932 101),Z2778,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4024 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1230 u96 96) u120 120),(R u75 Z2200 75),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,Z1543,Z2386,Z3543⟩,⟨(R Z749 u11 11),Z1774,(R Z2589 u122 122),Z3780⟩,⟨Z1028,(R u37 Z1971 37),(R u56 Z2862 56),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 Z1300 28),(R u37 Z2278 37),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z478,Z4139,Z478,Z478⟩,(R u91 Z1591 91),Z2413,Z3615⟩,⟨Z786,(R Z1844 u44 44),(R u51 Z2649 51),Z3831⟩,⟨(R u85 Z1068 85),(R u56 Z2023 56),(R u57 Z2928 57),Z3947⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4078 u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u28 Z1406 28),Z2340,Z3357⟩,⟨(R u75 Z556 75),(R u37 (R u1 Z1666 1) 37),Z2450,Z3661⟩,⟨Z818,(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨(R u85 Z1109 85),(R u57 Z2067 57),(R (R Z3103 u92 92) u123 123),Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4001,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1168 85),Z2156,Z3187⟩,⟨⟨Z353,Z4103,Z353,Z353⟩,Z1510,Z2369,Z3495⟩,⟨Z697,Z1750,Z2548,Z3752⟩,⟨Z929,(R u101 Z1936 101),(R Z2802 u120 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4029 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1245 57),Z2251,Z3253⟩,⟨⟨(R u65 Z441 65),Z4123,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1547 u96 96),Z2390,Z3566⟩,⟨(R u75 Z762 75),Z1787,(R u51 Z2600 51),Z3786⟩,⟨(R Z1039 u92 92),(R u101 Z1986 101),(R u56 Z2875 56),(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z1319,(R u37 Z2291 37),Z3321⟩,⟨⟨Z495,Z4145,Z495,Z495⟩,(R u91 Z1597 91),Z2417,Z3620⟩,⟨Z790,Z1864,(R u51 Z2655 51),Z3854⟩,⟨(R u21 Z1077 21),(R u56 Z2031 56),(R u121 Z2941 121),Z3951⟩⟩,⟨⟨⟨Z284,Z4082,Z284,Z284⟩,(R u28 (R (R Z1416 u20 20) u27 27) 28),Z2345,Z3388⟩,⟨(R u28 Z582 28),(R u101 (R u65 Z1692 65) 101),(R Z2459 u64 64),Z3668⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101),Z3879⟩,⟨Z1129,(R u57 Z2080 57),(R u57 Z3112 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1180,(R Z2167 u122 122),(R Z3205 u122 122)⟩,⟨⟨Z366,Z4108,Z366,Z366⟩,Z1516,Z2373,Z3503⟩,⟨Z718,Z1755,(R Z2565 u58 58),Z3760⟩,⟨(R u91 Z967 91),Z1957,(R u56 (R u51 Z2812 51) 56),Z3917⟩⟩,⟨⟨⟨Z88,(R Z4035 u96 96),Z88,Z88⟩,(R u121 Z1268 121),Z2257,(R Z3262 u123 123)⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,Z1557,Z2395,Z3593⟩,⟨(R u75 Z769 75),(R Z1817 u115 115),(R (R u51 Z2615 51) u59 59),Z3816⟩,⟨(R u21 Z1049 21),(R u101 Z1998 101),(R (R u56 Z2883 56) u64 64),(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z4068 u96 96),Z156,Z156⟩,(R (R Z1337 u92 92) u122 122),Z2325,Z3327⟩,⟨⟨Z505,Z4157,Z505,Z505⟩,(R u28 Z1607 28),Z2425,Z3644⟩,⟨Z794,Z1868,(R u56 Z2664 56),Z3861⟩,⟨(R u21 Z1083 21),Z2048,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3956⟩⟩,⟨⟨⟨Z290,Z4086,Z290,Z290⟩,(R u21 Z1462 21),Z2349,Z3434⟩,⟨Z621,Z1712,Z2464,Z3708⟩,⟨Z903,(R u37 Z1907 37),Z2753,Z3883⟩,⟨(R u21 Z1140 21),(R u121 Z2102 121),(R u121 Z3137 121),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3987 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1154,(R (R Z2138 u44 44) u58 58),Z3158⟩,⟨⟨(R Z323 u5 5),Z4094,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1487 85),Z2359,Z3452⟩,⟨Z647,Z1728,Z2485,Z3716⟩,⟨Z922,(R u37 Z1912 37),(R u56 Z2768 56),Z3897⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4021 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1203 u20 20),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3211⟩,⟨⟨Z401,Z4114,Z401,Z401⟩,Z1532,Z2382,Z3521⟩,⟨Z724,Z1765,Z2583,Z3775⟩,⟨Z1018,(R u37 Z1962 37),(R u51 Z2824 51),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 Z1290 28),(R Z2271 u76 76),Z3302⟩,⟨⟨Z474,Z4135,Z474,Z474⟩,(R Z1574 u27 27),Z2406,Z3612⟩,⟨Z783,(R Z1839 u44 44),(R (R u51 Z2620 51) u59 59),Z3828⟩,⟨(R u85 Z1060 85),(R u56 Z2017 56),(R u57 Z2925 57),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4074 u96 96),Z179,Z179⟩,(R u91 (R u75 Z1381 75) 91),Z2335,Z3337⟩,⟨⟨(R u75 Z551 75),Z4165,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u28 Z1617 28),Z2435,Z3654⟩,⟨Z805,(R u101 Z1890 101),(R (R Z2694 u115 115) u120 120),Z3868⟩,⟨(R u85 Z1106 85),(R Z2060 u120 120),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3963 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1159 85),(R (R Z2143 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z335,Z4100,Z335,Z335⟩,Z1501,Z2366,Z3475⟩,⟨Z681,Z1735,(R (R Z2537 u81 81) u115 115),Z3722⟩,⟨Z926,(R u101 Z1933 101),Z2796,Z3905⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4025 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1232 u96 96) u120 120),(R u75 Z2203 75),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z406,Z4119,Z406,Z406⟩,Z1544,Z2387,Z3550⟩,⟨(R u75 Z756 75),(R u51 Z1775 51),(R Z2591 u122 122),Z3782⟩,⟨Z1031,(R u37 Z1972 37),(R u56 Z2865 56),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u28 Z1302 28),(R u37 Z2285 37),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z479,Z4140,Z479,Z479⟩,(R u91 Z1592 91),Z2414,Z3616⟩,⟨Z787,Z1846,(R u51 Z2650 51),Z3832⟩,⟨(R u85 Z1073 85),(R u56 Z2025 56),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3948⟩⟩,⟨⟨⟨Z247,Z4079,Z247,Z247⟩,(R u28 Z1407 28),Z2341,Z3372⟩,⟨(R u91 (R u75 Z557 75) 91),(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R (R Z826 u76 76) u96 96),(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37),Z3876⟩,⟨(R u85 Z1110 85),(R u57 Z2070 57),Z3105,Z3969⟩⟩⟩,⟨⟨⟨⟨Z35,Z4005,Z35,Z35⟩,(R u85 Z1169 85),Z2158,Z3188⟩,⟨⟨Z360,Z4104,Z360,Z360⟩,Z1511,Z2370,Z3496⟩,⟨Z703,Z1752,Z2551,Z3756⟩,⟨(R Z932 u81 81),(R u101 Z1937 101),(R Z2803 u120 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4031 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1254 57),Z2252,(R Z3258 u123 123)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4124,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R Z1548 u96 96),Z2391,Z3569⟩,⟨(R u75 Z763 75),Z1796,(R u51 Z2604 51),Z3787⟩,⟨(R Z1040 u92 92),(R u101 Z1987 101),(R u56 Z2878 56),(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z146,(R Z4065 u96 96),Z146,Z146⟩,Z1320,(R u101 Z2311 101),Z3322⟩,⟨⟨Z502,Z4146,Z502,Z502⟩,(R u91 Z1598 91),Z2418,Z3632⟩,⟨Z791,Z1865,(R u56 Z2658 56),Z3858⟩,⟨(R u21 Z1080 21),Z2033,(R u121 Z2942 121),Z3952⟩⟩,⟨⟨⟨Z285,Z4083,Z285,Z285⟩,(R u28 (R (R Z1418 u20 20) u27 27) 28),Z2346,Z3390⟩,⟨(R (R Z587 u11 11) u44 44),(R u101 (R u65 Z1698 65) 101),(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3880⟩,⟨(R u21 Z1130 21),(R u121 Z2093 121),(R u57 Z3117 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4015,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R Z2168 u122 122),(R Z3206 u122 122)⟩,⟨⟨Z382,Z4109,Z382,Z382⟩,Z1518,Z2374,Z3505⟩,⟨Z719,Z1756,(R Z2567 u58 58),Z3761⟩,⟨(R u91 Z970 91),Z1958,(R u56 (R u51 Z2813 51) 56),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4036,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u121 Z1271 121),Z2260,(R Z3263 u123 123)⟩,⟨⟨Z463,Z4130,Z463,Z463⟩,Z1562,Z2399,Z3598⟩,⟨Z774,Z1818,(R (R u51 Z2616 51) u59 59),Z3817⟩,⟨(R u21 Z1050 21),(R u101 Z2000 101),(R (R u56 Z2884 56) u64 64),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4069 u96 96),Z159,Z159⟩,(R (R Z1338 u92 92) u122 122),Z2329,Z3328⟩,⟨⟨(R Z506 u76 76),Z4158,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1608,Z2427,Z3645⟩,⟨Z795,Z1869,Z2687,Z3862⟩,⟨(R u21 Z1085 21),Z2050,Z3052,Z3958⟩⟩,⟨⟨⟨Z291,Z4087,Z291,Z291⟩,Z1470,Z2353,Z3436⟩,⟨Z622,Z1723,Z2466,Z3710⟩,⟨(R Z904 u20 20),(R u37 Z1908 37),(R u56 Z2764 56),Z3884⟩,⟨(R u21 Z1141 21),Z2112,(R u121 Z3138 121),Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
