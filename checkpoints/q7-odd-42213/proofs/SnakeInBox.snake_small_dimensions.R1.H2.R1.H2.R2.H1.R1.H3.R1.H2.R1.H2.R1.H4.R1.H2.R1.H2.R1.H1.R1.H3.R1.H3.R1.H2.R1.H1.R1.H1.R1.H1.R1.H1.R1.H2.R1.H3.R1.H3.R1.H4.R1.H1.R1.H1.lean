import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2610774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552693194836) (lf 57349) (lf 57349)) (lf 8560118009301034123428) (lf 6107603027) (lf 132507191877809)) (node (lf 11610988677) (lf 97318390276241) (lf 6241869907) (lf 2089087)) (node (lf 10268893319) (lf 16845856923) (lf 17114587355) (lf 3227941)) (node (lf 14966546575) (lf 181425459019852) (lf 62129454243881) (lf 3309933))) (node (node (node (lf 9463472261) (lf 136355548954736) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 50583239688212) (lf 2056403)) (node (lf 7674638256168252850312) (lf 12550824083) (lf 53332555817045) (lf 1153061709118554334)) (node (lf 18143619768329) (lf 16980091061) (lf 141302345490649) (lf 3227955)) (node (lf 10805780625) (lf 15906480325) (lf 68727060930605) (lf 123154966773776))) (node (node (lf 4764917767) (lf 4228259887) (lf 51682885550102) (lf 8523849851)) (node (lf 46730922074131) (lf 846777897163456660) (lf 123709890928845) (lf 1157564759124345056)) (node (lf 155035032051730) (lf 4228259873) (lf 1892579) (lf 3227975)) (node (lf 12148088997) (lf 14027448519) (lf 69826572574823) (lf 139648178307096))) (node (node (lf 9739988966106397196292) (lf 1450033) (lf 136903762043093) (lf 68727664902204)) (node (lf 14295441557) (lf 16711622837) (lf 69825498701903) (lf 3293449)) (node (lf 12684894357) (lf 56630687948871) (lf 495453140528414790) (lf 3277149)) (node (lf 15503532199) (lf 12396644407632502292496) (lf 131407143362735) (lf 136351522422836)))) (node (node (node (node (lf 1106053) (lf 131955757547606) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 14430150867) (lf 8892402629997261095088)) (node (lf 113809185431687) (lf 1080961229026328744) (lf 4501428942933745877018) (lf 69827176546366)) (node (lf 118207768879239) (lf 8389107771) (lf 17114587343) (lf 3162407)) (node (lf 999903581619568782) (lf 14631420108) (lf 16712016103) (lf 3285391))) (node (node (node (lf 10000375941) (lf 139654620758136) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 119311307415701) (lf 1728691)) (node (lf 1812127763) (lf 29140480991253) (lf 68725987057749) (lf 1148555359906676926)) (node (lf 17593863946248) (lf 8523341883) (lf 141302345474265) (lf 3162431)) (node (lf 15100813465) (lf 8707854109071898083468) (lf 16980517101) (lf 138548129792016))) (node (node (lf 13355786375) (lf 7449600047) (lf 122610110881991) (lf 8523833403)) (node (lf 46732801155093) (lf 12819308695) (lf 15101305037) (lf 3187075)) (node (lf 1532059) (lf 4161241120) (lf 15906414757) (lf 3162443)) (node (lf 11611185285) (lf 14966972615) (lf 69826572574767) (lf 117659019165736))) (node (node (lf 92919001325703) (lf 7583703087) (lf 136903762043033) (lf 141304224768237)) (node (lf 12147925125) (lf 136901614182553) (lf 12913288357932669026382) (lf 3293461)) (node (lf 990895282853200020) (lf 1468229558850871302) (lf 131407277777095) (lf 3244383)) (node (lf 15503515783) (lf 132505178595473) (lf 1144045712428351662) (lf 1753174)))) (node (node (node (node (lf 1089541) (lf 126458870415456) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 14430134419) (lf 1007715)) (node (lf 13892706439) (lf 3959857203) (lf 14832853147) (lf 141304358985951)) (node (lf 14429642899) (lf 8389107757) (lf 53332690051105) (lf 3326247)) (node (lf 2214797329) (lf 7315529805) (lf 136904835915945) (lf 3219847))) (node (node (lf 13221666949) (lf 11611185293) (lf 990909030104334484) (lf 141303956185273)) (node (lf 10134659219) (lf 29140413874196) (lf 12839492374438441861196) (lf 141304358969585)) (node (lf 119309428007063) (lf 17114325179) (lf 9445746397716005191888) (lf 3350935)) (node (lf 29139809902597) (lf 7449747535) (lf 139104396091565) (lf 1245208))) (node (node (lf 13355901063) (lf 16040468655) (lf 118211661586583) (lf 16980598971)) (node (lf 10268876947) (lf 12819161239) (lf 16980353237) (lf 3252619)) (node (lf 10805797013) (lf 178126521466949) (lf 129757540286628) (lf 3293515)) (node (lf 56628003282983) (lf 16040714383) (lf 140203907735783) (lf 138549740404776))) (node (node (lf 92919001391241) (lf 7583703085) (lf 136904298930329) (lf 141304224653533)) (node (lf 1237015) (lf 4094124059) (lf 123710025162959) (lf 3293463)) (node (lf 12819112091) (lf 127008023044231) (lf 131407143297191) (lf 3342687)) (node (lf 216195324652584968) (lf 132506252353681) (lf 508967238281003056) (lf 2031736)))) (node (node (node (node (lf 2483200005) (lf 139653010145376) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 51132995510293) (lf 811059)) (node (lf 6493974569610265067656) (lf 12550840499) (lf 14698569883) (lf 141304358756543)) (node (lf 14429642887) (lf 139100906021045) (lf 53332622934048) (lf 3260715)) (node (lf 1297089471455625232) (lf 14027432133) (lf 136905372803241) (lf 98965710602256))) (node (node (lf 1543577607) (lf 15906218125) (lf 52232641372183) (lf 140754200363192)) (node (lf 14161240211) (lf 846777897163571364) (lf 15101305051) (lf 141304224751841)) (node (lf 7969714099905612644488) (lf 2089151) (lf 9445746397715736690848) (lf 3260741)) (node (lf 99517413531813) (lf 7449862223) (lf 15906480301) (lf 126454038577176))) (node (node (lf 22541666164743) (lf 12819226767) (lf 972895731106496662) (lf 1144052860663316666)) (node (lf 14295408787) (lf 104465954029718) (lf 53332690034775) (lf 3326211)) (node (lf 14832328853) (lf 13758931077) (lf 61029808365639) (lf 3293521)) (node (lf 1324114368627269638) (lf 53331750412305) (lf 140203907735727) (lf 117659824472116))) (node (node (lf 9731940485) (lf 91882494582086001678942224) (lf 1117015867454570648) (lf 1153060609606910140)) (node (lf 1252047976952643590) (lf 12685107355) (lf 15101321423) (lf 3293473)) (node (lf 14966841505) (lf 126458200121478) (lf 1071984270166769830) (lf 3178861)) (node (lf 468400752277356552) (lf 1080987069898670224) (lf 141303419363565) (lf 123159530176596))))) (node (node (node (node (node (lf 155653) (lf 139652204838996) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 5704933395) (lf 141303419314385)) (node (lf 13758472325) (lf 132503030833321) (lf 8255152219) (lf 69827243532351)) (node (lf 1253527) (lf 9224227824150620029082) (lf 140202699579599) (lf 3260709)) (node (lf 855771900466610318) (lf 1695949) (lf 66527500754985) (lf 3342701))) (node (node (node (lf 10000343173) (lf 138554572243056) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 119311307530437) (lf 2056371)) (node (lf 7674638256168252833928) (lf 1482805) (lf 68725987057755) (lf 1153061709118554302)) (node (lf 18143619751945) (lf 16980091053) (lf 141302345490641) (lf 3277107)) (node (lf 15100813465) (lf 13758931085) (lf 62129722466349) (lf 126453501706256))) (node (node (lf 4765048839) (lf 7449485359) (lf 122610110882003) (lf 8389615707)) (node (lf 46732801122323) (lf 12819308723) (lf 139103322218709) (lf 1157564758855909600)) (node (lf 155037179535378) (lf 4094042145) (lf 15906709701) (lf 3260743)) (node (lf 11342749829) (lf 14966989007) (lf 62129856897103) (lf 98967321215016))) (node (node (lf 9740061023700435124228) (lf 3288719401) (lf 119311441764505) (lf 68727664771132)) (node (lf 99516071190661) (lf 12416524441) (lf 69825364451415) (lf 3326217)) (node (lf 12684796045) (lf 56630151012359) (lf 495453140528414758) (lf 3293533)) (node (lf 127004935774343) (lf 12396716465226540220432) (lf 140203773255855) (lf 138550545711156)))) (node (node (node (node (lf 1204357) (lf 136353804124246) (lf 1204357) (lf 1204357)) (lf 385069) (lf 14698586323) (lf 9445818464107209818288)) (node (lf 11745239183) (lf 1080961229026295952) (lf 14967087323) (lf 69827176415294)) (node (lf 14429659287) (lf 68723570860085) (lf 9371954918371161194702) (lf 3211559)) (node (lf 999903581619536014) (lf 1679437) (lf 15638257833) (lf 3342703))) (node (node (node (lf 11074117765) (lf 139654889193596) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 990910679573217476) (lf 137454121795762)) (node (lf 3422740499) (lf 33538661720085) (lf 68725987057741) (lf 141304359002361)) (node (lf 17593863929864) (lf 8523341871) (lf 123709890961569) (lf 3211583)) (node (lf 15100813457) (lf 1695823) (lf 16175177933) (lf 139647641436176))) (node (node (lf 11208351879) (lf 4058562945784431820814) (lf 122610110881943) (lf 13946306041455445753914)) (node (lf 46732801122309) (lf 12416508055) (lf 16980386013) (lf 3195139)) (node (lf 1794203) (lf 4161142816) (lf 129757943185604) (lf 3195211)) (node (lf 12148056197) (lf 16040714439) (lf 69826438291535) (lf 123156577386536))) (node (node (lf 84122371432581) (lf 3288703017) (lf 136904298930389) (lf 141304224768221)) (node (lf 14295408773) (lf 1116994424494424216) (lf 123710025195735) (lf 3326229)) (node (lf 990895282853200012) (lf 127008023109831) (lf 131407277777063) (lf 3277151)) (node (lf 1035923583082487942) (lf 132506252353741) (lf 1974385) (lf 1835104)))) (node (node (node (node (lf 1409359877) (lf 131956428636256) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 14698569875) (lf 1007699)) (node (lf 13892968591) (lf 3557187603) (lf 14967070931) (lf 141304358985919)) (node (lf 1237127) (lf 68723570810925) (lf 53332689952801) (lf 3162411)) (node (lf 53328528744465) (lf 6241755205) (lf 16712081641) (lf 3277179))) (node (node (lf 13221798021) (lf 15906218149) (lf 990910679573102740) (lf 141303956054201)) (node (lf 10403094675) (lf 32988905898004) (lf 12839492372788973043788) (lf 141304358969569)) (node (lf 119309428007061) (lf 17114325179) (lf 8302034753247350751392) (lf 3178821)) (node (lf 29140078338053) (lf 6375989319) (lf 132507057627309) (lf 116558433779736))) (node (node (lf 13356032135) (lf 12819226791) (lf 122609976533143) (lf 17114816731)) (node (lf 99516071190675) (lf 104465954128038) (lf 16980353229) (lf 3260675)) (node (lf 12684894363) (lf 178125984538628) (lf 129757942939812) (lf 3342667)) (node (lf 56627600613383) (lf 8781650092566125265038) (lf 132507192058063) (lf 139649252048936))) (node (node (lf 756688309476966532) (lf 3288670225) (lf 1117015867454570708) (lf 141304224653501)) (node (lf 47830433718291) (lf 4228341811) (lf 140202833862871) (lf 3326231)) (node (lf 10805764239) (lf 126458200178887) (lf 1071984270166999238) (lf 3162467)) (node (lf 468400752277372964) (lf 1080987069898670284) (lf 508967238280806448) (lf 2064508)))) (node (node (node (node (lf 4630683653) (lf 131956831289446) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 50583239802948) (lf 679987)) (node (lf 7674566190327676371080) (lf 12148170899) (lf 16846119067) (lf 140204578824415)) (node (lf 1253401) (lf 16980091067) (lf 53332622835744) (lf 3309867)) (node (lf 1319065) (lf 14832771277) (lf 1117024664621465768) (lf 1179664))) (node (node (lf 2617319431) (lf 8707709976289488437388) (lf 51682885648454) (lf 140754200232120)) (node (lf 7748434236364146507923) (lf 846777897163571348) (lf 139103053766869) (lf 141304224686305)) (node (lf 7969822190145161576596) (lf 17114325167) (lf 9445746396616225063072) (lf 3293509)) (node (lf 95119098552453) (lf 6375989263) (lf 139104127393965) (lf 131951596797976))) (node (node (lf 13745036271621) (lf 16040583343) (lf 999917878962077846) (lf 2072701)) (node (lf 117110136283283) (lf 104465551376534) (lf 69825498701915) (lf 3350935)) (node (lf 12684845197) (lf 14295801989) (lf 61029808365607) (lf 3178845)) (node (lf 11745435815) (lf 62128917192781) (lf 132507191861423) (lf 123157382692916))) (node (node (lf 95117487743109) (lf 97318524493969) (lf 1117015867454554264) (lf 1153060609606779068)) (node (lf 10268893331) (lf 16845873339) (lf 17114603743) (lf 3326241)) (node (lf 10403111055) (lf 647245) (lf 1071983720075411622) (lf 3195245)) (node (lf 101716168335525) (lf 1080987069898653840) (lf 132507192107217) (lf 126458065109076))))) (node (node (node (node (node (lf 155655) (lf 123159664394326) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 6107619411) (lf 9445818464107210014928)) (node (lf 13758734477) (lf 132503030833297) (lf 6376087635) (lf 69826438225983)) (node (lf 14429659287) (lf 1548349) (lf 14967038159) (lf 3309861)) (node (lf 999887088542466190) (lf 1794253) (lf 66528037642281) (lf 3211631))) (node (node (node (lf 11074084997) (lf 139654083887216) (lf 11074084997) (lf 11074084997)) (lf 4094009357) (lf 117112149942421) (lf 1859795)) (node (lf 1543675923) (lf 33538661834789) (lf 68725718605909) (lf 1153061709118423230)) (node (lf 17593863946260) (lf 1135011022429913260) (lf 141302345490593) (lf 3309875)) (node (lf 15100813457) (lf 15906611405) (lf 1639371844329504812) (lf 131951059927056))) (node (node (lf 10134560903) (lf 4228243495) (lf 119311441748167) (lf 8389615675)) (node (lf 29138736029701) (lf 12416606375) (lf 15101305045) (lf 1157563659344281824)) (node (lf 155037179789339) (lf 34088887386144) (lf 15906709669) (lf 3293511)) (node (lf 99517413499013) (lf 16040730831) (lf 62129856897071) (lf 1376296))) (node (node (lf 84122371432583) (lf 62125695688745) (lf 136904298930391) (lf 563017030879117372)) (node (lf 117108257235077) (lf 16711622825) (lf 69825364418639) (lf 3178773)) (node (lf 846764701211852940) (lf 56630687883271) (lf 468430992672604198) (lf 3342685)) (node (lf 11745419399) (lf 132506252353743) (lf 1080995317645164718) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 483373) (lf 14295916691) (lf 9445818464106941382832)) (node (lf 13892722831) (lf 1080961228892078224) (lf 14832853203) (lf 69826371108926)) (node (lf 1237139) (lf 4094074925) (lf 1843297) (lf 3227943)) (node (lf 999903581216882830) (lf 5436448837) (lf 136905372803303) (lf 3252619))) (node (node (lf 13221601413) (lf 15906250925) (lf 990910679573217428) (lf 2039929)) (node (lf 5570224147) (lf 32988906012708) (lf 68725718556749) (lf 141304359002353)) (node (lf 88520954929301) (lf 1432213954964701230) (lf 141302345441489) (lf 3277119)) (node (lf 1351717) (lf 5436465223) (lf 16175177901) (lf 92369177608216))) (node (node (lf 13355835527) (lf 11879702695) (lf 119311441649815) (lf 17114833147)) (node (lf 10182836929063844724740) (lf 12819259559) (lf 139103053717709) (lf 3219847)) (node (lf 12550627475) (lf 4026925088) (lf 129757943185572) (lf 3244363)) (node (lf 810742502202318980) (lf 13893165199) (lf 69826438291503) (lf 131952670539816))) (node (node (lf 92918464454789) (lf 62125695672361) (lf 123709622493337) (lf 139105067180253)) (node (lf 14295670933) (lf 4228358203) (lf 140202833862875) (lf 3211543)) (node (lf 990895282450497676) (lf 118211393151111) (lf 128108608413863) (lf 3293535)) (node (lf 1384489) (lf 123709085556881) (lf 62129856946225) (lf 1884262)))) (node (node (node (node (lf 2483101701) (lf 136354475212896) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 981902380739747986) (lf 1007667)) (node (lf 927837190414786694) (lf 1378133375302656018) (lf 16846151899) (lf 141304358887647)) (node (lf 14429642887) (lf 11658900734477227950124) (lf 53332622934096) (lf 3195179)) (node (lf 6509830169) (lf 7315497029) (lf 16175145129) (lf 83572547584016))) (node (node (lf 7231862348606289805445) (lf 12684992653) (lf 1761367) (lf 136904835801273)) (node (lf 14161191059) (lf 103916265447589) (lf 123709890978005) (lf 141304358904033)) (node (lf 119309428072601) (lf 1564847) (lf 9445746397716005191840) (lf 3195205)) (node (lf 1315075283132653572) (lf 7449731143) (lf 16980484301) (lf 117657945423896))) (node (node (lf 7305658333200028598407) (lf 11745419407) (lf 999917878962176198) (lf 17114816699)) (node (lf 117108257235091) (lf 104465954128022) (lf 9298167940976811344076) (lf 3293443)) (node (lf 14832378011) (lf 14295867589) (lf 1892455) (lf 3178833)) (node (lf 1324083581899038726) (lf 1712209) (lf 132507192058031) (lf 1474612))) (node (node (lf 756688309946753158) (lf 7583703081) (lf 1008925627905638552) (lf 139104127525053)) (node (lf 47830433718279) (lf 4501284810151336230938) (lf 15101321431) (lf 3162395)) (node (lf 14966595735) (lf 117661570228358) (lf 1071984270166999206) (lf 3228003)) (node (lf 468396903785332744) (lf 1008921229322190992) (lf 508967238012370992) (lf 2080894)))) (node (node (node (node (lf 4630814725) (lf 138553901154406) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 50583239802900) (lf 67076786634802)) (node (lf 7674638247921714299016) (lf 1532083) (lf 9224371956933029675162) (lf 140204578824383)) (node (lf 18143619768341) (lf 12685058221) (lf 53332488618016) (lf 3326251)) (node (lf 1319057) (lf 15906513101) (lf 1941613) (lf 116557896908816))) (node (node (lf 4764803079) (lf 1433647) (lf 51682885648406) (lf 136904768684216)) (node (lf 1220629) (lf 828761849185206420) (lf 14832853205) (lf 141303956250849)) (node (lf 7969822190145161576584) (lf 4228358193) (lf 1859683) (lf 3342661)) (node (lf 11611218085) (lf 7449731087) (lf 1135039063399170220) (lf 136349643374616))) (node (node (lf 22541666164741) (lf 16040452239) (lf 999917328870719638) (lf 68727731888189)) (node (lf 10268876933) (lf 12416622761) (lf 53332690001999) (lf 3178761)) (node (lf 14832328845) (lf 116561924366468) (lf 56631493189671) (lf 3195229)) (node (lf 127005338443943) (lf 53331750395921) (lf 140203773452495) (lf 126455917625396))) (node (node (lf 11611021453) (lf 132503030849705) (lf 1794139) (lf 1139548160517701820)) (node (lf 10268893331) (lf 16845889723) (lf 140202699612375) (lf 3178789)) (node (lf 14966546583) (lf 745549) (lf 1908841) (lf 3244397)) (node (lf 97318121824393) (lf 1728595) (lf 132507192107185) (lf 131955623329876))))) (node (node (node (node (node (lf 141838207991812) (lf 126458199326806) (lf 141838207991812) (lf 141838207991812)) (lf 8560118009301034123400) (lf 5839151123) (lf 9445818464107210014896)) (node (lf 9731956871) (lf 132503030800529) (lf 8255168603) (lf 69827176546398)) (node (lf 10268893319) (lf 4094124085) (lf 17114587351) (lf 3326245)) (node (lf 999903581619568790) (lf 1794255) (lf 16175145191) (lf 3244399))) (node (node (node (lf 13221568645) (lf 138555109113976) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 121510599237829) (lf 1859763)) (node (lf 3422724115) (lf 33538661834773) (lf 53332555767885) (lf 1153061708313116862)) (node (lf 13745371906056) (lf 1564735) (lf 123709890961617) (lf 3277117)) (node (lf 10805780625) (lf 15906480269) (lf 1639378441399271468) (lf 136349106503696))) (node (node (lf 11208302727) (lf 7449468967) (lf 119311441748119) (lf 8523833435)) (node (lf 46730922074117) (lf 12819308711) (lf 139103322218701) (lf 3162371)) (node (lf 1269907) (lf 4161241136) (lf 15637979301) (lf 3342663)) (node (lf 12148121765) (lf 14027448463) (lf 69826572574799) (lf 116559507521576))) (node (node (lf 92918464454791) (lf 3288719377) (lf 123709622509721) (lf 68726725247036)) (node (lf 117110136316053) (lf 16711622809) (lf 12913153249393756520526) (lf 3277077)) (node (lf 990879889287708812) (lf 1468220762757849094) (lf 495453140528185382) (lf 3211615)) (node (lf 15503581351) (lf 123709085573265) (lf 1144046262788145326) (lf 1736788)))) (node (node (node (node (lf 9798992004) (lf 139652339056726) (lf 9798992004) (lf 9798992004)) (lf 163831125229612) (lf 14698602707) (lf 9445818463007429755056)) (node (lf 11745222791) (lf 1466419) (lf 16846135515) (lf 141304358985967)) (node (lf 14429642899) (lf 8389107765) (lf 53332690051153) (lf 3309863)) (node (lf 1318945) (lf 6241787981) (lf 132506789404841) (lf 3187075))) (node (node (lf 11074183301) (lf 12684992677) (lf 972894631594852500) (lf 141303956185305)) (node (lf 3025491222364862709779) (lf 32988906012692) (lf 12839366271999406669900) (lf 141304359002337)) (node (lf 119307280507029) (lf 1564859) (lf 141302345441441) (lf 3326271)) (node (lf 29140078370853) (lf 6376005711) (lf 139104396091597) (lf 98966247473176))) (node (node (lf 11208417415) (lf 12819243183) (lf 122609976631495) (lf 16980599003)) (node (lf 10182981044251920580612) (lf 12013854871) (lf 14832804045) (lf 3227907)) (node (lf 14698111123) (lf 1613893) (lf 127558517031076) (lf 3260747)) (node (lf 1368103) (lf 16040845519) (lf 13503521126143398363182) (lf 136350717116456))) (node (node (lf 92919001325701) (lf 3288702993) (lf 136903762026649) (lf 139105067180221)) (node (lf 117110136283269) (lf 4094124083) (lf 15101321435) (lf 3277079)) (node (lf 990895282853150860) (lf 127007486173319) (lf 127008828350631) (lf 3318163)) (node (lf 26940786647049) (lf 132505178579089) (lf 508967238281003088) (lf 1966192)))) (node (node (node (node (lf 4630585349) (lf 138553498501216) (lf 4630585349) (lf 4630585349)) (lf 12483674284) (lf 1744981) (lf 811091)) (node (lf 44532435656713) (lf 1482931) (lf 14967070875) (lf 141304358887615)) (node (lf 1761431) (lf 12685107381) (lf 436900847076114464) (lf 3244331)) (node (lf 6509830161) (lf 7315628109) (lf 16712016041) (lf 92368640737296))) (node (node (lf 1105927) (lf 15906349229) (lf 52232641470535) (lf 140754200363224)) (node (lf 14161207443) (lf 101716973625493) (lf 139103322218715) (lf 141304224751857)) (node (lf 6789122479188201341064) (lf 17114325167) (lf 9445746397716005126304) (lf 3227973)) (node (lf 1315079681447600132) (lf 5302181903) (lf 16980484269) (lf 123155503644696))) (node (node (lf 1122313) (lf 16040452263) (lf 999917878962176150) (lf 16846119099)) (node (lf 12147925139) (lf 101167016493206) (lf 1826911) (lf 3318163)) (node (lf 12684845205) (lf 117111747289221) (lf 61029942616135) (lf 3211601)) (node (lf 1324114368224616454) (lf 62128917192783) (lf 140203907735759) (lf 116560312827956))) (node (node (lf 756688309946753156) (lf 7583703057) (lf 1117012018962530456) (lf 1153060609606910172)) (node (lf 1252013892092182534) (lf 12819341499) (lf 140202833862863) (lf 3244315)) (node (lf 14966595727) (lf 126457663250566) (lf 1044962122311188646) (lf 3309923)) (node (lf 468400752277372936) (lf 1080978823360118928) (lf 508966138500743216) (lf 117661971955796)))) (node (node (node (node (lf 2508919334607006007301) (lf 139653412798566) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7315267629) (lf 46734747664404) (lf 2056419)) (node (lf 7674638256168252850316) (lf 1466515) (lf 1810525) (lf 140203773386943)) (node (lf 13745439023113) (lf 139100905971885) (lf 123710025212121) (lf 3211569)) (node (lf 1843361) (lf 14832738501) (lf 68727060930637) (lf 117657408552976))) (node (node (lf 2617434119) (lf 3288719399) (lf 47834259308566) (lf 2056315)) (node (lf 29138736029715) (lf 846776247694688404) (lf 16980353243) (lf 1157564759124410608)) (node (lf 7969822190145161560200) (lf 4228358177) (lf 23757373539) (lf 3162439)) (node (lf 99517145063557) (lf 4058707078566841466894) (lf 1957999) (lf 138548666662936))) (node (node (lf 22541666230281) (lf 8781505959783715618958) (lf 123709622509781) (lf 68727664902236)) (node (lf 12147957909) (lf 12416622745) (lf 69825498701911) (lf 3211529)) (node (lf 14832607387) (lf 1630279) (lf 61029808136231) (lf 3244381)) (node (lf 11342766215) (lf 62128917192721) (lf 140203773452463) (lf 131953475846196))) (node (node (lf 13758505101) (lf 132503030849681) (lf 6376104027) (lf 1153060608667254972)) (node (lf 118207768879251) (lf 12550824091) (lf 14967070935) (lf 3195173)) (node (lf 12819062927) (lf 745551) (lf 66528037642343) (lf 3260781)) (node (lf 6789194545579406164104) (lf 5839167571) (lf 141303419363537) (lf 136353669906516))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b61b084dd0875 0x492417c4d10cf9 0xa5c16a48318192 0x3a40df82c09067) (w 0x20de320868a906b 0x59241cc3ff0879 0x106a41dc22f0462 0x1a2a41ec65f0c26)) (q (w 0x324157483f8c26 0x210e28184549083 0x21161d1839f02d9 0x211e02c805d000d) (w 0x15d2424c25d0129 0x1704344484b8c4e 0x213e31086a0909b 0x193c428c5a90ced))) (q (q (w 0x13e4277838890a7 0x215e30d843c90ab 0x10b242cc0d9001d 0x217633b885b8c42) (w 0x107242fc64d0ced 0x41422b486187fe 0x34c071800e90c7 0x219e080800e90cb)) (q (w 0x16a43f1486981f6 0x11bc3f3486b8fbe 0x1faa436c7b10fe2 0x21c63f8886f88e2) (w 0x1e443a548738f62 0x1dfe3c4877e90eb 0x4e243bc64d0cf5 0xc7c33d48798346)))) (q (q (q (w 0x85a43dc6af0c9a 0x11b43f3487d8676 0x1aac31b487f8fd6 0x220e2bf85f49103) (w 0x22163f584670fd1 0xb52443c33905b1 0x13d422b48898672 0x223630986869117)) (q (w 0x193433c488f8876 0x224e14b88889123 0x3da44ac6af10ed 0x66c0c148978dda) (w 0x226e0cd81849133 0x127c44ec59d0cf9 0x22862d4867e913f 0x19e236bc6d70de1))) (q (q (w 0x1dbc3a846f18c46 0x228e10783810e36 0x223a452c0db001d 0x19ea1dbc3b7077a) (w 0x1c721dec49f060a 0x10b238ec20f0db6 0x77c16c48a78812 0x22ae190867a9153)) (q (w 0xd2a456c651042d 0x66c09c48af864e 0x22ce268842c9163 0x12f445ac4cf0711) (w 0xb7c17187c2916f 0x1bce36d86f29173 0x8a410b48bb81ee 0x134c2d7867e917b))))) (q (q (q (q (w 0x23061ff841e917f 0xb62461c3210575 0xcc410b48c583b6 0x231e35586388663) (w 0xb5a464c6470d15 0x12fc1c448cb8c52 0x233e30d841e919b 0x1a3238dc71b041d)) (q (w 0x132c45548d18b82 0x104c0a7849c91a7 0x16c4141860e829f 0x230e14b88c291ab) (w 0x229246bc35b001d 0x16742a648a581de 0x236e0c7834c91b3 0x198a46ec49f0cc5))) (q (q (w 0xe742a548df8c82 0x238e1f988e18732 0x239617382e10f5d 0xe24473c3550855) (w 0x237a475c66b11d3 0x125c28548ed861e 0x62c0c183c9092f 0x18ac335842c91df)) (q (w 0x23ce32b862a91e3 0x3a47ac61b055d 0x115c01888f78162 0x123c24a842b085a) (w 0xc3c33148f98812 0x1e1247ec7bf11f7 0x173c47fc38110ea 0x10ea481c32b1203)))) (q (q (q (w 0xb1c353490589be 0x242632686a0920f 0x1c5c485c78d0d9d 0xd3c2a5490d800e) (w 0x153c11985bc921f 0x8cc10449118a96 0x85a489c5bd045a 0x16742fb4915863e)) (q (w 0x245618c8914922f 0x242c3a649198576 0x1982485c381000e 0x1b3444b491b8b3a) (w 0x1962366c0070d96 0xa7c31582d505fa 0x24761808658912f 0xb5248fc6230d51))) (q (q (w 0x248614f862b0d26 0x2442491c30f0cc1 0x434007492586b6 0x24a614b82bc924f) (w 0x1272495c3ff1209 0x12fc24e492d8296 0x16d42a6492f8296 0xa84328862a9263)) (q (w 0x24ce03f809a8543 0x24d618d8323042d 0x1b6249bc4d31199 0xa6c05d46d98db6) (w 0x236646c865e8db7 0x24e6315863f0cbd 0x85a49dc59d0cbd 0xaf415d832f045e)))))) (q (q (q (q (q (w 0x3a49ec2971066 0x2506074893f81ae 0x1ebc47282970576 0x18aa4a1c305061e) (w 0x243c20d4945853a 0x1b243998352921f 0x25261c08749128f 0x85a4a5c63f0d15)) (q (w 0x190432f494d853a 0x25460d6854e929f 0x18da4a9c64f0c55 0xd3c2a7495588ea) (w 0x25662da838892af 0xd32472c8e50c71 0x65428c495b84ea 0xf042d9838892bb))) (q (q (w 0x18124afc60d0c0e 0x18da4b0c60d045a 0x18da224c6a70892 0x6541a4496388c2) (w 0xb1c2244965861e 0xc3c1a444498c72 0xdd41e4890692cf 0x15c402984490c72)) (q (w 0xf241ba44498ada 0x25a632a8216920f 0x25ae0ca830f0699 0x18aa4b6c5a10cc1) (w 0x63421d83fd123a 0xd7c1ba83870792 0xb141ba83cd0cb6 0x14c26f82c70596)))) (q (q (q (w 0x24763fa87e90ade 0x15b448e89630fcd 0xf7c28d491d8892 0x24742b6863892df) (w 0x1b443678006923b 0x18540d688d892e3 0x12a418782af0566 0x1ec4064856f0ada)) (q (w 0x10724b9c91d11b3 0x2ea4bac2b10c36 0x65409549778936 0x25ee109865892f3) (w 0xd7431581cd070a 0x152c01982c505c2 0x190432f859d0a9a 0xb843f2497d8cb6))) (q (q (w 0x25f6254841712fa 0x25f24bfc149030d 0x143431b8475088a 0x7844b984170ade) (w 0x18e42b68449123a 0xe641ae491d8ada 0x25f620788f292e7 0xcc0e649818712)) (q (w 0x261638e878a9307 0x197a4c3c0f10249 0x1de42d24989872a 0xe043a486c91317) (w 0x24fe017893e931b 0x79c4c7c94d05a9 0xd741c288969323 0x152c2a68033001e))))) (q (q (q (q (w 0x264e14b82b8912f 0x264414e82fd0c55 0x85a4cac1e7042e 0x111444b499783ba) (w 0x1a2244bc63d089a 0x24341074999864e 0x266e0e38992921b 0x225e02982e1112d)) (q (w 0x7c24cec2e11251 0x1fbc3cd827500be 0x954126809d0f8a 0x225c32a86b1042e) (w 0xa6c1cc83a30c56 0x3c1ae80730822 0xcc0d681c1038e 0x14c0e7854b0a9a))) (q (q (w 0x104414d8938912f 0x167402981cb001e 0xd74018899c9273 0x225c49c854f0742) (w 0x3244ba48978cb6 0x10840d689569273 0xaba4abc0c91272 0xc3c06489758c2a)) (q (w 0x2686254899f91f6 0x15bc2b688970faa 0x247425484170f62 0x268e38b820e912f) (w 0x269620e86130cbd 0xe024d3c1e10f89 0xc5c10b49a98e9a 0x184c33149ab863a)))) (q (q (q (w 0xafa4d7c41b135b 0x24b24d8c8ab0c46 0xa82496c6530a02 0x6f400782170822) (w 0x8bc0e642a18386 0xe7c33f82b51367 0x105c2a5803306ba 0xb1431541fb83f6)) (q (w 0x7ec2da83890c9e 0x15b431b84450c72 0xac20fdc36b0ade 0xd3c3ea80c9119e) (w 0x15bc2b682e10a96 0x152a4dac7b1035a 0x25624dbc00f0066 0x26d4334862b081e))) (q (q (w 0x7ec1b5856f058a 0xa7c0e4800e936b 0x22bc16a49b9932a 0x6544dc87c504ea) (w 0x26e60128072915f 0x22ba4ddc2770695 0x26d431e844d088a 0x14c2b6856f0f62)) (q (w 0x22be11782ba888b 0x7ec35b84450fdd 0x15bc02982a083f7 0xac20fdc1fb03ba) (w 0x19a42a642a18192 0x1f411d44458c56 0x24c64988388936b 0x264a4dec3df0f35))))))) (q (q (q (q (q (q (w 0x16dc33e49bf85c2 0x270e20789309383 0x20ca498c64f1261 0x16dc2a649c585c2) (w 0x27261a7841e938f 0x24c616289310c55 0x15b449889c71329 0x1112498c36b0ade)) (q (w 0x111631b863d058a 0x270c222844d1261 0x11161b5856f0ada 0x1112498c6150d15) (w 0x1b1c00341fb83f6 0x7ec3f944458d92 0x24fc15d41fb912e 0xa5c17089ab137e))) (q (q (w 0x1b3c423812a8d93 0x1d361c0874d0da2 0x1b1e00389470d8d 0x218244bc0f10881) (w 0x248249fc4a90192 0xbc00780b50162 0xa5c17089bf0576 0xa5c17088889243)) (q (w 0x2dc2498414928f 0xb444b4862b0d52 0x2f44ce822f128e 0x105c14b8921083a) (w 0x251e25485189243 0x14c0f389210fa9 0x12a41ff856f0ae2 0x1b260f386c89243)))) (q (q (q (w 0x241402989210fca 0x248649f83ff06be 0x1f6449fc0530d91 0x1fcc48e892111b2) (w 0x255a46cc7b103f6 0x1d32490c56f0ada 0xa84149843b09ba 0x1f4c20f834f12a2)) (q (w 0x1aac2b7856d03c2 0xffc49084a1094e 0x24141af80c9032a 0xe223a6c35f07fe) (w 0x1d343f449218296 0x1d3436487d48e9b 0x1ec40fd88d900a6 0x1d3632686a28d93))) (q (q (w 0x105c0fd86c912a9 0x19ea0fdc56d0a1a 0xca44c246c9926a 0x1a1c34582490b9e) (w 0x2546062812a91b3 0x1b443678007108e 0x6543ea820f0e2e 0x85c10c87c50d9f)) (q (w 0x18ac194832b0ca2 0xff4203883f01ea 0xd7c26f843b0882 0x18e416282e10ade) (w 0x1d343fa87b10ada 0x15b431c81e7058e 0x1fa2368c1e10ae2 0x1b443f3871788c2))))) (q (q (q (q (w 0x1b462b6863703f6 0x115a0fdc1fb0fcd 0xb2c3f488478812 0x1c5c4abc56d0c7a) (w 0x1b3a38bc4d709be 0x241441f83290656 0x2652367c0f501e6 0x11041fe86cf0432)) (q (w 0x1f142b7835f120a 0x1b3e1af889703c2 0x261610b86691289 0x18cc23086cf0fd1) (w 0x1ec436881fb0e2e 0x6340a888f08d9f 0xd7c48283fd0316 0x10d41ba83c9079a))) (q (q (w 0x18ac32788ea8e2f 0x255c3f483c9089e 0x7ec2b780530e2e 0xb1416382cb0da2) (w 0x1fd42b686cf0c7a 0x1fd2227c6d10d56 0x103446b46cf8d56 0x2294268842d0866)) (q (w 0xa5c48c471780a6 0x229438b863303ce 0x1b440fd844f00a6 0x1b460e5800e889f) (w 0x63238bc35b0a9d 0xce435448eb82a6 0x246a48cc4d711e3 0x135c22b4957861e)))) (q (q (q (w 0x270e0298374937f 0xd224e5c14702d1 0x9dc1a649cd864e 0x274603e809e939f) (w 0x274e15786150cc5 0xb5237ac78f0de9 0xa1404f49d5851e 0x27661ad843293af)) (q (w 0x239a4edc44f0fe5 0x23e41c48519093e 0xb1422b862b09ae 0x1184204863d0596) (w 0x15bc2b6805306d6 0x239e3d8819503f6 0xf2434884950a15 0x3c059818c8d23))) (q (q (w 0x2ce029842d0062 0x10aa47cc30f11b9 0xb2c16388f90166 0x1a4c32c40b38c7a) (w 0x18844ca82d50426 0x18cc4c386938c46 0x18840ca856f0166 0xe1c28686910c7e)) (q (w 0x276c47389c3079a 0x15b43d8844f03f6 0x10c41ad89268167 0x18fc3318621093e) (w 0x5540c548f9861e 0x18cc163842d031a 0x2cc05e88f90d26 0x1a444e18387079a)))))) (q (q (q (q (q (w 0x15bc029850d0c42 0x239c4ed81fb089e 0x18ac21189108167 0x1aa416382cd0c7a) (w 0x1eaa348c50d0d82 0xc9c139818b033a 0x3a47cc349069a 0x43404f80a10042)) (q (w 0x1eac13088f9033a 0xc3c3e9834d04e6 0x246c30448f9832a 0x654187834d04c2) (w 0x113c36088f90c82 0xf241e083cd0a1a 0x14c2b685710f62 0x2cc34848f993b6))) (q (q (w 0x15bc2b688f90d62 0xe0c0fd844f0ae2 0xa7c31540b38792 0x137c28c41fb881a) (w 0x23e60a380ba8d23 0x103414f891b81b2 0x24fc05987d4932b 0x24fe19986a88167)) (q (w 0x1fca059c1e10165 0x2ce22780b3123a 0xdd2227c96306e9 0x2ce02980b311ce) (w 0x11bc473c2e70c79 0x270e059856d123b 0x264050807f07e5 0xb9c05949db834e)))) (q (q (q (w 0xffc48287e493bb 0x1f5c3f187d90d56 0x18f423489c306be 0x277e059856d13ba) (w 0x20cc31580fd0829 0x8bc10b82f705f6 0xa5c0f3899d0576 0xdd41c389df10ca)) (q (w 0x14c4ee863d08d2 0x270c059856f0ada 0x2cc08d856d11ca 0x15b4234863c90cb) (w 0x26a472c0b305ce 0x10544c249c380d6 0xcc005854d138e 0x1054315498586ba))) (q (q (w 0x73414e800b13bb 0x153c33485b7042e 0xa8c3f989850a96 0xdd41c3838303ce) (w 0x7842b788e500a6 0x15b431c856d10ca 0x18f2432c0b305ce 0xb9c43288e588de)) (q (w 0x5a2432c0b30ada 0xb344ee49858296 0x66c44d88ef028e 0x62a349c3cd0d26) (w 0xf2434949dd8336 0x18f42348375070e 0x15b402982e711ca 0x196c059850d0ade))))) (q (q (q (q (w 0xbfc315456f90ca 0x40c05942ff8602 0x114c48343018ade 0x1684189866088a7) (w 0x1a4e078843e8adf 0x21961c088750ecd 0xc9243ac0791385 0x195449f42f985f2)) (q (w 0x239612a8094864b 0xd3249fc3df0a39 0x12a428e49c384e6 0xce448f888893bf) (w 0xb9c05985710206 0x14c48383010166 0x241e23488e68603 0xc06059856d0602))) (q (q (w 0x18e248fc1cb0579 0xc04059856d05ce 0xc060d682b28167 0x2482224c4490fe9) (w 0x21540c58187079a 0x278e309841e93c3 0x1faa4f2c3c10a65 0x11243fa86b30166)) (q (w 0xb9c08182d48893 0x27a6230863c93cf 0x27ae21f86170ac1 0x2824f6c0930311) (w 0x170434349ef8116 0x27ce2a0857693e3 0x1f40b749f58b12 0x27e62ef821693ef)))) (q (q (q (w 0x27ee088841108b1 0x18e24fec05f0f35 0x13ec35249ff8b12 0x1cd63c887349403) (w 0x280e028805305ad 0x5ba502c3cb0bcd 0x17344514a078462 0x15042ba4a098b96)) (q (w 0x4fc01282bc9417 0x19043434a0d81c6 0x284627a8538941f 0x284e1f284f10a71) (w 0x285609e80230275 0x97a50bc5890c79 0x79c1694a198116 0x2876265867a9437))) (q (q (w 0x211a50fc1490605 0x5240b44a2188be 0x28962c187ec9447 0x22f2513c5a90cf1) (w 0x1242bb48bd849e 0x28ae2e08a0e9453 0x1a516c6270579 0x8b42a846d98db2)) (q (w 0x28c60f482d6945f 0xcc2519c08b0315 0x95c1694331866e 0x193419b86a3146b) (w 0x20cc12982d6946f 0x194410b8253852e 0x22be45782bc9473 0xb6251dc4f308ad)))))))) (q (q (q (q (q (q (q (w 0x17c251ec1cf064e 0x16fc3544a3f8b82 0x9d413987a49483 0x291617d862a9487) (w 0xcd416c82550315 0x29261988832948f 0xa22525c02b02dd 0x94c49e4a4d8452)) (q (w 0xa5c51b8914927b 0x293e2c98638946f 0x10b2528c04f05a5 0x15042b94a538986) (w 0x295e081813a94ab 0x1a2252cc5430ced 0x17644b44a5b8c82 0x252252ec6a70d4a))) (q (q (w 0x16143f74a5f8b3e 0xa5c081888894c3 0xc9443e8a5c94c7 0x187c2a8487d8ba2) (w 0xccc3524a658cee 0x2122533c969042e 0x12c472484987a2 0x298e16f8a6291cb)) (q (w 0x278243ac1a710e9 0x13941db49e1833e 0x1b5636a8006876f 0x1a365c6cb000d) (w 0x1c4c10740078da6 0x1c4e38a820e8da7 0xa52107c719041d 0x1c8c14a47158e42)))) (q (q (q (w 0xa5639282948e33 0xe02390c7490701 0x1d3c1c047238e96 0x1d263a883808e4b) (w 0x14fa1c0c7530701 0x1ddc29f474b8eea 0x14fe3b9853e8e9f 0x1ca2325c7930c95)) (q (w 0x1e3c38447298f1e 0x1cfe3c7873e8e13 0x1c82369c78f0da5 0x1e3c29f47218f1e) (w 0x1bfe3c886fe8a7f 0x1dea3a8c7910eb9 0x1e4436547538f22 0x1c4e3c887128d97))) (q (q (w 0x1c02391c7910e45 0x1e3438647018f1a 0x1cde3c687368e1b 0x1c523a0c78d0e81) (w 0x1e343a547158f1a 0x1c0e3c487028e97 0x1d0a39cc7890e71 0x1e2400347438f12)) (q (w 0x83e3c4820e800f 0x1b82392c7890e49 0x1dbc37446e18ede 0x1be63b786f88dd3) (w 0x1d1239dc76f0e75 0x1dbc3ac47458ede 0x1d763b787628eb3 0x1b523b1c76f0ed9))))) (q (q (q (q (w 0x1dbc3a446d58ede 0x1cbe398872e8e93 0x1c42383c7310e0d 0x1cc437147118e62) (w 0x1bae39886ea8dc7 0xb6237dc7310df5 0x186415847319322 0xa4c148890c8edb)) (q (w 0x1dbe15982af0362 0x19ea3b9c1e10aed 0xcc416a4775846e 0x1dee2e886068eef) (w 0xae23c4c40d001d 0x100448542b9805e 0x233c157478d8806 0x19ec11688ac8f1f))) (q (q (w 0x193435247918cfe 0x22b62df85f08f27 0x2322467c1cf03e5 0xf6c1c048c989b6) (w 0x2a40a1499187ae 0x264432386868153 0x29a631084588287 0x227e28e889f0bed)) (q (w 0x24ba535c299143d 0x24be32784ff081e 0x1044536c10f0175 0x29be06b81470536) (w 0x29c607c80070ddd 0x29ce3a487810b4d 0x146c25384e10701 0x146253ac9910a3a)))) (q (q (q (w 0x1e4a53bc4a109b6 0x13f41c44a798a0e 0xc54107872694f7 0x1c9e26b868a862b) (w 0x29f626880ed0859 0xe2253fc3a50cf5 0x2a0e2828a8189fe 0x262542c0790145)) (q (w 0x2a260438a8780fa 0x198a545c3db0a39 0x4540074a8d8c8a 0x90c344410f821e) (w 0x90c3464a8f8482 0xa5c15f4a918482 0xf8c39087549527 0x286619a8a188eab))) (q (q (w 0x1e4a54ac6ad1211 0x1ab43c94a978672 0x2a6e177861c9533 0x2a3254ec21d0ccd) (w 0x1042b24a8d8612 0x174063812a953f 0xecc1dc85609543 0x2a7e01f8a9e9547)) (q (w 0x193419c85070d49 0x2a9e283882a954b 0xf8a554c5d10c19 0x12ca555c37f06fa) (w 0x1c944b887610182 0x19243454aad9352 0x10242184aaf8652 0x29e63568a789563)))))) (q (q (q (q (q (w 0x1a1a559c59d0ced 0x2ad6270851b0762 0x3a55bc3290691 0x79c16d4ab98066) (w 0x304056841c9577 0x2a7610f8a9c815b 0x1a9435485d10d89 0x2afe26b8836957b)) (q (w 0xb6a560c3270d15 0x19243444ac3822e 0x2b1e2eb8908958b 0x2b2618f85b11121) (w 0x2b2e04683e9013d 0x21da4ccc5bf1331 0xe4441e4acd8d5a 0x1e2c2e7483d871a))) (q (q (w 0x2b463218662959f 0x1c6a55bc309156d 0x2a4a569c26304d6 0xd2a56ac0ed0642) (w 0x79c2ba4ad78656 0x1ab45644ad98baa 0x2b76396832c95b7 0x1ab456483310d49)) (q (w 0x2abc4514ac98c9a 0x1006200841a95bf 0xe22570c6510cf9 0x16fc3434ae38c9e) (w 0x15cc12b821695cb 0x16c430f86510aee 0x27a573c67f0cf6 0x194433c4ae980f2)))) (q (q (q (w 0x242412d8a6695d7 0x17542bc4aed8f26 0x1a8430f857295df 0x2bce19d8a5c95e3) (w 0x2bd627084db0e91 0x2bde27084db1351 0x10b257cc5071005 0x222257dc40908c2)) (q (w 0x1aac4484afd822e 0x2c0605e88c295ff 0x1472581c49f0a31 0x9fc04f4b0587ba) (w 0x2c26188834c960f 0x5ba15cc2b90575 0x96c2f24b0b89a6 0x29fe53f8afe961b))) (q (q (w 0x5ba587c411001d 0x133442f4b1180fe 0x22c04f4b138b5e 0x1a8a58bc27f162b) (w 0x286a58cc5d90676 0x21c04c4a1b866a 0x2c761e285e69637 0x146a58fc0ed057d)) (q (w 0x10c1b34aa39546 0xd4c39d87809643 0x89c00d8b238b4a 0x15c1014b25883a) (w 0xec41d68560964f 0xd32551caa31653 0x13f422a4b2b84de 0x15cc2248574965b))))) (q (q (q (q (w 0x1442294b2f8d02 0x262e369898a88a7 0x252598c5a90cf9 0x13bc0c3818504b2) (w 0x1ae431d4095870e 0x2cd635d86769667 0x2cca59bc4d70875 0x130c2194b3388e2)) (q (w 0x2cee0a3800e9673 0x222a59ec3c106e9 0x154a59fc467020a 0x11c5144b418b3a) (w 0x2d0e2db86789453 0x7aa5a2c1e505b1 0x2d1e02982570ae2 0x2d2608588cb08b1))) (q (q (w 0x2d2e22b83c906ed 0x3a5a6c41108b2 0x11409f4b4f80d6 0x28b42a74b518276) (w 0x188c42486a8945b 0x16b40e3854c96a7 0x2d5e2a4843096ab 0xaec31186290cfa)) (q (w 0x15cc059857496b3 0x2d7619a89e696b7 0x293a5afc5410a99 0x1ac09b4b618d62) (w 0x15042a54b6381ba 0x93404c4b658b12 0x96c51a4b678116 0x2da6089800e946b)))) (q (q (q (w 0x3bc48f4b6b821a 0x2dbe204845896db 0x27125b8c1e913e9 0x293a528c29714a2) (w 0x15045ad4a4f8d6e 0x32420e4b738b12 0x2dde2e3868696eb 0x25a21dbc3b7077d)) (q (w 0xcc435386a5146a 0x2de6074891e877f 0x19fa453c45f114d 0xc744cd4b7b8986) (w 0x2df608c8b6e9337 0x5d60ba817d02cd 0x5f61888a9d0699 0x121623f84850839))) (q (q (w 0x2dfe2df832714b5 0x10b25c0c5410c55 0x4925c1c42b0062 0x9740c54b85832a) (w 0x14da5c4c6a7170f 0x72c15f4b8b87e2 0x2e3e186834c971b 0x1a825c8c0930315)) (q (w 0x13c44f24b938ba2 0x2e561f2838893cb 0x2e5e2eb84f70d4d 0x7325ccc3c70315) (w 0x13e45c84b9b8466 0x2e7627d86a69723 0x2e7e2eb85090d4d 0x19f25d0c7010369))))))) (q (q (q (q (q (q (w 0x8409c4ba38b6a 0x2802010c0dd02de 0x2e9635c864d0676 0x116622b83c908b1) (w 0x28725d3c46108ad 0x11944454a1d8d72 0x68403881369117 0x2eae35587929753)) (q (w 0x2eb6216839f085d 0x18da5d7c2730695 0x162431b4bb18b1a 0x115402884569767) (w 0x2ede2648534976b 0x2ed25dcc36d08b5 0x18da5ddc40908c2 0x15325dec4650d7a))) (q (q (w 0x67c29a4bbf8b52 0x2f0e15a854c9783 0x217459c85430c6d 0x1a8458686a490bb) (w 0x2f160708138961b 0x2f121b6c36d08b9 0x2ed25e2c19b0202 0x170452d4bc78c42)) (q (w 0x2f2e27d85369793 0x2baa5e6c40d0859 0x93c3054aeb8b52 0x13c40848bb8979f) (w 0x2f4611c85bc9773 0x10b25e9c5410a9d 0xf143534bd5898a 0xc444b64bd78786)))) (q (q (q (w 0x13240cf853292db 0x2f6e11b85bc97b3 0x2ed224ec4b90939 0x9d42fa4bdd881e) (w 0x2f8618782ac97bf 0x2f8e1f7807f0145 0x181a5f2c3211141 0x181a5f3c60f078a)) (q (w 0xddc22a45db8bb6 0x2fae254841a97d3 0x2fb620784ff08ad 0x115a5f7c32705b5) (w 0x2e6c2a54bf1881e 0x6a409d4bf38a9e 0x245e48b867c97eb 0xd325fbc33905b5))) (q (q (w 0x1aec4504bf9832e 0x16a4356867697f7 0x1aac31d4bfd8c9a 0x300635b863897ff) (w 0x217a601c4c30855 0xb5a602c4c30d5e 0x39c15e4c0783c2 0x11c0248b489813)) (q (w 0x2b1e27b8ac69693 0x732605c70d03b1 0x7044944c0d8462 0xccc5354c0f85ba) (w 0x29ae10b89691356 0x2c3a608c28504fe 0x2c3e22d845706e2 0x344609c0dd001d))))) (q (q (q (q (w 0x132403f8166982b 0x30662c98906982f 0x181a60dc2510bcd 0x19fc49a85d504fa) (w 0x307e1ff843e983b 0x30861cb847f0701 0x260a611c46b0c6d 0x1534612c54b045e)) (q (w 0x16a445086770c3e 0x91c0ea4c278d6e 0x1dca123c5610aca 0x24d45704c298a82) (w 0x32c36c4ae1842e 0x12a44d74c2b8186 0x103406d86da985b 0x30c6198874c985f))) (q (q (w 0x8dc619c2f7042d 0xb6261ac67b0cee 0x103c5964c378206 0x22c608088b0965b) (w 0x4ea61cc3130cc5 0x743664c3b88e6 0x106415782b30526 0x6ec1408202987b)) (q (w 0x119c22d4c3f80da 0x16e42a84c418216 0x30a62c58c289887 0x19841cb82231315) (w 0x88c3334c458cc6 0x9741e885e4988f 0xc4c62382ac9893 0x312e1d68368988f)))) (q (q (q (w 0x237a626c32713cd 0x135c21e4c4f893e 0x79c5054c518d52 0x2236446843c9417) (w 0xd72629c05f0255 0x165c31c4c558396 0x31660e389c698af 0x18262dc5d10e99)) (q (w 0xc1433e4c5d8dc6 0xd3424f859d18bf 0x65c630c51d0bee 0x18e2631c27707be) (w 0xe841ae4c658d62 0x1aa4310845c98cf 0x31ae310845698d3 0x1a1a636c6b30c71))) (q (q (w 0x2182637c64109be 0x16943304c718952 0x2bbe0ee8aee98e7 0x15d463ac3cb06e9) (w 0x41c034813698ef 0x31ee63b877298f3 0x2cba349c35f0d25 0xb9431e4c7d8ba2)) (q (w 0x320635d885098ff 0x2cc620d849f1661 0x129c5454c83869e 0x32163568a269517) (w 0x31fa62bc2e518ad 0xb9c5994c8788ea 0x322605e82b29667 0x19ea645c6b91845)))))) (q (q (q (q (q (w 0x323e1828c8d89a2 0x3232648c42716c9 0x9ec4f74c8d8c9a 0x324e1e1853a93df) (w 0x257264ac38f0965 0x44c0c54c9789be 0xeb430989049933 0xa7450f4c9b956a)) (q (w 0x16362c68c7c943f 0x19da63ec0bd0561 0xcc1ae4c9d89a6 0x152c650c4d3193f) (w 0x289c30f867f0a9a 0x16bc1f5860e9947 0x102422f8a52994b 0x32a631f86a4994f))) (q (q (w 0x69c03882e3026d 0x2f461d38bd09957 0x2e9a528c2e114a1 0x1ab462d4ba78812) (w 0x305e0d58c1698b7 0x31e2577c58f15dd 0x345a64c7985c6 0x29fe3268a7e969b)) (q (w 0x1da60ec58f1839 0xa3203ac0750012 0xfe203bc28b0422 0x29fa145c3fb0706) (w 0x164c613428d8d56 0xfee256883c87f3 0x20f625084a70701 0x2d5a53fc4cb17c9)))) (q (q (q (w 0x19ec33f89b10c42 0x26c6076832109a2 0x1ec25abca250f89 0x1640fa4be593fa) (w 0x1abc4844c2783a6 0x2e2e35a8b8a995b 0x328a657c2e50c71 0x19fa651c6b70b52)) (q (w 0xe7c64f4cb18742 0x32d62cc8cae9967 0x2c7265bc4770a69 0x19343154cb984a2) (w 0x16c418f867e9977 0x1efc531882a997b 0x3cc21e4cbf8fc6 0x1a40ef82049983))) (q (q (w 0x242e1b0890a9987 0x331641c843b01e6 0x331e391876709d1 0x33261c084a50835) (w 0x106a665c6d90d8e 0x3324c4c4ad1312 0x6da666c4450dca 0x177c2bc4ccf8436)) (q (w 0x334e2ef86a899a3 0x1fba4fcc9f90af5 0x324c29a4cd587be 0x335e35589089927) (w 0x117266cc4cb0cf9 0x132429b4cdb89e6 0x184c5bb4cdd87d6 0x337e22f8c0296ef))))) (q (q (q (q (w 0x17bc2fa821f14e5 0x338e188866299c3 0x27b2595c1911655 0x8d461949ed8676) (w 0x226c0b3816904b2 0x138c3434235830e 0x6940c242598c8e 0x33963a383689867)) (q (w 0x339e27184e51145 0xe22420c2911081 0x2a5a674c3ed07ce 0x16dc33b4ceb8d5e) (w 0x33be312843099db 0x33c628d838f0a31 0x202a679c59718fd 0x1ed267ac7bd08c6))) (q (q (w 0x33d667a846108de 0x1eca67bc5a90c11 0x206a67cc7f708d2 0x1ff267dc5c70b96) (w 0x32d267ec7bb08de 0xb8c3df4cb58d6e 0x3406392876099ff 0x9bc4514c95992a)) (q (w 0x33d467c426f8eaa 0x212c16b4cf58c5a 0x7842c5857499f3 0x17a43044d038a82) (w 0xb5c0ed82169a0b 0x1b72683c6230ca2 0x1c12684c063088a 0x4f2685c1b50daa)))) (q (q (q (w 0x752686c1a700e2 0x1a32687c9a30e1a 0x128428c4d1189ca 0x137c3464d1389b2) (w 0x192e30e864b1a2b 0x115a68bc5950c0d 0x32c268cc4110222 0x188c33b4cb1873e)) (q (w 0x8e411b816e9a37 0x347616f82528473 0x12ba423c10b108d 0x342a68fc7210eb6) (w 0x342e15682af0032 0x171c34383af0bdd 0x2b761078adc9a43 0x3332691c2dd1325))) (q (q (w 0x13644d44d25814a 0x90c2e74d2789ba 0x25360ed894c9a53 0x34ae17282d905aa) (w 0x253616c894d0eed 0x34b607182df123d 0x14ca697c3310d51 0x10c2698c3a5073a)) (q (w 0x137c41b4d3381de 0x34de02483749a6b 0xda269cc5870ae9 0x26a269dc9a90e82) (w 0xdd42bd4d3d8e96 0x35061ae85529a7f 0x33926a1c5a11145 0xd7c44b4ce58db2))))))))) (q (q (q (q (q (q (q (q (w 0x35162bd889785b6 0x152a6a3c03106b9 0x4da4c1c54d1306 0x41c1ba4d4981ba) (w 0x13c02589dc9a97 0x353e085813c9a9b 0xdd26a8c4c50a6d 0x102466f4d5388ca)) (q (w 0x130c2048b8299bf 0x355e46584569aab 0x4da61bc2e3186d 0xc3c1a34d59820a) (w 0x357612488a29ab7 0x357e183830d0e39 0x7e26b0c1950695 0x8841a64d638362))) (q (q (w 0x190c252865e9acb 0x35a619c8a009acf 0x1b326b5c18f0695 0x7f40f54d6d8186) (w 0x14c1bb41fd808e 0x35c60d682ac9adf 0xd322e2c5c51145 0x19043304d738556)) (q (w 0x35de2518a089aeb 0x1e3a6bcc3271791 0x28545874d7b8192 0xd326bec1a3020a) (w 0x1341bb4d7f832a 0x360e13a83469b03 0xab26c2c02f0399 0x172c3434d878522)))) (q (q (q (w 0x117c2994d8989c2 0x10026c5c4c509ea 0x157c0fa4d8d894a 0xa7c086891a9b1f) (w 0xca4562491b881a 0xeb45bb843a9b23 0x364e1cb851c96ef 0x3656321847f0cbd)) (q (w 0x365e41c811d10c1 0x146428d84a31321 0x3cc07a86d89b33 0x191418586609b37) (w 0x367e1c885a69b3b 0x228a6d0c2dd1065 0x1441ba4da3843a 0x369e4c8851a9b4b))) (q (q (w 0x1a8a6d4c34f1181 0x1d842584dab8d8a 0x36b627287258e4a 0x22ca6d7c3930e49) (w 0x2f46074db188f2 0x36d61c785f69b67 0x167c32f838f0bdd 0x36de08b8a20871f)) (q (w 0x1c6a6dcc6c50d4d 0x2bd46ddc32b0652 0x23940c54dbd871e 0x37061ff89889b7f) (w 0xe026e1c273068d 0x3ac4ec4dc5876a 0x371e308856293b3 0x35226e4c5c113e2))))) (q (q (q (q (w 0xe443334d4980de 0x372e3a484ab0a3a 0x268a582c4ab1609 0x9242b14dcd9742) (w 0x9c1ae4dcf848a 0x374e25486629ba3 0x104447cc29f11f1 0x2ebe0cb8bae9bab)) (q (w 0x49a423c463108d 0x7da6ebc05901ea 0xda401e8dd98086 0xee41d785f49bb7) (w 0x377e0c889ba9bbb 0x10ec6f0c0411a49 0x33aa6f1c3ff1072 0x740fc4de589f6))) (q (q (w 0x37a61d9843e9bcf 0x1abc3c94deb9072 0xbb4110871a9bdb 0x7dc0fc86d5048a) (w 0x47c07a834b069a 0x35940db4def823a 0x35960fb81f30246 0xe4461086c70835)) (q (w 0x35942af88830be2 0xd9436a86d90e0a 0x37bc41c843f1bba 0x9d406080c707fe) (w 0x1b641b2843e9be3 0x167c2fb4df39b36 0x11fc2004df587f6 0x37de39e838106a6)))) (q (q (q (w 0xd940fb8039183d 0x9540f541d383a6 0x2fdc19c818b0096 0x36ec6884df9833e) (w 0x37ee1a989490e76 0xa5417982ef068d 0x37f635d88d2852b 0x26a41a4811d1bd5)) (q (w 0xc2430e84a505e6 0x25c438d8645151a 0x30406383ff0daa 0x1cf41a98cc89bd7) (w 0x37e627d8df89993 0x139421d83b5141d 0x12143b284b09bff 0xe4c21f843b1b36))) (q (q (w 0x38061ff841d083e 0x2e2a701c37f0961 0x1646ec4e0589f6 0x37666cd86d9087e) (w 0x2b12703c33918b5 0x1e1e3c389a31a52 0x26a2568c4a515a1 0x33c428c83ad0942)) (q (w 0x38261ff851b0876 0x7d40fc823f03b1 0x1d6c1d987209c17 0xe4c24284b11c02) (w 0x38061ff841d083e 0x13740928d9b1079 0x38361ff841d0a22 0x10fc707c04303e9)))))) (q (q (q (q (q (w 0x12c2708c0f500b2 0x3cc3634e138eb6 0xe4c70bc0f51c2b 0x386e31f86869c33) (w 0x1aec53f4e1d8cfa 0x2fdc40c882514ff 0xd043468e1f852e 0x6540e7855f04ea)) (q (w 0x7455081f503f2 0x268a710c6c7002e 0x7e411f870d04d6 0x5c00e81f51c16) (w 0x1c3607a8aaf1c32 0x1d443a28e0306d1 0x382c0ca870b0e1e 0x386400b801d1542))) (q (q (w 0xffc21d865b1c42 0xe4c07a80f301e2 0x31ce3228c729c43 0x1c844518e238ef2) (w 0xa5c5fb4e25894a 0x1a347128e279056 0x157c13a826b0682 0x7e41a181cf03a2)) (q (w 0x5c00e8aa103ea 0x38a61c983610d8e 0x12c4715c6450cc1 0x16941b4871306fe) (w 0x9ac3a887530e8a 0x8fc385870f04ea 0x382c0fc81950686 0x5c00e8aa103ea)))) (q (q (q (w 0xe4c7108e291c32 0xffc21d841d083e 0x20e407a80f301e2 0x7dc10581d88ea3) (w 0x38867058ccf036e 0x1b545578ad31bdd 0xd12714c0f301ea 0x8341058221065a)) (q (w 0x198a1a2cccf036e 0x37ac1848645095a 0x9ac5698e1f1c4e 0x7e40e781d10aba) (w 0x37c4714834503ea 0x1cac3828e211c12 0x1b2c36a89710e16 0x1d44063811d023e))) (q (q (w 0x3d407980f10546 0xd161ff843b1072 0x9d470f84e50e41 0x144432d84b10eb6) (w 0x2b142ad861c8ea3 0x3894709455b85de 0x2a417a4e098e42 0x16943bc86f50da6)) (q (w 0x389c30c86110cc2 0x38241dc84e50ac2 0xd0c13a826b0682 0x144421c80f10ea2) (w 0x7e40fa823f039e 0x38545508017003a 0x107c2428dd70726 0x2a61a283ff083a))))) (q (q (q (q (w 0x1c4c7158e1f1c4d 0xd0c13a826b0b4a 0x1c2c3a9872309ca 0x144407880a91c16) (w 0x7d411f81cf1542 0x385400b801d03f2 0x12146eb841d0726 0x2a61ff841f068a)) (q (w 0x49c1d9805d1291 0x12141c980a9087e 0xd141ff841d083e 0xbd61848c728153) (w 0x37c46f78ad304d6 0x1e044b88d270962 0x1c1471084450eb6 0x304365870b0daa))) (q (q (w 0x11fc15180f5018e 0x156c1a44751823e 0x2b4c0fa83290c92 0x156e2748def199e) (w 0x11fc3a8837b094e 0xffc3b3811d068a 0x1c2c36a87051c42 0x31c08f80c10d96)) (q (w 0x1d4615180f50152 0x38843b3811d0ab5 0x1b2c38586d50e0a 0x147415180f5023e) (w 0x385c1bd837d071a 0xd141ff87510836 0x2a408e80c1018e 0x1b646678e108ab7)))) (q (q (q (w 0x1a223a8c7071bb2 0xd040fa86490abe 0x31ce3828ccf15a6 0x18741108683068d) (w 0x7e414a855d036e 0x33943828c7303ee 0x1e1a639c3b30daa 0x333c1a082750e02)) (q (w 0x38446ed821b04c6 0xecc0948c7306ca 0x1e1e3a88747087e 0x2b141a485591535) (w 0x9ac5698dbb0c92 0x1a0c2ae861c9537 0x2a6c1a58d65052a 0x48c36a8ce50e0a))) (q (q (w 0x13a414ac78700b2 0x31c06087510ee2 0x156c21f83b30546 0x2a41a2847f07fe) (w 0xd1421f83b3107a 0x31c060855b0ea2 0x1a0e1ff82a30152 0x1e1e274837d1bed)) (q (w 0x30421f83b30529 0xecc3c383ff018e 0x3043a88771087e 0x156c1a283ff018e) (w 0xd4a14ac2a30152 0xa540ca851d071a 0x31c06087510e7a 0x1a0c20d82a30152))))))) (q (q (q (q (q (q (w 0x333c0fb40a987fe 0xe4c363429583ea 0x2a605487c4868b 0x1b1a2adcb8d001d) (w 0xd1420f4683802e 0x5c4a44345883a 0x1e1e21f81270766 0x144454dc0170255)) (q (w 0xffc20f841d1c1a 0x20e42428786958b 0xffc20e841f0726 0x31ce44487e4971b) (w 0x107420f8e191071 0x37943f24d6587fe 0x1a326ecc7e30fb6 0xacc6ec870d0abe))) (q (q (w 0x20e421d83410686 0x1c361ff841f083a 0x1f6c3cc8e050fbd 0xd0c41b82b30fca) (w 0x1c340c882750682 0x2a840fa81f9031e 0x127c6b28017003a 0x1c361ff841d083e)) (q (w 0x37bc35a82750fbd 0x1f9431183391402 0x31c3ed8e2918e6 0x3c4175870d0192) (w 0x46c054883901e6 0xed4451470d8c5a 0xd844514def941e 0x375c70a87869be3)))) (q (q (q (w 0x107420f8393090a 0x32da386c70d07fe 0x37041c04787833e 0x381627184e50c82) (w 0x324706c0a90fa9 0xd0c159470d8e1a 0x107c00e81f91c1a 0x1c34063805d1542)) (q (w 0x654550470d87fe 0xe343634d659aca 0xd8441e841b0a2e 0x1b5438587051c42) (w 0x47408f8d9b0d96 0x3d40798d65018e 0x145e1ff843b1072 0x129c6b2c68312f1))) (q (q (w 0x145c064841d083e 0xffc41c80f301ea 0x38360ca851c8a2f 0xe0441e841b071a) (w 0x2b1406380c10ea2 0x145c26c84dd07fe 0x32456247518e1a 0x145e38685170ea2)) (q (w 0x1a2c34684831b89 0xc3c157470d9b76 0x379444487d1051e 0x1c3636a870c8ea3) (w 0xa84159833f1261 0x1a0c0958e19003a 0xe4c17587510fa6 0x1f0c064841d083e))))) (q (q (q (q (w 0x3d407980f107fe 0x18b408d80a91072 0x9246f74dc58a2e 0x1f2a6f7ca0f106e) (w 0x12c26e2c5171b8a 0x1d6c00e82b3061e 0x13941c087211b36 0x2e3407887510fa6)) (q (w 0x107420f839305d6 0x371424287cb07fe 0x2a428b87c30192 0x35923a8c62d0236) (w 0x2b1441c80f301ea 0x107420f83930ea2 0x2a428b87c30192 0xcec3a640a987fe))) (q (q (w 0x1ad465b47518bbe 0x37166f287f49acb 0x2092708ca631031 0x156430e4e138d76) (w 0xdfc241825906d2 0x1cfc3af84b11c2b 0xd4c05587330e6e 0x10ec02083930d8e)) (q (w 0x34ea3afc83907fe 0x252400b801d1b1e 0x363e2528a0f076a 0x385e06f82df1185) (w 0x1c540ec8e151be1 0x1d14389870b1346 0x8fc557826b15a6 0x5c00e81f903ea)))) (q (q (q (w 0x1041c9875f0006 0x363c41c83ff0876 0xffc21d80410726 0x371465f41d99072) (w 0xb5a38acdd91c22 0x1b5c07b475f85be 0x18743a2874e9b1f 0x37c61bf848306d2)) (q (w 0x7ca38ac1d90e29 0x38661228e11836e 0x2b4c1a3832d0416 0x1c1c30e86450cba) (w 0x1cf439d87290a7e 0xd4c1b080ab0e66 0x1041c989490d8e 0x228c1848e089c3f))) (q (q (w 0xbd43894e09894a 0x382c38582f58ea6 0x9ac13a8e0906c2 0x740fc81f5047e) (w 0x387c3a9c393002e 0x1c54252804107fe 0x10ec20e841f03b2 0x2a43d8883907fe)) (q (w 0x1c243838e2083b3 0x1c561a987330e7a 0x3442386c6d90e19 0xeb41da851b0682) (w 0xd0655782631146 0xd02605cc0b1345 0xc07b434184d6 0xe4c41e89490de6)))))) (q (q (q (q (q (w 0x317439e46f38942 0x379a38ac3530e2a 0x146c0cb8715002e 0xd04379882d075a) (w 0x10ec1c984a10082 0x32fa1a0c83907fe 0x1f5425487159c2e 0x76405487b10682)) (q (w 0x7661ff841d083e 0xd066e48a3d11a1 0xb5239ec1e90aed 0x7e251ec63f1582) (w 0x1efa62ec0130032 0x363c5694d1185be 0x1040528c5d1b1f 0x2940548aaf0d9a))) (q (q (w 0xffc21d804103b2 0x19402a4de79072 0x1abc4694e1f810e 0x1d7e14b875e91a7) (w 0x1a7c19882390c15 0x6ac5c586b505b6 0x1e543dd829707e2 0xb5a710c7b70f82)) (q (w 0x1d7c7104e27852e 0x9841398275039e 0x4c00c8c5d03ea 0x3c424f80bd1bc6) (w 0x385c3e04e219072 0x1eec35688aa9c53 0x3c4714875f0c9a 0x1d7c3df48ab84ea)))) (q (q (q (w 0x1b32455c0f11156 0xffc21d8e2d8082 0x6c6f04e2f9072 0xffc41c841b0876) (w 0xaca6f0c1d90152 0x24c2718c1af061a 0xac415981f9067a 0x35b2498c017003a)) (q (w 0x24c43864d6d8196 0x1c3620f8e310726 0x1a2c1da86470701 0x87c0fc49318d1a) (w 0x191c1da87249c67 0xd4a71ac68b0d1a 0x38d46dd8e378e76 0x38ee2e4868c9c73))) (q (q (w 0x38f602080cb0d99 0x38fe06180cb1c5d 0x107c1c98e390875 0x37ba71cc3ff083a) (w 0xabc71c84a50616 0x6c40d78e2f0526 0x107420f83930876 0xa4c3864def87fe)) (q (w 0x1046f7870d8562 0xffc20e88390876 0xffc21d80411ada 0x37be0548de71072) (w 0x2522717c08700a9 0xbb43454e39905a 0x128469d46498c92 0xed46fd4e41894e))))) (q (q (q (q (w 0x6c40d78e391c82 0x107c41c843b0082 0xffc20e84a70942 0x10ec020841d0e1a) (w 0x1046b6883907fe 0x379c41c83ff0876 0x146a386cdef0152 0x22544094de7875a)) (q (w 0x1040d886cc9bdf 0x5c6c781f89bf7 0x37ec15882911c5a 0x10ec20f8d8f8082) (w 0x20926fdc83907fe 0x37c42ac85f11bde 0x127c2a8859d0b52 0x120c30e853d069e))) (q (q (w 0xc140d687f307fe 0xd4a6f7c263061e 0xe4c25887610e72 0x268c39b83529be3) (w 0xc3c6f88def1c5b 0xabc0d78393060e 0x37ec00182930562 0x10ec020841d083e)) (q (w 0x2a40ec883907fe 0x9944d14def8e1a 0xe5c2d3426584da 0x12b425289a884db) (w 0x37ee26587ea9be3 0x380a6c3c30b1b0d 0x29471e4e0386f6 0x2a471f4e398876)))) (q (q (q (w 0x2943664e3d9bde 0xffc21d80411c83 0x38843ea4e439072 0x2a4721801b0836) (w 0x38f41ff8def0e1a 0x19d633a85509bdf 0x192a710c3950ccd 0x1ce4183833f0a7e)) (q (w 0xd4c157851b0e66 0xa4c41683ad076a 0x1046c786f30006 0x128441c83ff0876) (w 0x107a325c419094e 0x192e1ff864b1c7e 0x32c363838d0a29 0x192c20e841b014a))) (q (q (w 0x20e41ff843b0082 0x3322325c0a91bde 0x32c61583ad071a 0x12a420e841b0a2a) (w 0x20e421d80410c96 0x1f7a325cdef07fe 0x1ce63f287e317fa 0x1ce26c7cbfd0fdd)) (q (w 0x7d413a81cf1156 0x378c009801903f2 0x127c38680a91072 0x192c0ec8def0952) (w 0x7643258de083b3 0x19dc2db8aec83b3 0x1ab4409464b8c9a 0x22ae325870d8d5e)))))))) (q (q (q (q (q (q (q (w 0x2e8a576c6ad152d 0x31242ef8389126a 0x62c354814b07a2 0x1eec19c819b030e) (w 0x2e8e326864b0d5a 0x1eea6f0c04b03d5 0x2e8c32586ad0206 0xc141808a649747)) (q (w 0x2bb2532c5a91142 0xf443544aed89ae 0x66c1c48de38316 0x37be26981030672) (w 0x2e8c57687bb097e 0xe22576c4d70c9a 0x2bb43f94e3d811a 0x2b8a576c0a903b2))) (q (q (w 0x2bb43fa4ae387ca 0x383e01e8e0e95db 0x10fc01f803903e9 0x36bc20f41f59c1e) (w 0x32c4a44e0f883a 0xd2413981989c7f 0x6bc1558dbb068e 0x214457185369c87)) (q (w 0x68c35d8dfb15c7 0x38fc1c587b10fd6 0x1aec0d18ae29c7f 0x106c24f81d909ae) (w 0x1e1a571c7eb07fe 0xe2c57187b70d76 0x38fc20d849f0e4a 0x135c21a84170c5a)))) (q (q (q (w 0x137c27184e51c1e 0xffc0548aed03b2 0x20923c3c7f30fde 0x1c92571c8230c96) (w 0xe4c53985f70a1e 0x107420f84851c62 0x17da576c2751bba 0x39161c68e3f872a)) (q (w 0x36d639283971b69 0x2062723cde50f81 0x392e6e28e49952e 0x2272606c02b1819) (w 0x31242ef85f1126a 0x66c354818b0b7e 0x206432683390206 0x22762f58dc50f6e))) (q (q (w 0x132c3db8def1031 0x11f4725889d0cd6 0x1c8a335c27509ae 0x19ac27487671c8a) (w 0x36d2335c2751bba 0x1fca44ecddd08fe 0xffc44e841b0cd6 0x38fc1c0466b84ea)) (q (w 0xe545394db59322 0xaac1a685130bee 0x36d461581f5035e 0xffc57682751bba) (w 0xaac0fa4db589b2 0x20f42888c2b069a 0x9d46ee8db50836 0xd1a6dac3ff15da))))) (q (q (q (q (w 0x1a141ca8a73061a 0x9d46ee8bdf0bee 0x30ac72181f49bdf 0xe341c087490df6) (w 0x19ac20d84e31bde 0x37745768db5113a 0x76405483ff04ea 0xa9430e466b8f0e)) (q (w 0x1bee62f82ae854b 0x1e1e1c08ddd0b49 0x111436c82630ef2 0xacc0d88e310ede) (w 0x1b4a576c2af0526 0x16940fb877904c6 0x10fc5ef8039007e 0x25241d983af0772))) (q (q (w 0x1854148866115da 0x38c415982af0362 0x107c24284ad061e 0x1b1a576c3ff083a) (w 0x185420c8665072a 0xffc15481f5054e 0x37a2332c0c30196 0x7d44b88df10d9a)) (q (w 0x317e06180cb07fe 0xffc15486650836 0xe543c342a995da 0x2b4c5688c470cce) (w 0x19963c1830f151a 0x1e1e2a085d11a71 0x32c61586d50cc9 0x2bb420c82a90186)))) (q (q (q (w 0x9942d286668ccb 0x14fc3c0861d0c8a 0xd4c399873b0e6e 0xe401f81f70ace) (w 0x331c1d983b9087e 0xaac0d784190196 0x2b4471083ff03ea 0x19940fa82ab11be)) (q (w 0x2bb41ff82a90832 0x99605481d90cd6 0x34e633383951291 0xaac13284dd09b2) (w 0x32c20c866503ea 0x2a40ec866b15da 0x3dc21f426587fe 0xe0437786658766))) (q (q (w 0x32c1ff8c2b000e 0x9d471240078186 0x13a2377c4ad04c6 0x1d9c37783471b76) (w 0x11fc25487490e46 0xcb41a446ef895a 0x83c37c872d0332 0x1d2c3be41998e36)) (q (w 0x38ac30e820f8b4a 0x9cc13181990c8a 0xe401f81f70ace 0xee4272843f17be) (w 0xffc37783b3075e 0x1982377c4ad0952 0x1a107c61d041e 0x317c0d782ab0dde)))))) (q (q (q (q (q (w 0x99420d847f095a 0x7640548aed0552 0x1eda132c3ff0cd6 0xe4c66342a9996e) (w 0x1f0416f8a388cd7 0x192c5718cbd10a2 0x1c3470988188ddf 0x32fc0788bdf0dde)) (q (w 0xebc1dc843f1bb2 0x127c26b866b0766 0x121413280a91b5a 0x107420f839303b2) (w 0x1cec382466b87fe 0xfc14a86ef86a6 0x41d9843f0072 0x1cb600089490df3))) (q (q (w 0x193467083391481 0x318239cc7e50e72 0x38a45d1864d04ea 0x143c28884a70e72) (w 0x135c1ff841d093e 0x137c65f84d909ba 0x9940ec80a90cd6 0x22bc4348a488cd7)) (q (w 0x6c4a44739923e 0x28e630f854a8e97 0x29063ea8e170f61 0x3444524c1031279) (w 0x2f452087e30f7e 0x19ae33582650152 0x732520c5870a95 0x9d42fb4ae38b6e)))) (q (q (q (w 0x29062a08a408bef 0x1c62576c223036d 0x1c0c29f861d05de 0x36545688aed0dfa) (w 0x6c335874b090e 0x99437c81f5000a 0xbbe1ff81ed03b2 0x29c399853f0c39)) (q (w 0x1d2c2438ccb06a6 0x7b433581d907fe 0x37a229fc2ef0036 0x764177853f1c82) (w 0xffc0f685170036 0xfc01c829485df 0x333c6ed853f887e 0xda421f471983ea))) (q (q (w 0x1bfc3a187191c82 0x253c27487670ed6 0xbbc1bd837d072a 0x9940ec851707fe) (w 0x6c20c81ed0cd6 0x1c0c1d9853e85df 0x33437286e70e42 0x34ea29fc0050002)) (q (w 0x1c66720843f0766 0x1c3c39186d70cc9 0x4c00c8e0b0e16 0x4e29f87190006) (w 0x7d40e98703199d 0xffc0668ccd0dce 0x74e0f6851704ca 0xecc37c8e41087d))))) (q (q (q (q (w 0x7446ed466586f6 0x1b74389873f0dcf 0x3904030843f0dbe 0x7d60fa81f303f2) (w 0x18421f86e703ed 0x1ba40668005014a 0x1c1439f86d30dc2 0xd0c0fa81b70dfa)) (q (w 0x147433381970622 0x145c3a5838d072a 0x76426c84dd04ca 0x6c0f684a9151a) (w 0x7ca0fac3ff17d6 0xc4438981b703a2 0xe5437f8ad30cce 0x13a466387670ec6))) (q (q (w 0x7d413281d905de 0x7b420d801b151a 0x98c0f946dd87fe 0x1574383871d15da) (w 0x338c21f861d1bee 0x121c6ca80a5014e 0xbbc36e81d306fa 0x2a340fa826503b2)) (q (w 0xffc0f6841b0036 0xffc20d801b0cca 0x7b413281d90a2e 0x10fc1d98cc685df) (w 0x145c13283ff1a4a 0x7b40ec847f03ea 0xbd43764665895a 0xecc21f82f581ee)))) (q (q (q (w 0x98c13582751c12 0x14fc332800318ba 0xffc177847f095a 0x7b428b826503b2) (w 0x31140f942ef83ea 0x36ec139831112da 0x296c030832b0652 0x18742ae8559052a)) (q (w 0x74c69280a7087e 0x4c27287490a7e 0x99427186411b82 0x3814371870707fe) (w 0x7b40ec851705de 0x9ac13a8e088027 0x106c0098c5d04c6 0x138c0fa83ff0e96))) (q (q (w 0x19046e081d909ca 0x1d3a009c1ed05de 0x18632e861d1c6e 0x1842b381d11c59) (w 0xee421f86cd0156 0xc243968cc70766 0x9cc0cc40618622 0x1bbc0db40a784c6)) (q (w 0x914605419983e6 0x191405383470332 0x2c8c33040a7841e 0x29e05385610c22) (w 0xcb4395873506a5 0x834105826b068e 0x2f7c36680ab014e 0xecc1d783b9087e))))))) (q (q (q (q (q (q (w 0x994030872d198e 0x764242841f0a2e 0x4c20e84ad18e2 0xbd2030c1ed07fe) (w 0x10fc131826b04ea 0x7400b875303f2 0x107c3968c710006 0x4c242841d095a)) (q (w 0x7b428b81d904ca 0x13944a440a787fe 0x121420f80a700c2 0x4c20e84ad03b2) (w 0x7b433581ed07fe 0x1eec35a82a88027 0x175450c40618f82 0x6660f3827f014f))) (q (q (w 0xa5c357887b077d 0x2a43d641d185be 0x2dd43e040a98026 0x165451641d38fca) (w 0x16b42a641d98382 0x154a0fac595037a 0x83e2ca81bd0b5a 0x1a92132c3391299)) (q (w 0x40c19c88890c46 0x2ea45a9818a85df 0x31e408183391112 0xdec1be84e885eb) (w 0x13a62db8890877f 0x1ebc3ee80c11be5 0x5f438d451787fe 0x15761c6874a8a7f)))) (q (q (q (w 0x1efc3d7830f1a71 0x136426e855d1c1a 0x21841ff841b0036 0x106c1a780bd03b2) (w 0x2a4362886107fe 0x14fa0ecc50d0c5a 0xb74054453f951a 0x13741c689488abb)) (q (w 0xffc20d801b09b2 0x35c42a9466590c2 0x199c331859d0c2a 0x1ebc2ca830f0cd7) (w 0x15743328e0d0f7e 0x106c1a780a903b2 0x143431686c507fe 0x199654f824683b3))) (q (q (w 0xd236eca6303b1 0x311c5d046df80f2 0xe5430a8d27055a 0x1f0c18786670cc6) (w 0x9041a446e38fa2 0x14fe187853f069a 0x135c373c19b05e9 0x218400d86e3017a)) (q (w 0x1ba600983ff0836 0x1ba2376c30f0ccd 0x22e236ec1d90dba 0xb8c37146e98546) (w 0x4c0ec86dd0dd2 0x21841ff841b0036 0x135c17780a883b3 0xf421f46dd83b2))))) (q (q (q (q (w 0x3046cd81290db2 0x1b72374c3ff032a 0x1b7643080bd181e 0x145a37cc6150559) (w 0x1efa381c6e911fa 0xe041c68dc11c1a 0x18fc16981e10e06 0x6c19c86a50c46)) (q (w 0xbbc43083ff0836 0x135c00986dd0dc6 0x106c00d84d909ba 0x1b760ec886107fe) (w 0x1eba2aec2df0ab9 0xe02381c7bf11f6 0x6c70686e9071a 0x1c1643083ff0836))) (q (q (w 0x157436e8c0f0fa5 0x1c3e43080bd0026 0x14fc5d481970f55 0x1f0441587e50206) (w 0x136438280bd0dba 0x6c38786e309ba 0x4c1ff841b10c2 0xce40ec8ca88a7f)) (q (w 0x1c1426b87c10e06 0x76638784dd09b2 0x1f943a483950dd9 0xb8c36e853f1056) (w 0x6c38786e303b2 0x137426c88610836 0x2f4a0ecc01307fe 0xc3438d453f8b16)))) (q (q (q (w 0x303c05446dd860e 0x1f4a371c861017a 0x218405e80130e72 0x2f4607855d052e) (w 0x1f6a371c6e310c2 0x1ee2387c7b70192 0x6b42b085530b16 0x167415683b30772)) (q (w 0x1844376830f198e 0x76438187af0c2a 0x1b8c1ff841b069e 0x3d436347198152) (w 0x30466383b3087e 0x106c00d81d90e32 0xefa38cc86107fe 0x30a428b83bf8ee2))) (q (q (w 0x366c1df472d86be 0x1bb43d7872d087e 0x6c0ec8719072a 0x1b8c43083ff0836) (w 0x145c66443bf8152 0x145e1ff835f1852 0x145c21f8d9b1991 0xdf424387030192)) (q (w 0x6c05483bf06fe 0x1b8c43083ff0836 0x121e37c8662877f 0x1f9228bc0130f89) (w 0x2f437184d70dce 0xefc28b82e310c2 0xab437781b4877f 0xe543318615188e)))))) (q (q (q (q (q (w 0x6c1df86ed061e 0x4c1ff88610836 0x3c4d58834877f 0xb4c089810d03b6) (w 0x1c6614b83391112 0x1efc67f81a905e9 0x1f8c20e80bd0192 0x1f4441588170dc6)) (q (w 0x4c1ff81d9077e 0x131c1c441d989ae 0x137426c8704877f 0x16542d48552898f) (w 0x1574580841c8dc7 0x2e22382c1d907fe 0xcec353472d8676 0x1eec06487de8e67))) (q (q (w 0x1cfe19d8cd28e73 0x1934354833b1269 0x1f3417182f48e87 0x66c3a9ca970d5a) (w 0x218405e84d70026 0x1e623b1c4c70f62 0xbd40d0818f127e 0x2c2a3b3c7c31172)) (q (w 0x3c49a838900f2 0x1dae1e8825d1092 0xdc1c4838b000d 0x2f40a3814b0ed6) (w 0x61c0c586a907a2 0x193426b81030672 0x1d8c3b3819b09b2 0x131c43080bd0f62)))) (q (q (q (w 0x21da003c4d70026 0x1abc26584c7926a 0x2184675870e8ec7 0x22fc466867e8ecf) (w 0xcc42eb89350b62 0x1c3619b870d1026 0x228a373c2e30dcd 0x1b9c3e54849861a)) (q (w 0x379405e84d70026 0x135c003876710c2 0x30ea003c70503b2 0xb8c28681030336) (w 0x8d40378b3a8ecf 0x31e443dc103026e 0x1d9c40c81a90996 0x74c171841d017a))) (q (q (w 0x76438280070fa6 0x18b41ff8435082e 0x1ba2003c4d70026 0x70469141d3818e) (w 0x2a2374c32103b3 0x1c52382c55d0e32 0x1c25487050236 0x1c560e0853e8e0b)) (q (w 0x73c0f085671021 0xce41d983b905a6 0x1c23f84ad198e 0x4c3e5855d052e) (w 0x1ba440b47678e0a 0x1c1400987cb0ece 0x331c1d98c1e8ecf 0x12b423f888901e2))))) (q (q (q (q (w 0x233614b855d000e 0x233247dc0f1183d 0x74405447058e0a 0x1c620e8c0130fa2) (w 0x1d9c38281d10aba 0x746003849f09ae 0x11fc25484ad198d 0x24d413d80988e0b)) (q (w 0x1e40b3816f02f6 0x131e35784c68e33 0x2b123b3c47f198d 0x78462448cd83a6) (w 0x40c61b818b11fb 0x1e640ce88cd0f5e 0x1f7c2df85f504ee 0xce432686ad0d52))) (q (q (w 0x143c41e87e3152e 0x1c26b84dd0952 0x23360e880130f86 0x2a123b3c767000d) (w 0x21c007806d19d2 0x61c0c581470296 0x9dc07883390f32 0xecc6ee843f04c2)) (q (w 0x67c6b287df0ece 0x18b41ff8435082e 0x4c3e1849f09ae 0x1c25688cd0fb6) (w 0x28bc0ff476783a2 0xb5c1988627037a 0xd3c0ef806905b2 0x37420f8869001e)))) (q (q (q (w 0xbd417180bd01a2 0xffc3b382e30352 0x1f6c00987c309ae 0x131a3b3c1d1119a) (w 0x1abc32686a5066e 0x24fe19b8c348f87 0x1f6c3b387c30fc5 0x127c26b81d1119a)) (q (w 0x78440841d1800e 0xa3c30c8bf70ac2 0x10fc078830f055e 0x1c3c38283b30772) (w 0x1f2c0e882a307fe 0x1c1600384a90026 0x85a3b3c1071151 0x30523e1c27d0506))) (q (q (w 0xb8c37383390ece 0x4c25487cb0e0a 0x3382382c00709ae 0x1ab435487bb0b7e) (w 0x1efc54b83390c9a 0x143c26b80c90fc7 0x1c23f84a709ba 0x2b143f148a983a2)) (q (w 0x129c45484dd09ae 0x1f8e003847f0a1e 0xacc45583431139 0x380400b801d0256) (w 0x107c40b849f09ae 0x1f8c3db870f07fe 0x1c140e882a3000e 0xfc7))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,38085627898353250938314837),(9,544992735355641897),(16,66498889919009148279898245),(48,2765598695638565657214180729754052746445324312),(58,92369178460297),(59,131953274978448),(74,68010157747887788702957702),(83,8892371071810695118993),(84,6198790622437203173461),(86,414377896640176147),(89,1121523314164293729),(135,14429642884),(161,123315119582654135588864081),(167,1126021967399051411),(186,1004423673317326988),(190,68725651120160),(204,132506654728337),(232,631387505663442293449156108340),(233,15089873549292728426517),(236,12617949353),(250,132506319167657),(253,137454121820307),(254,1035925232752582793),(263,132504305901737),(282,67103500276664964442407060),(284,1067474069577007252),(291,88859885128367218314510342),(297,101167217893526),(300,69826371084375),(306,1148519071593341078),(310,1639378441399410732),(311,277325772619590373231051546670),(325,131956429430928),(326,1148557009912176828),(330,88255421988844984502124548),(336,382835108740366361),(338,4501446951832683716645),(340,42540326452410889806135926146932146200),(348,846777897163571333),(375,1153061707239063705),(378,77077212183556587835826324),(380,1135011022027194523),(383,124258908332187),(384,90713736257556),(394,4575067281746565644332),(402,140203706269883),(408,17114325164),(416,55616122297514336965156958),(418,3136315798696392441860),(438,8191322758109539254407),(448,224306412503116),(455,4612235519711716900941),(475,38387453479846891496267846),(478,1153060609605738557),(479,1139534415615705294),(508,9335174030110164943016),(509,68725181653069),(512,50583642480708),(546,213856219611140),(548,1121523314164293758),(551,77380439978837199902269574),(553,14966907031),(556,972895731106570390),(578,52232909922324),(579,563000534983155748),(587,9371954918370892693659),(590,9224385468831423414426),(611,1148557008301686958),(628,1153061709319471277),(651,756671264831758421),(671,127006747730084),(685,6936791021113813647494),(686,6826110525332521672789),(695,563017031214342189),(710,1148554810352263394),(738,279808000370424894123485380652),(749,77380144848956864486310063),(763,508966138500743209),(804,69825297096763),(805,1153061709319749852),(818,88859885128367218314510359),(821,8560172024453847810101),(826,9335070436322008604836),(833,342311506039349254),(840,572010485164728352),(841,109411541114962),(867,342311506039324676),(868,1153060609606779054),(869,216055242866692),(870,108099036648620036),(871,141304224751742),(872,99516876472454),(873,213858904293420),(874,222652312633348),(875,3318039),(876,224851335888900),(877,7748447747163028619411),(878,222105442885678),(879,7231862348606625349765),(880,3318025),(881,1139543210030604452),(883,1148539962112811156),(884,16980025513),(885,3350805),(886,68726725247029),(887,161083554308100),(888,1153060608666992819),(889,240188478282967624695062650886),(890,3186971),(892,67623992074276),(893,76473782525632611971645460),(895,3219749),(896,3252517),(897,9297969744653612449816),(898,5172569084154551357341686169264213),(899,3350821),(900,3186983),(902,77078356129417375983206496),(903,8264952076524132671509),(904,3350823),(905,216057927548972),(906,127006747828393),(907,1044959372659425413),(908,5131994374424177701526197203173509),(909,222105241501740),(910,224854020571180),(912,213861052039244),(913,216060075294796),(914,4575224926977527496780),(915,122604070322238),(916,3187007),(918,9445881505701805949078),(919,3350847),(920,1040435979876663446),(921,1153061708313116847),(922,3219781),(923,3252549),(924,8855247886883912065045),(925,3318085),(926,1044962122311188615),(927,1148555359436914863),(928,3252551),(929,1148557009174118589),(930,3318087),(932,222657145061452),(933,405366852517666837),(934,1153061709319880894),(935,27112816739),(936,1153061709319823535),(937,631425892784709594283846271016),(938,4132476041012858945552),(940,3318097),(942,3318109),(943,99516943638678),(945,140204712927406),(947,855785095612801159),(949,626469901239625466643548856454),(950,54429382639636),(951,18135842856281025699545094),(953,1044962122311188649),(954,9445872513899875238061),(955,1148519071996018838),(957,77380661380311127192035504),(959,3285357),(963,140203907670182),(964,117112149426308),(966,3136320334185749331972),(967,382843355748802580),(968,9445872497403912134830),(969,1153061709319749822),(993,132503634845865),(1009,5172569092012606078324923223957589),(1046,463924093772251215),(1047,1139548160517644476),(1048,382835107532316694),(1049,104465954152598),(1050,846777897163497605),(1051,69827377741886),(1052,51682885672982),(1053,779213455983067284),(1054,1837521980522930254),(1055,69825297276990),(1056,382838957635182617),(1057,9408812373322977894598),(1058,923346238124015764),(1059,122060220833945),(1060,27203708975711765798494254),(1061,1071984270166614182),(1062,572024230469492798),(1063,1153061708313116883),(1064,1153060609606951132),(1065,1153060609002799323),(1066,15101321420),(1067,51682885394454),(1068,117107988676740),(1069,1130524467246309524),(1070,633901773859697305627943149716),(1071,1153061709319864540),(1072,50583374045204),(1073,999917878962176153),(1074,192970331111500),(1075,84122774159492),(1076,10268893316),(1077,1067452076055724084),(1078,119305065365528),(1079,136903761535072),(1080,119307280253024),(1081,119305065463832),(1082,936832844864536709),(1083,1153061709319733436),(1084,8302007694811517321352),(1085,549711875151950662093159694470),(1086,9445881516150925017260),(1087,119307280056404),(1088,1148557009912398040),(1089,4464621033075656753200),(1090,119307280056406),(1091,140200081932438),(1092,140200082030742),(1093,1121520016703504534),(1094,572017632124526614),(1095,572017632124526662),(1096,1153061709319864508),(1097,140200082055318),(1098,1148557008301686972),(1099,7342659923133277651031),(1100,855768601864618126),(1101,999883789940473998),(1102,37480869840641306955325488),(1103,5132068656567198261872026636910624),(1104,1153060609002799292),(1105,3320765255823988736044),(1106,117110136283270),(1107,1013430876867567764),(1110,1076422440597127216),(1111,828761849185280148),(1112,972861642084778119),(1113,1139529467276443796),(1114,121510666346702),(1115,14832804046),(1116,101715093651496),(1117,1841985443277717510),(1118,105015844151461),(1119,1153060609002676412),(1120,47834460618772),(1121,139100570427540),(1122,855785096015585430),(1123,1148557009912398008),(1124,69825498669118),(1125,116010826121366),(1127,752158315597078564),(1128,572019281996005438),(1129,1148557009979449525),(1130,77380587593332631719485609),(1131,117111210000518),(1132,38387896282777701094899756),(1133,10805018672),(1134,121504424476732),(1135,69827377725500),(1136,127558517137613),(1137,8855482114753982767310),(1138,113260906021007),(1139,136904768684185),(1140,8117549295912521187534),(1141,8191210156570895892622),(1142,69827377725493),(1143,628941247698974383220416757902),(1144,140204511707358),(1145,1017933926403367090),(1146,45633759518740),(1147,83023128215684),(1148,115458788458643),(1149,83018967064646),(1150,1080995313551204495),(1151,201766424133708),(1152,33854018585810625662386222),(1153,314470623997072400450039939135),(1154,572010484829143110),(1155,136904768675993),(1156,1153061709319880926),(1157,255042852133805447216663412740),(1158,2140029502323630850052),(1159,8707908162155446968402),(1160,9298240004618700030148),(1161,623994324093810174514053849224),(1162,139100905971886),(1163,626473225859542464713911304240),(1164,140204511707231),(1165,1745043),(1166,136904768659609),(1167,828761849185075333),(1168,13826097307),(1169,68727664902197),(1170,76171182117836391251017861),(1171,10134536324),(1172,101167217803412),(1173,572010484829167686),(1174,140202498285778),(1175,16980336855),(1176,15053115172981817532478),(1177,7674768860557446594696),(1178,16980091054),(1179,16980353230),(1180,414377898519330841),(1181,130300517498972),(1182,101167217688724),(1183,9445881522749269835967),(1184,12147925126),(1185,9187163169526385188888),(1186,137454121795771),(1187,563003286044188704),(1188,405366852517666820),(1189,137997232881726),(1191,69827377856604),(1192,238708374114467845),(1193,1139534965237235890),(1194,77380439978843247753199768),(1195,130300517498933),(1196,139104127500494),(1197,62126433837088),(1198,53332622934041),(1199,633898146676441616215547707565),(1200,9445818464106941382829),(1201,1153058409375523029),(1202,563003283896442905),(1203,68723637919776),(1204,140204578291884),(1205,563003283292422169),(1206,68727664943149),(1207,508960090515308561),(1208,218254266122244),(1209,116562259910788),(1210,67623992074260),(1211,75868175800576053846638739),(1212,53327991832584),(1213,1144052860663316653),(1214,1017933926738911410),(1215,999903583431557270),(1216,8338896708499991388338),(1217,8707908162161353261224),(1218,990912327162527892),(1219,83015275585556),(1220,563017029335531597),(1221,4132561606655657492524),(1222,4132561614353581309996),(1223,855785095948501142),(1224,1837530776884428881),(1225,103366442524836),(1226,14295416979),(1227,1040433780048076967),(1228,131404458352762),(1229,12349513901),(1230,136901345706132),(1231,563000536660877337),(1232,563003285439946777),(1233,217707194990636),(1234,563009333223923732),(1235,15503515688),(1236,217709342736460),(1237,12685058222),(1238,68725651431484),(1239,563000536661000252),(1240,140754468642997),(1241,851279296895164548),(1242,8707709976289488437393),(1243,8707908162160346415238),(1244,756695457309204614),(1245,62126567981073),(1246,79172421296209),(1247,972895731106103391),(1248,1139548159443697837),(1249,32988100558865),(1250,136901949825174),(1251,1139538264241578148),(1252,108307600261140),(1253,990895282853150867),(1254,12818284576),(1255,62126433763345),(1256,7674638263316085088398),(1257,563000534983155732),(1258,104465953898547),(1259,72845455256526777146785932),(1260,120960776315013),(1261,594278926303732227210487120008),(1262,999903581149773966),(1263,563003285440167968),(1264,1013422079700615318),(1265,67625669918740),(1266,68010194893611054185111712),(1267,136901949800601),(1268,1121523864994226360),(1269,4058752127208035762198),(1270,9408839390520346411162),(1271,7674633757517434462344),(1272,572024230469492830),(1273,127558852591782),(1274,136904701427878),(1275,8117414164280642797713),(1276,77077544414117043620905126),(1277,118761685827731),(1278,79167588868105),(1279,140754200355000),(1280,1153061709118447806),(1281,109413756452999),(1282,1144046262788087982),(1283,8117414164280978440340),(1284,38387490413869084560539692),(1285,130857454854319),(1286,65288783476258500376731781),(1287,69827377872990),(1288,9445746394417134698656),(1289,77380144799408473029337248),(1290,7969822190145161576581),(1291,136904701575352),(1292,1071953480082833553),(1293,127005942497455),(1294,1139548161390158012),(1295,137451705696443),(1296,1013431976379195542),(1297,990895284665188500),(1298,126451958226985),(1299,1153060609606951100),(1300,1044962122310688903),(1301,572025879736934494),(1304,1040432680938946695),(1305,8191210148874247389329),(1306,131403989008559),(1307,9445881522745175900341),(1308,138004548878532),(1309,9408852906269715611798),(1310,9261094285200233324638),(1311,4685981960860727042096),(1312,132506990731460),(1313,131951059410985),(1314,1017928977191755954),(1315,999900284091367574),(1316,101167217713300),(1317,8117414159882596286597),(1318,1080961229026295973),(1319,139104932995256),(1320,136901949825159),(1321,9335065929974743187604),(1322,130857454854342),(1323,972878685320454292),(1324,9445872513899606802629),(1325,69827377872958),(1326,9445881516150320775340),(1327,37783101318059662709923844),(1328,131949516365865),(1329,17114243225),(1330,77380587593326033843429396),(1331,1153061707238981804),(1332,1130522268155822230),(1333,140199880671404),(1334,7933045805483725848723),(1335,14429888659),(1336,387322213545590788),(1337,4575283472122610548780),(1338,123315119582646988293447712),(1339,572010485097603104),(1340,1148557009375387838),(1341,1148540514956067020),(1342,1139529467276443829),(1343,139104395993269),(1344,122609976590540),(1345,14967038156),(1347,6494033124651959435400),(1348,6494033124651959386247),(1349,508960089911697440),(1350,8389361723),(1351,69827176046639),(1352,69825296998447),(1353,103366241058964),(1354,1148557009375576286),(1355,140754603188446),(1356,1148557009375445182),(1357,310765968152494085),(1358,68725651152941),(1359,468430992672219143),(1360,382828510462550021),(1361,3837386691975785865248),(1362,140754603188439),(1363,1135029716073300092),(1364,77380661380308928101482672),(1365,1513271053555212304),(1366,2515249074903823188992562502352900),(1367,8523595835),(1368,990910129817288852),(1369,1153060609606778989),(1370,572024229395554336),(1371,69827377455136),(1372,108312969494662),(1373,1040435979474034838),(1374,631425591586668718407550746814),(1375,122604070346814),(1376,105011884277854),(1377,118210252128422),(1379,9445881522748665897167),(1380,1148557009375445173),(1381,8892262985418631422092),(1382,1148557009375428796),(1383,15053047628335000698926),(1384,68725584339004),(1385,222105241526313),(1386,139102516584612),(1387,69822209974304),(1388,1085495069049110703),(1389,1148557009375109293),(1390,567488191557648428),(1391,38386863166017186210103340),(1392,1139540462862188716),(1393,9335119953376042066052),(1394,131400163344478),(1395,633901773564580931693564182716),(1396,7674638256168252850309),(1397,1153060609002537147),(1399,1085494517078286505),(1400,77380661366798129219485894),(1401,9445881516150320652460),(1402,1824027674583752780),(1403,1783495277937418316),(1404,1004420928631717972),(1405,1121517267924459668),(1406,140202162454706),(1407,1148557009912430780),(1409,121502545199136),(1410,563003284902903825),(1411,72845455265533976401526924),(1412,68722698330144),(1414,77380661420845722727334094),(1415,8523395679932774531204),(1416,8117490733720645304465),(1417,9445881522748665798861),(1418,7674638264415596716172),(1419,8892267488468502978700),(1420,1153061709118578863),(1421,6493974569610130817159),(1422,1144046262788169902),(1423,959370086871089316),(1424,1468220762757849127),(1425,4132561606656395673604),(1426,277331515423093440838376136765),(1427,8560081976655523119113),(1428,468430992672694351),(1429,32988368936977),(1430,1148538315999994054),(1431,9408961004756541432034),(1432,76473782548133020070199364),(1433,139104932864153),(1434,9335178533710866424028),(1435,122601385640006),(1436,9335065929974743072916),(1437,10402971780),(1438,117661771554950),(1439,123709488251033),(1440,127556503502957),(1441,1153060609606516909),(1442,855785096015429767),(1443,131404995559591),(1444,7969961814927749488775),(1445,69521204589670402033369222),(1446,1035946675980648595),(1447,689131017068421254),(1448,7969822190145161560199),(1450,1085495068713197741),(1451,126455112474729),(1452,626464158657640977000998150292),(1453,9187550532977523703905),(1454,136901144469657),(1455,129757943226532),(1456,140204444623032),(1457,6789122479188201316485),(1458,136905037242564),(1459,6457112614906776092808),(1460,10134634628),(1461,1237124),(1462,959367887847833733),(1463,972895731307823254),(1464,136904701427847),(1465,136905171460193),(1466,414377900465627161),(1467,4685981953163004616783),(1468,101167217918085),(1469,9445872506202488479932),(1470,972895731307823239),(1471,131404458352765),(1472,137454457340082),(1473,990910679573217413),(1474,53327991848980),(1475,8818543570815791923350),(1477,77077913344508114605703313),(1478,391859898503315476),(1479,29140279730208),(1480,8301967182757513920662),(1481,9445881521099398504670),(1482,1085491219885859020),(1483,9445881516150522241214),(1484,8191295734861366821014),(1485,1067452079008948356),(1486,1153061708313141438),(1487,1153061708514320574),(1490,1148557009912340655),(1491,1121518367436087446),(1492,6789163011584847675537),(1493,1148557009912316094),(1494,972894631594926228),(1495,53330475032593),(1496,1153058409979633880),(1497,140754200355032),(1498,999917878962176135),(1499,9445746397715736666272),(1500,8302007728900203028615),(1501,1121518367436087431),(1502,1121528813937500375),(1503,1139543212446990500),(1504,1153045214564942040),(1505,8707908162161957347509),(1506,972894627769155719),(1507,1130525566757953671),(1508,572025879736934462),(1509,9445881507354093682848),(1510,990910679572709523),(1511,77380144857966262831538351),(1512,138554573168781),(1514,1013428677710069908),(1515,1153061706366836926),(1516,1013431976446263501),(1517,1135039063399170237),(1518,999919528296767623),(1519,508967238012370985),(1520,68723033915428),(1521,8892253978219376681096),(1522,83572547723273),(1523,9445818463007429746864),(1524,69521425955105635693084806),(1526,120411020517526),(1527,97867676172351),(1528,999919528296767638),(1529,8560307171481238175876),(1530,8302007711854148894868),(1531,140199679279254),(1532,53330340872209),(1533,1139543211977179324),(1534,140204713058524),(1535,1148557009912266936),(1536,1139547611097530552),(1537,9335065929974743187652),(1538,1148557009039925461),(1539,1040432680939102358),(1540,7859141737249454194841),(1542,98967322140813),(1543,12148088980),(1544,1148550408278778001),(1545,84122639941766),(1546,10268876934),(1547,1013422626436186257),(1548,136905372655769),(1549,1144046262788145329),(1550,77380587593334832286630057),(1551,47834460635158),(1552,1837528577726980174),(1553,1153058409375604949),(1554,71335183664430754255143077),(1555,3837386660635610390535),(1556,15503769769),(1557,1842018980395655174),(1558,563003285440069692),(1559,959366236768223379),(1560,1153061709319880876),(1561,8302034716959037333646),(1562,9445872513898734149806),(1563,104464947396761),(1564,563017029805056045),(1565,5030592243528567713122289458528404),(1566,230282539526668469289428901894),(1567,8560068465856640852101),(1568,1013431976379072665),(1569,1017926228882333860),(1572,131957436235919),(1573,1468229559052197894),(1574,136901144289343),(1575,121504558719036),(1576,77078245444430635421286422),(1577,184665178586120209),(1578,954875284410507429),(1579,17181909161),(1580,1139538264241643693),(1581,1148557009375518910),(1582,468400752277233669),(1585,9335178463333262827537),(1586,1148554810352271544),(1587,130306356584580),(1588,77077802650529023699435670),(1589,1130525566757953686),(1590,1148554809748234424),(1591,572025879535558743),(1592,563003285574426644),(1593,6789212564924643917876),(1594,131406002446470),(1595,70126220951341722831732870),(1596,761196308224704647),(1597,70126220951341720818466950),(1598,81917173448740),(1599,136904768684201),(1600,1139548160853287132),(1601,76473782548137974784761938),(1602,1148557009979580604),(1603,75264192569184845861036184),(1604,81917643235364),(1605,1139547610493493461),(1606,1153061709319676092),(1607,1153060609606721597),(1608,9187541525227841986773),(1609,9445746396616225054880),(1610,37480131907821365780660300),(1611,572010485164728345),(1612,999903581619470471),(1613,4685909891720273322016),(1614,1153060609606910157),(1615,116561924366501),(1616,1139532215988297893),(1617,9335174030110970511548),(1618,77380587593332632860598448),(1619,1139534415213011092),(1621,761192459732680849),(1622,1148557009174143198),(1623,140754200363177),(1624,1153060606586691772),(1625,121510263562405),(1626,139104932995241),(1627,5192910944804581875748044407046296),(1628,1144046262788169905),(1629,1148557008368713906),(1632,423386199231766547),(1633,8560118005452407775367),(1634,17115717215089039464917264092310323204),(1635,4649011904371877331020),(1640,9408884439712303276198),(1642,131947905556497),(1643,1148557009912447198),(1644,1139548160517742780),(1645,9408852905719624155286),(1646,9445818456959444689056),(1647,1139534415213011140),(1650,3763487110841554223108),(1651,38386900045993434027507756),(1652,123709689569425),(1654,1153060609606779053),(1655,1022438075987951764),(1656,53332622811168),(1657,16711876777),(1658,1121515609998917656),(1659,9335137999664684073136),(1660,8781695141205238923414),(1661,1080990362929848399),(1662,9187559531922454118424),(1663,1135008822265348120),(1664,191870819483724),(1665,15973802153),(1666,5152328797761643523430703074508974),(1667,9335183005970116976790),(1668,1475820599486753849348),(1669,18135842874295424141901830),(1670,7969822195092963901585),(1671,2140029502325107515398),(1672,1135008823070654488),(1673,436899197473169440),(1674,572017632325853246),(1675,9445818464107209556137),(1676,122060287959187),(1677,1153060608667254963),(1678,99517547618454),(1679,3542193746401240399948),(1680,4686022496006420889679),(1681,103366241099940),(1683,1783478785128718412),(1684,13503521126143398363185),(1685,1121500772364001430),(1686,99517748945029),(1687,1148555359906676908),(1688,8744770122914773704864),(1689,8117526774614708363397),(1690,572025878663061566),(1691,117661570228361),(1693,3763541157889266212870),(1694,459421593857802316),(1695,71939609680763667063554182),(1696,8707908154466382413956),(1697,309519165997544756920166334510),(1698,589329282504707858800415850583),(1699,116561924366485),(1700,6789163015433339715717),(1701,963883583310864535),(1702,999903582089322631),(1703,7969961814928219381896),(1704,9445746397715535364256),(1705,9187491977934352736390),(1706,9335065929974877429893),(1707,8191327264456402321558),(1708,7932928701997742456968),(1709,68723637919792),(1710,33551012259561783922475052),(1711,224854221955118),(1712,53330475089945),(1713,3837161484502867968005),(1714,42374172999981008267325882664245002392),(1715,68726725238869),(1716,140754603163873),(1717,10805035056),(1718,3136185196506557620230),(1719,126457663250599),(1721,238717171012993045),(1722,69827377856572),(1723,2576175538225075449395465706487852),(1724,860257356205662311),(1725,382843355748802585),(1726,69823768117495883099472025),(1727,53330340872217),(1728,126457663250575),(1729,62126568210473),(1730,810742502202318997),(1731,68723436593188),(1732,572024229798355023),(1733,1013428127954239648),(1734,68725584339012),(1735,140204712886384),(1736,8523726907),(1737,490945691066671136),(1738,68726725271643),(1739,3468402264857574121497),(1740,15053106176229332729888),(1741,1842020078028251140),(1742,68726724976693),(1743,1639378441399312428),(1744,104465752727702),(1745,27203708975711765798461486),(1746,117661570228375),(1747,15053052124237509902368),(1748,108307734503444),(1749,631425591586668723356292612286),(1751,4575224926977527496773),(1752,626472621544323758562007515284),(1753,12148088853),(1755,123709958054101),(1756,631425591512845717163984273598),(1757,222109872152620),(1758,21104030036377521739939954747970674732),(1759,67102983902946036691419280),(1760,563017029469773901),(1761,34088887328785),(1762,16980385918),(1763,554003234286264358),(1764,4685981958661636603942),(1765,122408351358898278440075296),(1766,2140029502325107499012),(1767,468430992672546863),(1768,116561924366473),(1769,563017030140862524),(1770,118207567528083),(1771,391835709247488007),(1772,810717210481524788),(1774,508963938873499696),(1775,62126567923729),(1776,1035923583082487951),(1777,77078245372382394145046678),(1778,17114833121),(1779,436900846203625504),(1781,20771175325707727691258799827561127942),(1782,1148557008301703358),(1784,1783494178157273166),(1785,123616465476733266517180420),(1786,4612194982365590298672),(1788,9408875429213171417238),(1789,16980353120),(1790,1139548160853287093),(1791,572025877991931983),(1792,307038147467718293178493861892),(1793,1567320846489067599),(1794,15053115190025522962517),(1795,140204713058535),(1796,2535578528042909876172648364752940),(1799,37480242588286357860892692),(1800,722988416932649641539545645060),(1802,6612379995671306050116424070217734),(1803,16980025497),(1804,5922721114836959459402475278508036),(1805,137997233012830),(1806,76473265944723366846775390),(1807,7305658334849832984711),(1809,117270416693082401068769324),(1811,101167217819798),(1815,7305658333200229924999),(1816,29140078370836),(1817,4021858607171692167176),(1818,314474250221092894978391728190),(1820,232759024658543926704322306069),(1821,572019281391763503),(1822,119860458823823),(1824,108099036849946628),(1827,1139534410984439832),(1828,9445872499605216673888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610774,get4 s2610774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb217ac2f50fa1 0xd342fa82ed0492 0xbd2454c2771376 0xbd608d87d119fe) (w 0x5a403e8149042d 0x304a455c93502de 0x222417a8767053e 0x33fc081819b0672)) (q (w 0x1e5a17ac11b0fa2 0x51c0a5876b010e 0x8d40c586a91152 0x66c08183390ea6) (w 0x1c1417a86e70c9a 0x144426e883d0e5e 0x4c003849f0a1e 0x1e5a3a9c4d70fc6))) (q (q (w 0x62c3e680871152 0x21a454b83390d5a 0x1aa23b5c19b001e 0x1ab4443818b11fa) (w 0x22a6081819b0672 0x2336171864d152e 0x1d4c06880dd0ed6 0x1cbc288850f05ea)) (q (w 0x1c26e883d0026 0x1d4e26b87050fc6 0xb8c32688a91c91 0x4c3e587e309ae) (w 0x1c163828753102e 0x2140368ce90145 0x22c10b800f0712 0x5240a3814b010e)))) (q (q (q (w 0x62c0c382610f2a 0x18419c8ddd04ee 0x1861d5850d09ae 0x111411186fd0369) (w 0xacc30a801d0cc2 0x3d40798d7b055e 0x1823a9c0130192 0x307c0788753033e)) (q (w 0x105c66383b3061e 0x11fc24f862d086a 0x2a4382850d03a2 0x1efa030c007095a) (w 0x75c125476b9c8e 0xcfc18687090da6 0x1d6c14885610686 0xacc1d983bb0772))) (q (q (w 0x12c409582b10eda 0x5c00e80010e4a 0x32420f8e010726 0x4c1ff80610ed6) (w 0x14340e8800708fe 0x2f437340618e0a 0xa3c44441d789ae 0x1f1417181d7055e)) (q (w 0x331c1d9843f01e2 0x143423f801307fe 0x1c256870500c2 0xbd2003c1d1061e) (w 0x135c00980071bca 0x85a003c70500c2 0x1fd2030c335065e 0x365c3664007800e))))) (q (q (q (q (w 0x10ec28c801b0082 0x20e443080a50836 0x2a6c20f41d187fe 0x74e1ff81d31b36) (w 0x2a43d786e90f7d 0x146c1d6883c83af 0x75c0ca824b83a6 0x74425488390876)) (q (w 0x2dd20ebc00707fe 0x10ec3d881950496 0x1c1ff81d71072 0x92e00e834483af) (w 0x1e6217ac2390cf9 0x12a43f9432f810e 0x25ba1ddc00703a2 0x2f461d44b1832e))) (q (q (w 0x127c6c746cd8336 0xeec00381d10dcf 0x1e6c1718d0c83a3 0x18b421a841708e6) (w 0x75c41c80f10a1a 0x1c0e884b10a2e 0x75e117867e83a3 0x20e21ddc6231401)) (q (w 0x51c11a451781e2 0x20e40788892846b 0x9a46f546e9800e 0x17bc2fa874f0b42) (w 0x33141c083ad076a 0x1040638d9b0daa 0x20e407983ff0876 0x1ba637487d48e0b)))) (q (q (q (w 0x1c12244c6430911 0x5f44d182691bea 0x1bdc0a084891b2e 0x10ec02080c712e2) (w 0x20e4079841d151a 0x83c52e414187fe 0x5041a787df0d6a 0x50627d83ff0836)) (q (w 0x4ac0078191065d 0x107c1a286830022 0x35940a387df0e0a 0x12940cf818b030e) (w 0xce40a0849f095a 0x1f6c0798dd909f6 0x10ec020855d0f5e 0x105c374883901e2))) (q (q (w 0x1c31683ff086a 0x224a0a0c0a903a2 0x20e407880131172 0x50600381410faa) (w 0x1faa197c30f0ea5 0x305461d41d183a2 0x107c149824a8913 0x1bde15786e98566)) (q (w 0x92c158470587fe 0x14041c44709883e 0xcbc6b687048e9f 0x35b2197c041061e) (w 0x1d4e02087058192 0x37943f9476b8876 0x20e41ff843b065e 0x1e003814103a2)))))) (q (q (q (q (q (w 0x163c2e882830c0d 0x74612582b28283 0x65428c81d31079 0x1e00387f483a7) (w 0x85a125c297180d 0x1dca197c9351446 0xe023cccc070c4e 0x29dc6788d9b075a)) (q (w 0x137c08e80c70a36 0x224e31382d28fc7 0x8d2454c303042d 0x21ac68b40fb81f6) (w 0x292405442358fbe 0x4c45c80a901be 0x31c36c40a98152 0x303c054486b8182))) (q (q (w 0x2f242e68e0891fb 0x77c08982d6929b 0x23f44a082970aba 0x172434440a98152) (w 0x231619a88c48abb 0x76c47ec061186d 0x2a605487d49447 0x28b66148a051a05)) (q (w 0x10ec0e981951bcd 0x67c15441d387fe 0xa8c20b80c90e1e 0x31e4171887a945f) (w 0x292605e819b10f7 0x127c26b83ff083e 0xab2542c3ff0836 0x17b41a34ac58446)))) (q (q (q (w 0x19842b78dbb0d12 0x296a576c641061e 0x34a41a34b019b76 0x3243d84b0b8d12) (w 0x2a41ff841f16a7 0x1aec5174a85950a 0x1ee2517c0c90f76 0x17bc2df85c11a06)) (q (w 0x2e861f285369713 0x2a143e24ba38d76 0x25fc10b4a858026 0x25345854bd380c2) (w 0x8641878aed0d12 0x1d9c0ef88fd064e 0x374068800f11fb 0xe4c24f864110f6))) (q (q (w 0x2a439281a305c6 0x1e143a484df09ae 0x2a1427283930e46 0xd1a392c00709c6) (w 0x23b4003487b951e 0x37ec524494d8152 0x135c4a687f310c2 0x1c96392800709be)) (q (w 0x2f460a88fd10c1 0x1d240cd87851876 0x105c3208dc10e46 0x138c054862d086a) (w 0x1c9408182e309ca 0x36ba3c2c00709be 0x1c26f84e509c6 0x23f4366886091fb))))) (q (q (q (q (w 0xb8c39281030f0a 0x2a143168435082e 0x88c00e81b48d9b 0x1c9618786610566) (w 0x1c923c2c5c90be1 0x190470287070832 0x4c00380a9150a 0x25345ba8702929b)) (q (w 0x190432d86cd0546 0x1c0e1ff80a9000e 0x23f638188fd1509 0x2a1427284e31291) (w 0x1c47e88610196 0xe545c4494d8152 0x132c517894d071a 0x135c316843510c2))) (q (q (w 0x1c26f87b7150a 0x2a447e8b750f7e 0x1b3638186cd07fe 0xcd4030893505e9) (w 0xbd630f862705b6 0x15d45028335170d 0x1b343e247038ee6 0x25c46f846cd8026)) (q (w 0x107c20d80c30196 0x37c4380872491fb 0xed447e86410832 0xffc21d8041141e) (w 0x30c065890c8e4b 0x237c20e8c390c92 0x283c02082490e4a 0x190441b88390876)))) (q (q (q (w 0x2a4003801307fe 0x163c3cc46498d9a 0x20e43b5841e8e4b 0x1dae36680a907fe) (w 0x1d2407b82931c29 0x36ec1b086d70e8a 0x30f40f0830d0fda 0xe4c71a832705b2)) (q (w 0x3c4171811b0a1a 0x20e41ff843b0082 0x192436680a9000e 0x16a451c40f78ed6) (w 0xaca3ccc8510b2a 0xd14095801d067e 0x10641ff80f30d06 0x21521a2c0410726))) (q (q (w 0x67c18282a9117e 0x1efc3dd8c3d0d76 0x10d420b8e35068a 0x14341c9849f0c5a) (w 0x380c1b442a98082 0x343c3a2875d1b92 0xd1461e830d1b76 0x2abc71a82a90656)) (q (w 0xe4c05480070026 0xffc21d80410a1a 0x1dac32486cd1072 0x146c40840f781ee) (w 0x36ec504868c8553 0x23f41868c3c91fb 0x122247ec3930e92 0x38d4193819b0ece))))))) (q (q (q (q (q (q (w 0x18b421a84170942 0xd8447e448985c6 0x78415448fd8082 0xc9c15782d9067e) (w 0xed4343868d0c2a 0x122447e8d3b075a 0x46c1c98419155e 0xaa602080f105c6)) (q (w 0x3a244c0d1001d 0xaa421d490d80d2 0x2a400383ff1072 0x3dc3b586490d9a) (w 0x1edc1a28e348553 0xcfc61e43458726 0xeb41da851b0d1a 0x12840e988fd1a76))) (q (q (w 0x1041c98aaf068a 0x1dac41c83ff0876 0x192407b82a90152 0x20e2003c0070d9a) (w 0x10745ba86cd1c72 0x1f14054800707fe 0x8840da40078026 0x2fd2009c2b1055e)) (q (w 0x31dc2bb40a98206 0x28142ba40f78b22 0x154c5e8803483a7 0xb6412d8a048553) (w 0x20e43f1843a868b 0x2dac16b464987fe 0x3a400781df052e 0x1b363ea8c0f01ae)))) (q (q (q (w 0x21da3b5cc490311 0x66c63c47e38d56 0x23f669b820690ef 0x28141e582170506) (w 0x1644425877304b6 0xb5c14e862705b2 0x28be0de89c6929b 0x1b3417282dd0fc1)) (q (w 0x17542ba46cd800e 0x2a1627c8ba29493 0x1532544c0671511 0x85a5bac5a90b2a) (w 0xe7c1ae4b878b6e 0x2fae357874c9713 0x2fd62a78c670a99 0x1b62605c9711a4d))) (q (q (w 0xc46334c1386ca 0x2a2261bc54f0a9a 0xd842204a898502 0x30ee2cf8d429873) (w 0x30f625c84c90711 0x311625483ff0835 0xafa623c317057d 0x178c3544c5f863a)) (q (w 0x24b41c4850918c3 0x1acc31b4c678c52 0x32a61ae891098ef 0x131e265825b098d) (w 0x299a65ec4cb1781 0x17741c44af395e6 0x33162a08b74997f 0x8d23a7c5090e9d))))) (q (q (q (q (w 0xc6c49a87c30bb2 0x23f211ac5eb0cb6 0xa7442583cb0f86 0x1c960f08c070e4a) (w 0x248a43dc32b10f5 0x331e18788fd92ea 0x15e23c2c2690f09 0x7844a64cc98b7e)) (q (w 0x30e62728c389997 0x35ec491834f1681 0x1c3f84ccd861e 0x334e2ee8374999f) (w 0x33860c58c490d51 0x150407bc1e101ed 0x165c4398c7e99c7 0xe04609856699d7))) (q (q (w 0xa4c1698c39039e 0x17046bc82af051e 0x3c67180110fda 0x10d43f7810d0226) (w 0x32417280f1061e 0x1b344cf84a5095a 0x304e286800719d6 0x30e6614805119c5)) (q (w 0x1e3a609cc130fe9 0x35e416a4ce3803a 0x28b415787ed051e 0x1fbc43980c9148e) (w 0xb94366830f000e 0x34aa675c59718fe 0x25d46664cff80c2 0x3245238bd3037a)))) (q (q (q (w 0x14842388ceb0f82 0x14341728c7f0a5e 0xc3c2cb86bd0d66 0x1af43598c130d9a) (w 0x23b2609c7f3199e 0x1a5c42548ed8952 0x33360f08c0705b2 0x3332675ca03001d)) (q (w 0x40c23a4ccd8b22 0x165c63f8435082e 0x31fc00388709a1b 0x10d420b84750b2e) (w 0x304c667859718fe 0x83c1a78c2c90e3 0x352268bc6c119fe 0x1bc4894d258336))) (q (q (w 0x153c2a6800f0742 0x22246618627053e 0x345c5b08265037a 0x3434172830f0b2e) (w 0x1b344388c13199e 0x31fc21a841708ea 0x1fcc6098ccf0b2e 0x12b425288a28d9b)) (q (w 0x244e2cb8c8690e3 0xd72177c4fb05dd 0xccc4bf4c1387d6 0x175c2d6860a8667) (w 0x31fe1e58d3692ff 0xb6a4e7c191139d 0x7845168d0d866a 0x3de08980f69a2f)))))) (q (q (q (q (q (w 0x315a59bc35f166d 0x2f02366cccf0d9a 0x52c0b34d2789f6 0x242e1b2890a9a53) (w 0x17d2664c35f1991 0x65c4dd4d2b87be 0x34de4ac867c9377 0x5160a286f50df9)) (q (w 0x369a37ac27b042d 0xc3419f871d1a26 0x350e36a8dba9a73 0x352627284e31c1d) (w 0x2dd21dfc4b7077d 0x341a6b2cc810c3e 0x16a459a8d65037a 0x137c54b8828966b))) (q (q (w 0x24d427482169a0f 0x176a199c72d0666 0xc6e18d89350f86 0xc6c57587c317cd) (w 0xcca18dc5950b52 0x16c4a843338a2e 0xa74524821689d3 0x176e03082db0c4e)) (q (w 0x1e3a396c4771979 0x135c68341d183a2 0x2bae35c87ea8f87 0x1b3a5f3c6cd199e) (w 0x1b346678be709be 0x332a683c83917cf 0x6f46614ccb85ca 0x18be034813d0c5e)))) (q (q (q (w 0x1aac21a8ccb0fd9 0x1a32665cccf0d9a 0x21dc007829f189a 0x3a43bc2e51a4a) (w 0x349443b80d10c5e 0x332c2e08cff0336 0x1ec466782e517ce 0x1b3466786b70fde)) (q (w 0x1b32317cd0701e2 0x18be3178ccf0d9e 0x21de21a84171225 0x333c317811b0d72) (w 0x24d4573462f8d9a 0x315c66746cd95de 0x30d4500462f8c5e 0xef41574913974a))) (q (q (w 0x16c42848a66877b 0x24d433d8679126e 0x2d6a573c64d1632 0x27fc4084aef95ca) (w 0x10f407883409633 0x1a8c1e787928683 0x26dc4e34ba58c9a 0x226c5e981470b6e)) (q (w 0x16242f083d1079e 0x27d244dc1030a82 0x226c2f3837504ae 0x7a41a28b709137) (w 0x314a1a2c1031136 0x105c4aa41938326 0x95c16c489b886a 0x226e286889a92ab))))) (q (q (q (q (w 0x153a4dbc25d11dd 0x1f12571c54b15c6 0x177c2ba4be794c2 0x1eb42c287ba989b) (w 0x315e0e08cc498a7 0x243a4e4c0bd1391 0x2284513849f0c3e 0x74c2bb490f8b52)) (q (w 0x289e1478a1a83a7 0x212c10b89b70aed 0x22424dbc29d058a 0x18444f84cc58b6a) (w 0x230454d86c69997 0x502667c0f501e6 0x265c62641418b62 0x12fc33d4c4d842e))) (q (q (w 0x35c62e983889a0f 0x19fc6bcc5b1042d 0x19ec30f865115b2 0x15e46d285da9b1f) (w 0x24d40cf81e7150a 0x369e12686069b2f 0x30c250fca1f042d 0x36b649a83230bb2)) (q (w 0x183a6d3c2571b4d 0x36b44484daf8452 0x164c35b889a9b6b 0xfe46fd8a4f05ce) (w 0x260c6d7854c9137 0x260c114854c9b5f 0x376e08182da9bb3 0x12fe32784bf0cf9)))) (q (q (q (w 0x11d244dc89b0fe1 0x18de31c863705ce 0x1a2c34383291411 0x194456c82169bcf) (w 0x17546cb4de98c3e 0x328a6cbc9350646 0x1840c54ca38b26 0x37be08181389bd7)) (q (w 0x37c630485bf1c39 0x2d7a6fac4cb1141 0xb9c31d4b5f8b0e 0x37de0308aba8c77) (w 0x2bbe30f863f15dd 0x1704700ce1b0cf5 0x38162ef8c309c07 0x742704c5e50e99))) (q (q (w 0x135c54b4e0b81e6 0x383e03087309c1b 0x383c0308627136d 0x384e081813c936f) (w 0x6440954e1585ce 0xb9c52b4e1b80be 0x38863a78a9694af 0x22b2712c651170d)) (q (w 0x167431b8c310afa 0x127c33d86770646 0x105c3fa864d10c2 0x1fbc2868275086a) (w 0x218424f8912915b 0x22b43f587f50c9a 0x18450f48619136 0x2182456c67d0b6e)))))))) (q (q (q (q (q (q (q (w 0x16d464e48618d9e 0x244c3a783329227 0x193406487b10336 0x24d45a18a668667) (w 0x135c66b8bab04b6 0x21843fa864d0666 0x206a199c7c50d9e 0x19ec31f8aef1bce)) (q (w 0x344c0e88305061a 0xffc4ae84a7093e 0x65409280f301ea 0x1d246dd46cf89be) (w 0x2bbc343868b19f6 0xc14186867b0c7e 0x127c2538275069a 0x6544ae86cf1a26))) (q (q (w 0x187c4c146cf89be 0x160451f48618cee 0xc1470187ec943f 0x1b3c1a6849f0b12) (w 0x9d426f819512ba 0xd043f646cf8fde 0xb9c31b857d0b12 0x1f143f786cf0f62)) (q (w 0x10d420b850d09be 0x2a846a146cf87fe 0x20e24aec2750696 0x145c0c54a6781ea) (w 0x85c03084f90126 0x19442da85b70712 0x67c50e867f0c9e 0x1bdc3f583051bf6)))) (q (q (q (w 0xffc6a483ff14ce 0x10ea28bc6cf0cb6 0x2ccc3d846f786ca 0x1b3c28b8a1d8fd6) (w 0x10f228bc89b0666 0x137c06483ff1ada 0x2cce02089048d9f 0x16243f686f70d9d)) (q (w 0xffc21a84170c6e 0x32450e84df0a1a 0x257228bc3330a2e 0x4941a680f3061a) (w 0x9d426f819514ce 0x137c1958d388c6f 0xd145b946f7860e 0x23443cd87ed034e))) (q (q (w 0x137c34084351376 0xaba1a2c2e70fde 0xc9c4f3828f0dee 0x1fbc31b87b1068a) (w 0xe4453943458f8a 0x1ae41a287ea8c6f 0x1b3c599843c868b 0x1fac1a284df07fe)) (q (w 0x226c19985170d72 0xd1602c81288667 0x19fa199c3330fa9 0x145e49a867b1c4a) (w 0x3432367cba51c11 0xd7457146f783ce 0x15cc0f483749137 0x271a468c5e70aea))))) (q (q (q (q (w 0x15420ebc5b703ae 0x1a142fa495d845e 0x299e13486dc943b 0x282a599c4cb0a2d) (w 0x170c2e24bab8bbe 0xce40818ce08b87 0x327603f83a88b8b 0x37da67dc1af0559)) (q (w 0x15040eb8517136e 0x18455d8ae0936f 0x28f63118a3c9577 0x2e605c84990829) (w 0xc0e14e89450606 0x360c24cce311b75 0x344e032800e95c3 0x24c047825d1a7d))) (q (q (w 0x7f612681fc9a73 0x3552696c2971a59 0xb8c3b34d3f88be 0x92e16e824a8ecf) (w 0x2b1a661c2e31985 0x14244f64ac78d5e 0x329635d8ca493db 0x2b226a1c19f1b15)) (q (w 0x15fc51f4d498a0e 0x33361728ccc947f 0x35f26aac6ad1b59 0x1ab45734d6d89ea) (w 0x34e612a8d3895cf 0x1c9211ac6ad0469 0xebc5bb47258b1e 0x319e3118c6696ef)))) (q (q (q (w 0x2d62366c58f0d99 0xc8407682c109a2 0x1a0e01e86828583 0x35b2544c19d1511) (w 0x34407d4b5988ce 0x8d6190823481f7 0x22b2633c33b18cd 0x67438c48ad926a)) (q (w 0x35b65018b708e33 0x1826bec06114a1 0x35f44a04d8b838e 0xccc17088c31336) (w 0x230e0358d128667 0x18ba6bec6370be9 0x19446bc462f8afa 0x35e649a867b0cfe))) (q (q (w 0x85a43bc11b10ed 0x22b430f8651145e 0x21dc35c8cae9b5b 0x134c6a048778c5e) (w 0x8446d681bd0b6e 0x1ec40818d2519fe 0x21dc172862f082e 0x8446d643338666)) (q (w 0x1c0e0f087028c5f 0x248243bc62305b5 0x21540c581870126 0xcd443b8cd90b6a) (w 0x132c0cf8dad03b6 0xccc3f84cff860a 0x34961e58da48667 0x1c966818c290e4a)))))) (q (q (q (q (q (w 0x127c1a78a390cf9 0x171c2e08ce49473 0x37de11385f09a83 0x28ce0308a3317a5) (w 0x34ba701c14b030d 0x177c16d857b08a6 0x1504181821703ce 0xcec63044538662)) (q (w 0x1ac09c4c618a12 0x16242ee8b2e80d7 0x67c29b4e098a82 0x38a61f385369c4b) (w 0x114a715c6b71761 0x17841ba4453853a 0x12fe25f83889c5b 0xffc4608a390839))) (q (q (w 0x28e619980070afa 0x38d63e585831021 0x38de3d685830f71 0x38e63e585851025) (w 0x1c144bac33f12e9 0xed428d86870d1a 0x10f44828041075a 0x236271fc3ff09be)) (q (w 0x137c4828e1d076a 0x390e33e863f07fe 0x85a722c19b02dd 0x16dc25f445388a6) (w 0x2eac326893508a6 0x37643bd87f488a7 0x16a419980070afa 0x37a4598477b8a82)))) (q (q (q (w 0x152c1a78c59122a 0x391e2a08ad90b52 0x1dee3fa86ad0ef5 0x243c48a8da71491) (w 0x1fd26d3c5a90a82 0x1dec6d38e498d5a 0xccc003857d07fe 0x1dee199800716ae)) (q (w 0x8641178e430fd5 0x127c5af85550bd6 0x15042a5834f0836 0xffc003857d0b52) (w 0x391a3bdc3330ef6 0xffc19980070afa 0x15f42a0877b1306 0x1dee2d48333000e))) (q (q (w 0x2d5a721c62705a9 0x1dee19980070ef6 0x2cc61a783211661 0x30962a08c2516bd) (w 0x391e2d4857d16ae 0x243c7238da716ad 0x15f41ff877b0d76 0x1cc23bdc333000e)) (q (w 0x15dc12d835f11f6 0x1c2be81e71416 0x1dec5f348fb8a82 0xcc23bdc333000e) (w 0x5063568c5b0282 0x1a32132c2e304c9 0x189c2df82db064e 0xd7c07885770af2))))) (q (q (q (q (w 0x243e26f8905087a 0x3072392c2e30e49 0x307635d85a90996 0x2ff43e08a231b59) (w 0x230420d80c9093e 0xffc517854b069e 0x1dec2d480070afa 0xe47054a238666)) (q (w 0x28e40958125060a 0x369e1ff80c9032a 0x382e08182e31c85 0x320a723cae70f81) (w 0x18419a820f126a 0x187c6d38e471c16 0x1dec2d483ff1446 0x20643568db49447))) (q (q (w 0x2242511c5a91446 0x288c3f286ad046a 0x107a11ac77b0b52 0x104382841d0de6) (w 0x369c4828e3f087a 0x742379c3ff09be 0x28e407a80f3060a 0x7461ff80c9171a)) (q (w 0xd3c15981ad0dc5 0xffc51c841f060a 0x10ea382c5a90ef6 0x1bcc3f545578aae) (w 0x8d63ea82350b52 0x1e6463c80fd1571 0x132c0d48d65166a 0x2f43d882e30d76)))) (q (q (q (w 0x8d43bd87050192 0x1a0c48242358faa 0x146407984a70256 0xffc0ca88c1024a) (w 0x187c59846f389be 0xffc0e08b750dc6 0x19ea11ac2350ef6 0x139467246e38c3e)) (q (w 0x189c14e8c4c8e0b 0x288e0f0833105a6 0x114c51cc25b1459 0x340c1e581e105b6) (w 0x31343f244539852 0x114c147829d0562 0x14fc2a581ad0b6a 0x307c1a780f1121e))) (q (q (w 0xffc20b84351182 0x150451781e1046a 0xd7c19980070afa 0x333a229c77b1852) (w 0xe4c3dc8b8d032a 0x2cc646083ff083a 0x1eec4a481951535 0x1284598857f105a)) (q (w 0xe4c11a800708a6 0xccc46083ff083a 0xa3c03082da88a7 0x16dc078870903c2) (w 0x2e3407a80f31022 0x204c3db857f03a2 0x1c1ff84530fb6 0x74619982350ef6))))))) (q (q (q (q (q (q (w 0x1f04229cbab1b59 0x30a468183cb126e 0x31c5458c0a8e13 0x294384819501ea) (w 0x243c1af8c1f0876 0x15f41ff8c2903c2 0x1ce4199877b000e 0x3243dc40a5846a)) (q (w 0x1c3c2bf80a50fba 0xccc00381d10e72 0x288c51640a5846a 0x28bc003857d11f6) (w 0xccc003857d0a82 0x7463bd82e3046a 0x1fb23eec2350fdd 0x1f763ee88fb8afe))) (q (q (w 0xccc00380a503a2 0x8341838d0a814b 0x225451c82da9447 0xacc1588305051e) (w 0xd3c24f853f035a 0x8d41ff88c1083a 0x307c07881e11a06 0x2d4c3bd8c2906be)) (q (w 0x1f743ea81d1014a 0x1fba052c333000e 0x36a438a41d191f6 0x1c3ee877b014a) (w 0x1dec0528db30666 0x1a1c55a8902814b 0x308c3f54235907e 0x363a199c7f10fce)))) (q (q (q (w 0x6646bc477b9b2e 0xac20ccc7a109a2 0x1b5424c47dd8526 0x17402c87dd1ac2) (w 0x23ee6dd834a8933 0x23ea481c0f30249 0x17424c81af0daa 0x654481827500b2)) (q (w 0x2a6e18688fa8933 0x1d2462584810875 0x299c54d4b318e8a 0x2cd607a843c9537) (w 0x12063a48b310902 0x36ec1a44b3187ae 0x1fac35c833296a7 0x126624c812a8667))) (q (q (w 0x16a41fc8c9108e9 0x65424c4b759c56 0x2e36647834c8933 0x12643fa864d0d56) (w 0x2dd43f782750fce 0x29421a850d032a 0xcce2c480a50666 0x286a24ccda50aed)) (q (w 0x3ac218832f0c52 0x2dd67078b6b06b6 0x1fc2605c3e70a65 0x13341c443338666) (w 0xccc3e24c4b8976 0x22ca199c7b10faa 0x10ca63cc0d9081a 0xd6c38b8c83805e))))) (q (q (q (q (w 0x1ff47038802991f 0x333e70688249923 0x333c6b889090fe9 0x135c64884bb099a) (w 0x29424f8c970a32 0x23ee56988fa999f 0x324436a84df155e 0x7bc1594d71814a)) (q (w 0x137c51e41ef869a 0x19ec32687f51b2f 0x3c466781ef060a 0x333e3ea812b024a) (w 0x1cc416a86231685 0x3584092832701e2 0x333c13a834d060a 0x146470687d2999f))) (q (q (w 0x1dd442f4da5992e 0x365c67647758c9a 0x369424f87750fa6 0x333c09280f11c1e) (w 0x333e199862d05d6 0x333a676c6d91321 0x13646764ccf832a 0x147402e80f31922)) (q (w 0x4ac0928c970a32 0x127c26880a51bae 0x369631188ac99db 0x1cc416a8da78422) (w 0x2b4a6d9c62d05d6 0xd246b086d5060e 0xc9c3118d9718e6 0x24d42d8867c98e7)))) (q (q (q (w 0x256c3ef4db59c1e 0xc141178b5f055e 0xa3c31185b70cfa 0x8bc5af4e0b85aa) (w 0x1b0c706c5b10cfa 0x383c705833918e6 0x375c667850d19da 0x3c4079812b00ba)) (q (w 0xccc31682eb024a 0x29426887c698e7 0x382e6d38e0e99db 0x1f4c3618d971b69) (w 0x14343168e0b1112 0x2752705ce0f0422 0x382a4eac2af064e 0x31cc09280f119da))) (q (q (w 0xccc3168ccf05d6 0x333e64d851a98e7 0x137c2208d411119 0x31ce0ca8c7299db) (w 0x19ec33b82371c1d 0x98c1d88ade9a83 0xc9c1a588c90d1a 0x35043618e0d0e62)) (q (w 0x146428d8cf1093e 0x18b43e084df1b2e 0x1dd26a0ce310a1a 0x2e4c19884d71606) (w 0x2e32581c64d18b6 0x1eb458187bb04ea 0x2c0e32680a50f66 0xc9c41785b70e61)))))) (q (q (q (q (q (w 0x9d41a6834b060a 0x193458186ad0f76 0x2943d987ad1a82 0x35066d282d6971b) (w 0x5bc075800f03d2 0x134419189951b2f 0x383c3ca821100fa 0x1ecc5c6818f032e)) (q (w 0xed46ae4b8d814a 0x11044468405107e 0x137c5578cf1087a 0x314420288a29abb) (w 0x16742f885bf0492 0x227c41783db07ae 0xd2c1828307064e 0x314c3dd8275069a))) (q (q (w 0x1f043268b030d5a 0x2943d987ad1aba 0x24d451382ae9607 0x1e4075816f060a) (w 0x4343ca800f09a2 0x2c0c0c781970226 0xbac7188b8d01e2 0x18b43d687af0f66)) (q (w 0x79c10b4a27814a 0xccc6398a269607 0x2e361318ad6944f 0x7bc6f286dd1006) (w 0x2062628c7f90daa 0x36ca629c6bb0d5a 0x31ce26887f50672 0x7bc36a830711f5)))) (q (q (q (w 0x2946288c731c62 0x3d407980f100ba 0x299c1a541ef8256 0x1f1247dcdbb0692) (w 0x1f541998a2703de 0x84459941ef824a 0x145a533c7f91c1e 0x84428b4c5183ce)) (q (w 0xbac5338e0f09a2 0x73c6a04a678c5a 0x9d42658c7383ee 0x383c3fe82110b0a) (w 0x28a26a0c7f90d76 0x26404f861f0c06 0x5fc6da8285001e 0x5bc0b586c301d6))) (q (q (w 0x1f419182110672 0x383c2688db3132a 0x180e31682eb0f42 0x1e946aec07d1b2d) (w 0x365e4ca8e0f0422 0x365c2c2827518e5 0x383c1918e0f0422 0x64430184c30d76)) (q (w 0x350431682eb031e 0x4840528a2714ce 0x18b417580f103de 0x2943f341218666) (w 0x31ce50d893494cf 0x188c3288a1b170d 0x2e1e2618b7b0cf6 0xa4c42b8705087d))))) (q (q (q (q (w 0x2e1c18282af0c36 0x1fac2aa8de50fea 0x375c1758a2714ce 0x18b4090812700ba) (w 0x7a400747058666 0x26546ae89fc970f 0xc8c70782110986 0x18b417586031c1e)) (q (w 0x5ba02fc05f031e 0x3c301c07901d6 0x365e26189fd1a83 0x215c21f83b319c9) (w 0x365a6d2c61b0526 0xabc1828113021a 0x299c02f87eb1b4a 0x7bc0c78a270e0a))) (q (q (w 0x484093805d1bae 0x17e3ea83330aaa 0x265410883231ab9 0x26a090c4c31c1e) (w 0x59c0a5817b19d2 0x49c03c80eb00ae 0x1e5c09080f116d6 0x1f1c3e581910986)) (q (w 0xbac0528a2700be 0x7bc0c783330c5a 0x486046818a80bf 0x26546a041ef89f2) (w 0x62c1e180a08667 0xd542a84705811a 0x17c3d84a278b6a 0x1ffc2c88c8680bf)))) (q (q (q (w 0x32ba643c0a5086a 0x33344a64d418b22 0x1f0a6aec1e105ca 0x1a2c41447c39a82) (w 0x21dc603832705ca 0x18fc31181e101e2 0x19ec3e18b850c9a 0x10d461c8d5c8f87)) (q (w 0x1aa44968cbe980f 0x16ec2d886c30e9e 0x289c63386c2997f 0x6b465f82170b52) (w 0x18a414e867d0562 0xb6c43b828f0c4e 0x16c44a5867c98cf 0x18441486c309be))) (q (q (w 0x3c463383270672 0x22b24a5c7c303c2 0x252c0924c678e7e 0x13443e18c07032a) (w 0xb6a3e1c05f190e 0xa3c4c3894b939a 0x306c10149cd855e 0x7840ca89cc980f)) (q (w 0x93e1278216939b 0x17c3e183051399 0x231c61c894c8f87 0x1f0c40a859105ca) (w 0x1f5402f81e1086a 0x253635c8d408f87 0x15d43b986f71409 0x78433d86e30c46))))))))) (q (q (q (q (q (q (q (q (w 0x37942a08702939b 0x9ec58a4c39834a 0x21541f6893500fe 0x273c3d381a51872) (w 0x1dea58ac9cd060a 0x25343ff84c3086a 0x130c58a4c39814a 0x25344108de50ffe)) (q (w 0x78463d4b15814a 0x321e089854118f7 0x162c21a8c39162a 0x3ac17a8c7a962b) (w 0x234261cc1e10012 0x7bc291862713de 0x19c0308a3305b6 0x265461c800f1512))) (q (q (w 0x1aec35784c303c2 0x321c67f48d1834a 0x1ffc21a88d093df 0x1aec41089cf0f4e) (w 0x27bc64380a5129a 0x1f0c58a858b086a 0xcac42447c380be 0x101441f82af156a)) (q (w 0x2abc678861b0c26 0x1462424c4df121e 0x2fdc26b828f077a 0x2124401864d152e) (w 0x1fe40ca812501e2 0x363a1dec0a50fae 0x23460f083bd09a2 0xd340958261164d)))) (q (q (q (w 0x6540c88198929b 0x78415981ad129a 0x23546f488508333 0x325c28d849f07aa) (w 0x1f6c3f2819509be 0x234418281410332 0x20620a0c1e1077a 0x4940ca833f0d12)) (q (w 0x281412d887701e2 0x18fc2ba87730b7e 0x784268867b0dc6 0x6660f083bd191a) (w 0x19343b986931399 0x186c268867b0dc6 0x7841de8199055e 0x80c0368b6a8333))) (q (q (w 0x1e8449a827b0dee 0x6b44a681950322 0xc1415782b3051e 0x27320ccc1e10332) (w 0x1f9464b849f130e 0xe943a74693832a 0x19344488a970cf6 0x9c46dd46938d26)) (q (w 0xd341a4848111a3 0x325c28d8cf107ae 0x12060ca855509be 0xe2426685b510bd) (w 0x1f9454b85090a02 0x1f7c34983050902 0x7841de81990fb6 0x65442441418282))))) (q (q (q (q (w 0x66605287f91922 0x13440f0862f0bb5 0x49407885eb0332 0x25321dec1e1032a) (w 0x26642ba43018602 0x19f430f863f10ee 0x1e82240c5db0b62 0x3ac0c880570e32)) (q (w 0x3c45b58125024e 0x17ac0cc84d10902 0xef462983bd03c2 0x24d414380a68333) (w 0x25340ca81910f42 0x66418282b3035a 0x101411a40a783c2 0x137c678890f0c26))) (q (q (w 0x29c3ed87e5032a 0x7842aa85eb0d5a 0xa745178c4c814f 0x7840cccbf70c4e) (w 0x80c116882e846b 0xa741588c4d035a 0x19340f0828f0c4e 0x8d2116c1e117ee)) (q (w 0x8d60ca812501e2 0x4ac07880570459 0x189c51443bd824a 0x7845fb822d0666) (w 0x1b438c422d89a2 0x1e841168b6b01d6 0x13441de818f0322 0x334430d8b36845b)))) (q (q (q (w 0xc1449a82af0e7e 0x29411a87f9045a 0x1c5a116c64d03c2 0x3c11ac5410386) (w 0x664199c113021a 0x29c361822d0fae 0x5040f0862d014a 0x225a053c05f0f86)) (q (w 0xc9c2df85791096 0x243c309883f0d0e 0x37d4502414189be 0x21dc2ba877304b6) (w 0x132c0f0867b0dc6 0x6b41e58c068333 0x189c42582b10ee6 0x345c116c1e1051e))) (q (q (w 0xc140cc86bb00ae 0x49409580f10602 0x14463d430183c2 0x10d40cc86e30ee6) (w 0x13bc65b41998996 0x187c61a43bd8712 0x15d463f87728c5f 0xd1c13082030c5e)) (q (w 0x78416d86f7064e 0x15e43008cb88d27 0x135c1af82030a6e 0x49c42b843f00ae) (w 0x3c434946018c36 0xacc14781ad0c02 0x10d40cc8305055e 0x31ea0ccc1e10996)))))) (q (q (q (q (q (w 0x8b6313822d1452 0x1bd2300c4351a2e 0xbc0b582030292 0x3c61f871900f2) (w 0x132c0f083330f3a 0x24d2349c10d0226 0x80c1af857904a2 0xacc30d81ad087e)) (q (w 0x15c3498305055e 0x29430080f1024e 0x28e4681460183c2 0x66435d86008d27) (w 0x3794180818f0322 0x130c35d877a8333 0xe840ab84308603 0x1dcc12e89e10306))) (q (q (w 0x189c314884b1a36 0xc8c49a80610dee 0x273426181e1033e 0x345a300cde50986) (w 0xe8460146e39bca 0x19f4381852110aa 0x1b8c31186270c52 0x1b8e0cf8de50986)) (q (w 0x14840c1815714a5 0x18a4425870304ba 0x24d40308abb0c4e 0x67c37186730646) (w 0x18046f284c303c2 0x1f5c21a83010666 0x38120ccc0a50332 0xc0635787630eea)))) (q (q (q (w 0x66402f43338986 0x23441a640a7814e 0x162c05341998692 0x82c36e40a780be) (w 0x1b540ccc8fb0332 0x8b408986f68c03 0x15042c58a2d18f6 0x29c3d78681086a)) (q (w 0x6b46b2422d80be 0x2943d984c30566 0x1aec2c78d8f060a 0x2943d984c3045a) (w 0x8b602f80a70f5e 0x1ecc11683330f81 0x38ba116c0a5014e 0xa7416d46e380ce))) (q (q (w 0x162c0a046f58662 0xd0c48b471983c2 0xa44157473f860a 0x1c642c587088ec7) (w 0x29c02f822d0f6e 0xc9c449857a80bf 0x223441f835f0b7e 0x272a053c43d0882)) (q (w 0x86c1a6422d81b2 0x2eca384c30d0566 0x1b223b9c6b908d6 0x1c0a364c75109a2) (w 0x15046148c7b00a2 0x1dee34087038b16 0x15dc2ba83cb0711 0x193c218899706aa))))) (q (q (q (q (w 0x162c2a086210ca2 0x30740cf877a8f5f 0x2cf23bdc4d7086a 0x17542ed860d0226) (w 0x1b346bc832304fa 0x13440f0858f1b1e 0x273447589b68d9b 0x28b43498b6b04ba)) (q (w 0x1b342c582351a06 0x10d426b877b09a2 0x2b946a246cd8d02 0x2b0430f86230c7e) (w 0x16fc447477b8c7e 0x1f0e6148d0306be 0x8445ba46cd8d9a 0xbac2618b33033e))) (q (q (w 0x1f961aa83888fbf 0x1802424c1e71af1 0x2fc062812300b2 0x1b343ef87ea911f) (w 0x1f7e48983888d9b 0x135c27c84ef0ef6 0x1cb60f084350e5a 0x47405384d7196d)) (q (w 0x7dc15581cf069a 0x9d42c2888f03f2 0x224e3ff819f086a 0x16bc45f8d1b18e5) (w 0x224c3fe8a85077a 0x67c39682eb0f8e 0x10d436687f90996 0x6621dec05f014a)))) (q (q (q (w 0x7840a046cd9662 0x1c641de472d8b1e 0x65467886cc8e33 0x286c45646cd89be) (w 0x134445986210c52 0x2f4449c43508f2 0x1b3428d48978a1a 0x1b360ca84df192e)) (q (w 0x19ec07883231c1d 0x137c424877b014e 0x1c6417588969093 0x212238cc3bd00be) (w 0x146424f872d05d6 0x1c640ca86cd0ffa 0x155405283bd09be 0x3d408e8600877b))) (q (q (w 0x1c0a300c0bf018a 0x135c0cf8681086a 0x14416c46cd8f86 0x13bc3f284328e33) (w 0x31ec1b785210f87 0x15042c58c290e06 0x132c3408435033e 0x1a04361805f017a)) (q (w 0x38b42bb4703877a 0x7a408980549093 0x3c03a836f0122 0x10c4040807d0fca) (w 0x1884327816f045a 0x2064568935065e 0xa7c08988d70861 0x20450d8a470c52))))))) (q (q (q (q (q (q (w 0x13e43e14081833e 0x132c05e80810a42 0x1a04361870305d6 0x17c2040c05f077a) (w 0x1a146738bdf0722 0xd1c053832b0652 0x7dc15581af039e 0x9d42c2888f03f2)) (q (w 0x180436682eb0f8e 0x1b0c04087ff0ffa 0xef4340805f014a 0x24d408984808103) (w 0x22cc3128a4918f6 0x7842c784d108f2 0x24605287f9086a 0xbac05288930ff1))) (q (q (w 0x2f404086bb0122 0x3392040c3bd00be 0x110444683b5007a 0x137c05f80c5023e) (w 0x143439686c28123 0xc9c49840a78d02 0x4746cd82d519e2 0xff4482843d01e2)) (q (w 0x10d423c88b30c52 0x137c28680c5017a 0x383c10c8d70876b 0x24409480f101ea) (w 0xbac1da87c7032a 0x143436185eb014e 0x155405283bd0102 0x17c05f80c50d02)))) (q (q (q (w 0x3d41a240818faa 0x16446ae8cae8123 0xd166b981f8814f 0xed604087730fd5) (w 0x2bbc0f384d11159 0x20426f85890282 0xe22040ca67076a 0xca456941419a0e)) (q (w 0x1fd21dac34d0692 0x120619983bd8102 0x1faa300c64d0d91 0x132c18044818902) (w 0x29424088030ff2 0x355445f43018102 0x22c19d825e8903 0x22ac2ef81dd04f6))) (q (q (w 0x15f422946c9833a 0x1b24326879b18c6 0x114e3f780bd09a2 0x18a40ce8a1b1155) (w 0x11e43e288b313fa 0x2f421a812909a2 0x1b260ca84530a1a 0xce416a86291b61)) (q (w 0x1b3407886c88d9b 0x2f421a845305d6 0xef402f83010a1a 0x381c3fa405f94ce) (w 0x335a02fc08100be 0x1802180c5dd0a12 0xef602f83bd0d56 0xc0449a828d0281))))) (q (q (q (q (w 0x200c355864d0ea2 0x17c04080a5077a 0x138c202843c80bf 0x17e02f87b08103) (w 0x33e22286e5019d 0x22aa0a0ce4119d9 0x101c21e4301833a 0x17da067c0cf1c82)) (q (w 0x19dc29d859d07aa 0x1116070805e877b 0x1e5a229c0271bdd 0x21da300c27504ee) (w 0x1b2633d8517066a 0x15ec0a583cf0a15 0x34e447788990316 0x1b24191893500c2))) (q (q (w 0x178449a42f585ea 0x1f9466c81e90af6 0x3c51480490a86 0x188459c81a90272) (w 0x294c205840d0c4a 0x1b2401388788d93 0x29443f81031672 0x152222c44500be)) (q (w 0x11143f546c987a2 0xdbc364857a888b 0x354072800e8d93 0x1b36043809a81cb) (w 0x2b3a372c3eb0711 0x31443bd47038e3a 0x1cb626f84d10cf6 0x145c08181e705e9)))) (q (q (q (w 0x317401d814085eb 0xacc0fc81f30526 0x50613a8585055a 0xab625d840b0855) (w 0x16a43a8c5871849 0x1dee30b843a8ee7 0x1c140c184970315 0x13445fe44978116)) (q (w 0x1e5e205862a8e0b 0x1f923e1c4270a95 0xc6c42887990c9e 0x109c42987e48637) (w 0x16a45b98b650ba6 0x2f453247999c56 0x361421848538862 0x13b45c9488f8aa2))) (q (q (w 0xc6e261831a9127 0x2f0a44bc58b1899 0x293c45083f90c3e 0xfe62c985a910a2) (w 0x217244cc6211805 0xab242ec46b0986 0x2262156c64f14b2 0x130c5bd867b0a86)) (q (w 0x300c31087de8a87 0x16043f648998fca 0xe0c1ae48ab8fde 0x317406748b395c6) (w 0xf54130860a819f 0x62a45fc51b069a 0xf0c1f487950206 0x376c3ca48d1878e)))))) (q (q (q (q (q (w 0x182c28b824d04fe 0x63c0ca819711a2 0x1a1c19385bf117e 0x1f943fa84df0d16) (w 0x16a468d8bfd10a6 0x2144327863f0c42 0x26c43ea88a1060a 0x17c2429c7eb09a2)) (q (w 0x22fe53988a30492 0xd02468c63f1565 0x1e921a0c9f10c26 0x178c399461399aa) (w 0x19344898e208e67 0xf8a412c853104a 0x33c46dd8c9b0eb2 0x9ac13983490a36))) (q (q (w 0xc1446ac4df069a 0x344c04d48d78f9a 0x56c28583c310ea 0x1844ca81830296) (w 0x145c04581031466 0x1eec3d284d10646 0x235c0c78195032e 0x214c21a88250d02)) (q (w 0xc144ad87c48787 0x16fc3a648258786 0x1fd442f859d0be2 0xd1c19384d104ea) (w 0x1d3618282750b0a 0x170451f8d9f0be9 0x10d417a87ec91af 0x1e0c46b84d101c2)))) (q (q (q (w 0x196c0a081af0e3a 0xcac26f8aaf0d02 0x9d42c283470e9a 0x20940c781950f8a) (w 0x26c43ea83050786 0xbac1a087b88283 0x137c0a089b100be 0x6543e285850e9a)) (q (w 0x50631683c3104a 0x1fd217ac8530fdd 0x504268867b0c9a 0x170439687ec8787) (w 0xf0c26884df1c02 0x30c20a0c14105ea 0x1dd42ce85f10b7e 0x206413a8e3910be))) (q (q (w 0x5043e588531026 0x234451f42f589a2 0x166c43043c393e2 0x18b42aa8a3f0b3a) (w 0xc8c22288110e5b 0x204c13a82f51362 0x1d360a087cb10a6 0x1d323bac4451021)) (q (w 0x28fc3ba474d89a2 0x204c13a82f50b3a 0x214c0a082a30f96 0x13444d8867f0fb6) (w 0x2aaa0a0c74d0282 0x1b743ac86d509d2 0x3cc464832b032a 0x12ca17ac405087a))))) (q (q (q (q (w 0x19409b44e99a02 0x1dd602e8d9a8e9b 0x32623edc05d12a1 0x137c6674825810e) (w 0x65417a88d490a7 0x137c202843d01ea 0x1dcc6ec8df090bf 0x21862d485870a82)) (q (w 0x173e34382490b9d 0x10ec21e80411a75 0x50435687ee91a3 0xa940f948eb8a1a) (w 0x1fb419e855f0ab2 0x10ec3ea886111aa 0x120c46482591c2e 0x1fd44298c95080a))) (q (q (w 0x33c424f83d50f8a 0x29432d85190a36 0x50431688eb0d86 0x137c3fa42a58a1a) (w 0xa9647582a50ab3 0xe243a7808d13b9 0x20bc21e85b501e2 0xc1423e8405064e)) (q (w 0x9d44ad8c950696 0x33c41eb87c50f36 0x29432d85190a36 0x17ac361864d18c6) (w 0xa9428681410c5a 0x2186433818a8abf 0xc1419d808b0c06 0x134407080fb0602)))) (q (q (q (w 0x66c3e2879b12b6 0x1934631855f09ae 0x18b415285eb0d86 0xb6a152c50d0282) (w 0x333c3fa41fd83fa 0x33c4052865b09d2 0x29f4310882e8abf 0x217c3ea88678642)) (q (w 0x10d423c87b10fea 0x16a428d850d0c5a 0x1fbc35685190abe 0xa9428681410f8a) (w 0x17462e801e8abf 0x1b2c1a882250442 0xcb439587350e26 0x17c412487b101e6))) (q (q (w 0x10f421d859d0082 0xc1417684050cfa 0x9d44ad834b192a 0x1b0c340864d0f8a) (w 0x127c2af85eb07ae 0x196c28c851b19e2 0x14340a0862d014a 0x1ab42ac401f854a)) (q (w 0xcb2152c7ef044b 0x22fc4c8820b0e5e 0x193444f83db05da 0x256c361834b060a) (w 0x1f1415285eb04ea 0x7c26f84dd09b2 0x14340a0862d0cb6 0xa9613f8496803f)))))))) (q (q (q (q (q (q (w 0x265403088c3092d 0xc04108827f0206 0x10d43cd84d101c2 0x1ab400f8197031e) (w 0xd463f7850d0282 0x1dfc136820d0659 0x12cc3ad87610e52 0x17dc39f8397068e)) (q (w 0x9d4052865b0a2a 0x8b43a7886084db 0x33a24bc6730b6a 0xbcc157800f006e) (w 0x1f54081832d132a 0x19f41828321068e 0x264443a872f092e 0x22c19d826d07aa))) (q (q (w 0x2943cd8301047a 0x9d40ca8197031e 0x17ac36186810c9a 0x33e070862d0a1a) (w 0x166c0d688cf13f1 0x16d4677854b0aa2 0x62c284874f0fca 0x10f421d80f106be)) (q (w 0x84410a808b0676 0x33c180847d080a 0x65c0c780e10f36 0x18b42f586c304ea) (w 0x1f141a8850d0282 0x1ec2067c4d1003e 0x33c3d8426d832a 0x20ba067c01f032a)))) (q (q (q (w 0x17dc2df859d0e86 0x19343e287ef17be 0x50431682250d86 0x33c28984d70a1a) (w 0xb7c49e401f803e 0x86431f88d8819f 0x385c3b98983105e 0x16a42f5857d10a6)) (q (w 0x1fd45ab85410aaa 0x14340a086ad003e 0xc841f484be844b 0x9fc2ea89830c12) (w 0x65c3cd83010422 0x15042a58355044a 0x16a426880e116ae 0x7c5f3801f0afa))) (q (q (w 0x11e4433805e844b 0x16a4316843516ae 0x2f9c112801f0a1a 0x39245f34225803e) (w 0x50400f822509be 0x3845d4401f8a1a 0x50617181030f36 0x10f40788cab0f35)) (q (w 0x33541eb84e9080a 0x36b2112c0e10fde 0x8942ca8103118a 0x1464678849f05c6) (w 0x7c052865b0a36 0x8940cb8140844b 0x135c4664141803e 0x6d2112c01f0282))))) (q (q (q (q (w 0x8943fa40198032 0x13a20a0c14109be 0x1b62112c5ef072e 0x147213fc0c5017e) (w 0xa3c6854225844a 0xd340ed827105b6 0xbce0f68305126a 0xb02196c1410f61)) (q (w 0x10dc2b0435185ba 0x314684447d8c2e 0x10f40928129080e 0x2ab224bc44106ca) (w 0x10f40928405018a 0xf6401e8cf10a32 0x146c24b81290882 0x10145518c948967))) (q (q (w 0x1b9c28c44bf8c2e 0x10ec2028c9489d3 0x3c0ef86e28a27 0x31e40ce82f30c06) (w 0x143431684790f36 0x7c21a835f0672 0x1934631849f0282 0xcb407980f501e2)) (q (w 0x125c1eb8cf10a26 0xcb428d851918c6 0x196c052801f03da 0xbce3ea84e90c9a) (w 0xd34130859519ed 0x1fd412c82f50b7e 0x12cc64a80f507aa 0xd8428d8cf103da)))) (q (q (q (w 0x7c28c865b014a 0x1fd217ac7ef065a 0xbd464a848313e2 0x196c25f882d0876) (w 0x146428d8cf1014a 0x17c3f682f30faa 0x1db433242f38282 0x4ac21c8d9b002a)) (q (w 0x137411242f5824a 0x1c4417a422589b2 0x31405f8df285eb 0x264411242f585ea) (w 0x89623e82f509b2 0xbca17ac7050fdd 0x246217ac2f50ab2 0xbd411285bf0c9a))) (q (q (w 0x7c0f6832d05e6 0xbcc2ac865b014a 0x50402f87ed0faa 0xcb40ca801f06a2) (w 0x962179c1d1044b 0x17a17ac4050aae 0x1fb2196cc570e4a 0x146c6788c9505ea)) (q (w 0x9b426f88530a32 0x196c0a087050fea 0x10d41968225014a 0x9b61798141803e) (w 0x17c3b383310d25 0x28bc1ba80510496 0x340c61485410796 0x8942be814104da)))))) (q (q (q (q (q (w 0x1fac00fc435003e 0x8964ae888e8283 0x8943f2819f1509 0x320430f86210c9e) (w 0x50426185a917f6 0x8960a086bb1362 0x22541de830511b5 0x18da125c2750c9a)) (q (w 0x2f7c12c84e50432 0xf0c136c72d147e 0x11b412587f50b82 0x1f143f787b104ea) (w 0x92e2618be70cb6 0x37142e0826d0681 0xbac3e287ef04ea 0x18b432d824b0236))) (q (q (w 0x504261822517ce 0x25c0fc424b9362 0x89c11183e1069a 0x2ddc3918a730eae) (w 0x96451f8bdf0722 0x1fbc3fa85c104ea 0x196c12586af0f8a 0x5041128be7003e)) (q (w 0x18646e740978fda 0x92e205892c844b 0x2432136c11305b5 0x2a450a813d01aa) (w 0xb8c23681a30206 0xbd62038cc085e7 0xcb607a836513d5 0x50218dc6bb0635)))) (q (q (q (w 0x28fa179c09705e6 0x1c2c13887230b46 0x1ec20eac1d51a1e 0xa4451142f385e6) (w 0xd466e281408683 0x342c3bc833d11ad 0x28fa1b2c3410da6 0xd94138830d158a)) (q (w 0x158c30c8611109a 0x9c62e0834103aa 0xabc00982f10289 0xc14980bf015e) (w 0x9a46be8784815f 0x2bc0a2c2710416 0x27ac4468361086e 0x170412c832d03da))) (q (q (w 0x9641b08144815f 0xcac0ea41458b82 0x1844665884d09ca 0xd040a285670ac2) (w 0xcb412c80af01e6 0x196c1a887ef0b82 0x25c0a0831b03da 0x303c3ea40af85e6)) (q (w 0x75607687d4828b 0x74404b80af028a 0x1fb404b81410636 0x2be0f4826c812f) (w 0x7e04b801f0889 0x51633e8549057d 0x82e0e5835b0aa1 0x1840e78b6b05b5))))) (q (q (q (q (w 0x6b40e381cb03e6 0x1fbc13a8ad5052e 0x1f141908bfb17ce 0x9660a084c3003e) (w 0x28a442582510405 0x512136c997042e 0x9b400741458642 0x512136c29b0532)) (q (w 0x9b40a084c30f5e 0x28bc00f81c10e2a 0x150412c858b046a 0x7e00f80ed012e) (w 0x15c404bc3cb0bc9 0x188443b845d04ae 0x13520a0c6a50d4e 0x5941cd85270922))) (q (q (w 0x32ba0a2c0a302de 0x18e211ac591199a 0x96642582d90d2e 0x30d2136cd6f05b1) (w 0x160c2b042718d5e 0x102422f84548533 0xbc60cb89c28537 0x1172179c5d314a9)) (q (w 0x102423d431b86ee 0x1072196c45b08ba 0x1adc3cc434191ea 0xd9627c8c0a86a3) (w 0xef627c8b990a65 0x16921e1c10b05b5 0xebc3bd43e1872a 0xa1410b44079652)))) (q (q (w 0x11345018374886f 0x15d42bb82d70ba6 0x111625b8bc08873 0xb6a23ec61b0dd1) (w 0x8c44c1448380a6 0x13d429b42318a9a 0x1504581857a8923 0x12ce1e08388892f)) (w 0x32f225bc4eb0889 0x12f412544bf89ea 0xde622683788497 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(9,10773137257317103992836),(12,1315075283132653589),(15,139102516093015),(16,66498889919009148279898245),(47,1139537711398584407),(48,1564844),(53,65287897906426778783719557),(58,92369178460297),(59,131953274978448),(64,69825095983126),(72,391835709717291015),(74,68010157747887788702957702),(75,1080995317645107374),(82,16979255381),(83,1121523315170943126),(84,1013428675763445908),(86,414377896640176147),(87,127006345150599),(89,1121523314164293729),(92,117661972979867),(103,99516071198868),(114,117108257235078),(123,9187519004480455909527),(125,999920074293977235),(135,14429642884),(144,8191286718314249896081),(160,77380661375799829842083990),(161,123315119582654135588864081),(162,41875083675052245073449614340533616776),(167,1126021967399051411),(186,1004423673317326988),(190,68725651120160),(201,436871705521192977),(204,1819524076029780000),(232,131956831363177),(233,76775645027646455489609894),(234,14295408692),(235,9445872504003532390573),(236,12617949353),(247,8301967182756507205777),(250,132506319167657),(253,137454121820307),(254,8486358055704008507529),(261,1062973771169046661),(263,132504305901737),(274,468430990323638319),(278,990909028627644563),(280,8707908162161353228429),(282,1148554809680666774),(284,1067474069577007252),(291,88859885128367218314510342),(293,17114554581),(295,105015844151468),(297,101167217893526),(300,631424684228144633746916950166),(306,1148512474322116758),(310,8486430124843791220886),(311,277325772619590373231051546670),(312,77078356178957523586900142),(319,1842001386330562566),(325,131956429430928),(326,1148557009912176828),(330,88255421988844984502124548),(332,4464607518428148318249),(333,1013431976379195590),(336,382835108740366361),(338,42207877481547381159018757182532493448),(340,623994323909180582197724250245),(342,77380587557297238369304789),(348,846777897163571333),(352,139102516609205),(375,1153061707440390297),(376,53330340814865),(377,1085495069048955078),(378,51682885181459),(380,1135011022027194523),(383,124258908332187),(384,1139531663681945745),(385,75566202618122521378521275),(394,4575067281746565644332),(397,69521425950599287017750662),(402,140203706269883),(406,74961665957369358775943318),(407,9335043388884110278804),(408,17114325164),(409,1148557008704381141),(416,414377898989232148),(418,31434026881047496004640776),(424,9335174030110903410785),(434,8302025743848468381841),(438,8191322758109539254407),(444,1035947224662728838),(448,224306412503116),(455,4612235519711716900941),(474,1819524072472911904),(475,38387453479846891496267846),(477,1153061707440439475),(478,68010194893606654997430422),(479,139103322218702),(481,968378385436033177),(496,1639371844329447468),(508,9445872513350387859624),(509,68725181653069),(512,50583642480708),(515,3837386685927398170694),(539,1085469776657367185),(540,596757225156504635872470515878),(546,9445872500154973249752),(548,1121523314164293758),(551,77380439978837199902269574),(553,7969880736940317376645),(556,972895731106570390),(574,3136216737648746856454),(576,1153061709319905485),(577,896320791397974151),(578,52232909922324),(579,563000534983155748),(580,84122639843460),(584,9445746396616157954208),(587,1071983718196265132),(588,70126220951341723301494935),(590,9224385468831423414426),(600,62128917299217),(601,119860794851527),(603,9445872500154771898583),(607,1153060607929024727),(611,1148557009241252031),(651,140754468700334),(671,127006747730084),(673,77380587557299986947023036),(683,4095650118955552137298),(685,6936791021113813647494),(686,572024230469156911),(695,563017031214342189),(710,1148554810352263394),(737,34156250045217882449068076),(738,77078245453459833968918681),(743,906210496653181138927253831743),(749,8892375605646690926742),(768,92368641335345),(769,8117526762517664243845),(777,1080943082923106385),(791,9445872501254350430382),(797,140754200232089),(804,38386973864500975383027733),(805,1153061709319749852),(821,8560172024453847810101),(826,9335070436322008604836),(833,342312608973602825),(840,572010485164728352),(867,342311506039324676),(868,69823804943402543954854023),(870,7674566190327542120583),(871,77380661434356521609183406),(872,99516876472454),(873,213858904293420),(874,222652312633348),(875,3318039),(876,224851335888900),(877,7748447747163028619411),(878,222105442885678),(879,7231862348606625349765),(880,3318025),(882,1085491219885859022),(885,3350805),(886,68726725247029),(887,161083554308100),(888,1153060608666992819),(889,4685909891720541315092),(890,1148520720860758166),(891,127005539819670),(892,67623992074276),(893,76473782525632611971645460),(895,3219749),(896,3252517),(897,33854018585804027250196524),(899,3350821),(900,29140078297108),(902,77078356129417375983206496),(903,8264952076524132671509),(905,216057927548972),(907,1044959372659425413),(908,896320791800758407),(909,222105241501740),(910,224854020571180),(912,213861052039244),(915,122604070322238),(920,1040435979876663446),(921,1153061707239252143),(923,3252549),(924,8855247886883912065045),(925,3318085),(926,1044962122311188615),(928,3252551),(930,3318087),(932,222657145061452),(933,405366852517666837),(934,55616491349509745386070151),(936,8892393620046341374120),(937,382845004546236437),(938,4132476041012858945552),(940,3318097),(942,3318109),(943,99516943638678),(945,32989308690452),(949,72544367756494956485935258),(951,18135842856281025699545094),(953,9335137995813507465384),(954,15089828488003660734473),(955,1148519071996018838),(962,572019282331631663),(963,140203907670182),(964,117112149426308),(966,3136320334185749331972),(967,382843355748802580),(968,9445872497403912134830),(969,1153061709319749822),(971,1126024166355148978),(993,8707908162164105093333),(1005,238713322386694149),(1006,29139474219027),(1007,1153060609606762702),(1009,1148557009912299708),(1010,119861063303365),(1042,999903581619495047),(1047,1139548160517644476),(1048,382835107532316694),(1049,104465954152598),(1050,846777897163497605),(1051,69827377741886),(1052,51682885672982),(1053,779213455983067284),(1054,1837521980522930254),(1055,69825297276990),(1056,382838957635182617),(1057,9408812373322977894598),(1058,923346238124015764),(1059,122060220833945),(1060,591805464999363113123002499206),(1063,1153061708313116883),(1064,1153060609606951132),(1066,15101321420),(1067,51682885394454),(1068,117107988676740),(1069,1130524467246309524),(1070,9445872513349314060436),(1073,999917878962176153),(1074,192970331111500),(1076,10268893316),(1077,1842018978516606982),(1078,119305065365528),(1079,136903761535072),(1080,37782363340203724858834988),(1081,119305065463832),(1082,936832844864536709),(1083,138001461330070),(1084,8302007694811517321352),(1085,69827176136751),(1086,9445881516150925017260),(1087,119307280056404),(1088,1148557009912398040),(1089,4464621033075656753200),(1090,119307280056406),(1091,140200081932438),(1092,140200082030742),(1093,1121520016703504534),(1094,572017632124526614),(1096,1153061709319864508),(1097,77380661420846272550281435),(1099,9408879933363091505321),(1100,77380587521267341637361870),(1101,626467785914823264191076696196),(1102,37480869840641306955325488),(1104,1153060609002799292),(1105,3320765255823988736044),(1106,117110136283270),(1107,1013430876867567764),(1108,75564874335436931207626906),(1109,131956831232041),(1110,139104999932078),(1111,828761849185280148),(1112,972861642084778119),(1113,626467785914823265840344137860),(1114,121510666346702),(1115,14832804046),(1116,101715093651496),(1117,1841985443277717510),(1118,105015844151461),(1120,47834460618772),(1122,101166815191190),(1123,1148557009912398008),(1125,116010826121366),(1128,30831076793430702073430092),(1129,1148557009979449525),(1132,38387896282777701094899756),(1134,121504424476732),(1135,69827377725500),(1136,127558517137613),(1137,8855482114753982767310),(1138,113260906021007),(1139,136904768684185),(1140,8117549295912521187534),(1142,572025878663045173),(1144,140204511707358),(1145,1017933926403367090),(1147,83023128215684),(1148,115458788458643),(1150,563009331076177940),(1151,201766424133708),(1152,33854018585810625662386222),(1153,391830761445163027),(1154,572010484829143110),(1155,136904768675993),(1156,1153061709319880926),(1157,31133160660864922755940356),(1160,9298240004618700030148),(1161,140754468946125),(1162,139100905971886),(1165,1745043),(1166,136904768659609),(1167,828761849185075333),(1168,13826097307),(1169,68727664902197),(1170,76171182117836391251017861),(1171,10134536324),(1172,101167217803412),(1173,572010484829167686),(1175,16980336855),(1177,7674768860557446594696),(1178,16980091054),(1179,16980353230),(1180,414377898519330841),(1181,130300517498972),(1182,101167217688724),(1183,9445881522749269835967),(1184,12147925126),(1185,9187163169526385188888),(1186,137454121795771),(1187,563003286044188704),(1188,405366852517666820),(1189,801732003203874848),(1191,69827377856604),(1193,1139534965237235890),(1194,1076464776895651990),(1195,130300517498933),(1196,139104127500494),(1197,62126433837088),(1199,633898146676441616215547707565),(1200,9445818464106941382829),(1201,1153058409375523029),(1202,563003283896442905),(1203,68723637919776),(1204,140204578291884),(1205,563003283292422169),(1206,68727664943149),(1207,508960090515308561),(1208,218254266122244),(1209,116562259910788),(1210,553977392339886100),(1211,75868175800576053846638739),(1212,53327991832584),(1213,1144052860663316653),(1214,1017933926738911410),(1215,77380661380295732351074477),(1216,8338896708499991388338),(1217,8707908162161353261224),(1218,990912327162527892),(1220,563017029335531597),(1221,4132561606655657492524),(1222,4132561614353581309996),(1223,855785095948501142),(1224,1837530776884428881),(1225,103366442524836),(1229,12349513901),(1230,136901345706132),(1231,563000536660877337),(1232,563003285439946777),(1233,217707194990636),(1234,563009333223923732),(1235,15503515688),(1236,217709342736460),(1237,12685058222),(1238,68725651431484),(1239,563000536661000252),(1241,851279296895164548),(1242,8707709976289488437393),(1244,756695457309204614),(1245,62128917037073),(1246,79172421296209),(1247,972895731106103391),(1248,1139548159443697837),(1249,32988100558865),(1250,136901949825174),(1251,1139538264241578148),(1252,108311895253074),(1255,62126433706001),(1256,7674638263316085088398),(1257,563000534983155732),(1258,6789077393707863810068),(1259,72845455256526777146785932),(1260,120960776315013),(1261,594278926303732227210487120008),(1262,999903581149773966),(1263,563003285440167968),(1264,1013422079700615318),(1265,67625669918740),(1266,68010194893611054185111712),(1267,136901949800601),(1268,1121523864994226360),(1270,1148531716178313370),(1272,572024230469492830),(1273,127558852591782),(1274,136904701427878),(1275,8117414164280642797713),(1276,77077544414117043620905126),(1277,118761685827731),(1278,79167588868105),(1279,140754200355000),(1280,1153061709118447806),(1281,109413756452999),(1282,1144046262788087982),(1283,8117414164280978440340),(1284,38387490413869084560539692),(1285,130857454854319),(1286,65288783476258500376731781),(1287,69827377872990),(1288,9445746394417134698656),(1289,77380144799408473029337248),(1290,7969822190145161576581),(1291,136904701575352),(1292,1071953480082833553),(1294,38387564205351728073662512),(1295,4685981960860659482665),(1296,1013431976379195542),(1298,126451958226985),(1299,1139534964834541732),(1300,1044962122310688903),(1301,572025879736934494),(1303,1139538264241578153),(1304,1040432680938946695),(1305,999893686014886033),(1306,131403989008559),(1307,9445881522745175900341),(1309,9408852906269715611798),(1310,1130504671607119966),(1312,132506990731460),(1313,131951059410985),(1314,1017928977191755954),(1315,999900284091367574),(1316,8892375605650314879142),(1317,8117414159882596286597),(1318,1080961229026295973),(1320,136901949825159),(1323,1121515065209725076),(1325,69827377872958),(1326,9445881516150320775340),(1327,37783101318059662709923844),(1328,131949516365865),(1329,17114243225),(1331,16980279383),(1332,1130522268155822230),(1333,140199880671404),(1334,7933045805483725848723),(1335,14429888659),(1336,387322213545590788),(1338,123315119582646988293447712),(1339,572010485097603104),(1340,1148557009375387838),(1341,1148540514956067020),(1343,139104395993269),(1344,122609976590540),(1345,14967038156),(1346,9335137992517053178016),(1347,6494033124651959435400),(1349,508960089911697440),(1350,8389361723),(1351,69827176046639),(1352,69825296998447),(1353,103366241058964),(1354,1148557009375576286),(1356,1148557009375445182),(1357,14905541230836494802976),(1358,68725651152941),(1359,468430992672219143),(1360,382828510462550021),(1362,140754603188439),(1363,1135029716073300092),(1364,77380661380308928101482672),(1367,8523595835),(1368,990910129817288852),(1370,572024229395554336),(1371,69827377455136),(1372,108312969494662),(1374,631425591586668718407550746814),(1375,122604070346814),(1377,118210252128422),(1379,1148557009375469775),(1380,1148557009375445173),(1381,8892262985418631422092),(1382,1148557009375428796),(1384,68725584339004),(1385,222105241526313),(1387,69822209974304),(1388,1085495069049110703),(1389,1148557009375109293),(1390,567488191557648428),(1391,38386863166017186210103340),(1392,122106193763012015670239252),(1395,17114833137),(1396,7674638256168252850309),(1397,141304224751712),(1398,1819524076835577909),(1400,77380661366798129219485894),(1401,1153061708514443436),(1402,1824027674583752780),(1403,1783495277937418316),(1404,1004420928631717972),(1405,1121517267924459668),(1406,140202162454706),(1407,1148557009912430780),(1408,1819524076835553324),(1410,563003284902903825),(1411,72845455265533976401526924),(1412,68722698330144),(1413,906210496653181138926179958844),(1414,77380661420845722727334094),(1415,8523395679932774531204),(1416,8117490733720645304465),(1417,9445881522748665798861),(1419,8892267488468502978700),(1420,9445854485204156858464),(1421,6493974569610130817159),(1422,1144046262788169902),(1423,959370086871089316),(1424,1468220762757849127),(1425,4132561606656395673604),(1426,277331515423093440838376136765),(1429,32988368936977),(1430,1148538315999994054),(1431,9408961004756541432034),(1434,423386199231766535),(1437,10402971780),(1439,123709488251033),(1440,127556503502957),(1441,1153060609606516909),(1442,855785096015429767),(1443,131404995559591),(1444,7969961814927749488775),(1445,69521204589670402033369222),(1446,1035946675980648595),(1447,689131017068421254),(1448,7969822190145161560199),(1449,1819524072472936480),(1450,1085495068713197741),(1451,126455112474729),(1452,1040455223410622617),(1453,9187550532977523703905),(1454,136901144469657),(1455,132506990731428),(1456,140204444623032),(1457,6789122479188201316485),(1458,136905037242564),(1459,6457112614906776092808),(1460,10134634628),(1461,1237124),(1462,959367887847833733),(1463,972895731307823254),(1464,136904701427847),(1468,101167217918085),(1469,9445872506202488479932),(1470,972895731307823239),(1471,131404458352765),(1472,137454457340082),(1473,990910679573217413),(1474,53327991848980),(1475,127004801384580),(1476,121510263562372),(1477,77077913344508114605703313),(1478,69822142816288),(1479,29140279730208),(1480,8301967182757513920662),(1481,9445881521099398504670),(1482,1085491219885859020),(1483,9445881516150522241214),(1485,1067452079008948356),(1486,1153061708313141438),(1487,1153061708514320574),(1488,77380144799411771899764896),(1489,76473450434700800018735264),(1490,1153061709319626942),(1491,1121518367436087446),(1493,140203303690415),(1494,972894631594926228),(1495,53330475032593),(1496,1153058409979633880),(1497,140754200355032),(1498,999917878962176135),(1499,9445746397715736666272),(1500,8302007728900203028615),(1501,1121518367436087431),(1502,1121528813937500375),(1503,1139543212446990500),(1506,972894627769155719),(1507,1130525566757953671),(1508,572025879736934462),(1509,9445881507354093682848),(1510,990910679572709523),(1511,77380144857966262831538351),(1512,138554573168781),(1513,999894786331902102),(1514,1013428677710069908),(1515,1153061706366836926),(1516,1013431976446263501),(1517,1135039063399170237),(1518,999919528296767623),(1519,508967238012370985),(1520,68723033915428),(1521,8892253978219376681096),(1522,83572547723273),(1523,131952670613609),(1524,69521425955105635693084806),(1525,1148557009174143166),(1526,120411020517526),(1527,97867676172351),(1528,999919528296767638),(1529,8560307171481238175876),(1530,1044959372592316548),(1531,140199679279254),(1532,53330340872209),(1534,140204713058524),(1535,1148557009912266936),(1536,1139547611097530552),(1538,1148557009039925461),(1540,7859141737249454194841),(1542,98967322140813),(1543,12148088980),(1544,1148550408278778001),(1545,8892344070006422151300),(1546,10268876934),(1547,1013422626436186257),(1548,136905372655769),(1549,1144046262788145329),(1551,47834460635158),(1552,1837528577726980174),(1553,1153058409375604949),(1555,3837386660635610390535),(1556,15503769769),(1557,1842018980395655174),(1558,563003285440069692),(1559,959366236768223379),(1561,8302034716959037333646),(1563,1044959372592316565),(1565,37783101318059662709833774),(1566,15101305038),(1568,1013431976379072665),(1569,1017926228882333860),(1570,563003285574426692),(1571,842272648067317908),(1572,131957436235919),(1573,139103053717710),(1574,77077581330138582339649705),(1575,121504558719036),(1578,954875284410507429),(1580,1139538264241643693),(1581,1148557009375518910),(1582,468400752277233669),(1583,815249400700108948),(1584,140204511453359),(1585,9335178463333262827537),(1586,1148554810352271544),(1587,9408979025752053498076),(1588,77077802650529023699435670),(1589,1130525566757953686),(1590,1148554809748234424),(1591,572025879535558743),(1592,563003285574426644),(1594,131406002446470),(1595,1148554809748234456),(1597,8560329705974331154566),(1598,81917173448740),(1601,8117540287062857785477),(1602,1148557009979580604),(1604,81917643235364),(1605,1139547610493493461),(1607,8560307184677793996933),(1609,9445746396616225054880),(1611,572010485164728345),(1614,8707854109071898083473),(1615,116561924366501),(1616,1139532215988297893),(1617,1139547611097366716),(1618,9335137996365679403184),(1619,1139534415213011092),(1620,76171182117836391183908996),(1622,1148557009174143198),(1624,1153060606586691772),(1625,121510263562405),(1626,139104932995241),(1627,5192910944804581875748044407046296),(1629,1148557008368713906),(1633,1044928033289609351),(1634,1153061709319610556),(1635,68726724927508),(1636,1044962118283944007),(1641,9408915964910768808070),(1644,1139548160517742780),(1645,9408852905719624155286),(1646,9445818456959444689056),(1647,1139534415213011140),(1648,631424986754742959875395158166),(1649,3136216737647807332357),(1651,38386900045993434027507756),(1652,123709689569425),(1653,896317492863058052),(1655,1022438075987951764),(1656,53332622811168),(1657,16711876777),(1658,1121515609998917656),(1660,8781695141205238923414),(1661,270245118056177705),(1662,9187559531922454118424),(1665,15973802153),(1666,5152328797761643523430703074508974),(1668,1475820599486753849348),(1670,97868280283286),(1671,2140029502325107515398),(1672,1135008823070654488),(1673,689131017068421252),(1674,572017632325853246),(1675,9372026980360560910486),(1676,122060287959187),(1677,1153060608667254963),(1678,99517547618454),(1679,3542193746401240399948),(1680,4686022496006420889679),(1681,103366241099940),(1682,131406002446487),(1683,1153061707440685272),(1684,990912325283381388),(1685,4169459613798484017169),(1686,12147957893),(1687,1148555359906676908),(1688,8744770122914773704864),(1689,8117526774614708363397),(1690,572025878663061566),(1691,9335178522164786217148),(1693,3763541157889266212870),(1694,459421593857802316),(1695,1139534415213011077),(1697,123709488275664),(1699,116561924366485),(1700,1148557009375387829),(1701,963883583310864535),(1702,999903582089322631),(1703,7969961814928219381896),(1704,9445746397715535364256),(1705,9187491977934352736390),(1707,8191327264456402321558),(1708,7932928701997742456968),(1709,68723637919792),(1711,224854221955118),(1712,53330475089945),(1713,3837161484502867968005),(1715,68726725238869),(1716,140754603163873),(1717,10805035056),(1718,1121523313157750919),(1719,126457663250599),(1722,69827377856572),(1723,2576175538225075449395465706487852),(1724,1153060609002799278),(1725,382843355748802585),(1727,53330340872217),(1728,126457663250575),(1729,62126568210473),(1731,68723436593188),(1732,572024229798355023),(1733,12819275941),(1734,68725584339012),(1736,8523726907),(1737,490945691066671136),(1738,68726725271643),(1740,15053106176229332729888),(1741,1842020078028251140),(1742,68726724976693),(1744,104465752727702),(1745,27203708975711765798461486),(1747,139102986330285),(1748,108307734503444),(1749,631425591586668723356292612286),(1751,633898146602654644319360024744),(1755,123709958054101),(1756,631425591512845717163984273598),(1757,222109872152620),(1758,21104030036377521739939954747970674732),(1759,67102983902946036691419280),(1760,563017029469773901),(1761,34088887328785),(1763,554003234286264358),(1764,4685981958661636603942),(1765,122408351358898278440075296),(1766,2140029502325107499012),(1767,468430992672546863),(1768,116561924366473),(1769,563017030140862524),(1770,118207567528083),(1771,391835709247488007),(1772,8707908162161353302184),(1774,508963938873499696),(1775,62126567923729),(1776,1035923583082487951),(1777,77078245372382394145046678),(1778,17114833121),(1779,38387896242240906133602348),(1780,9335183037310225408172),(1781,999893686014886030),(1782,1148557008301703358),(1787,4169459613796068098093),(1788,9408875429213171417238),(1789,16980353120),(1790,1139548160853287093),(1791,572025877991931983),(1793,999919526551486614),(1796,140204444541135),(1799,127005942448278),(1800,722988416932649641539545645060),(1801,972878685320454280),(1802,1121515065209725064),(1804,5922721114836959459402475278508036),(1805,22541666254865),(1806,76473265944723366846775390),(1807,7305658334849832984711),(1809,117270416693082401068769324),(1810,1153045214564942032),(1811,101167217819798),(1812,77379554490089513927573649),(1813,1139547611097522392),(1815,7305658333200229924999),(1816,29140078370836),(1817,4021858607171692167176),(1818,8486511172590022500448),(1819,8486258962214796730392),(1821,572019281391763503),(1822,119860458823823),(1825,124807321944214),(1826,990895282383388812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610774 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13562ee836b0ae5 0x13a65078cc90875 0x339a289c26b1611 0x268a293c3110612) (w 0x37b22a4c17d151a 0x1934361455989e6 0x33ea2afc67f0cfa 0x1c9c22b45678626)) (q (w 0xe022c8c6210c7e 0x5c3c645a38946 0x4ac210841d0072 0x9a43aa45d5824a) (w 0x3b4453426784ce 0x104414f8a6c8bef 0x1c743c185a68c13 0x185e2c4854e8b4f))) (q (q (w 0x79c398825b19f1 0x1af431d46378422 0x6444e1463b88e2 0x18544ab85528ccb) (w 0xc3c15982af035a 0xe0c1cc8d048d27 0x29400f87f88d97 0x1b9e2818a7a8dc7)) (q (w 0x2fca374c6bd1761 0x1aac36747058b26 0x1c462d48b5e8d9f 0x347a38ac3ed17b1) (w 0x21942734723872e 0x1c9e2798cac8e4b 0x1542394c4f51881 0x1934642472b8b6a)))) (q (q (q (w 0xf341e88c688e5b 0x100c20e472f8316 0x18842eb831a8e63 0xdda18dc6a50d4e) (w 0x26b420e47358782 0x1b1432686a88e7f 0x2c842b047438d4e 0x1974157474f8ac6)) (q (w 0x1314219465d8c2a 0x1d5e2798a208eab 0x27d42ba8c771409 0xe6c29a475b8b12) (w 0x22640b08c928ec3 0x322c2a182ad10ba 0xab6261846b0d72 0x2fda2a1c4b50a69))) (q (q (w 0x13142fb4767822e 0x10142718b348bef 0x32405f84af0daa 0x49a3b6c75d018a) (w 0x45c519403b8076 0x1dfe08b845c8ef7 0x1b523ccc6ab12c5 0x179a060c0c1018e)) (q (w 0x1ebe2bb857304ae 0x281a416c461085d 0x8e42a8884b845e 0x1d562368754909b) (w 0xdac315849b0711 0x161c5ed48538a82 0x72c1058a930a9e 0x34da42ec54106b6))))) (q (q (q (q (w 0x312c21886210816 0x17c3ff82b7056a 0x103417f485f814a 0x1f9442f4861985e) (w 0x193c10b84970bc2 0x130c36148658ca2 0x217c33e86790bba 0x15dc2c385470a8a)) (q (w 0x7ec00781e90af6 0x71c0e5854110ca 0x194c3cb44c3856a 0x111635784448a8f) (w 0x1e5e6ee85c7141d 0x349a42fc0e70575 0x12ac28e48658d66 0x223e1b582f290cf))) (q (q (w 0x26244ac0331905 0x152a1e3c0a3078e 0x227e2c988998b56 0x20b2453c2751ab5) (w 0x20b62048033005e 0x1f9245fc4cf0855 0xf3c22a48c38a0a 0xf3c22d48c98ae6)) (q (w 0x87c1a648cd8796 0x91456e4227844e 0x14641d783e2919f 0x66c07d43e38a3a) (w 0x59c17c816e81f7 0x23562758bf085f3 0x15f446bc34f0d25 0x185a46dc0071182)))) (q (q (q (w 0x13fc3f246178a82 0x23be25e842c91d7 0x1d5236fc35b0dbd 0x11bc09d475581c2) (w 0x20ec0e648f585ce 0x10b401387889077 0x13143aa8b51027e 0x1ad455447898352)) (q (w 0x12a41fd851c91f7 0x24361f78b1687f7 0x113431b8a0519f1 0x245e13981f6921f) (w 0x2df248cc3cd1b01 0x2e417f492d86e2 0x23ae28288ea9263 0x1f944a6c5ab1481))) (q (q (w 0x10be3f2842e92a3 0x25765968bdd06ed 0x11b43ec80070fad 0x1dac354498788ce) (w 0xf0442788428ed7 0x2d043334843878a 0x19f42fc867a909f 0x18a4167845c8cf7)) (q (w 0x1c9c2638558932b 0x175c2818a94898f 0x1c9e2c3888e8ab3 0x1b322e7c5cf0d15) (w 0x6743bd406580ca 0xa7c08882d68ef7 0x21e60708878911f 0x23de5dd88f7174d)))))) (q (q (q (q (q (w 0x1dfa4cbc4bd1a51 0x2c5c21b435f86be 0x27a21bc07915d2 0x194c5864999810e) (w 0x26de1ad8ab09363 0xea24e1c28b0751 0x272e03f87e50b56 0x2624e6c6ad1625)) (q (w 0x23dc57d49eb833a 0x23de20484611706 0xdb24f7c6ad0c95 0x96c2f3436d822a) (w 0x15042c58a2e940f 0xb41d1835c9437 0x1f4417487be9443 0x8c022800e9447))) (q (q (w 0xeb42034a2d8162 0xbdc115824e875b 0x25b430a85668457 0x101e20988f2849f) (w 0xa5c15d82cb0db5 0x185612d82da8827 0x15da479c1e71416 0x1044006854118ea)) (q (w 0xbdc16382ba945f 0xad45fa42bb852e 0x2c2a083031066 0x2dc208840d0c42) (w 0xaec5178574816f 0x2de2a080b5016e 0xb6c1e5811106e9 0xbf400685770aea)))) (q (q (q (w 0x150414b80b70c56 0x20cc15b8c368577 0xaec20980db0162 0x18ac17f82fb05fa) (w 0x2de14b8541016e 0x153411b80d7057d 0x15040f38217038e 0x281a15dc0b7052e)) (q (w 0xadc34e854d0b5a 0xb6c16b862b042e 0xa5c05880b511e6 0x15d42bb83cb016e) (w 0xafa058c5410576 0x2d60e3854d046e 0x2d410b810d11e5 0xa5c2a080b70162))) (q (q (w 0x72c61b891e8163 0x33ac5c38576816f 0xa5c2a08237816e 0x105452242bb8162) (w 0x16b41c382bf042e 0x72c2a68375186e 0x2e242a542f78012 0x24542d48de90cf6)) (q (w 0x1441b788f30bce 0xa5c0f485770aea 0x2c4007854118b2 0x103663787ea8607) (w 0x138418883fb1145 0xca4195866309b6 0x65452d84a9128e 0x10343da87f7100a))))) (q (q (q (q (w 0xaec3fa82df0c82 0x79c4248a0a8577 0x72c61b82bf122a 0xa5c2a083030012) (w 0x344432486f28607 0x203440b823709be 0xaec181882b1002 0x8de05882970a82)) (q (w 0xafc2de8319042d 0x153461b8359016a 0x3c0e582f70a9e 0x15d42b98a0b03d2) (w 0xaee05882970a82 0xcc405c89151151 0xc0c65d864d0bbe 0xaec14b854118b2))) (q (q (w 0x244462a854c85ef 0x18ac20a83850b7a 0x2c414b854112d2 0xc0e15d85d105ee) (w 0x15040e38c370169 0x17ec298440d852e 0xe141ae854b0bf2 0x18ac20a8493091a)) (q (w 0xb6c23b823705fa 0x14450282e105be 0x15040f485771406 0xaec2df80b1052e) (w 0xc0c10b80b1001e 0x12342984413881a 0x17ec31583890926 0x16f417d85d30bf2)))) (q (q (q (w 0xd6415f823708ee 0x153c2a68c3705c2 0x104c69681cb016e 0xa5c2a082170606) (w 0x103417b82bb0b7e 0x178424c88f2816f 0xa5c2a080b703ce 0x22641c440b78576)) (q (w 0xbf4315840b0fca 0x15c41ba805105b6 0x2b645aa8217052e 0x8de2e980b70a82) (w 0x3a15dc1e90da1 0x7a415d82f78e2e 0x2c411b85770577 0xbda11bc0b70a82))) (q (q (w 0x15d217bc00f0396 0x2dc05885410576 0x2d4212854e8577 0x1a74198862b038e) (w 0x14447982db140a 0x150417b81e90aee 0xaec05b80b1052e 0xbda05ac2bb046e)) (q (w 0x1cf205bc5410162 0x174c2de423786e2 0xafc2a683890632 0x3c0188ab906b2) (w 0x1b442a742bb8a82 0x103410b897d0576 0xa5c2bb857303ce 0x2d411b80b70162))))))) (q (q (q (q (q (q (w 0x19bc2de42bb8a82 0x85c31581e71492 0xafc1c4897d081e 0x153c2a68c3706b2) (w 0xa5c206800f0396 0x150411b80b70162 0x2c605a82bb06d6 0x16e42da83310cb1)) (q (w 0x154205ac38505fa 0xadc30440b79b16 0x2c42c387ee856f 0xc0e20789528577) (w 0x72c1c483590e55 0x1c9444e8400881b 0x9d43458d611bba 0xd3c3d887c50fea))) (q (q (w 0x16d4193863f016e 0xb6c3158cbb0716 0x444208838905be 0xc0c206800f111e) (w 0x15f414b85410cb6 0xdc4058856d0b16 0x2de15d843506d6 0xcc4209c1c718bd)) (q (w 0xb6c315814d0cb2 0x44420880d70db6 0x2b0a0a6c2970a82 0xafc18e842580c2) (w 0x3c0e580e90927 0x2c42b68297029a 0x53605b838506e2 0xc424ccbdb0aa1)))) (q (q (q (w 0x33ac0e5891f0572 0x161c14b8541111e 0x124a15cc0b10ada 0x15040e585510062) (w 0x124e058856d052e 0x104442982b70aa1 0x1504249800f06ba 0x53415c8371052e)) (q (w 0x250415f42b7816e 0xadc2a28bdb0573 0x2c42c38297029a 0x3a05bc0b706e2) (w 0x2dc3f3414d911e 0xad41908498816f 0x2c42c487f0856f 0x52c2778c328927))) (q (q (w 0x14c600387e88933 0x15f405b87e70926 0x14449340b78162 0x72c0e3806105b6) (w 0xd6c15b4493852e 0xdd41c1810d001e 0xcd416982db00a2 0x15b405b82970a82)) (q (w 0xade4d580b10b0e 0x15b414b8493163d 0xade15b80b70162 0xe22249c4930aa1) (w 0x82c2478545874a 0x2d4249448f936e 0x30bc16d885306aa 0x18ac247800f0222))))) (q (q (q (q (w 0xdc41b58409114a 0x15042b680b7056e 0x196205ac0b1052e 0xd5421884cd0a0e) (w 0xe2205bc49b0812 0x117424d80b70a0a 0x2d40888c2f10c2 0x150414b84090c56)) (q (w 0x19b41d28bda816f 0x26dc0e5820b057e 0xf3c34d8a06856f 0x7a422e857b05b6) (w 0x3bc15b448f8232 0x3c06d80b6856f 0x1024315848f056e 0x2c42c382970a82))) (q (q (w 0xc7c15f40b7816a 0x79c30a42b7838e 0x2d414b8217092e 0xa5c4308413091f) (w 0x36e086854101b6 0x179a249c65513f1 0x104a2fdc659070e 0x21745b44413852e)) (q (w 0x36c2478659070a 0x18562a082970c56 0xb6c324c1cb16d1 0x185417d82fd057e) (w 0x18ac06d80b50926 0x156a17ec541052e 0x15ac0f4849705f6 0x2d4058841305fa)))) (q (q (q (w 0x150414b862b01b6 0xe24266843085fb 0x125c10b85e10fca 0xbf43278651056e) (w 0x150414b862b016a 0x5d40cf8d50856f 0x133c1ce843308f2 0xbf635f8bdb17a2)) (q (w 0x154417e8a270711 0xbf620587e5056a 0xafa209c4cd0cf9 0x178416f82fd0c92) (w 0x123c10b85df146a 0x162414b8541092e 0x2dc05a80b10b0e 0x310a15bc2b701b6))) (q (q (w 0xcc405742fd838e 0x7a42bd84938bce 0x2d40588587052e 0xbf415b82150706) (w 0x311a24bc54106aa 0xadc24b800f0396 0xd5417e80db052e 0x85424944978a82)) (q (w 0x44c2474215852e 0x3c0f4857b042a 0x2c42c3849701de 0xbf41c180db016a) (w 0x281a10ac54106aa 0x151c50344938662 0x6ac6a844978712 0x377c68a87a9102e)))))) (q (q (q (q (q (w 0x296c41186bf101a 0x7c3f4455b8fea 0x2c7a2adc55b0c2b 0xa5c16084c3122a) (w 0x162405b880b016a 0x296c41344c38162 0xf142ad88290986 0x96c24b83cf0bba)) (q (w 0x8542c38297064e 0x15040f4857b0b7e 0x2c42c480b7016a 0xe2212dc297015e) (w 0x2ba24bc5dd0a8e 0x7c3df8a5b064e 0x96c3de87b50f82 0x16fc05b80b10b12))) (q (q (w 0x2d40f4857b092e 0x2de2a08297042a 0xb7c12dc1071461 0xada05bc297016e) (w 0x217415f85b70632 0x3c07781cb0416 0xa5c2a08215016e 0x336c32c40b781b6)) (q (w 0x18ac23d82ff0936 0x36e20889fb0c12 0x34b416f825b001d 0x124c16d420b852e) (w 0x15c0e786c90af6 0x71c0fc81f3001e 0xa5c2a081ad0396 0x2d405885870afa)))) (q (q (q (w 0xc5c18e848e842b 0xa5c10a82bf04b7 0x1c3f48275022e 0x36a10ac0b10afa) (w 0x85406dc111019e 0x162414b85410fd2 0x1c15d80b7016a 0x36a10ac0b10afa)) (q (w 0x2c42c482970a82 0x1b1206dc0b7016a 0x15ac19286a309e6 0x123c198865505b6) (w 0x2c42c38589052e 0x15ec5bf82da856f 0x3c15b81e90fa6 0x96c15f81cb038e))) (q (q (w 0x1f4405a82970a82 0x1c2c587c901b6 0x1f2408b80b10afa 0x162c2be8007042a) (w 0x36e05b87e70162 0xc9c52d8bf70fe9 0x7a42bd82db0b7e 0x1fcc06b80e9001e)) (q (w 0x34c1054215852e 0x2d42a082148417 0x45c3f440db81b6 0x36c3f38007042b) (w 0x36e05b80b10afa 0xb7c434820b1279 0x36c3f8420b9a5a 0x85206dc0b10b12))))) (q (q (q (q (w 0x2943f4421594ce 0x2dc10a425b8fce 0x32c417e421581b6 0x13c42478389063e) (w 0x117423d86510a42 0xc0c20889fb0c56 0x2dc10a820b04b6 0x36c0588589016a)) (q (w 0xb6a15bc541052e 0x3c0f4857b140e 0x85412d8303081a 0x2c42c380b5016e) (w 0xadc2a0829701b6 0x19e4294867c8577 0xbf42db806085fb 0x15ac2f082db122a))) (q (q (w 0x116c22e8621052e 0x85412d82bb09e2 0x2c405a80b701b6 0x2f9452181f6862f) (w 0x2341f3809c8633 0xc7c18c87c4863f 0xafc14480290046 0x3c17e81cb0b6e)) (q (w 0x73c0f381e9122a 0x116c31083170af6 0x82c12d84f108ba 0x162c05a80b7042a) (w 0x36c058857d0b0e 0xaec15b8541052e 0x3c0e582b88053 0x15ec0f381e9122a)))) (q (q (q (w 0xaec014847b119a 0x2dc10a820b04b6 0x36c0588589016a 0xa615b8541052e) (w 0x7a42bd869f05b5 0xc0c281840d001e 0x2d405b821504b6 0xadc2a0829701b6)) (q (w 0x234c23d42b78052 0xa432682b708b6 0x36c10a820b04b6 0x2c42c480b5016e) (w 0xe7c4d986748053 0x1a7c34b864b0cf2 0x104a058c5b50c9a 0xdc420a8a271366))) (q (q (w 0xcc450d80b10af6 0xa42a08cbb05b6 0x2d62da864d03d2 0x2de17e841308e5) (w 0x1544239839f04e1 0x162405b89b3144e 0xcc450d80b10aea 0x19340148541066e)) (q (w 0x2fac23940b18b6a 0x153451385890ad2 0x2da06dc5b50a82 0x225a105c64d051a) (w 0x36c10589b3045e 0xa42a083710162 0x1172058c5b503d2 0x193433c80b70d2a)))))))) (q (q (q (q (q (q (q (w 0x27d42bd89f90646 0x2d4314829d0162 0xe242da81e90a82 0x11dc60284788163) (w 0x144083811913ea 0xe240f485b50162 0x2fdc19c83ba8163 0x2d626083a90a5a)) (q (w 0x117434f82eb05b1 0x27d405a84790812 0x154460681e90af6 0x2d661480290a82) (w 0x2de315869d05b5 0x22d41d48e1f0515 0x154460680b508da 0x30a41c480290fca))) (q (q (w 0x3c08981e90a82 0x7a44fa87f0816b 0xbac4658cda81b7 0x2032083c47708f6) (w 0x82e40487c9114e 0x1cfc00d80c30d8d 0x1c44284a9185a 0x1f541c58037061e)) (q (w 0x15dc083857d0fe6 0x7a461489f50a82 0x36c3f38029001e 0x2c41c48113016a) (w 0xa74057401b801e 0x6c2dc82170662 0x7a42a0857b0bbe 0x152a00dc00f0712)))) (q (q (q (w 0x1bd410b40b58fca 0x14fc5d581bd0187 0xbac44340db8b16 0xa423b87e501b6) (w 0x41e0f4837100a2 0x2dc31182c31401 0x1624597841513fe 0x1504083846b0d66)) (q (w 0x6c028837103d2 0x2e6c5b24107801e 0x9c63f282158c2e 0x41c23c8475014e) (w 0x6c02883710052 0x276c4e14107801e 0x73411485b9099e 0x1241c48029181a))) (q (q (w 0x1f94007801b009a 0x36aa145c10708da 0x16e42b4833110ee 0x11b414585510a9e) (w 0x7a42a087e508de 0x6c02880b10712 0x280a145c107001e 0x7a4173858904b2)) (q (w 0x6a429b425980a2 0x16e42a58973073e 0xb64198869f0d2e 0xdc412c847300a2) (w 0xa362a081e90aea 0x5ba15bcbe70fe1 0x1534118839f1366 0xa7410b85b90a96))))) (q (q (q (q (w 0x4cc5fb80290a82 0x7a45d5828d026a 0x41c14580510712 0x2002099c00f0036) (w 0x4d63e387fd114e 0x1a8a146c9870fc1 0xae643b86a90a42 0x4d609a80070415)) (q (w 0x1f3c41088a7104d 0x11cc15b828d026a 0x15a415c83270052 0x7a414584730266) (w 0x96402883710162 0x2c6007801b020e 0x162c13281bd1985 0x14408380b10267))) (q (q (w 0x1f6200dc00f0036 0x2c63eb87e1000e 0x4d619c84fb13b9 0x2fdc1478c7d1161) (w 0xadc05881e90092 0xa40d6837104b2 0x150405a80510266 0x3c1c4801b0b72)) (q (w 0x15041c485b90a9a 0x1440f48bab0186 0x148c49940b1801e 0x25cc04d40b58a4a) (w 0x289c0d085511442 0x1dc05a86c50b6a 0x1a8c14e821704be 0xcc443b82db0d52)))) (q (q (q (w 0xe240148541039a 0x4cc12c804d0092 0x15a400781e900a2 0xe7c45640b58162) (w 0x134c33e40c38422 0x150406185511366 0x2d42dc81330052 0x1440f488770712)) (q (w 0x4d436240b5801e 0x13443b86a3016a 0x15a40f4805104b2 0x2c619c800f0162) (w 0x2d602881e9110d 0xa405a821505d5 0x30e18782f0816b 0x1c3c3d687bf0f2a))) (q (q (w 0xffc3ea841f0192 0x268440241338fce 0x1fdc3ec87b5101a 0x1aac6ec809d0266) (w 0xbac5d9858918ee 0xe641a780290a82 0x2d444383a30742 0xdc400d838903d2)) (q (w 0x3c02680510092 0x18a445f40b58162 0xbac2dc8b648267 0x4cc16d8ceb0662) (w 0x7a401480b50fca 0x3c028801b0712 0x1f9406d401b8162 0x15340de8c4c8163)))))) (q (q (q (q (q (w 0x36c05b83a1053a 0x1054681858b0a82 0xdc4028801b0162 0x6e007838903d2) (w 0x2c61d383a316c9 0x17b41dc847f1201 0xd1c34586890486 0x237c3208923072e)) (q (w 0x13041c440b5861e 0xa7445e40db896a 0x9041c888a2826b 0x2a341a683490cce) (w 0xe14285417d82fa 0x32cc388420b8706 0x23fa10ac5a91482 0x237c3308b0b072e))) (q (q (w 0x1904331847f0c82 0x99652d88370772 0x2e2a145c1010e99 0x924507428d8356) (w 0x5240c442b9906e 0xb0e02883788577 0x111217ec4f51b6d 0x6940f7431789da)) (q (w 0xbce2c382f283df 0x21e218cc5031085 0x1424397431f88da 0xe8e07586de86f3) (w 0x28ca1d3c36b1191 0x15043ad43bb833a 0x11161d086ca881b 0x114a247c0bf0fb9)))) (q (q (q (w 0x99c13740318062 0x49c3418c1e84cf 0x23041ff841d0726 0x3246d4869284df) (w 0x19aa1c9c0070afa 0x1066187834f0832 0x303417c822f02dd 0x2f4411c82f888a7)) (q (w 0x106c3a5841c8473 0x12e42778e248927 0x359c5928400892f 0xffc1be84a515a2) (w 0x1ad4329889286fb 0x28242938e228803 0x1d2458085cd0e42 0x303c4e485528937))) (q (q (w 0x16746ba44b58382 0x12d60ec84b5060a 0x2caa260c557141d 0x9342ba44c38622) (w 0x1b92278c61f12d2 0x1744200896107ca 0x1a92285c6b50afa 0x13b41018209058e)) (q (w 0xd741c480270ca6 0x6f430783e507d6 0x2d5c14185ad041e 0x83e35a857d0a16) (w 0x297400384170662 0x1c27d8417041e 0x2400d420f8d6a 0x15046148c7b001a))))) (q (q (q (q (w 0xadc0e883850706 0x1c2be820f0c5a 0x24654450b886a 0x744285854118f6) (w 0x105c21a820f056e 0x1c2be862d014a 0x142e69e861c841f 0xadc2be843518f5)) (q (w 0x1c31681d10a82 0xa3c0898d168a43 0x78c27484e30a16 0x19046e08dff0a42) (w 0x7443f987f50aaa 0xffc31680a5056e 0x1f5215bc0070afa 0x236c3f944e98052))) (q (q (w 0xe02290c4e9014a 0x148e3c585cf09c6 0x37fc27485211856 0x17ac1ff86411b82) (w 0xdc2aa820f056e 0x83c3fa80a50fe6 0x25c40558c1e806f 0x2f4a290c9a91a76)) (q (w 0x40c56c85258432 0x66c1538d750b4a 0x135c4608779019a 0x252428587210dd6) (w 0x37fc6e0852311a2 0x1fd41be87b10c82 0x17ac003857d07fe 0x15042aa820f056e)))) (q (q (q (w 0x13a2066c001000a 0x33407a826f0192 0x236c2744005800a 0x37fc6e0838110d6) (w 0xffc3fa837d0c82 0x1410782b70bd6 0x4407d800e819b 0x142c24f84d70a42)) (q (w 0x37fc6e0849311a2 0x1fd41be87b10c82 0x17ac1ff8005019a 0xdc2aa820f056e) (w 0x1f52002c0a50fe6 0x2d5c2be84b50726 0x1fcc1ff820f0fea 0xde0038005014a))) (q (q (w 0x40c46285250935 0x67c26b8b5705c6 0x19046e087ed0982 0xadc2f5837d1bfe) (w 0x1fcc1ff820f0fea 0x1ec40038005014a 0x11fc3314005806e 0xc840b740378c86)) (q (w 0x11ac43240cd8996 0x13cc5da420f898a 0xa9e35d8b7a84df 0x2ef206cc0d91799) (w 0x1d8450842b78b26 0xfc4583439389ea 0x29400f87fa88ff 0x126e2d385ee8927))))))) (q (q (q (q (q (q (w 0xec61d883af141d 0x85a25accef0a9d 0x7d6313829d03ea 0x380a260c935105d) (w 0x150a285c5010336 0xe945b2452189de 0x148e17e880c874b 0x1eba292c6b31ad1)) (q (w 0x52c24e452786ea 0x14a614f89e6893b 0x1daa21cc1e10871 0x1a92296c6530296) (w 0x26229fc6530a02 0x12c142807d008e 0xb5c5ae806103d6 0xb9c31385411c86))) (q (q (w 0x2ae451484448a87 0x153452380fb0146 0xe7c10583991bb2 0x1c14510835d0742) (w 0x82e1738b630a86 0x28ea145c1a10515 0x150e23380ff0822 0x151e09287750255)) (q (w 0x13641c0899110cd 0xae226ccd9909ba 0xd5c21942b989be 0x8d42268c288aaf) (w 0xe042d28d66846b 0x89c6ba444d8f06 0x15a603e89d68ab7 0x15ae46f87231ae9)))) (q (q (q (w 0x15ee10b89691289 0x1aa20a0c1170281 0x8ea2e7c45d0ae2 0x37403546099442) (w 0x5f60be851c80d7 0x12ac28a83910cbd 0x18761c389b08a2b 0x190e69688691065)) (q (w 0x1a9227bc4f71741 0x56c58b46498ca6 0x1946045819d0312 0xea225ec4bd1309) (w 0x3022335c3ef0b5e 0x2342336c29705be 0x2162337c4df1bfe 0x17f46ec467581d6))) (q (q (w 0x7c615581f08bfb 0x1ff2155c4ef0939 0x2c8a24ec01f014a 0x13cc579467b872a) (w 0x203c00288028d07 0x11c02282d88d17 0x201c00287fa8d27 0x1a7e11182b28d3b)) (q (w 0x201a363c8df0fe9 0x1b8c40244938926 0x1b2e2558d768d93 0x16f2368c6411245) (w 0x150430b854d06aa 0x322421646db8b12 0x73436d46df8816 0x1b8e10a83f88db7))))) (q (q (q (q (w 0x30b2375c0331825 0x67422946f3861e 0xd461a886e28deb 0xed2371c3071081) (w 0x1b541dacb8d0dba 0xb940fa84388dbb 0x7d62a0858915b2 0x10e60f4871916e1)) (q (w 0xa43ea828f17c1 0xc9c4b24719835a 0x35b4007810d05aa 0x152c2a680330e32) (w 0x15045ad85f90c66 0x1c8601487d50b12 0x10a4211897703f5 0xe64086835d0712))) (q (q (w 0x153430780331572 0xa40fa85fd0ba6 0x1c8e2c4854116b6 0x11d2203c4070711) (w 0x3c1ad838912fa 0x16b42d58217080e 0x174c56c850d0e46 0x46c2c4854116b6)) (q (w 0x2dc4028894a880f 0x654187840703d2 0x101e39080290faa 0x2d942ce86d10fe9) (w 0x1f542a0858d080e 0x1344f544078052 0x2ae41cc83f51452 0x152c2a6860f0462)))) (q (q (q (w 0xb1410b89f50b5a 0x27fc203829f053a 0x174c56c850d0e42 0x15045ad81f50bfa) (w 0x1f02203c0290b12 0x1c8e237872198de 0x3912395ccf50fce 0x8c4019835d073e)) (q (w 0x17e42a5854d0ea2 0x16245ad82e713fe 0x274c05e84170a82 0xa43ea830f0952) (w 0x16245ad85bf0e42 0x512390c5410b1a 0x15343a882311372 0x2a043bd41458a82))) (q (q (w 0x6740a285ad0b56 0x1ed411b82f10f2a 0x105c2fe85d30f5a 0xc3c25489d3017a) (w 0x163439587210faa 0x7d420380290b7e 0x1fcc2c4854116b6 0xcc0bd883a828b)) (q (w 0x15344c189d10416 0x17fc3cf819b0a96 0x27fc3e482f10bf2 0x1c840a282e708d2) (w 0x105c25489d3017a 0x7d42fe84070e56 0x16245ad85bf0a1a 0x1fcc18785410b1a)))))) (q (q (q (q (q (w 0x19620a2c0290faa 0x2e0422b820b892a 0x43c55c829f0822 0x1fd463787e9046e) (w 0x15344c180330426 0x33cc5d985f90a96 0xa42c687f3028a 0x16242a08b5b0b7e)) (q (w 0x24941ad83a4828b 0xe962c48541191e 0x1f544d081450fce 0x26843f344078052) (w 0x6a24ac0290faa 0x7ec0078b710496 0x2d6c3478407092a 0x1b0470485890a82))) (q (q (w 0x101e28681451766 0x15040fd83a5001d 0x101e20387f2892b 0x1ec220cc419135d) (w 0x101e2c488e7080e 0x101c316841710d9 0x96436089fe8bfb 0x2dc42fe847505ce)) (q (w 0x96620381450a1a 0x27fc16a86970d81 0x2d6c28682e701fa 0x17f614f85890a82) (w 0x9c63298e0904e1 0x11d43da81fb0e46 0xa412c800f0bfa 0x15045ad85bf0a1a)))) (q (q (q (w 0x96620381450b12 0x1fca053c0f7014d 0x3de2a080a704b2 0x15040fd82710bf5) (w 0xa436d82130422 0x1404319864884b3 0x41c138c339110e 0x2dc41b78051140a)) (q (w 0x84412c800f03d2 0x3dc08d84750db6 0x2d6c2868029014e 0x101c0a285890a82) (w 0x41e2de898281ef 0x2dc34d80b308b9 0x18ac65483830bce 0x3c14f841111e6))) (q (q (w 0x3dc2308237021e 0x5142c4854116b6 0x18cc35240b3880e 0x111c22180b785aa) (w 0x15ec4b483310c52 0x3de2c485411756 0x96641189a10ff9 0x1804221c96b0fe5)) (q (w 0x97404e87b104b2 0x118407b85e71836 0x2c42038b5b08d2 0x1624286838311c6) (w 0x2d942dc81450a82 0xd6430b81c3004a 0x96601487d50166 0x1fcc3ca830f17f1))))) (q (q (q (q (w 0x185c0e186010886 0x105423780290faa 0x2d942dc87af0af6 0xdd42bb81e706b2) (w 0x15042c480090706 0x2c12c8385028a 0x1e9212ec4070166 0x97441187cd0186)) (q (w 0xa43ea86170386 0x30e059814506b2 0x2740b98177016d 0x293431480c30146) (w 0x79c2bd89690662 0x9641ba85770f5e 0x185c2dc81c3004a 0x2c41ac88e316ca))) (q (q (w 0x14342c485410706 0x2cc0048407028a 0x9c420785ce8163 0x194c0d0817308ea) (w 0x179c19c85010146 0x14341e888e30712 0x2de2c4854116b6 0x272061c3c507e5)) (q (w 0x15045ad80c3016e 0x1f9a05bc50d0b12 0x24941a787f30de6 0xa43ea80b11222) (w 0x2cc0a285890a82 0x2ce5d5857a8163 0x30a40538235121d 0x150417281e119e6)))) (q (q (q (w 0x2d1c48740a78b12 0x2e042238e0e8187 0x15344e381458cd2 0x11d411b89ff1572) (w 0x226c005850d142e 0x162405880a70052 0x16dc0a241738a82 0xf3c4ca817316ca)) (q (w 0x30c2bb87af0706 0x143450b89ff08ea 0x2c42c4854116b6 0x26f42f940c3814e) (w 0x293405bc0b70c02 0x185c2ce8c0d004a 0x226c5ad85bf16ca 0x162405880a70052))) (q (q (w 0xa2405b41458a82 0xb42a689c70b3a 0x10440a28ab9004e 0x23341e7845d1136) (w 0x1ebc0f382cb0706 0x2c45ad85bf0aee 0x8dc0618029014e 0xe22013c5890a82)) (q (w 0x260c2da802d925e 0x9c1b58a050422 0x2c42c4854116b6 0x2bfa013c029014e) (w 0x3dc4e385b7045e 0x15043f480271102 0xa4058805f0b12 0x2de16588cc804f))))))))) (q (q (q (q (q (q (q (q (w 0x22ca013c0270fdd 0x18dc4e385e70392 0x231c05381031c1e 0x2d6c014802705ce) (w 0x9e05885890a82 0x19c40fd8c8f001d 0x179c10889830cd2 0x258c11b8409074e)) (q (w 0x162401480a708c2 0x17c3f440c38a82 0x5ce01480b1028b 0x24740b987990185) (w 0x16242a08b5b004e 0x32d41a840278162 0x9e05880270d6e 0xa465a87731945))) (q (q (w 0xa7c2088b808163 0x16242a082371572 0x5ce0fa8cf28187 0x149a0bbc5011c05) (w 0x8cc0e683830012 0x15045b286171222 0x32415941c98b12 0x1f543f987e7061e)) (q (w 0x1f044a18d7483c3 0x1fcc2a0823703c2 0x6b411981cd105a 0x241c5b2859d0c2e) (w 0x12da0f0c0290b12 0xe243f586b908ca 0x7d61b58b650b6a 0x8be314845105b5)))) (q (q (q (w 0x2eac2bd83310892 0x15040fa81e10d02 0x2d9430b82330b12 0x1a54165845a83c3) (w 0x15dc07b8bb3142e 0x3de2a085890ae6 0x1fe43d080c91c35 0x7d623287cb0f6e)) (q (w 0x2740fa80b7142d 0x3dc3d78b1d07a2 0x15dc2b981e7149a 0x734416802503c2) (w 0x2d9430b8c0d0466 0x241c01487d50a82 0x2354360409d8b12 0xd641c440b78606))) (q (q (w 0x84c575865881ef 0x10441d0862b1306 0x1f9407b800f06ba 0x2ecc50b82c5016e) (w 0x45c04e8029046e 0x15cc1b58b2f0aea 0x1faa05bc5410b12 0x2de05b81e188ca)) (q (w 0x844534868f1409 0x15042a689830186 0x7d65d980290b12 0x7d41d08bed0711) (w 0x45c05b81e1119a 0x63204ec027013a 0xf4424a862b0172 0x2dc416282c7079e))))) (q (q (q (q (w 0x281420685e70bf6 0x41c05bc2110426 0x162450b85410d72 0x1b020f0cbb30052) (w 0x7820fac80500be 0x2dc4c141e18742 0x15040fa86b903c2 0x16244738a171766)) (q (w 0x32446040b78052 0xd340c7817683c3 0xc3c0f087f90fca 0x204c3db880504ea) (w 0x1acc34b88170f96 0x239c05b88811c12 0x2ecc01487d50b12 0xb2c69289f4816f))) (q (q (w 0x72205bca17016e 0xe941c284150166 0x2c2c485411222 0xa45b28233039a) (w 0x1ae440240b38c2e 0x2c654405f80be 0x19643158495082a 0xe0c1c381070426)) (q (w 0x2cbc0f482c506ea 0xd3c05b85750ae6 0x2ecc50b805f0166 0xa42c4854111ce) (w 0x27fc297818a80bf 0x2ce16282cf059a 0x84c20a86590c56 0xf241ae81070016)))) (q (q (q (w 0x7241c18387079a 0x15cc014846b1aa6 0x15042c4857503d2 0x41c4bd8b80816f) (w 0x7241c183870846 0x11d42c48541089e 0x2dc3608b19058a 0x15cc014805f0aaa)) (q (w 0x15042c4857503d2 0x7d61e58d52816f 0x17ec20a80b31701 0x41c65482130016) (w 0xe0c1c383cf07a2 0x15042bb87af03ce 0x2ce23580290b12 0x8444c183a1020d))) (q (q (w 0x15040e480b3140a 0x722059c0290b12 0x8444c181070742 0x8d62c48541140a) (w 0x17ec3fc84230c55 0x41c1a7821303c2 0x79c16283831222 0x2c6411a85770f5e)) (q (w 0x2dc05987b70d82 0x17c2c485410aaa 0x6a059c0290faa 0x340048ca9070a) (w 0x15045978e0903ea 0x192205bc46b0b12 0x7843f3410789da 0x1ce446041e78faa)))))) (q (q (q (q (q (w 0x250c4ad41f58ffa 0x63c0fa81e70f5a 0xd3c1cf83990a6e 0x1a944b485b90a96) (w 0xe2427d86b308d6 0x15dc5b882c7020e 0x1fac63686b3016e 0x15040598e091756)) (q (w 0x1fcc04e805f0b12 0x1492059c029004e 0x7242dc8bab12d2 0x35ec1a78b651222) (w 0x2014187846b0fee 0x16242a080b30f6a 0x27402f80290faa 0x17c43780270fe6))) (q (q (w 0x2012059c027013a 0x11c448e87e7014a 0x27402f80b3028a 0x17e01380290b12) (w 0x38ac1fc87c30161 0x16242a086b70b52 0x174c37a83f4813b 0x3764303854d1b5e)) (q (w 0x2ec00740b18a82 0x176c14e82ff03d2 0x10e2059cad9042e 0x114c0b6800f02e2) (w 0x8c405886331236 0x2cc2d6854d0ea2 0x109c211835b16d6 0x2742a083550852)))) (q (q (q (w 0x2c623580290b12 0x1904058895716c9 0xa43ea846b1032 0x2743f985410b1a) (w 0x1f5436888188163 0xe241e682f28167 0x14ac28f84b90576 0x2ee0cf82f8816f)) (q (w 0x85c0598061016e 0x16742d68c0d005e 0x2d9430b8705113e 0x162456c858d0052) (w 0x2ce04e87f30a82 0x2de2a686eb1b5d 0x2740cf802905f1 0x16b42d58d471442))) (q (q (w 0x162401486bd016e 0x12345c041078a82 0xbec0b241c98cae 0x14ac0e48415128a) (w 0xa740058931020e 0x16ac10b8d4706ba 0x1af451080b70b5a 0x162456c802908ca)) (q (w 0x1c64315400b8a82 0xe1442286590172 0x84c20f835d017a 0x15344c187510066) (w 0x20141ff89230b3a 0x20643fc86410b12 0x2c400585410b1a 0x2743f980b3069e))))) (q (q (q (q (w 0x1e3a05bc0290faa 0xc3c05b8c190e1e 0x2cc1a7800b0ff2 0x1fcc01487d50162) (w 0x82c587400b813a 0x153401980c3021e 0x162410985ad0a96 0x2602058c5410b1a)) (q (w 0x260c10b85ab053a 0x2b6401487270162 0x2c04e85410b12 0x15044ab89828163) (w 0xe22059c0290faa 0x3c5b8836f0dbe 0x7843fc835501b2 0x15341a781ad0066))) (q (q (w 0x190405985ad0a96 0x20643db80b1100a 0x1fcc18785410b1a 0x1f542c488e7013a) (w 0x313c00586e90052 0x2c3748819061e 0x17c2c6809d0fe6 0x9c01487d50a82)) (q (w 0x2c0b980a68017 0x180c116800e8017 0xa657a8198804f 0x1c7202fc3ed0a75) (w 0x151c26c409d8622 0x2d4407e8b4e814f 0x11bc0d388f5027e 0x26ac0b740b181c2)))) (q (q (q (w 0x2de0a287f28167 0x2e62e9836b0af1 0x1fca061c0ed1279 0x344a083c0a518e2) (w 0x10aa035c13900d6 0x155a0a2c40908c2 0x5b20b9c389116e 0x133c042816f02e2)) (q (w 0x5c613b8bf882db 0x12a4187841913a5 0x78620588ee8393 0x192a032c1a100c9) (w 0xcec0c441e78d56 0x1f453541f58116 0x17a0b2c1f502ca 0x1e41fb405f8356))) (q (q (w 0x1c92105c92102ce 0x140c48442138c8e 0x171c61d422d8bba 0x8d626983888463) (w 0x36212cc1a90a71 0x40c5b140d9898a 0x36c474425d833a 0x2c276861c81b7)) (q (w 0xa26267814484e3 0x24ea162c8eb11ed 0xb1e350860b0c7e 0x378a166c0eb136d) (w 0x11e45d642cf8a12 0x486284812085e7 0x274404c80490e69 0x36ea04cc91900fa))))))) (q (q (q (q (q (q (w 0x22dc4db42ff8ab6 0xd662fb87d486a3 0xd762ec8bcf0d45 0x10ca1b7c50715e5) (w 0x1f521bac4cf06aa 0xc3c4e940df81be 0xe7e4e287d4870b 0x5460c681510315)) (q (w 0x2e7c1d0c53f0711 0xe1c27e895c874b 0xe9e2518518870f 0x24821e4c6b1173d) (w 0xf360f781870e2a 0x14fa059c0ed0165 0x28741a540ed8672 0x248c10d86f8879f))) (q (q (w 0x86e1868227069a 0x1f52113c31d0fa9 0x6e43ea41c5838a 0xaf615e87d48373) (w 0x1f5218ec8330fa9 0x39c3ea42e185c2 0xafe15f87d481cf 0x1f521e8c8350fa9)) (q (w 0x35c3ea40e981d2 0x34e06987d481af 0x1f52071c0e30fa9 0x6fc3ea40ef81de) (w 0xb7616e87d4837f 0x1f5216fc2df0fa9 0x7043ea4297852e 0x71e0e387d48383)))) (q (q (q (w 0xbaa0e5c1cb0fa9 0xa8c0e642eb8546 0xad615a87d4839b 0x1f52190c3210fa9) (w 0x24f43ea43f59326 0xfe64d587d487ef 0x1f52203c99d0fa9 0x22bc3ea440b94c6)) (q (w 0x105648a87d4881b 0x1f5220cca370fa9 0x28343ea425384a6 0x109e53787d48847) (w 0x1f52214cac90fa9 0x35243ea442b95b6 0x10e654987d48867 0x1f52221ca510fa9))) (q (q (w 0x2de43ea44479336 0x113e49487d48893 0x1f52228cc110fa9 0x22943ea445394fe) (w 0x123669987d488df 0x1f5224acd230fa9 0x34b43ea44b79a3a 0x140e6d087d48a03)) (q (w 0x1f5228fcdfd0fa9 0xa8c38745278ebe 0x14be4a087d48a57 0x1ce22abca6b0fa9) (w 0x7643ea455b8546 0xb0616087d483b3 0xbe22b9c85f0fa9 0xbdc3ea42f98546))))) (q (q (q (q (w 0x15e65b687d485ef 0x1f5211cc2a30471 0x389c3ea40cd819a 0x163632187d48b13) (w 0x1f522dec66d0fa9 0x33c3ea40c38186 0x2ee15180ba819f 0x1f5205bc2a3016d)) (q (w 0x2cc3ea416582ca 0x107c30d82a08167 0x5e00b80150543 0xa8e3ff800b0ff5) (w 0x171e0658ce30565 0x368a2e9c1af0565 0x17c46ca82ed151e 0x283c52d8d751a42))) (q (q (w 0x155a176c641071e 0x17922ecc3f913ee 0x21c59d45e5946a 0x1e220c3c18b030e) (w 0xc2404e45e788da 0x5940fa83f8813b 0x13b425c828c82cb 0x13b616f831c83eb)) (q (w 0x1a822f9c19f19b9 0xa9a2fbc65309fa 0x148c40b42a78b52 0x2943f945239002) (w 0x17f631186fa8bf7 0x337c22c88d50fc9 0xaaa2ffc40908be 0x6bc71942ab881e)))) (q (q (q (w 0xc3c268880c8c03 0x16961cb85a48c0f 0x182e18786631246 0x228a30bc2751afd) (w 0x1640fc461d956a 0x18ae25486ec83f3 0x33a319c50110d1 0x367206fc63301be)) (q (w 0x120a106c20d0b4a 0x71c2a9448380a2 0x24413f45a58b5a 0x1704446427f8a8e) (w 0x1a6449f454789be 0x33741d246338c9a 0xe960cf84fb0d6a 0xbcc44482eb03a9))) (q (q (w 0x325a179c6210c46 0xbfc1a446438d96 0x102422f8bd485ff 0x195e0d583648c93) (w 0xafa32cc6b5172d 0x71c15f4669838a 0x114403c8aca8cdb 0x87c55b861c8ce3)) (q (w 0x21ec1a684ab0946 0xc3c46f8923032a 0x136c1d3421f8c82 0xb7c08580c28c3b) (w 0x1a562678b108187 0x343a34bc4e513e1 0xc1c3b140438086 0x32446b8d7a8d33)))))) (q (q (q (q (q (w 0x194c155469b861e 0xabc1478afc8557 0x1b461958e3a8d97 0x1b6e03c80e902dd) (w 0x1bdc28386c31a35 0x157c19189350776 0x119c43146df8016 0xd3c0d682a08dd3)) (q (w 0xa86064854b0a9a 0x8fe547823f1b8d 0x296a0e5c1cb057d 0x44422e46eb8b9a) (w 0x111c03046ed8822 0x1bd6224800e8de7 0x10741c680c71291 0xe342ea46f98836))) (q (q (w 0xc8433f438d8842 0x13e471445d58d76 0x225443480ce8cff 0x1172067c5bd01ce) (w 0x1b72073c4550262 0x3ac1a841318fb6 0x36441958ce686a3 0x17045e48a2b071e)) (q (w 0xeda1c7c64112da 0xec61d885cb09ca 0xede08c81e51a19 0x1f1222acd030f89) (w 0x139618281d983b2 0x2692163c49f058d 0x29440746dd8952 0x334c2bb46fb9006)))) (q (q (q (w 0x7043e245778aea 0x36ec54d85d28383 0x2f7c1eb87490696 0x9d42c084a70942) (w 0x174e06485c1032a 0x17d41ed80290a31 0x1c3e182895a8e0b 0x18e07c800300c5)) (q (w 0x19c42ec86c50e65 0x2745478ad68bb3 0x18743a4838105fe 0xbfe3208197160a) (w 0x184a104c2090f89 0x42c25b4613937a 0x187662285fa896f 0x1a38ac585000d))) (q (q (w 0x15fc00347198b06 0x1a603487c48e43 0x11a400580ff1699 0x179e07085e681ff) (w 0x1f122cbc5970f89 0x9ac38e4205840a 0x357c1a4834d0652 0xee43814723971a)) (q (w 0x84e1c882128773 0x1512381c3910b4d 0x1c843f8448b8916 0xfe22a2c7e90fda) (w 0xb7414b82d303b6 0x1e40128b668e57 0x101c206800f0aae 0xe7c169852f021a))))) (q (q (q (q (w 0xce414b82e10886 0x44c08686f4880f 0x110e14b8889081b 0x62c108808703d5) (w 0x1bd619c85070ef6 0x27c35183ef0d89 0x2cc0458257049a 0x7c179c4cf05e6)) (q (w 0x1bd43da80070f66 0x5dc090838900fe 0x38dc19c829705b6 0x11e40b946a38f7a) (w 0x92c50c85e302e7 0x142445b81748e5f 0xafc012809a8a13 0x1764362815f17ae))) (q (q (w 0x5940bd81730ce2 0x1ecc00f824b0a12 0x14bc007800700f2 0x45c089810d0f6a) (w 0x110c16e8e370d46 0x1e5419c84070f7a 0xa5c28681970816 0x102c3d8409b831e)) (q (w 0x5ce0458de082cb 0x22220bdc2971bf1 0x5ee14b817b05ba 0x1fc00382f30ff1) (w 0xe2440286c91c6a 0x48428186f5102a 0xce45fb8177073e 0x63c14b817b0f42)))) (q (q (q (w 0x5940ca81910236 0xa5c165844882ef 0x9446dc417b96d6 0xb84074872f08a2) (w 0x94619c829705a6 0xbce2ab83f90cd1 0x1c3fc850904a2 0xb8440a86c91c6a)) (q (w 0xce414b817b05a6 0x20145b5807901d2 0x1cac1e8417b822e 0x2dac19c817b05ba) (w 0x6e424a417b8f42 0x1cac16981db0aae 0x94619c829705ba 0xe8632c85f30741))) (q (q (w 0x14dc1cc848d08ed 0xf461c48c3d176e 0x18841e885e305e5 0x3a427d8a01173a) (w 0x72e07481ca85e7 0x33a41b282c307a5 0x97c4f6807702be 0x1a3c0e583f90126)) (q (w 0x71421c407789f6 0x1dc630855707f2 0xe9429682f301d2 0x1de0c7811b09f6) (w 0x11dc1ab8cef05ed 0xd2049c0e917b2 0x24c1f6839900ea 0xad404180e90b36)))))))) (q (q (q (q (q (q (q (w 0xe2461e808302de 0xa5c17082cb00ee 0xe9429680e904a2 0x45c089810d001e) (w 0x6540bb817b09f6 0x63c0b2811b0322 0x43400784490672 0x1de0bb82970226)) (q (w 0x143ce408389d2 0x1b32049c79f0f4e 0xc720b2c00f008e 0x6543d0416f8de6) (w 0x65c3db41778f2a 0xa5c206417b8322 0x5cc0c5416f82de 0x1ec20b9c11705b6))) (q (q (w 0x16c42ea41c581be 0x13d40b941cb8996 0x208424e88090f4a 0x187c2cd89c682e7) (w 0x72c45684e9038e 0x5bc17082dd0422 0x16d470e41cb8996 0x170426b84ef0712)) (q (w 0x24c37d81ef0776 0x104a049c0610996 0x7941c488770b6a 0x75425e832f1722) (w 0x44c26583210126 0xa5c03080af0fda 0x18414b80af02e6 0x5a40158b3a8127)))) (q (q (q (w 0xc8429780cd0872 0xedc5e940af8996 0x2bc089809309ea 0x16bc1c44093852e) (w 0x147c2ea8a850c9e 0x20c0c781cb0126 0x6440b782e105ba 0x59a049c4cb038a)) (q (w 0x254074877b00fa 0x45c25c814b001e 0x1b6a04ac4f5084e 0x2b2c0438073187a) (w 0xa1411385690146 0x13d43bd807d07e2 0x63c0c880df0f36 0x1ce0e2816f05ba))) (q (q (w 0x61c1dd82270db5 0xfe436d8164815f 0x2bc42a807f162e 0xa5c16d81ef187a) (w 0x30f40b540af87e2 0xa142b48acb02fe 0xcd403083f900fa 0x2dac05740cd87e2)) (q (w 0x2152057c0cd0db6 0x1944045847f00fe 0x59e1f883f902cb 0x2345b582bb086d) (w 0x132461e885503de 0x35c0b4417387e2 0x5cc057c0af028e 0x3363d380cd02ce))))) (q (q (q (q (w 0x35e08981ef0711 0x89c1fc806102c9 0xb240c2416587e2 0x10dc00741678312) (w 0x1840a3814901ae 0xe24046856902ce 0x198c19f883709ae 0x13143f9868b0c82)) (q (w 0x2bc24f84b90992 0x33404983f102ca 0x5bc17081c50322 0x1ce0418073031e) (w 0xcd403080850165 0x7140c8879a815f 0x93416d407380e6 0x2cc0ba8181013e))) (q (q (w 0xe2403f8c17015e 0x75414b8537092e 0x1afc0c784c50cfe 0x5bc17080830126) (w 0x21c0b340af80e6 0xe24007814b09de 0x19fc05783ed0416 0x63c26281d51236)) (q (w 0x5bc17080730d7e 0x252057c0830126 0x13bc65b8167010e 0x11da04ac2e10296) (w 0xe2402f83ed0922 0x17e1708c3d012a 0x27c3bd82290871 0x57c0ae815908ee)))) (q (q (q (w 0x19fc1f381670a72 0x63c02f84f9011a 0x1cc04186bf01be 0x2bc0b782e10126) (w 0x1fac0e281910f36 0x122a02fc1c5032a 0x1ab42148891174a 0xe9a039c331159a)) (q (w 0x1acc1384083806e 0x2560bd81768127 0x2d8a04fc00b0d9d 0x1ad427b40af834e) (w 0x33608688f88167 0x19fa06bc38312a1 0x251c2fd414b834a 0x57616f858c82b3))) (q (q (w 0x1a0a058c2e70161 0x2c55e41658d6a 0x5be1be85fa82cf 0x8fa013c19d004d) (w 0x2c3a141738486 0x5de2e4823082eb 0x1aa0bdc64110f5 0xd841d8406b834e)) (q (w 0x5e063801682ff 0x1f12063c2e90f89 0xa043e241818b32 0x62614187c4830f) (w 0x1f120d2c1bb0f89 0x16543e241b98372 0x7162c587c48377 0x1f120e5c58f0f89)))))) (q (q (q (q (q (w 0xa1c3e241ef85ca 0x8a613e87c48417 0x1f12118c27b0f89 0x1bc3e2407180e2) (w 0x1b603687c480df 0x1f12033c0670f89 0xb8c3e241bf837e 0x90e16e87c4847f)) (q (w 0x1f120edc1db0f89 0x78c3e241dd83ba 0x6f60de87c483c7 0x1f120e1c1c30f89) (w 0x8043e241df83be 0x7fe0ff87c48403 0x1f12103c2070f89 0x7b40f542038406))) (q (q (w 0x7360f681cc83d7 0x166a03ac1ed00e9 0x7b4175424d83da 0xc4c3008d7483db) (w 0x9c60e0854e84a3 0x152c2a782330399 0x9ee063863c8467 0xb7c2b9427d88d2)) (q (w 0x130c5a94281852e 0x24409842838322 0x2b4c1068548850f 0x1dbc05f86d512e2) (w 0x9fc04887db0f06 0xdc0be4091861e 0x146401bc51d075e 0x49c00a82b082fb)))) (q (q (q (w 0x72c1014015818a 0x80a13fc20b134e 0x532101c189037a 0x1520a6c23f00de) (w 0x3c20783890112 0x22608786ed08ba 0x36fa158c2930025 0x45c5fb833906f2)) (q (w 0x61c03680a2856b 0x77c00742bb80f6 0x390c16c81fb0587 0x15c462041fb83de) (w 0x5d20b3c1670d52 0x1b520bac33b0bbe 0x20f2164c0c10e62 0xb2e28e851b09c2))) (q (q (w 0x8a60c48229042d 0x10c216ec6ad0901 0xb8e204835701d6 0x12d2172c08703d5) (w 0x3272011c0250046 0x1a4c007402586aa 0x1a400742e99c26 0x7c3f342eb9c26)) (q (w 0x361c00c82ae85e7 0x1c4c00cc30b0522 0x46416c42918dfe 0x116413642f783be) (w 0x1222136c40916de 0x42c09e813b1692 0x104093431d942a 0x141c15a403d807a))))) (q (q (q (q (w 0x9f62cb827c856b 0x9ea136c10b04d9 0x2d2c5b7427b8b2e 0x15040e187168643) (w 0xd54144432f838a 0x102419042899506 0x1140248b6e8643 0x5364d3814c808b)) (q (w 0x305219fc5811b91 0xd5609d813d00d2 0x21a460a806f027d 0x81a080c3550202) (w 0x4d616c82d7026a 0xb6409fc1db042d 0xd563bb8331053a 0xd860c081890411))) (q (q (w 0x2224443829f0585 0xdf62cb863886cb 0x81a1c1c1c1089d 0x1d8a103c9a70396) (w 0xecc21e43998616 0xe5c4c543a5887e 0x269c0e289f28763 0xf462cb88c6876f)) (q (w 0x8121e9c0671635 0x6046324205826a 0xb4c115820087cf 0xfb619586ea8403) (w 0x2b82203c05d1ac5 0x9d42c084070daa 0x10541cd835c881b 0x19342d78cc50cee)))) (q (q (q (w 0x17dc386879286bb 0x1f7c36485eb09fa 0x205c36485590c9a 0xcb61bb832c8737) (w 0x104e3f284cf1561 0xc662eb83190c19 0x152c5df8ca5193d 0x214417d861f0452)) (q (w 0xbee0dd85a91142 0x13cc11683bf0c95 0xce01981cc845b 0x154a12cc3e504b1) (w 0x2fa220ac1bb0382 0x13c2137c4f304de 0x109e2e888fb12c2 0x196435286530711))) (q (q (w 0xf944bf442989e6 0x148450983888863 0x22c17243938726 0xe4e22f839285cb) (w 0x153221bc5070b89 0x3a21cc5b7037a 0x10da037c06900de 0x10f631686c50c9a)) (q (w 0x4d609a81a50585 0x1ba21ec19b0879 0x222409e843f853e 0x11cc0cd823f0206) (w 0xfda21ec62d087a 0xbaa069c0fd01a6 0x3f614b88b90846 0xfdc29380e30585))))))) (q (q (q (q (w 0xaf2071c8b901a6 0xce467041bf837e 0x120c19642bd8a0e 0x23c422d86290796) (w 0xb0e283833908ae 0x45c316847b0c9a 0x96c21e862d0d8a 0x162212dc62d0d8a)) (q (w 0x46612181df0232 0xbae0e885310fcd 0x50628383390281 0x14c43fb425b84b6) (w 0x10f600387e68847 0x363212dc25b05d5 0x12a40be42eb86a6 0x2b9c3f9817d861e))) (q (q (w 0x10ac20c8072889f 0xda039c8b90d5a 0x1fcc254851909ca 0xde12d844f00e6) (w 0x384a039c6ad1549 0x11cc3cf823f00e2 0x65c0c7862d00e6 0x2244ca8afc8833)) (q (w 0x2640388be3015e 0x62434087a9154e 0x22611f810b06aa 0x6d60da87010ef9) (w 0x171c2438c2d07c2 0x224187862b0952 0x17ac08583550432 0x106404d8531047e)))) (w 0x1c01b818f032e 0x1bc11b04b6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,123703179010133),(3,66527433515093),(5,2040039),(9,10773137257317103992836),(10,238718269719232517),(11,382835107062423557),(12,10773461521438949605416),(13,631421964108098477984668860548),(15,139102516093015),(16,66498889919009148279898245),(17,8560280159230396276869),(18,8707854111820878553233),(19,990909028627521670),(20,38387564173826530413551648),(22,139102651007180),(24,972885832146034821),(25,887303695665373225),(27,42373807874514249646544975706448371752),(29,175654130839355399),(30,39034340671495),(33,2619698892536864374823),(34,972895731307323527),(47,426017),(48,1564844),(49,688374454119786135678038908934),(50,936832844864520327),(51,79723788034088),(52,84121834545192),(53,7969682573058819375249),(54,79723788017704),(55,84122438541352),(56,84122371432488),(57,140204713058519),(58,83572548509737),(59,140203168006177),(64,69825095983126),(65,563003285842657312),(72,20771459279432506411963638076439527449),(73,1148554810285105371),(74,123155504037921),(75,1080995317645107374),(76,8486398587000874860689),(78,224858516987950),(79,9408979025202901401774),(82,16979255381),(83,309519165554809368008336810004),(84,1013428675763445908),(86,414377896640176147),(87,828746454143213701),(88,136903493099665),(89,9408924968811891384480),(90,572025878998401077),(91,1040449171868319797),(92,8892375605649576943782),(93,76170628661441293259472949),(96,1824004580007124998),(97,118211795427380),(99,136901614051368),(102,14094074003),(103,990910679572750388),(105,101165338615860),(107,1085494518420775117),(108,123709555384467),(109,8302016736649616703694),(111,1253428),(113,84122706280488),(114,117108257235078),(115,8191322758108935561369),(116,10000310324),(118,17181958363),(119,117107988668468),(123,119860593467525),(125,122060555886739),(126,7969714099905343422504),(127,136903627317395),(128,972878685320454184),(131,53332153114644),(135,14429642884),(140,118206560108584),(144,9408771827179080302737),(152,38385350312301468095496198),(153,972894631259308211),(154,574459795199435346410422206504),(159,102266125475880),(160,140754603081943),(161,123315119582654135588864081),(162,1121517267924459716),(165,1153045214430617745),(166,8523364120095532040232),(167,1126021967399051411),(168,999903580948439182),(172,436900846740611104),(174,12751937588),(178,1148550411231879340),(179,5172638446277362911358802996813977),(182,7859236318339858276500),(183,61578758774869),(184,62128917020689),(185,572014334193311791),(186,9408920468511067455663),(187,38388006967750691788636218),(189,69827377463343),(190,563003285439946784),(191,572025879065714767),(192,136905372803112),(195,97318390079528),(196,132503030833192),(201,436871705521192977),(204,1819524076029780000),(210,95118829854760),(218,1643838055930699780),(220,95118829191208),(221,16175145000),(222,11611185192),(223,6789203541231573303336),(224,11073388584),(225,11074052136),(226,15638257704),(227,11611185204),(228,1044903839536947253),(229,132506789404712),(230,774709854475821097),(232,131956831363177),(233,76775645027646455489609894),(234,14295408692),(235,9445872504003532390573),(236,12616892456),(237,11745419304),(238,127005338427432),(239,11208286248),(240,120411020501140),(241,127004801294376),(243,1148557009912316124),(245,1035923583015108649),(246,1116994422614433833),(247,16711622696),(248,18438074320190232779202568),(250,1148550411231912081),(252,3837138962656105013255),(253,75567051163834215077806120),(254,8486358055704008507529),(255,6789194543930004275240),(256,70124671235668553455927336),(257,8892375573760450822184),(258,8560118003802200670248),(259,8892371076208808493096),(260,8560118009300698333224),(261,132503030603816),(262,13429792697192867651637),(263,140204444491989),(265,314473948469262345536983933006),(266,1139543212379840724),(269,68723033874464),(271,572025878662783001),(274,468430990323638319),(275,12684992564),(276,132503634845736),(277,12819341489),(278,9445881522747994808535),(279,968389931717607590),(280,97318524297256),(281,8560307171478016008233),(282,139103053758670),(283,1044962122311327879),(284,76171182140351087295758389),(287,12416393256),(289,12415565864),(291,88859885128367218314510342),(293,17114554581),(294,1117024664621465641),(295,563012079385419817),(296,38388006927186405009727496),(297,101166815035444),(300,77380144799411771631329433),(301,77077876473539064297889832),(302,101165338599557),(306,4686036006255144190012),(307,33853243727977340482306097),(310,69521204589672050697109657),(311,77077507516135194125549774),(312,1044959371517657128),(317,136903694426152),(318,136903627317288),(319,8892371065211611840552),(320,117110606078004),(321,14905541237433497231377),(323,38386604744946624145596434),(324,136904164696277),(325,828746454008995975),(326,9408924968812025708689),(328,14499703821029274386472),(330,88255421988844984502124548),(331,1466420),(332,4464607518428148318249),(333,1013431976379195590),(336,8707908162154976944153),(337,116556286443604),(338,42207877481547381159018757182532493448),(339,1139543211977121980),(340,623994323909180582197724250245),(341,140202833830103),(342,139104932864213),(344,10773137251818203668484),(346,1148536114426151056),(347,136905372737751),(348,572025878663061551),(349,7674624745369370665000),(350,77078245453459833499156630),(351,846774597487591476),(352,139102516609076),(353,5172633493912705975549992082014358),(354,1121517267924459717),(355,5192928280801425454351815676395645),(356,14942277077601376845828),(357,15053115174631689027616),(358,120960709206149),(359,9408965491310919418006),(366,140204713058509),(367,12416393268),(368,16711622708),(369,990910129817362565),(370,1035919733248090153),(372,65289004850688287698993284),(373,11954053159750694699012),(374,4686036006805437251688),(375,1153061707440390297),(376,53330340814865),(377,139096341798996),(378,51682885181459),(379,968378385838432296),(380,76170443977821176980406325),(381,77380587593328784234414120),(382,15101255893),(383,572025878662987793),(384,1139531663681945745),(385,1139534965237276850),(394,4575067281746565644332),(395,1148557008301678808),(396,633902378027490730761478856880),(397,5192928280801130306443336580513926),(398,7969961814928219381910),(399,1013427024415604872),(400,8486475169637701173382),(402,140203706269883),(406,5030607101831722761240512524632198),(407,127007888285736),(408,17114325164),(409,1148557008704381141),(415,4685981958111276376102),(416,414377898989232148),(418,31434026881047496004640776),(424,118211795861637),(426,1148519071593185320),(428,123709488275508),(430,9445881522748665733172),(431,122060220809287),(432,75264524430411644328280104),(434,1148519070116642856),(438,999917328870793351),(439,1153061708514386092),(442,118761551667348),(444,9408807865323961450646),(446,140754199969832),(448,224306412503116),(449,101165002293288),(450,68725651185684),(451,1148544363515281623),(454,27808430162463454560198676),(455,4686036006805034557527),(457,9445818456958974992544),(460,68723436593172),(461,77380661380304522873610336),(463,136901949571124),(464,9445881516150522364094),(465,959356890315292805),(466,47834259382294),(467,563003286044237856),(470,468430991934496847),(472,4132561616001506328620),(474,1819524072003149856),(475,15503769640),(476,33854018585813373099032620),(477,122057334636689),(478,68010194893606654997430422),(479,139103322218702),(481,968378385436033177),(483,7637744768020833730696),(484,1148554810352066750),(486,68010268680573601973452945),(487,38387564205351728073539616),(488,1148557009912004648),(489,6493974569610130808872),(496,1639371844329447468),(497,101553901355201108105232400),(499,1148554810351878184),(502,69827377815599),(506,103366442385460),(507,101165137297460),(508,12685000756),(509,563003285440143392),(512,1148550411634614491),(515,3837161484502868107269),(517,17114013748),(518,21103786600404536056727932331358306310),(521,8043748807169063624852),(522,1085497265722130472),(529,963886876610854998),(530,118209446772902),(531,633902378396466153429483135184),(532,77380661380305078737010878),(535,8043753310768959438996),(536,77380661380305078199910573),(537,1148557009375387700),(539,77078245453459833499156633),(540,1139538264241578024),(542,116556353568855),(543,98416559464488),(545,17114267700),(546,628946386297930151885222052014),(547,12349448244),(548,101167016222772),(550,123315045791160495952724012),(553,139104395993140),(554,15973802024),(556,972895731106570390),(567,117107988676660),(574,3136216737648746856454),(577,109414159106183),(578,52232909922324),(579,563000534983155748),(580,84122639843460),(583,29139474259987),(585,1139537163924217958),(587,140752589643984),(588,1013430322749120654),(589,2515298598550982951010975776882732),(600,62128917299217),(601,119860794851527),(603,118209245290548),(606,986405429000274068),(607,1153060607929024727),(608,1139548160517644462),(611,140204712927447),(618,9408884439714182652111),(620,15053106176229332672544),(628,1892404),(630,104463873523764),(640,10268745780),(645,1148538314254655638),(649,68722496970784),(650,563017030140936269),(651,140754468700334),(657,1134975282261442644),(658,140204511797473),(660,136901949595795),(661,8264825944947502260245),(671,140754602909886),(673,1148541614467260563),(674,1117019165787299925),(675,4685981958111478079510),(683,140199410892852),(684,1148557009375387855),(685,8855121764102300934165),(686,572024230469156911),(687,76473708756679523212951740),(691,562979093835259945),(692,8892267487368991350926),(693,38388006891177951573426236),(695,563017031214342189),(699,77077581330138584218648710),(700,959367887646138420),(701,1148542163887702188),(712,9261238420729274294334),(715,16712015912),(721,15053106167432971141196),(722,1085495066699866164),(723,4575283464424686731308),(734,117108995465268),(737,34156250045217882449068076),(738,77078245453459833968918681),(739,46733271146501),(743,5172633488774476053746941877870742),(745,2576145825246059582091927163838489),(749,8892375605646690926742),(754,8855513642149189451954),(755,123709353820313),(761,1153054010859307213),(765,8322211925),(766,76473265944718414077902868),(767,1139534415213011094),(769,8117526762517664243845),(771,8154424768003639320629),(772,71334445664062866655125668),(773,13429792702691700809772),(777,131951059804241),(778,139102583955577),(779,508960088233680921),(782,53332153114692),(789,563009333559468085),(791,9445872501254350430382),(793,1148557008167469247),(795,1044962119492427926),(797,136905372737689),(801,2576175538225075449392165963530265),(804,123709488275604),(811,1013430876934627473),(814,563017579627978772),(818,32988100501521),(821,76473450412173454421926028),(822,846774598091571252),(823,314474552673922236670552981580),(826,14295408774),(829,504463086280081412),(840,572010485164728352),(841,104465953792135),(842,7859236316688711581841),(843,4686022496006085206095),(844,3959857172),(845,1044903838731378713),(846,8486515701484524347494),(847,490925348289355796),(867,139646366089276),(868,1139533865389334624),(869,9408807852670852702228),(870,7674566190327542120583),(872,69826572435503),(873,213858904293420),(874,222652312633348),(875,3318039),(876,224851335888900),(878,563009333559468052),(879,5132043912277876361743058515181713),(880,3318025),(881,46733204037657),(882,1085491219885859022),(883,140202699579596),(884,1013431976379170969),(887,161083554308100),(888,1153060608666992819),(891,127005539819670),(892,27808614647920792477220889),(893,1144053407936053374),(896,3252517),(897,4575283467173465800748),(898,2576145827361938038852806953533472),(899,3350821),(900,29140078297108),(903,103911432462368),(904,139104396042404),(905,216057927548972),(906,544997683157966889),(908,544992185599828009),(909,222105241501740),(910,224854020571180),(912,544997684231725141),(913,1842042070140002336),(914,3542202753600629358668),(915,132506655056079),(916,123709488152729),(918,140204713058492),(923,3252549),(925,3318085),(928,3252551),(930,3318087),(932,222657145061452),(935,98531513050719486512644174),(937,382845004546236437),(938,123709353918617),(939,1148541614467752086),(940,3318097),(942,3318109),(947,140202162405542),(950,8214690355266556165292223898001429),(951,18135842856281025699545094),(955,1148519071996018838),(957,122060220498065),(959,122060220809414),(962,572019282331631663),(963,140203907670182),(966,3136320334185749331972),(967,382843355748802580),(968,9445872497403912134830),(971,4686036006805034360880),(1005,238713322386694149),(1007,1153060609606762702),(1009,1148557009912299708),(1010,119861063303365),(1042,999903581619495047),(1048,382835107532316694),(1051,69827377741886),(1052,51682885672982),(1054,1837521980522930254),(1055,69825297276990),(1056,382838957635182617),(1059,122060220833945),(1061,990887036851585172),(1062,8338919220998489505940),(1063,8560172045896539406396),(1064,1153060609606951132),(1067,51682885394454),(1069,1130524467246309524),(1073,999917878962176153),(1074,1148554809278431448),(1076,10268893316),(1078,119305065365528),(1080,37782363340203724858834988),(1081,119305065463832),(1082,936832844864536709),(1083,138001461330070),(1086,9445881516150925017260),(1087,119307280056404),(1089,4464621033075656753200),(1090,119307280056406),(1091,140200081932438),(1093,1121520016703504534),(1103,1121528813534683332),(1105,3320765255823988736044),(1107,563012079989465129),(1109,131956831232041),(1110,139104999932078),(1115,14832804046),(1117,1841985443277717510),(1121,1004422578101199045),(1125,116010826121366),(1126,1076479072627450006),(1127,567488191557632039),(1130,1013430327178879126),(1132,38387896282777701094899756),(1134,121504424476732),(1135,69827377725500),(1136,127558517137613),(1137,8855482114753982767310),(1138,113260906021007),(1141,122609976647877),(1142,572025878663045173),(1144,140204511707358),(1147,1121518367771648213),(1150,563009331076177940),(1153,391830761445163027),(1154,572010484829143110),(1157,31133160660864922755940356),(1158,8892253977669620867212),(1161,140754468946125),(1163,468396903785177096),(1164,15436669071),(1165,1745043),(1166,136904768659609),(1169,68727664902197),(1173,572010484829167686),(1174,1040450275608535175),(1175,16980336855),(1178,16980091054),(1179,16980353230),(1180,414377898519330841),(1187,563003286044188704),(1188,405366852517666820),(1190,132506654974148),(1191,69827377856604),(1194,1076464776895651990),(1196,139104127500494),(1197,62126433837088),(1199,633898146676441616215547707565),(1202,563003283896442905),(1203,68723637919776),(1207,508960090515308561),(1210,553977392339886100),(1212,53327991832584),(1220,563017029335531597),(1221,4132561606655657492524),(1222,4132561614353581309996),(1223,855785095948501142),(1226,999917328065257639),(1227,986405427121127564),(1228,7674638256168252833927),(1231,563000536660877337),(1232,563003285439946777),(1233,217707194990636),(1235,15503515688),(1238,68725651431484),(1242,8707709976289488437393),(1243,990910129816895621),(1245,62128917037073),(1247,972895731106103391),(1248,1139548159443697837),(1253,596753597899371894327016530065),(1254,1148557009375371469),(1255,62126433706001),(1257,563000534983155732),(1258,6789077393707863810068),(1260,120960776315013),(1263,563003285440167968),(1264,1013422079700615318),(1265,67625669918740),(1266,68010194893611054185111712),(1268,1121523864994226360),(1271,1148557009375445212),(1273,127558852591782),(1278,79167588868105),(1281,109413756452999),(1290,7969822190145161576581),(1295,4685981960860659482665),(1297,9298280511169976664088),(1298,126451958226985),(1300,1044962122310688903),(1301,572025879736934494),(1302,10134659209),(1310,1130504671607119966),(1315,999900284091367574),(1317,8117414159882596286597),(1323,1121515065209725076),(1325,69827377872958),(1327,37783101318059662709923844),(1328,131949516365865),(1336,387322213545590788),(1338,123315119582646988293447712),(1339,572010485097603104),(1340,1148557009375387838),(1341,1148540514956067020),(1347,6494033124651959435400),(1349,508960089911697440),(1350,8389361723),(1352,69825296998447),(1356,1148557009375445182),(1357,14905541230836494802976),(1358,68725651152941),(1359,468430992672219143),(1360,382828510462550021),(1362,140754603188439),(1367,8523595835),(1368,990910129817288852),(1370,572024229395554336),(1371,69827377455136),(1372,108312969494662),(1375,122604070346814),(1377,118210252128422),(1379,1148557009375469775),(1384,68725584339004),(1385,222105241526313),(1390,567488191557648428),(1391,38386863166017186210103340),(1395,17114833137),(1398,1819524076835577909),(1400,77380661366798129219485894),(1402,1824027674583752780),(1403,1783495277937418316),(1404,1004420928631717972),(1406,140202162454706),(1410,563003284902903825),(1415,8523395679932774531204),(1416,8117490733720645304465),(1419,8892267488468502978700),(1429,32988368936977),(1439,123709488251033),(1441,1153060609606516909),(1442,855785096015429767),(1452,1040455223410622617),(1456,140204444623032),(1460,10134634628),(1461,1237124),(1474,53327991848980),(1478,69822142816288),(1479,29140279730208),(1480,8301967182757513920662),(1481,9445881521099398504670),(1482,1085491219885859020),(1486,1153061708313141438),(1489,76473450434700800018735264),(1491,1121518367436087446),(1493,140203303690415),(1495,53330475032593),(1500,8302007728900203028615),(1503,1139543212446990500),(1506,972894627769155719),(1507,1130525566757953671),(1508,572025879736934462),(1509,9445881507354093682848),(1513,999894786331902102),(1515,1153061706366836926),(1519,508967238012370985),(1521,8892253978219376681096),(1522,83572547723273),(1526,120411020517526),(1527,97867676172351),(1534,140204713058524),(1535,1148557009912266936),(1536,1139547611097530552),(1546,10268876934),(1548,136905372655769),(1552,1837528577726980174),(1553,1153058409375604949),(1555,3837386660635610390535),(1558,563003285440069692),(1565,37783101318059662709833774),(1566,15101305038),(1568,1013431976379072665),(1572,131957436235919),(1581,1148557009375518910),(1582,468400752277233669),(1584,140204511453359),(1585,9335178463333262827537),(1587,9408979025752053498076),(1589,1130525566757953686),(1591,572025879535558743),(1609,9445746396616225054880),(1616,1139532215988297893),(1617,1139547611097366716),(1619,1139534415213011092),(1635,68726724927508),(1644,1139548160517742780),(1646,9445818456959444689056),(1648,631424986754742959875395158166),(1651,38386900045993434027507756),(1652,123709689569425),(1653,896317492863058052),(1655,1022438075987951764),(1656,53332622811168),(1658,1121515609998917656),(1662,9187559531922454118424),(1668,1475820599486753849348),(1676,122060287959187),(1683,1153061707440685272),(1685,4169459613798484017169),(1687,1148555359906676908),(1688,8744770122914773704864),(1690,572025878663061566),(1695,1139534415213011077),(1697,123709488275664),(1701,963883583310864535),(1702,999903582089322631),(1703,7969961814928219381896),(1707,8191327264456402321558),(1708,7932928701997742456968),(1709,68723637919792),(1711,224854221955118),(1712,53330475089945),(1716,140754603163873),(1717,10805035056),(1719,126457663250599),(1722,69827377856572),(1724,1153060609002799278),(1725,382843355748802585),(1727,53330340872217),(1729,62126568210473),(1731,68723436593188),(1732,572024229798355023),(1736,8523726907),(1737,490945691066671136),(1741,1842020078028251140),(1742,68726724976693),(1747,139102986330285),(1757,222109872152620),(1758,21104030036377521739939954747970674732),(1761,34088887328785),(1765,122408351358898278440075296),(1766,2140029502325107499012),(1767,468430992672546863),(1768,116561924366473),(1769,563017030140862524),(1770,118207567528083),(1771,391835709247488007),(1774,508963938873499696),(1778,17114833121),(1779,38387896242240906133602348),(1781,999893686014886030),(1787,4169459613796068098093),(1789,16980353120),(1791,572025877991931983),(1799,127005942448278),(1800,722988416932649641539545645060),(1801,972878685320454280),(1802,1121515065209725064),(1804,5922721114836959459402475278508036),(1805,22541666254865),(1815,7305658333200229924999),(1816,29140078370836),(1822,119860458823823),(1825,124807321944214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610774 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c097812d01f9 0x22611f838301c6 0x15f457381c90fe5 0xde12d80370112) (w 0x45c2838c6b0585 0x11ec211862d0113 0x26e01b80070c5a 0xdbc19885f90d51)) (q (w 0x9c420a85a50c3e 0x1f7a071c1bb0a0e 0xe1c32686ad0ab2 0x7243f985fb0fd2) (w 0x76c1fc40fd8afa 0x90c14b81d90402 0x26c07e81c10afa 0x96c316803708f6))) (q (q (w 0x1ab41cd40378fce 0xdc3f5409b902e 0x3f611f8d4e806f 0x143f484c70fe5) (w 0x6a403780fc825b 0x1fa428688850a86 0xd8c2b040fd800a 0x297c30c847d0b86)) (q (w 0xabc15984ad0446 0x1b8c4cf8d7b198e 0x171c07e87b10192 0x7441878ad10fde) (w 0x3f601b812d0fda 0x1f9c07e82430885 0xbec56383be81fb 0x3f435a87f3025b)))) (q (q (q (w 0x280c1bb412f806e 0x1ba462082590c52 0x182a0e8c467047e 0xacc32e81b5836a) (w 0xc3c2e380c9133e 0x8640e887b10403 0x3f435a85eb02ca 0x74601b84f3025e)) (q (w 0x88e35a823f05dd 0x80412cc69f198d 0x74411187b50192 0x3f42f5812f061e) (w 0x4b2097c037000a 0x1824071412d8d6a 0x89c0dc81890b5a 0x4bc01b80fd02ca))) (q (q (w 0x175c16380b281c7 0x17cc155838907ca 0x6e627986b5033e 0x349c29c84b91729) (w 0x13ec35a819f0be6 0x38c06f81d188ee 0x3f401b862d025e 0xdbc0c481b881c7)) (q (w 0x3f435a812d1002 0x742071c0e3006e 0x3f431680e30446 0x9dc6954037806e) (w 0x3f6362814081c7 0x129c00e86ef0025 0x2562096c41d083e 0x54c456855f0bc6))))) (q (q (q (q (w 0x141c478892f02aa 0x361a097c18d0c9a 0x54e56e8645036a 0x6d61cc898b198d) (w 0x2c140da80c502a5 0x904148871f04f2 0x65410d8d7f0692 0x1cb43f94153861e)) (q (w 0x806182830f03a3 0xe22111cae70fe5 0x6860d0850b0242 0xe64157822515b9) (w 0x90624b8388844b 0x7fe168822b03fd 0x8ae40887211009 0xf1c11d839d07e5))) (q (q (w 0x81211dc07d0146 0x269c085823f029a 0x5360e28541046e 0x193412dc9371159) (w 0x534138c1c90f7e 0x15040e28bab09aa 0x5343db4279806e 0x15ea13cc03704f2)) (q (w 0x150421c8331045e 0x269c0e289f31756 0xa464d087f2845f 0x205a155c037045e) (w 0x71411782ab0d36 0x9c213cc279006e 0x28a40288205047e 0x27cc2ba85770bba)))) (q (q (q (w 0x269c2a081c51756 0x268405b42718fd6 0x9e413887eb0236 0x1abc1164271806e) (w 0x9e60a687b0845b 0x714155c69b0fe5 0x9e601b822f04f2 0x11dc3da83170555)) (q (w 0x14400d8205047e 0x177400680091452 0x7144f985750aee 0xdc4d3862d0a82) (w 0x261388279000a 0x1e1a006c21517f9 0x260048037134e 0x187c21384d50dc9))) (q (q (w 0x100435a84f31726 0x2427480368037 0x1f40c380a2842b 0x45471740a3833a) (w 0x4561b881e300ce 0x9a438380190e39 0x6546bf84d90436 0x1441024019861e)) (q (w 0x7144f985770092 0x1f9a028c9a70a82 0x8a44af41e3842a 0x13ec192887d15e2) (w 0x1ad420081cb0ba2 0x22c118825e842b 0x7762ef81dd0676 0x84419b89551a5d)))))) (q (q (q (q (q (w 0x1aa404b899484bf 0x10da04bc2d905aa 0x222138c64d0336 0x226316827108f6) (w 0x202204bc25f012d 0x22431680a50a8a 0x9c631680fc814b 0x229c4038dcf15b9)) (q (w 0x202213cc5850e2a 0x191413c881b0e32 0x121c33181af0c22 0x9c43f984a9061e) (w 0x9e605281e30d02 0x9e440981410455 0x29631680a50d8a 0x23920a0c623012d))) (q (q (w 0xde40c5887705ca 0xcb2115c117057a 0x18a424186a9119a 0x9e622b845b0c42) (w 0x229a115c3390455 0x67c11542ab864e 0x2940f182bd89e6 0x353412a81ea8587)) (q (w 0x171408188770316 0x78c4ad818f064e 0x229c27d80051012 0x20246f287f3061e) (w 0x78c16180a5000a 0xc3c11288a6858f 0x3247188de50fe6 0x160c34082c70f6a)))) (q (q (q (w 0x29400288090d3a 0x157a052c1e30586 0x96a161c5f10b3a 0x29447881750bba) (w 0x69c58841758c9a 0x5d6283817484b7 0xb1e18586451ba5 0xb4644386290b9d)) (q (w 0x5d6316817501f9 0x23c42ee893718cd 0xb9632680a50a0e 0x18a419c81670785) (w 0x8b427986e90c42 0x1fca0b3c175014a 0x188c16842e585ca 0xc9c168cafd022e))) (q (q (w 0x13cc31681ed114e 0x5d405282e503c6 0x7b436542e582ce 0x59c2ad862d061e) (w 0x5d4172822d1046 0x1fa2052c0a503c6 0x1fbc05281e30e2a 0x3a452582be814b)) (q (w 0x59e113866c81d3 0x294274808904e1 0x78c27482bc8113 0x1512044c0a50112) (w 0x22405284e90c5a 0x160c274881a82eb 0x2240ba8809000e 0x9e2044c1e3014a))))) (q (q (q (q (w 0x2243f340a588f6 0x5d650a82e88113 0x1c1c04e8c5d1c31 0x35fc26c80a70622) (w 0x161413a8d61032a 0x29e31f88dc813b 0x93c188805f12b5 0x229c02f834a844f)) (q (w 0x93e1a9841e845b 0x316c3f942718806 0x9e60f18089144a 0xe2215eca790fe5) (w 0x40c0cd82cf01da 0x1ed432686ad05ba 0x35fa15ec2bd0fe6 0x22404d82bd0402))) (q (q (w 0x222167c5fb064e 0x74216ec5fb057a 0x7460448d7f060a 0x7444028433102d) (w 0xc9c04482cf05ba 0x6bc33d41d18bf6 0x26b420d84870c56 0xc3c25489d30196)) (q (w 0xb3e2be81c88197 0x78c04485eb0195 0x1ee2065c7eb03a2 0x384216ec58302ba) (w 0x2b7422682450e0e 0x251c18883fb075e 0x35fc0ca8aa113be 0x59a122c4a9151a)))) (q (q (q (w 0x7ac2ab804b02a2 0x141c08b8767047a 0x13a4188830915ba 0x1a0414b805f069a) (w 0x74406581e3064e 0x91420587b48097 0x2242f58681000e 0xd3c2d2415183c6)) (q (w 0x2b7411e85570c3a 0x15f40448681100e 0x54427481e30b06 0x17c1a683110612) (w 0x1fac06581d10096 0x32e08584ec8097 0x2a642ac835d14f5 0xe544c541518d5a))) (q (q (w 0x30b41f0866683a3 0x19ec21042458952 0x262a172c4a90dba 0xba63318661095a) (w 0x1ad419384fb0741 0x2892025c04b0112 0x15f404481e30036 0x358415e42ef8fd2)) (q (w 0x17a04dc0890136 0xd2c1a3809b061e 0x26e19c80070096 0x1ad42148d6b19b9) (w 0x12c19c84f30112 0x26e00387e90136 0x358416e81c90579 0x10d42be804b1022))))))) (q (q (q (q (q (q (w 0x2240f1809b0b06 0x1fac16784e8857b 0x9e604d82bd04f2 0x36044800d0fe5) (w 0xd2a13cc33904f1 0x20442fd81c900ee 0xaf62c1857d100e 0x12c0448201068d)) (q (w 0x12c13c82bd09d2 0xbba025c1e30136 0x12e025809b000a 0xb1c31581d11859) (w 0x1cc3f9409b861e 0x26c3f541d18112 0x74413582630bd6 0x26e0f1804b0112))) (q (q (w 0x22404d81510fe5 0xfec1f141518672 0x1d643bc82450686 0x12a4546871b0da6) (w 0x45c28380a483a3 0x26d2052c62d02ba 0xd242d681c7060a 0x1dc05283270662)) (q (w 0x26c0a881d10f42 0x78c139826304d6 0x12c13080890bd6 0x744111808880ef) (w 0x2014139826304d6 0x17ac0f1800700ee 0x78c512804b0112 0x9cc13181d0800f)))) (q (q (q (w 0x1a03bc4a9153a 0x78c0258077001a 0x1e3f580890bd6 0x13cc5fe828d0f51) (w 0x1ad41308431187a 0x59402581e304e6 0x143f480070112 0x9840dc400d800e)) (q (w 0x1c00680890096 0x12e00287e8801b 0x1e3f38007001a 0x35fc28982630121) (w 0x40c0d0400d832a 0x1ad419c83a080ef 0x19c036800e8123 0x26e0c38a8680cf))) (q (q (w 0x296231823f04d9 0x1dfc6708919025d 0x18b43268339022e 0x18b407e80070812) (w 0x12ec1c4412f8a0e 0x5464e6855913de 0xe24007807f07a5 0x13c22e415d86a2)) (q (w 0x6740ae404f9ade 0xa6c1e08d4282cb 0x4bc22f840904de 0xb34007412f800e) (w 0x5060a082d48373 0x5020e8c1c30745 0x8bc0974141822e 0x43a07ec62d01fa))))) (q (q (q (q (w 0x4bc07e8757065e 0xeac1c440fd800e 0x1fac0a987b0825f 0x5442f586810fe6) (w 0x546003884701fa 0x6fa0f1c46f07ed 0x78c088800f01de 0x54414b82430232)) (q (w 0x6ec18c40ef800e 0x175c35086550452 0x1ad422f840904de 0x4440e5801a8223) (w 0x6e00380fd01de 0x1dfa077c30f0c2d 0xb440f540998132 0x221c311805304be))) (q (q (w 0xce408b877f15fa 0x1024316884703da 0x1e6a07ec0070036 0x1dec0e78be5122e) (w 0xa5c0ea81670ece 0x211c00d84e9144a 0x6e28380fd000e 0xe2207ec1a717c5)) (q (w 0x35c51241118826 0xd2c0b98d5e81af 0x4663848dbb0692 0x546254892f0fe5) (w 0x1fbc00d80290fe9 0x69c0a88518834f 0x5463f78a8b0712 0xeac0d3c7490331)))) (q (q (q (w 0x29dc3f78a8b02a2 0x5463f3801b0fea 0x1fd43f7838b0051 0xf5c0d341bb8036) (w 0x1fbc53b81bb0a36 0xe2c00d87e70fea 0x8fc6ac415182a2 0x36ec548834a834f)) (q (w 0x2820ddc74915be 0x2860ce8be31c7a 0x4640c482070fd9 0x69c52380bd17a6) (w 0x4140cd84d7047e 0x1bc08cc01b0fea 0x127c25380fb15ea 0x1fd426b851d0596))) (q (q (w 0x34406640fb8036 0x46403781bf8822 0x13843d88af50702 0x28208cc01b0fea) (w 0x1e6c03881e38416 0x1fcc497811907ba 0x3ec1ea8a7702fa 0x3ee00d87f50f62)) (q (w 0x33c40dd8267171d 0x3f208ccaaf0a36 0xe243cd80710416 0x24bc08c83ab07b2) (w 0x146c28c84a90fe6 0x29dc2f587b101f6 0x93a07dc01b0fea 0x129c57b878d0e6e)))))) (q (q (q (q (q (w 0x1fd427080c90a3a 0x3f4287838c81fb 0x3f606487f509c2 0xf6449781e30f35) (w 0x146c1ea85eb0232 0x251c3f9801b0fea 0x15c00b803901fa 0x3ec06488310256)) (q (w 0x6c3f387f514ee 0xfa41c440fb82a2 0x2861058be30142 0x1c40578489034d) (w 0x3740d340fd847e 0xb5414f806f001e 0x26a0a8c23f05ee 0x54407e8061010e))) (q (q (w 0x65c3cd8071020a 0x65407d87b1031e 0x25d4346409b81f6 0x77c60a40fb8d0e) (w 0x3f611f8205034e 0x1a40378c151ba9 0x15f40cd810501fa 0x123a034c7b10136)) (q (w 0x29c420180ab025a 0x4940958039002e 0x1a40648435032a 0x14143bd40178fce) (w 0x26e00d87f480d3 0x22c28288e310e9 0x75c28b877b039a 0x184c2a6854b1942)))) (q (q (q (w 0x170450f8bdf0b3a 0x1ec43f787ed04ea 0x6c3618017049a 0x2d0a055c50d0c5a) (w 0xcd4317806102be 0x1dfc48c818b030a 0x66c49783890a0a 0x244c31287bb0216)) (q (w 0x14141af40fd8c3e 0x24bc2e083890532 0x14f448980fd0fda 0x5c055861f0c4a) (w 0x1434316801b0d86 0x1c8c53a87ee8157 0x5c055819514ee 0x1a41c440ab8136))) (q (q (w 0x1a62da85b7125e 0x26c47680ab0fe5 0x188419186788157 0x2ebc34280e281fb) (w 0x3f422e40e38962 0x24dc282836b0ef6 0x38c3cd80690dbe 0x143400d862d0d86)) (q (w 0x38e00b81170fde 0x2ac07188ed0fe5 0x24341c440ab8136 0x1dec0c1850502b6) (w 0x24d419183350116 0x22e497819d022e 0x2342b485051bd5 0x2360ce811707d2))))) (q (q (q (q (w 0xcd40f580530efd 0x28f416a82d709ae 0x20f2029c6210c46 0x38e27085110e46) (w 0x246416d862901cd 0x42c19a818b04aa 0x96c0328c1481cf 0x22c1c4807f07de)) (q (w 0x462032c92f011a 0x3f60cb851b07b2 0x46455a834f13c5 0x1fc06481950cd6) (w 0x23403283890f62 0x38c49780fd0f36 0x127c25484a10fe6 0x38e00d87f50bd6))) (q (q (w 0x1c8c28e83dd0701 0x3f626d84e1032e 0x24bc046823500c9 0x65c07e851880cb) (w 0x23b43f980650f36 0x2ac071801b0fea 0x1fc3354065802e 0x2343f9838909a6)) (q (w 0xd3c08b8bed05ca 0x10840d781b10f36 0x11ec06489390326 0x18b407180650f62) (w 0x2ac2f580170a1a 0x2ae2b3898a80cb 0x157c04b85bb0dcd 0x193416c89a7013e)))) (q (q (q (w 0xd5419183550422 0x4fa04bc6330896 0xb5416c8219053a 0x193448986e6813f) (w 0x4ba071c1e70d56 0x86433e88a30b76 0xa740ed8217126a 0xcac16a82d90c46)) (q (w 0x385207ec3270652 0x46607f819b00de 0x7bc0f3809717fd 0x143424f87f10fea) (w 0x1704014868c812f 0x129c3f8800b0fda 0x3f2096c097032a 0x1fc40f78117125e))) (q (q (w 0x129c250849f025a 0x9f43d84097812e 0x25e3f780970fe2 0x1bc07ec19b1a9d) (w 0x744a440ff81fe 0x3f200ec78f0566 0x282038c0c700e2 0x7bc60040a1833a)) (q (w 0x25e04b87f10302 0x31e27085cb0d19 0x59207ec8e10711 0x4b648d820b011a) (w 0x1e743d98cf500e1 0x1c621a8197032a 0x230a04bc0970fcd 0x25c0a288f7125e)))))))) (q (q (q (q (q (q (q (w 0x27a204bc49f0fe2 0xb140a2412f83de 0x2be20a2c49f027f 0xce40a041518952) (w 0x200c0a8800b03de 0x5063f881450952 0x1b040a8c1ef06f9 0x14340a0815b8d02)) (q (w 0x3fa0a0c0970fe2 0x3fe51187bf08d2 0x50604b81410fe5 0xf9a0afc181025d) (w 0x2384307416583de 0x1a941c4861f0b66 0x1ac419383c90a7e 0x2be41b7818912ce))) (q (q (w 0x200c35880710302 0x1fc40a084a902be 0x85c10c8de682fb 0xb5416c829d03b6) (w 0x60e3208965064e 0x27e193809f1b75 0x45c0c18af50692 0x128c255830f03de)) (q (w 0x1ecc67a81188307 0x4fc15180710306 0x1fc424f843502fa 0x59441540718952) (w 0x6f430485528233 0xd820b2c1890b5a 0x85c09581a500ae 0xa7c14e81db001e)))) (q (q (q (w 0xc9c17b82d505b2 0x263a0bec1ef032a 0x8f40b2818380c2 0x1a64182830d1146) (w 0x45c0be8349018e 0x2c40e818103de 0x129c40080c9032a 0x60409788010942)) (q (w 0x50403880ff0232 0x21da038c0970fe2 0x1a9418d8621009e 0x2c19c81170792) (w 0x4fc3f3404f8d62 0x25e24f84a90fe2 0x15042c385a90541 0x11a4173831c818f))) (q (q (w 0x1fb207fc19b020a 0x4be3f881198016 0x187c5df80330a95 0x8442c985a910a2) (w 0x4fe35b80339af2 0x5063f881450fcd 0x1fcc24f80e30fe9 0x38c2e987b081c7)) (q (w 0x1c40a087ef01fe 0x38e09787f1012e 0x4fe3f9849f027d 0x38a027c507009d) (w 0x1c404b87f1027e 0x165c0f7863c80e3 0x3c017823a812f 0x5ac1e9814700ce))))) (q (q (q (q (w 0xc8c108819d0602 0x1faa017c07d030e 0x1ae425f407180e2 0x17a4302407d88ca) (w 0xfbc03f85ab162e 0x2643bd40e3833a 0x2660ce840f09fe 0x16045158ddd0e49)) (q (w 0x506283822a827f 0x12cc6ab863111c1 0x116c31289e51ade 0x2c08b888b11aa) (w 0x13d423285330a6a 0x1c6038849f033e 0xb6421c81db0305 0x5841c941459c86))) (q (q (w 0x51e65382a70d76 0x43e69f810f0bfd 0x67c2f98ba30711 0x214432786bb09ea) (w 0x1c43f841618d76 0x1ad42f9838880e3 0x39a0b2c19f0166 0x1afc33e89350dee)) (q (w 0x218c3108629056a 0x1aec17d40e7820a 0x60c0ed82d8820b 0x207425487fa82d7) (w 0x150411b81b882fb 0x24d43c8418b838a 0x1dec282815d0462 0x674268892f005e)))) (q (q (q (w 0x1b5c05680f8805f 0x4ac41881990072 0x4b2056c0c9032a 0xdac4ac412d925e) (w 0x64e27a877a82bb 0x41626581470209 0x2d6206ac0d500dd 0x119c5dc4147847e)) (q (w 0x1fc423087e6832f 0x10d405687b08333 0x1fac03881990fde 0x2b63fa87f108ca) (w 0x1c120ccc99f102d 0x69e2e0819504ea 0x7220d7c6ab1549 0x6bc0cc41b18b2e))) (q (q (w 0xa420ccc7b70ff2 0x11843d887e7035e 0x118423280ad0332 0x1fc404b87f100e2) (w 0x1ec403881a6815b 0x2b445587ef0fda 0x1fd20ccc7f10016 0x6663f88199035e)) (q (w 0x1fcc3f780ef0f61 0x1faa056c0ad0332 0x1f43f5419985fa 0x1fca03ec7f1015a) (w 0x1f9c064807d070a 0x2b403887b10332 0xd0203ec7f101fe 0x11146e840ad860a)))))) (q (q (q (q (q (w 0x16b40de82090aa6 0x5aa07fc2110312 0x7bc07f8061022e 0x3fe0af85930016) (w 0x2e9a0afc99f0fe5 0x1e6a0b5c1170512 0x1fcc6518e1b0116 0x3fc3f389a10192)) (q (w 0x2b4651408b82d6 0x14ac0af82b70ff2 0xadc0b5808b0ff2 0x26414283ba8117) (w 0x22c3d8409989fe 0x2b614887e68117 0x1f43f880710115 0x30643f8807d009e))) (q (q (w 0xbe2027c7f100fa 0xd6c2a8884d0056 0xae33a800f0472 0x76064830f0039) (w 0x1c604285b90751 0x1f6262824b02c9 0x242042c3351721 0x269c2ed408b89f6)) (q (w 0x1be03781368123 0x269c16b843f0409 0x1ba07fc23f0396 0x8fc081819b1236) (w 0x7a4717406f81c2 0x57e19a82a4826f 0xfca0b2c4d10601 0x6941e3803506ae)))) (q (q (q (w 0xd60c382bb00f6 0x68c05480d51c25 0x1aa03dc46d047e 0x6a4018886901b2) (w 0xc6070875508da 0x2a6c36a805d12f1 0x49448180f5081a 0x1ec4439827a80bb)) (q (w 0x5ae08181748153 0xc9c0a280f10a8d 0x165c26f85c10d1a 0x51608c87eb03de) (w 0x5140f783d10fe9 0x5163f8804f0fd2 0x3ac03c803505f1 0x5160a287f2806b))) (q (q (w 0x61e3fa870f0fc5 0x46426881950a8e 0x17408f83448313 0x61c13a8581032a) (w 0x1fa426881190312 0x6540a287f1009e 0x295a02ec7eb0fe6 0x516070811f8336)) (q (w 0x17ec3f8886d0f62 0x17602e804f0fd2 0x1f9a0c3c475012d 0x13c3f485fb00ba) (w 0xab43f9405d8fde 0x17ec3f387f100ba 0xaa202ec04f0fd2 0x3ac0e1835b0046))))) (q (q (q (q (w 0x56e32d815a8047 0xd920c4c7f100ba 0x1e7c03381d116d6 0x203c187891b139e) (w 0x13c02e818903de 0x2da41b241898fe2 0xd6c24f884e8333 0x196c2cb80230386)) (q (w 0x1fc40f7891b0332 0x137c3fa805d061e 0x19c01a40238312 0x196c0ce891b0332) (w 0x127c3f881ef00ba 0x1e6c0ad87f50a32 0xc3c3f8802302e2 0x1fbc3f5819500ba))) (q (q (w 0x8c077805c8047 0x1e6a011c7ef0fd6 0x1ec418781710162 0x1fc401187eb00ba) (w 0x33f40a287ba806b 0x105c01187f1006a 0x11ac04b87f08047 0xb6a01ac7f10046)) (q (w 0xe243f281cf0266 0x25e26b84ef067e 0x1b3403086310d25 0x14ec03f80710466) (w 0x33a41c487e50c4a 0x195c043849901b6 0x67c08989cf0f46 0x36426289d9001e)))) (q (q (q (w 0x1fc4005802308d6 0x2c601a805d061e 0x36e18789cf0f35 0x44c1de80970799) (w 0xc9c06d819f098a 0x83c3fa40979792 0x2c44ec800f012e 0x11ac06c84c500ba)) (q (w 0x25e3f880350046 0x18c42a6884b0399 0x7844ec87e51926 0x11ac262842d0c4a) (w 0x6a43aa85e70472 0x1ec426280b181c2 0x17432d8035012e 0x7f204bc0230fe2))) (q (q (w 0x1c44cc86cd00c2 0x33a43f2807f0266 0x195c04384990712 0x67c08986650f4a) (w 0x3a038c30f098a 0x364262807113b2 0x1eea038c00b08d6 0x196c01a80710162)) (q (w 0x1fc401184c500ba 0x2b43f54023812e 0xd602e80230cb6 0x8c3f881b10fcd) (w 0x232a038c7eb00ba 0x14a4066833503d6 0x974081828b001e 0xbc405e87a305ce))))))) (q (q (q (q (q (q (w 0x196c0be87b9070a 0x1fc4005830f0046 0x2f243fa408780ba 0x3c29483270672) (w 0x1e6c081828b015e 0xe1405e82e702e2 0x21c3f387b10952 0xc3c01a87eb00e2)) (q (w 0x1fbc011805d0fe2 0x188c5eb85e4806b 0x35a419c85370d4e 0x1c600586b309f6) (w 0x1f9a043c04f0fd1 0x12b400e40978046 0x190434b899f094a 0x1fd40cf8070803b))) (q (q (w 0x740f7899f093e 0xd43f880970232 0x2a204bc08700ba 0x1fc401a80970a1a) (w 0x12b4252813e812f 0x201c3fb80c913a6 0xc3c2868023009e 0x25c13a803500ba)) (q (w 0x1f9a054c7f10016 0x8c05487ed003a 0x763f8800b00ba 0x13ec29280a70a6d) (w 0x24c3ce8ce9033e 0x29e40186650d66 0x24c0d58ce91795 0x386c3fa879b0d66)))) (q (q (q (w 0x29c4cf80c9093e 0xd41878023003a 0x763f8809700ba 0xb9c0d4852902d5) (w 0x2f2419388730f62 0xd402e850d025e 0x5d2011c01d0fe2 0x40c17380d10556)) (q (w 0x1f0423881a9023e 0x187c1e280fc814f 0x14945ce86350a6e 0x24c359807109f6) (w 0x149419c863f11ba 0x30f41558bd680e3 0x13ec03888650a72 0xc3c05386b3033e))) (q (q (w 0xd43f8801d0046 0x763f7805d012e 0x1b403c89970141 0xd635e8c228047) (w 0xe243f28cef113d 0x1ac407683390792 0x57c09a818280bb 0x1b6033820b0412)) (q (w 0x1fca038c1510fe1 0x1fc400e80710d6e 0x188c00881fa8127 0x25e04f82d50daa) (w 0x31405f890b0881 0x1a4425583a7170a 0x3d404b409f89be 0x7bc04f80f101e6))))) (q (q (q (q (w 0x259419387f10232 0x13c0c380870126 0x7403886bd0236 0x1c435e87eb0fe2) (w 0x8a049c01d0fe2 0x246c0368b6b01d6 0x63c08d8095030e 0x24c027818103de)) (q (w 0x1fc403886bd0d62 0x1c435887f5003a 0xca011c01d0fe2 0x8c00e86b709a2) (w 0x5ec3b740338fe2 0xe042e58c6e80db 0xe9c3ed84ab1b36 0x6543f9809f0d22))) (q (q (w 0x4bc011803309be 0xd43f54033810e 0x7401980358b26 0x564019c7e70fe2) (w 0x1c604384df032a 0xfc42c980e30481 0x1fac3cd86bd0296 0x1a0400e87f10016)) (q (w 0x274c24f8e1b00e2 0x17ec01180c9061e 0x272a005c0870066 0x2c3fa403387de) (w 0x22dc05e805c8017 0x1fc400583390792 0xcc4fe405d803a 0xe2445b805d12f2)))) (q (q (q (w 0x8c19c80ed0792 0x743f8800b0d62 0xd400e40238fce 0x8e3f380230fe2) (w 0x268400e808b0fd5 0x2c01180870bf6 0x8e2c9891c8017 0x8c005c00b0f61)) (q (w 0x8e3f3801d0fe2 0x17ec254830f0d8d 0x8e011804f0fd2 0x1fc401182e716c1) (w 0x8e005801d0fd6 0x743f8863b0015 0x8746fb400b8046 0x8e48d802e803b))) (q (q (w 0xa82017c4931039 0x15040e283b702ba 0x329c49686748067 0x13e3668674806b) (w 0x1767078da705ad 0x1c64208dcd0565 0x10e2b080430ac5 0x8946ad82690bda)) (q (w 0x21e15785a10c32 0x13ec19c8825004d 0xd2013c1ab098a 0x15b422e403588be) (w 0x270402e82a10c42 0x13d426580690646 0x2da202ec1930a82 0xbe45e9807980f2)))))) (q (q (q (q (q (w 0x7740338ce90146 0x1e02049c4fb033e 0x367410683970eda 0x36ec1cb876c812b) (w 0x2d446f82511aea 0x27546c14097861e 0x207c00d8806813f 0xe240b688768143)) (q (w 0x45c49783230982 0x6c40640a78422 0xcbc5b540a99056 0x72c4d382190bb6) (w 0x1db440887f91b76 0x237c1cb80b5043e 0x2b63208923061e 0x9fa03ec4fb00f9))) (q (q (w 0xcac6b040af80ce 0xc4c12c40b182e6 0x23404c8110818b 0x187c11b800e811b) (w 0x246c05384c101d6 0x45c04885b10422 0x3c19a8b448133 0x246c26882cd115a)) (q (w 0x1fb2053c11700a6 0xe409540db88aa 0xf7c1e740e3824a 0x18a075c27712de) (w 0x18e092812b01c6 0x1e6a06dc5bf01b5 0x8e3f987e70046 0x169c01481430bdd)))) (q (q (q (w 0x17ba014cd910e3a 0x36c01483db1b26 0xd43f54029832a 0x1fa4076c7e7006b) (w 0x16c15840f38a46 0x1b8407ec06301f2 0x38c09581250dae 0xebc24d41118e02)) (q (w 0x3cc24284e706f6 0x1dc406d811101f6 0x1a6438e871b1346 0x3ca06dc0290fda) (w 0xa43f680db0192 0x1e7c0ee83008053 0x18a06dcc6309a2 0x1b5c3708add1376))) (q (q (w 0x18e34c81950e36 0x3cc20b80090fe9 0xa405080630013 0x36c40240638016) (w 0x22400d864d0666 0x18c06dc0bd0fea 0x17ac01480a10152 0x358410940298016)) (q (w 0xcac2fa8ddd0aba 0x9a43c285c90da2 0x22400d860680c7 0x1674378867d0d86) (w 0x17c44d3887705b6 0xc9c124830501e2 0x6546b08d7f024a 0x2c2f5862d0a1a))))) (q (q (q (q (w 0x2c054800904d2 0x18c05080a901b6 0x262f5800b0052 0x5c4d380b90131) (w 0x1fa40e5800b0fe6 0x582014c7ef0fda 0x1fbc3f987eb1bf6 0x2600480290fd2)) (q (w 0x62a014c09b0015 0x1fcc00b84d11236 0x4a031c7ed0016 0xa3c380800f0022) (w 0x193c18189a3029e 0x1b8c019823d09d6 0x3b411b81d30192 0x15f42f58541134e))) (q (q (w 0x2c3f58dfb0036 0xce08287ee8023 0x18c3f987eb0022 0x263f480090fda) (w 0x10d4008c0b7005d 0x3a004c00b0012 0xa7c00b84cd05c6 0x141416d87eb0712)) (q (w 0x45c0308193125e 0x2cac3cd81150ef6 0x269c0058219061a 0x443f980090fda) (w 0x1943f340098016 0x3c1b88136805f 0x67470783230c06 0x4ac07880571236)))) (q (q (q (w 0x1e6c2688195024a 0xfc0f840639c36 0x1e6c09482f104e6 0x2fc0b2813113fa) (w 0x383c1088063017a 0xd601a8195022e 0xfe00580c714c1 0x386c3cd811700b9)) (q (w 0xfc03287eb0192 0x18b40f680350fce 0x1fd43f6800b0012 0x263f9800b0036) (w 0x137c0ca82f5050d 0x2c0048010806b 0x46017800a8013 0x15fc36180eb0045))) (q (q (w 0x654286862d0bd6 0x105c00580090036 0x1b5c38080fc8047 0x38c38d89a30dc2) (w 0x1a6438481250256 0xdb4007402f832a 0x10243f289b711d6 0x334497803f9562)) (q (w 0x2f402ec40909a2 0xbe21a80b1005e 0x80c14985fd0849 0x3c02d81df14e2) (w 0x246c2d482cd0f36 0x10d43f784d1025a 0x4ac01c80570afa 0x2f401f4039824a))))))))) (q (q (q (q (q (q (q (w 0x1344497891b0072 0x240118195005e 0x6c3fa800b002e 0x185400540238016) (w 0x1fa42fd87e6805f 0x8e011802f0073 0x29a017c0070df5 0x7b42c180110aaa)) (q (w 0x2c01180090c5a 0xfc01a87e8807f 0x924161403f8046 0xc14186830715ba) (w 0x202413a895b0696 0x7c268880f17fa 0x14343168029005e 0xfc0058583032a))) (q (q (w 0xd9a011c0090046 0x186402182470b96 0xc00080f9002a 0x1c2c38d87450dae) (w 0x1592000c6990e26 0xe01e8a9f0076 0x4c30c82930daa 0x1c6c36986fd0002)) (q (w 0x342409340018d32 0xa4c0d9800314e2 0x64415782b30c32 0x60008709061a) (w 0x329c3f34003886a 0x8c00180bd0fd6 0x1d043b440038012 0x15841d9874f09ce)))) (q (q (q (w 0x1a2434686110c8e 0x2009c5cd0656 0x10d400980030192 0x1fa2001c0090046) (w 0xa6005801585e6 0x1406480130001 0x2c00186c90052 0x1faa000c0090046)) (q (w 0x42bf80230066 0xe2000c0090016 0x2c00087e9003e 0x1fac08787e68003) (w 0xc8c029867c8007 0x1e6c0c9811700d2 0x32470d87eb1bf6 0x54001c5550006))) (q (q (w 0xc364804b0016 0x8c316800103da 0x52000c00b0012 0x1fd2001c00b0136) (w 0x40018417000e 0x87c000c7f30016 0x2604d87e88007 0xe00180138016)) (q (w 0x54a00ac0071005 0x12ac2d140198032 0x13741d6851a8047 0xc10f80188053) (w 0x3d41b440038002 0x138c20280810876 0x171c038401986fe 0x1d7400c84af0192))))) (q (q (q (q (w 0x2bb42b7859f0e8a 0x19040bd88df1aea 0x58c027402f861e 0x9c0338ce90126) (w 0x92c0cf891b098a 0x196c3f687f50f36 0x1400a830f139e 0x9e01787eb0016)) (q (w 0xbe005857f071d 0xc3c6638699010d 0xeea019c00b0afe 0x33a405180bb00f2) (w 0x92c48d84c500ce 0x196c3fa879b09f6 0x5401987eb017a 0x273c0138721005e))) (q (q (w 0x2da2013c30f0016 0x86405780910386 0x246c1418dbb0f36 0x1f9c0e580b50eda) (w 0xe5c01387ed0fde 0x1418788df1aea 0x6425740338016 0x31438e87470eca)) (q (w 0x5ec00280330d32 0xc3c46f8d75072e 0x32405640198016 0x186c6ff88d88067) (w 0xcc06282af19ce 0x190440980b50652 0x237c6ba839702f6 0x660138019061e)))) (q (q (q (w 0x1fb43fa82150fdd 0xc01380190fd6 0x86c6dd40198002 0x138c0408837023a) (w 0xe5c0bf856b0eda 0x1418788df1aea 0x3144c540338016 0x35d41cb83ed0d32)) (q (w 0x1faa01dc30f11be 0xce013803b0066 0x543fa807d0fdd 0xcc3f5800b000a) (w 0x400180270032 0x1fa432487e68033 0x1fac00c80c9017a 0x5ec03840278006))) (q (q (w 0xce18785c7018a 0xcc3f482fd0fcd 0x1fac00080270032 0x2c00c80090006) (w 0x6617e87e88007 0x21c42c282750f2d 0x31434c817b036a 0x2c0648385095a)) (q (w 0xc00c87e7061e 0x87c3f540198002 0x1b200cc0010032 0x15bc6eb8027861e) (w 0x31401340338c82 0x37fc2b540279bae 0x2ac08e861b0102 0x48c04b403b876a)))))) (q (q (q (q (q (w 0x1614187802f12b6 0x1db401d402f8016 0x248c0bd8095072e 0x9c320830f11be) (w 0x6400580050a1a 0xba013c0010006 0x6401380330a1a 0x1faa013c0010006)) (q (w 0xc00c8027006a 0xe22009c0130033 0x7d426280b31396 0x19943cd83f10356) (w 0x43fa87ef061e 0x4c00280150006 0x3082013c00b0032 0x3c436c8857074a))) (q (q (w 0x27c203861b0526 0x375c47e89d3055e 0x9d4187800b0b0a 0x44c313802a805f) (w 0x7dc0e7888705a6 0xc9c48d802f0246 0x9d44ad8d8303da 0x17ac32d862d061e)) (q (w 0x67c0028015098a 0x9c2c280190fea 0x4001800b0026 0x1fac187800c8033) (w 0x4c00c80030002 0x3407787ea801b 0x1ec400080030032 0xe6a580fe8003)))) (q (q (q (w 0xedc0a683cb1012 0x402006c00108aa 0x2009c001047e 0x343f64019828e) (w 0x17846a58636801b 0x269c22a83b703a6 0x7140008027847e 0x17ac40386810a82)) (q (w 0x8fc028400d801a 0x201c006880f0057 0x1fac3f680190002 0x15040e28026801b) (w 0x35409e40198056 0x2013c0010276 0x6422a83cb0006 0x10d4001c001076e))) (q (q (w 0x1ec34e4019801a 0x6400087eb086a 0x2006c00b001a 0x1d4c41c401980de) (w 0xae49584df020e 0x3400c80170005 0x1fd2001c00b0aaa 0x2c0018019006e)) (q (w 0x6401587e6801b 0x143f3400d801a 0x64005800d0fd6 0x5e4423400d8fd2) (w 0x5c2318027014a 0x42c11f800b0006 0x4a001c00d0002 0xc000819b110a))))) (q (q (q (q (w 0x2f12001c00d086a 0x40858321008a 0x3945f6842e801b 0x102422c800d125a) (w 0x1fac00880010216 0x42318010801b 0x40068885001a 0x132c3f9400d886a)) (q (w 0x6a4182830f0042 0xfac35f40118002 0x279429a85330712 0x119c005801b0c5a) (w 0x4e27a80010e52 0x27843d483271b85 0x4c24f84c911be 0x42c46a81a90006))) (q (q (w 0x5e000872908ce 0x12fc010867301cd 0x4400b84cb02c2 0x12468c800f00d6) (w 0x2c316872909ea 0x119c08581390276 0x5e000800d0352 0x440e78bef068d)) (q (w 0x1ac3d5827303ee 0x12468c8629001e 0x5c39484f5167e 0xc085813900ae) (w 0x6a4233800b0036 0x4a008c001001a 0x1324698815719b2 0x1345e38389030a)))) (q (q (q (w 0x42439484f511aa 0x34406e800f032e 0x3423381a90022 0x6fc55c400d8002) (w 0x7243f98711129a 0x150411b8a610002 0xc3f38a250afa 0x3dc4a640118016)) (q (w 0x443f584f5161e 0x1c9c5f6838901ae 0xc0068a61144a 0x4e000810b0016) (w 0x724008802d0fe5 0x1f9c5308a250e4e 0x40098463110a 0xc006857d086a))) (q (q (w 0x22ec011400d8016 0x215c4828dff0082 0x5dc055861b0526 0x35d428a83290946) (w 0x34d463784df11be 0x408d82b90c82 0x1fa2008c30f0006 0x1a541c44013801a)) (q (w 0x33bc4264017897a 0xfbc2d580248033 0x6e19c8077099e 0x2c009801f0fe5) (w 0xc3c178879a8043 0x8e00187eb0042 0x443f7801b0fe9 0x1fac01080010026))))))) (q (q (q (q (q (q (w 0x6417c401b8046 0x68445b87e500fe 0x1fd429f81030242 0x8c008800101c2) (w 0x7c31685eb0d8a 0x256c0c788a7064e 0x2c00987eb0036 0x46010830f0006)) (q (w 0xc9c1a382730f35 0x18a418f804705b6 0x10b4434800f0062 0x1d5426280d906b6) (w 0x84187800301c2 0x6000801108da 0x4005843d0025 0x262433787ea8023))) (q (q (w 0xffc002816f0c82 0xe43f487e70fea 0xc00885830b0a 0x340058001000e) (w 0x45c274808c8003 0x75402e40038002 0x1fca005c7f30002 0x2e3f8800b0c2a)) (q (w 0x2c00082e10581 0x37c3da400b8fe6 0xd643f4400d8002 0x2632008c0010fd6) (w 0x16f43d840138722 0x30a00cc0010382 0x6e00687b10002 0xc1424f87770d8d)))) (q (q (q (w 0xa0416f80cf038e 0x2c2de850110d2 0x36ea00fc001052e 0x20c1a487f51b96) (w 0x1ddc18285130052 0x1fb451281c700be 0x1404434828105be 0x2c14b84e90b7a)) (q (w 0x1fac00c87b10002 0x21fc00f40198036 0x643d8850d082e 0x90c0ea83828033) (w 0xbfc3cd401b8002 0x4432080031b12 0x2c3f487ed0012 0xe00081d509d2))) (q (q (w 0x170451582271b79 0x19043f680111792 0x2400084e90016 0xe00d80030fde) (w 0x466378ab70c85 0x147432f83911315 0x18fc42d849f151a 0x1fd42ab823d18c2)) (q (w 0xdd40f083890022 0x46c2f587ed08f2 0xa5c0b3843509d2 0x2c02f851303aa) (w 0x143400c801b0006 0x2743f740118002 0x6c001800b0022 0x152008c0010032))))) (q (q (q (q (w 0x23c1b9801700ea 0x52410b808503ca 0x67c26281d502d2 0x35d200bc0010226) (w 0x3a00fc8df0762 0x7c18280e9002e 0x2e3455b891b033e 0x59c21a84e90236)) (q (w 0x17c28981d5052e 0x5e00084c50016 0x1fac00b808b0fe9 0xe3c3f740178bd6) (w 0x233c0f9401f8fda 0xc1418482bf035a 0x1fbc13a895b045a 0x144c0088017003e))) (q (q (w 0x6c14b84e900be 0x75400580030032 0x13a400d8a250002 0xfda001c7f10002) (w 0x15e40ea891b16d2 0x400182e1052e 0x147426d80128007 0xa5a005cab50a32)) (q (w 0x40db40118002 0x5e00081c68027 0xe7a00cc00107e9 0x41fc401b8002) (w 0x860008252803f 0x111a011c0010629 0x422440258002 0xa60008452804f)))) (q (q (q (w 0xa52015c0010a01 0x4274402d8002 0xc600082de805f 0x702019c00105c1) (w 0x402f40358002 0xe60008242806f 0x76201dc001096d 0x41c1403d8002)) (q (w 0x10600080d2807f 0xee2000c0010195 0x20dc52d83090622 0x26fc41f404384ca) (w 0x543ff404587fa 0x202c003880e802b 0xb4c51681fe808f 0xd400881db0042))) (q (q (w 0x7c01c803f007a 0x5c0c1401f807a 0x5e01d89350032 0x1c0a00cc0030fcd) (w 0x36444418a1f003a 0x9d401b895b171a 0x762e0801f0b02 0x45c3d88031002d)) (q (w 0x129c13840178fe6 0x1cec06082c90daa 0x1c0402c802c8043 0x9ac56989a30042) (w 0x36ea016c019003e 0x7cc02c82210042 0x73c016834d03ee 0x4419383291586)))))) (q (q (q (q (q (w 0xdc00c8aa1171a 0x1be2010c01f0b06 0x127c28e851909c2 0x1142c883050cfa) (w 0x6401b8a770692 0x11ec3f780210b52 0x5c08b811b0006 0x8a00bc7eb0fe6)) (q (w 0x5c3f640218652 0x2400bc7f1005e 0x1cc4144009886a 0x5c0048821104e) (w 0x1fbc01487f28013 0x88401040098012 0xc9c56181cf03e6 0x16141a68b8d0696))) (q (q (w 0x7c13a80370022 0x26c00bc0090fe2 0x6340aa88ac8043 0x5044788c4904ae) (w 0x45c19c87670a0e 0x17ac00f802f0022 0x5c414864d0012 0x253a004c021104e)) (q (w 0x2e32084a90016 0xb2420184ad049d 0x251a00bc0c10daa 0x1c6c3f583fb15ea) (w 0xdc2898ab7171a 0x3102010c01f0032 0x44015803119d6 0x40208327157e)))) (q (q (q (w 0x601087b10062 0x309c0fc833d0085 0x4c39b871b002e 0xba455089a30e02) (w 0x2e3455b85130c82 0x7c01b80190002 0x8600f802f144a 0x9d42c281f9002d)) (q (w 0x1c0439b80130042 0x2e3455089a30e36 0xdc0008513156e 0x2404d801f0032) (w 0x9403040018fe2 0xcc08b80098036 0x4e3f480018002 0x1faa004c0330011))) (q (q (w 0x7c01b85130016 0x2e00980190bf6 0x4c00580050fe1 0x1c3f840058032) (w 0x1600180050fea 0x44c0868027001d 0x1e01980110012 0x2a841754005800a)) (q (w 0x1e5c39d859f1876 0xc241958dbb05da 0xd2c2e0801d044e 0x202c0238581069a) (w 0xc00687f7100e 0x9d40008037005e 0x72000c01f000a 0x7c0028581071e))))) (w 0xc3fd87ff002a 0x1fc2001c001005e 0xc00f80050e2a 0x70002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h36 h44 h58 h59 h64 h78 h79 h91 h96 h100 h114 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4122,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1037,(R u57 Z2070 57),Z2895⟩,⟨(R u78 Z290 78),Z1220,(R u37 Z2281 37),Z3211⟩,⟨(R u79 Z543 79),(R u85 Z1493 85),(R u79 Z2424 79),Z3491⟩,⟨(R u79 Z765 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2654,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4162,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨Z404,(R u121 Z1280 121),Z2330,(R Z3258 u123 123)⟩,⟨Z570,(R u78 Z1545 78),Z2467,Z3557⟩,⟨(R u79 Z808 79),(R u101 Z1937 101),Z2768,Z3909⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z463,(R Z1340 u122 122),Z2366,(R Z3314 u96 96)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u32 Z1614 32),(R u121 (R u114 Z2516 114) 121),Z3645⟩,⟨(R u114 Z924 114),(R u101 Z1985 101),Z2811,Z3939⟩⟩,⟨⟨(R Z163 u36 36),Z1182,Z2252,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z498 78),(R u91 Z1424 91),Z2390,Z3357⟩,⟨(R u78 Z709 78),Z1782,(R (R Z2615 u59 59) u179 179),Z3746⟩,⟨(R u91 Z971 91),(R Z2033 u36 36),Z2851,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4129,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1041,(R u121 Z2093 121),Z2908⟩,⟨Z333,(R Z1230 u96 96),(R Z2299 u173 173),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z547,(R u32 Z1504 32),(R u79 Z2428 79),Z3498⟩,⟨(R u79 Z774 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u114 Z2675 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4166,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),Z2158,(R u121 Z2944 121)⟩,⟨(R u1 Z417 1),Z1296,Z2341,(R Z3263 u123 123)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1557 32),Z2473,Z3606⟩,⟨(R u78 Z816 78),Z1957,(R u114 Z2790 114),Z3916⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1144 21),Z2201,(R u57 Z3118 57)⟩,⟨Z475,(R u91 Z1373 91),(R u78 Z2370 78),Z3318⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u114 Z2586 114),Z3661⟩,⟨(R u114 Z928 114),(R u101 Z1995 101),Z2815,Z4024⟩⟩,⟨⟨Z175,(R u32 Z1191 32),Z2259,Z3186⟩,⟨(R u78 Z502 78),Z1440,(R Z2406 u15 15),Z3418⟩,⟨(R u78 Z720 78),(R (R Z1788 u33 33) u36 36),Z2626,Z3753⟩,⟨(R u91 Z982 91),Z2047,(R Z2858 u117 117),(R (R Z4104 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R u85 Z1060 85),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨(R u79 Z344 79),(R u57 Z1242 57),(R u101 Z2311 101),Z3240⟩,⟨(R u91 Z554 91),(R u32 Z1515 32),Z2439,Z3506⟩,⟨(R u32 Z794 32),(R u37 Z1908 37),Z2682,Z3868⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1108 85),(R Z2168 u122 122),Z3096⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3295⟩,⟨Z601,(R u91 Z1592 91),Z2482,Z3613⟩,⟨Z897,(R u37 Z1961 37),Z2794,(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1159 85),Z2211,(R u121 Z3138 121)⟩,⟨(R u78 Z486 78),(R u91 Z1384 91),(R u78 Z2374 78),Z3322⟩,⟨(R u78 Z698 78),(R (R (R Z1733 u33 33) u36 36) u50 50),(R (R u114 Z2592 114) u122 122),Z3668⟩,⟨Z943,(R u101 Z2000 101),Z2837,Z4032⟩⟩,⟨⟨Z184,(R u32 Z1197 32),Z2268,Z3198⟩,⟨Z512,(R u21 Z1455 21),Z2413,Z3428⟩,⟨(R u79 Z753 79),Z1811,Z2639,Z3757⟩,⟨(R (R Z1010 u28 28) u148 148),Z2057,(R (R Z2881 u64 64) u184 184),(R (R Z4111 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4140,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,Z2135,(R u57 Z2927 57)⟩,⟨Z400,(R u121 Z1268 121),(R u101 Z2320 101),Z3247⟩,⟨(R u91 Z558 91),Z1533,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3522⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1932 101),Z2691,Z3901⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1112 85),Z2188,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u65 Z450 65),(R Z1336 u122 122),(R u78 Z2359 78),Z3302⟩,⟨Z613,(R u91 (R u79 Z1598 79) 91),Z2486,Z3637⟩,⟨Z920,(R u37 Z1972 37),(R u114 Z2798 114),Z3933⟩⟩,⟨⟨Z149,(R u85 Z1169 85),(R Z2220 u123 123),(R Z3155 u117 117)⟩,⟨(R u78 Z492 78),(R (R u91 Z1392 91) u123 123),Z2383,Z3327⟩,⟨(R u78 Z704 78),(R u114 Z1757 114),Z2606,Z3694⟩,⟨(R (R Z962 u17 17) u27 27),Z2020,Z2841,Z4040⟩⟩,⟨⟨(R u78 Z284 78),Z1205,(R Z2274 u100 100),(R Z3206 u122 122)⟩,⟨(R (R Z538 u15 15) u27 27),(R u85 Z1481 85),(R u79 Z2417 79),Z3473⟩,⟨(R u79 Z760 79),(R (R Z1815 u97 97) u100 100),(R Z2645 u123 123),Z3810⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2062 u100 100),Z2887,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4123,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R u57 Z2074 57),Z2902⟩,⟨(R u78 Z291 78),Z1221,(R u37 Z2284 37),Z3227⟩,⟨(R u91 (R u79 Z544 79) 91),Z1496,Z2425,Z3493⟩,⟨(R u79 Z771 79),(R u101 Z1889 101),Z2656,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4163,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),Z2145,(R u121 Z2941 121)⟩,⟨Z405,Z1288,Z2332,(R Z3259 u123 123)⟩,⟨Z576,(R u78 Z1546 78),Z2469,Z3559⟩,⟨(R u79 Z810 79),(R u101 Z1938 101),Z2769,Z3911⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1133 21),Z2197,(R u57 Z3111 57)⟩,⟨Z469,(R u91 Z1368 91),Z2367,(R Z3315 u96 96)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1620 32),(R u114 Z2579 114),Z3647⟩,⟨(R u114 Z925 114),(R u101 Z1986 101),Z2812,Z4017⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1187 32),Z2253,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z499,(R u91 Z1428 91),Z2394,Z3359⟩,⟨(R u78 Z714 78),Z1784,(R (R Z2616 u59 59) u179 179),Z3747⟩,⟨Z972,(R Z2034 u36 36),Z2852,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),(R u121 Z2096 121),Z2909⟩,⟨(R u79 Z334 79),(R Z1233 u96 96),(R u101 Z2304 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z548 91),Z1507,Z2429,Z3500⟩,⟨(R u79 Z775 79),Z1905,(R u114 Z2677 114),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4167,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R Z2164 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u1 Z420 1),Z1305,Z2343,Z3291⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1562 32),Z2474,Z3608⟩,⟨(R u78 Z818 78),Z1958,(R u114 Z2791 114),Z3917⟩⟩,⟨⟨(R u65 Z126 65),(R Z1154 u151 151),Z2203,(R Z3129 u53 53)⟩,⟨Z479,(R u91 Z1375 91),(R u78 Z2371 78),Z3319⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R u114 Z2588 114) u122 122),Z3663⟩,⟨(R u114 Z929 114),(R u101 Z1996 101),Z2823,Z4025⟩⟩,⟨⟨Z178,(R u32 Z1193 32),Z2261,Z3187⟩,⟨(R u78 Z503 78),(R Z1446 u96 96),Z2409,Z3420⟩,⟨(R u78 Z721 78),Z1808,Z2627,Z3754⟩,⟨(R Z985 u81 81),Z2051,Z2859,(R (R Z4105 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4137,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨(R u79 Z346 79),(R u57 Z1245 57),(R u101 Z2313 101),Z3241⟩,⟨(R u91 (R u79 Z555 79) 91),Z1518,Z2444,Z3517⟩,⟨Z795,(R u37 Z1910 37),(R u114 Z2684 114),Z3870⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),(R Z2169 u122 122),Z3097⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2354 u14 14),Z3296⟩,⟨Z607,(R u79 Z1595 79),Z2483,Z3632⟩,⟨Z900,(R u37 Z1969 37),Z2795,Z3929⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1166 85),Z2214,(R u121 Z3143 121)⟩,⟨Z488,(R (R u91 Z1389 91) u123 123),(R u78 Z2375 78),Z3323⟩,⟨(R u78 Z700 78),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R u114 Z2593 114) u122 122),Z3670⟩,⟨Z946,Z2009,Z2838,Z4033⟩⟩,⟨⟨(R Z191 u100 100),(R u32 Z1199 32),(R Z2270 u100 100),Z3199⟩,⟨Z516,(R u21 Z1458 21),Z2414,Z3430⟩,⟨(R u79 Z755 79),(R (R Z1812 u97 97) u100 100),(R Z2641 u123 123),Z3765⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2058 u100 100),(R (R Z2883 u64 64) u184 184),(R (R Z4112 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4150,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z401,(R u121 Z1271 121),(R u101 Z2322 101),Z3251⟩,⟨Z565,(R u78 Z1536 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1933 101),(R Z2698 u100 100),(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z91 1),Z1128,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3101 u122 122) u123 123)⟩,⟨Z455,(R Z1337 u122 122),Z2361,Z3304⟩,⟨Z614,(R u79 Z1599 79),Z2487,Z3639⟩,⟨Z921,(R u37 Z1973 37),Z2799,Z3936⟩⟩,⟨⟨Z152,(R u85 Z1170 85),(R Z2221 u123 123),Z3158⟩,⟨Z495,(R (R u91 Z1393 91) u123 123),Z2385,Z3328⟩,⟨(R u78 Z705 78),(R u114 Z1758 114),Z2607,Z3742⟩,⟨(R u91 Z967 91),Z2025,Z2842,Z4041⟩⟩,⟨⟨Z285,Z1214,(R Z2275 u100 100),(R Z3207 u122 122)⟩,⟨(R u79 Z539 79),(R u85 Z1482 85),(R u79 Z2418 79),Z3475⟩,⟨(R u79 Z761 79),(R u37 Z1873 37),(R Z2646 u123 123),Z3811⟩,⟨Z1017,(R Z2063 u100 100),Z2888,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4124,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,(R u57 Z2076 57),Z2906⟩,⟨(R u78 Z293 78),Z1224,(R u37 Z2287 37),Z3231⟩,⟨(R u79 Z545 79),Z1500,(R u79 Z2426 79),Z3495⟩,⟨(R u79 Z772 79),(R u101 Z1891 101),Z2665,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1084 21),Z2152,(R u121 Z2942 121)⟩,⟨(R u1 Z408 1),Z1293,Z2335,(R Z3260 u123 123)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1548 u96 96),Z2471,Z3560⟩,⟨(R u79 Z812 79),(R u101 Z1939 101),(R (R Z2776 u50 50) u53 53),Z3914⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1140 21),Z2198,(R u57 Z3112 57)⟩,⟨Z473,(R u91 Z1369 91),(R u78 Z2368 78),(R Z3316 u96 96)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u114 Z2580 114),Z3649⟩,⟨Z926,(R u101 Z1987 101),Z2813,(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨Z172,Z1189,Z2255,(R (R Z3183 u58 58) u190 190)⟩,⟨Z500,(R u91 Z1429 91),Z2399,Z3412⟩,⟨(R u78 Z718 78),Z1785,(R (R Z2618 u59 59) u179 179),Z3749⟩,⟨(R u91 Z979 91),Z2045,(R Z2855 u117 117),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u121 Z2100 121),Z2910⟩,⟨(R u79 Z335 79),(R Z1234 u96 96),(R u101 Z2307 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u32 Z1511 32),Z2435,Z3501⟩,⟨(R u79 Z776 79),(R u37 Z1906 37),Z2678,Z3854⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1106 85),(R Z2166 u122 122),Z3052⟩,⟨(R u1 Z421 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2346,Z3292⟩,⟨Z592,(R (R Z1579 u15 15) u27 27),Z2478,Z3610⟩,⟨Z883,(R u37 Z1959 37),(R u114 Z2792 114),Z3922⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1156 85),Z2205,(R u121 Z3132 121)⟩,⟨(R Z480 u14 14),(R u91 Z1378 91),Z2372,Z3320⟩,⟨(R u78 Z650 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R u114 Z2589 114) u122 122),Z3665⟩,⟨(R Z930 u81 81),(R u101 Z1997 101),Z2824,Z4030⟩⟩,⟨⟨Z179,Z1195,Z2262,Z3192⟩,⟨(R u78 Z504 78),(R u21 Z1449 21),Z2411,Z3424⟩,⟨(R u78 Z722 78),Z1809,Z2630,Z3755⟩,⟨Z989,Z2052,Z2863,(R (R Z4107 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4138,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R Z2112 u97 97),(R u57 Z2925 57)⟩,⟨(R Z349 u69 69),(R (R Z1256 u17 17) u27 27),(R u101 Z2316 101),Z3245⟩,⟨(R u79 Z556 79),(R Z1525 u14 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3519⟩,⟨(R u32 Z796 32),(R u37 Z1911 37),(R u114 Z2686 114),Z3895⟩⟩,⟨⟨Z87,(R u85 Z1110 85),Z2170,Z3098⟩,⟨(R u65 Z441 65),Z1325,Z2356,Z3298⟩,⟨Z610,(R u91 (R u79 Z1596 79) 91),Z2484,Z3633⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1970 37),(R u114 Z2796 114),Z3930⟩⟩,⟨⟨Z139,(R u85 Z1167 85),(R Z2217 u123 123),(R u121 Z3144 121)⟩,⟨Z489,(R (R u91 Z1390 91) u123 123),Z2376,Z3325⟩,⟨(R u78 Z701 78),(R u114 Z1755 114),Z2594,Z3689⟩,⟨(R (R Z957 u17 17) u27 27),Z2011,Z2839,(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R Z192 u100 100),(R u32 Z1200 32),(R Z2271 u100 100),Z3204⟩,⟨Z521,(R Z1470 u157 157),(R u79 Z2415 79),Z3441⟩,⟨(R u79 Z757 79),(R (R Z1813 u97 97) u100 100),(R Z2642 u123 123),Z3769⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2059 u100 100),(R (R Z2884 u64 64) u184 184),(R (R Z4113 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z402,(R u121 (R u91 Z1274 91) 121),Z2325,Z3252⟩,⟨Z566,(R u78 Z1543 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1934 101),Z2753,Z3907⟩⟩,⟨⟨(R u1 Z92 1),Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3102 u122 122) u123 123)⟩,⟨Z459,(R Z1338 u122 122),(R u78 Z2362 78),Z3307⟩,⟨Z616,(R u32 Z1608 32),Z2488,Z3641⟩,⟨(R u114 Z922 114),(R u37 Z1974 37),(R Z2803 u117 117),Z3937⟩⟩,⟨⟨Z155,(R u85 Z1171 85),(R Z2222 u123 123),Z3168⟩,⟨(R u78 Z496 78),(R u91 Z1422 91),Z2387,Z3351⟩,⟨(R u78 Z706 78),(R (R Z1760 u97 97) u100 100),Z2610,Z3743⟩,⟨Z969,Z2026,Z2849,Z4043⟩⟩,⟨⟨(R u78 Z287 78),Z1215,Z2276,(R Z3209 u122 122)⟩,⟨(R u91 Z541 91),(R u85 Z1488 85),Z2420,Z3488⟩,⟨(R u79 Z763 79),(R u37 Z1875 37),Z2647,Z3813⟩,⟨Z1021,Z2064,Z2889,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4126,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1040,(R u57 Z2080 57),Z2907⟩,⟨(R u79 Z331 79),Z1227,(R u37 Z2290 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z546 91),(R u32 Z1501 32),(R u79 Z2427 79),Z3496⟩,⟨(R u79 Z773 79),(R u101 Z1895 101),(R u114 Z2674 114),Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4165,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),Z2154,(R u121 Z2943 121)⟩,⟨(R u1 Z414 1),Z1294,Z2340,(R Z3262 u123 123)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1553,Z2472,Z3602⟩,⟨(R u78 Z814 78),(R u101 Z1941 101),(R (R Z2778 u50 50) u53 53),Z3915⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1142 21),Z2200,(R u57 Z3117 57)⟩,⟨Z474,(R u91 Z1372 91),Z2369,Z3317⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u114 Z2583 114),Z3651⟩,⟨(R u114 Z927 114),(R u101 Z1988 101),Z2814,Z4023⟩⟩,⟨⟨Z173,(R u32 Z1190 32),Z2256,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z501,(R u91 Z1430 91),(R Z2404 u15 15),Z3417⟩,⟨(R u78 Z719 78),(R (R Z1787 u33 33) u36 36),(R (R Z2619 u59 59) u179 179),Z3752⟩,⟨(R u91 Z980 91),Z2046,(R Z2856 u117 117),(R (R Z4103 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4132,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2102 121),Z2911⟩,⟨(R u79 Z343 79),Z1235,(R u101 Z2310 101),Z3239⟩,⟨(R u79 Z551 79),(R u32 Z1513 32),Z2437,Z3505⟩,⟨Z777,(R u37 Z1907 37),Z2680,Z3866⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1107 85),(R Z2167 u122 122),Z3095⟩,⟨(R Z429 u137 137),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2351 u14 14),Z3293⟩,⟨Z595,(R u91 (R u79 Z1591 79) 91),Z2480,Z3612⟩,⟨Z894,(R u37 Z1960 37),Z2793,Z3923⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),Z2207,(R u121 Z3137 121)⟩,⟨(R Z481 u14 14),(R u91 Z1381 91),(R u78 Z2373 78),Z3321⟩,⟨(R u78 Z651 78),Z1712,(R (R u114 Z2591 114) u122 122),Z3666⟩,⟨Z936,(R u101 Z1998 101),(R Z2829 u53 53),Z4031⟩⟩,⟨⟨Z181,(R u32 Z1196 32),Z2265,Z3193⟩,⟨Z505,(R u21 Z1452 21),(R u79 Z2412 79),Z3427⟩,⟨(R u78 Z723 78),Z1810,Z2636,Z3756⟩,⟨Z1001,Z2053,(R (R Z2880 u64 64) u184 184),(R (R Z4110 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4139,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2117,(R u57 Z2926 57)⟩,⟨Z371,(R u121 (R u91 Z1265 91) 121),(R u101 Z2317 101),Z3246⟩,⟨(R u91 (R u79 Z557 79) 91),(R u78 Z1532 78),(R (R Z2457 u44 44) u176 176),Z3521⟩,⟨(R u32 Z797 32),(R u37 Z1913 37),(R u114 Z2688 114),Z3900⟩⟩,⟨⟨Z88,(R u85 Z1111 85),Z2181,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u65 Z447 65),Z1328,Z2358,Z3301⟩,⟨Z612,(R u91 Z1597 91),Z2485,Z3635⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1971 37),(R u114 Z2797 114),Z3931⟩⟩,⟨⟨Z141,(R u85 Z1168 85),(R Z2219 u123 123),(R u121 Z3150 121)⟩,⟨(R u78 Z491 78),(R (R u91 Z1391 91) u123 123),Z2382,Z3326⟩,⟨(R u78 Z703 78),Z1756,Z2600,Z3690⟩,⟨(R (R Z960 u17 17) u27 27),Z2019,Z2840,Z4039⟩⟩,⟨⟨(R Z193 u100 100),(R u32 Z1202 32),(R Z2273 u100 100),(R Z3205 u122 122)⟩,⟨(R (R Z533 u15 15) u27 27),(R u85 Z1475 85),Z2416,Z3445⟩,⟨(R u79 Z759 79),(R (R Z1814 u97 97) u100 100),(R Z2644 u123 123),Z3773⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2060 u100 100),(R (R Z2885 u64 64) u184 184),Z4114⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4153,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1080 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨Z403,(R u121 (R u91 Z1277 91) 121),Z2329,Z3257⟩,⟨Z567,Z1544,Z2462,Z3546⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1936 101),Z2767,Z3908⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3105⟩,⟨Z462,(R Z1339 u122 122),(R u78 Z2365 78),(R Z3312 u96 96)⟩,⟨Z617,(R u32 Z1609 32),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3642⟩,⟨Z923,(R Z1983 u167 167),Z2806,Z3938⟩⟩,⟨⟨Z158,Z1180,Z2250,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z497 78),(R u91 Z1423 91),Z2388,Z3352⟩,⟨(R u78 Z707 78),Z1765,Z2613,Z3745⟩,⟨(R u91 Z970 91),Z2031,Z2850,Z4046⟩⟩,⟨⟨(R u78 Z288 78),Z1218,(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨Z542,(R u85 Z1490 85),(R u79 Z2421 79),Z3489⟩,⟨(R u79 Z764 79),(R u37 Z1879 37),Z2652,Z3814⟩,⟨Z1036,(R u57 Z2067 57),Z2893,Z4121⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
