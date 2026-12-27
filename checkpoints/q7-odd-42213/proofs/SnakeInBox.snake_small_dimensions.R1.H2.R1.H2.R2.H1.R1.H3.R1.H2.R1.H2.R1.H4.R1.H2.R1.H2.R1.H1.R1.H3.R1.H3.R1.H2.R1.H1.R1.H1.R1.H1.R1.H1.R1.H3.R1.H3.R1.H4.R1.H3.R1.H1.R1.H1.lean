import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2596745 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716973625493) (lf 68725718605909) (lf 3473689)) (node (lf 7674638256168252850312) (lf 9298023808194401632412) (lf 17248821409) (lf 3424599)) (node (lf 1859747) (lf 127008023109831) (lf 8523735119) (lf 126454307012636)) (node (lf 3020201997) (lf 114912724066449) (lf 1711436586065690684) (lf 14227767363))) (node (node (lf 4630585349) (lf 136351858458792) (lf 139103053766813) (lf 3506473)) (node (lf 46732801187861) (lf 140200686117051) (lf 57731273252903) (lf 3424615)) (node (lf 56628003282983) (lf 1695949) (lf 1657385143260282928) (lf 14362632278)) (node (lf 7449468967) (lf 51132995510293) (lf 1720444884832075870) (lf 15436677222))) (node (node (lf 4764803079) (lf 35738222026781) (lf 53332690034775) (lf 3506487)) (node (lf 2293768) (lf 9445602264933595545760) (lf 197919140266024) (lf 3252619)) (node (lf 57727112241189) (lf 7315628109) (lf 2056371) (lf 11275165736)) (node (lf 4362477613) (lf 14430036119) (lf 141304358772929) (lf 14362173526))) (node (node (lf 110510650499205) (lf 106115557187765) (lf 140202833862863) (lf 3227975)) (node (lf 8117288054694580748428) (lf 14295834821) (lf 1925347) (lf 3539327)) (node (lf 8560118009301034107016) (lf 6375989263) (lf 8389615707) (lf 138550545711156)) (node (lf 417811) (lf 6376104027) (lf 3326211) (lf 2031723)))) (node (node (node (lf 1204357) (lf 846776247694688404) (lf 68725987057741) (lf 3326235)) (node (lf 7748434236364146507923) (lf 4362592303) (lf 1892579) (lf 3277149)) (node (lf 10773096719422698307588) (lf 13490512069) (lf 110621361574202983892762670) (lf 138548935098396)) (node (lf 12685025453) (lf 5839167571) (lf 141304224768189) (lf 15033172035))) (node (node (lf 10000343173) (lf 4094124083) (lf 123709890863261) (lf 3260715)) (node (lf 117108525670547) (lf 1581121) (lf 13208337187768711561254) (lf 3228009)) (node (lf 3154436103) (lf 1695939) (lf 1007699) (lf 1925283)) (node (lf 12819226791) (lf 1531274456545656852) (lf 14093884496544365527102) (lf 16913072252))) (node (node (lf 13355786375) (lf 68723570860061) (lf 69825498701911) (lf 3309885)) (node (lf 120407060603027) (lf 565315) (lf 136904835915977) (lf 3342715)) (node (lf 10920940892388331929636) (lf 14832738501) (lf 1126035161941164210) (lf 139649252048936)) (node (lf 4362477585) (lf 15101255881) (lf 141303956119745) (lf 139652339056726))) (node (node (lf 9887797121270329483268) (lf 139100906021045) (lf 1144037465621479638) (lf 3244363)) (node (lf 157236471513114) (lf 14295801989) (lf 8389500973) (lf 117657408552976)) (node (lf 1417379) (lf 16040714439) (lf 114248139091603012690067514) (lf 13423345728)) (node (lf 837768498751226002) (lf 6376087579) (lf 3514795) (lf 17046683755)))) (node (node (node (lf 1335431) (lf 20804157478) (lf 51132995575837) (lf 3178789)) (node (lf 5704425491) (lf 69823350956079) (lf 129757943185604) (lf 3408225)) (node (lf 99517145063557) (lf 14027399365) (lf 1144045712696983758) (lf 12885426211)) (node (lf 11611185293) (lf 5839151123) (lf 139104127525053) (lf 2031811))) (node (node (lf 11074117765) (lf 12685107355) (lf 139103053717661) (lf 3391797)) (node (lf 117110136348821) (lf 175926223028284) (lf 9076870068535266394310) (lf 3309935)) (node (lf 96218610196615) (lf 1925339) (lf 679987) (lf 17046986878)) (node (lf 16040452239) (lf 990909030104334484) (lf 9445881521099197104318) (lf 126458065109076))) (node (node (lf 2751537159) (lf 35738221912093) (lf 8523620447) (lf 3440961)) (node (lf 51129237020685) (lf 1614019) (lf 15638012073) (lf 3441021)) (node (lf 101716168335525) (lf 14832738445) (lf 17114783975) (lf 13423247412)) (node (lf 106114751766697) (lf 16711950549) (lf 1157563659344150720) (lf 16644833376))) (node (node (lf 918828892453707908) (lf 139101174472885) (lf 1585320401457348688) (lf 3244369)) (node (lf 123708011454609) (lf 56630151012359) (lf 16980484269) (lf 139647641436176)) (node (lf 1925295) (lf 6510223439) (lf 17114816731) (lf 126456722931776)) (node (lf 1387137825643986964) (lf 14967070875) (lf 3178761) (lf 139654889193596)))) (node (node (node (lf 873787397950718084) (lf 136902151184565) (lf 139103322218715) (lf 3309863)) (node (lf 5704491029) (lf 8523341883) (lf 129757942939812) (lf 3514795)) (node (lf 12148056197) (lf 8560226109437932765320) (lf 7315529777) (lf 1638563)) (node (lf 1433647) (lf 14430134419) (lf 1139548160517701820) (lf 17047249022))) (node (node (lf 13221798021) (lf 12550824091) (lf 9298167940976811344028) (lf 3359031)) (node (lf 18790645768) (lf 141300197695665) (lf 9076870068535266164902) (lf 3482023)) (node (lf 783718705347707014) (lf 6241787981) (lf 2023635) (lf 13423149096)) (node (lf 35737416622097) (lf 188022327492678) (lf 141304359002337) (lf 138552693194836))) (node (node (lf 9740061023700435124228) (lf 68723570810925) (lf 6376054863) (lf 3547567)) (node (lf 10478164998020038557708) (lf 1613893) (lf 876643) (lf 3383707)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 17249018041) (lf 126455917625396)) (node (lf 434227) (lf 136354475983060) (lf 3252619) (lf 15772467302))) (node (node (lf 10035389090457605734408) (lf 103915996946589) (lf 193520556818512) (lf 3490133)) (node (lf 811043) (lf 113812943986823) (lf 1957999) (lf 13423050780)) (node (lf 3288703013) (lf 12396644407632502292496) (lf 2072701) (lf 138551351017536)) (node (lf 101716973740197) (lf 1810525) (lf 3277077) (lf 101716973740197))))) (node (node (node (node (lf 155655) (lf 846777897163571364) (lf 53332555767885) (lf 3490073)) (node (lf 1204243) (lf 1564735) (lf 9445746397716005126304) (lf 3473751)) (node (lf 1351717) (lf 127007486173319) (lf 8523735087) (lf 10469859356)) (node (lf 7315234853) (lf 123709085524113) (lf 1711436586065559612) (lf 14228676692))) (node (node (lf 2483134469) (lf 136352328261800) (lf 139103322218709) (lf 3522857)) (node (lf 46732801122309) (lf 140200686117039) (lf 61029808136231) (lf 3457383)) (node (lf 2751782919) (lf 1679555) (lf 1657385142991847472) (lf 15033172003)) (node (lf 11879702695) (lf 1531274456545771588) (lf 1720444884832075838) (lf 1638507))) (node (node (lf 4765048839) (lf 68723839311931) (lf 69825498701915) (lf 3522871)) (node (lf 18790645768) (lf 9445602264933595480224) (lf 16712016103) (lf 3449251)) (node (lf 26940786663433) (lf 14027432133) (lf 1859795) (lf 15771959336)) (node (lf 35737416572945) (lf 15101255893) (lf 141304224751841) (lf 15772336214))) (node (node (lf 110512261111941) (lf 106115557187741) (lf 140202699612375) (lf 3293511)) (node (lf 8117414157133615939724) (lf 13490495621) (lf 2056427) (lf 105562780467216)) (node (lf 876589) (lf 14027448519) (lf 8389615675) (lf 139650057355316)) (node (lf 12550840499) (lf 8255152219) (lf 3350935) (lf 2031851)))) (node (node (node (lf 1335429) (lf 846777897163456660) (lf 53332555702301) (lf 3522845)) (node (lf 1220629) (lf 532543) (lf 15906660517) (lf 3342685)) (node (lf 10773132750418740527108) (lf 14027399367) (lf 140203773452495) (lf 139648446742556)) (node (lf 11879686285) (lf 6107603027) (lf 139105067180253) (lf 15033983072))) (node (node (lf 11074084997) (lf 4094124059) (lf 139103322218653) (lf 3309867)) (node (lf 117110136283283) (lf 35738356260913) (lf 128108608413863) (lf 3309933)) (node (lf 6912598055) (lf 1794255) (lf 1007667) (lf 2031651)) (node (lf 11745419407) (lf 14295916693) (lf 9445881521099734106334) (lf 17047289982))) (node (node (lf 11208351879) (lf 35738221977645) (lf 6510338135) (lf 3350935)) (node (lf 119859250946194) (lf 581699) (lf 136904835915945) (lf 3375485)) (node (lf 10920940888539839889416) (lf 15906480325) (lf 17114800375) (lf 105565196386356)) (node (lf 106114751783081) (lf 16711950551) (lf 1157564759124410592) (lf 126458870415456))) (node (node (lf 95118293082253) (lf 139100906021021) (lf 1144037465621446862) (lf 3260747)) (node (lf 157236471513102) (lf 7822338331541218279556) (lf 68726792233005) (lf 123154966773776)) (node (lf 1532077) (lf 16040845519) (lf 17114833147) (lf 116561118134336)) (node (lf 1482805) (lf 14967087323) (lf 3547567) (lf 17047576702)))) (node (node (node (lf 1597575) (lf 20804255782) (lf 68725718556701) (lf 3227941)) (node (lf 46732801122323) (lf 8523358271) (lf 129757943185572) (lf 3440993)) (node (lf 12148088997) (lf 13490495625) (lf 1076488969238724782) (lf 12886237248)) (node (lf 15906218149) (lf 14698586323) (lf 1153060609606910172) (lf 16912449603))) (node (node (lf 13221601413) (lf 16845873339) (lf 139103053652125) (lf 3424565)) (node (lf 117110136283269) (lf 175926223028272) (lf 9076870068535266394278) (lf 3375473)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 1666398938913718322) (lf 98967321215016)) (node (lf 1450033) (lf 1761367) (lf 9445881518900173848766) (lf 14227955796))) (node (node (lf 1140924421) (lf 68723839311917) (lf 69825364451415) (lf 3473729)) (node (lf 51131384569877) (lf 1630403) (lf 136904835670185) (lf 3506557)) (node (lf 101716705222823) (lf 15906480269) (lf 17114783959) (lf 116560312827956)) (node (lf 106114751766673) (lf 16711852233) (lf 3162371) (lf 138553498501216))) (node (node (lf 113261375774854) (lf 106115557073053) (lf 1585320401457348688) (lf 3375445)) (node (lf 303139) (lf 56630687883271) (lf 15906480301) (lf 92369446043676)) (node (lf 1925307) (lf 6510223437) (lf 17114816699) (lf 12885778496)) (node (lf 11363464594523139899412) (lf 14698569883) (lf 3326221) (lf 11363464594523139899412)))) (node (node (node (lf 1089541) (lf 136901614280873) (lf 123709890977949) (lf 3375401)) (node (lf 3556941829) (lf 516143) (lf 1892455) (lf 3539297)) (node (lf 6641602578041397330052) (lf 647245) (lf 7047094321) (lf 14227767331)) (node (lf 3288719399) (lf 14698569875) (lf 1153060608667254972) (lf 14228717652))) (node (node (lf 7231862348606289805445) (lf 16845856923) (lf 9298167940976811278492) (lf 3408183)) (node (lf 18790645768) (lf 141300197695649) (lf 9076870067985174806694) (lf 3539313)) (node (lf 1035923583015338118) (lf 7315529805) (lf 2023603) (lf 116559507521576)) (node (lf 4362477615) (lf 188022797295686) (lf 141304359002305) (lf 139652204838996))) (node (node (lf 92918464454791) (lf 68723570810909) (lf 8523604055) (lf 3178821)) (node (lf 121506840682645) (lf 46734412128261) (lf 1007723) (lf 3408255)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 1153058410315186360) (lf 12080472116)) (node (lf 3959857203) (lf 136353804878024) (lf 3260675) (lf 16644882534))) (node (node (lf 6493974569610265067656) (lf 139100905971885) (lf 193520556802128) (lf 3539285)) (node (lf 1351843) (lf 127008023060679) (lf 8523735143) (lf 116558702215196)) (node (lf 4094042157) (lf 123709085573321) (lf 68727732019261) (lf 139650862661696)) (node (lf 103915996995749) (lf 53332555817045) (lf 3375385) (lf 103915996995749))))) (node (node (node (node (lf 9518817198302440767492) (lf 846777897163571348) (lf 68725987057749) (lf 3522841)) (node (lf 12013756563) (lf 4362592315) (lf 1859683) (lf 3490135)) (node (lf 29140078370853) (lf 127008023044231) (lf 69826438291535) (lf 15771861020)) (node (lf 7315365933) (lf 1008921229322191048) (lf 1711436585126035516) (lf 14362001475))) (node (node (lf 4630683653) (lf 1531963) (lf 123709890928797) (lf 3162411)) (node (lf 83418980840616371454885892) (lf 105565935583406) (lf 13208364209916567371846) (lf 3506535)) (node (lf 6912548903) (lf 1794253) (lf 1657384043480219696) (lf 15033720928)) (node (lf 12819243183) (lf 1531274456545771540) (lf 1720444884831944766) (lf 1925320))) (node (node (lf 9666409167489381498887) (lf 33539064504349) (lf 6510338139) (lf 3178813)) (node (lf 10404369013426366930962) (lf 9445602264933327044768) (lf 15638257865) (lf 3187075)) (node (lf 57727112241161) (lf 14832771277) (lf 1859763) (lf 16644374568)) (node (lf 4362477609) (lf 14430150857) (lf 141304224751809) (lf 16644751446))) (node (node (lf 110512261177481) (lf 139101174472891) (lf 140202699579599) (lf 3342663)) (node (lf 8117414155484147122316) (lf 14295867589) (lf 1941613) (lf 13422952464)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 8523833435) (lf 12885450816)) (node (lf 12148170899) (lf 6241869851) (lf 3416479) (lf 16912449643)))) (node (node (node (lf 1597573) (lf 170428463464486) (lf 68725987057693) (lf 3490079)) (node (lf 1946329107) (lf 8523358271) (lf 15906709669) (lf 3318163)) (node (lf 99517413531813) (lf 15638012103) (lf 140203773452463) (lf 11275624488)) (node (lf 15906250925) (lf 5704933395) (lf 141304224653533) (lf 15435874371))) (node (node (lf 13221568645) (lf 8254890043) (lf 139103053717709) (lf 3326251)) (node (lf 99516339626117) (lf 1441187619047702576) (lf 127008828350631) (lf 3342701)) (node (lf 6912532487) (lf 1925327) (lf 811091) (lf 2031779)) (node (lf 16040452263) (lf 14832803989) (lf 9445881521099734106302) (lf 117661971955796))) (node (node (lf 13356032135) (lf 35738221977629) (lf 69825498701903) (lf 3375425)) (node (lf 1286173) (lf 680003) (lf 16712016073) (lf 3391869)) (node (lf 10920940892388331929608) (lf 13758931085) (lf 16712130791) (lf 12080144436)) (node (lf 97318524493969) (lf 16711868617) (lf 1157564759124213952) (lf 15033262176))) (node (node (lf 112710479126669) (lf 106115557138605) (lf 1843297) (lf 3293515)) (node (lf 106113677893777) (lf 1630279) (lf 13429788191944845393964) (lf 16644177936)) (node (lf 1925293) (lf 16040714383) (lf 16980599003) (lf 117660629778496)) (node (lf 1387141674136125476) (lf 14832853203) (lf 3358983) (lf 16913465468)))) (node (node (node (lf 1335443) (lf 170428463464486) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 1946329093) (lf 516155) (lf 127558517031076) (lf 3473761)) (node (lf 11342749829) (lf 14027399305) (lf 1144045712696787118) (lf 1597603)) (node (lf 15906349229) (lf 14295916691) (lf 1153060609606910140) (lf 16913031292))) (node (node (lf 11074183301) (lf 12819325107) (lf 9298167940976811344076) (lf 3506485)) (node (lf 810733704834072708) (lf 175926223011888) (lf 8781695141208057757862) (lf 3441009)) (node (lf 127004935774343) (lf 1679437) (lf 2056439) (lf 105564391079976)) (node (lf 35737416622121) (lf 1540282755446358086) (lf 9408965512754617893054) (lf 15772319828))) (node (node (lf 2751537157) (lf 68723839311901) (lf 6376087639) (lf 3506497)) (node (lf 51131384569869) (lf 1728707) (lf 893035) (lf 3539325)) (node (lf 101716168335497) (lf 8707854109071898083468) (lf 16577781975) (lf 117659824472116)) (node (lf 106114751733905) (lf 16711950537) (lf 3187075) (lf 139653010145376))) (node (node (lf 44531361898505) (lf 139101174472877) (lf 193520556818524) (lf 3391829)) (node (lf 319523) (lf 12027736546106338197510) (lf 139104127393965) (lf 98966515908636)) (node (lf 1053944579064430754) (lf 53331750395921) (lf 16846119099) (lf 15772155968)) (node (lf 1387141674136010772) (lf 16846119067) (lf 3457297) (lf 1387141674136010772)))) (node (node (node (lf 1409359877) (lf 136902151184553) (lf 139103053766869) (lf 3424553)) (node (lf 5704425477) (lf 8523341871) (lf 57731273482279) (lf 3342691)) (node (lf 1368103) (lf 745549) (lf 1657385143260479568) (lf 14228414548)) (node (lf 4228259887) (lf 8043744303020015894674) (lf 2089087) (lf 14362935382))) (node (node (lf 1105927) (lf 1548349) (lf 9298167940976408625308) (lf 3424567)) (node (lf 2293780) (lf 7121298999747529801888) (lf 1908841) (lf 3359091)) (node (lf 1384489) (lf 6241755205) (lf 2056419) (lf 117659019165736)) (node (lf 35737416605737) (lf 14430134471) (lf 141304358969569) (lf 123159664394326))) (node (node (lf 110510650499207) (lf 95507501207548606221221916) (lf 140202833862875) (lf 3260741)) (node (lf 121506840682637) (lf 1459208065340948484) (lf 1941739) (lf 3441023)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 2056315) (lf 15772057652)) (node (lf 3557187603) (lf 136354475966664) (lf 3293443) (lf 138553901154406))) (node (node (lf 7674566190327676371080) (lf 139100905971869) (lf 17248821469) (lf 3359063)) (node (lf 1368227) (lf 118210990497927) (lf 7449927759) (lf 117658213859356)) (node (lf 7315267629) (lf 114912858284177) (lf 68727731888189) (lf 1638467)) (node (lf 99517816152213) (lf 68725987057755) (lf 3408153) (lf 99517816152213))))) (node (node (node (node (lf 1106053) (lf 828761849185206420) (lf 53332555767837) (lf 3244315)) (node (lf 14161240211) (lf 4362592315) (lf 13060772241828601151522) (lf 3539287)) (node (lf 29139809902597) (lf 7896134315035445444742) (lf 69826438291503) (lf 16644276252)) (node (lf 11879686309) (lf 1728595) (lf 141304224768237) (lf 14362894422))) (node (node (lf 4630814725) (lf 4228358203) (lf 139103322218701) (lf 3244331)) (node (lf 99516339626131) (lf 139650796044462) (lf 13208364209916567371814) (lf 3539303)) (node (lf 56627600613383) (lf 1925325) (lf 1007715) (lf 15436374118)) (node (lf 16040468655) (lf 1531270608053633044) (lf 1720444884026638398) (lf 2031816))) (node (node (lf 11208302727) (lf 68723570860085) (lf 53332690001999) (lf 3277117)) (node (lf 102814874558611) (lf 9445602263833815416992) (lf 15638257833) (lf 3244411)) (node (lf 10920688686960707141640) (lf 15906513101) (lf 1728691) (lf 138549740404776)) (node (lf 3288670225) (lf 16711868629) (lf 141304224555201) (lf 138552827412566))) (node (node (lf 900812293645844612) (lf 103916399665309) (lf 1008928926708973774) (lf 3162443)) (node (lf 8117414157133615890572) (lf 13758931077) (lf 8389501005) (lf 116557896908816)) (node (lf 1433773) (lf 14966972615) (lf 8523833403) (lf 13087801408)) (node (lf 12550824083) (lf 6376087635) (lf 3449251) (lf 16913358972)))) (node (node (node (lf 1204359) (lf 20804255794) (lf 68725718556749) (lf 3522847)) (node (lf 3556941843) (lf 4362592303) (lf 15906414757) (lf 3375457)) (node (lf 11611218085) (lf 13490512009) (lf 131407143362735) (lf 12080930868)) (node (lf 12684992677) (lf 6107619411) (lf 141304224653501) (lf 2031683))) (node (node (lf 10000375941) (lf 12819341499) (lf 121510330736797) (lf 3375413)) (node (lf 117108525670533) (lf 1441187619047702576) (lf 131407143297191) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 811059) (lf 16912769148)) (node (lf 16040583343) (lf 14295802005) (lf 9445881521099733975230) (lf 123159530176596))) (node (node (lf 1122313) (lf 68723839311925) (lf 6510338127) (lf 3408193)) (node (lf 33537050976269) (lf 811075) (lf 16712016041) (lf 3416479)) (node (lf 10920940892388331913224) (lf 15906611405) (lf 16712130775) (lf 13087703092)) (node (lf 106114751783057) (lf 15101239497) (lf 1157564758855778496) (lf 15772418144))) (node (node (lf 918828891648401540) (lf 106115557138589) (lf 53332690051153) (lf 3342667)) (node (lf 123708011454621) (lf 56630687948871) (lf 16980484301) (lf 138548129792016)) (node (lf 1532079) (lf 1712209) (lf 16980598971) (lf 123158187999296)) (node (lf 1387141674136125460) (lf 14967070931) (lf 3383707) (lf 17047683198)))) (node (node (node (lf 1597587) (lf 106115288703145) (lf 105181121517887267174711324) (lf 3227943)) (node (lf 3557007381) (lf 8523341883) (lf 129757540286628) (lf 3490145)) (node (lf 12148121765) (lf 15638012041) (lf 7449747505) (lf 1638435)) (node (lf 15906218125) (lf 14698602707) (lf 1153060609606779068) (lf 17046683715))) (node (node (lf 13221666949) (lf 16845889723) (lf 8265136760400524181660) (lf 3522869)) (node (lf 954848892909928580) (lf 106115691421881) (lf 9076843046387410583718) (lf 3457393)) (node (lf 127005338427527) (lf 5436448837) (lf 2023651) (lf 11274838056)) (node (lf 3288719401) (lf 188022797295698) (lf 141304359002361) (lf 16644735060))) (node (node (lf 2751602697) (lf 33538661785629) (lf 69825364418639) (lf 3522881)) (node (lf 10478164998020038606868) (lf 1859779) (lf 909419) (lf 3359103)) (node (lf 101716168319113) (lf 1695823) (lf 141303956299961) (lf 123157382692916)) (node (lf 1466419) (lf 123159665344712) (lf 3227907) (lf 15435915366))) (node (node (lf 44533509398537) (lf 139101174472861) (lf 1585320401457348688) (lf 3424597)) (node (lf 417827) (lf 127007486189767) (lf 1135037413930401964) (lf 105563585773596)) (node (lf 1417261) (lf 6510223377) (lf 9372081034554964132026) (lf 16644571200)) (node (lf 103916265447603) (lf 9224371956933029675162) (lf 3522833) (lf 103916265447603)))) (node (node (node (lf 2483101701) (lf 105565532881064) (lf 121510733455517) (lf 3457321)) (node (lf 5704687637) (lf 1040447) (lf 61029942616103) (lf 3359079)) (node (lf 3154452519) (lf 12175328519692063703106) (lf 1657385143260479536) (lf 14362001443)) (node (lf 4228243495) (lf 1744981) (lf 69827243532351) (lf 15034024032))) (node (node (lf 2617319431) (lf 35738222026805) (lf 1826911) (lf 3473719)) (node (lf 18790645768) (lf 9445602264933595545776) (lf 7047274537) (lf 3391859)) (node (lf 22542605918217) (lf 7315497029) (lf 2056403) (lf 123156577386536)) (node (lf 3288703017) (lf 14967038151) (lf 141304358969537) (lf 126458199326806))) (node (node (lf 110512261111943) (lf 95509714830349899919622172) (lf 140202833862871) (lf 3342661)) (node (lf 121506572181645) (lf 13758963909) (lf 1958123) (lf 3506559)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 8523849851) (lf 16644472884)) (node (lf 483379) (lf 1794139) (lf 3318163) (lf 139653412798566))) (node (node (lf 7674638247921714299016) (lf 139100905906333) (lf 15101304993) (lf 3408215)) (node (lf 1466531) (lf 127007083520135) (lf 7449927727) (lf 123155772080156)) (node (lf 4094009381) (lf 123709085556937) (lf 1711436586065690716) (lf 1638595)) (node (lf 103916265447589) (lf 53332555816989) (lf 3424537) (lf 103916265447589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac22b4c4db0ad1 0x111c1da47f38516 0x1b0c34947f585de 0x11d43fcc5ff0fef) (w 0x1fee04f8405017a 0x1ff605681110415 0xa7c3ffc55f0b49 0x200e1c483b69003)) (q (w 0x20162bf85290745 0xa8615082a302e9 0xeea151c5290b49 0x201e2fd85ef0cfa) (w 0x202e22588098182 0x7ba406c44b0775 0x19f2407c1d9013e 0x1b6431c48118db2))) (q (q (w 0x83c40ac5fb1027 0x27c40bc1d9017a 0x206e22888009033 0x1a4440ec6cf0d99) (w 0x208623a857f103f 0x208e02880550009 0x59414e811f0419 0x176430886270212)) (q (w 0x142e985d70baa 0x209e27d85a2904b 0x38407382310195 0x8c640885fa81c3) (w 0x14ac1074829876e 0x1b74320882b8b4a 0x1a0434285e70bd2 0x20be29883b6905b)))) (q (q (q (w 0x164a418c1d9041d 0xe241d248338ad6 0x20de36c86d6906b 0x55e10481570409) (w 0xeda41cc3890771 0x20ee1c4845b105a 0x93441ec09703dd 0x6a409d483f8a62)) (q (w 0x210e2db88329083 0x21163af87610ec6 0x211e2e285c30edd 0x211c3e985c90ef1) (w 0x1d441e987529093 0x1daa426c75f1097 0x1ddc427c76907a6 0x15ac2dd859690a3))) (q (q (w 0x19f436c867290a7 0x215e367864e90ab 0x21662df85b70ef1 0x21643f885c50ef5) (w 0x216e2b5859690b3 0x1a3a42ec27110a5 0x218636b885f8db2 0x1af4299486388f2)) (q (w 0x16ec3bb46bd8bde 0x219642c87ed0fde 0x219e35186b90d05 0x19d2434c8130c5d) (w 0x21b6348886b8d9e 0xed442fc85f0cf9 0x21c617d84b690df 0x1954439c6990d2d))))) (q (q (q (q (w 0x18c243bc47910eb 0x18c40f8487990ae 0x1b0c33b487b8bca 0x21fe29485a090fb) (w 0x1652440c6d30b05 0xa342d248838ad6 0x221e36c864c910b 0x1932444c5b910b5)) (q (w 0x2236106888b9026 0xf94239488f8566 0x4340ba447387d2 0x224e29d82049123) (w 0x7c244ac1d102e9 0x153c3e4489783b2 0x44c10148998a96 0x18ac346866c9137))) (q (q (w 0x81244ec165063e 0x2286055889f83ca 0x62451c0ab0031 0x9c42cb42fd85fa) (w 0x5942f1862c914b 0x229e15183b48c5b 0x5d2454c27d0b2d 0xa0c15948ab8ade)) (q (w 0x22be3678630915b 0x1e4639687910031 0x19e4458c6990c69 0x22d61d381f11167) (w 0x19e245bc8870dad 0x16dc2ad48b98d32 0x86c2ad48bb8a96 0xbf616982fc917b)))) (q (q (q (w 0x22fe07d80fd02bd 0x169234fc6d90d3d 0x108419948c18aca 0x231631581649187) (w 0x22a2463c4231111 0x3241fb48c98856 0xa8c1db40c98736 0xc0417b879c8547)) (q (w 0x4e40b781e88737 0x232e07e821d0432 0xac2466c28d0425 0x2cc45148cf9116) (w 0x23460e282b49147 0x40c469c4e50925 0x235e146820c91ab 0x1eea46cc64d0561))) (q (q (w 0x83246dc76b0b7e 0x1b3246ec28d119e 0x237e158885790ae 0x1252470c34b09ed) (w 0x40c0a448e385c2 0x1b7434288a691cb 0x18f432085e70bd2 0x229e1468449041a)) (q (w 0x1b74473c6c30d01 0x14c444283b511d3 0x229e22488a70a56 0x16aa475c2930565) (w 0x1b0c31e48ed8ad6 0x834477c6dd0c7b 0x1b5c40d48f18b4a 0x1b042eb48f38bde)))))) (q (q (q (q (q (w 0x23de16c849091eb 0x124424a819309ed 0x6340c9816091f3 0x31c07248fb89ee) (w 0x23f613d8174818f 0x1ad447fc6c30c39 0x23f613488fc8d6b 0x19a2480c2930ffd)) (q (w 0x23d618f800511ea 0x11ec481c81f0b05 0x22464488206920b 0x241e2f786390421) (w 0x1602484c1d903d9 0x11241da490b8d9a 0x243e2728490921b 0x11e2447c28d111d))) (q (q (w 0x78c0ba491188a2 0x245627784909227 0x152248bc4ef0925 0x5d448cc1e70ade) (w 0x124c173810f0032 0x832173c4ef0922 0x9fc0ba491b83b2 0x10cc461427f84d6)) (q (w 0x247608984929187 0x23822f0c5e30bc1 0x124c0b08495031a 0x15222f1c21b0226) (w 0x5ac2e681e90ae2 0x2447d84f7043a 0xccc47c839705d6 0x234c2bf48e18bc6)))) (q (q (q (w 0x15fc47986ca923f 0x3f409c492189ca 0x1a12492c04d1247 0x24a632089278d32) (w 0x196e2ea865b05b9 0x87a333c31f0cce 0x29c44f492b83f2 0x24b63fe8019113f)) (q (w 0xe92497c56d0a91 0x5d2498c4070142 0x15b42b7833309ea 0x230c13f859b0b2e) (w 0x230e487857e89eb 0x166c2b684ef0665 0x23c2499c27d1152 0x23c62af8451053e))) (q (q (w 0x16aa49ac81f08f5 0xc2424a4937877e 0x21d4158493987ae 0x21bc23a493b88ea) (w 0x86c3aa838910df 0x1014176855b077e 0x14c41d1493d887e 0x12ac2a6893c927f)) (q (w 0x13407e81a90272 0x25064368474927b 0x17bc31c82831235 0xc3c0b049438ce6) (w 0x1db4150821d03a2 0x203c0f8824f0206 0x83431c85ef0c5e 0xe9429883890f86))))) (q (q (q (q (w 0x101416983071286 0xefc04f828306ce 0x3f40d48139127a 0x24f6255804d023a) (w 0x19dc2f386d10afd 0x1a3c23a4943874a 0x251e33e85ef128b 0x1a442f286cd1185)) (q (w 0xefc1eb830908ea 0x10fc49e85ad0aba 0x12bc255846d0a9a 0x230e202839f095a) (w 0xac246fc8df0b05 0x246a43cc1ef10f2 0x24f636585ef0c72 0x24f43aa82fb0ea1))) (q (q (w 0x24e248fc405123e 0x86c0a8891f0766 0xa0c0d4855b0272 0x230c2d585b30aba) (w 0x47407e846d0a9a 0x12b425784ab009a 0x240c23a48c3873e 0x24e64a3880c9207)) (q (w 0x6a409c821d0549 0xd9c2d585b30ae6 0x1eb42ad83d3060e 0x24f602680fd05a6) (w 0x24da4a4c3bf0b65 0x4e410e82a5046e 0x24f42ad89490352 0x160249ec04d01fa)))) (q (q (q (w 0x179436688d391a6 0x1d4412782b10c9e 0x253649483ba9297 0x119a4a7c1c50565) (w 0x16cc2d683670ae2 0xd9c1f7846692a3 0x8dc11a85ab0a92 0x6a409c821d054a)) (q (w 0x24f41d9855b12a2 0x13407e846d0a9a 0x8de25684af0956 0xfbe0d181530271) (w 0x5d211bc8c3046d 0x215c2c048c38ae6 0x25461e9879c927b 0x19f440649538f5a))) (q (q (w 0x24a410849558bde 0x25660ec83bb12af 0x2576176895b8892 0x1eec4afc3d30f55) (w 0x2576426895d12c3 0x21424b1c11d0432 0x4741768965914e 0x25a6274858092cf)) (q (w 0x242a4b5c1b30569 0x258c4b3490b8bca 0x1d2a4a9c96112a6 0x1124453896192b2) (w 0x25b6225895892c7 0x23c2302c5eb0c09 0xf1c3cd496f83b2 0x8dc4a9897185f6))))))) (q (q (q (q (q (q (w 0x25ce1bb847892a7 0x12ac4bac54d0ab5 0x26437a495392a6 0x229c146891e92ef) (w 0x156c10e81510e96 0x153417687630abe 0x247e25684ab023a 0xea443ec87d0da1)) (q (w 0x125427282d90afe 0x12b42af89798926 0x25ee255809f080a 0x25f62c185290749) (w 0x179c2f486d10cf2 0x203c4bfc6330c6a 0x25ec3bd824f1303 0x22f448f809f080a))) (q (q (w 0x15342ad8151043a 0x175c002491f8956 0x40c4bc497b8bb2 0x7bc0fa852b1307) (w 0x2616202824f12fe 0x14c42f386770749 0x25fc2c181ef0da2 0xea427288f6930f)) (q (w 0x17a436886790afe 0x7c431986350bce 0x262604f81d91306 0x241de88cb0a91) (w 0xc241a582eb07ae 0x40c24984950ab6 0x19e42f4863503e2 0x14a4295855d074a)))) (q (q (q (w 0x26241cf804d05a6 0x11b42a689850ef6 0x8dc20284ad0956 0x7c24c2c953013e) (w 0x1b442f386331306 0x157c202890f0afe 0x17a433c83a905b2 0x7644c181f10c6a)) (q (w 0x10142af84ad0956 0x18ce4a9809f130a 0xafa33cc1a90271 0xb0a4c1c1a90346) (w 0x2224c2c1a90346 0x152400c857707ea 0x5bc0fc82010232 0xc9447c408982e2))) (q (q (w 0xe446585490aee 0x22410f811b0012 0x4e40b3816f02e2 0x124c2ad857901fa) (w 0xfd62af857f09ca 0x125427282d91009 0x1d8c09c80890926 0x3f433a86cd07ea)) (q (w 0x24e24c4c4050af2 0x1d4417d87550892 0x253a4c5c40505da 0x263639c8769051a) (w 0x229c146894f0e79 0x263e2958210929f 0x1bc44c8c0570181 0xd4c2f7807f0bf6))))) (q (q (q (q (w 0xe241dc84f70cfa 0x12440b381ab0346 0xc3c18581390f92 0x1fac3d582fb0612) (w 0x13407e82ed0e92 0x12424c9c4ab095a 0xf5c18489959242 0x157c202839f08da)) (q (w 0x19dc49f820c932f 0x12542f3863b05b2 0x22414686d10bca 0xef43b483f51312) (w 0x4e44cb82fb0782 0x156c4c9898b0432 0x254c202891f0c66 0x3f42a682d3046e))) (q (q (w 0x12b4255804d023a 0x93c4c340898af2 0x1a4c23a420d813e 0x15fa11bc5e7087e) (w 0x1fdc30e433f867e 0x188a1fac47b0783 0x17ac32146238bd6 0x19de0f280188c67)) (q (w 0x5d2368c2050ffa 0x27c44b47f78266 0x10142af8994912f 0x24fe2988210923f) (w 0x225c2f5c5eb0c6d 0x25e41d481030cf6 0x10142af8751013e 0x12b4255891f05b2)))) (q (q (q (w 0x46433b463785f6 0xbaa48fc20b040a 0x124c24a802d0696 0x4e24a9c1130bc6) (w 0xc942a4857702de 0x64175839903ca 0xb4c24884930072 0x24824c3c04d01fa)) (q (w 0x261a490c55f080a 0xe408982eb064e 0x18dc49084910926 0x12ac2a682d30b3a) (w 0x15e417d839f095a 0xddc1fa81468c6f 0xfd637281c500ae 0x68c03f87690e72))) (q (q (w 0x16fc0ba89218356 0xd342a489870ae6 0xe640f283270686 0x45c00c82eb00ce) (w 0x124c01c81030226 0x47407e82d30922 0xd1c4904343809a 0x15cc27b817506a6)) (q (w 0x137408e80fd0b7e 0xe640f285490f56 0x45c08c801900ce 0x13407e82d30206) (w 0x59c27b49218af2 0x248424a834b0272 0xb4c1a184dd12a6 0xd0e2bc804d01fa)))))) (q (q (q (q (q (w 0x27c295897f03dd 0x1da4106c20d049e 0x1eac2df87511243 0x79c2a44953880a) (w 0x640ba83990ae6 0x24820f3c115021e 0xd0c4a94921880a 0x12b4255854d0c6e)) (q (w 0x22420282fb073e 0x18de31381648687 0x15fa4a9c2830b69 0x19cc36583a50a52) (w 0x14ac2988942930f 0x2626334831e9287 0x5d24c5c26102e9 0x1b444c9c27904ce))) (q (q (w 0x44433b46d18436 0x161233bc20b040a 0x8cc448499590ae 0x160a119c4e30a82) (w 0x1b341d188918a52 0x1ada4cbc5e50cea 0x266634a86b78d72 0x16d24cdc47b0a4a)) (q (w 0x24da4cec283087e 0x1eac3d489378ad6 0x5d42798492933f 0x15c42b981510666) (w 0xefc0d485ab0272 0x3f4169855b1292 0xb44704573809a 0x124c24a834b05d6)))) (q (q (q (w 0x268617d87a891c3 0x640ba83991231 0x1eaa48cc115021e 0x268e4d082fb0b6e) (w 0x269631886cf0bf9 0x12bc2a689a3133d 0x63c08d499f85f6 0xbac1a4859b03fe)) (q (w 0x24aa4d1c4910072 0x3f44d1492b82a2 0x232a4d1c151073e 0x7e4495811b0012) (w 0x13bc199856d0a92 0xb4c4d184dd0326 0x156c0a8804d01fa 0x12b4255854d077a))) (q (q (w 0x1564465c30105f6 0x268e04c86f89257 0x2634328863d11ad 0x161c2a481d70c7b) (w 0x1da24d3c769023a 0x4740eb863d8c7a 0x22c47b83a69353 0x17943a88675040a)) (q (w 0x18f4327853103b2 0x26a42a48589131a 0x171408e854d134e 0x19e01580668c7b) (w 0x232c49583bd0c79 0x12b417d8343133e 0xbac248463d8956 0xb4c48c832709ba))))) (q (q (q (q (w 0x12ac02680fd0a9a 0x4cc17d839f095a 0x7c231ec63d022a 0xa7c40c48cb813e) (w 0x171410e855a91ef 0x80c2c485489233 0x47411e88dc8b13 0x19dc01b84949257)) (q (w 0x13407e82d31256 0x75c0f280190ed2 0x13407e82d30b12 0x24ae47b874a8b13) (w 0x7a24bbc09f12ed 0x8e40ba4085810a 0x161c27883f70a92 0xb9c24983330b1a))) (q (q (w 0x4cc169804d05cf 0xfde07e84ab095a 0x16241fb88f70eb9 0xefc1de84ab095a) (w 0x12ac48c830105f6 0x137417343bf8a9a 0x2062173c2d30926 0x245c19943f7851a)) (q (w 0x24ac16983f70eba 0x13407e82e7072e 0x4cc18084ad0956 0x161e295888485cf) (w 0x17bc31c86d711ae 0x162649584790d1e 0x16242c6c3770dc9 0xcc1c2807300fe)))) (q (q (q (w 0x10fc24a891705d6 0x54c0aa821b05ce 0x47423682d3077e 0xbec1cf84ad009a) (w 0x2464099863d0602 0xd0c4cf854d0956 0x1be412688dc8067 0x1da43a884f503b2)) (q (w 0x22f408e80fd0f4a 0xb4c09989190066 0xc0417d84ab0a9a 0x1d42019c343133e) (w 0x17142ad821911ee 0x54e278849280e7 0x19342f786390425 0xa4c173c2b302ab))) (q (q (w 0x1ce40398769038a 0xbec255811d0a9a 0xce0198343133e 0x302039c52b0b49) (w 0x17f21c2c213102a 0x174c00243bf90d6 0x86c49645898baa 0x18f614f82128bab)) (q (w 0xce1a180331341 0x4cc15a81c50e8d 0x8f413789930ef2 0x22c04c82050e12) (w 0xd0e3f380fd017a 0xd0c10c828b0ef1 0x1904109821103ae 0x17bc2f485fb0c9a)))))))) (q (q (q (q (q (q (q (w 0xbb41dc867d0d0a 0xcc3e38389023a 0xee4408862e8687 0x24b61c488971257) (w 0x18044c6c6b90c3d 0x1432d85d2933f 0x196e176892c8ba7 0xe2405e82310771)) (q (w 0xe9c4aa8672925b 0x12ac176849505b2 0x40c04f8389095a 0x1f1c1a187610cb6) (w 0xbb440643438066 0x25564ab83b88cb7 0x112c49c49a183b2 0x230e27188c2934f))) (q (q (w 0xe944d4c3bf0179 0x26b61df83a49357 0x10144d7c2ed134d 0x16fc4b787c89363) (w 0x101408e820d0eda 0x26ce01980891362 0x10144878907130d 0x26d44878942936b)) (q (w 0x47423683d70612 0x10141cf84ad0956 0x4e24dac0330686 0x16d2368c0fd0da2) (w 0x51c3e4861d046e 0x70e02b81c3111e 0x1db42df88f10f91 0xc403f86e90386)))) (q (q (q (w 0x15040f281030032 0x3f4102820b03ae 0x68c0d481ab023a 0x1b3448785848387) (w 0x1db4468864f0bca 0xc240e1823d04de 0xb4c1eb830b061e 0xe8a11bc04d08da)) (q (w 0x14a4248861d85b2 0x19d42c2858309ca 0xe2c30e488f8d9a 0x1e1419d831f121e) (w 0x263c2bf461d8f82 0x11d423d83610c3a 0x17b431c8693008a 0x17ec2ff85ef0bce))) (q (q (w 0x19b441180050182 0x18ac2ec85df0bae 0x94c12181650c4e 0x101433a86cd111e) (w 0x1163e0871f0f0a 0xd862eb88230181 0x90c0b286270bb2 0x17f432788d104a6)) (q (w 0x8643b680450bca 0x664099873d046e 0x27404c86fd0da2 0x1d544da808b0122) (w 0x1c7c3e087c31366 0xbb416989b10f0a 0x12ac026811d0a9a 0xcc1cf84ad095e))))) (q (q (q (q (w 0x1161a184050112 0x8de4868449128d 0x1cd21a1c2ed0712 0x19a42ea85d906c2) (w 0xfec37b831f04fa 0x14041a184070806 0x84429581e10b42 0x47407e82d312c2)) (q (w 0x1dcc3b28711009a 0x19f42f785fb0892 0x190434085e70dba 0xe2448686850bd2) (w 0xcc3b6857910b2 0xd8617680450b8a 0xbb42ebc09f1259 0x177e36185fe8bb3))) (q (q (w 0x17fe05e85ed8ca2 0xfdc3e4461d8566 0x1d8a2ecc5b70bb2 0x4741768755114e) (w 0x18ae14582128c4f 0x19a634285e90c82 0x4741768693901a 0x145c23d471186c2)) (q (w 0x179432786910566 0x14ac1d285a30cea 0xd8408e828d11ae 0xcc38885b70f92) (w 0x18e404c8407008a 0x14c446b46758dae 0x1f241b0811d0cea 0x11401987110b6e)))) (q (q (q (w 0xdcc33346758c72 0x11ec010844d0886 0x1a3c06183a908ea 0x19d42f785fb0ce6) (w 0x1f043c284070132 0xcc38885b70f92 0x5544a74675808a 0x1bf413e85d5051a)) (q (w 0x189c38887c90cea 0xb4c2db83610bb2 0x13408e80fd05da 0x16b20aac033008a) (w 0x3f41f743618ad6 0x17661c4890c87df 0x84a313c11d1199 0x1f241b086758506))) (q (q (w 0x189c41c811d0a9a 0x12bc17686390cfa 0x189e019804502aa 0xfdc4a7821b0ea9) (w 0x101c37e43f7914e 0x6a421f84f508ea 0x1f0c3e4836111da 0x19a41dc46d781fa)) (q (w 0xbdc16986d70712 0xe7c1eb83f70d1e 0x17bc32684af08da 0x15340aa855b0c4e) (w 0x47401980450956 0x8643bd43f785da 0x84c14183610ec6 0xee434285e90c82)))))) (q (q (q (q (q (w 0xd82313c3891342 0x1db43e489190cf2 0x156c08e80fd0c4e 0x112414f882c8c4f) (w 0x23dc3aa45d98bb2 0x17662ad82190bb2 0xfe420389330ded 0x1dd422489610686)) (q (w 0xfdc31385d90eda 0x1140aa83d705ee 0xbb4169839f0066 0x13408e846d0a9a) (w 0xc1a019c4af0956 0xb4c3d6804587a6 0xcc026839b12e2 0xf4c4b387ba82ab))) (q (q (w 0xfde4b387aa8687 0x6a41b081550686 0x5562a68033095e 0xd0e02680fd0272) (w 0x1eaa2ecc8870cf9 0xc1c1b388ed12c6 0x189e1d982ed05a6 0x229c21f88ed0f75)) (q (w 0xf4c428884d12b2 0xbb41a1821b0c4e 0xcc257804d023a 0xd0e255854d0ab6) (w 0x189e17d83d30f59 0x1eec46e824d0df5 0xc0449b81d909ea 0x1ed43b583d70ea6)))) (q (q (q (w 0x47407e846d05a6 0xd0c3138155095e 0x15342ad821b0066 0xf1c3ce44f58956) (w 0xd0c31384f50cd3 0x5560aa89250066 0x1e721a1c1d90421 0xd841e383d312ba)) (q (w 0x189e313879a89eb 0x13d43a987bb12b6 0x86409c81a906c2 0xbb42ad81551232) (w 0x13408e80fd0a9a 0x55601984af0956 0x1dac3dd88a70c4d 0x1714019811d05da))) (q (q (w 0x11e227ac1550b6e 0xa4c15846798a2e 0x1c4622587c88daf 0xc1a411c5b712bd) (w 0x1e7241cc2d3078e 0xf4c41c830112ca 0x1714019811d05da 0x55427a8823009a)) (q (w 0x13d61e9873882ab 0x7941d8802d0031 0x62410381610a8e 0x4364518677021a) (w 0x152408883950031 0x43448988a3040e 0xcac19686d10876 0xf1c1e983070642))))) (q (q (q (q (w 0x4cc10d86770466 0x228c25684ab0a9a 0x43616980fd009a 0x15241ca81190031) (w 0x1a4c39a411185a6 0x81c08885770b7e 0x1d0c16988a305da 0x179c36e881a8467)) (q (w 0x1d2422483bb0d02 0xbb411985410b6a 0xc1c1b3832b0e8e 0x5bc0d4873d05a6) (w 0x4742a683c7124a 0x3f402684ad095e 0x4343a3808907a6 0xee2119c15508da))) (q (q (w 0x1564119432d927e 0x55408687470112 0x15642d9423388da 0x554257854d0aee) (w 0xb4c18383670656 0xba424a45e7809a 0xe54340c0190cef 0x7dc0ff85e70a92)) (q (w 0x3f425684ab0a9a 0xf4c16981a902de 0x1a020fbc04d02e2 0x228c10385e783ca) (w 0x7ec088468185a6 0x12ac25681f70d02 0x4462a680fd009a 0xcb20fdc5310771)))) (q (q (q (w 0x234233ec6390cfa 0x1e7433e85ef0c9a 0x4442bb85bf0ed2 0x153417681f70ab6) (w 0x8cc0aa84ab023a 0xc1c195823d02de 0x1340b883d305a6 0xfdc1cd4111878e)) (q (w 0x12bc2a685590b66 0xb4c18383670066 0xe400c41f7809a 0x82c2a381e50762) (w 0x13445181f7040a 0xf4c0d482d301fa 0x179a0fbc3c70222 0x37403f439b83f2))) (q (q (w 0x19c3b483f50102 0x247c1cd82090206 0x4740fb83f90876 0x3f445184ad0956) (w 0x8cc2368155021a 0xc8408881a30356 0xf1c18383630656 0x37602683d305a6)) (q (w 0xec41fc89af0385 0x19c3d480190072 0x814105854703ca 0xd8c06e82191306) (w 0xf4c08883c7060e 0x13445184af0a9a 0x55408682d301fa 0x302033c23308da))))))) (q (q (q (q (q (q (w 0x44615a80dd8bda 0x11b408680670271 0x19e0aa804d01fa 0x237a0e1c40d134d) (w 0x1e6a0fbc55f051a 0x70c119c7ad05f6 0xcc03387b905da 0x264c2ea41c382aa)) (q (w 0xaca1b1c0fd0266 0x17bc326839b8516 0x1e6c17d87ad0cfa 0x1bec1b1873b038a) (w 0x47417682d30386 0xcc03387b5009a 0x1bec13782048387 0x8dc05e840d0116))) (q (q (w 0x190410881d70a62 0x11241dd86850bd2 0x4742fd862705da 0x70c3b5821911b6) (w 0x19c0aa87b90112 0x70c46d88f30066 0x19c0aa87b90112 0x10344a240678066)) (q (w 0x1794366857e8387 0x160446a81ec846f 0x93c1fac62f0d96 0x14a433e88db0bde) (w 0xfde0ec89a112b6 0xfda21dc09b0185 0x12b4255811d05da 0x1ee404480670ea6)))) (q (q (q (w 0xcc11981550066 0x8ce467891a8067 0x1f1a1fbc3c70065 0x5541fb896f12b6) (w 0x1122eac2ed023a 0x11e22f3c04d05a6 0x14ac2c145e98896 0x179431886cd03de)) (q (w 0x179e1e385e68bcb 0xfd2119c24f0465 0x93c0ec867d0bde 0xa0c2da855d0f3a) (w 0x4742a682ed0466 0xc0425684af0956 0x179c2e6836705ee 0x8ce019815508da))) (q (q (w 0xfd62f786390c55 0x17b630188b103dd 0x8cc1fb896d0f8d 0x8ce0aa811d05da) (w 0xcc2f382f70ed1 0xbdc3d542338466 0x8cc2df80330bce 0x217c23c42338baa)) (q (w 0x8cc3a843f78776 0x25b2119c2f700ce 0x2243b087c7023a 0x55417683010466) (w 0xf1c022406780ce 0x134019806705a6 0x11643a847a8067 0x1522033c29f1075))))) (q (q (q (q (w 0x1602044c23b0472 0xad20aac4e904b2 0x11ec34b86990caa 0x8ee49483b88467) (w 0x9b44c545d5842a 0x189e08c82068bdf 0x1fc0a380570dd5 0x124424a83530206)) (q (w 0x1dbc30d81c5028f 0x1d5c33e82190db2 0xc3c39f87bd12b2 0xc1c1ea830b0612) (w 0x15c421f83670666 0x6a44a485ad0b66 0x47409c81710356 0xfbc16982ed01fa))) (q (q (w 0x1b2c46943ef809a 0x1dbc127867d0db2 0x2682318c7bd0eae 0x1db43b5874b0712) (w 0xd9c2d982831296 0x18c41e883d5060e 0x1ee231cc2d305da 0x1f1c1e889a10712)) (q (w 0x15ac31c87d30ec2 0x134176811d0aba 0x1a0643481ee8c73 0x16ac1b383d5060d) (w 0x22f410e81510c72 0x12ac256803307de 0x13416984af0a9a 0x1ef44ac87568d27)))) (q (q (q (w 0x18e42d5843f0d26 0x87445e82ed023a 0x12bc01983ef02a2 0x5462a684ab095a) (w 0x84c31cc8150179 0x1d5c3d7809f0d27 0x138c2b9469788be 0xf1c08e86970b56)) (q (w 0x54418089490506 0x12ac2a683ef117a 0x156c01984af095a 0x1eaa0a8c4ab0a9a) (w 0x12be3ea83ef87aa 0x124a0a8c03302a2 0x1a5e24a85738696 0x12ba366c0991259))) (q (q (w 0x180406046d18066 0x53430fc61f0d72 0xcc17b879e8dd7 0x208e0a886d10b7a) (w 0xcc04f85e70f5d 0x20e62ff82b48bcf 0x23e2434c2fb0f3d 0xc2436c861b028e)) (q (w 0xc1c33e830f0616 0xb4c17688690f7a 0x7143e784ad0956 0x4e40d581a31046) (w 0x4742db85bf0ede 0x16f402680fd027a 0x4e601981510da2 0x8420a3c2550569)))))) (q (q (q (q (q (w 0x93c0ec85e70d02 0x1dbc2db87d3023a 0x1b442de80330b7e 0x1b3437f41ab82a2) (w 0x1d5c08683630f5e 0x13416982ed0356 0x4e439f87cf0b6e 0x54436885bd0066)) (q (w 0x40c31841ab85ee 0x7644d081ed0a52 0x18bc3b78757049e 0xc2e3de867d0db2) (w 0x6ac185810d07ad 0x12ac176811d0f7a 0x16dc3e985bf095a 0x1b442de81390e7e))) (q (q (w 0x2382086c03302a2 0x16f42db87cf03ce 0x13416980fd078e 0x4cc25684ab0a9a) (w 0xbec18081390e7e 0x54436885bd021a 0x116c442410d8066 0x4e643e85828267)) (q (w 0x5460a6899f0185 0xb1416081cf0bdd 0x26420988348357 0x1654246820283cf) (w 0xb0427882a08603 0xc2e2b582710b2a 0xb0416381d30541 0x15040c3820286c7)))) (q (q (q (w 0xe92255c18d0b2a 0x157c20981398272 0x179e27d85a0895b 0x12da318c4130749) (w 0x19f62a684c30912 0x1b4640188550749 0x17ba36cc0570dc9 0x156a411c2710fce)) (q (w 0x9cc0ba48358986 0x26b405d485584c6 0x12b604c84ac90d3 0x145241ac54d1069) (w 0x644073487d86d2 0x1414283889c910b 0x221e29684a88a0b 0x852400c45b1001))) (q (q (w 0x1b7431f85a90a56 0x1a8435186c30d72 0x1a6435284a88d43 0xee42ea86850a5e) (w 0x14bc32182148bab 0x1a8437084a70cb2 0x190e26687aa842b 0x20d2342c6b90d45)) (q (w 0xbb425b46a18b92 0x221c1dc46a3823a 0x221e47488028d87 0x223e014802b0415) (w 0x1ec2451c4e5092d 0xe243df48a789f6 0x171c46448b18f62 0x116c4438800919b))))) (q (q (q (q (w 0x12602484b69003 0x81a443c5450405 0x69c2d648d38a8a 0x17862f0800491ab) (w 0xb0246bc1250fb5 0xa0246dc23d0506 0x22dc2d348dd82de 0x238627c85b491bf)) (q (w 0xeda32bc6590cad 0x116c09988f191d2 0x24360e386e491e7 0x243e0078007016d) (w 0x244e13a826502e9 0x1f6a48cc0a10c61 0xe24368491f897e 0x183e32c860e8da3))) (q (q (w 0x16ca494c4e70ccd 0x7a22d8c5b10a6a 0x138c2bb41e981fe 0x144626f85108aef) (w 0xc1a289c4df0a25 0xb541ce430785a6 0xbae16882ea873b 0x145209dc0fd0275)) (q (w 0x137427b451589be 0x46e07d811a89ef 0x2122d9c0fd1081 0x137c43e40858472) (w 0x13b626a84ec8473 0xb72097c0f5025d 0xb2c17a42dd8592 0x142626b850885eb)))) (q (q (q (w 0x422243c4d9090d 0x3cc085410981e6 0x9ee13d84aa8217 0x24a2255c4dd11f5) (w 0x135c282484189aa 0x3ce07988248a0b 0x122eec5dd0009 0x18940b240058bb6)) (q (w 0x59631481648bb7 0xc7a312c66b063d 0x19bc18f46298cda 0x121e34e8486863f) (w 0x15a2299c6bf0a65 0x1b1c2b4466b8d92 0x14ce36785328ad3 0x180a2fac6b90be9))) (q (q (w 0x1a6430646038d32 0x182e32c860a8c1b 0x176a2fbc6590bed 0x1b0430945db8d8a) (w 0x185e36086168c27 0x1aa232cc6c10cc1 0x1abc32e46618d82 0x1635780048cbb)) (q (w 0x18920b2c6af02c9 0x1a3433146258d5e 0x177634685dc8cc7 0x1822314c68d0c51) (w 0x192c2f946098c96 0xca619480188be7 0x6216ac2d50031 0xb4c00c42d185a2))))))))) (q (q (q (q (q (q (q (q (w 0xb5e16b801885a7 0x62191c3230031 0x1dfc00c432f865e 0x19b63c180188c97) (w 0x62337c7670031 0x1e6400c468d8f2a 0x1a763c380188d33 0x62354c78b0031)) (q (w 0x5c19940198e9e 0x1abe38a8332802f 0xcca006c00d0665 0x1ca435740138026) (w 0x21607f80848667 0x121a16bc10105ad 0x1c6432540f981f2 0x192e38e866c890f))) (q (q (w 0x1a32336c7130cdd 0x1cc434c466f8e5e 0x1a66390869c8d1b 0x6234ec7250d51) (w 0xb2442040198e1e 0x178e26785e28d53 0xab2185c5bb0615 0xab614588311116)) (q (w 0x3400980170f21 0xa2c10746af8fc6 0x1afe319820e8d73 0x118400946c18dc2) (w 0x6542cb46c588ba 0x1b2614f88308d8f 0x1b3e08981e5040d 0x23b42d781af0549)))) (q (q (q (w 0x115431447158ad6 0x13ec3ac472988b2 0x1d9e0ec86b88e9f 0x20c2156c24d0559) (w 0x1a0614581d90d02 0xddc0a786b50a49 0x83a35ac1c700ae 0xe2c47a477f83ae)) (q (w 0xefc1d44783871a 0x165c0c688aa8f0f 0x15ac2d7478b8b36 0x74c0e781748f2b) (w 0x1e6622188c083a7 0x20961b88373063d 0x11d2420c0950185 0xa7c415487d888a))) (q (q (w 0x18402e87909157 0x1f8c0e986ec9183 0x181406041d38e5a 0x23ee04c80bc91eb) (w 0x1aae31486ab09d9 0x110c3cc886108e9 0x784107479987f6 0x24ce1fd83a29253)) (q (w 0x24de1fd844308e9 0x2f243ec3fb10f9 0x14c4107493f8122 0x21ac40983a5128b) (w 0x251e05e85fd0bf6 0x165a4a4c1030411 0x142fc494b8ade 0x253e09284a8800b))))) (q (q (q (q (w 0x256614f84510b4d 0x19b24adc34f0b2d 0x25760068013002e 0x1e524b0c1230421) (w 0x1ac03d49638b76 0x25961b9847a80d7 0x30214cc2990b49 0x20dc415496780a2)) (q (w 0x20ae34d868f0c66 0x1f924b6c40508f5 0x25be26a84db0b02 0x15fa322c64504b9) (w 0x146423d497189b6 0x262e2b185829307 0x263e16682c90745 0x84a4d0c2230415))) (q (q (w 0x25c20cdc19d0336 0x5ec2c2497189aa 0x262e121898a82f7 0x30a002c0050149) (w 0x1c224d3c055013a 0x105a4d6c27104de 0x25ec3448091011a 0x165a4d7c9890c4a)) (q (w 0x16824d8c2090a82 0x12c24d9c4db09ae 0xe416849b585f6 0x90c14382b0936f) (w 0x5ee0be817a9373 0x53a4ddc13f0421 0x208a4cfc0c3133e 0x26da411c2710e5e)))) (q (q (q (w 0x1dd44ae49b781f6 0x26f62b385a292bb 0x26fe19b833b1009 0x23124e0c7f90181) (w 0x1a624e1c1b5037a 0x1f0c00b800d0026 0x271e29e85b4938b 0xac24e4c6570561)) (q (w 0x169a4e5c5df0ca2 0x237c15949cd906e 0x10cc21086ae91bf 0x20dc2c3820e939f) (w 0x13e42d045879026 0x206e477881a93a3 0x269c4bd49d38c7a 0x26da49fc967127e))) (q (q (w 0x18cc35349b78026 0x24f649e82b093ab 0x275e22684430c51 0x1a3a499c38b1265) (w 0xa2c1c249cd939a 0x276e43a847493b3 0x11e24eec5b71105 0x101423a49df9382)) (q (w 0xdd61ba847a93c3 0x278e07f80fb0405 0x11ea4f2c26f0415 0x204c10749e7904a) (w 0x2ac16949e98c9a 0x13a44ca82b493d7 0xa342c3499584a6 0x12c40d689228b0f)))))) (q (q (q (q (q (w 0x193415949ed896e 0xb9a4f7c28d0b0e 0x16124f8c28b024a 0x21b41d249f3847a) (w 0x6bc289486d88ea 0x256e4ad89dc93eb 0x218623a88610b41 0x237a4eec55f0b41)) (q (w 0x8224fbc4510526 0x263c3c049f983ca 0x3ae14580ea93f7 0x23142ee812d0421) (w 0x27fe227847893fb 0x1674258810d0965 0x93c2c0410d8a96 0x10f419284389403))) (q (q (w 0xd4406f80708873 0x1f4040818b005e 0x249c36f85a2805f 0x126023804880fb) (w 0xeda040c529076d 0x240a06fc47510be 0x21ac48c825b0a52 0x62e20284750d22)) (q (w 0x20921a8c5bb06c1 0x13ec2d3443d8be6 0x280e14984510be7 0x2666291899908f5) (w 0x240c502c52901bd 0x28264698494940f 0x125249ac9350b09 0x123c1d84a0b8a6e)))) (q (q (q (w 0x8142a085470b32 0x12c401984b2891f 0x130c24484908067 0x283e16c84e5141b) (w 0x284640e89970b0a 0x214a313c0b30c4d 0xca509c2770862 0x28562a684c30912)) (q (w 0x285e1dd88670949 0x12a250cc6131311 0x152c3ca486790ce 0x23a647485e69437) (w 0x110450ec38f01bd 0xad2510c3fd143f 0xe920bdc25302f6 0x15221f3c3e107ce))) (q (q (w 0x7640f74a238912 0x289e1e6877c944b 0x2f23c3c7870179 0x28ae04f8a298c0a) (w 0x2f24c7c405131d 0x133c0af4a2d812e 0x26420383a8945f 0x1124146882c9463)) (q (w 0x16dc3b287971467 0xb2c16683b90b8a 0x28de27c8a14946b 0x28e616682cb0771) (w 0x28ee2cb82710e99 0x7ba51ec5c51149 0x112c06f48b39166 0x142c17b84b0947f))))) (q (q (q (q (w 0x11842d84a418aa2 0x291605081ee9487 0x253a523c2770b35 0x165a4a7c2cf0596) (w 0x292e2dd8a4984ee 0x29362b582750b29 0x2932527c283041d 0x1afc3434a4d89e2)) (q (w 0x294632b82b48d7f 0x1e12529c5c31191 0x175c3c04a27944e 0xa2c41584748baf) (w 0x295e10c820494ab 0x286a52cc6331061 0x21ac5184a1b8b6e 0x27a41584a5b8c9e))) (q (q (w 0x29760ec853293d3 0x1b2252fc6570565 0x3bc2414a618c66 0x29961ea877c94c7) (w 0xe9a533c4cd0ef9 0x18343204a69813e 0x263e4c787808c1b 0x29a2535c4f30235)) (q (w 0x14ca534c2c9059a 0x18cc1084a6d8aba 0x27d42d746a78d4e 0xb8424845ab8b56) (w 0x253e25f894e93eb 0xa343c985c50ec9 0x13ec2f385a70abe 0x18341074a6f8892)))) (q (q (q (w 0x65c27b460d81d2 0x29ce244849494e3 0x83a452c5c71149 0x94c4b44a75853e) (w 0x764146820e92d3 0x29e60ca84f694ef 0x1e3a511c54d1445 0xf4c2eb4a6594ca)) (q (w 0x175e16588bd0e9a 0x1e041fc8a691475 0xf4c3b289fb0f26 0x169c2d0828d0abe) (w 0x19fc493886b0dbe 0x1e2422485351472 0x152c3cb84fb14ca 0x1df42eb854d0f1a))) (q (q (w 0x7141cd45d794ce 0x1d3410c876513f7 0x28ee1e9878114d2 0x156c2a6894f0f19) (w 0x195c43586851476 0x28e4343867f0d06 0x1df42eb873714ce 0x28dc3c645d7944e)) (q (w 0x249c36f8a6f0b42 0x112416682cb076a 0x1e5c2af8a650f12 0x175c2e287930b7e) (w 0x148635b85208e6f 0x1e242ce8a350b99 0x1cde39b85d714ca 0x1df443583d3131d))))))) (q (q (q (q (q (q (w 0xb3416583b50cfe 0x16dc3c98a650f12 0x112c2eb87370f2e 0x1e122ebca650f12) (w 0x175e3be85d7079a 0xbac2c780370415 0xf1c24a8493122e 0x169a39bc21b0226)) (q (w 0xefc05f478590c6 0x1e3610c855a877f 0x11d22ebc5d70f1d 0x714528494f8896) (w 0x6460c8811a931f 0xac2513c3af0929 0x27c05e4a35849e 0x28ee41782109473))) (q (q (w 0x4c00680170c95 0x78c101464b8f6a 0x72c44a4a518226 0x29962a884b0912b) (w 0xd061a083e1063d 0x299e14b829d1139 0x27c37b88a90e95 0xe408d4a698132)) (q (w 0x29ee13e86f694df 0xf3442883890ed9 0x157c4304a7d8eee 0x28c2f04a7f880a) (w 0x10144cb4a818126 0x204c417820e9507 0x8bc0ba4a859022 0x8be2cb8593032a)))) (q (q (q (w 0xd601a802902b1 0x144a0acc4f3092d 0xa8a0d8c1b106da 0x249c401436d8892) (w 0x37a543c64109e7 0x2a262258389080a 0xeda4e5c9cb0179 0x15c061487f90fe)) (q (w 0x2a362a382069517 0x2a3e39583d50e2d 0xeda548c9070c35 0x9c444d495792ae) (w 0x2a4e22588029137 0x1c5a54ac11702a5 0x1c6a38fc71f079a 0x249c38b83d31526))) (q (q (w 0x3d438f82110c82 0x1cac547872301ee 0x3de24489b481eb 0xbaa38bc8ef0b45) (w 0x1c7e016871b8696 0xee2391c08b12f1 0x16f42ad472b8cfe 0x11242f349b58a96)) (q (w 0x11242d04a8f8abe 0x16fc3c64a938abe 0x85c1308a50952f 0x2a661b4830684c3) (w 0xb841d84a9b8966 0x2a7e439894e953b 0x165a4b2c40312c9 0x14fc1d84aa18856))))) (q (q (q (q (w 0x2a9619c84169547 0xbaa4c0c4051301 0xb3c07c40398072 0xb3e1a98a7081f3) (w 0x2a5a526c5bb1499 0x15340194a718a96 0xd0626a83408067 0x1aaa4adc56b12b5)) (q (w 0x7044ca46ab89aa 0x1cde2678736932b 0x11a6234832b08d5 0x11ae25a85370971) (w 0x26fa25ac5b712b5 0x19437644b9881e 0x17c3c8495b8e8a 0x100c18f49bf8e8a))) (q (q (w 0x5c4db4a9787f6 0x2a9e07c86bc936f 0x49e09380510295 0x22a22e9c0f50ba5) (w 0x166a554c56d0842 0x204451d4aab8696 0x8c44014aad9026 0x133c0ad4231817a)) (q (w 0x27ae05989ea955f 0x2ac64f583090761 0x174c18f84010745 0x842559c0f50bc2) (w 0xcfc1d14ab583c2 0xcfe40e886b081e 0xea55bc1790215 0x1144388403b859e)))) (q (q (q (w 0x2ae620687068e23 0x2aee22d829f0545 0x120a55ec5b711d9 0x1aaa55fc37b08c2) (w 0x2b0628e852302fa 0x1682431c8630bcd 0xeda2b2c56508a6 0x199417a4ac388aa)) (q (w 0x114c22b889c958b 0x150c1d84ac781ea 0x11e419c84749593 0x141607a85049597) (w 0x1e0a2c4c0f50b11 0x3d42f0478381ea 0x25ee07a897a8bc3 0x23122eec0f50bb9))) (q (q (w 0x3d431648c581ea 0x18de07a86368c5b 0x5922edc0f50bb5 0x3d444e416581ea) (w 0x270e07a89c2913b 0x26ba49fc0f5127d 0x3d400249af81ea 0x27f607a89fc800b)) (q (w 0x2a02533c0f514cd 0x186409740f581ea 0x189434446198bba 0x3da552caa51503) (w 0x27c43c40f7898a 0x27264e486e0959b 0x2b3e02c85890be1 0x21b255ec54b1579)))))) (q (q (q (q (q (w 0x1f7a568c44107f6 0x8c2569c54b0a9a 0x4c34e4ad58132 0x2b5e3e78017001a) (w 0x270a56cc5e1063d 0x2b6e15882b5050a 0x1a7c108852f094d 0x246a56fc63315bb)) (q (w 0x4ac283829d0e2e 0xd261a48aaa8a0f 0x39a38bc5451145 0x1fda451c197032a) (w 0x63416147f781fa 0x11044c44aab832a 0x9345224ae1888e 0x2ce05983b0948b))) (q (q (w 0x29661418a590cf5 0x2b8e26e84e30b29 0xc9c24880390925 0x80a01cc4e109ba) (w 0x134258477f8efe 0x138426f804d8966 0x262432c82f495cb 0x2ba6092821295cf)) (q (w 0x27d2575c55f104d 0x1e944fac4e109ba 0x1e94266849295db 0x138426e81490206) (w 0x2bc61e3803895df 0x22724fac4cd13e9 0xf543d24af389d2 0x27d64fa87a495eb)))) (q (q (q (w 0x2bd41988327086e 0x9dc27184dd0b26 0x16b2193c7e715c6 0x2b8a198c7eb0a96) (w 0x208e0b887e71046 0x2bc257ac6031459 0x20dc55d4af1879a 0xbb42354abb9022)) (q (w 0x18f6319863c95ef 0x2b1257cc0570299 0x2b944914ac58bc2 0x124c53784909247) (w 0x138426e816d14df 0x248e49184b282db 0x8221a8c55106a1 0x11244f74ae5847a))) (q (q (w 0x138426e891c93df 0x2bee4a283b8923b 0x2bf61e583d5060d 0x8c257fc1e50405) (w 0xf5401c4b01813e 0x92c3164b0387a2 0x10141064b05847e 0x2c1e129889c841b)) (q (w 0x1b0a1cdc6570735 0x184c31b46c385e6 0x1584200857e9613 0x2c3629d82029617) (w 0x152c2d682b70549 0x2b8c26f817302e2 0x1534491417389c6 0x5b610e816c854b))))) (q (q (q (q (w 0xf343e142b79046 0x1e9427d85a70892 0x137c27080330fb2 0x1ed447d87049047) (w 0x208c3e784230856 0x193432888370bbe 0x164c571823d0562 0x1dd414684e309ba)) (q (w 0x1f9c0b987eb056e 0x5c426f82a482e7 0x8640b6417189c2 0xa96467883082db) (w 0x138c141828d0661 0x93c15282b789be 0x5b43ba821b0eba 0x204c418417382e6))) (q (q (w 0x194447f8aee8663 0x49425f81c50566 0x5cc3a181710fb2 0x5b60b68775056e) (w 0x1ed20b8c5fb0179 0x239c401817393ea 0x13ec2248a930dba 0x152c2a787eb0f86)) (q (w 0xcc3ec87058ab6 0xc9c0b684df09c2 0x208e58187ce864f 0x11243e14327864e) (w 0x152c2a7893b0fd6 0x164c2ad823d07f2 0x5b426e84e315c6 0xade1938775056e)))) (q (q (q (w 0x1f6415b87050fcd 0x5b426f84e10066 0x200c3da416d9046 0x2a4c36e88e715da) (w 0x13ec2e287e70892 0x17243e780330fb2 0x16fc3f584e109be 0x2bc43e142b782da)) (q (w 0x169a15bc2b7064f 0xa34519882f0d82 0x208e27d87058892 0x138426f80330fb2) (w 0xadc3ba85b70fd6 0x1f660b685c30f9e 0xc9a3f5c1c11139 0x26744f043278fb2))) (q (q (w 0x21ac32b86910566 0x1f0c1c483a30cf6 0x1ed401c8405079a 0x1d0c16c81c513ea) (w 0x1374271891d0922 0x138426f83270fce 0x5b42de87cf0a96 0x5ca26ec2b70eea)) (q (w 0x1dd426e875d041a 0x1f3c19387e7056e 0x17320b9c16d0b7a 0xc9c15b816d07a2) (w 0xe41ea85cc89bb 0xc9c15b816d09ba 0x13343d2403982e6 0x114443140398072)))))))) (q (q (q (q (q (q (q (w 0x5ce4ed82b482db 0x1b0215bc0dd0565 0x13764168327905e 0x2baa26fc28d1202) (w 0x22dc15744e191de 0x8f40f744e395d6 0x1d7622483ba8e87 0x25ea3bac93f1311)) (q (w 0x3da3d2c6370246 0x49451d40f78aaa 0x11e41fe88248f6b 0x1544bd47c388ea) (w 0x158c12385808f9f 0xdc444e47d9913a 0x94c0e082ae8fcf 0x233e4128478916f))) (q (q (w 0xcb247dc4031139 0x1782196c041007e 0xe43f149018086 0xcfe1c4833e8073) (w 0x1f8e2e3842b148d 0x179c48ec527094d 0x20bc35c492389f6 0x10241ba493f8896)) (q (w 0x24fe408893e86eb 0x24c2361c12d0d85 0x17ac4358a450a62 0x276e02880be933b) (w 0xbd402080430299 0xd7c1ad852285eb 0x178417983b886b7 0x1894344841486bf)))) (q (q (q (w 0x27861388a7a8c4b 0x53a466c56b1199 0x15742d049f580ae 0x29ee14685a2948f) (w 0x2ade0a58ab70299 0x2fc1ae80210ccd 0xcf440183e70772 0x2b8e1c483a5074e)) (q (w 0x97e12f81650c8d 0xdec1c1800d00dd 0x65c277856d07b6 0x9dc2cb848301ce) (w 0x3bc2e3842b0fc6 0x171c16341978072 0x48444e438384e2 0x15ac525412185de))) (q (q (w 0x136c26c86bc8907 0xa662b382988c8f 0x3ce0ec810501e5 0x159e2b382270b49) (w 0x1054344865d05b9 0x6dc31b45a5867a 0x10044c4465d837e 0xa3c31b4689881e)) (q (w 0x8b43354a4b850e 0x14ac2bf43e387c6 0x2bae22587d28cd7 0x7d20c8c0310321) (w 0x2a9a576c10504ae 0x84410781250b3e 0x10561f08414954f 0x1492577c4f10235))))) (q (q (q (q (w 0xe41504af1838a 0x5d601c81748543 0x9fa2f1c0390bc5 0xe44c9427f8072) (w 0x23e601c88f89327 0x21522f7c0390bdd 0xe418548558072 0x244e01c89128617)) (q (w 0x6aa47ec03911f9 0xe400641ab8072 0xd8e01c8362801b 0x4a3c5c0390f15) (w 0xe400b40138072 0x1b1601c86c4802f 0x2252117c039045d 0xe44db48958072))) (q (q (w 0xe601c87f6936f 0x42a35ec1df0d79 0x1fde0a4810b8306 0x6235ec5630d79) (w 0xa244624019801a 0x19162ed86449607 0xa82587c0170cdd 0xb14163826d84da)) (q (w 0x17bc15082c09623 0x17be58881cb03a2 0x8f410387170b09 0x5c00980188e2f) (w 0xb1c0e882a09623 0xecc38841d18582 0x1c5e38b820a9627 0x151427289f30411)))) (q (q (q (w 0xb124f9c4950932 0x99458ac2a1112a 0x9962dd81d104ea 0x9d608984d11411) (w 0x18ac49489010771 0x116422a831f0516 0x28262638a729203 0x2c3e0068013161d)) (q (w 0x81a58bc09f0ead 0x57a58cc0ff01f6 0x3bc2f74b1b8262 0x44c50445ef8b82) (w 0x98c1398b149413 0x18920e8c5c103a2 0x98e19e83e108b2 0x1e541b0836b08cd))) (q (q (w 0x119e210895c84e7 0xc6258ac8fd0b2d 0x101c3854b1d868e 0x24a40cf812e963f) (w 0x22540b0412f956a 0x2c86089826109a2 0x2c8e048809d0bc1 0x168a333c2c90ccd)) (q (w 0x44c53945038a06 0x60e0c181ec94e7 0x12da592c17f0211 0x2c9e2658a9b9536) (w 0x1c1a594c2390965 0x133c4da4b2b8132 0x2cbe04c86fe965b 0x216a0c2c1850c89)))))) (q (q (q (q (q (w 0x1b7c49146458b6e 0x216e34189270d0a 0x25e2550c5c31541 0x253a598c527090a) (w 0x10141d2886b0d22 0x2cd626589749667 0x179c2d08a370eb1 0x2cde20d86ae946f)) (q (w 0x2ce61c489a9074d 0x240640889011509 0x18c259dc8670771 0x26a659586319352) (w 0x26aa59ec7070712 0x28cc4014b3f9656 0x2cac4e54b418892 0x37a5a1c23d04fa))) (q (q (w 0x20043f74b458712 0x2744098900968f 0xa2c3f989cb0c9a 0x24062eb8389047a) (w 0x180c5a4c92715c5 0x2d2e31d864110d6 0x80c04581d70d72 0x175c20789010416)) (q (w 0xb6438b49018226 0x193c045881d132e 0x8f414587f31396 0x22c4d547178226) (w 0x240438b820b0fe7 0x28fa38bc1130712 0x26fc59049018712 0x29c3fe872d027a)))) (q (q (q (w 0x265e089826f0416 0x17be39685ef168d 0x21a40278b210f4d 0x17bc3838b2b0826) (w 0x1f422f7c72d0712 0x1c5c3bb85ef1512 0xa345a5820e8bdf 0x15043f788a50eee)) (q (w 0x80c444808b03ae 0x1c5e215827d0416 0x1dfa452c1d70405 0x2d2c145877f9686) (w 0x6a40ba4b4d9656 0x165405b84f1006a 0x80c15f854103ca 0x9842e388950416))) (q (q (w 0x1c5c5a6877704e2 0x44c39685d7073e 0x13c40ba40358fda 0x1c1c2038b3e816f) (w 0xa0c4708ac08353 0xd7421f846f0d6e 0x8c420186010efe 0x26ac05e8b4b125a)) (q (w 0x82c586808b15a2 0x1fbc2b581a904fa 0x6a63f683891682 0x101c38389970f4d) (w 0x6a43bb844b168a 0x44c2eb80350fa2 0x6a60a98174806b 0x6a201ac5ef0069))))) (q (q (q (q (w 0x68c47e8a51110e 0x272a0d4c15f02c2 0x26fc58d4261851a 0x79401b82d102ea) (w 0x221c101849502a6 0x1cb409e8a510416 0xaf20a9c4d10226 0x1b0c2f042bd81da)) (q (w 0x13da2f7c7f5063e 0x125424981950696 0x1b0e38d8492832b 0x6a608988bf0351) (w 0x18b238bcb23063d 0x1c7c249477f8256 0x133c2448a730bc6 0x654105471f8226))) (q (q (w 0x65608984cf11a6 0x125424980370e35 0x4740d98aae806f 0xa345a5821309c6) (w 0x1e843b487a90f56 0x221c45e823d0b92 0x65404580370a6e 0x44c26785d7165a)) (q (w 0x81a0cac39f0e3e 0x138e29b853b006e 0x22f41eb85c30329 0xe7c267811309c6) (w 0x17520cac0350766 0x22f238dc2f3025a 0x17ba38fc54b0b6e 0x30244ac8110d3e)))) (q (q (q (w 0x4b443348bf865a 0x2a5c4d7835f05e6 0x100c04e80910712 0xbbc1fb435f87f6) (w 0x26aa433c44706e2 0x16fc3ef48e1880a 0xbb41dc49978ee2 0x28f429a855a94a3)) (q (w 0xc4c2f14a3d8b8a 0x44c13a88d3155f 0x12245578a7295a3 0x4ac2534b1b89a6) (w 0x139c57944ff89fe 0x8444c988a495e7 0x17c0af811d0262 0x1bfc05380ad0d3a))) (q (q (w 0x1f4c3928b4b0c62 0x18c604585d70712 0x17c14189c70bc5 0x13e4251866f0426) (w 0x1c2456080a7015a 0x152c21f840708de 0xc6403286ee88df 0x11ec16c836f06ee)) (q (w 0x25943ee846f0f0e 0x204c35b869b1636 0x1fc4223844105da 0x24b42fd86010c0a) (w 0x2f45a088e10462 0x134c2eb83890c62 0x2b4404583d50226 0x1bfc209886888df))))))) (q (q (q (q (q (q (w 0x17c031869d014e 0x1c943b78b21009e 0x18c604583890fa6 0x1ff444f805f0cdd) (w 0x1de44d687091642 0x19be20284070e5e 0x1c961c4844901bd 0x1dec590804f10d1)) (q (w 0x2abc24a47318e62 0x2bcc2c2823d110e 0x1a7c35e86d309fe 0x19cc45c84470882) (w 0x2cc43b883a50da2 0x1cc453887791636 0x11bc318866f0e4a 0xe241ea8ad10116))) (q (q (w 0xd40ca84d30bae 0x9843b7446f8226 0x80c045823d04e2 0x1f5434e81e50d9e) (w 0x1b3c16842618226 0x1c2a318cb1904ea 0x19be5a0868d014e 0x19bc34ec407147d)) (q (w 0x227c336466f8712 0x101c51e89e10dee 0x9c457f466d87f2 0x37c224877b0d1a) (w 0x984318866f0cda 0x1c7c02f806307aa 0x134c089846f0352 0xd601a8389032a)))) (q (q (q (w 0x65620d8429002d 0x1d8459688010ec5 0x1d5a237c0350ebe 0xd43b0846f1512) (w 0x19b6033876288df 0x1a3601a875f165a 0x1d2a1d0c3a10179 0xd7c1d346bd9682)) (q (w 0x20921afc3890746 0xe8423886d11646 0x4b450b82ef06be 0x28dc49185650a4e) (w 0x1a3c36f87590e9e 0x2cd4302886b0d0a 0x19fc3418811124e 0x1af440185c50d0e))) (q (q (w 0x133c45d87630892 0x11bc2bc868d0eae 0xd601a875f0bae 0xd7e1d3801f077d) (w 0x27e20d0c1a10b45 0xb8c27b879104f2 0x1224539849305be 0x25ec01e871b0fb6)) (q (w 0x1e9c26884590d12 0xe240458091013a 0x86c59e85790226 0x2b9c129877e84f3) (w 0x24b44e5831f0086 0x84c10781df08b2 0x1ddc2eb82791696 0x1004207821b042e))))) (q (q (q (q (w 0x86c10b87770516 0x2fc01083a684f3 0x82404582308043 0x83c0eb82b1047a) (w 0x200c34386330cae 0x44c13c828b0743 0x9e610d82170eee 0x83c0eb8ae50561)) (q (w 0x27ca1dfc6570c66 0x19ec36a83a305b2 0x1fcc2688113077e 0x86c10b87770712) (w 0x1ddc13c87a70516 0x1fba13cc21b042e 0x9f421588891076 0xcf459c43bf9656))) (q (q (w 0x22243f784570c4a 0x1f443f680cd04fa 0xaca237c3e107f2 0x195431686258376) (w 0xc7c301824104a2 0x104405e89cb06ba 0xf8423787070d9a 0xf863f687d1077e)) (q (w 0xee427c8af70fb5 0x204441b85a3104e 0x83c339811d0a56 0xe245a583a50426) (w 0x9f421588890fde 0xefc1d083e1167e 0x1f443f681130712 0xefe14587a709a2)))) (q (q (q (w 0xefc089844b0741 0x86c3bb82790516 0x9e601a85d7042e 0x1d421d0c81114a1) (w 0xbac47c43bf87aa 0x11be0d7822e87c3 0x1d7c1dfc3bf0ead 0x10c30c468984f2)) (q (w 0x1a7c10983b90bde 0x27432688131022 0x272c15881990122 0x15ac2cb823d04fe) (w 0xfec3b086f50ab2 0xfe420284070806 0x1d8c38785d70712 0x8743a586891682))) (q (q (w 0x9e409e80350ebe 0xa2c3448389147e 0x9e43af821d0e96 0x138c45e4035806a) (w 0x2cda13cc4cf0226 0x118435745ef8852 0x86c13c468988ba 0xf5a346c3d504f3)) (q (w 0x13e4235469f89a6 0x1af65a5883088d7 0x134408a82e30931 0xee08a82e30076) (w 0x204430188b915c5 0x203c366c62f0c6a 0x93c3c78725813e 0x1c92398c0350fda)))))) (q (q (q (q (q (w 0x1dfe01a824f0bae 0x1fc43f9c28d1075 0x1cc639885bd0efe 0x2f23fec405147d) (w 0x1b340f74827934a 0x1cc40f581d9162e 0x20ee2eb8035049e 0x288a452c1a30275)) (q (w 0x47410849ad873a 0xe243fe883a938f 0x20ee22582308ffb 0x27e63e989f3813e) (w 0x1cc601a87fd0e62 0x2d1a3feca670b45 0x285e3e887770b82 0x17242de88010ef5))) (q (q (w 0x16fc40087d48b7b 0x1cc450b85bd0ede 0xee031803a8b7b 0x200620784011139) (w 0x1844084802706bd 0x21243f6435f8bb6 0x11ea2dec7310b7a 0xe2459945db86ee)) (q (w 0x101c4a04611813e 0x112411849419262 0xd404f861110ca 0x203a2dec5bd0e62) (w 0xa7c2d44731847a 0x116c40189270dbe 0x285e1c489aa8b53 0x9644074a37813e)))) (q (q (q (w 0xa6c14a88af0c5a 0xc7c51c88190bfa 0x1004118878f08b2 0x1fb404f8a37081e) (w 0x204c3b34a51806a 0x27c3b3c0bd0bf6 0x8440cf835e94cf 0x91c12c88971062)) (q (w 0x76439286cd1696 0x27c09e83890bae 0xcf420a435f806a 0x26ac59c82310d16) (w 0x2d2c41882890c5a 0x1c94126824b047e 0x27c1af87930ef2 0xd7e01a838908da))) (q (q (w 0x1c9220ac4cf0ab5 0x18443b7468b849e 0x1dfe1af80350efe 0x92c11f828911f5) (w 0x20644d5835d0882 0x27c49682310e4a 0x1dfc3e987930ef2 0xd7e01a838906be)) (q (w 0x2b820e8c0ef03a1 0x1534593477f8c2e 0x7645a58a7491f7 0x29ce01a809f0bae) (w 0x156c53ac54b095d 0x8742de8a73099e 0xd43088a5106be 0x2b06515867a94e7))))) (q (q (q (w 0x76408186cd1195 0xb64267855b1416 0x16f41c48ac1074e 0x1e4c528835f043a) (w 0xd7e01a809f14e6 0x16f617982ef15b1 0x1ae2235c2ed08d5 0xaca505c44b150e)) (q (w 0x19c3f74a518392 0xe9401385a494e7 0x21ac52281f1074e 0xe24107863b115e) (w 0x1afc40145a583b2 0xddc43b8a508d7f 0x171c22487d090ef 0x2b062bc877710ca))) (q (q (w 0x2b4609682f312a9 0x1692571c2851605 0x8c22d2c4550516 0x269451c4ae588b6) (w 0x203a522c1d9148a 0xa24457862d0496 0x26ac2fe8a97050a 0x2bde05e84471032)) (w 0x203a57fca670069 0x98c59c4b0384ae 0x131c78f019a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,65894058146388948185825332),(16,12545047024752906108933),(23,66800826099900788803485832),(25,9187550532977523703905),(26,6235476935654773530676),(27,8560307180278673342613),(28,1040433780048076967),(29,1135017618358567045),(34,176478126571600),(36,9076843046387410083975),(38,9076870068535266394247),(51,8523538517),(53,53199119357155448965939336),(57,1720444882952634419),(62,1544804499364626494),(64,188024743510103),(66,12081062043),(68,1108009767241474203),(89,8117526774614708363397),(91,1139541010336301218),(99,66497856896835771314626700),(100,9224371956933029240979),(110,2629640),(111,436900847076171858),(112,66498963579883003948712076),(117,157236471537678),(121,421971238626495623837709520239032994414596),(122,15089819494550180372486),(123,130857387614409),(124,27381252195),(132,1315075283132653572),(133,1315111018065862660),(134,9408961004756541432034),(136,35738154827784),(141,810742502202318980),(144,144296839210555928168030771995941166981159),(147,10920940922624901677063),(151,11438305440068146454534),(153,1720444884831887425),(156,37783433282889047305846804),(157,126455515504774),(163,1441220604597764125),(168,3837138962656239190024),(169,76473708581012746781761705),(170,1711436586065240109),(171,6936791021115222950025),(172,1017926228882333860),(178,1806001728584532012),(182,572024229798355024),(184,3375124),(185,3579091739246523285552),(186,102266259734690),(189,14020966716625669070893),(193,11363685274753373192237),(194,269902967459890680502558244892),(197,4612122919273994035229),(200,98967322140813),(202,1013431426018943123),(203,5132063715993626837453504102244500),(205,20804149295),(208,14093884496541143916583),(212,9335097437577800917128),(213,633883637795502616463772221585),(216,16040902799),(225,1855551772463710237),(232,77077322904561673680732317),(233,1116998822943662096),(243,1531292598621872157),(244,102266662445202),(251,572025878327337020),(253,188022327394355),(262,563003285440045109),(266,948300457546126182257531535398),(279,77380587633858430155210914),(280,51682885672980),(281,3579082725450198777904),(283,1878069772278399068),(284,139654017376430),(285,170979897262150),(303,307041168638452088749129302044),(304,5152358504694037805584509962322016),(305,41209252514681335191471429685219074068),(306,77078355922229801415622816),(310,9408708777335999340706),(313,633902378470275643323539177662),(314,7416473924325422211220),(316,9445854478608161480873),(317,9445872477612233072813),(319,1139514621251829917),(332,210015244501051),(336,1148524020670759074),(337,14094852773211955454014),(338,35738289143861),(342,35737685065757),(347,35738289045512),(350,58337681405931764137042065),(359,16913375373),(360,887298196832829572),(361,896305396087570564),(362,950348591616016516),(363,124804368744580),(366,178125984538628),(371,35738289045542),(373,954875284611965060),(378,807226369962101599172454383657),(382,7933005284632488460420),(384,633901773896626804978047426738),(387,963883583378350214),(389,77078355922229802220929184),(399,15053020595190753755202),(401,923326993851793540),(403,1725066680080195646),(404,932334193106534532),(406,1540401502701559815),(407,986377388634980484),(408,27716468789),(409,119860593524899),(415,15385147574503235821645),(416,15053034108739421585474),(417,20804182054),(420,1153060606586691772),(424,9408979019154983493822),(429,1657381843852976176),(431,9297920179767735935061),(432,9445881522749001547966),(433,633902376256405123706014400657),(438,14094852773212156780606),(442,1585335794821341201),(449,76472859994754359898800288),(450,4161060872),(461,29058670640),(462,981902380739747986),(464,227062506512466),(479,136901278040116),(480,2892073),(496,76170886942901916948562052),(497,15053110685878018875453),(499,1531276106215890964),(503,139654688678014),(506,27716493350),(507,436900846740570182),(522,1153058410314793129),(540,1135030266232471708),(541,153935184723973),(542,9924825746548594450498),(563,76472712479359561232523328),(564,139653010940118),(565,1044962118283944007),(567,77380587633868877461971106),(569,1585320401255923739),(577,1148557007965921437),(579,109960961769604),(583,626464158657640977000998150292),(597,76171071437359852419358856),(598,4686035991410395021341),(599,139654687866976),(602,1148557009912176828),(604,14021056788617746849869),(622,1724948482580209726),(623,572025878461734977),(624,1400689311490039870),(625,74659729605326637284892836),(630,1639378441399271468),(633,235851553103957),(634,136903493222440),(635,138554371571884),(639,1612345848116297775),(641,1720444884831682607),(642,314470321470415540720478142508),(643,572024229797994543),(644,13503584176538181550126),(648,139654017630414),(649,131407076245678),(650,139654017433774),(656,1914090322020401200),(665,1878068121400131634),(690,1720444884026613847),(691,1720444882952626235),(692,14610388828108989612090),(697,1044959372122824868),(699,1144052860663316666),(707,227057674731585),(708,1751936540138848260),(710,109960827248721),(722,307038147467718293181178486804),(724,572024230268035157),(725,77380661420849021262217422),(728,1153061708313116862),(729,126456656355462),(734,2150190460839210870385628521054212),(745,2804215883863232135172),(746,31435871731117794966093862),(747,67),(748,2810177),(749,193520556802065),(750,1823994134176776196),(751,3449113),(752,1842008532686258180),(753,9298280533713791295624),(754,15385147558008749203476),(755,1720444884832018526),(756,193520556761168),(757,3547445),(758,1265544484197122068),(759,1117016417478754461),(761,1720444883556876350),(762,3481873),(763,3547409),(767,2629652),(769,3514649),(770,3547417),(772,3350811),(773,3547421),(774,51681207664666),(775,3547423),(776,563003285574426677),(777,3252517),(779,3252519),(780,252559716987521837668862312452),(782,35738289045524),(783,2433032),(785,3547433),(786,175926223028271),(787,959367887847833733),(788,14942340130748496445506),(789,20804280358),(790,1842030525603495980),(792,60755311652698692363796612),(793,3547447),(795,1783483730447679532),(796,2547732),(798,29059178534),(801,139654688743550),(802,1148557009912299708),(803,227056332455986),(805,981901280825409620),(811,3547457),(812,3252551),(813,188029843808343),(814,1783483730447704105),(816,3252585),(817,3318087),(819,3911115110478942609412),(820,136903493484630),(821,1711436585126035507),(822,1144013267237773364),(823,5152180218659176697927289193275457),(826,20805312550),(827,1044959372659425413),(828,1585328098240086065),(830,136904701427878),(832,35738154868756),(834,3481959),(836,1148554259522642124),(837,37782842964560689389641781),(838,9445854485755792367785),(841,4161060884),(843,127558517104804),(844,963850593599782998),(846,436896998315671581),(847,9187528010580199375017),(848,1121523315909337272),(849,9076843046387409543207),(851,24092491814),(852,4612176960270029594628),(853,37480722203628425615786028),(855,136354073264332),(858,3984965147611575386129),(859,3481969),(860,20804280370),(862,32039744336098754963087380),(863,423386199433396274),(864,25703202866),(865,70126036420842894237401220),(866,1148541615004549255),(867,9445872513899875238061),(868,20804788277),(870,11400565266947464773652),(871,828761848581095571),(872,423388948346871828),(875,175930383802428),(876,109960826789897),(885,468400752277372936),(898,572017632325853249),(904,139652338819167),(906,77380661434359819607212218),(907,262470492295739762522475110406),(909,3837386685927465140231),(911,9408979025202364457129),(913,574472488588427835350440443989),(914,3911101603527680032821),(916,14942340133497879494722),(917,228704257720390),(920,169337474949173),(923,636377653938272567027515695273),(929,1387212592636117012),(935,1035926878865449012),(942,1540300898059345990),(947,4362510356),(954,693278461854829523738739359785),(959,89162190343223924555874370),(961,262468981064678267941168398340),(962,4685968444013859700798),(963,50583239688212),(965,77380587498732848208527522),(966,9445854497302006735029),(968,136349240836228),(970,9445881522749001416894),(972,572010485097603134),(978,2150098843603384418182525842767876),(986,12618969118932975935529),(993,123323420671528301392281666),(999,14647012054641986838534),(1004,517249969098023311461261407400700556984364),(1009,1139540463197888669),(1011,2150175605558518084890695901233196),(1013,2150158270771006118245676664365102),(1017,69824827531329),(1018,12618036870511105556559),(1019,6004316232610902849048475720794116),(1020,2892057),(1021,563003286044188725),(1022,63473212966840015650087928285933092908),(1023,1720444885033271358),(1024,2535563671855448907461402672087084),(1025,188022797295701),(1026,114860497212369227316109380),(1027,154487692648518),(1028,51682885550088),(1029,53332152991752),(1030,188022998622278),(1031,169330495422517),(1032,3383639),(1033,3383607),(1034,2547993),(1035,4161183764),(1036,5704761397),(1037,170982581968993),(1038,3416445),(1039,3121505),(1040,4612235516962065334364),(1041,572013784035156033),(1042,15053020599039849799746),(1043,2531348),(1044,154487692648530),(1045,194072325898302),(1046,188574767759422),(1047,188022797295667),(1048,20804255797),(1049,1153061709319864540),(1050,140754200355000),(1051,3383679),(1052,35738154827796),(1053,53332153114644),(1054,1387141674136125469),(1055,1387154319325175837),(1056,153933574111237),(1057,1148557009912430812),(1058,8707854093673433104436),(1059,1157564209166024768),(1060,1157562001754161216),(1061,136901277941812),(1062,12080283700),(1063,136902083248192),(1064,12885590080),(1065,1148557007965921468),(1066,869298643609600157),(1067,3121473),(1068,1157562001888608320),(1069,12655038448898946088998),(1070,1148557007965921461),(1071,2892119),(1072,4686022494356415168604),(1073,4686022490508124471376),(1074,141295700901952),(1075,56631359103055),(1076,414377900465356808),(1077,3416405),(1078,3579091739247865643028),(1079,3579091739247999860806),(1080,74357498236005668642955430),(1081,3514721),(1082,2892097),(1083,436900845264027665),(1084,2398355985748044693524),(1085,1878030185027371028),(1086,193520556793941),(1087,14094852773213029253207),(1088,1927609368179343420),(1089,1153061709319864508),(1090,66497856833789775383339156),(1091,1022420481855627428),(1092,1148557008301686972),(1093,2629943),(1094,176475777417254),(1095,846777897163235461),(1096,1711436584052219964),(1097,1112492474403037332),(1098,4605248180502201430216288426346504338872090628),(1099,169330495365156),(1100,136905774579798),(1101,9334921797192333541545),(1102,262470492037476332793191841836),(1103,846777897163399315),(1104,959370087072440467),(1105,8744747577974843482260),(1106,126455716831366),(1107,1035944471051493460),(1108,9445872513898734067869),(1109,210027525693534),(1110,175934678769712),(1111,3416373),(1112,1035945576267300947),(1113,1535760461839351828),(1114,25692699239112873404039188),(1115,1441220604597878829),(1116,3514709),(1117,1148557009912398008),(1118,9445854497302006636713),(1119,1540401515654209543),(1120,1117003218305556617),(1121,1148555905367113890),(1122,1819512527466643500),(1123,1148557008301629628),(1124,9445872513899069612189),(1125,1387155418031472676),(1126,9408979012005607678109),(1127,123323420585954960468557890),(1128,175926223011881),(1129,1022418282630906004),(1130,77380661420849018577494191),(1131,136354877218855),(1132,226503757905980),(1133,9445602261633180622909),(1134,9298023808193663434908),(1135,4685968442362645954608),(1136,563003285440184340),(1137,1044959372659728548),(1138,10921215642752396894246),(1139,3449175),(1140,1544804499364569182),(1141,175930383802416),(1142,9445881522749001547998),(1143,3137847),(1144,210562785665106),(1145,572024228724490305),(1146,3547144),(1147,8523522101),(1148,1135034664614461636),(1149,616563963369094323334083297414),(1150,1139514621721690274),(1151,3449129),(1152,53332488675413),(1153,4612235510914550038588),(1154,4612235510914415722556),(1155,27716370470),(1156,169328817643556),(1157,1878069772278399036),(1158,109960826855465),(1159,116558702747783),(1160,193522570109008),(1161,1139516821281816738),(1162,1139538264241840324),(1163,1139538264241840292),(1164,12544348966810663952413),(1165,170428463489062),(1166,13208422760010325221414),(1167,136354877743145),(1168,7379562389338262773813),(1169,115465624213968196417077286),(1170,109413085282471),(1171,3514711),(1172,20804255763),(1173,169880385634374),(1174,47834460635156),(1175,9335160511064878760114),(1176,12544222866021097578525),(1177,1531277205727518788),(1178,4612172460519632535612),(1179,1585336894333083733),(1180,436900847076171846),(1181,3579091739246523301948),(1182,4612235516959917588540),(1183,1860157076916592705),(1184,3579091735399373381661),(1185,4612172457770383466516),(1186,20804427838),(1187,50583239639060),(1188,846776247694557221),(1189,1153060607593251003),(1190,170980367065158),(1191,193520556802135),(1192,136903560699990),(1193,9408965512754617892927),(1194,391858252256002086),(1195,423386199231971366),(1196,210015244632161),(1197,1117003217700716560),(1198,981897982156210240),(1199,139654688579710),(1200,170427658084359),(1201,9408979023552426025150),(1202,193520556744781),(1203,18790817799),(1204,1711436586065338413),(1205,175933739245628),(1206,1585335794821406800),(1207,208924121587772),(1208,208915598762076),(1209,193520556818449),(1210,1153058409375654072),(1211,98966516178965),(1212,574472488588319747308102787092),(1213,1787965337157812228),(1214,114860497212360430753120276),(1215,11400650838089163833364),(1216,4612122914324513988628),(1217,1585326998728441905),(1218,9445602263833211363488),(1219,15200680126069894455316),(1220,14610298737421724516418),(1221,1711436584052072507),(1222,3481897),(1223,238048629981225),(1224,18790817809),(1225,851279847053607069),(1226,68725651284013),(1227,9482747976646218530880),(1228,4058752123909836505136),(1229,3984965147614998298672),(1230,130881604994736979389620253),(1231,3837138962656104972296),(1232,74960485212607560323203220),(1233,109961632456725),(1234,2531609),(1235,153937332477957),(1236,9150287690826989060125),(1237,50583239802900),(1238,619045283798338812550239895698),(1239,20605184100368234123130393486312914948),(1240,77380587498732848476881044),(1241,210015244607582),(1242,1148554809748234424),(1243,981897982156251301),(1244,175930249584699),(1245,1396143375027314697),(1246,1720444884026376251),(1247,9150490364358582894632),(1248,2891784),(1249,14905446628855839596585),(1250,981902380337037398),(1251,20805115954),(1252,210560839303228),(1253,35738289143828),(1254,1589840494832894014),(1255,1139547059999326365),(1256,1720506457818873950),(1257,69827377766438),(1258,2941239),(1259,122408425186410819356295234),(1260,4362387464),(1261,153934379515911),(1262,1720444885033402462),(1263,53332622835720),(1264,1139514621720789020),(1265,103366442524835),(1266,7121271974300132548756),(1267,123323420585954960334340162),(1268,35738289143858),(1269,7859209291242790887558),(1270,74357498236005667501834374),(1271,572010484829003824),(1272,56629211299881),(1273,53332153114677),(1274,10920940892388331913233),(1275,572017632325673008),(1276,9298167887641705095221),(1277,21475369001),(1278,51509735027119074660946957828498800644),(1279,193520556703823),(1280,14020088513050138124341),(1281,1720444883556900929),(1282,553996086789505111),(1283,4612122919274464075836),(1284,127006747828393),(1285,436896998315532338),(1286,136905037242564),(1287,136904700698693),(1288,126039704213774038393856060),(1289,1148557007496159389),(1290,136905171460193),(1291,50583374045204),(1292,10810269458237556883522),(1293,1148557009912316094),(1294,436900847076204631),(1295,53332488708183),(1296,68725987041367),(1297,1126036811544150194),(1298,169328817643540),(1299,1044959372659425429),(1300,3547156),(1301,29058834485),(1302,18790916125),(1303,9187307303958666838152),(1304,1531277205324726301),(1305,1544804497686716481),(1306,1441220604597878837),(1307,50583374045237),(1308,18791178293),(1309,1540401503171960870),(1310,76473745614130075439399093),(1311,53332488675410),(1312,9408884439714182586569),(1313,9445881514501254799550),(1314,46733606690845),(1315,1720513054888542302),(1316,9445872513898734166173),(1317,1783483730917580844),(1318,140204712665261),(1319,20805312562),(1320,175926223028241),(1321,9335178538108174377117),(1322,572010485298987073),(1323,9187347846801680384148),(1324,22885687349),(1325,1445708812404686877),(1326,1878068121400131637),(1327,238048629997616),(1328,29059178549),(1329,77379554490089513994952861),(1330,9408911461862038323398),(1331,5704785973),(1332,633901773896568260375270129685),(1333,8744680027829260558468),(1334,1878139039900123186),(1335,8707908162161353261224),(1336,1148554809747972277),(1337,139654620438613),(1338,136905774579808),(1339,170432825663541),(1340,138554371571901),(1341,1720444884832075841),(1342,110513804173376),(1343,4686036005155297280085),(1344,12876304794493026664514),(1345,15385147560759206117436),(1346,227055460081726),(1347,170980367065173),(1348,68725987008597),(1349,153934379515921),(1350,950360688592978068),(1351,14093884498193163231319),(1352,19931742246),(1353,14093884498193632993367),(1354,1139538264241643693),(1355,123314344747336099095494722),(1356,1076477972109123718),(1357,609136625549358436973267959942),(1358,990909030104375444),(1359,235851754471511),(1360,9335178538108174434461),(1361,1130524467044843668),(1362,20605184100368234344513846969725632540),(1363,1022661794320878134327400349737),(1364,1153060607526084765),(1365,9445800424966601416864),(1366,227055460081702),(1367,76171514132194375289446569),(1368,544758000333999643855835906182),(1369,462804790350056342200316504162916678811652),(1370,20804059155),(1371,732948758678933967724783665156),(1372,1116978477884252253),(1373,27717001303),(1374,1148557009912447198),(1375,77380661308244735383117984),(1376,9482766000938252165184),(1377,188022595969106),(1378,30830486412040401280090116),(1379,2576128491667288936085707345477676),(1380,1022438075987951764),(1381,193520556818509),(1382,3136239260595290284082),(1383,19948751844240868136501252),(1384,463918595878305799),(1385,136905774579814),(1386,51682885672989),(1387,1008926177124515936),(1388,262470492037476332790507159556),(1389,14906410421716555104297),(1390,15238406781248694181926),(1391,15976740414958695407654),(1392,119687567288493311217205314),(1393,1819512527936544812),(1394,69824827531284),(1395,262474119257666047147430658054),(1396,170431215026217),(1397,1135030259721953367),(1398,11363433064927097757716),(1399,9335119953376042066052),(1400,13577290084189959888937),(1401,309517956961044677848063229998),(1402,28790136861),(1403,17614238573116594265121260835787153428),(1404,10920940892388331929617),(1405,1540401502702059582),(1406,1121520016099434630),(1407,6235476935654773530689),(1408,51682885673013),(1409,1387155418031431709),(1410,15089914069593136472110),(1411,20771337592410081520240230993746149422),(1412,1319612968828518444),(1413,1711436585126027349),(1414,1112492474403037348),(1415,1135026966690889852),(1416,981897982156111924),(1417,139644487065687),(1418,77380587633858429484122274),(1419,1008905279020638229),(1420,101167217795220),(1422,71637415024765417651994760),(1423,9371648620262064889941),(1424,60755643707609416497119368),(1425,1842018981268070406),(1426,1315084628981489668),(1428,628947897455209185316324098214),(1429,136349911523349),(1431,1008892084881104917),(1434,1153058409308160169),(1436,47834460618772),(1437,31435871780660140451610662),(1438,1116978477884170325),(1439,1116978475669561426),(1440,572010484829167681),(1441,76473708526965696317890622),(1444,1062255322732177630015609389076),(1445,11474352243242302980116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596745,get4 s2596745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c4578b031189 0x20642fe8729052a 0x98c3838a2d0822 0x27c3c78579146e) (w 0x10460bf825e84c7 0x27c1af82630461 0x101c4d54729806a 0x27c41d87289607)) (q (w 0x1fcc3ea4729806a 0x16dc2e185791092 0x2c4a3f9c35f0e52 0xd7c39487f30b6e) (w 0x165a1afc0351602 0x8f434047f384fe 0xb6459c46818b2e 0x165c081853d092a))) (q (q (w 0x1b3411e84cf112e 0x27c2eb842b0e4a 0x2bda392ca450e16 0x2c0404f85d70712) (w 0x212439287d49093 0x119e21984668e4b 0x291622488f112b1 0x4740278103145d)) (q (w 0x17ac10880bf112e 0xedc34386330c0a 0x28be0ec809f0712 0x22ea57bc4d31175) (w 0x28bc23687110d3e 0x291a34fc3b3073e 0x8f40bf85970a0a 0x17ac36f880f112e)))) (q (q (q (w 0xfec2018687124e 0x1b441db829707f2 0x27c1c484490d7e 0x17ac398450583b2) (w 0xedc1fc86870b2e 0x2c4e04f83890da2 0x16bc58dc2831031 0x15ac2a58b13087e)) (q (w 0x1b7c4e88032964f 0x249c29e855d0996 0x14141db8b130ee2 0x874593877b0892) (w 0x1a7e1c485d70d3e 0x274601a845b145d 0x2bde1eb8af70fa9 0x16bc476847f08dd))) (q (q (w 0x1c642b5854b04ca 0x1da41af83d50f56 0xe7c4e88af707aa 0x28bc21f869f0766) (w 0x1da2132c03506be 0x1a7c237c76f07aa 0xd4132821d06be 0x3ce08380f284cb)) (q (w 0x1f2a0d2c1a50f15 0x9dc550469f906a 0x1afe14f86be93a3 0x261628789850965) (w 0xa82517c6e11245 0x2bde2d78aa1949a 0x15ac2d6836b0f29 0x16bc11a854886d7))))) (q (q (q (q (w 0x25740ba83eb07da 0x220c25a859709e2 0x16b62a5856b0e26 0x5d42b781e30601) (w 0x27b213dc9e304f6 0x19c42c43019532 0x2a664bd865c92bb 0x165a4aec57912b9)) (q (w 0x249c1fc86df148e 0xf5a523c8030da2 0x27c35e4b2d899a 0x181409f80be9663) (w 0x1b344ab8687112e 0x27c1c481d91006 0xbb408e867c9667 0x2fc55385fa966f))) (q (q (w 0x225c082813f0c5a 0x1b3414b829d0422 0xe240ec8b311696 0x9ea082cb33013e) (w 0x9c40788383039e 0x494486815084f7 0x1afa0a8c6d90f42 0x264572438388b6)) (q (w 0x1d8c1388a568d7f 0x25da486c5410ad6 0x2c42553c27704e2 0x25dc150842106d6) (w 0x82a5a2c7630e1e 0x2d1410c878d091a 0x165c2ca834f09e2 0x2a9c045890d0b8a)))) (q (q (q (w 0x1714596878c8b2b 0x2a9e1f58b10921b 0x27cc03385951075 0x295c045883a9623) (w 0x152c4f9876304e2 0x2cb60338b110a76 0x1f7c33e82ed1259 0x8443ca811d024a)) (q (w 0xa0c5998b4b087e 0x17140ec85d71662 0x542599c09f00ce 0x1e3413d83d50986) (w 0x17143ea87630432 0x1e5421f8ad482a3 0x1c3c4e882a10dea 0x9ee2b585c50eae))) (q (q (w 0x2434185c47f0615 0x86413889e310ba 0x16540a88a4d04f6 0x2cb403383b3073e) (w 0x2d2c10841519666 0x29d40a8447f83b2 0x22220a8cb2d00ce 0xe241d283f90e62)) (q (w 0x2f42fe886b115e 0x15ac4e886f30132 0xc2c42e45958e7e 0x1cfc2ca87330432) (w 0x2cb40a887490e1a 0x16b20a8c26500ce 0x2854285850d04fe 0x11ba185c7130912)))))) (q (q (q (q (q (w 0x12da37ac15113e6 0x29a408e846706d2 0x1684295855d12ae 0x130c2448a1509f2) (w 0x112404c86f70712 0x1dc409289228b43 0x13cc36f86a50b42 0x54413287350892)) (q (w 0x13cc0a8846e89e7 0x1dc4264803289e7 0x1da427c84fb0a7a 0x27841fc8a471152) (w 0x112458186d10dee 0x1d2c279846f0712 0xc62279c1510dea 0xb6402786e306fa))) (q (q (w 0xe8c55b8991099a 0x21ac4c686030ed2 0x18ec31f864105da 0x177410985d50c2a) (w 0xc2c3b8871b024a 0x1d9413287350712 0x1bd41fc8091013a 0x1bdc233836b0506)) (q (w 0x1dec2b58a690132 0x11bc41d815109e6 0xdc44d7430b82a2 0xc2e4ae830a88cf) (w 0x255c401852b11d1 0x152c3bd83890892 0x1cd42a68771024a 0x13ce0a8830b04ca)))) (q (q (q (w 0x1bda23fc09f08fd 0x1d2c46485a18d7e 0x13cc423876f08fe 0x15343bd8771024a) (w 0x1d9418585350a96 0x54613281510e6a 0x200c49386df1365 0x2c9c3f442658892)) (q (w 0x5443b985c504ca 0x994486875a84cb 0x5443b983b3073e 0x26ec44b426588da) (w 0x17ec317863b017e 0x1d040ec86470a66 0x27c26c84db043a 0x1f341ea87a28617))) (q (q (w 0x1fa2132c15104ca 0x135c132854b0b52 0x7c20a8c15109b6 0x2c9c3a540f381e6) (w 0x14342d688fd04cb 0x1c4c2448a150a16 0x12f445e826489af 0x12fc39a426582a2)) (q (w 0x1dec26b877104ca 0x15e4588806710b2 0x4141df426582a2 0xf5439c41058bae) (w 0x1e34082873f077f 0x994423855b043a 0x1cca082c151097a 0x225a26bc7490b2a))))) (q (q (q (q (w 0x27c23f86cd0282 0x87408284d70bae 0x12f4423855b0f1a 0x9ea0a0c15104ca) (w 0x1e340a08763149a 0x54425e8265108e 0x416132846f020a 0x12fc0a0c06715a5)) (q (w 0x127452e872a84cb 0x20c4108859f0942 0x27c0ec8b131696 0x87413287490e66) (w 0x152c29a83890432 0x9ee0a085c50bae 0x2d2c10884a11259 0x5042eb809f03b2))) (q (q (w 0x1cfa0a0c151020a 0x135e39c83d51076 0x1ccc13882050116 0x29143ab44f38a76) (w 0x1d8c3a7875107aa 0x226c2a6854b0712 0x504279c53b09e6 0x4140a8827b04ca)) (q (w 0x9960c7811a8283 0x86c3a5850508dd 0x5442ab84bf0e6a 0x1dc42a5877b0bae) (w 0x9ee08281410a9a 0x15343b884bf02a1 0x2ea237c1050282 0x6a4103804f0116)))) (q (q (q (w 0x18144f9874b0226 0x1dbc22488030d0e 0x11bc39a876907aa 0x152c0a0877b04f6) (w 0x54425e81050a76 0x416185875a8177 0xe242a689750f1a 0xe2410c81048283)) (q (w 0x84425083b8820b 0x76452e863b0cfe 0x12fc279427b8712 0x1f5c082855b04f6) (w 0x13643b985c50282 0x54425e80bb09b6 0xd3c1f586ae8177 0x1434489888310a6))) (q (q (w 0xa843ca835106d6 0x2192082c72d149a 0x48c4ab414180ce 0x4162a8810482a3) (w 0x125213dc1d90705 0x1fba185c49115de 0x46424a4105820a 0x14341a8446f85c6)) (q (w 0x12da1a8caa11226 0x112c13144d99652 0x1f6c033810484c7 0x85c0a941058176) (w 0x9dc4bb8ae482a7 0x50408244db84e2 0x13bc44141058af2 0x1d7c092847e89e7))))))) (q (q (q (q (q (q (w 0x11fe05d878f0fc2 0x494401863d0d0d 0x22c0cb8b2a8a0b 0x116c2824197873e) (w 0x2cac46683d88a0b 0xfe436883b3073e 0x112c3e8453390ba 0x65e21f83b3032e)) (q (w 0xe9433d8adf0ce5 0x165630180bc8aaf 0x13e42d882830d25 0x14cc21f81970aae) (w 0x21741fc84bf0712 0x11fc28287ef024a 0x29b42cb41978176 0x255c1fc867f093a))) (q (q (w 0xe240ec86d11006 0x2ec3f08729013e 0x54c3af447f88b6 0x65c3a2847f02a7) (w 0x98c589447f8176 0x15ac0a982638fc2 0x65c3a2847f0fde 0x15e40a041538176)) (q (w 0x2ec3d3810502a6 0x1fbc2b58262820b 0x2ec138875f09b6 0x25043e84141820a) (w 0x1d7c0a085c71582 0x41413b82710e0e 0x121a082c0bb0712 0x50600b800d0026)))) (q (q (q (w 0x54e44b8b25101d 0x28b20cbc9a503e9 0xb7c48a42638c0a 0x2ec082877688ff) (w 0x41610f89748177 0x61e53781870925 0x2222235c11d08d5 0x27cc3af44878856)) (q (w 0x2da26dc7d1093b 0x299c05d40b78ade 0x13bc21985928a0b 0x12d455385968a67) (w 0xa0c11e8a1b06d6 0x152c2b582b3056a 0x1d8c0e285ff0b27 0x167e05d85050e66))) (q (q (w 0x26ba2d4c3d50ead 0x11e41fd837112ce 0x177c439896508ea 0x164c04e86510caa) (w 0x7143a6875b0af2 0x1d8c399844b0176 0x1d442d4859f0a0a 0x7144f745938a0a)) (q (w 0x1d442c985a90176 0x19b22c9c5050e66 0x164e28285930b6e 0x166a082c4c30209) (w 0x2de13f8597016e 0x1c2cfc2eb0615 0x16b621580b68b53 0xd5224ec5930939))))) (q (q (q (q (w 0xb7c219838100da 0x10ac340435589de 0x2ec3e885b90ad6 0x175415687068bab) (w 0x2ec0e2875f093a 0x27c2c987ef0e8a 0x1d7c13d85930ebe 0xfc406542ad8b26)) (q (w 0x21c1f9839c87e3 0xf8e2be83e2810f 0x1e0a1f9c2191479 0xe3c56142cd859a) (w 0xb2616485d2893b 0x2c822bec2cb1589 0xb2c57345d3842e 0x17fe26a8af28bab))) (q (q (w 0x4ba2dec2cb0b79 0xb2c090412f8006 0xb2e1668ab28243 0x2c41058431091d) (w 0xfe44d5448f84fa 0x19b611e88388c7b 0xb6c59c46818176 0xf455a85d50afa)) (q (w 0x204c33e89ed023a 0x111c22085fb05da 0x1f5411880bd125a 0x126c3d587e907aa) (w 0xb6e24484c30a9a 0x3419982d313d9 0x2aa42998013002e 0x8d40ba42d38912)))) (q (q (q (w 0xfb43ca8a2301fe 0x12d42cb843707d6 0x14342db856b0a9a 0x1a042618489021a) (w 0x130c2448a95073e 0x12d420c814081ff 0xf5438c88fd1112 0x14340e282d301fe)) (q (w 0x15ac2db810d0a16 0x2ec261848905b6 0x18f411740ff8a9a 0x164c07f84d685a7) (w 0x259402a889481ff 0x263434d8ab5029a 0x17ec30086051026 0x1f5411880bd0882))) (q (q (w 0x12fc09287e90712 0x1eac05d83d5038a 0xb6e2eb87df0e92 0x2af43ca81af05a5) (w 0xe243938231087e 0xb4e2db856b0a96 0x17ec3ca88130ce9 0x18f611880bd087e)) (q (w 0x155c21f84f91579 0x12fc09283890da2 0x8c421f87148aaf 0x155c1fc859704d2) (w 0x152c05d82a905a6 0xb6c26b85b70ad6 0x17ca07fc59301fe 0x3fa10ac4fb042a)))))) (q (q (q (q (q (w 0x1e8c57f40ff80ce 0xb4e323884884d3 0x1d8a16dca670ead 0x47431e87e90e4a) (w 0x24b424482ed096e 0x3fc265854d0176 0x1d8c42487d489af 0x135c2abc5b70fd2)) (q (w 0x76416944d78176 0x128401a42d38712 0x1d6c3ac854b0c7a 0x24b42fd82d30ec6) (w 0x2ec16d80bb017a 0x3fc26b80bb0aae 0x12f4269826885a7 0xf54533875084d3))) (q (q (w 0xb4e57282d30176 0x81a16dc13d0981 0x75c02f80630cde 0x128410881a90226) (w 0x2594570866105b6 0x17ec30288130d36 0x175c05e892d0462 0x1f540f587e9006a)) (q (w 0x1c7c10d87ab07aa 0x3fc05d826905a6 0xbe617c831885b7 0x6a402f806304c1) (w 0x86c134871f07aa 0x9e2130c0bb1682 0x2d04130879f0b86 0xb4c16d80bb073e)))) (q (q (q (w 0x98626d80ff81fe 0x98423685a51601 0x2ec07f85790ebe 0xb4e091857c84c3) (w 0x12a216dc0ff14e5 0xe6c34344a993aa 0x2ec0e28389076e 0x135e25f81488737)) (q (w 0xe6e3a2844b0735 0x222226dc9070bf5 0xe2459f83f91686 0x984145856b1192) (w 0x20ec16d87d10b72 0x7c207fc0bb01fe 0x14bc4aa4261820e 0x188c3fb42db9676))) (q (q (w 0x100c30a869b1336 0x16f42ee896506e6 0x1f52297c2db05e6 0x1a3c467455780ce) (w 0xedc06f881107f6 0x18144b345a58712 0xedc2d286871646 0x217c4b245f38712)) (q (w 0x2c8c2be831f0772 0x1856048809d0712 0x259c4f683a10bf5 0x2b4c2448615007a) (w 0x110422383890fbe 0x175c3a487e90be6 0x49425f852e8743 0x190c2f984410742))))) (q (q (q (q (w 0x2d043a487e9038a 0x2ec1c4809d0122 0x164c2ab85d703d6 0xc621d0ca7301fe) (w 0x28fa297c0c1009e 0xe242abc8a907f2 0x17ca30ac5b70ad6 0x185422580990e06)) (q (w 0xe8415680ff0bae 0x16dc2a587148be7 0x2642ab86f28c2b 0xab42b580ff0712) (w 0x155e2f983a10b6e 0x1161bb804514a1 0xa2c41785d90565 0x8222ecca0b0896))) (q (q (w 0x2ab40eb861b11ca 0x7142ec45f392ae 0xe6e2ab839a8c7b 0x1224261850b0219) (w 0x5240f18948821b 0x18fc21f898d0c2a 0x49425f82130be6 0xdac141810d0f96)) (q (w 0x9f4554853315ae 0x15ac0458389165e 0x71415485b70a96 0x1cfc07f82ad0176) (w 0xab61d0839b0fa2 0xab42368067095d 0x15ac52989a28737 0x3fc2c9839b07aa)))) (q (q (q (w 0x23cc3f7439b855a 0x9f445484870aba 0x27c21580bb0ebe 0xab407f83891656) (w 0x16e453943a18736 0xab61cd82ad0742 0xe6e1598a850c99 0x204c40885df117d)) (q (w 0x11ca1d0c64d0ca2 0x17c4062805900ea 0xfc4bd85890c0e 0x30431580eb01d2) (w 0x17ec34786330c1e 0xedc54281df0d0e 0x4f41c4828b1416 0x112c05d8977019a))) (q (q (w 0x1d34048809d162e 0x16607f809f055a 0x117436280170031 0x152c38a84ef08c2) (w 0x170c2bc8763108a 0x1c3c2d6806702de 0x170c05d82a9013e 0x3fc4bb80590856)) (q (w 0x16645d87aa8033 0xb4203ac0bb04d2 0x1b3c0d482e300be 0x22c10d8b1904ea) (w 0x6405d826901fe 0x2d0403a40eb855a 0x6410d80eb0f3e 0x1a3203ac0bb055a)))))))) (q (q (q (q (q (q (q (w 0x641cf80750b86 0x6ec3164019855a 0x16940ef80758382 0x1e3c2258a0b0bb2) (w 0x1f4400c87e10176 0x14143af40bb8032 0x121c53940eb8032 0x6407f8b2b04fa)) (q (w 0x253a00cc0eb0176 0x252c0ba40bb87f2 0x14f42cb40eb91fa 0x1e6c1e8879e81ff) (w 0x20a405e42698f4e 0xab641381f084eb 0xe4413a41dd83ba 0x11ce40380bc84eb))) (q (q (w 0x14163db83d50f5d 0x1412299c3cf0f4d 0x1fe405e450587a6 0x112c2c4c4790aaf) (w 0x16961a888528b27 0x73e16181cf0f15 0x253a2dcc3cf0fa1 0x1b1c41945d98ff2)) (q (w 0x178441245f18ad6 0x181e1ae857c8be7 0x185624484c511c5 0x69616081a5058d) (w 0x206099845b0101 0x1fba099c5d90179 0xf9441242c786da 0x107421686ae86db)))) (q (q (q (w 0x8742e28b348bb3 0x108c21586fa8c8f 0x90412888c48cdf 0x91412b88c48483) (w 0x19d61c8861884a3 0x1d74556846b10fd 0x1ddc1e8876a88d7 0xedc14e86748d03)) (q (w 0x175c4088a85155a 0x7d40bc82b48ceb 0x20dc235468d8496 0x2142235c4491022) (w 0x2cd235fc0190ece 0x2aec2fd46c5843a 0xa0c40b46c7817a 0x16942ec86cd86d6))) (q (q (w 0x1b1c43287ef0aa2 0xaa4323872d0f6e 0x1b1e00c85790d7e 0x2132367c28b0549) (w 0x1eda363c0190d8e 0x1e7a368c0190a66 0xe4407946e387a6 0x175c2248297076e)) (q (w 0x3ce0ec82110246 0x15442d2836b0bb1 0xa0c07988650fde 0x22bc40988111062) (w 0xaa42bc85fd0bf6 0x643db872d0fc2 0x1d1436887d1017a 0x9a2368c6bf0d8e))))) (q (q (q (q (w 0x1b441ea846d0032 0x11244d980f284d3 0x13d627a873a81e7 0x2a12282c5050f3d) (w 0x204c408883701e6 0x2f42fe85fb115e 0x10b40a040f38892 0x1eac2d2836b083a)) (q (w 0x17142a683d30e32 0x11fc1f5864a8de7 0x16941b58a1b0912 0x1c743cd87bb0992) (w 0x204c41882830de6 0x141407980bd0bf6 0x1534363801909ea 0x9a435f86d10b8a))) (q (q (w 0x9a659b83ba81e7 0x213235fc3d30ea1 0xeea079c01901e6 0x185c09746c78086) (w 0x1fca30bc6370bba 0x4c18346d18862 0xb9425b84b306d2 0x15bc2b683b10072)) (q (w 0x131c24485350a7e 0xb42211c423079e 0xb941998013002e 0x1042be44c785d2) (w 0x165c27884228a6b 0x3bc0d244238fc6 0x1e42fb869a8deb 0x190449380808bef)))) (q (q (q (w 0x20653b86330dc2 0x108a381c75f0eee 0x108e21882770b8e 0x20b431986e1058d) (w 0xa7c224859d1062 0xecc21182c78fa2 0x1bd2211c0190f6e 0xb1c2e3c2770b8e)) (q (w 0x6439687b70862 0x22c38384230442 0x88607980970e06 0x204455686c70ce9) (w 0x886110875e858f 0x8841e880190a09 0x28cc47782a28847 0x1416224828d14ee))) (q (q (w 0x141400c8647109d 0x2ab4169875c8ceb 0x2852169c4491022 0x3b40e782a7035e) (w 0xb4c2fd89910dca 0xec41a4814106ae 0x165c29f856f0ada 0x1c6437c843104ee)) (q (w 0x213c2e283d309ea 0x6421185050cea 0x8842ce808b0936 0x3cc047809b012e) (w 0x191c0408680854f 0x261432540818032 0x15b426185ad09de 0x27443f180ef01fe)))))) (q (q (q (q (q (w 0x19bc040810504ee 0x8842a687af0b86 0x3cc04b86fb0e3a 0x2da040c2a70032) (w 0x3fc0e78033035e 0x2ec07682770b8a 0x17ec34789910dce 0x1cec3cd84c908d6)) (q (w 0x204282876b0c8e 0xa9c37d871d0442 0xce07980970032 0xcc11080191095) (w 0x1edc29987d08067 0xdc42be40818032 0x41601987ee81ff 0x14d20e7c0970e0d))) (q (q (w 0x8861db83b9088e 0x3fa153c4311539 0x203406084790082 0x2b3c020880c81ff) (w 0x17ec0e289270182 0x21dc542839b0c82 0x764225828b0d72 0x73c509878f0eee)) (q (w 0x3cc047809b020a 0x10423340818102 0x253c06084791596 0x1eda082c80d093a) (w 0x412040c0190102 0xecc3f487970e22 0x416301892710e6 0x1ae414186f30ef5)))) (q (q (q (w 0x76408286411062 0x26c01985790faa 0x416079808107a2 0x23ea0e7c6cf0edd) (w 0x87c36880390022 0x130c50a89750a1a 0x17c450983d30912 0x16dc218859704d6)) (q (w 0x165c11e81cf0ad6 0xf4c37c84311426 0xf44082856b0b6e 0x20407980970766) (w 0x8f4367876a8073 0x15ac00c848713a2 0x9cc21085a4820b 0x20c435c82830ed6))) (q (q (w 0x76400c871d0766 0x249c43980fe839f 0x112c0e786410c06 0x1bec2db81050f5e) (w 0x126c00c80390f76 0x23c04d80970066 0xce040854d01e6 0x643a986bf0ebe)) (q (w 0xe3c1db40398066 0x3ce1c883b68103 0xdaa07fc40b1139 0x269451241059542) (w 0x17b405e41cf817a 0x9ce0ec809704d7 0xb4e4188af50c81 0xd260ec894d0d71))))) (q (q (q (q (w 0x15221d8c813127d 0x87420a44238726 0xb4e14f82d288cf 0x121e2fd8811105d) (w 0x29220cbc1970185 0x2ab40b845058862 0x84429684a882e3 0x271c25b44a992aa)) (q (w 0xb6c29884a88a6b 0x12a62618a7085b7 0xb6a29fc50d1429 0xc0c25d456f824a) (w 0xb52181c50f026e 0x12fc3d043338666 0x102e205847a8977 0xa8a0dac1b50565))) (q (q (w 0xa8e14f882d064e 0xc9e1d8868f129d 0xa8a148c2910369 0x70457142a388b6) (w 0x102a22dc2b50562 0x2a0420b440b86e6 0x16b602a8840882f 0x21fa2f6c9b30fd1)) (q (w 0x17c641b881109f6 0x2a72337c0550299 0x209233ac54903fa 0x1a0623c847507fe) (w 0x116c12082890c49 0xfc4bd42418c52 0x14d6176853488b7 0x1782312c40b0481)))) (q (q (q (w 0x174a363c09b011e 0xb8418c46d180ca 0x13440d446f389a2 0x1c0e26888e28deb) (w 0xeea386c08f04e9 0x71c4fa470f85e6 0x18b441284768e27 0x47e08f87a488ef)) (q (w 0x12c215bc28b056d 0x2d2238ac4b3124a 0x246238dc6031172 0x1d52050c0a11166) (w 0x192a392c7530032 0x169a393c9c50032 0x9ca394c44d0a02 0x7405e472b84b6))) (q (q (w 0xbcc16d472d8182 0x90c56342db825a 0x1cb42f0473184a6 0x194440985df1252) (w 0x1dc23c47338c9a 0x2a142fd868f0182 0x1cb422d80c080ef 0x18cc30289290426)) (q (w 0x111c18f83750d36 0x6e431b862d00ee 0xac415982530486 0xfc56c40779442) (w 0x111c39680c106ea 0x177c43989290426 0x194432a8813150a 0x1de51080770c9a))))))) (q (q (q (q (q (q (w 0x166c2cc856b0b9d 0xdd626184948373 0x116e07788550581 0x285a2ccc02d0955) (w 0x4454d47358826 0x13da07ec10101fa 0x3ec34b474185ca 0x1a5e24984f70202)) (q (w 0xcc651a83310c99 0x40407d81690d2d 0x1a5e092821082d3 0x17fa3a5c2971379) (w 0x20dc4ac474d853a 0x5a626681688e9f 0x1c7400c83cd0d31 0x7144cf469991c6))) (q (q (w 0x2c00a86988e3b 0x133408080fb0022 0xaca07dc71902d2 0xfd432641019116) (w 0xfd60e482b482d3 0x5400580fb0f21 0x10042c1400b8022 0x561298ae28023)) (q (w 0xca40a083cd0f21 0x3ee005832f0646 0x15fa34cc87d13cd 0x2742ee475389ce) (w 0x6b428a47598122 0x28ba3adc4b70962 0x1d8e31f86330d0a 0xb5c3c884cd11f1)))) (q (q (q (w 0x2ec54e42d785a2 0x5041e987908177 0x2c1918329065e 0x1c9c16b81408ecb) (w 0xc8c19780fb0eca 0x221207dc00b0652 0xb5e4518497031e 0x108a191c5290771)) (q (w 0xa8c3f7432f8ae2 0xe061c083188847 0x175c49488310009 0xe24495880e892f) (w 0x161442b88d08ecb 0x1e0e1e987ba8ecf 0x7cc29585310271 0x96c050413992fe))) (q (q (w 0x641c487f10143 0x4bc3bf80f283e7 0x6420287f0825f 0x53e30f814e8eff) (w 0x17ea30fc40908f5 0x257c3f743b18762 0x76434b478b8f76 0x24244d280c08f2b)) (q (w 0x135e0e284d68f2f 0x1e9604b825b03e9 0x17523efc247023d 0x2b841bc47e386ba) (w 0x142428f852309ce 0x198c32c86b10ce2 0x4940a1835d05ea 0xe4455a819f0772))))) (q (q (q (q (w 0x144002849701e6 0xd6c17a414380aa 0xdd217ac3b70772 0x9c453c435b8912) (w 0x1a6c4ce869086eb 0x125e04c859486f3 0x14260ec809710f1 0x1d441e689010ea9)) (q (w 0x11b41cf83d9080a 0xa444eb88c487b3 0x148e50288608523 0x204455686a30775) (w 0x196610f855a8777 0x1afc39283cd0ea1 0x1d8c51d46638ec2 0x19c609284bf10b6))) (q (q (w 0x124c24a834b0b31 0x21c0444599822a 0x1a8e0ef811e8113 0x14c44b3812309b5) (w 0x1afe0e38af88d63 0x137622484dd0ffd 0x1c0a392c55708f5 0xfe41934755822a)) (q (w 0x1fce3fa889c8ec7 0x1fd62ed887507e9 0x412012c0250ccd 0x154c57b41058aa6) (w 0x16ec08247f78b76 0x2160428548820b 0x122426281ad096d 0x144428a855505f6)))) (q (q (q (w 0x27416683a2835b 0x144659180bc85f7 0x2a61ca80a91539 0x2c1a3ffc5710b55) (w 0x26e415982b5051e 0x8bc0d788ec900f 0x1bf20d7c56b0b5e 0xcf4164422f812e)) (q (w 0x1bea414c3a7074a 0xb42416c76b04aa 0x3ea168c4950cee 0x24ba168c2d10232) (w 0x3744684397872e 0x56608b815881bb 0xcbe285832f0025 0x2b605380ad01f5))) (q (q (w 0x1f1233bc4c70921 0xd6a41dc7b70032 0x1224263867714d6 0xd3450644c78986) (w 0x5bc2bb434d86a6 0x140c39846778472 0x195c19f86df055e 0x157c343867f124e)) (q (w 0x61611381848a07 0x46410281e501f5 0x2c15047318416 0xbee17d83a89083) (w 0x1602422c227041d 0x5f612982af02fa 0x8ee1c4823b0425 0x612157c42b0b8d)))))) (q (q (q (q (q (w 0x23c0ee418589aa 0xce619c8aa483bb 0x1d82215c0990e69 0x25c401245c7813e) (w 0x1d82012c3a3074a 0x1704531427b84f6 0x211e00680fa8e6b 0x122450481130d85)) (q (w 0x212603387f08d87 0x179a425c16711b9 0x20f2427c44911e2 0xb8c24a483d84b6) (w 0x8a442242e3898a 0x122426288708453 0xd3c47c48458aaa 0xa344e48a7a90ab))) (q (q (w 0x104c4d18a1690af 0x4943f1485b819a 0xee41db840f0802 0x20441d289610422) (w 0x17f42fd886b1026 0x217e04f81d90712 0x494176867d0f41 0x204410883b9023a)) (q (w 0x21c60ec83891026 0x20a409f8b4b1569 0x21c43178673112e 0x217c4ed80bf00aa) (w 0xe243be87a3013e 0xeda414c0190f52 0x1a823f1c3b90fc6 0x83c14587690432)))) (q (q (q (w 0x1d4410881250f42 0xe7c1eb87a71052 0x2a243d4485f8766 0x1be2438c79f0032) (w 0x1ea438c81d110b6 0xe0c3d541d18032 0xa2c3b4821d03a2 0x217c39c87a710e2)) (q (w 0x172413c41d1841e 0xee21c1c7a7073e 0x1f6250849f00fa 0x140c19f819b0fd5) (w 0x114c22b828d0cfe 0x2744a1419b89be 0x17542be84e7081e 0x1f40cd83b90086))) (q (q (w 0x137c109845708a6 0x1eac1c18769051a 0xd410d84bd136a 0x1ea41c4877d0f46) (w 0x7840ef852b0032 0x7440ec87a70ea2 0x2b6c00a82b280fb 0x259c05e87591386)) (q (w 0x1d4a00ac6050cae 0x2b2424a419b867a 0x7ba0e8c11505d2 0xba60ec820f11b6) (w 0x230a1c1c3d50f51 0x16c40bb84538a1a 0x86441a44578b5e 0x1286251887e893f))))) (q (q (q (q (w 0x1c5a251c3830fd9 0x111c05e896712ca 0x171c11844df8882 0x18f43f6877914e2) (w 0x1d1c25187d30896 0x2a1c3154503897a 0x128c57545c78896 0x140e28188488bab)) (q (w 0x128c3e98b410ef1 0x1c1f047178fe2 0x1d6c4f683210e33 0x4fc44b47538912) (w 0x1a1c30285eb017e 0xe2404f880312ae 0x209428e413f83b2 0x21ac35b83a701ea))) (q (q (w 0xf7c401867f0d06 0xb64272834b161e 0x12241ad849309f2 0x40c08684c3142a) (w 0x140c3f687930fca 0x1d1c0ec838902a2 0xb721a5c4a30fa6 0xf8c2b483a3063a)) (q (w 0x21ac07c8a5d045a 0x28c049897b0cbe 0x17ac0f681f101ea 0x5443c986870cfe) (w 0xd2c3a381d90712 0x175440187dd0fe2 0x255a049c76104f6 0x76409280a38896)))) (q (q (q (w 0x1d1c1c484a30fa6 0x233a049c7610126 0x24434780510bc2 0x20441fd88f5013a) (w 0x200c06f82310d0e 0x1a3c26f40f58712 0x3e634388110c0a 0x2f406080910441)) (q (w 0x22720a8c389134e 0x89c141828908ae 0x1a6c46882b312ca 0x54430186050caa) (w 0x10fc223844101f2 0x1e4c3f281c501ea 0x1fb43ee854d0e5e 0x1c5c25187d30e8e))) (q (q (w 0x127c3bc40f58552 0x1fb43ee809301ea 0x1f4c31e874681eb 0x291443240f98946) (w 0x13e407a838901f2 0x1f4c3ee87ed142a 0x112433840f58946 0x8b616f838081f3)) (q (w 0x1fc453885c70ef1 0x128c3e9809301f2 0x1ea43f684cd024a 0x27e2049c0f50e8e) (w 0x166436140f58946 0x1b44377427b8912 0x200c408868f12e6 0x29c43f884490f52))))))))) (q (q (q (q (q (q (q (q (w 0x198c25187d30e5e 0x3d401a84bd0fda 0x1c2216ec7e50126 0x178c44389930d3a) (w 0x128c3e983890e5e 0x86c0b0815f0346 0x12f43f686630226 0x1f9404980f5006a)) (q (w 0x101c11e87f4806b 0x1bbc0f287090406 0x19407d8631015a 0x44c01a806300be) (w 0x1f4c16e87790f52 0x3d4331821b0946 0x124201ac7ed0126 0x1a02049c2df163a))) (q (q (w 0x144bd85e115c2 0xc7c412861e81eb 0xb763e184470882 0xf5442683d90ead) (w 0xd2e3318751079a 0x90e12181df13d1 0xe06439873305b9 0xacc17386550252)) (q (w 0xe0432a41298376 0x10411d80a48703 0xc06080bd007e 0x10c0fd40038002) (w 0x204c4088213041e 0x5942fc80030bf6 0xacc15881bb04aa 0xe12183a1116e)))) (q (q (q (w 0x106409881115f5 0x1c4a052c7591189 0x103411941658782 0x21c04241fb84aa) (w 0x21e507857e810b 0x15fa119c72d0b79 0xcee20484710676 0x112c40680f30465)) (q (w 0xf661ca8a9c8467 0x4941f1c44b1559 0xd2e1a5875e88af 0x4ea238c11d1089) (w 0xcac3ff413b808e 0x9c42e282c0893f 0x128e55089628583 0x271226fcaa30a09))) (q (q (w 0xd2a281c419084e 0x11844e2427184e2 0x15c42d7446188ba 0x289c10545058aa2) (w 0x101c3dc451d910e 0x171e0f086a28ad3 0x96c49885291209 0x101423d869110d6)) (q (w 0x1f1c01a87b88bab 0x187e231849e8bf3 0x18c631788130d91 0x260231ec4050749) (w 0x206c364465f813e 0x25c413883c8cc7 0x17f4298887a8ce3 0x1a0e04f8a3911c2))))) (q (q (q (q (w 0x15ac005845f0fed 0x1a76319894488bf 0x1a8e202840d0df5 0x12241ad87410925) (w 0x1952368c11b0986 0x17143c646ef892e 0x1cbe0f483968e2f 0xbac249811914dd)) (q (w 0xc1c19088f909ee 0x12cc2588167026e 0x1b0a09bc4890e2a 0x130c2448a09155e) (w 0x12c627b8a6e860f 0x2bf21c1c3830fa5 0x117428244b386d2 0x1d0600c87bc88bb))) (q (q (w 0x16863b585a10ed9 0x15d41f6c3ed1445 0x1b162df86c48aeb 0x1d4637d80190df9) (w 0x1e7a3abc5e105b9 0x10cc325475f879a 0xe43ce464b8842 0x2a2401a40398f52)) (q (w 0xf543ea87618032 0x641cf827a8ef3 0x132c10d87c90ef2 0x87407782e884f7) (w 0x203c127877b0b92 0x1c6c38586410c6a 0x1fa42eb809f03e6 0xf5c0ec8019006a)))) (q (q (q (w 0xe7c3bc827b0696 0x71415b41f38f92 0x14d40f0857c84f7 0x276c4d383b906ba) (w 0x19cc30288110776 0x126c5a583a70cf6 0x52174c3890bae 0x1fa42eb877f1316)) (q (w 0x20743438019006a 0xf543ea83bb8cfe 0x1d241c483b90f56 0x227233fc7c903e6) (w 0xa140bd896d0972 0x21ac40e869b0512 0x181409183a1070a 0x5442be82210bfa))) (q (q (w 0xeec1ae809d0122 0x1dfc06f89ab1442 0x175c24d83d50faa 0x6401a83890fd2) (w 0x1eac3e481f30e92 0x2a243ea41238cfe 0x6401a89750b92 0x1f24091877b0432)) (q (w 0x27cc25741238986 0x48e091834b0f92 0x1cba0a8c7190601 0xc842d441f38012) (w 0x122411c851513da 0x8e651486ba8443 0x282439b802d0bc5 0x12242a688bd0d86)))))) (q (q (q (q (q (w 0xf343d5435d8986 0x2ac10441238246 0x48c3c543bb83ca 0x20622080808247) (w 0xd2c058821913c9 0x12e64e182b2895f 0xd6c1728a790a39 0x214228ac4890926)) (q (w 0x22c2c9457d8ec2 0x5e431682dc8b53 0x19340f6896f056a 0x204c457881d10e6) (w 0x178e127863b0c82 0x18b450083410b05 0x2074408896f0646 0x17f42fd8179088e))) (q (q (w 0x3043cb81111012 0x84430c803f0086 0xa9414482850bc6 0x23c0ec85d7049e) (w 0x1b3c2be40438136 0xa2c080883082f3 0x12741ac83388203 0xc9c22583490bd2)) (q (w 0x20c4320892710e6 0x175c0bc81010556 0x15f402187e5013e 0xcc04b849b027a) (w 0xec405e404383d6 0x10e2be80430203 0xb7431682890251 0x4bc2f041298bae)))) (q (q (q (w 0x21cc2c282dd0812 0x744098811103a 0x193432786550742 0x70427482b50222) (w 0x175c24d816304a6 0xa14094412f827a 0x19541d0838110e6 0xa1412141638bae)) (q (w 0x1dc4948ace82f3 0x304196872d0bae 0x204434d86330c0a 0x1de0bc81290d1e) (w 0x1dc144861715c5 0x2044060872d065a 0x1a6c34786330c0a 0x1de0bc85d70252))) (q (q (w 0x1e8c1e98a890f65 0x4bc09e849b00ee 0xf4c3d440778202 0x1c7c03b85f90203) (w 0x132c2be80430696 0x48c36281230766 0x12242cc83068087 0x5543ec40778996)) (q (w 0x90e10d8076825f 0x118c1cb82351435 0xa163a087ae846b 0x175c10785c70425) (w 0xaae2858a42854b 0x7b42eb82590fbd 0xc1e151812283db 0x6aa191c5c51069))))) (q (q (q (q (w 0x131a0d5c36304da 0x882136c32f064a 0x130c2a6810d0a1e 0x61e0c68186865b) (w 0x6ba1a0c57306b5 0x20443f143498b6e 0x1d9c1c8864d0812 0x94c27485e111a2)) (q (w 0x5e42eb812905ba 0xd6602880551442 0x140a181451569 0x204435b8147017a) (w 0x195c31986050c46 0xd6434d868f0d2a 0x175c02a805100ae 0x1a6c0944057838a))) (q (q (w 0x30406e860504a6 0x1ecc02bc17900ae 0x199417a41298e76 0x1ccc40888ff0d6e) (w 0x51432686510ca6 0xadc17382b30006 0xe14581c50bae 0xcca0a1c25510ad)) (q (w 0x50c3b6400d801a 0x211a0a1c55f0dfa 0x161c2fd41458026 0x65420d8144856f) (w 0x5c0a241958852 0x12240a88136802f 0x15dc0b78714828b 0x7941928a230cee)))) (q (q (q (w 0x1d4c24480fb07c2 0x14043c241518a9a 0x259c4b28ad885eb 0x21cc2268929134e) (w 0x195446f88130bbe 0xacc27c864d0ca2 0xa340e28a150f32 0x1e8c39c879b0f3e)) (q (w 0xa42199c5d70ed2 0x1d2c2d382b3037a 0x17ec30188370caa 0xee20dec28d0bae) (w 0x18cc4738213166e 0xa3453d86e10dba 0xa4434e86e08523 0xd02148c28d14f6))) (q (q (w 0x1d4a1a0c4c30912 0x7e451184530cee 0xc941ce8341022e 0xc0400780fd028a) (w 0x153426184890436 0x109c0ff859a86b3 0x1c9a1c0c91709de 0x3ac2cb850f0ada)) (q (w 0x10642c589ac8723 0x28340fc81ff0722 0x2a541c082eb06b6 0xc04007800706b2) (w 0x130c2a680fd0912 0x643b640fd8436 0x643ce41ff8ed6 0x156407e81370f36))))))) (q (q (q (q (q (q (w 0x130c1a5854d0436 0xa442d040fd87ae 0x288c0fe80e10286 0xd040078677073a) (w 0x12cc27c8325069a 0x157c3a98137028a 0x11f4091838300ee 0x20d44da85c30902)) (q (w 0xd2c2a683d701fa 0xc39f40fd8986 0xf541c487cd0936 0x90c1a54003806a) (w 0xa141ea87af0006 0x3f41ea876f0f7a 0x3f61e5875e8007 0x132c45e40038006))) (q (q (w 0x1dbc1e5876c826f 0x142c23288ec8287 0x4de2a68136828b 0xc121c3d10dc5) (w 0x130c53883068007 0x82a142c34b0006 0xdc1a0849314f2 0xef418281510232)) (q (w 0x17142df81518ea6 0x1a7c24484c306ba 0xa143de83c7079a 0xc10c854d0936) (w 0xc10c86a10696 0x5441eb40038696 0x1224001846d0a9a 0x20d42e284c314e2)))) (q (q (q (w 0x320a8c34b0432 0xffc50e400d8026 0x145403b40138882 0x132c1a5821b0226) (w 0xa160d9839a80ef 0xa462fc83cd0f51 0x83c15284e90cd5 0xc1e5448002860b)) (q (w 0x126c183812910a1 0xd2c0918a710006 0x1e8c02b87388253 0x4a41cf83d310a2) (w 0xc1a5849b14e2 0x1dc15184c30246 0xf4c33440578af2 0x1de2bc80768253))) (q (q (w 0x51e0e286ef028d 0x1be43cd81510ed2 0x15c09480770e72 0xc9624b8880860f) (w 0x1b7c2bf874d0b45 0xd362af85d70da6 0x110c19282490b2a 0x48c2af8a7f089a)) (q (w 0x2640a3876d14e2 0xf343d686fd0e7a 0x4a41a586a3060e 0x1dc50a84f90986) (w 0x1e8a0a3c00300ae 0xb32124c7c1079a 0x177c0128967134e 0xacc3278651103a))))) (q (q (q (q (w 0x962eb862915c6 0xdcc27385210d29 0x297c33d430792ca 0xc1c314802515c6) (w 0x5443b481c5132a 0x13e409485d70e72 0x9240018077142a 0x259c288432580ae)) (q (w 0x1d2c1a643598bae 0xd3633988371172 0x1db40e28965100d 0x1a441a6812314e2) (w 0x175c33d886b0cae 0x285427c84c30696 0xf3439e82490006 0xd3602b8077064a))) (q (q (w 0x7144ca83070049 0x19f408e89d2804b 0x227c09180fb05fe 0x1db410c8a7104de) (w 0x11bc39e834d004a 0x12241a58325079a 0x1dc50a84f90986 0x15c12481470006)) (q (w 0x1ce41e6873c804b 0x15c03b8967060f 0x27416543258bfa 0xe0631e834d8122) (w 0x231412e82890369 0x143409141b58c92 0x13e4112874b02ea 0xe463ac80bc844b)))) (q (q (q (w 0x124c08b8225036a 0x2c2c2c184e509d2 0xc941c088b90da6 0x175c32785fd0db6) (w 0x130c244800b0696 0x51c0668003142a 0x15c03b83070492 0x942b0838b063a)) (q (w 0x24cc5078b0a863b 0x9418e886b103a 0xa2444640258006 0x47c46281b504ba) (w 0x89208fc6490bae 0x1d6408f82270d82 0x14c41c6809d0d62 0xb6408b83a30752))) (q (q (w 0x13942748a0d0926 0x1224005834b0bae 0x51c0668a150986 0x284443583070492) (w 0x1de001805700ee 0xb3c1a780c701f5 0x5640ba803d0232 0xb241ad8a0d11f2)) (q (w 0x24404e82d90a1a 0x18f41d181230116 0x1dc2bf85290abe 0x21ac40e8a11047a) (w 0x12242bc800b0696 0x51c0018a150986 0x25b203bc0250636 0x941b880770d22)))))) (q (q (q (q (q (w 0xf343d640258006 0x9203bc1290f36 0xc02b8077080a 0x145c3a5889c804b) (w 0x23ac39481c10376 0xa3449b896508f6 0x1b6c348864f0bae 0x12d411a814080af)) (q (w 0x43428688fd02ea 0x54454a83330246 0xd2c2a68489142a 0x130c005800308da) (w 0xf34012839f0522 0x47e4e68474818f 0xe7c1a5835d018d 0xb2417d4147879a))) (q (q (w 0x24a44b389a712ca 0x113440985df10e6 0x237c32686510caa 0x28540e284f911d6) (w 0x15c435828d060e 0x130c0a387170eda 0x64124854d0696 0xc012839f0522)) (q (w 0x15c03281a880af 0x48c14680450dd2 0x1db43ce85590b6e 0x15341a584c30e2e) (w 0x941cf82910032 0x15d20a8c003028e 0x3ac0ba801703c6 0x2a5423f810d0a1a)))) (q (q (q (w 0x15c2448a150246 0x51c3ce8151026e 0xe7c14880190986 0x9400580030696) (w 0xc193885080af 0x48c254805700ee 0x15c03b82a30696 0xd2c10c832280af)) (q (w 0x64382885081d7 0x27bc3478678826f 0x112409b88510b0e 0xd6454b41378032) (w 0x7140de88df089a 0x28543b684f9051a 0x1dc1838403018e 0x15c2eb81370492))) (q (q (w 0x1b0a063c0eb0006 0x6a4504802d0626 0x31c265821b0252 0xc07581370696) (w 0x31e0808290805b 0x16dc2b5853f1629 0xfe4063802d0246 0xc005802500ae)) (q (w 0x12d400b40038696 0x16941a887f707d6 0x2c2a684c30cb2 0xc0f5856b0b6e) (w 0x14141418946804b 0xfe425a801707d6 0x22ec10f85a506a2 0x142c01280390992))))) (q (q (q (q (w 0x1dc04f8579142a 0x2c00181eb0066 0x5a012c1230b6e 0x93425a87510842) (w 0x6bc1418acd047a 0xc0ec854d1436 0x5a016c5b70016 0x16dc25a859707d6)) (q (w 0xde423a40578ad6 0x15c13f8751080e 0x1434285802d087e 0x1db450a800b0006) (w 0xb600181eb0066 0x15c145823d1599 0x16dc0a2800303b2 0x10840a040eb8a9a))) (q (q (w 0x8f412684b50df2 0x286c0d78283159a 0xf340a2876901d6 0x15340128647005a) (w 0xcc03b812903b2 0x16dc005800303d6 0xf543de40258246 0x7ac01985790072)) (q (w 0x9407e802d8006 0x1dc5338768804b 0xf3400181eb0066 0x5040f9859e81d7) (w 0x59c0b78a6f09de 0x130c50a8221065a 0xc0f5854d0912 0xcc09480eb0c8e)))) (q (q (q (w 0x942ce800303d6 0x3ae1e583cd0f3e 0xd6c0818631112d 0x1dc2a6875b0612) (w 0x1224012859d0066 0x15e407580390992 0x1ff201cc00303d6 0xea41d384030a52)) (q (w 0x18cc43586e11266 0xd6c16c86c90c76 0x203c465817f0206 0x13e401c83570c62) (w 0x9240ec85d7142a 0xcc0128077013e 0xc0f580eb005a 0xb61268508804b))) (q (q (w 0x210c0d784ef08c1 0x1eb201cc5c30e42 0x10cc00b40eb91ee 0x8fc43c40fd8842) (w 0x107421680168203 0x24420a0c5a5026f 0x51e228829f1056 0x1eb20a8ca610dc1)) (q (w 0x204c29a4159841a 0x7643b2880f0c5e 0xe9419e87e282df 0x25841f387cd116a) (w 0x76409f86110712 0x18bc4088813013e 0x4fe44b86351172 0x8420bfc607076d)))))))) (q (q (q (q (q (q (w 0x1b7431988e704d2 0x13e42248a930dc2 0x1ebc39d8a150086 0xf4c1ea800303b2) (w 0xd7a0d7c025018e 0x18dc23386610982 0x93c12c82470ede 0x1224108819f02de)) (q (w 0x1f3439f8b4b0d7a 0x126c0d7809f0c22 0x13240ec85d70a9a 0xc01280c707aa) (w 0x6be47b812282df 0x1cf4106876d0d8a 0xc0b787bd0f5a 0x31c1e683d307aa))) (q (q (w 0x6bc001416f804a 0x6be1e683d30f5a 0x22e436a80870751 0x40c0f886350bd6) (w 0x101426481d912f2 0xf4c3d68489013e 0xf341ea87bd0006 0x12c2043c025018e)) (q (w 0x3b41a084931556 0x2a2c44b86e90206 0x204c30285eb149e 0x15ec31e89870cf6) (w 0x6bc2df80870a52 0x27c244876d0cbe 0x1eb437e8405041a 0x13240ec81eb0f7a)))) (q (q (q (w 0x31c1e683d307aa 0x5bc09e8003004a 0x122416c82e8810f 0x184408187cd06b6) (w 0x153424d809f027e 0x31c1ea84c90006 0x4fe043816f004a 0x19f408e86390421)) (q (w 0x6be00181d90612 0x6bc1ad81030559 0x8420d7c00303b2 0x76431985eb03da) (w 0x1c32d89ec836b 0x13240f5854d0236 0x12241ea87af027a 0x26c08181b50d0e))) (q (q (w 0x4fc3d981af011e 0x31c0b7808707a6 0x3920dec003004a 0x3c04281e907da) (w 0xc244db89ed0ae2 0x48c506810d05be 0x2a4c0b58193031e 0x6440da86e1037a)) (q (w 0x13240f5854d0206 0x4f401280c7079a 0x1bec3d9808702de 0x1ebc50a84f90912) (w 0x22c1e9813f07aa 0xc0d7809b011e 0xb3c0c3807e810b 0x180c4c886e70962))))) (q (q (q (q (w 0x47402582110c82 0xc24189867d13da 0xd6c1a084930622 0x4f409f8489010a) (w 0x7640f5854d02de 0x941e984c90006 0x9406381d90ce2 0x1cac001407f8006)) (q (w 0x1fc01287a8810b 0x4362ab896c810f 0x21c03f89210005 0x1fe42ed413f80ee) (w 0x198c091416f9516 0x41c16641238006 0x1a0c358844f06e6 0x1ce44d587fb021a))) (q (q (w 0x27c20281230d8a 0x4fc1e3879b0f46 0x21e03f8003010e 0x21c03f83cb0f3d) (w 0x48e1458330810f 0x21e043807f0f39 0x27c05e881500f9 0x1fc00183d10f36)) (q (w 0x58c468407d810e 0xda4136413f849e 0x7a40b3867d09b2 0x9400386d102d6) (w 0xc04007800303d6 0x21c1d9807f0986 0x1aa0b1c54d0912 0x180c4c886e501da)))) (q (q (q (w 0x47402582110c82 0x61c09f876902c6 0x1c02486d102ee 0x21450a86f90602) (w 0x20a43cd83d10f3e 0x7640f5854d027a 0x21c1d980250006 0x1fc26184890f46)) (q (w 0x11e40aa87e6800f 0xa5c365868f1596 0x11ac22484dd053a 0x1e7c51080430abe) (w 0x130c003873900fa 0x1fc00185d70f46 0x1fc3d44003810e 0x1602001c0250006))) (q (q (w 0xd2a003c2590306 0xa7c27040258436 0xe2442740438d92 0x49426b404b8abe) (w 0x1e141b6811e80d7 0x1b5c074822b0c5a 0x6ec0e086570c1e 0x114450189f70dc2)) (q (w 0xd2a03ec4fb0526 0x8641a5407f84de 0x645448746810b 0xc1c27a83bf0e7e) (w 0x4fe2df8362810f 0x55609586a709fd 0x13ec0a8c15112b1 0x59e294886082c7)))))) (q (q (q (q (q (w 0x1d120b5c4490a45 0x4b40524087810e 0x2c41a540a58256 0x76c0ce87f28163) (w 0xff451a82b50a62 0x204432a81ef0d1a 0x17ec30188af0bca 0x17920c1c24f0bfa)) (q (w 0x60e2fe81830812 0x61e1b984e71269 0x240a0c7c1e50695 0x16120c8c56107fa) (w 0x181440e869b1306 0x6be41c80bd0bfa 0x6d633d86d512f9 0x104c0da860b01b1))) (q (q (w 0x6f6101834a81b3 0xd2a0f2c2070695 0x8241a541e9840a 0x7ce105834a83db) (w 0xd2a05ac1eb0169 0x2ac1a540a7814e 0x806100834a8157 0xd2a101c2170695)) (q (w 0x7e41a5415782ae 0x7f60fe834a83f3 0xd2a0f1c1e30695 0x44c1a5420584ce) (w 0x45e08b834a8227 0x46a08cc1190695 0x9f41a5411b83d6 0x8264c9834a840f)))) (q (q (q (w 0xd2a105c88f0695 0x221c1a5421791fa 0x86e469834a8433 0xd2a10fc9a10695) (w 0x26c41a5422190ba 0x89e52b834a844b 0xd2a115c78d0695 0x27ac1a542359562)) (q (w 0x926538834a847f 0xd2a059c0b30695 0x7ac58b425d961a 0x9a62e9834a84cf) (w 0xd2a136c8930695 0x138c1a5426f87e6 0x6a60d4834a84fb 0xd2a13fc71f0695))) (q (q (w 0x123c1a5427984f2 0xa460f5830a8513 0xca149c46f0695 0x1bd41a5403383d6) (w 0xb3633a834a855b 0x992174c3750695 0x22841a541eb83d6 0xb46168834a84cb)) (q (w 0xd2a056c0ad0695 0x189c1a542fb8e62 0xc1e546834a8603 0xd2a160c2c10695) (w 0xeec1a543098a3a 0x6ae0d5834a8617 0x1ec218dc7170695 0xb8a18ec7b70006))))) (q (q (q (q (w 0x14a40cd42e38912 0xe941d4838d0592 0x107c21780168647 0x32c1f8849e864b) (w 0xcb629684a68197 0x1254198c4cd0f39 0x12fc27d84a7090a 0x87439e81250206)) (q (w 0x18fc34280030f7e 0xcce04281d903e2 0x2a841b580570b5d 0x1c843e488990ad6) (w 0xccc1a1433d8b8a 0xcf400187bf024a 0xcce10e873d010a 0x21ac342832d0749))) (q (q (w 0x13ec1a1863b0c7e 0x1eb404f833d097e 0x49404283f90862 0xc3df821d0e7a) (w 0x1d2c208432d84ee 0x18cc37081ef03e2 0x3342bc81d90f82 0x13ec39080b70332)) (q (w 0x1efc2e282a9010a 0x9dc42987c90006 0x27c26f87ac816f 0xcb41a180b70116) (w 0x87439e8125010a 0x2de2e280030f7e 0xcb6042809f00ed 0x129c29683a700ed)))) (q (q (w 0xc3df84bf09f6 0x18ec43582d90e7a 0x49419e863f0d0a 0x1efc10e873d065a) (w 0x18ec45787430006 0x84404281d9065a 0x1cf4092808503b2 0xcb600187bf043a)) (q (w 0x8bc0f7823d0665 0x76431d88af016e 0x764108832d010a 0x87439e8125010a) (w 0x5bc0030f7e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2040039),(2,207993875794555023565875363844),(3,114859316620756203868667949),(5,163),(6,981900731069595794),(8,14020088513048997437500),(9,53332421566493),(10,1072093856864094861107348848681),(11,14631420108),(12,16979255381),(16,12545047024752906108933),(18,136901614182452),(22,35738289086493),(23,66800826099900788803485832),(25,139103723774005),(26,138546787311701),(27,8560307180278673342613),(28,631425893781221123419367194710),(29,1135017618358567045),(32,227054990180414),(33,69827377815605),(34,436899745752399889),(36,9076843046387410083975),(37,4686036001307006525525),(38,9076870068535266394247),(43,9408979025201760682172),(44,9335174025161020473470),(51,8523538517),(53,1333122118912909348),(57,1720444882952634419),(58,1842030526073356337),(59,16710811732),(62,4685950432914086314049),(63,106115556941876),(64,188022998655063),(66,136902151184436),(67,1376296),(68,9076816015442857910427),(73,8560307176430450032776),(80,4612068869479248314397),(81,436896998114082854),(82,262474421304599456974683562005),(83,86321663205428),(84,990909029500035219),(85,117107988783156),(86,86321663098932),(88,117108525670452),(89,8117526774614707970100),(90,702643465285042229),(91,9335174015264946069590),(93,106393331384929200242434135),(99,16913473660),(100,9224371956933029240979),(101,77380661402825823706374290),(108,4612068857383009550348),(110,35738154770440),(111,436900847076171858),(112,66498963579883003948712076),(117,963886877013360693),(121,188022797295635),(122,3925075450783618377343316166826187305271738372),(123,130857387614409),(124,572013784035156009),(125,9798992004),(126,139103053660317),(127,17614238568165740544017971682778382365),(128,2398355985198288879636),(130,9408979006508989161634),(132,1315075283132653572),(133,1315111018065862660),(134,563003285440167956),(136,35738154827784),(137,11342749748),(139,11611185204),(140,11074052148),(141,774711505958502453),(143,4685968444013859799102),(144,17614360255194815450199064448174727207),(145,8389140533),(147,10920940922624901677063),(148,16711852118),(151,517249969381982002508687944186045084901422),(153,53332488675348),(155,139103053717710),(156,37782326446705681499455508),(157,126455515504777),(159,631424682789104941212454092945),(160,77078356093382532657586338),(161,1121501866774675520),(162,77380661434359820211380431),(163,8523620432),(167,468400752277356552),(168,69826371133493),(169,11364509447229077258244),(170,468430992672440367),(171,6936777505367129137204),(172,64685353331873199203819573),(177,69825901371445),(178,1589827845818187793),(179,4685968444013859799123),(180,21542477862),(181,572017632325894231),(182,572024229798355024),(183,436899744141443089),(184,51682885287956),(185,3579091739246523285552),(186,102266259734690),(188,8389140539),(189,14020966716625669070893),(190,114859759342613973703311405),(191,846781817689703084103733133316),(193,382498151756759435198178190410558715895828),(194,32945590051500394952376348),(195,563003285909905468),(197,4612122919273994035229),(199,12013690932),(200,563003286044237884),(202,123709890871453),(203,270245117116448776),(205,1711436586065436741),(208,14093884496541143916583),(210,633901772789642016570379354272),(212,9335097437576995340340),(213,633902376256387097212742672436),(214,1144045711421718729),(215,4612122918173140287508),(216,16040902799),(218,15938549880221713530900),(220,76473708738658527365038268),(222,846777896962129972),(225,1855551772463710237),(231,4026966036),(232,8560280159228584427653),(233,1116998822943662096),(238,3557064723),(241,12550823988),(242,828760198978109492),(243,1531292598621872157),(244,846777896961998900),(245,851272699623800885),(246,846774597487591476),(249,846777896022474804),(251,572025878327337020),(252,101716839407668),(253,4612122911576070422557),(254,98417364869172),(255,1139528367697559616),(256,101715899752500),(257,106115288604724),(258,103916399468596),(259,139100905775156),(260,851275997957562420),(261,846777894210412596),(262,563003285440045109),(266,4685941425714630213670),(267,1139514621251829812),(268,1022420481855488052),(269,1022418281489924148),(271,74960485212600413229056052),(272,1148557007965921332),(274,77380587498732847335899188),(275,9187347846801478811700),(276,20804247611),(277,9445854497302006734900),(278,8560212598639050236040),(280,51682885672980),(281,846835615589746799793628962892),(282,544758000333999643854560608308),(283,1878069772278399068),(284,3022868),(285,391859901523542054),(287,7859209280796557885492),(288,792313664997628419433094979613),(289,16711852128),(292,1148554809747972148),(296,14905446626656480772125),(302,1112492474402897972),(303,307041168638452088749129302044),(304,11363433067675876753413),(305,29058572317),(306,959370087072161844),(307,1008859098793811989),(308,7416460405278927552564),(309,32988906012692),(310,1112492474402766900),(311,9335174025162362724404),(312,139101174472756),(313,4026966045),(314,51682885140499),(316,9445854478608161382452),(317,4362412040),(318,74659729605326637284753460),(319,9408979025202364358708),(322,797188816930086974),(324,1139527816062410804),(328,76473118397796775732740149),(329,1044959371853865012),(332,210015244501051),(336,1148524020670759074),(337,1040471),(338,11437458741348236861444),(339,9335011883479874117780),(341,9445881510652964102334),(342,9334957825988546854964),(343,9335065917328412917917),(347,154489907298369),(350,58337681405931764137042065),(352,76473745438473196693356596),(355,124826276807624029391618052),(356,342311506039324676),(357,56494725384528361937416607972364173316),(358,5071211535724672348083226605297716),(359,16913375373),(360,70126036425325599721046068),(361,8523259933),(362,950348591616016516),(363,68312426258419626032734356),(365,57181517570055),(366,123323420671528301392224322),(369,127007083233413),(371,35738289045542),(372,1067465274826399796),(373,954875284611965060),(378,4685909895568496910398),(380,70125372315538792245166215),(381,846777894948618292),(382,7933005284632488460420),(384,959367887646138420),(385,9076838540037728886919),(386,940928126220072593253959278596),(387,950360687451996212),(388,8560248620288304250932),(389,959370085729984564),(397,9335174032859749425204),(398,14227914836),(399,15053020595190753755202),(401,940937193163656648726876831748),(402,121510330744989),(403,53332488675393),(404,932334193106534532),(407,5172623587672345500868573914349703),(408,136904835776598),(412,2515281262251981731508037960089628),(413,114860939934234693262360653),(414,76473745533050438403735638),(415,15385147574503235821645),(420,77078356174465468966076578),(422,6896328782291059806813550777901062),(424,9408979015304142626978),(426,1139523419156750481),(432,9445881522749001547966),(437,9445881522749001294014),(449,138555176222816),(450,4161060872),(456,1824111786417733638),(464,21542658055),(480,2892073),(492,990909029499961491),(497,227055661408294),(503,139654688678014),(504,122608030015634),(506,175926223011857),(507,436900846740570182),(517,193520556679197),(522,1153058410314793129),(523,2515281262251981731506388558430236),(529,17047683159),(533,68725315903517),(540,1135030266232471708),(541,153935184723973),(542,9924825746548594450498),(555,1860043277463117865),(557,633893309312767021187264168093),(558,9445881510652964200638),(559,1148557008301646017),(563,1153058410314866857),(564,139653010940118),(565,15238055566999756218455),(568,127008023060519),(569,51682885550100),(571,58488181990143066257563435993804423212),(577,1148557007965921437),(579,154487692648499),(590,22951977047),(592,945889557857544497984099115047),(593,9408979023552426025122),(597,76171071437359852419358856),(598,4686035991410395021341),(599,9187437921541865840692),(604,122113314174702019548758057),(605,126457259827241),(621,18858000422),(622,572025878663061566),(630,1639378441399271468),(633,1153061709319610556),(635,138554371571884),(641,9335065932723589333078),(643,572024229797994543),(649,131407076245678),(663,10331221630753598652612),(665,16644841685),(690,1720444884026613847),(691,1720444882952626235),(692,9298113844446847803421),(695,468430991934406697),(708,53332622835732),(710,109960827248721),(713,53332153073684),(722,9408979015305954599074),(724,81920126541904),(725,77380661420849021262217422),(726,153934379589637),(728,1153061708313116862),(729,126456656355462),(732,136353737678944),(734,262474421489161483201370275844),(746,4612122914325856165917),(747,67),(748,1139547059999383758),(749,193520556802065),(750,1823994134176776196),(751,3449113),(752,1842008532686258180),(754,15385147558008749203476),(755,1720444884832018526),(756,193520556761168),(757,3547445),(758,210023767433310),(759,1117016417478754461),(760,1860056472005361751),(761,262472608100405034158728986628),(762,3481873),(763,13023761630398553096200),(764,138552828133500),(767,37782953658532082238308398),(769,3514649),(770,3547417),(772,3350811),(773,3547421),(774,51681207664666),(775,3547423),(776,563003285574426677),(777,3252517),(778,127007888842916),(782,35738289045524),(783,9445881518899636953303),(785,3547433),(786,7140200494150643926110192521453597),(788,14942340130748496445506),(789,20804280358),(790,1842030525603495980),(793,3547447),(795,1783483730447679532),(798,12544348973407935283220),(801,139654688743550),(802,1148557009912299708),(805,9335047913376740253780),(811,3547457),(814,1783483730447704105),(815,563003285440004149),(819,3911115110478942609412),(821,1711436585126035507),(822,103908211294228),(823,10920940892388331929605),(832,123323420585954960468361245),(836,1148554259522642124),(837,37782842964560689389641781),(841,4161060884),(843,170431214927913),(844,123323420585954960334299202),(849,954848891298914397),(852,4612176960270029594628),(853,37480722203628425615786028),(855,136354073264332),(858,3984965147611575386129),(859,3481969),(860,20804280370),(863,1333122667058085905),(867,1842008535035191302),(870,77380661434359818599440404),(871,4362567733),(875,175930383802428),(876,109960826789897),(881,136904231788640),(885,468400752277372936),(889,7859249834636969582728),(897,1017930627264356516),(902,51682885410835),(903,1540287703718486023),(904,139652338819167),(905,1333122667058069521),(910,3837215523849770270728),(913,574472488588427835350440443989),(914,53332488618004),(917,8389042205),(918,2293765),(922,77077323035185856701276317),(935,227057674862689),(936,1139528367697264668),(938,1017930627264356485),(939,7139717697535322614285582689419268),(940,1824004582758588422),(942,1540300898059345990),(943,136904231805024),(944,6510272597),(945,121502545141825),(954,693278461854829523738739359785),(961,1144051208039678036),(963,50583239688212),(968,136349240836228),(970,170431214952489),(972,572010485097603134),(978,1387177408263913501),(986,12618969118932975935529),(999,14647012054641986838534),(1018,436899745752383505),(1019,77078356178955873983930530),(1021,563003286044188725),(1024,2535563671855448907461402672087084),(1025,188022797295701),(1026,114860497212369227316109380),(1028,51682885550088),(1029,53332152991752),(1030,188022998622278),(1031,169330495422517),(1032,3383639),(1033,3383607),(1035,4161183764),(1036,5704761397),(1038,3416445),(1039,3121505),(1040,4612235516962065334364),(1041,572013784035156033),(1042,15053020599039849799746),(1044,9187379316467291299881),(1046,7822284264151601283133),(1047,188022797295667),(1049,1153061709319864540),(1051,3383679),(1052,35738154827796),(1053,139104865665236),(1055,1387154319325175837),(1056,140200686117036),(1057,1148557009912430812),(1058,127008023060646),(1061,1135012671898640540),(1065,1148557007965921468),(1066,9298226493819818057924),(1068,1157562001888608320),(1072,4686022494356415168604),(1073,4686022490508124471376),(1074,141295700901952),(1075,56631359103055),(1076,414377900465356808),(1077,3416405),(1078,3579091739247865643028),(1079,3579091739247999860806),(1081,3514721),(1086,193520556793941),(1087,14094852773213029253207),(1096,1711436584052219964),(1099,169330495365156),(1100,136905774579798),(1102,262470492037476332793191841836),(1106,126455716831366),(1107,1035944471051493460),(1109,210027525693534),(1110,175934678769712),(1111,3416373),(1112,1035945576267300947),(1116,3514709),(1117,1148557009912398008),(1120,1117003218305556617),(1121,1148555905367113890),(1122,1819512527466643500),(1123,1148557008301629628),(1125,1387155418031472676),(1128,175926223011881),(1130,77380661420849018577494191),(1131,136354877218855),(1132,226503757905980),(1136,563003285440184340),(1137,1044959372659728548),(1139,3449175),(1147,8523522101),(1148,1135034664614461636),(1151,3449129),(1154,4612235510914415722556),(1155,27716370470),(1157,1878069772278399036),(1159,116558702747783),(1163,1139538264241840292),(1165,170428463489062),(1166,13208422760010325221414),(1167,136354877743145),(1171,3514711),(1172,20804255763),(1180,436900847076171846),(1181,3579091739246523301948),(1182,4612235516959917588540),(1187,50583239639060),(1191,193520556802135),(1192,136903560699990),(1193,9408965512754617892927),(1195,423386199231971366),(1196,210015244632161),(1197,1117003217700716560),(1201,9408979023552426025150),(1202,193520556744781),(1203,18790817799),(1204,1711436586065338413),(1205,175933739245628),(1206,1585335794821406800),(1209,193520556818449),(1213,1787965337157812228),(1220,14610298737421724516418),(1221,1711436584052072507),(1222,3481897),(1223,238048629981225),(1224,18790817809),(1227,9482747976646218530880),(1228,4058752123909836505136),(1231,3837138962656104972296),(1233,109961632456725),(1235,153937332477957),(1236,9150287690826989060125),(1237,50583239802900),(1239,20605184100368234123130393486312914948),(1242,1148554809748234424),(1244,175930249584699),(1247,9150490364358582894632),(1248,2891784),(1253,35738289143828),(1255,1139547059999326365),(1257,69827377766438),(1259,122408425186410819356295234),(1260,4362387464),(1261,153934379515911),(1262,1720444885033402462),(1263,53332622835720),(1268,35738289143858),(1270,74357498236005667501834374),(1271,572010484829003824),(1272,56629211299881),(1273,53332153114677),(1277,21475369001),(1278,51509735027119074660946957828498800644),(1279,193520556703823),(1283,4612122919274464075836),(1289,1148557007496159389),(1292,10810269458237556883522),(1295,53332488708183),(1296,68725987041367),(1301,29058834485),(1302,18790916125),(1304,1531277205324726301),(1307,50583374045237),(1308,18791178293),(1311,53332488675410),(1312,9408884439714182586569),(1317,1783483730917580844),(1322,572010485298987073),(1324,22885687349),(1325,1445708812404686877),(1330,9408911461862038323398),(1331,5704785973),(1340,138554371571901),(1342,110513804173376),(1345,15385147560759206117436),(1346,227055460081726),(1349,153934379515921),(1351,14093884498193163231319),(1352,19931742246),(1353,14093884498193632993367),(1356,262463237744567271133242507268),(1358,990909030104375444),(1359,235851754471511),(1360,1148557006153965730),(1366,227055460081702),(1370,20804059155),(1372,1116978477884252253),(1375,77380661308244735383117984),(1380,1022438075987951764),(1381,193520556818509),(1383,19948751844240868136501252),(1384,463918595878305799),(1385,136905774579814),(1390,15238406781248694181926),(1393,1819512527936544812),(1396,170431215026217),(1398,11363433064927097757716),(1400,13577290084189959888937),(1408,51682885673013),(1410,15089914069593136472110),(1412,1319612968828518444),(1421,12818489397),(1423,9371648620262064889941),(1425,1842018981268070406),(1429,136349911523349),(1432,3911101603527680049205),(1438,1116978477884170325),(1440,572010484829167681),(1445,11474352243242302980116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596745 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2140ec89070c5d 0x1efc10e873d024a 0x276c191422f8006 0x1904435881d0c06) (w 0x1ef420282110c76 0x225c083879d07aa 0x49409487ad013e 0x87439e80030f7e)) (q (w 0x76405b87c7045e 0x26c13040b7810a 0x986198855a845f 0x3ae1e880eb1131) (w 0x226400181630f7d 0xc8c07587bc8647 0xe41b585028647 0x1c8447b87c91542))) (q (q (w 0xe62e483d10f5a 0x98605b832304c1 0xcb6146881900ed 0xcc618e80190f7d) (w 0x7b2199c1c513e1 0x12521a0c1e3040a 0x2c2408543438436 0x10240c3410b89d2)) (q (w 0xfac1a286ae830f 0xb6145802c8697 0x3da01ac0190069 0x14ec0f240f7835a) (w 0xc6018806e835b 0x1be26881130931 0x17fa0d6c08b0359 0x10342f24359888a)))) (q (q (q (w 0xffc07f435b84b6 0xd7634885da81ff 0x361ca83930019 0xbe6194805f05f1) (w 0x2ab43ae84a1058d 0xb1e41b88110892 0x14ba194c05f04d1 0x24e434d82ed0c0a)) (q (w 0x20dc43f435f88ea 0x112c1af43639022 0xc5c18a87c50fa2 0x2a41e283f9084a) (w 0xb84030805d01f6 0x1f144e0894e862b 0x10943e883f9078a 0xddc2c9435f809e))) (q (q (w 0xdb604585b906d3 0xc541e287c50dda 0xb5c01888e286eb 0xdd456480e1062e) (w 0xc54170835f0152 0x1fa018c32b0642 0x1e44073805f03d6 0x238c248802b06a6)) (q (w 0x2a745648317001a 0xc419280a905c2 0x1bb41e287c506da 0x4943754031862a) (w 0x3c4df81c5097e 0x372070c777009e 0x256a06ec777049e 0x1fb412780dd0fea))))) (q (q (q (q (w 0x1ddc02783f90862 0x2bc070879081bb 0x1f4406e80a91592 0x12243ed82e1079e) (w 0x10bc21888f881bb 0x46c09e89bf0152 0x238c248802b0326 0xae17080dd062e)) (q (w 0xb840378a7902ad 0x122c53c821e81bb 0x1264081814e81c3 0x1d140e284bf01c2) (w 0x37624487db01ba 0x63c217843111f2 0x1ddc02782e10152 0x38618b802b0162))) (q (q (w 0x10c447c854501b9 0x1ddc02782e1085e 0x37618b802b0162 0x1bb43ed84bf0d69) (w 0x40c27289bf096e 0xa4c29c805d008e 0x2a7416888e30922 0x1f4407080dd1592)) (q (w 0x2c1e78317061e 0xae01580b105c2 0xf143e2844b13bd 0x3b43768377009e) (w 0xac01880ef0fa2 0x256c11785bc8057 0x202c1b4849d105e 0x20c02787e10896)))) (q (q (q (w 0x20444578029016a 0x181434d840b0bf6 0xd6c3f680330fb6 0x25c02780c30bfa) (w 0xf62014c02b0e0e 0x18c2ed80fb07f2 0xc6043895b00be 0x10fc22484a30fdd)) (q (w 0xfe414884750a6e 0x241ca8a9d062e 0xc409e82e10016 0x111c35585248013) (w 0x176c4b981c707fe 0x2304376404786ee 0x2bb425f8009008e 0x22bc3c780290062))) (q (q (w 0x1a6c20586010d6e 0x1fb401987db0c0a 0x13c06185fd06b6 0x260158707012e) (w 0x93446883f512b5 0x180c32a80090eee 0x1c1c02780970186 0x8f408840098056)) (q (w 0x44c0e489bf0616 0x13c3a2895b00c6 0x1e406885da8053 0x17d44398a8b0063) (w 0x194432986550bbe 0x176a023c377038a 0xddc06980cf0bee 0x3542fa8078816b)))))) (q (q (q (q (q (w 0x2d4061816f0c02 0x7141bb804707ea 0x1e620580f4808f 0x2d609e822304c9) (w 0x16b4061896700f1 0x194432a85df10e6 0x20c05a823d11a2 0x1bb4030805d0f22)) (q (w 0xe7c3bb8029008e 0x1c1c02787e10f1e 0x2ea014c0090056 0x71c0184047872a) (w 0x3ec03086ed06ee 0x259c30085f5008e 0xe7c20580f5007a 0x2402787e10f1e))) (q (q (w 0x1c1c04a808d0116 0x2a3c3f740318056 0x13c4e08030808f 0x77c0df862c8063) (w 0x844375831f033a 0x12fc0928867070a 0x12418789ec80bb 0x131423587ef0aa2)) (q (w 0x4c02e87db0912 0x204c09e87e10f1e 0x181434d840b0bf6 0x1c1c02780310186) (w 0x2ac1a1402b8056 0x18c08982030f22 0xac04384d10652 0xb8400580090052)))) (q (q (q (w 0xa61e287c48013 0x3d2004c5b90012 0x2f42d6840b011a 0xba2015c5fb0d1e) (w 0x9940558a9d069e 0x29042ec4031872a 0x11ac01540498442 0x12414487ef0e0e)) (q (w 0xf417f809311f2 0xa4c24880310f22 0xb841cf8489098a 0x9a43a287e10f1e) (w 0x2a7a018c0090016 0x844166864107f2 0x75c2a085450a8e 0x1fc13681e903e6))) (q (q (w 0xc43ed81250162 0x2400582690e8a 0x1c1c22b802a8093 0x1f6c25f82db0092) (w 0x1f843c7839f0062 0x2400582690e8a 0x1d12018c5b90052 0x44c343823d131e)) (q (w 0xeac18383b903d2 0x1892024c547070e 0x181422086550d36 0x2f423987070c06) (w 0x12454e808b0162 0x1ddc3f0878f10ce 0x1f441e287c50062 0xbb417f87db079e))))) (q (q (q (q (w 0xe5418682d08093 0x12411f82351592 0x247a024c2e10016 0x139457882170606) (w 0x12441b788f9002e 0xb8400583190126 0x234432986b70012 0x17611e80310eee)) (q (w 0x12f426288d70291 0x234432888ff00ba 0x1e4411e8745038a 0xc040f481030226) (w 0xe541c983ab060e 0x1ddc29c85470a86 0x6ba02ec0490062 0x6e43f6840d04aa))) (q (q (w 0x1863bb87d1091a 0x75c09289070055 0x1f843c78061037a 0x1d140e2866d0fa2) (w 0xe7c26284d10fb6 0xf143e280310eee 0x2c4383808b079e 0x2a740558791007a)) (q (w 0x19b2030c2e10166 0x8e429240798116 0x1fb403c81b909ca 0x1ddc0e284bf03f6) (w 0x2c4383808b0fa2 0xab41a384aa80f3 0x2992041c2e100de 0x27bc3f78551065e)))) (q (q (q (w 0x122430a809303fa 0x1d140e280790fb6 0x18418c836f0106 0x2cc54e80ab0f22) (w 0x1ddc00482e100ba 0x1f141e787d10062 0x16f2024c049078a 0x21cc55a847b06e6)) (q (w 0x193432a84411026 0x4940e288d102e6 0x75c548806a80bb 0x8f40f981e90206) (w 0x494375805500ba 0x1760e284bf0ade 0x2904248813710a9 0x1f6c3f78489098a))) (q (q (w 0x1f84170805d13de 0x1ddc0e2804907f2 0xeb41e787d10062 0x12aa018c0290092) (w 0x134403782ad069e 0xb8402480310e8a 0xeb40f640318012 0x1761a78a790093)) (q (w 0x12602e85910091 0x44c03787030a8a 0x18144c8405d85c2 0xdf423d86ed0d36) (w 0x1743a283f906de 0x15ba030c3cf0fa2 0xbb417b87db097e 0x17643e280610632))))))) (q (q (q (q (q (q (w 0x12408b84f7078a 0x1743a2800905c2 0x7e44714049869e 0xbb42b740618a8a) (w 0x1bb2037c4bf00d7 0xdbc1be847b02ca 0xfe42ec806f0632 0x1ea037c7d1097e)) (q (w 0xaec15c85b50362 0x1e62e585d10542 0x1c403c85ab008d 0x1bb41be83250696) (w 0x1a3c31188370e26 0xdbc1a2847b0d36 0x1f443ed84bf07f2 0x1ac18c40478fda))) (q (q (w 0x12fc3e2806f008e 0x46408b87db078a 0x14dc29e84890206 0x18402484910932) (w 0xc400482e10016 0x11e02e8745079e 0x1a3c31988110f69 0x112c1fc84750d36)) (q (w 0xf8c01540498fa2 0x1f843c7812505b6 0x1243a2402b8e8a 0x1f141e787db00ba) (w 0x11e02384c5078a 0x80c3a284bf0055 0x195434d86250eee 0x219c00986030c0a)))) (q (q (q (w 0x1f6c3f0878f017a 0x2c410087070c2a 0x1f14018839f0116 0xe7c0154049878a) (w 0x1f6c25f83c50f8a 0x1f3c32e402b8e8a 0x2ad40a4814b03be 0xb6c09281030422)) (q (w 0x2634111807f03da 0x1e3c2fd86011026 0x1d143ed84bf0fc2 0x140f080a280bb) (w 0xe7c09280bd0e5a 0x1744b383870f1e 0x1f143ed802b0e0e 0x151c3a28031078a))) (q (q (w 0x160238049153a 0xc6404983650019 0x131416882ff009a 0xe5429c82e10016) (w 0x140898702801b 0x12454e8ac9001a 0x16e4023800905c2 0x362258a06800b)) (q (w 0xf143e285b90fda 0x259c363402b87f2 0x287c18f4031817a 0xd5c3f0878f0062) (w 0x12624e8232808f 0x134447c84890fb6 0x1f8417080470e8a 0x204434d8605000a))))) (q (q (q (q (w 0xf143e2894f0d1e 0x14a451f40478b72 0x11c026c4e70afe 0x1f144a78691103a) (w 0x1c1c192842f078a 0x1fb42dc802b04b6 0x21ba015c3f9000a 0x1fb422588210a52)) (q (w 0x1442f9404785da 0x146225880b07ee 0x2bc0e8874503ba 0x1c1c05480fb0036) (w 0xbfc023840d07fa 0x40c04984e505da 0x131430a88f90922 0x1f843c782e10912))) (q (q (w 0x1f1400287ed0012 0x6e2dc802b078a 0x180c439872d0ead 0x2bc01d8744808f) (w 0x4179879100a2 0x1f6c3f0878f007a 0x6c2dc87ed1442 0xac05483c50f8a)) (q (w 0xfdc00e85f28003 0xae225880b08e6 0x7c201dc4090099 0x16f404d872d090e) (w 0x11c369802b0076 0x1e3c3d287070002 0x288422587db0fc2 0x1fb42dc81dd0036)))) (q (q (q (w 0x13600283c50f8a 0x2044023c70f008d 0x774026862f0c6a 0x143f687e10f1e) (w 0x16e4225801b0fb6 0x11a026c3c50f8a 0x2ae449c4047924e 0x1f6c3f682f30002)) (q (w 0x1f142dc844b0036 0xdbc3794001878a 0x26c08385930e8a 0x4015897b05da) (w 0x11c369803b1312 0x1400487e10f1e 0x1fb44338a210896 0x1f6c2dc83c50f8a))) (q (q (w 0x14386804d0036 0xf143e285b90896 0x2b2c40f803a8003 0x26c239401b8896) (w 0x1bcc1b785888057 0x26c004802b05da 0x1fba015c0050b72 0x20dc12f84830ace)) (q (w 0x17ec0db81bf0eee 0x65c21d899f0e3a 0x1d1425f8055020e 0x1f8406684310056) (w 0xcc3ed809b0af2 0x1a02015c001000a 0x6dc34d803b8c5a 0x267c3028257048a)))))) (q (q (q (q (q (w 0x15408385ad032e 0x1f843c78745097e 0x214c3f7404d8136 0x7bc2f38777047a) (w 0xed42988529107e 0xfe41b786f305da 0x20dc34d847508f2 0x17ec30288af1022)) (q (w 0x1f6c2dc80090bfa 0x28b400080050066 0xac383804d0136 0x16e400080330fb6) (w 0xa42dc844b000a 0x1c1c04b81328053 0xf143e283f90862 0xae00285b90002))) (q (q (w 0x2b2c36f8565082d 0xedc06f868f124e 0x219c22484fb06c6 0x13443aa82f8809b) (w 0x13b2028c2e10016 0x714356851f0496 0x1d1425f803111a2 0xdbc1aa801700a2)) (q (w 0x2b2c4b984790dda 0x1f6c2dc85790f1e 0x141e287c50066 0x1a3c2fd864d0002) (w 0x254c07440518d66 0x14e4028860f09f2 0xf7c1f2856b0d0e 0x1fbc0248a9d1592)))) (q (q (q (w 0x219c565808b0672 0x2f44a785e900fa 0x33421880a90896 0x1f843c782e1073e) (w 0xcc3ed85b90af2 0x17ec1e287c50002 0x14600287770d1e 0x14402eca2d0e0d)) (q (w 0x12028c5fb000a 0x132030c5fb145a 0x11e41b88339071e 0x284c3f7844908ea) (w 0x1a3c02880610e0e 0x15e43f0878f073e 0x1401987db0b72 0x1361e287c50002))) (q (q (w 0x422028c4490be1 0x1a6c0fa840b1432 0x18140e281c1115e 0x93405e88390bfa) (w 0x16a454e4061812e 0xedc2de838706e6 0x204225880d01e6 0x16e401487e10056)) (q (w 0x1f1400080330fb6 0x140268811078a 0x22c15387068057 0xedc05e8061070e) (w 0x11e434d860510ce 0x3cc2f087e1104a 0x1f6c387878f0052 0xac21f80010066))))) (q (q (q (q (w 0x1ddc2dc83c50f8a 0x1f14408849d000a 0x11b4234404d878a 0x1a04131869a80c3) (w 0x1340308a130e0e 0x204438780f30bc2 0x16e401487e10f1e 0x400280330fb6)) (q (w 0xac21f83c50f8a 0x14509805c809b 0x18602685fb0002 0x2f4525808f12f5) (w 0x71446882b30496 0x1ddc3f0878f12ce 0x105c1ef801680d7 0x15e41cf80cd06aa))) (q (q (w 0x1d14379836700ba 0x1f843c7806100d6 0x400280290012 0x2b2c23a85fb0c9a) (w 0xdc41b789730dda 0x10fc026868f08f2 0xac23485b90056 0x162dc846d078a)) (q (w 0x1b5a004c54b0691 0x274333402994b6 0xae1d183a5066e 0xe2026c42b0069) (w 0xf5441d403981d6 0x1e9a02ec3cf0792 0x1fba030c05d07a2 0xb4c3f7406b91ee)))) (q (q (q (w 0x1c602e87a680df 0x18422f806b0f6d 0xe43e2406b8796 0x1843cd806b0032) (w 0x1743cd403980ba 0x1ae277801680c3 0x108a02ec05d0f39 0x9c4463805d07a2)) (q (w 0x1841e180610072 0x1861e580708073 0x18401c801900b9 0x20dc0d0891a8073) (w 0x4202ec29d1026 0x15a438440118ac2 0x643e440618d46 0x19c3e240718f76))) (q (q (w 0x21ac40e880480f3 0x1f629889aa80f7 0x21c3e484cf04fd 0x8441078125051a) (w 0x2f42fd881300fa 0x9c40ff84070132 0xc19882070ea2 0x1540cb40838f5a)) (q (w 0x44c043408d8136 0xc8419584368127 0xa0c3888214812b 0xc8c13680db0582) (w 0xcf42ad88bb024a 0xc3df84bf099a 0xabc3de82770b8a 0x10c41eb80b70e42)))))))) (q (q (q (q (q (q (q (w 0x2dc39082af010e 0x1ba41bb816c8147 0x6943e4855d01da 0x1ef405188530b2e) (w 0x1efc3908277055e 0x28e05b85c50006 0x1c44430840700ed 0x165c3e4855d09f6)) (q (w 0x171400187bf10a6 0x9c42e282608153 0x28c37e87bd0152 0x1c4414f811e8147) (w 0x9c419e84fb0b3a 0x171400187bf04c2 0xe405183f90f7a 0x2a60b3886c8147))) (q (q (w 0x21c05183330ed9 0x1db2051c0030f7e 0x9fc3d680b714ce 0x28c26983d30ab6) (w 0x2ae3ce85b70a96 0x9e2057c0250829 0x20c3de40b387aa 0x28a059c0a30166)) (q (w 0x44c12e40af815e 0x28c01280af0166 0x44c0f940af92a2 0xbaa059c0a3004a) (w 0x125410583af0626 0x44c0d48219122e 0x28c01280b3099e 0x86c26784928167)))) (q (q (q (w 0xebc24c40b5804a 0x44c05a84cf0106 0x170c3de80b30b1e 0x9aa041c0a3015e) (w 0x58c3e440a3813e 0x20c00187bf0156 0x1db2057c0390f7a 0x1f2404180af065a)) (q (w 0x58404340838156 0x193c295890a8157 0x7a2057c2b113d2 0x235415f40b38a82) (w 0x1eba05ac2a102ea 0x16fc23340bb8896 0x21a067c0870a96 0x57c04340d1899e))) (q (q (w 0x356206890481a7 0x36e2318465002d 0x265a06ec4310c95 0x79c01a40e18006) (w 0x3ae2a9861e81d3 0xd207ac5510289 0x15ac3fb4109867e 0x42e26a810a8223)) (q (w 0x21a089c1cb010d 0x134c043411b83aa 0x4ce2688086823f 0x21a09ec21d010d) (w 0x73404341458406 0x19603280868297 0x21a02dc05b010d 0x4c4043405f80be))))) (q (q (q (q (w 0x4d609a80868263 0x21a087c10f010d 0x18c0434115822a 0x96012808680c7) (w 0x21a0a7c15b010d 0x93c0c1408782ba 0x56e049849482af 0x26c05f801f03e1)) (q (w 0x1f8400187d6803f 0x5762288a54817f 0x18e031805f01f5 0x57e05588a501a5) (w 0x20ca0b0c0d10ab5 0x44409b846300d6 0x3d40a0406b820a 0xe601c876a8283))) (q (q (w 0x5a078c0f10355 0x124a0b2c2ab08ba 0x2aa087c4f1021e 0xc7a0b3c18d0326) (w 0xbc4252407580ea 0x5ce1b889fe82db 0x21ac40e88910c79 0x13cc00b4183880a)) (q (w 0x2c2dd810501d6 0xb2427e816c820b 0x160c27386a90a4e 0x101454180110b0a) (w 0x46c15e4011903a 0x64e138810482db 0x65e08d80650155 0x116a0cec7610f7d)))) (q (q (q (w 0x68607782c50226 0x1ecc05d8acb0091 0x45417141a98f5e 0x118c07e8436822b) (w 0xd4408885a509e6 0x3d62dd80f50016 0x3ea07ec1e30379 0x21141718111826a)) (q (w 0x139416c807a826b 0x6e62ed86e8835f 0x25940b9887d0ee9 0x18140e0c873037f) (w 0xa5414d86368397 0x86401b41cd854a 0x1fc05682fa806f 0x42e085866a83a3))) (q (q (w 0xe4207ac0f50209 0x26e403a41058bae 0x2c2dd814083ab 0x77658f87ba8283) (w 0xbd2080c1db0201 0x28ac34d41db889a 0x40403a861c83cf 0x2c1441c4101813e)) (q (w 0x27c1b8882500ea 0x7a600287a680eb 0x36a0f5ca670f6e 0x26421800909de) (w 0x7ac1e68a670f35 0x54206dc1eb078e 0xecc03b4151914e 0x7be1e287a683d7)))))) (q (q (q (q (q (w 0xa1c03a41f18f6e 0x1d61b88101051e 0xf1c47b800302a1 0x10143d841018ebe) (w 0x72c36f41518fba 0x10140f541cb8dc2 0x16c2d941eb818e 0x40c0b6814f0156)) (q (w 0x46c4078897047a 0x1eac005800880b7 0x582004c3f9079a 0x240f5411b8b7e) (w 0x1c1a004c75f0202 0x240f4410185a6 0x1fbc432806a82db 0x7ae47b87b680d7))) (q (q (w 0x1fba0fac00902da 0x1c1c0fa81f98906 0xfe40b687b7080e 0x2406d87770fa2) (w 0x1edc00087a681b7 0x1f4406d87ed080a 0xa6c44e40098012 0x1b1c0e78817048e)) (q (w 0x9640e740db863e 0x36e18f80db0d8e 0x240b6c3c90f4d 0x1fba004c0090796) (w 0x406080800b0b4a 0x1fb412d865f03e1 0x40638387d10202 0xaa43db816300d5)))) (q (q (q (w 0x1ae00585790fb6 0x204c4fe8027112d 0x17ec1c68257115e 0x26ac05187870bfa) (w 0x251c516829b052a 0x240ec806b02c7 0x1f6c04b878f0fc2 0x1ae08087070fa2)) (q (w 0x35c03483e90879 0xdcc1bb81810046 0x3640c581390c16 0x96c0f881b50baa) (w 0x1f84004806b0fda 0x1c1c04b87d10f1e 0x240ec81628047 0x1f6c04b878f0fc2))) (q (q (w 0x1a638381e90f6e 0x1e9a035c14100dd 0x11da037c59d01ee 0xe2c12b869b087e) (w 0x26ac051860512c6 0x28e4141829b052a 0x76403787ef128e 0x25c3c787e10012)) (q (w 0x1ac3db80950aaa 0x8c38387d100d2 0x1a40f4843880d3 0x7bc0f540238046) (w 0x1ae01181f900d3 0x1fbc43285530d99 0xaa403589cf00d2 0x7bc3db809f0af2))))) (q (q (q (q (w 0xdcc44e40238046 0x43414d838b089e 0x9644a389ab0ff6 0x1edc04f865f048e) (w 0x1e3c3f0800903de 0x8e3e880230fda 0x1a612382590c6d 0x259423d887d00e9)) (q (w 0x143db806b83ce 0x1e3c3f080090f4e 0x8e3e880230eee 0x1be2fe8691037d) (w 0x15fc35483710e49 0x14c4294838b045e 0x21ac40e83a50752 0x5d204ac09f115e))) (q (q (w 0x2c46140a38016 0x366005820881af 0x2a8207bc00b05a9 0x2c0d241018016) (w 0x4fe005813e8273 0xbf20a0c00b0355 0x2c05a41638016 0x5d600581a0816b)) (q (w 0x8a005c00b01e1 0x2a2011c7a70792 0x27c054c4fb08a2 0xc1e3879b0f42) (w 0xf2c3cf80230012 0x15a078c7ab0046 0xa0c11e896306d6 0x16dc0ec881704d6)))) (q (q (q (w 0x46e09e811a80af 0x153c02b41818a9e 0x1da20c5c02300af 0x3c4004818b00d6) (w 0x1e6c04f87a30efa 0x1da2035c023078e 0x1ac3d4820d0236 0x8c1e3854f0f36)) (q (w 0x299c3d7406b81e2 0xf1c1d981810286 0x3c4011806b0796 0x195c456836080d7) (w 0x11ec4cc869b09f2 0x11141c5886c8287 0x7140a1837300ea 0x153c2db80570ed2))) (q (q (w 0xc3d1877d0976 0x17f451c4057813e 0x1e6c02b87a9012a 0x3c4035879f078e) (w 0x2601180090796 0x8a013c02702a5 0x275a004c009079a 0x277446283a90336)) (q (w 0x20dc02e88b90daa 0x175c31786350bd6 0xe6407b40238abe 0x53c09d80aa80af) (w 0x1ec410687dc80bb 0x2415187c480d7 0x1441d40758fde 0x2002c0090fda))))))) (q (q (q (q (q (q (w 0x28dc3db40958af2 0x184400087b681e3 0x600487c50fda 0x1cd41bf8b1b02c9) (w 0x1c1c03a85c10f4e 0x76401987ed0142 0x1f1429987b70712 0xaaa07bc7770012)) (q (w 0xfe40ca83a514b2 0xe24050870701ee 0x1fb429987b7013e 0x76400487c50066) (w 0x1d63bb80750b82 0x10fc1e78b010f6d 0x1e9c00087d100ea 0x243e287db0066))) (q (q (w 0x1e9c04a80048003 0x1d622c80da8067 0x27c3f0878f0462 0x1f140ec838915a2) (w 0x1edc20784010012 0x1e9c00080050066 0x401980f08003 0x2f2000c0090f8a)) (q (w 0x8f4367400582ae 0x1edc3458034812b 0x1f843c780010066 0x1c3a000c0090f8a) (w 0x27f42ee8641124e 0x1b2c3178007118a 0x76404d808f058e 0xa5c14e84490abe)))) (q (q (q (w 0x4041b5400789ba 0x18a412882728067 0x1a6c108840b0256 0x181400988671026) (w 0x1be40ec8a2d0bf6 0xc3be87a30f42 0x1e7c00080090106 0x24006879c8027)) (q (w 0x1ea437c840d04b6 0x1cac1c1400d8026 0x3400086ff0026 0x96c32f8076801b) (w 0x400480830f8e 0x112401a87828027 0x1a6c2f6803a80ef 0x17ec302819f106e))) (q (q (w 0x91412b8171102e 0xee04b8273145a 0x17ea046c1070119 0xea050c0bd00a2) (w 0x4c00080770bae 0x1f9407f403b801a 0x11e41fc83710c8a 0x18140cf869b08ea)) (q (w 0x91412b8171102e 0x25c1398a2d047a 0xec00085d70896 0x1bea009c72b0026) (w 0x3400089f307a6 0x4e00980090dfa 0x21ac07483d30f5d 0x1ef437f8a2d0bfa))))) (q (q (q (q (w 0x4004800d0026 0x4e1e88000801b 0xee3e488990235 0xe203bc0090f39) (w 0xe0c03b803507a2 0x1cac000800d08da 0xf54000402d805a 0xb6016800d0073)) (q (w 0x3400083d50df1 0x20c3e3400d805a 0x20e00187a0805b 0x3b42ae858d10c5) (w 0x10c42e281390b2e 0x1e7c3d4844904ee 0x20c09e87ab005a 0x33c3b440978ed2))) (q (q (w 0x24000800d012e 0x1c204bc00107a6 0x1e6c08f88bb0546 0x25c3dc876b027a) (w 0x24000802d006a 0x20e0418000812f 0x284c3cf80f90f55 0x24016800d0f52)) (q (w 0x1da40418001012e 0xcc206dc00107a6 0x372078c00301f2 0x1c42a584830066) (w 0x1ebc3b585c501e2 0x3404b80db0f72 0x24000802d006a 0x25604a8644812f)))) (q (q (q (w 0xc06dc3d30f41 0x374411879e81bb 0x10c404a87aa81bb 0x4016800d01ba) (w 0xf4c3d480970012 0x1d8c04a40dd8002 0xc198882300e2 0x401680350f72)) (q (w 0x3743d780970012 0x24000802d006a 0x25e00083d1012b 0x25406ec3d50f35) (w 0x40168035012e 0xf4c03b40958012 0x2042de40978002 0x3cc0ec875d003e))) (q (q (w 0x239c439833b0892 0x1b7c30285eb103a 0x1e8c37086db0dba 0x13ec2af84491526) (w 0x25404b80830f3e 0x1eaa00fc00107a6 0x400f8081819e 0x7e00083d30ed2)) (q (w 0x122078c44b00ed 0x1a6c34786051022 0xad2024c24f030e 0x23c023865503aa) (w 0x12423c8371000a 0x644041877d0f46 0x93c03b818701e2 0x41e9801f012a)))))) (q (q (q (q (q (w 0x7e00083d30f3e 0x61c0c8870d0b79 0x12ec2b787a3011a 0x16f2046c44b0006) (w 0x180413a898d0cde 0x48401886c7036e 0xbbc179831f113a 0x1df43d1801b1442)) (q (w 0xc25d8259048e 0x15ba00dc08d0896 0x20c00d80030976 0x7c04b80950002) (w 0x4371800107a6 0x172409e81748037 0x4e009801a803f 0x6e009800907ad))) (q (q (w 0x1f52018c9f30f61 0x1daa041c7bb13e6 0x152c08d876f13e6 0x5643de40838106) (w 0x1ae03587ca811b 0x17ac348805b0371 0x2dc001867b10d6 0x9a02dc0010012)) (q (w 0x8c03488cb0c26 0x1f0401d84fb0a0e 0x2400080030f7e 0x91c0ec8405013e) (w 0xea4294865f04b2 0x27c006805b0c7a 0x25400987ad080a 0x8e000811f0012)))) (q (q (q (w 0x3b409f80a90f91 0x5bc32f86e9047a 0x27c20280b70046 0x1ef43df87ad0eda) (w 0x3400080030012 0x6e00d8013012a 0x20a011c0030061 0x20a013c0230142)) (q (w 0x1ecc0118027000e 0x4c00087610f02 0x6a2003c01b012a 0x1904301892710e6) (w 0x184400187b10f2a 0x4c04a8001000e 0x1d458040078036 0x2b444d58401081e))) (q (q (w 0x99c3e6878903b2 0x1ebc1c480030f96 0x254000801b000e 0x1ecc00240078026) (w 0x254009820d0f02 0x2405d808c800b 0x254003820d0026 0x146c48e812e8037)) (q (w 0xad40dd85170a32 0x195436986a5007e 0x1b1c1b880471012 0x6c02482dd08f2) (w 0x93c0c383fd0b7a 0x1e04002808f0136 0xc2bc806b0f66 0x8340098009011a))))) (q (q (q (q (w 0x160008095000e 0x1400d804908e9 0x4001857900d6 0x8343d98009011a) (w 0x160098095000e 0x1e243e6868b0f5d 0x4c004808d000a 0x2002c095000e)) (q (w 0x1e002801301ba 0x1efc3b680430075 0x25400080030012 0x7c1418b308013) (w 0x243d1877d0ed2 0x1c002800d0002 0x26002800107aa 0x1c004882900ed))) (q (q (w 0xe400240018002 0x604a81230002 0x522002c033026d 0x44c05140079532) (w 0xf141e387a68013 0x4e06381e8801b 0x5ac3b483f904dd 0x1e843cf84fb1046)) (q (w 0x3441e980010006 0x7a41e8800d005a 0x3e406d401b8026 0x6c1e886e30006) (w 0x360f4800d005a 0x9406883d300b1 0x14110401b8002 0x152c2db83330ed2)))) (q (q (q (w 0x400d83d30f56 0x582002c00301b6 0x1200dc001004a 0x160f48013001a) (w 0x4138825d0635 0x4e10c8492801b 0x2a00fc04111b1 0x29e2005c0010b82)) (q (w 0xd0c10d849305ca 0x8e00080050af2 0x2d2013c12903d1 0x45c11380b303c6) (w 0x21405884af00fe 0xc600081e90b7e 0x180c02e865512d5 0x22c05880bd1096))) (q (q (w 0xc00285790046 0xaa40498309047a 0x40f4802501a2 0xce4098adc8047) (w 0xc06d83330045 0x11240e1402383d2 0x12bc3d586f900a2 0x8c0028769019e)) (q (w 0x7a41e98093004e 0xc1e987a10002 0xf4c0f4403983d2 0x253c1f1868e8077) (w 0x152c01886f9081a 0x3e401d87690f56 0x8c0f48005024a 0x1e82002c039004e))))))))) (q (q (q (q (q (q (q (w 0x7a400180050076 0x1412181e8800b 0x8e08a8110800b 0x2ac0c481670025) (w 0x24009c0010126 0x6f402f81e30156 0x4cc049807f03a2 0x1c8a004c001028a)) (q (w 0x9e00081f30432 0x262c0bd8ae30971 0x181440e8967020a 0xc634d86910cae) (w 0xe605e807d09b5 0x22c22882b70179 0x10143f68207044a 0x11b42ce85cf07f2))) (q (q (w 0x400287b70eee 0x43bb809302ba 0x1a6c4b282408077 0x2f430186050caa) (w 0xfc1b881da807f 0x1e6401d87071656 0x143db8777051a 0x16143f6403b8fc2)) (q (w 0x864272823d04e2 0x28c416c815b0932 0x176c348886b103a 0x1c1c0cb84070dda) (w 0x143db8009028a 0xfe00081330126 0x72408e895b010d 0xa2c30e86930366)))) (q (q (q (w 0xf40b989ae8087 0xa4c32080fb10e6 0x75c2a2818f0d72 0x10c045809d03da) (w 0xfec20187ed040e 0x1f8400287b7080a 0xfc3bb81330126 0x24c02140478002)) (q (w 0x401f87770266 0x52c09880868093 0x18c37680fb0146 0x63c0228293021e) (w 0x81c0f6828b0a8a 0x24c1a081330fda 0x10d407240458002 0xb7c16780eb0196))) (q (q (w 0x63c24a8493026a 0x4cc00281ed0a8a 0x42a980930682 0x11143338a8280a3) (w 0x24ec0c3864f089e 0x1f14028823d0562 0x1f8423683270516 0x143db85790fde)) (q (w 0x27402285790ba2 0x11b402380490116 0xec3bb80050f6e 0x152201dc5d7007e) (w 0x116000829300ae 0x1ddc01d8b2b0085 0x1edc0498133007e 0x22aa01dc001000a))))) (q (q (q (q (w 0x2f40e585fb1026 0x143db803f88a2 0x31430640438fc2 0x209414c80730c12) (w 0x51c22881cb0f32 0x175c0218091053e 0xec3f080050f6e 0x11c43ed4043819a)) (q (w 0x1f14145833305ce 0x3d43bb8047838a 0xd43f687c5040e 0xec00287b708da) (w 0x12600080430fde 0x8da023c327008d 0x14a41c583710bfe 0x43414d82950bfa))) (q (q (w 0x10144a380bd11c2 0x12540d7849280a3 0x16630181c080af 0x15c26286970fb5) (w 0x1edc0f681d70a8a 0x73202bc001000a 0x23e416c807b09d2 0x304376804f045a)) (q (w 0x1a6434d86051322 0x58c01e8b2312f6 0x274202857901f6 0x190403780510122) (w 0x143db87e100b2 0x13a40c282a4807b 0x35c2bf85830332 0x3c0c780450aba)))) (q (q (q (w 0x2742028047007a 0x1904037881d00a2 0x143db87e100b2 0x1a007c0010aa6) (w 0x12fc09380110452 0x1d843e24007824a 0x1f6c24484c5001e 0x40c08b8119000e)) (q (w 0x190431086a500ae 0x274048806f00b2 0x1ddc03f80510116 0xec3f085d7008e) (w 0x101402187ef019a 0x400287b70092 0x9c407a87c4801f 0x1fbc3bb80350fda))) (q (q (w 0x11b401f804700a2 0x43f080050f6e 0x1c1c2038b2b0bae 0xec00287b7001e) (w 0x3c23683dc801f 0x81407e400f800a 0xdc0f940118002 0x7dc11e8026806f)) (q (w 0x344013403b8abe 0xda013c0010126 0xd0a01bc001000a 0x24c02f8313015a) (w 0x59c140403d8002 0xd0c0f184930626 0x24c0f281f30436 0x34401b403f8002)))))) (q (q (q (q (q (w 0xde0008093004a 0x10e00080ed0281 0x1162ed83c10d7d 0x2ec055828b0509) (w 0x24c2368005007a 0x1940af40478002 0xfc3fa890f0dce 0x1ee402386a3105a)) (q (w 0x1eb441187bb1176 0x13341548003000a 0x3c0128093079a 0x101401d40478002) (w 0x238201dcb41005a 0x17341c4801b035a 0x1403887c90bf2 0x9404982a908da))) (q (q (w 0x68c05140498002 0xf4055801301a6 0x4600080930022 0x17f40de823d0305) (w 0x13c03180c3031e 0xfc045890f02be 0x12445d85f90022 0x24c01280470076)) (q (w 0x13341548003000a 0x4e000800f079a 0x4a016c0350059 0x9400840138666) (w 0xaa008c001099a 0xc400a896d0cf6 0x5e422387010022 0x54451080df009a)))) (q (q (q (w 0xcc43df88b1005a 0xf3400980bf0f62 0x3c00185d7000a 0x4c002879a8027) (w 0xb6401486f8802b 0x17342c782070932 0x8f4154846d0b3a 0x81c3d440298002)) (q (w 0xd62015c001006e 0x2bc49d8179089e 0xac20285d70516 0xdc11e80d90332) (w 0x400a800f0026 0x22c0da87a88057 0xa0432b81e303ca 0x1740d98189056a))) (q (q (w 0x1eac45d80611096 0x8f400a80290056 0x34401b827d0ab6 0x3c0018093004a) (w 0x400280130552 0xc00987a10666 0x1840b54013801e 0x341e680090f5a)) (q (w 0x229c06880850126 0xc00280cf0f76 0x56002879b0002 0x9243d680f90f75) (w 0x1418e84cd079a 0x1dac3cd8001002a 0xddc06a4015800a 0x65c11e86fd0dd2))))) (q (q (q (q (w 0x157c3b680270012 0x101406880930096 0x401283cd005a 0x1bc4435835c8053) (w 0x1f24385819701d2 0x13c0af402b8ef6 0x29f404c890f10d2 0xac12486f7007e)) (q (w 0x24c00180050022 0xb4202857901a2 0x4c00a8025079a 0x1c02015c001001e) (w 0x22c411e807f095a 0x157c01480270ee2 0xf3401684050056 0x4c00a8003000a))) (q (q (w 0x9e000800f004a 0x403f82070b99 0x160c3a786ca8053 0x3403087a90abe) (w 0x167427d80290ed2 0x6c01b823d08da 0x14068809304fa 0x1da2006c001004a)) (q (w 0x9c3d0800d0102 0x3600780130006 0xb200dc1cb12b1 0x274c00a8027879a) (w 0xf340ce4029824a 0xa600a80030052 0x1c14d82950215 0x188435283050422)))) (q (q (q (w 0x274048881d0c82 0x1014028806f00b2 0x1dcc003c001024a 0x1a015c015004e) (w 0x133401582490fd2 0x400a8029004e 0x1dc4569822a800f 0x1c000800301c2)) (q (w 0x6a003c4cd0052 0x1c00a84fb0f46 0x6e00180070f42 0x1ea2013c0070ed1) (w 0x400186430326 0xb442c88990456 0xa60008405006a 0x16fc02180450dc9))) (q (q (w 0x21400184bb0f56 0x5401380290002 0x9e092801b000e 0xfe40ee822100c1) (w 0x268c01c40298002 0x9c3b480050052 0x6c0038015024a 0x175c00680070f42)) (q (w 0x1e009800f0006 0x45a006c0010109 0x4124400f8002 0x5600080a68027) (w 0xd0200dc00100fd 0x401240278002 0x60008092804b 0xd32014c0670f79))))))) (q (q (q (q (q (w 0x18ec5a5886b0212 0xae11d821305e6 0x25ea018c0790f6d 0x5f431b80a50042) (w 0x24a4107852b03be 0x17ec33986870c66 0x2a14401864d0d96 0x86096812b0712)) (q (w 0x27a45a582530149 0x26aa01bc179041e 0xee09580a51002 0x7c04e84eb0b79) (w 0xec12989cb127a 0x7841c4845508b2 0xa2c01080370a56 0x104c01c401f82f2))) (q (q (w 0x1f42010c7071656 0x1c3cf8007079a 0x1c00287af0052 0xf2c3d383c90053) (w 0x269c16540378052 0x1e6c1ea87b68073 0xb441d403b800a 0x2459e402d8bf2)) (q (w 0x1401b80308013 0x2445a589288063 0xa41ea8030807b 0xc4033879c8063) (w 0xa601b80290076 0x2942ee80530171 0x24a42958969118a 0x204c40e85df041e)))) (q (q (q (w 0x193c328812b025a 0x72415982e70c9a 0x5b43e8403182f2 0xee3e28037800e) (w 0x2d2c179801d159d 0x7c315823b13b2 0xc43f0803d006a 0x243bb87e10bae)) (q (w 0x143db87a7006a 0x8c043401d8076 0x15c4064818d00c6 0xb7c344801709ee) (w 0x290424a84930bde 0x4cc3f780010912 0x1f6c145801c8003 0x1ddc02687070002))) (q (q (w 0x643e887a70012 0x1edc003803b006a 0x1e7a000c0050052 0x13437f4009800e) (w 0x241e680110f7a 0x400380050f5e 0x244da83ee8013 0xa400080d1004a)) (q (w 0x260b489fa8003 0x16c42d7850d01ad 0xbc01340119082 0x1bb40e9804f0206) (w 0x2afc4c8814d0292 0x144c2fd861b06f6 0x6c40d981a70066 0x4942d882c309f2))))) (q (q (q (q (w 0x6c2e087db0f4e 0x554462401781de 0x14ac29385630eb2 0x2ba401581771696) (w 0xb6c09282831082 0x6625f856f05de 0xe200ec0210059 0xcd42fd867303c2)) (q (w 0x10fc3448aad12ae 0x1ddc00c801d002e 0x15bc00482db05de 0x175c3ed8125097e) (w 0x1fbc3f0802d0002 0x1c3e887c50712 0x1401487b7006e 0x154408817e802f))) (q (q (w 0x19341d0803d0082 0x1f844fd828b04f6 0xc4439a40198712 0x13145208495032a) (w 0x1704008800f0912 0x3e00283db0aa2 0xe2401689a90e0d 0x2241f840118f8a)) (q (w 0x1b407380e3002a 0x1a1c30289910dda 0x10fc34488030852 0x1ddc00d80ef001e) (w 0x126c24485510032 0x443f785d7002e 0x1c3e880370f8a 0x1401487b70002)))) (q (q (w 0x3e0e386ea800b 0x133400980090edd 0x1f543e581250f3e 0x140018029000e) (w 0xa41f740078002 0x1e82004c007000a 0x400383d50666 0x1b92008c0050006)) (q (w 0x3400586d9001e 0x49400184bb0ed2 0x4400183d50f42 0x400280070012) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h15 h16 h27 h28 h36 h44 h56 h58 h59 h64 h91 h108 h114 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596745 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1328,Z2335,Z3436⟩,⟨Z404,Z1550,(R u108 Z2480 108),Z3719⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,(R u56 Z2814 56),Z3954⟩,⟨(R u21 Z1082 21),Z2050,(R (R Z3180 u58 58) u64 64),Z4081⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1444 u76 76) u91 91),Z2365,Z3514⟩,⟨Z478,Z1583,Z2604,Z3787⟩,⟨Z943,(R u101 Z1889 101),(R (R u56 Z2883 56) u64 64),Z3998⟩,⟨(R u21 Z1142 21),Z2135,(R (R Z3232 u59 59) u64 64),(R Z4107 u36 36)⟩⟩,⟨⟨(R u1 Z92 1),Z1503,Z2383,Z3578⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1655,(R (R (R Z2671 u36 36) u50 50) u60 60),Z3854⟩,⟨Z993,(R u37 Z1913 37),(R u121 Z2941 121),Z4028⟩,⟨(R u56 Z1197 56),(R u108 Z2205 108),Z3300,Z4127⟩⟩,⟨⟨Z180,Z1527,Z2416,Z3645⟩,⟨Z719,(R u114 Z1752 114),(R u101 (R u85 Z2745 85) 101),Z3886⟩,⟨Z1041,(R u37 Z1973 37),(R u57 Z3111 57),Z4048⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),Z3327,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1339 u122 122),Z2343,Z3449⟩,⟨Z455,(R u27 Z1558 27),(R u121 (R u114 Z2516 114) 121),Z3746⟩,⟨(R Z906 u50 50),(R u108 Z1846 108),Z2832,Z3959⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),Z3188,Z4085⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1452 21),Z2370,Z3522⟩,⟨Z492,Z1606,(R Z2618 u59 59),Z3795⟩,⟨(R u27 Z953 27),(R u101 Z1894 101),(R u57 Z2924 57),Z4008⟩,⟨(R u85 Z1166 85),(R (R Z2143 u44 44) u58 58),(R Z3237 u59 59),(R Z4112 u36 36)⟩⟩,⟨⟨(R u65 Z118 65),Z1510,Z2388,Z3603⟩,⟨Z651,(R u37 (R u1 Z1666 1) 37),Z2681,Z3872⟩,⟨(R Z1011 u28 28),(R u101 Z1936 101),(R (R u121 Z2945 121) u122 122),Z4033⟩,⟨(R u56 Z1202 56),(R u108 Z2254 108),Z3309,Z4132⟩⟩,⟨⟨(R Z270 u5 5),Z1533,(R Z2431 u79 79),Z3665⟩,⟨(R (R u15 (R Z747 u11 11) 15) u16 16),(R u114 Z1758 114),(R u56 Z2768 56),Z3908⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),Z3129,(R Z4067 u36 36)⟩,⟨(R Z1282 u91 91),(R u37 Z2291 37),Z3337,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2347,Z3488⟩,⟨(R u12 Z463 12),Z1562,(R (R u114 Z2588 114) u122 122),Z3759⟩,⟨Z923,(R u108 Z1855 108),(R Z2853 u120 120),Z3987⟩,⟨(R u85 Z1108 85),(R u57 Z2080 57),Z3204,(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1481 85),Z2374,Z3564⟩,⟨Z504,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2641,Z3824⟩,⟨Z968,(R u101 Z1901 101),(R u57 Z2928 57),Z4016⟩,⟨(R u85 Z1171 85),(R Z2168 u122 122),Z3261,Z4117⟩⟩,⟨⟨(R u12 Z149 12),Z1514,(R u15 Z2392 15),Z3616⟩,⟨Z689,(R u101 (R u65 Z1692 65) 101),(R u114 Z2689 114),Z3876⟩,⟨Z1017,(R u101 Z1940 101),(R u121 Z3036 121),(R Z4038 u36 36)⟩,⟨Z1219,(R u108 Z2261 108),(R Z3316 u120 120),(R Z4138 u60 60)⟩⟩,⟨⟨(R Z298 u69 69),Z1539,(R (R Z2456 u44 44) u64 64),Z3691⟩,⟨Z823,Z1784,(R u114 Z2797 114),Z3917⟩,⟨(R u85 Z1068 85),(R u56 Z2019 56),(R u121 Z3143 121),Z4072⟩,⟨(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),Z3351,Z4167⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1433,Z2358,Z3505⟩,⟨(R u12 Z472 12),(R u15 Z1569 15),(R (R u114 Z2593 114) u122 122),Z3763⟩,⟨(R u114 Z929 114),Z1867,(R u56 Z2875 56),(R Z3994 u36 36)⟩,⟨Z1129,(R u121 Z2106 121),(R Z3209 u122 122),Z4102⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1490 85),Z2378,Z3572⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z1650,Z2645,Z3830⟩,⟨(R Z983 u91 91),(R u37 Z1907 37),(R u121 Z2937 121),(R Z4022 u36 36)⟩,⟨Z1190,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3293,Z4122⟩⟩,⟨⟨(R Z164 u36 36),Z1518,(R u15 Z2400 15),Z3620⟩,⟨(R Z697 u16 16),Z1712,(R u37 (R u21 Z2719 21) 37),Z3881⟩,⟨Z1036,(R u37 Z1959 37),(R u108 Z3097 108),Z4043⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u108 (R Z2272 u76 76) 108),Z3322,Z4149⟩⟩,⟨⟨(R Z379 u16 16),Z1543,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3713⟩,⟨(R u21 (R u1 Z849 1) 21),Z1798,Z2806,(R Z3949 u36 36)⟩,⟨(R u21 Z1077 21),(R Z2033 u36 36),Z3158,Z4077⟩,⟨Z1316,Z2329,Z3417,Z1316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1336 u122 122),Z2340,Z3437⟩,⟨Z406,Z1553,Z2485,Z3721⟩,⟨Z883,Z1810,(R u56 Z2815 56),Z3955⟩,⟨(R u21 Z1083 21),Z2055,(R (R Z3181 u58 58) u64 64),Z4082⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1445 u76 76) u91 91),Z2367,Z3515⟩,⟨Z479,Z1588,Z2613,Z3789⟩,⟨(R u27 Z944 27),(R u101 Z1890 101),(R (R u56 Z2884 56) u64 64),Z3999⟩,⟨(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),(R Z4108 u36 36)⟩⟩,⟨⟨(R u1 Z104 1),Z1504,Z2385,Z3579⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1656,(R u114 Z2675 114),Z3861⟩,⟨Z995,(R u101 Z1932 101),(R u121 Z2942 121),Z4029⟩,⟨Z1199,(R u108 Z2250 108),Z3302,Z4128⟩⟩,⟨⟨Z183,Z1529,Z2420,Z3649⟩,⟨Z721,(R u114 Z1754 114),(R u101 (R u85 Z2746 85) 101),Z3903⟩,⟨(R u21 Z1048 21),(R u101 Z1985 101),(R u57 Z3112 57),Z4049⟩,⟨(R u121 Z1268 121),(R u37 Z2284 37),Z3328,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1340 u122 122),Z2344,Z3458⟩,⟨Z459,(R u27 (R u15 Z1559 15) 27),(R u114 Z2574 114),Z3749⟩,⟨(R Z908 u50 50),(R u108 Z1849 108),Z2849,Z3960⟩,⟨(R u85 Z1105 85),(R u57 Z2070 57),Z3192,Z4086⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1455 21),Z2371,Z3524⟩,⟨Z495,Z1608,Z2630,Z3816⟩,⟨(R u27 Z954 27),(R u101 Z1895 101),(R u57 Z2925 57),(R Z4011 u60 60)⟩,⟨(R u85 Z1167 85),(R u108 Z2147 108),Z3258,(R Z4113 u36 36)⟩⟩,⟨⟨(R u65 Z126 65),Z1511,(R u15 Z2389 15),Z3613⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R u1 Z1672 1) 37),Z2682,Z3873⟩,⟨(R Z1013 u28 28),(R u101 Z1937 101),(R u121 Z3026 121),Z4035⟩,⟨Z1213,(R u108 Z2255 108),(R Z3311 u120 120),Z4134⟩⟩,⟨⟨Z287,Z1536,(R Z2433 u79 79),Z3666⟩,⟨(R (R u15 (R Z749 u11 11) 15) u16 16),Z1760,Z2773,Z3909⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R u121 Z3132 121),Z4068⟩,⟨Z1288,(R u101 Z2304 101),Z3339,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2348,Z3491⟩,⟨Z469,(R u15 Z1563 15),(R (R u114 Z2589 114) u122 122),Z3760⟩,⟨(R u114 Z924 114),(R u108 Z1859 108),(R Z2855 u120 120),Z3988⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R Z3205 u122 122),Z4099⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1482 85),Z2375,Z3566⟩,⟨Z505,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2642,Z3826⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4017⟩,⟨Z1182,Z2170,Z3262,Z4118⟩⟩,⟨⟨(R u12 Z152 12),Z1515,Z2394,Z3617⟩,⟨Z690,(R u101 (R u65 Z1698 65) 101),Z2693,Z3878⟩,⟨Z1020,(R u101 Z1941 101),(R u121 Z3037 121),Z4039⟩,⟨Z1222,(R u108 Z2263 108),Z3317,Z4139⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1540,(R (R Z2457 u16 16) u44 44),Z3707⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R u114 Z2798 114),Z3943⟩,⟨(R u85 Z1073 85),(R u56 Z2025 56),(R u121 Z3144 121),Z4073⟩,⟨(R Z1313 u58 58),(R u101 Z2320 101),Z3380,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨Z35,Z1435,Z2359,Z3508⟩,⟨(R u12 Z473 12),(R u27 (R u15 Z1570 15) 27),Z2594,Z3764⟩,⟨Z930,(R u37 Z1873 37),(R u56 Z2878 56),Z3995⟩,⟨(R u21 Z1130 21),(R u121 Z2109 121),(R Z3210 u122 122),(R Z4103 u36 36)⟩⟩,⟨⟨Z87,(R u85 Z1493 85),Z2379,Z3574⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z1651,Z2646,Z3832⟩,⟨(R Z988 u91 91),(R u37 Z1908 37),(R u121 Z2938 121),Z4023⟩,⟨(R u56 Z1191 56),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3294,Z4123⟩⟩,⟨⟨Z173,Z1519,(R u15 Z2401 15),Z3632⟩,⟨Z710,Z1730,(R u37 (R u21 Z2720 21) 37),Z3882⟩,⟨Z1037,(R u37 Z1960 37),(R Z3100 u122 122),Z4044⟩,⟨(R u57 Z1242 57),(R u108 (R Z2273 u76 76) 108),Z3323,(R Z4151 u60 60)⟩⟩,⟨⟨Z400,Z1544,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3715⟩,⟨(R u85 (R u65 Z862 65) 85),Z1799,(R u56 Z2811 56),Z3950⟩,⟨(R u21 Z1078 21),Z2042,Z3167,Z4078⟩,⟨Z1319,Z2330,Z3432,Z1319⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1337 u122 122),Z2341,Z3439⟩,⟨(R u65 Z449 65),(R u27 Z1554 27),Z2488,Z3722⟩,⟨Z894,Z1811,Z2823,Z3956⟩,⟨(R u21 Z1085 21),(R Z2058 u120 120),(R (R Z3184 u58 58) u64 64),Z4083⟩⟩,⟨⟨(R u1 Z44 1),Z1447,Z2368,Z3517⟩,⟨Z484,(R (R Z1600 u79 79) u91 91),(R Z2615 u59 59),Z3791⟩,⟨(R u27 Z945 27),(R u101 Z1891 101),(R (R u56 Z2885 56) u64 64),Z4000⟩,⟨(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),(R Z4109 u36 36)⟩⟩,⟨⟨(R Z113 u11 11),Z1506,(R u15 Z2386 15),Z3598⟩,⟨(R Z643 u5 5),Z1657,(R u114 Z2676 114),Z3866⟩,⟨Z999,(R u101 Z1933 101),(R u121 Z2943 121),(R Z4031 u60 60)⟩,⟨(R u56 Z1200 56),(R u108 Z2251 108),Z3303,(R Z4130 u60 60)⟩⟩,⟨⟨Z186,Z1530,Z2425,Z3651⟩,⟨Z722,(R u114 Z1755 114),Z2753,(R Z3906 u36 36)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u57 Z3117 57),Z4065⟩,⟨(R u121 Z1271 121),(R u37 Z2285 37),Z3331,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2345,Z3465⟩,⟨(R u12 Z460 12),(R u27 Z1560 27),(R u114 Z2580 114),Z3756⟩,⟨Z920,(R u108 Z1852 108),Z2850,Z3982⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),Z3198,Z4089⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1456 21),Z2372,Z3525⟩,⟨Z502,(R (R Z1627 u16 16) u28 28),Z2636,Z3817⟩,⟨(R u27 Z956 27),(R u101 Z1896 101),(R u57 Z2926 57),(R Z4012 u60 60)⟩,⟨(R u85 Z1168 85),(R u108 Z2156 108),Z3259,Z4114⟩⟩,⟨⟨(R u65 Z130 65),Z1512,Z2390,Z3614⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),(R u114 Z2687 114),Z3874⟩,⟨(R Z1014 u28 28),(R u101 Z1938 101),(R u121 Z3027 121),Z4036⟩,⟨Z1214,(R u108 Z2257 108),(R Z3314 u120 120),Z4135⟩⟩,⟨⟨Z288,Z1537,Z2435,Z3668⟩,⟨Z817,Z1765,(R Z2778 u50 50),(R Z3915 u60 60)⟩,⟨(R u85 Z1064 85),(R u101 Z2000 101),(R u121 Z3137 121),Z4069⟩,⟨(R (R Z1310 u28 28) u58 58),(R u101 Z2307 101),Z3340,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2353,Z3495⟩,⟨(R u12 Z470 12),(R u27 (R u15 Z1565 15) 27),(R (R u114 Z2591 114) u122 122),Z3761⟩,⟨(R u114 Z925 114),(R u108 Z1862 108),(R Z2856 u120 120),Z3992⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),(R Z3206 u122 122),Z4100⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1484 85),Z2376,Z3569⟩,⟨(R Z506 u76 76),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2643,Z3828⟩,⟨Z972,Z1905,(R u121 Z2935 121),Z4019⟩,⟨Z1187,(R (R Z2191 u44 44) u59 59),Z3263,Z4119⟩⟩,⟨⟨(R u12 Z155 12),Z1516,(R u15 Z2395 15),Z3618⟩,⟨Z691,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3879⟩,⟨Z1023,Z1957,(R u121 Z3039 121),Z4040⟩,⟨Z1225,(R u108 Z2266 108),Z3318,Z4140⟩⟩,⟨⟨Z360,Z1541,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3708⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1788 u36 36),Z2799,Z3944⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2026,(R u121 Z3150 121),Z4074⟩,⟨(R (R Z1314 u28 28) u58 58),(R u101 Z2322 101),Z3395,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1438,Z2361,Z3510⟩,⟨(R u12 Z474 12),(R u27 Z1571 27),Z2598,Z3774⟩,⟨Z936,(R u37 Z1875 37),(R (R u56 Z2880 56) u64 64),Z3996⟩,⟨(R u21 Z1131 21),Z2112,Z3211,(R Z4104 u36 36)⟩⟩,⟨⟨Z88,Z1500,Z2381,Z3575⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z1653,Z2647,Z3833⟩,⟨Z989,(R u37 Z1910 37),(R u121 Z2939 121),Z4024⟩,⟨Z1193,(R u108 Z2198 108),Z3296,Z4124⟩⟩,⟨⟨Z174,Z1521,Z2411,Z3637⟩,⟨Z712,(R (R Z1735 u36 36) u50 50),(R u101 (R u85 Z2736 85) 101),Z3883⟩,⟨Z1038,(R u37 Z1969 37),Z3105,Z4045⟩,⟨(R u57 Z1245 57),(R u108 (R Z2275 u76 76) 108),Z3325,Z4152⟩⟩,⟨⟨Z401,Z1545,(R u108 Z2473 108),Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),Z1800,(R u56 Z2812 56),Z3951⟩,⟨(R u21 Z1080 21),Z2044,Z3168,(R Z4079 u36 36)⟩,⟨Z1322,Z2332,Z3433,Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1338 u122 122),Z2342,Z3445⟩,⟨(R u65 Z450 65),(R u15 Z1556 15),(R Z2511 u50 50),Z3724⟩,⟨Z897,Z1813,Z2824,(R Z3958 u60 60)⟩,⟨(R u85 Z1103 85),Z2064,Z3186,Z4084⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1449 21),Z2369,Z3521⟩,⟨Z491,(R (R Z1605 u79 79) u91 91),(R Z2616 u59 59),Z3792⟩,⟨Z946,(R u101 Z1892 101),(R u57 Z2923 57),Z4004⟩,⟨(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),(R (R Z3236 u59 59) u64 64),(R (R Z4111 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z117 65),Z1507,Z2387,Z3602⟩,⟨Z650,Z1658,(R u114 Z2677 114),Z3869⟩,⟨(R Z1010 u28 28),(R u101 Z1934 101),(R u121 Z2944 121),Z4032⟩,⟨(R u56 Z1201 56),(R u108 Z2252 108),Z3306,Z4131⟩⟩,⟨⟨(R Z191 u76 76),Z1532,(R Z2430 u79 79),Z3661⟩,⟨Z723,(R u114 Z1757 114),(R u56 Z2767 56),Z3907⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R u57 Z3118 57),Z4066⟩,⟨(R u121 Z1280 121),(R u37 Z2287 37),Z3333,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2346,Z3467⟩,⟨(R u12 Z462 12),(R u15 Z1561 15),(R u114 Z2586 114),Z3758⟩,⟨(R u114 Z922 114),(R u108 Z1853 108),Z2851,Z3984⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),Z3199,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1475 85),Z2373,Z3563⟩,⟨Z503,(R (R Z1628 u28 28) u64 64),Z2639,Z3823⟩,⟨Z959,(R u101 Z1898 101),(R u57 Z2927 57),Z4014⟩,⟨(R u85 Z1170 85),(R u108 Z2158 108),Z3260,Z4115⟩⟩,⟨⟨Z141,Z1513,(R u15 Z2391 15),Z3615⟩,⟨Z688,(R u37 (R u1 Z1678 1) 37),(R u114 Z2688 114),Z3875⟩,⟨(R Z1015 u28 28),(R u101 Z1939 101),(R u121 Z3028 121),Z4037⟩,⟨Z1216,(R u108 Z2260 108),(R Z3315 u120 120),Z4136⟩⟩,⟨⟨(R Z296 u69 69),Z1538,Z2437,Z3670⟩,⟨Z819,Z1782,(R u114 Z2796 114),Z3916⟩,⟨(R u85 Z1066 85),Z2011,(R u121 Z3138 121),Z4070⟩,⟨(R (R Z1311 u28 28) u58 58),(R u101 Z2313 101),Z3341,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1431,Z2354,Z3501⟩,⟨(R u12 Z471 12),(R u27 Z1566 27),(R (R u114 Z2592 114) u122 122),Z3762⟩,⟨(R u114 Z927 114),(R u108 Z1864 108),(R u56 Z2869 56),(R Z3993 u36 36)⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R Z3207 u122 122),Z4101⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1488 85),Z2377,Z3570⟩,⟨(R Z507 u76 76),Z1633,Z2644,Z3829⟩,⟨Z981,(R u37 Z1906 37),(R u121 Z2936 121),Z4020⟩,⟨(R u56 Z1189 56),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3291,(R Z4121 u60 60)⟩⟩,⟨⟨(R u12 Z158 12),Z1517,Z2399,Z3619⟩,⟨(R Z694 u16 16),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3880⟩,⟨Z1029,Z1958,Z3085,Z4041⟩,⟨Z1235,(R u108 (R Z2271 u76 76) 108),Z3321,Z4148⟩⟩,⟨⟨Z372,Z1542,(R (R Z2459 u16 16) u64 64),Z3710⟩,⟨(R u21 (R u1 Z847 1) 21),Z1797,(R Z2803 u120 120),Z3946⟩,⟨Z1076,(R u56 Z2031 56),Z3155,(R Z4076 u60 60)⟩,⟨Z1315,Z2325,Z3399,Z1315⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1441 u76 76) u91 91),Z2362,Z3512⟩,⟨(R u12 Z475 12),(R u27 (R u15 Z1572 15) 27),Z2601,Z3784⟩,⟨(R u27 Z941 27),(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2881 56) u64 64),Z3997⟩,⟨(R u21 Z1140 21),Z2117,Z3227,(R Z4105 u36 36)⟩⟩,⟨⟨(R u1 Z91 1),Z1501,Z2382,Z3577⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1654,(R u56 Z2654 56),Z3835⟩,⟨Z992,(R u37 Z1911 37),(R u121 Z2940 121),Z4025⟩,⟨(R u56 Z1195 56),(R u108 Z2201 108),Z3297,Z4126⟩⟩,⟨⟨Z177,Z1524,Z2414,Z3641⟩,⟨Z715,(R u114 Z1750 114),(R u101 (R u85 Z2742 85) 101),Z3885⟩,⟨Z1039,(R u37 Z1972 37),(R u57 Z3106 57),(R Z4047 u60 60)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2276,Z3326,Z4153⟩⟩,⟨⟨Z402,Z1546,(R u108 Z2474 108),Z3718⟩,⟨(R u85 (R u65 Z873 65) 85),Z1801,(R u56 Z2813 56),Z3952⟩,⟨(R u21 Z1081 21),Z2048,(R (R Z3179 u58 58) u64 64),(R Z4080 u36 36)⟩,⟨Z1325,Z2333,Z3434,Z1325⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
