import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2721405 : Store4 := (node (node (node (node (node (lf 548871) (lf 1466419) (lf 17114603743) (lf 3506497)) (node (lf 95118293049477) (lf 106115557187765) (lf 7315693613) (lf 3441023)) (node (lf 8117414155484147122316) (lf 11953940561512599404548) (lf 2056371) (lf 1597608)) (node (lf 1532077) (lf 62128917192721) (lf 141303956250817) (lf 16643981379))) (node (node (lf 2483101701) (lf 1387141674136125460) (lf 8634112179769926238370) (lf 3375445)) (node (lf 10134659219) (lf 4362592303) (lf 110620845065368920025317422) (lf 11275567132)) (node (lf 1368227) (lf 13490512007) (lf 2089207) (lf 116560312827956)) (node (lf 7315365933) (lf 1745107) (lf 3547567) (lf 14227955796))) (node (node (lf 1543577607) (lf 105015642841255) (lf 1099008066820014244) (lf 3424613)) (node (lf 46732801122309) (lf 864796144299327662) (lf 62129722499121) (lf 12080021539)) (node (lf 125905692565637) (lf 1695939) (lf 1007675) (lf 12214689846)) (node (lf 7449468967) (lf 2023623) (lf 3227941) (lf 136354743648356))) (node (node (lf 1140924421) (lf 16845889723) (lf 66528037642343) (lf 3424633)) (node (lf 12282159239) (lf 9445602264933595480224) (lf 1007667) (lf 15302156388)) (node (lf 127005875364007) (lf 15906480269) (lf 1720444884026638398) (lf 139650862661696)) (node (lf 62126769446929) (lf 14967070875) (lf 3375413) (lf 62126769446929)))) (node (node (node (lf 1204357) (lf 3691405331) (lf 1144037465621479630) (lf 3227973)) (node (lf 113261375783055) (lf 106115557138589) (lf 132507057627309) (lf 98965710602256)) (node (lf 6375858199) (lf 125907571875973) (lf 9224480056518695862450) (lf 15302197348)) (node (lf 1925295) (lf 132506252353743) (lf 1157561459784024256) (lf 14228717652))) (node (node (lf 2483200005) (lf 134702322458773) (lf 59930162274341) (lf 3490133)) (node (lf 12013756563) (lf 8523341883) (lf 132507192058031) (lf 13087506460)) (node (lf 55528894341157) (lf 8486430125394151096454) (lf 2023607) (lf 12080472116)) (node (lf 12684992677) (lf 14698569875) (lf 3227913) (lf 139652204838996))) (node (node (lf 4764917767) (lf 855784546461073558) (lf 13208337187768711561254) (lf 3309933)) (node (lf 117108525670533) (lf 1441187619047702576) (lf 13577312604388730732592) (lf 12885426211)) (node (lf 1368103) (lf 1925339) (lf 17114816699) (lf 139650191573046)) (node (lf 16040468655) (lf 1745097) (lf 3211559) (lf 131956831289446))) (node (node (lf 110512261111943) (lf 35738222026805) (lf 909419) (lf 3539321)) (node (lf 153933104447496) (lf 565315) (lf 1666398938913718322) (lf 1335403)) (node (lf 8486322024707295297670) (lf 6375989319) (lf 9445881521099734106302) (lf 14228676692)) (node (lf 106114751783057) (lf 1008927827197329612) (lf 3522869) (lf 106114751783057)))) (node (node (node (lf 1335431) (lf 12148170899) (lf 193520556818512) (lf 3342663)) (node (lf 44531361882121) (lf 851282596235411612) (lf 69826572574823) (lf 116557896908816)) (node (lf 123708011454609) (lf 7822338331541218279556) (lf 16443547861) (lf 16107503728)) (node (lf 1417261) (lf 132505178579089) (lf 3227907) (lf 1638507))) (node (node (lf 11074084997) (lf 1098977826827436180) (lf 13134568224772871192612) (lf 3375457)) (node (lf 3556941843) (lf 8523341871) (lf 140203773452463) (lf 125354795368476)) (node (lf 99517413531813) (lf 13490495625) (lf 3080313) (lf 139650057355316)) (node (lf 15906349229) (lf 1531270608053633044) (lf 3408153) (lf 15772418144))) (node (node (lf 10134610055) (lf 1107989974220062870) (lf 1108016365720846534) (lf 3375473)) (node (lf 1237015) (lf 175926223011888) (lf 141303419117745) (lf 1597603)) (node (lf 10846928735012479320070) (lf 7315529805) (lf 208915397443644) (lf 116561118134336)) (node (lf 12819226767) (lf 2040009) (lf 3195179) (lf 16108052592))) (node (node (lf 110512261177481) (lf 35738221977645) (lf 1925347) (lf 3391869)) (node (lf 6107144219) (lf 1614019) (lf 2007251) (lf 16643981347)) (node (lf 96768366002340) (lf 13893165199) (lf 9408965512754617893054) (lf 15302418532)) (node (lf 132503030833321) (lf 69825498701903) (lf 3506487) (lf 132503030833321)))) (node (node (node (lf 873787397950718084) (lf 6863008549520194945170) (lf 15101206689) (lf 3293515)) (node (lf 7674566190327676371080) (lf 69823350956091) (lf 69826572574767) (lf 131951059927056)) (node (lf 319523) (lf 1468216364241534982) (lf 16712130791) (lf 105565196386356)) (node (lf 7315267629) (lf 8265082710607389065360) (lf 3350935) (lf 17047289982))) (node (node (lf 13221666949) (lf 1396149973036711974) (lf 1099008066820260004) (lf 3490145)) (node (lf 3556941829) (lf 140200686117047) (lf 1974385) (lf 136349911810076)) (node (lf 125906229469349) (lf 1695949) (lf 140754200477940) (lf 116560447045686)) (node (lf 3288719399) (lf 9003002017000365523092) (lf 3522845) (lf 126459138850916))) (node (node (lf 13356032135) (lf 4094124083) (lf 1108016365720617126) (lf 3391859)) (node (lf 450583) (lf 106115557105825) (lf 1153054011731607728) (lf 14228414548)) (node (lf 127005338443943) (lf 14027432133) (lf 2089087) (lf 12885778496)) (node (lf 35737416622097) (lf 136354475966664) (lf 3178801) (lf 17047576702))) (node (node (lf 86321394720901) (lf 4094074925) (lf 62129722662989) (lf 3539325)) (node (lf 1286173) (lf 1613893) (lf 2023635) (lf 12080971828)) (node (lf 876591) (lf 62128917192783) (lf 141304358904033) (lf 1597547)) (node (lf 132504104607913) (lf 8523604047) (lf 3350935) (lf 132504104607913))))) (node (node (node (node (lf 548883) (lf 3691421747) (lf 140202833862863) (lf 3522881)) (node (lf 112711552966797) (lf 106115557187741) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 4228079639) (lf 125907840344261) (lf 1859795) (lf 1638568)) (node (lf 1925293) (lf 12396716465226540220432) (lf 141303419248833) (lf 16644595832))) (node (node (lf 4630585349) (lf 1387137825643986964) (lf 1876069) (lf 3391829)) (node (lf 14161191059) (lf 69823350956079) (lf 110621361578709332567638062) (lf 98966515908636)) (node (lf 1466531) (lf 127007083520135) (lf 17114783927) (lf 123157382692916)) (node (lf 11879686309) (lf 14295916691) (lf 3383707) (lf 15772319828))) (node (node (lf 2617319431) (lf 100617327796375) (lf 1892455) (lf 3457381)) (node (lf 99516339626131) (lf 1144019871287689390) (lf 13577312605488510992464) (lf 12080930868)) (node (lf 125906229436549) (lf 1794255) (lf 8523833435) (lf 15772074038)) (node (lf 7449600047) (lf 1630359) (lf 3309861) (lf 139653278580836))) (node (node (lf 1188959098322862084) (lf 12550824091) (lf 66528037642341) (lf 3449251)) (node (lf 100065692762246) (lf 1153027620231053472) (lf 811091) (lf 15435874339)) (node (lf 127005875298439) (lf 5436465223) (lf 141304358887615) (lf 1638467)) (node (lf 11216124826914795126800) (lf 9224371956933029675162) (lf 3391797) (lf 11216124826914795126800)))) (node (node (node (lf 1335429) (lf 92484965266054652776169490) (lf 1843297) (lf 3293509)) (node (lf 113261375774854) (lf 106115557073053) (lf 1080994218401956012) (lf 100065222246416)) (node (lf 1288081174635397134) (lf 125908377247941) (lf 16712114405) (lf 15436415078)) (node (lf 1532067) (lf 132505178579145) (lf 3162371) (lf 15034024032))) (node (node (lf 4630683653) (lf 846776247694688404) (lf 13134568226422340206660) (lf 3539285)) (node (lf 7748434236364146507923) (lf 4228309039) (lf 140203907735759) (lf 13423050780)) (node (lf 55528894275589) (lf 110514274869385) (lf 2039929) (lf 15772057652)) (node (lf 11611185293) (lf 1744981) (lf 3244301) (lf 125359358771296))) (node (node (lf 4765048839) (lf 1107989974220161190) (lf 131407143526599) (lf 3342701)) (node (lf 117110136348821) (lf 175926223028284) (lf 132507192107217) (lf 12886237248)) (node (lf 30239724199943) (lf 1053962173398220994) (lf 16846119099) (lf 12885450816)) (node (lf 12819226791) (lf 2040021) (lf 3227943) (lf 136354877866086))) (node (node (lf 92918464454789) (lf 4362575931) (lf 1007723) (lf 3187075)) (node (lf 18790662152) (lf 581699) (lf 2023669) (lf 1925283)) (node (lf 97318121824421) (lf 7449862223) (lf 9445881521099733975230) (lf 15033172035)) (node (lf 132504104607919) (lf 1826911) (lf 3359031) (lf 132504104607919)))) (node (node (node (lf 1597575) (lf 12550856883) (lf 193520556818512) (lf 3162443)) (node (lf 44533509398541) (lf 1564735) (lf 62129856897103) (lf 125353990062096)) (node (lf 123156108116112) (lf 8412670170696942895236) (lf 16443547829) (lf 16644374648)) (node (lf 3288703013) (lf 132506252353737) (lf 3252619) (lf 1925320))) (node (node (lf 13221568645) (lf 9002857884217955877012) (lf 13134568226422339960868) (lf 3408225)) (node (lf 5704425491) (lf 106115691405495) (lf 8855513644349823500462) (lf 126454307012636)) (node (lf 95119098552453) (lf 936859236700815496) (lf 25233924200) (lf 105565330604086)) (node (lf 15906218125) (lf 1531270608053633044) (lf 3424537) (lf 131956428636256))) (node (node (lf 11208351879) (lf 9076653868811560468630) (lf 1108016365720846502) (lf 3408241)) (node (lf 188435) (lf 141300197744829) (lf 1153054011731837136) (lf 1638435)) (node (lf 10847144907794593103878) (lf 5436448781) (lf 25502367804) (lf 123158187999296)) (node (lf 16040583343) (lf 15101239497) (lf 3244331) (lf 16643981419))) (node (node (lf 900799099506311300) (lf 4362575925) (lf 2056427) (lf 3416479)) (node (lf 102814874558611) (lf 1630403) (lf 2007219) (lf 16644333688)) (node (lf 92919873962120) (lf 14966972559) (lf 141304358969585) (lf 15435874371)) (node (lf 106114751766673) (lf 6510338127) (lf 3522871) (lf 106114751766673)))) (node (node (node (lf 1089541) (lf 1482805) (lf 1859683) (lf 3342667)) (node (lf 7674638247921714299016) (lf 35738356211759) (lf 69826438291535) (lf 136349106503696)) (node (lf 417827) (lf 13893181639) (lf 2040055) (lf 12080144436)) (node (lf 4094009381) (lf 1728595) (lf 3416479) (lf 123159530176596))) (node (node (lf 13221798021) (lf 1396149973036711958) (lf 1062975421309026468) (lf 3514795)) (node (lf 5704425477) (lf 140200686117039) (lf 62129856946257) (lf 139648446742556)) (node (lf 125905424130181) (lf 1679555) (lf 2056315) (lf 123157516910646)) (node (lf 4228259887) (lf 1728711) (lf 3522847) (lf 15301697636))) (node (node (lf 7305658333200028598407) (lf 12819341499) (lf 9076870067985174806694) (lf 3252619)) (node (lf 3691175943) (lf 869299194305052832) (lf 1153054011597390000) (lf 15033172003)) (node (lf 100616656707719) (lf 15906513101) (lf 1720444884832075870) (lf 15772155968)) (node (lf 62126769446959) (lf 1794139) (lf 3211569) (lf 136355548954736))) (node (node (lf 112709673787525) (lf 4094074909) (lf 7584194637) (lf 3359103)) (node (lf 1279055281468424212) (lf 55531042086981) (lf 2023603) (lf 12215189558)) (node (lf 10994736881380318609442) (lf 53331750412305) (lf 141304358904001) (lf 1925315)) (node (lf 132503030800529) (lf 15101321435) (lf 3375425) (lf 132503030800529))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 17114587355) (lf 3547567)) (node (lf 918828892453707908) (lf 103916399665309) (lf 132507057823949) (lf 85771570872336)) (node (lf 6375563287) (lf 112713432342661) (lf 1859763) (lf 14228455508)) (node (lf 1433763) (lf 132505178595529) (lf 1157564758855909600) (lf 17046683715))) (node (node (lf 2483134469) (lf 11363464594523139899412) (lf 55531981545509) (lf 3424597)) (node (lf 10403111059) (lf 8523358271) (lf 140203907735783) (lf 100066027552796)) (node (lf 1859747) (lf 15503843527) (lf 2023655) (lf 125356405981236)) (node (lf 12685025453) (lf 1794259) (lf 3178761) (lf 131955623329876))) (node (node (lf 4764803079) (lf 105015642742935) (lf 13208364209916567371846) (lf 3359079)) (node (lf 117110136283283) (lf 1144019321196298414) (lf 13577312605488510992432) (lf 12214255651)) (node (lf 8412526040113757855906) (lf 1925327) (lf 8523833403) (lf 131953610063926)) (node (lf 11879702695) (lf 1108007568218308758) (lf 3326245) (lf 15435915366))) (node (node (lf 92918464454791) (lf 9224227824150620029082) (lf 1925227) (lf 3473785)) (node (lf 153933104447496) (lf 1153027620096835744) (lf 811059) (lf 15436374118)) (node (lf 6715398561535624495238) (lf 6376005711) (lf 140204578824383) (lf 1638595)) (node (lf 106114751783081) (lf 121510733455517) (lf 3424565) (lf 106114751783081)))) (node (node (node (lf 1597573) (lf 12282405043) (lf 193520556818512) (lf 3211591)) (node (lf 1187857) (lf 103915996946589) (lf 1067481769849749676) (lf 13087408144)) (node (lf 106113677893777) (lf 125907840311429) (lf 16712114389) (lf 1376363)) (node (lf 1925307) (lf 114912724066449) (lf 3187075) (lf 15302459492))) (node (node (lf 4630814725) (lf 1098981675319574692) (lf 13134568226422340206628) (lf 3391835)) (node (lf 1220629) (lf 69823216672815) (lf 140203907735727) (lf 116558702215196)) (node (lf 10773132750418740527108) (lf 14027399367) (lf 25233924200) (lf 131953475846196)) (node (lf 15906218149) (lf 186922681647172) (lf 3326221) (lf 126458870415456))) (node (node (lf 10134560903) (lf 1107989974220161174) (lf 127008828350631) (lf 3211631)) (node (lf 117110136283269) (lf 1441187619047702576) (lf 132507192107185) (lf 1597475)) (node (lf 56628540203047) (lf 1679437) (lf 1144052309766652090) (lf 13087801408)) (node (lf 11745419407) (lf 1843401) (lf 3309863) (lf 139653412798566))) (node (node (lf 110510650499205) (lf 4094124085) (lf 1941739) (lf 3219847)) (node (lf 18790645768) (lf 680003) (lf 2056437) (lf 16107044899)) (node (lf 97318121824393) (lf 16040730831) (lf 9445881521099197104318) (lf 15033983072)) (node (lf 106114751766697) (lf 69825498701915) (lf 3408183) (lf 106114751766697)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 23623114832) (lf 3195211)) (node (lf 44533509398537) (lf 35738356244535) (lf 62129856897071) (lf 126453501706256)) (node (lf 1335331) (lf 8412670172895966150788) (lf 16443416757) (lf 17047027838)) (node (lf 4094042157) (lf 132505178546321) (lf 3293443) (lf 16107765872))) (node (node (lf 13221601413) (lf 1098981675319459988) (lf 130307497435301) (lf 3440993)) (node (lf 3557007381) (lf 140200686117051) (lf 9372026984762365821102) (lf 15771861020)) (node (lf 125905692598437) (lf 745551) (lf 25233924200) (lf 13087719478)) (node (lf 8707709976289488437388) (lf 186922681532436) (lf 3490073) (lf 136354475212896))) (node (node (lf 11208417415) (lf 1531963) (lf 1071983720075411622) (lf 3457393)) (node (lf 3691175955) (lf 106115691323553) (lf 1153054011731837104) (lf 1638563)) (node (lf 100617059377319) (lf 7315497029) (lf 208915397443644) (lf 125357211287616)) (node (lf 16040452239) (lf 16711852233) (lf 3309867) (lf 16644923512))) (node (node (lf 24740957921293) (lf 4362575917) (lf 1941613) (lf 3441021)) (node (lf 119857237680274) (lf 1728707) (lf 2056439) (lf 17046683683)) (node (lf 96768366002312) (lf 16040714383) (lf 141304358969569) (lf 15436636262)) (node (lf 132504104607917) (lf 8523620447) (lf 3178813) (lf 132504104607917)))) (node (node (node (lf 872488965) (lf 33538661720085) (lf 6913040483) (lf 3178833)) (node (lf 7674638256168252850312) (lf 4362592311) (lf 69826438291503) (lf 10469269532)) (node (lf 811043) (lf 127007486189767) (lf 16712130743) (lf 13087703092)) (node (lf 3020201997) (lf 6107603027) (lf 3449251) (lf 125358553464916))) (node (node (lf 7231862348606289805445) (lf 1396146124410372118) (lf 1099004218327990436) (lf 3539297)) (node (lf 5704687637) (lf 140200551866551) (lf 62129856946225) (lf 1376291)) (node (lf 99517413499013) (lf 1794253) (lf 1040507) (lf 125356540198966)) (node (lf 7449485359) (lf 1827015) (lf 3178789) (lf 15772450916))) (node (node (lf 1122313) (lf 16845873339) (lf 62129454243941) (lf 3375481)) (node (lf 3691175943) (lf 1153027620231151792) (lf 1007715) (lf 15033720928)) (node (lf 127005875314855) (lf 15906480325) (lf 1720444884832075838) (lf 131954281152576)) (node (lf 35737416605713) (lf 6376087579) (lf 3309873) (lf 139654083887216))) (node (node (lf 95118293082253) (lf 4094009373) (lf 7584194605) (lf 3383707)) (node (lf 1279055281468375052) (lf 55531042021381) (lf 2056419) (lf 12886278208)) (node (lf 1433773) (lf 62128917192781) (lf 141304358772929) (lf 16107044931)) (node (lf 132504104607889) (lf 140202833862875) (lf 3408193) (lf 132504104607889))))) (node (node (node (node (lf 1106053) (lf 3959873587) (lf 17114587343) (lf 3178821)) (node (lf 113811198713999) (lf 106115557138605) (lf 132507057823917) (lf 10939924496)) (node (lf 6375858203) (lf 125908377215173) (lf 1728691) (lf 15033761888)) (node (lf 1532079) (lf 114912858284177) (lf 1157564758318907584) (lf 17047249022))) (node (node (lf 4630618117) (lf 1387141674136010772) (lf 59930430971973) (lf 3473749)) (node (lf 14161207443) (lf 4228341815) (lf 132507192058063) (lf 105563585773596)) (node (lf 1351717) (lf 15503777927) (lf 16577781943) (lf 126455917625396)) (node (lf 15906250925) (lf 1728659) (lf 3211529) (lf 136353669906516))) (node (node (lf 2617434119) (lf 135802505322663) (lf 13208364209916567371814) (lf 3178861)) (node (lf 99516339626117) (lf 1581121) (lf 13577312605488242360368) (lf 12215148598)) (node (lf 8412526040113556504708) (lf 1794243) (lf 17114816731) (lf 136351656640566)) (node (lf 12819243183) (lf 1843413) (lf 3162407) (lf 15772467302))) (node (node (lf 110510650499207) (lf 1548349) (lf 893035) (lf 3506553)) (node (lf 18790662164) (lf 1597507) (lf 679987) (lf 1925155)) (node (lf 8486285992611741450374) (lf 7449747535) (lf 9445881521099734106334) (lf 14227767363)) (node (lf 132503030849705) (lf 121510330736797) (lf 3506485) (lf 132503030849705)))) (node (node (node (lf 1204359) (lf 12550840499) (lf 23623114846) (lf 3227975)) (node (lf 44533509398543) (lf 864795044787617948) (lf 1957999) (lf 13422952464)) (node (lf 123708011454621) (lf 125908377182341) (lf 16712114357) (lf 1925288)) (node (lf 1053944579064430754) (lf 132506252353741) (lf 3195139) (lf 15436677222))) (node (node (lf 10000343173) (lf 1098981675319574676) (lf 13134550210374361710628) (lf 3318163)) (node (lf 1946329107) (lf 8523341879) (lf 140203773452495) (lf 123155772080156)) (node (lf 10773348923200854310916) (lf 13490512009) (lf 25233924200) (lf 136351522422836)) (node (lf 12684992653) (lf 186922681647124) (lf 3375385) (lf 15033262176))) (node (node (lf 11208302727) (lf 1107986125593821334) (lf 131407143297191) (lf 3342703)) (node (lf 954848892909928580) (lf 175926223028272) (lf 141303419347121) (lf 1335363)) (node (lf 56628540137479) (lf 5436448837) (lf 25502367852) (lf 13423345728)) (node (lf 16040452263) (lf 2040033) (lf 3162411) (lf 16107044971))) (node (node (lf 110512261111941) (lf 4094124061) (lf 1958123) (lf 3375485)) (node (lf 3959660571) (lf 811075) (lf 2007267) (lf 16107462768)) (node (lf 792726454291169416) (lf 16040714439) (lf 9445881518900173848766) (lf 15301640259)) (node (lf 97318390276241) (lf 6510338139) (lf 3424567) (lf 97318390276241)))) (node (node (node (lf 1597587) (lf 12550824083) (lf 17248821457) (lf 3244363)) (node (lf 6493974569610265067656) (lf 4362592315) (lf 69826572574799) (lf 15771762704)) (node (lf 303139) (lf 1630279) (lf 17114800375) (lf 100067638165556)) (node (lf 3288702989) (lf 132506252353681) (lf 3326211) (lf 16644636792))) (node (node (lf 11074183301) (lf 1499191) (lf 1099008066820260036) (lf 3473761)) (node (lf 5704491029) (lf 106115691372719) (lf 9372022478413690945710) (lf 131951865233436)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 17249018101) (lf 13423263798)) (node (lf 1433647) (lf 14295802005) (lf 3522841) (lf 139653010145376))) (node (node (lf 13355901063) (lf 4228358203) (lf 1108012517094375590) (lf 3482023)) (node (lf 188423) (lf 141300197744817) (lf 1085498367919390896) (lf 14227767331)) (node (lf 96218610196615) (lf 5167947789) (lf 25502253116) (lf 126456722931776)) (node (lf 1450033) (lf 16711950537) (lf 3326251) (lf 17046683755))) (node (node (lf 9887797121270329483268) (lf 4362575901) (lf 7584194661) (lf 3473789)) (node (lf 119859250946194) (lf 1859779) (lf 2023651) (lf 17046986878)) (node (lf 96768365985928) (lf 1712209) (lf 141304358969537) (lf 1925187)) (node (lf 106114751733905) (lf 8523604059) (lf 3244349) (lf 106114751733905)))) (node (node (node (lf 1409359877) (lf 1387141674136125476) (lf 15504023779) (lf 3293521)) (node (lf 7674638256168252833928) (lf 69823350956087) (lf 69826438094895) (lf 10940022812)) (node (lf 1351843) (lf 15503794375) (lf 17114783975) (lf 13423247412)) (node (lf 7315234853) (lf 5704933395) (lf 3514795) (lf 126458065109076))) (node (node (lf 1105927) (lf 1396149973036613654) (lf 9003074083391570215076) (lf 3391845)) (node (lf 46732801187861) (lf 140200551833775) (lf 62129722695761) (lf 1376419)) (node (lf 125906229502117) (lf 1925325) (lf 1007707) (lf 126456051843126)) (node (lf 4228243495) (lf 1826967) (lf 3195173) (lf 131956697071716))) (node (node (lf 1140924423) (lf 12819325083) (lf 66527500755045) (lf 3408249)) (node (lf 12282159251) (lf 1153027620231151776) (lf 1007699) (lf 15301640227)) (node (lf 127004935774343) (lf 13758931085) (lf 1720444884831944766) (lf 136352327729216)) (node (lf 62126769446957) (lf 12765696389844703002650) (lf 3227955) (lf 139654620758136))) (node (node (lf 112710479126669) (lf 95507501207548606221221916) (lf 7315693645) (lf 3408255)) (node (lf 88521223397525) (lf 11953868503918561476612) (lf 2056403) (lf 1376323)) (node (lf 1417379) (lf 53331750395921) (lf 141303956250849) (lf 16107724912)) (node (lf 8855234388183685070992) (lf 15101321423) (lf 3440961) (lf 8855234388183685070992))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d123f0c29d0595 0x9423f1c73f08c2 0x18d2124c24909f6 0x103c128c5b30cc6) (w 0x8d23f2c0bd01ce 0xa34115c22b09e6 0x93209ec0c7027a 0x4dc11547e7841a)) (q (w 0x14f42af47e9818e 0xeb23f6c2af0fd7 0x63a3f7c54f09be 0x157a15ac2b50576) (w 0x19cc31f47f189be 0x144c28a83148fe7 0x1fde05e82208feb 0x19f42f547f98406))) (q (q (w 0x8ec3fec5af0ff7 0x2f43ffc20301ce 0x200e1fa87ec9003 0x18cc402c6730ce1) (w 0x2026207854f100f 0x13bc220480b88fe 0x16f4097443b8876 0x1106002858b0b1a)) (q (w 0x203627d850508a5 0x8ea407c4910ab9 0x8ea408c55f09c2 0x19f433d48138406) (w 0x8ba40bc66f102b 0x2014329481989d6 0x882329c4c30a9e 0x1074222481b816a)))) (q (q (q (w 0x1d3c1ea8750903b 0x19ec33e865c903f 0x17f2411c5311043 0x19b430a48258ce6) (w 0x19ec33e8630904f 0x131e23084c69053 0x18cc415c6730c45 0x166c2f18222905b)) (q (w 0x16743308530905f 0x1052419c6351063 0x20d6311859b0c66 0x20de292815d08ad) (w 0xc7c22b4839863e 0x18e631d86389077 0x14f42ad46018c02 0x20fe3318624907b))) (q (q (w 0x21062cd865f0a61 0x1ef40c748438c46 0x211608f81310272 0x17fa423c29f0abd) (w 0x212e16788499062 0x17ea426c45f0f55 0xb3c11c884f8ff6 0x214e098818e90a3)) (q (w 0x178a42ac1ed031d 0x80c11188419082 0x2166101822290af 0xb3a328c67d0ca1) (w 0x7e426a485b909e 0x1754317861890bb 0x93a42fc17b066e 0x143c38f486182b6))))) (q (q (q (q (w 0x84411748638f2e 0xb72433c0c510cb 0xc8400c486983f2 0x5ec2cc85d690d7) (w 0x178c339865e8baf 0x21be291824c90db 0x1fb2438c2150499 0x1582208c4111052)) (q (w 0x83411747ed8922 0x21d633985e290e7 0x1e0e37987830031 0xec432186570c4d) (w 0x21de10a80188c4f 0x21e60ae852708b1 0x63a43dc1550491 0x20d41da487d857a))) (q (q (w 0x21fe31d8628906b 0x5ca435c2f310d5 0x1982440c11f0242 0x22162ff88838cc6) (w 0x222616788878a5e 0x1912445c82b0cbd 0x150c2af46458cfa 0x13e4283824e8cfb)) (q (w 0x223e291824e911b 0x5ea448c4e70761 0x194433d45d58baa 0x57c0ba46518aba) (w 0x22562c184d89127 0x149c1918877049d 0x4c40bb487782ba 0x7e4171489783da)))) (q (q (q (w 0x226e294824e9133 0xb2a44ec1f902e9 0x198c33a489f909e 0x228e23b85569143) (w 0x8e204bc079012d 0x227c11c48a5853e 0x2094338489f853e 0x155c453c2cb104b)) (q (w 0x22ae1ae848a9153 0x1422183c3070879 0x209c326454b8a96 0xb3a413c4a1066e) (w 0x198c2f748ad854a 0x157c11c88af8d02 0x22ce32d85909163 0x200a45ac0050ba6))) (q (q (w 0x6b424548b78cf6 0x5da45cc437087a 0x22ee24581a7035a 0x185a45bc5a3116d) (w 0x22ce19b80051166 0x142412682610a99 0x201c2a948bd842a 0x8c2460c415117f)) (q (w 0x196c30b485390a6 0x231610682309187 0xb3a463c06b02ed 0x99c11748c9853e) (w 0x233610182389197 0x157a0e6c1cd0115 0x16642cb48cf9052 0x69c26788aa8b2f)))))) (q (q (q (q (q (w 0x4e421c8177087a 0x142412e822c8b33 0x5dc0f8818f041e 0xeb427382389157) (w 0xeb4271842a91a3 0x18fe2cd86230c7e 0x1422469c8b70cdd 0x12842ae48d58426)) (q (w 0xfc42f7859d0d02 0x21922f7c8b10472 0x1fa400c88658186 0x2366109818e91af) (w 0xeba46dc53d0a9d 0x143c29c48dd817e 0x238628c853891bf 0x22c2471c53d0aa5))) (q (q (w 0x22c629e83f5055e 0x159a403c8070829 0x239629c84ed077a 0x180620786010595) (w 0x1d12473c31f0e3d 0x154a474c73d08ee 0x17ac46648eb914e 0x2392466c66f0b46)) (q (w 0x103a472c44f0a32 0x69c26948bf917e 0x15240c748ed89b2 0x23c6412855091df) (w 0x23ce1018273113d 0x22c22dbc5a10b6d 0x57439c88b18406 0x143c39087050292)))) (q (q (q (w 0x1ea428c85390a1a 0x239428c85390a1a 0x23de18f873691eb 0x218a42ec85d11d1) (w 0x11dc39684d3065a 0x14f4469854f08ea 0x57438b844f0a56 0x2dc35148638a1e)) (q (w 0x143c43187308d47 0x14e2431c5190a72 0x146439288f98a16 0x20fc33a486390c6) (w 0xbe42a783b511f7 0x23f621c843d08ea 0x23fe2a984df075d 0x16742cf86750c52))) (q (q (w 0x1fe42cfc5e50bce 0x23cc47b462984e6 0x5ec18f879091e7 0x142c885930ba6) (w 0x233411e82ad01b6 0x9b408b802d11ee 0xe7c110822304f2 0xed41d782e909ce)) (q (w 0x16742f585e50c4a 0x2f433786750b46 0x164c2c88004855b 0x22c60a488b08bcb) (w 0x11d4458885d0e65 0x14f447982ad0a9e 0xab60ae844f0292 0x218c156831f0f31))))) (q (q (q (q (w 0x2384285851911be 0x167431283ae855b 0x154c110867509ce 0x142c21b485d8b3e) (w 0x88c27383ae90c7 0xab418f8702919b 0x1232156c8e511ea 0x23ce26a84d906b6)) (q (w 0x23d63c684770f29 0x16742f5862511a1 0x234633786750b46 0x135c01d83590621) (w 0xe942a549018872 0x12140c7834b1207 0x2172482c46d090e 0x1be4483c0bd04e6))) (q (q (w 0x9ac2eb864e9213 0xa7c44f85ef04ea 0x14f435e870d0df6 0xddc23a84d68bdf) (w 0x19d444fc4150a9e 0x18942cd859d0c66 0x139c2f7490b8c46 0x19bc44f45ef875a)) (q (w 0x19b42c7489f8c62 0x11a425080050c9a 0x157408d80db07e2 0x193611c823f108e) (w 0x19c4486c3550a9d 0x17f430b859b066e 0x16441f682cf0b26 0x157c0bc81bd093e)))) (q (q (q (w 0x19ec32680050aba 0x227c1d785a30176 0xba425c853d1216 0x46c11f80d501b6) (w 0x232a24fc23909ce 0xebc2a9850f015a 0x166c31186710e3e 0x127c0eb82cf0bfa)) (q (w 0x52411c820109ce 0x102c2ac82c70b0e 0xb3a24fc53d120e 0x17ec44f859183ae) (w 0x19360ae87028b27 0x30c35048cb8e6e 0x8bc11680370032 0x1cdc0ae850f041a))) (q (q (w 0x1c5c0ae86f8921f 0x17ac24f88ca9223 0x161c22185930b46 0x14f42058559058e) (w 0x58446c824c893f 0xf0c3f348cb8242 0xa4c14f871f0e6e 0x113c28c8907093e)) (q (w 0x241224fc31f0a7a 0x4840b088cb0482 0x1c5a120c46d090e 0x63c1da820f017a) (w 0x133c24389051216 0x5ac48049058e86 0x56448288630872 0x142c1d581210a32))))))) (q (q (q (q (q (q (w 0x142c4808862920b 0xbcc48286fa9203 0xc7c29e844d089e 0x5ac0b24905864a) (w 0x11d421c8901038a 0x241414f88d10a9e 0x1640a4812105e6 0xc7c29e844d089e)) (q (w 0x156416385870756 0x22f2480c50b0816 0x64188833d067e 0x22f643184390076) (w 0xf0c1dd89010482 0x48428c82f30a16 0xc9418f844d00b2 0x156416385870756))) (q (q (w 0x1be2120c49f0816 0x19c42a9826710e6 0x2f420a86330b36 0x242c26b83b506ee) (w 0x11cc130818e9203 0x51410685090fce 0x241605683b4828b 0x512480c90b1202)) (q (w 0x83411641458346 0x154c139871e9227 0xed4312859d0cea 0x245405e86f8922b) (w 0x142248ac1a51226 0x232c109891784c2 0x232e0b08121031e 0x24040a289150e1e)))) (q (q (q (w 0x146429b83c30776 0xc7c226844f0242 0x17ca0a2c16102ba 0x14f448445f38b42) (w 0x75c2fe82ce9203 0xeb4311890b0b36 0x168c2f5823909ce 0x57438b829f0b26)) (q (w 0x161c22781491202 0x127c2058559058e 0x22aa480c53d120e 0x22ae090816b02da) (w 0x1fa4484c2110031 0x154c1338915845e 0x1a94319859b0ce2 0xddc05680b7082a))) (q (q (w 0x22ac48584d7076a 0x242a455c1210e86 0x139c11683ad02d6 0x17ac13382390402) (w 0x164c46885a30aa6 0x5240ac88ab053e 0x242c2f745938a7a 0x164c0b281b7038a)) (q (w 0x240428783bb028a 0x48428c844305e6 0x113422780590292 0xb1c2c384b90a7a) (w 0x90424f840b0ab2 0x164e0ac818e828b 0x8d437d828d050a 0x1cf43528431024e))))) (q (q (q (q (w 0x98416144318242 0x58410687e70a12 0x146428783c30862 0x19044528911089a) (w 0x139c05680b70bd6 0x168c2ce839b09c6 0x227c33a83ad076a 0x11d4267854f1216)) (q (w 0x904483814508da 0x102c1638587093e 0x1564156844f0292 0x160437e41458a7a) (w 0xeec28588bc8483 0x15721ddc2f30786 0xc7c32644318526 0x17be05e8858893f))) (q (q (w 0x1e322d0c5a10bd1 0x22d40bd45e985fa 0x1c7c45888f68c9b 0x153a24fc31f093e) (w 0x4fc489489f88ea 0xcc1ae83109157 0x4e42cc8439087a 0xeec0b248b18a1e)) (q (w 0xcf4284854d030e 0x6418883a70422 0xbcc43184390076 0xeee28580590242) (w 0x22e42c088030e65 0x5940c3854d067a 0xcf62ac850b0242 0x142419e80df1195)))) (q (q (q (w 0x50c00c83a70422 0x48428c843d027e 0x904245433d8a16 0x2b4462816502fa) (w 0xbe421a835d076a 0x167433d8625067a 0x153c33786750b46 0xbcc23684751162)) (q (w 0xeac22680590242 0x14f428582ad063e 0xeea19ec49f028a 0xec09c8311067e) (w 0x127c19e88630872 0x113428c82f30ab2 0xcf6285831f0756 0x142c21c81390e05))) (q (q (w 0x11b445887028777 0x8821ddc2f30776 0x153627084358b3e 0x19ee4838273017a) (w 0x15dc431c6fd0df2 0x18a439b48b18e2a 0x18a638f80bd0e9e 0x57431485770f31)) (q (w 0x113419e83bb1162 0xcf6156831f0756 0xeee3cc85770e9d 0xc7c10d867b093e) (w 0x174c0bd444d855a 0x8e414985708ba7 0x19d42a784e10a76 0x18942d1859d0bd6)))))) (q (q (q (q (q (w 0x23ec1d745a38c42 0x153a314c54f0bd7 0x19bc458c3af09be 0x139c31446218c42) (w 0x168c487462989c2 0x155c1f5826704ee 0x16743198675081e 0x146431186250b36)) (q (w 0x22ca2cec1490242 0x39c20a804106f2 0x166c2d8863301da 0xe741cf854f0ce2) (w 0xebc2f482fb09be 0x1e443b1859d076a 0x1e543c684770da6 0x113c02c82f30f32))) (q (q (w 0x1374215459d863e 0x16742b987988b47 0xeee18f83bb0e3e 0x167618f85810e9d) (w 0x235a30bc617066d 0xa040c746258512 0x23d445b8620916b 0x1674381815d11ee)) (q (w 0xab418f83bb028a 0x1c0a1ddc44d067a 0xbcc2c386ab0c4a 0x156402c81210816) (w 0xa140c7459d8a1e 0x56448a88bd851a 0x16043ad86a70482 0x51424f850f0b3a)))) (q (q (q (w 0xc7c02c812105e6 0xeec05b80ad055a 0x8bc09b8908828b 0x22f43534235846a) (w 0x20942ab42418eb6 0xa4c23b88a8893f 0x1ef42b985710fa2 0x22f4355459d8fb2)) (q (w 0x214a2cec2670b3a 0x2096239850104ba 0x9042bb86250d75 0xef411a88250b3a) (w 0x48428c82f302b2 0x143c18f844f00b2 0xeb426f8552846b 0x9062cd86230ce2))) (q (q (w 0x18dc2cec6570ca9 0x1c0a312c4150992 0x2dc056831f046a 0x11341dd81450e3e) (w 0x51618f82ad067a 0x16c211ac0d901cd 0x88a156c5e30ce6 0x2dc355433d9122)) (q (w 0x11360d4822e8777 0x20022f1c0bd0445 0x229231bc0d9055e 0x1a8a32ac29f10b6) (w 0x2a410c46a3817a 0x86603e81b48153 0x1a3a412c4e1108d 0x188c1da48478702))))) (q (q (q (q (w 0x36411f46238b36 0x216e270855e90a7 0x12452c82b0b61 0x214a2c5c58d0b16) (w 0x11cc477458d855e 0xebc45280e690a7 0x45c08d85e29153 0x234606c823c9197)) (q (w 0x1bf246bc3eb081d 0x198c2d948ef82ba 0xb3c2d9c0e70bfe 0x23de14e823e8bff) (w 0x8f2480c2030479 0xc3c21e490789ce 0x14f414f88ea9213 0xf2c18f878891d7))) (q (q (w 0x19c42a74145828a 0x19c623b859b8b36 0x154a485c0b901d9 0x2446110890f89c2) (w 0xe8e1d182150a11 0x10d2477c8ef0e65 0x22fa21ac27b017e 0x11dc2a7491584f6)) (q (w 0x11f413c85509233 0x22d614388b49237 0x24520d4c1a9051d 0x213c11f49158a7a) (w 0xf3c3db491d859e 0x1eda472c14511ca 0x247e3cc814507ae 0x248621e835d0871)))) (q (q (q (w 0xb422d9c5b305a1 0xc7c3c5492384ee 0x514472891f0aea 0x13641ad84d491cb) (w 0x194632884c4923f 0xb8c16f81e91169 0x249e05b86a4924b 0xb7c17281f30569)) (q (w 0x24ae248855a9253 0x7fa496c4b1031d 0xb8c16f81c9034a 0x24c64508640925f) (w 0x15aa499c0df0f05 0x24d629482b90802 0x24de141828b031d 0x154a21fc2f9087d))) (q (q (w 0x49c11545eb8bd6 0x28401b87829273 0x24ee106822f1226 0x217a49ec36f0969) (w 0xb8a24ec49b093a 0xadc49b493f83d6 0x15524a0c2e305ca 0x19021d9c3b311f6)) (q (w 0x3c407d46418cc6 0x190e32b86428cc7 0x8c4117825b0351 0x195e0e282e28353) (w 0x154c330c8a10cc1 0x14f447dc52d1143 0x2086410852c9287 0x92a4a2c2b3031d)))))))) (q (q (q (q (q (q (q (w 0x1faa4a3c5230572 0xc411549499042 0x15f449a494b805e 0x14b444583ae926b) (w 0x91402a81649117 0xcc21e494d8396 0x13bc282822c929f 0x13bc282823092a3)) (q (w 0x25561c984d892a7 0x114a2cbc5970009 0x198429649578a3e 0xadc32b824a92b3) (w 0x25760b1824e92b7 0x21f24afc25b0585 0x61c147487d857e 0x144c0a1823092c3))) (q (q (w 0x25960e7824a92c7 0x8343f381cb049d 0x25a620e844692cf 0x257a4b5c5270fcd) (w 0x8c24afc7e712ce 0x197c296444d889a 0x24e6133893892db 0x922301c6050c05)) (q (w 0x1074224496f838a 0x8344af822e92e3 0xae429187e692bf 0x25d6429856892e7) (w 0x25de0078007019d 0xa424bcc0550495 0x15a2148c17d030e 0x107c228497b8a02)))) (q (q (q (w 0xadc4b782e292fb 0x16ee30285ba92df 0x1a924bfc2a51095 0x12b4429498184ee) (w 0x1aca4c1c56f0ad6 0x9dc355498584ee 0x8ec149856a930f 0x18224c4c4e10a76)) (q (w 0x182618083371186 0xb92461c47708f6 0x15ba4c5c28703ea 0x7322b6c56d09ea) (w 0x4844a6405380a6 0x12de23784b6839b 0xca2259c46f0965 0xbdc210432985e6))) (q (q (w 0xc5617883148843 0xc422b7c2f10fe9 0xbc4189431185e2 0x59609081648627) (w 0x59a0b4c12102d1 0x11bc25a41678242 0x122e236848a896b 0x51a246c46d0919)) (q (w 0x143c4894147823e 0x253628e87e68feb 0x2a2462c50f1189 0x147446f40a984c6) (w 0x24f6237893c84c7 0x2062241c4670905 0x4640a8481989f6 0x54e08c815282a3))))) (q (q (q (q (w 0xc02105c11b0415 0xbac18c430185d2 0x4b608b812c8633 0xbfa251c4690945) (w 0x11a425042ff85d2 0x4be08b812e8943 0xc1a449c0691125 0x144448443078a22)) (q (w 0x22ee23688ba9213 0x230a43bc2f310ed 0x11a424e48c388ce 0x16662878598893b) (w 0x12220c1170881 0x163c00245958b2a 0x163e2e7817a800b 0x82a0bdc5d102f5))) (q (q (w 0x184c19b420b8bbe 0x174630a83368b9f 0xcda2efc619066d 0x18b41ef43378c36) (w 0x13a632c84e887bf 0x13a21efc67307bd 0x18ec2da44e98ce6 0x16e630285b88b6b)) (q (w 0x163a2e3c66b0b8d 0x19ac2e7458f8cd6 0x16fe33685be8b9f 0x5ea002c66d0009) (w 0x19b42e8417b8cda 0x16a632d85a88ba3 0x172a2e0c65b0b81 0x196c30745cb8cb6)))) (q (q (q (w 0x82e32d820a8c0b 0x187a305c62f0c15 0x18bc2ca460f8c5e 0x177e31785de8b2b) (w 0x16b22e2c5f90b89 0x1dec00c45ad8bf2 0xd061a080188bf3 0x6217ac2f50031)) (q (w 0x1b3400c42f185e2 0x18563bc80188c27 0x62173c2e70031 0xbdc00c42f385e6) (w 0xcee19d801885ef 0x621a3c3470031 0x1dc400c46198e02 0x187e3b280188c37))) (q (q (w 0x62316c7690031 0x1e1c00c462f8e9a 0x19663bf80188c77 0x6232dc7350031) (w 0x1db400c466b8eea 0x19ce38e80188cdb 0x62346c68d0031 0x5c1a540198d52)) (q (w 0x1aa6368834a802f 0xd2a006c00d0695 0x1bac35440138026 0x17e637585f88697) (w 0x2a2210c1250841 0x45430940a98246 0x185637486148c27 0xbda173c6cf05cd)))))) (q (q (q (q (q (w 0x1afc30c42f7824a 0x186e370861a8c33 0x18b230fc6d50c3d 0x1b2c317462d8db2) (w 0x18ee37b863a8c5f 0x196a32cc6ef0cb1 0x1b94335465b8d8e 0x19b636e866c8cd7)) (q (w 0x1a32339c6c30ce5 0x1a7c00c46878d0e 0x1a3617488c28033 0x2222354c88705a1) (w 0x5c3c146cd854a 0x1b463ea800d0026 0x51a375c52708ad 0x57c44981730346))) (q (q (w 0x1134147822e8e03 0x88238ec5010a92 0x80c39ac52f10da 0x4e410882308e9b) (w 0x1da643e886e8ecb 0x14c43b6c8850595 0x1db63b6852e8ee3 0x1d223bac4a509a9)) (q (w 0x22223bcc2a5053a 0x4dc118477b83c2 0x1c923c3c20d0eff 0x1d12442c72d08c6) (w 0x1e32443c73d08c6 0x13b438e488988c6 0x1e7423187a48e3b 0x117c23187c89187)))) (q (q (q (w 0x22340ad82f4931b 0x263e14e8736911b 0x25124c8c15d08a5 0xb9416f81e903e6) (w 0xde01b822c928b 0x153a17fc60705fd 0x1fcc402842d09ba 0xe7c1ce88b29327)) (q (w 0x265605b88349167 0x3b4452c8a50769 0x8ac093842e932f 0xed41d680ad09c6) (w 0x266e1f583c49333 0x21d441588910441 0x15362a6885c933b 0x21760f981e9031d))) (q (q (w 0xb6a4cfc0d50bc9 0xfb433e49a18526 0xde41be83368cfb 0x2696061862c9347) (w 0x20424d3c3ef081d 0x19324d4c2af01b2 0xd541da464d840e 0x26b6414840e9357)) (q (w 0x8ea33ec3ed0cfa 0x103a104c0d50412 0xb41da49af87da 0x2cc06980e69363) (w 0x20543f883ae9367 0x103c31986311056 0x26d620286d08fe3 0x1fec1d784e70475))))) (q (q (q (q (w 0x39c2d885af1056 0xd7c04249b781b2 0xabc1fa8560810b 0x26ee24884449373) (w 0x3400980170c5d 0x26fe2708238937b 0x270603c806d013d 0x157a4e1c37d0829)) (q (w 0x10b436f49c58552 0x267a08bc117023a 0x38431d411d81b6 0x271e06c823a933f) (w 0x18c42f988151021 0x17d413f49c98c7a 0xb6c15c85848beb 0x11dc4c949cb85ca))) (q (q (w 0x273e2e785f4939b 0x153a4e8c2b90ae1 0x15042a949d388d6 0x15c24ebc26f13ab) (w 0x38449949d98a42 0x6ec0de855c9267 0xbb417483ac93b7 0x6e44df89da93bb)) (q (w 0x173c30e49bf8376 0xa1c4c1461d8706 0x277e2bd82b905ba 0x8fa4f0c4e50891) (w 0x274a4f1c1bb0372 0x6542ab49d388ce 0x11fc17d863e93cb 0x275613589d493cf)))) (q (q (q (w 0x25a2024c0490891 0x19924f4c1bd0372 0x14cc21686438c86 0xbec45949eb883a) (w 0x27b64ee83af076a 0x27be1b4836b0889 0x19a2023c0470091 0x14cc07580498b6e)) (q (w 0x27ce25284d893e3 0xb724fac41d0855 0x12429a49f78572 0x27ee18f845093f3) (w 0x107402349fd894a 0x28061d083b893ff 0x154214cc2990595 0xec1784a038b46))) (q (q (w 0x9ac14b82ca8077 0x5c009861a940b 0x6644f24a07801a 0x15c4252858893cb) (w 0xfd44a44a098ad6 0x283629487e69417 0x283e29084a508b1 0x26f201dc11f0075)) (q (w 0xd4431f49bd8eb6 0xa841674a11869e 0x26c19c808a9427 0x10c62478430942b) (w 0x1fba50bc01705e5 0x128250cc34f06a2 0x9ac14c44a18c9e 0x277c0fa89828533))))))) (q (q (q (q (q (q (w 0x277e2bd85230572 0x12941e2850308a1 0x99c4714a1b863e 0x287e27e8570943b) (w 0x283c50d8451039a 0x73618f8525094a 0x8ea50dc39d0759 0x20963fd8815104a)) (q (w 0x28862bd82b51305 0x7d40f582b512e9 0x20542af49758af6 0x184630883189447) (w 0x28961c2838b0da1 0x238a513c8af1005 0x26b43f548a7914e 0x28a61b2840e935b))) (q (q (w 0x22fa515c4a908b1 0xb2a516c3f50a7a 0x1ff411f48f191e2 0xfc41f686168ffb) (w 0x28be05b87f087db 0x63a518c37f0829 0x8b2519c1f503d6 0x18fa51ac123023e)) (q (w 0x33400c463f88ee 0xa2411540198196 0x1a7c1448a34946f 0xc6c1908a168d3f) (w 0x5c0098658942f 0x268c20a4a398fa2 0x17ec3fd823a9477 0x28fe06282f2947b)))) (q (q (q (w 0xb42520c53f0a9d 0x127e13a847d093e 0x209200cc0c50031 0x73c0b24825853e) (w 0x10820b2c45708a2 0x20b41d7442188e2 0xdc117482d881e 0x290e0e984b2806f)) (q (w 0x156a522c48f12d1 0x8ba414c40f1052 0x4b2523c0cb117a 0x99c1154a498b8a) (w 0x284e0ec8a129497 0x103a526c0b7075d 0x20cc20a4a4f9066 0x294e4f482ce94a3))) (q (q (w 0x8ea52ac9dd0ecd 0x104a52bc0d9053a 0x12c18c49ef93de 0xc0430586488097) (w 0xbec3f7460b8906 0x2966402882b08fe 0x8e2514ca290829 0x8f252dc29b029a)) (q (w 0x165408e8a5d829e 0x111252fc5d50ba6 0x27bc1b1c36706c6 0x27be0eb817486cf) (w 0x92a209c3f30825 0x11d42ab4a6182aa 0x299609b817694c7 0x23da4fec52113f9))))) (q (q (q (q (w 0x2ec1da48f781b2 0x137c47d4a6785fa 0x18d4441852c91f7 0x114a534c40f0c6b) (w 0x145c2ac845111ca 0x29ae139855091cb 0x1461b980510115 0x194623b853d0ca1)) (q (w 0xeca4aec52712b9 0x15521d9c4dd09c6 0x137c3134a6d89be 0xece1d985550856) (w 0x25d2313c7f312d9 0x136a4bac51f094a 0x118c3884a6f890a 0xfd448a4a718e12))) (q (q (w 0xd5e1ab80fc922b 0x237413d84df117d 0x22fe20786331056 0x1322539c5ad1345) (w 0xfd43f64a758702 0x17042d547ed854a 0x262c15a82de8b57 0x269c2e289a294ef)) (q (w 0x171617e812d082a 0x1052531c26714c5 0x24c42ab4a798c6a 0x162c303830094f7) (w 0x181e40385568603 0x10e2403c28b05b5 0x114a53ec487027e 0x10e20a2c451028a)))) (q (q (q (w 0x15cc29c4a7f883e 0x25960e989649503 0x1c0a541c0c30c31 0x25e44a64a8587a2) (w 0x18d24bcc20d0a3a 0x233c2074a8788c6 0x15ac4b28852919f 0x153a544c87d0ada)) (q (w 0x14f42968a8b8cc2 0x2a3e0e28166951b 0x258a548c39309b5 0x11742164a93818e) (w 0x31c5414a95883a 0x9d44f282d09507 0x14f4411855c93cb 0x8240a6864c952f))) (q (q (w 0x8e2326c23f0476 0xeb254cc1190236 0x20ac52a4a9b9086 0xeac52ac5310cbe) (w 0x2a7e3fd865c953b 0x1422550c23b0a62 0x80c1104aa3883e 0x229645280e6954b)) (q (w 0x39a553c3d10ec5 0xea554c0d90b6e 0x2aae115822f0422 0xee2556c0b501cd) (w 0xee606582891556 0xed2555c29d059d 0x3645564aaf816e 0x14bc321842a9563)))))) (q (q (q (q (q (w 0x229e13b88a68c87 0x147c257831d08a1 0x147c2528566863b 0x2ad629289fa9567) (w 0x2ade25584030ad9 0x25b255cc6670a61 0x5c2274c53d09d2 0xf2452a496d83f2)) (q (w 0xa4c11d4a558ec6 0x17cc52b4abb81b2 0x3644e4840e957b 0x80c4e349c9853a) (w 0x2b064158aae957f 0x295652a8aa70f01 0x2a0251eca3d0595 0xabc55f4aa78a16))) (q (q (w 0x3da562c5f31587 0xc4421e43e187c2 0xbb405e83b0958f 0x290c2b54ac985d2) (w 0x22dc32e4a438ace 0x138455048b78a62 0xabc41187ea9543 0x2b362488a969597)) (q (w 0x3ac55cc5b51571 0x14cc5548668959f 0x2b4642482d09553 0x10f2569c1b30915) (w 0xbb42744ad5883e 0xc7c22c44e985de 0x6c42454ad78a4a 0xe161c284d895b3)))) (q (q (q (w 0x10ea56dc2031035 0x9cc1654add824e 0x2b860ae817295bf 0x128a571c52904a5) (w 0x57412744a38382 0x834289823095cb 0x2ba6200856695cf 0xbbe17782eb1375)) (q (w 0x9924ddc13915cd 0xedc21e4ae781e6 0x2bae0378172876f 0xa3c275825b0495) (w 0x8c40d288bd116a 0x12d2576c20d0456 0x83c1164aef8392 0x79442a4af18272))) (q (q (w 0x2bce293824a90ab 0x235257ac51f08a1 0x14f440448d58a4e 0x11240e0815095ef) (w 0x107c41b4af9888a 0x190e23b864295f7 0x28e257ec53d1051 0x154a51cc7d1001a)) (q (w 0x155a57fc53d04f6 0xdd42594b01833e 0x2c0410f4b0383aa 0x2c06402887504f2) (w 0x184a4adc50112b5 0x26ec36f4b058422 0x39a583c45f0d7a 0x18e42074b0993f2))))) (q (q (q (q (w 0x8bc05086129617 0x2c3e1e886d2961b 0x1dfa530c2b714c1 0x21823bfc515019a) (w 0x189c08b486181c2 0x56c309411788ee 0x2c3601b8b0c8c4f 0x245a588c2931095)) (q (w 0x4c409c818f0842 0x8a637381150452 0xacc37a88a70d91 0x1dc2453c293057a) (w 0xf34369477184ee 0x1bd44a483f50db6 0x117c3b886c912e6 0x1a7414985130dbe))) (q (q (w 0x3b248bcb0f0de2 0x174024c5310092 0x245c11681a502ee 0x1a7411488a7031e) (w 0x1b9c08a80a30186 0x1b8c3f38967015a 0x1bc4106824f02ba 0x245c01b4229961e)) (q (w 0x5dc453818f034a 0x4dc063802f0d3a 0x57437182290c26 0x93c4b387e702b6) (w 0x8a610686e7022a 0x229e09b802f02e5 0x197a48bcab901cd 0x2c4e29684771326)))) (q (q (q (w 0x1bc411480d1122d 0x21ea114c0ad161e 0x14a4114487b856e 0x184c09b81708453) (w 0x259c12580df038e 0x834294886102aa 0x4dc576817092cf 0x45412780df0c26)) (q (w 0x14a443082290dce 0x1a72576c967041a 0x8ac45e8b09016e 0x184c3bf81370dae) (w 0x1b9c08a80d101be 0x259c106852910c2 0x2bb40ae86e3160e 0x1dfe1148b0f0de2))) (q (q (w 0x8ac3b888bd0d39 0x1b9c08a81370d3b 0x259c1148b0f0de2 0x14a43bf87e70526) (w 0x63c098869c95db 0x184c1d380ab04be 0x1dfc3f3829315da 0x454294886112ce)) (q (w 0x2c3c378820d0dce 0x294313425f8452 0xacc13287e70496 0x13b409b8131031e) (w 0x22d4117822b09d6 0x8a410686e7022a 0x1af44b3825f0d92 0x8a620f89fc814b))))))))) (q (q (q (q (q (q (q (q (w 0x4642998a9f0479 0x2a6208cc0d90236 0x112c1e2411b853a 0x17cc08d425f8a12) (w 0x107c4fd411b8cd2 0x189e09881708897 0x157208dc11b0a61 0xd74188469d915e)) (q (w 0x15c427f83c48eff 0x259e18b899a915f 0x14e24cdc0ad11f9 0x237a2bac5170aea) (w 0x46c36249fb8aee 0x46e58786f1014a 0x22d4116894b1609 0x5c40bb815f02b2))) (q (q (w 0x46c36486e7022a 0x28ae0ac8a2a95db 0x294362869d1531 0x129437a82af0a7a) (w 0x1a7605286c5091e 0xf341f58a4f0db5 0x14142818b0d078a 0x22d434e845109de)) (q (w 0x4540fc88931456 0x2c3c37885250dce 0x1b4c08d86c9063e 0x1b7c23181168a07) (w 0x122a08bcb0f0de2 0x10f4576830303da 0x144c20f81390872 0x1b2428186ed022e)))) (q (q (q (w 0x45e35e86d30236 0x140e289828115e1 0x1d944a9894f0c25 0x5c40bb804f0a26) (w 0x1b9c08a850310aa 0x1a7609c811b0d92 0x10ec1d7847514d9 0x16c417c882b100a)) (q (w 0x8b413380ed132e 0x184c10880c50dae 0x13c34e80ad005e 0x21540bb817100ba) (w 0x1b9c08a81390a06 0x1af4289811b0d92 0x1b7c22f8118822b 0x2c3c37881170dc6))) (q (q (w 0x29608a80a50d8a 0x262c45a82b5127d 0xae444c411594ee 0x4662558384822f) (w 0x239208dc13302ed 0x84c1254385894a 0x1a7642088ca8c27 0x87a35ec26705b9)) (q (w 0xa9416546c59082 0x14e427788e48d93 0x20e236dc573094a 0xdb425b46df883e) (w 0x1b5a1b6c4d509b6 0x1184297469d8d3a 0x1b4c1e4869c8daf 0x2943608b0f0de2))))) (q (q (q (q (w 0x1a761b08ad2814b 0x1b6a360c51713f5 0x117c4b846d38a3e 0x1b8e22f89688db7) (w 0x512373c45f13fd 0x14a443041458a32 0x1bc622f89ea8ddb 0x291a37ac0070e01)) (q (w 0x15ec08a47018a2a 0xee628a83b8822b 0x127a321c4630c85 0x148c544449f83be) (w 0x97e292825e8ecb 0x116241cc51f1411 0x2a9a22ac45509ee 0x1a437a44598a2e))) (q (q (w 0x1c4c038869a8deb 0x1c4c034878290c3 0x14cc4ce865e9133 0x4ae09582229197) (w 0x14e2180c0a50601 0x183c32448e58a3a 0x138427385ea8c1f 0x24fe3de8a068bd7)) (q (w 0x8ea4b8c04302a1 0x27ae06c8533153e 0x28fa215c4790855 0xe941e24479819a) (w 0xc041d643a58a42 0x27fe444879493f7 0x2a52503c4b108a9 0x11bc4964a0994f6)))) (q (q (q (w 0x1e52496c51f08b6 0x5c3434a2b8702 0x1a5e34b8013001a 0x28fe29084010789) (w 0x1572450c8a10a61 0x8143fb4a479542 0x1276052849c8fef 0x122c5c0a50b15)) (q (w 0x2944594005814a 0x165e05285969167 0x16522f2c0a50bc9 0x2942ea4595814a) (w 0x175e05285d68bab 0x163a2e9c0a50ba5 0x2940bd458f814a 0x27b605289ec82f7))) (q (q (w 0x47242fc0a510bd 0x29452f411d814a 0x296052864c94bf 0x19362ca85cd02a5) (w 0xa94536c3f50fd5 0x29ee2ca85d494ef 0x217a544c5bd025d 0x93a0eec61d03ba)) (q (w 0x12dc26b4a99901a 0x1a0c30182ca9543 0x169253bc2a514ee 0x5422d2c0630b16) (w 0x19b20a8c5d30b96 0x1ec400b800d0026 0x2b4e2cb8336954f 0x191411e84e5088d)))))) (q (q (q (q (q (w 0x2bb6334865d0be6 0x2bc60ba803102e1 0x11022c9c1210b25 0x110610f82210052) (w 0x130a0a0c1410875 0x205424b855b06ca 0x2c16332859d0cba 0x2362583c32708ad)) (q (w 0x2366124876902aa 0x201443a80bf1221 0x2c3643e85709223 0x116a572c52715c9) (w 0x20ac4664b0f82ba 0x2336334865f0b42 0x2c563e881f90e1d 0x2c5e238846f1569))) (q (q (w 0x1e4a4c8c5271321 0x2b442c4b17962e 0x1ef442284389633 0x142405185f89637) (w 0x11c42398037045e 0x2c7e2308b14963b 0x2c54407c53d101d 0x211423e842c9643)) (q (w 0x1840b980a5024e 0x1a5c3e880eb00ba 0x5240a781f703f2 0x8fc39584e50e1e) (w 0x16dc3f98abf138e 0x14cc334865f0be6 0x62415c874301b2 0xa4c3bb8465031a)))) (q (q (q (w 0x1f1c19f83450692 0x205459040a5962e 0x2943ec852d0cba 0x29658b87c70526) (w 0x292232c4910ca1 0x29658b87c7163e 0x1cac28688010f45 0xb5c14986c10a72)) (q (w 0x36405287d50a2e 0x11943ec82b90e86 0x2c5c3e3829303ae 0x1fac1fb849c88cb) (w 0x119458a46518aba 0x119422e8b1488cb 0x14e2232cb170f8e 0x142c16b85398a36))) (q (q (w 0x2943ea84650f7a 0x119605e80e8814b 0x15a23bbc47d10bd 0x1e4a400c5770a2e) (w 0x14842b443d587aa 0x29e258ac47308de 0x2c542be8aa70702 0xd241a281f70d2e)) (q (w 0x1c3c0fc87d1067e 0x29440087d5163e 0x1e4a052c47308de 0xf343d8480187a2) (w 0x19942ce84c70702 0x20043ea84910a5a 0x1f6440087d5163e 0x1a5c0fc87d1014a))))) (q (q (q (q (w 0xcfc1a4834503ee 0x2963c981d70e1e 0x2960528b170f8d 0x2c6a19fc36515a5) (w 0x11c4236818d0312 0x11c423789908693 0x1d0c14f884a898f 0x5143ea87d9098e)) (q (w 0x1ec40eb847108de 0x1a5e38780a50eb6 0x17cc40a885b0471 0x14c442dc6690cba) (w 0x147c58885709323 0x1ec40a287d50d2e 0x75c238846f08e6 0x17e234bc0a50eb6))) (q (q (w 0x8ac35a80c70186 0xa4c164826704ee 0x11bc239851f0ae2 0x57c052875b03ae) (w 0x1f62588c70f02d6 0x1d6c0eb8b111192 0x2c463348603014a 0x11bc588852508a5)) (q (w 0x9cc1644b1188e2 0x180c052875b03ae 0x1f6428f8570962b 0x11bc2398293053e) (w 0x19a458a872a962f 0x1d6c58b85311622 0xf3c3ea4b11814a 0x1d0a34bc6971622)))) (q (q (q (w 0x1a5e3878697098e 0x2c3a4c8c29f1321 0x2c3e238846f0a4e 0x1f52588c46f08a9) (w 0x2bd428c87d91322 0x1d0c588814908a2 0x1d6c238846f161e 0x1a5c1f5870f014a)) (q (w 0x1a5c18f87928d2f 0x2942c8875a8d2f 0x1d6c15286690c06 0xa743a14591814a) (w 0x14c42c887d90a46 0x75c16780a50eb6 0x1d6c29886690c06 0x2f44ce4591814a))) (q (q (w 0x134426487d09323 0x1d6a268c1d706ee 0x1052587c0a504e6 0x11b423784d306ee) (w 0x11cc20085709623 0x2c3c1684b1588de 0x14c4334860303ae 0x17e2587c0a50eb6)) (q (w 0x228c3e84b17826e 0x2c7e106824a9637 0xd263de85130691 0x10b2590c0290259) (w 0x212a591c19b0342 0x1d6c0eb8b25853a 0x2c5c0b94b27814a 0x93c06f820d0dda))))))) (q (q (q (q (q (q (w 0x16445938743041a 0x3aa58bcb0f0e56 0x2c9e106824f01a2 0x1745938b250e85) (w 0x14b433485b7162e 0x2c3c395834908be 0x2943ad81d70b22 0x2ba22c8c6970f8e)) (q (w 0x2ba623784730a42 0x16462c888010fa9 0x2c5e13482710bad 0x10e2592c4f30495) (w 0x9d442f4b278a22 0x16462c8870e9653 0x2cae09685c10ba5 0x59a42dc85b0a5d))) (q (q (w 0x1e4a0b3c04f02da 0x164194416d8792 0x2cb60b5843a80b3 0x2642597c3cd0f25) (w 0x2cb439582f904e6 0x9cc56849918692 0x2cbe59787b0965b 0x14c432f89910e1d)) (q (w 0x1e8c2c8846d0846 0x2646052875b02da 0x13242688b110fa1 0x1674333863903ae) (w 0x1ef422f852d0cca 0x2cbc34b87c71322 0x125442f44c986ee 0xccc1bb8a7889a3)))) (q (q (q (w 0x59c21782f90f26 0x197c3f9841d0312 0x197432286db062e 0x1ef4597845f0a5a) (w 0x52434b87c71322 0x13241994b118b22 0x6240b382f90852 0x197432286db062e)) (q (w 0x26443de845f0a5a 0x16440a486970f8e 0x20ac0b687a31332 0x117c296865f0fe6) (w 0x1a5c3e389910f7a 0x1e4c587872b1622 0x59c1338ad082cf 0x59e052875b03ae))) (q (q (w 0x28c2fc80c7051d 0x8343fa88c50a12 0x11cc0c181690a3a 0x294238818d0312) (w 0x1f54287816b0d2e 0x16ca0b6c59102ce 0x2943ad81d701b2 0x16440b6815b0e86)) (q (w 0x21420c1c267015a 0x56c3a1814903ae 0x804052875b02da 0x5ac0c1850f045a) (w 0xa740b387d50b22 0x56c3a180a50eb6 0x2c6a0c1c59102da 0x1f642fe8573100a))))) (q (q (q (q (w 0x1d6c0eb865505a2 0x1d0c1a48149014a 0x8ac133816d02b6 0x8c427d88df0402) (w 0x1644287816b0306 0x1d6a0b5c1670faa 0x5ac39580a50cf6 0x2941ea87a2814b)) (q (w 0x29638781670faa 0x2a520b3c53d0aa1 0x9cc53b416b88ee 0x60e149880e82db) (w 0x87a18bc0b114bd 0x126c2ad4349840a 0x1b9c2ca43d587e2 0x13262e1812c8937))) (q (q (w 0x1f5228ec58f0c8d 0xe4c3d8880114a2 0x11b423784d706ee 0x2963e88793014a) (w 0x175a236c0bd1195 0x148458a455b8382 0x131e26387c68b23 0x29440087d508c2)) (q (w 0x65442f45b38e1e 0x205449584c68b87 0x294387852d0cba 0x14f440087d50b66) (w 0x14a41498b150fb2 0x2b9419444c78f62 0x13c406f83cd147e 0x1fa43768b1d0bf2)))) (q (q (q (w 0x9dc39586b5041a 0x180c165826704e6 0x24d43ad85350cd2 0xd1423989490fb2) (w 0x20043ea87b10e1e 0xd1626385b30a52 0x1f541a28acb0e85 0xa4c2c887d91002)) (q (w 0x15f416044c78f62 0x1fac3ec8ae90b22 0x624298865d102a 0x1f541a287b1031a) (w 0x1f1a160c4c71002 0x11c42378461156a 0x199a1a2c8010faa 0x29a416044719616))) (q (q (w 0x1e4a160c8010faa 0xb040528345868a 0x131e23b88da8583 0x153a2c8c17b0b91) (w 0xa4c16545b388f6 0x197c40285b28b93 0x16462c881528b67 0x2cbc2fcc3f50581)) (q (w 0x49c4e688448c8f 0x36407380ad0456 0x162416982b90e86 0x1f6429085670ae2) (w 0x62423784730c8e 0xfac38784b9031a 0x16dc32f840b0582 0x29459785350cd2)))))) (q (q (q (q (q (w 0x1f620c4c8010faa 0x11cc14985f913b2 0x2cbc16083eb08de 0x11cc29189d0831b) (w 0x2afc3a142d388de 0x1d6c32387d905a6 0x624395818d15be 0x14d433486030be6)) (q (w 0x20043ea82c107d6 0x10ea052c0a5068a 0x137422341898656 0x6fc0e18446831b) (w 0xb4e01983108583 0xcae06380c30c35 0x15421a2c4810aa1 0xa7c2ae446f8a82))) (q (q (w 0x17e60a1861888e7 0x93c29385230f99 0xd1613a83448c8f 0x115a237c26b08dd) (w 0x4840c7416382c6 0x93412782b3056e 0x15144e24655814a 0x1a5e24c85608a8b)) (q (w 0xd22129c52304a5 0xa842e9434984da 0x13842a746b5852e 0x48c090824a8e1f) (w 0x107c25284528e57 0xae42b547438a3e 0x107c21b475b8a46 0xad605282b48f27)))) (q (q (q (w 0x16620c7c0a5031d 0x2944794599814a 0x1ec605288bc8f47 0x22d23dec0a51171) (w 0x29449b47c7814a 0x1f5605289408fa3 0x24923ecc0a510f9 0x2943b44801814a)) (q (w 0x36052800c8ed3 0x24a2422c0a51289 0x29442e4851814a 0x4e052801290bb) (w 0x288200bc0a5002d 0x294380487d814a 0x22d60528a328e03 0x25d208ac0a50229))) (q (q (w 0x29450b48b9814a 0x1d960528764917b 0x2c3242ac0a510a9 0x2942c948cb814a) (w 0x29605288d88b27 0x1bdc37787430dc9 0x19ca3a1c1210dc2 0xa6c2ea48d9801a)) (q (w 0x249649c855691e7 0x163c2fa49299326 0x5c009866a8beb 0x15ec3d94937801a) (w 0x201449449398afa 0x250610e85569253 0x11dc29689290cbd 0x251614382b49253))))) (q (q (q (q (w 0x250640289411325 0x1f1a4bac4ad12a9 0x4c46c499182aa 0x7b415a48d9802e) (w 0x10e24ccc2df05ca 0x10ea4e2c135090e 0x285e09a89d1890e 0x288615a885505c5)) (q (w 0xb9416f82b310a9 0x28fe03c803c9467 0x87a53bc2730aad 0x9c42ea4acb89c2) (w 0x2f43914ae984d2 0x48c08f82309617 0x10be20e842e961b 0x2b52587c0bd0e59))) (q (q (w 0x2882588c5130272 0x15f44cc82830516 0x4e44894283821e 0x7b44034a218a26) (w 0x1f640524807814a 0x48444786c6814b 0xacc0c7488f8246 0x2c6e1068ae4962b)) (q (w 0x2c7614d81db1095 0x2cbe5728505106d 0x2cc610182730441 0x2bca0a9c1bf02a5) (w 0x21540bb4b3382ba 0x2c5259ac1390a06 0x2ec2cb4b15856e 0x51c0b84b378166)))) (q (q (q (w 0x21dc5974b3995e2 0x66e0cd812e90ef 0x11ac40284670a9d 0x7943e8446b8cbe) (w 0x1ae259dca330faa 0xbe41994b3d816e 0x10ec34e803c967f 0x2d0605b86ba807b)) (q (w 0x17d25a1c0b70d5d 0x29843e345f58342 0x2d161eb879894c3 0x298234fc69f0d95) (w 0x10c426a4a61841a 0x2d1e25484528863 0x24625a4c10d05b5 0x1dfc21c45a38b46))) (q (q (w 0x2d3659b83369697 0x10f421c80390efd 0x13dc27d82310eff 0x2d46270855c969f) (w 0x63a5a9c3150665 0x8bc115820f0262 0x1666198859896ab 0x2d5e24a814d088d)) (q (w 0x1a923bbc47b0eed 0x19325acc65b0186 0x43c59d464d8086 0x1214181843a96b7) (w 0x2a0628b8a8096bb 0x20324cec02d1339 0x57457282490ac6 0x2d860e2816896bf)))))))) (q (q (q (q (q (q (q (w 0xec25b1c1490479 0x99c4d043b1884a 0x147628e84829343 0x184a5b2c3810829) (w 0x1ad216bc85505ae 0xe2c26d46138bca 0x2da628588e496cf 0x5c25b5c48709b5)) (q (w 0x29ea5b6c11f0242 0x76c2624b6f829e 0x29d60f08a7496e3 0x93a479c29511e5) (w 0x73c1244b738142 0x2dde35183ae96eb 0x5d25bcc05508ad 0x114a440c88110aa))) (q (q (w 0x7242594b7b8962 0x34009861e8393 0x7e45b64b7d802e 0x2dfe22f870a96db) (w 0x66e2f7819b0ff1 0x1ee22f7c1551671 0x2dea59cc7bf08c2 0x164e28f818f0b26)) (q (w 0x2ba254cc5271531 0x124c2684ae983b6 0x21601a80848927 0x112a1d2c4050749) (w 0xbb4459444b8a4a 0xc06174830085db 0x45a268c5231195 0x28d45aa41178af6)))) (q (q (q (w 0x182617486089167 0x1dda465c4eb169d 0x11a4249477788ce 0x27ee17689fa8927) (w 0x24a2488c27b1221 0xcc421d492988c6 0x2d5605b86a0969f 0x175a5bdc0b70d65)) (q (w 0x1c225c0c1df03b6 0x14141264b7f96fe 0x117c3e64b8389ee 0x117c3934b858f86) (w 0x21343d64b878e4a 0x1b8422f86e4909b 0x2e2e22f878e9713 0x12944ab4b8d8f1a))) (q (q (w 0x255e09081250dee 0x164a4c6c98d1671 0x1f6457985050426 0x11843934b3982ba) (w 0x11843c74b8f8e5a 0x9440734b918f2a 0x27e64fc80ec84a3 0x2e4e0918121049d)) (q (w 0x2ba61658ae9059d 0x8820e3c1c7031d 0x64c1684b95840a 0xbc25cbc271044e) (w 0xc2c1a58013002e 0x80c5b1434b861e 0x12862eb84a096c7 0x2a9221fc475087d))))) (q (q (q (q (w 0x92a156c0e7055a 0x5d227cc4f90a0e 0x2e660aa811300e2 0x14ca378c1270de1) (w 0x4c41164aed95da 0x5f40c082c49737 0x4941c286e4858b 0xff61fe8ab2870b)) (q (w 0x21ba51aca350d85 0x5ba5cec20101a2 0x15825cfc68703ee 0x1bc32c4ba18562) (w 0x8c2194ba380d2 0x117c3aa44338042 0x118435b4ba58eae 0x11843ab4ba78d66))) (q (q (w 0x118c3aa4ba98eba 0xbbc3be4bab8eba 0x5742938b1e85df 0x78c2c785d8963f) (w 0xdbe1b784b2975b 0x2ebe32f880514d5 0x14c25d8c3d10f21 0x3344b1446b88d6)) (q (w 0x11ac5d887d292c7 0x20c6418867488d7 0x39a4bec4a712f9 0x39a5d8c0bd0212) (w 0x20142ab4bb3817a 0x115c1e1824e976b 0x195e0e58656976f 0xcdc06980d70b2d)))) (q (q (q (w 0x13ae2758b249773 0x2ec07680230769 0x18cc415863d0b6e 0x12bc1928af4964b) (w 0x2b6e13d8ada9777 0x2ef6075801f01cd 0x2efe4f289d50ba5 0x27b2044c3730111)) (q (w 0x299c07380ed0082 0x10401182ec9783 0x39c07683b5075e 0x10c022844885db) (w 0x1872373c6e701d6 0x278a5e1c1d903b6 0x2a7e4258531153e 0x3ac103804314f5))) (q (q (w 0x2a7c11d823f177a 0x19a42f982090b6e 0x208c4df42098a62 0x288e51185fa9047) (w 0x22ea54fc13302dd 0xd6455048bb8066 0x9cc36243598672 0x2a863e388b28d8b)) (q (w 0x2f16090812508ad 0x18625e3c525063e 0x2f26008800b002a 0x208629e88210ab9) (w 0x2c9e092811f164d 0x49408f83070da9 0x1b545ae8658860f 0x2c00a84611712)))))) (q (q (q (q (q (w 0x2d76221811f0022 0x22ba1b4c36910bd 0xdc6290837106ea 0x2e22457c39f075d) (w 0xf125e5c443060e 0x15b427f84ab0652 0x2482194c5210ad6 0x122c27fc125023e)) (q (w 0x49408f817f0872 0x1b0c00c8232824b 0x248640a89b882ff 0x12e223804b0889) (w 0x118c29a8bb50cbd 0x4400a800b0f06 0x47c3618a4b08ee 0x250432f4445815a))) (q (q (w 0x118c23b84450a6a 0x4400a800b0f06 0x2f41e4862c888b 0x2506008800b002a) (w 0x250436185130249 0x1b5425c84450dc2 0x20ac40288b0824b 0x10ea222c5310cbe)) (q (w 0x197c41583b505f2 0x1b642228475023e 0x1e0c09286e1060e 0x14c400880150016) (w 0x4400a800b0f06 0x9240c186f69163 0x196c58d866b111e 0x484008800b002a)))) (q (q (q (w 0x19cc1498ade8307 0x35432d818315c6 0x1042198a750b4a 0x167407380ed01a2) (w 0x180c2db87f3102a 0x19a432f865d0cca 0x1b3c09081230a6a 0x494458846308ee)) (q (w 0x4400a800b0f06 0x47c5cf41839792 0x4400a800b0242 0x1740c186cb1792) (w 0x14d4333863916ca 0x2c3c188b108c6 0x16dc0768011002a 0x22c423185350cd2))) (q (q (w 0x540058783024a 0xf4436a41258022 0x9dc0bf4125824a 0x44091826704e6) (w 0xf2430f417f823e 0x10ce1e6861e8307 0x222a092c1250dba 0x784168488b91f6)) (q (w 0x23ee1e686d49163 0x4924a0c5251075 0x49600880150016 0x19aa4dccac50cd1) (w 0x14c43c14a4b8a4a 0xd1c1e48b7c958b 0x2b8e092833b0682 0x99c49f8a210c31))))) (q (q (q (q (w 0xd042078601150e 0x2c6e09283470676 0x2b8e33d8ae30c59 0x28844e18a870c35) (w 0x99c0ed861910be 0x212416582cf140a 0x2c6c24f83ef07e6 0xb9c30a8ae30ce6)) (q (w 0xcec1a08433154e 0x268a571c125068e 0x10542608b1b9482 0x18e4165826b0bae) (w 0x199c0ef8603100a 0x14c442586690cbe 0x196c1738615163a 0xd042198aa715c6))) (q (q (w 0x130609283470676 0x1b44571c3d10c3d 0xd1c1a084c1173f 0x28ea260c1250676) (w 0x175c4198a3b934e 0x185424f82970542 0xd0455384c105ce 0x49421983470676)) (q (w 0x18b2260cae30f06 0x2f45844bb58306 0x2f3624888209793 0x14a45e7c2af0cb5) (w 0x2cc05d859497a3 0x11440e784b497a7 0x57430c44b588ae 0xbcc2ac84b497ab)))) (q (q (q (w 0xd045e884b905ee 0x1b5c3c14bd7824a 0x1a044418b7d07a2 0x14241fa853b1256) (w 0x2f4417a82f7041a 0x10cc5538bd70cd6 0x4941a3833b0682 0x19c432f4681979e)) (q (w 0x1b5e29686718a7a 0x144c3c1861b131a 0x2f5c25c86810a1e 0x12441fa883c8d03) (w 0x1184296865d102a 0x12a441cbd70cd6 0x18b25e7c6170c0a 0x20f455383c71762))) (q (q (w 0xcec1a383411106 0x19a42db8491024a 0x19cc297865d102a 0x2f5c33584610d02) (w 0xd1c19d8341173e 0x1ef449f4681824a 0x24fa3dec4b908c6 0x1ef623187bd0a26)) (q (w 0x116c1e28bd501c5 0x203c247866b0a4a 0xfac32e88150aba 0x14f43de89490a5a) (w 0xbd417982f105ee 0x49419d83470682 0x38e57187830d02 0x12e423084b50cd5))))))) (q (q (q (q (q (q (w 0x4941a082f305ee 0x1e0c2ac84611496 0x2f3433544b595c6 0x2b8c3c186810a4a) (w 0x2f5422d47bd896a 0x2084407848f0cd6 0xbcc17b8abf0cb6 0x17cc3de8681024a)) (q (w 0x205407186730cd2 0x1e0c25a852f0cba 0x298451040e395c6 0x12d626f891888b7) (w 0x2a9c2388ae31589 0xd1c1a083eb0802 0x38c31d81250676 0x19cc59a861888e3))) (q (q (w 0x1740c1862d1766 0xd0426089bd01d6 0xf14068833b068e 0x49417a82f308e2) (w 0x16dc071863b0a42 0x8ac33940e38cd2 0x49c10e80ad04ce 0x18b44e684450aae)) (q (w 0xd0423b8b7d0792 0x2014092833b068e 0x38c30d84630cbe 0x1e0c2988ae30f06) (w 0x201445140e395c6 0x130627088a088e3 0x8344b98055128d 0x10741608a528d03)))) (q (q (q (w 0x28e400680e28f7b 0x167c2f58224901f 0x220e192897c8b3f 0x5f40d181ad06d9) (w 0x7a60f487d08347 0xdb632a8213031d 0x297a451c0df133d 0x2de40b2493f84f2)) (q (w 0x25f61e4879882cb 0x664568499f8f52 0x160c43449bd8342 0x1bae20f86ea9473) (w 0x11f613e847d0aad 0x212525c2030d89 0x142c56a40858356 0xc3e1878a3e8357))) (q (q (w 0x294251fc57913e5 0x12245b34a539432 0x2b562318534958b 0xc6e45e831b0019) (w 0x28f20eac1d50115 0x15a245ec8f109c2 0x150c495492f925e 0x183430285d107da)) (q (w 0x270c1b38bce87db 0x18360fb88c68ba3 0x10e421e835d1175 0x11744fa48bb8276) (w 0x72416e48c788ee 0x1f4417041c98ad2 0x12b456288528ad3 0x22d408c84d911b2))))) (q (q (q (q (w 0x2d9e36185490a8e 0x2de640484df1059 0x191440a83ed0095 0xfb61e8871e8097) (w 0x7a63ea81e91089 0x42654b81091079 0x2aa3eac38b14dd 0x149444140ab842e)) (q (w 0x1e4e2428792908b 0x752441c3c90e3d 0x14f445041d586ea 0x29be1e6871e86eb) (w 0x10425cfc57b1565 0x11c52e441187ea 0x2976298872e808f 0xeb25d8c02b0c11))) (q (q (w 0x90c1e24b3f967e 0x17c4f842438a0e 0x2f3e290887c979b 0x14a410a80df049d) (w 0x2f565918b2a97a3 0x23625ebc3f5081d 0x290a1fdc3fb07fe 0x65410443ff8a8e)) (q (w 0xb441508b2891b3 0x15c2521ca05059e 0x280a1dec3bd0782 0x29ea1e0c7f3100a) (w 0x27a620e89e90dce 0xd601a835f0621 0x148c2b885010495 0x96c0d281c686bf)))) (q (q (q (w 0x280e0688ace838f 0x4dc0ae88a71189 0x2e40108856914f 0x35c30948c59216) (w 0x35c2f2461381a6 0xc8c0b140d381a6 0xea42a54a7b8a4e 0x152e12d88728753)) (q (w 0x28c2a580a712d5 0x2844b540a38a26 0x142412e826110e6 0x83420f85270146) (w 0x9dc35640a38a26 0x6c448940a78ea2 0x5840c7813f0872 0x28c00a8513083e))) (q (q (w 0x9741068b7284bb 0x6c411942618a4e 0x1426289813f0872 0x9842848965031d) (w 0x54051825d08a6 0x28e106841f0a4e 0xbc212ec2a5152d 0x10f401c877f14f6)) (q (w 0x83420f813f0a12 0x29f2130c0a30a26 0x242417845098a26 0x38c32c454b887a) (w 0x152c09c85f88cb3 0x152e289841f0146 0x114c26681710c31 0x48409286ef164e)))))) (q (q (q (q (q (w 0x28c2a5800b023e 0x58a266c527083e 0x122a0b1c527064e 0xc3421c800d094e) (w 0x144c20f82f10076 0x129c2fc843c894f 0x584130818f1206 0x115c57d8451178a)) (q (w 0x28c289820d0a4e 0x129e20f8163099a 0x63c0b08b470915 0x10e4186800d1206) (w 0x9841798143087a 0x28c289820d0a4e 0xc9420f8163099a 0x13fc56340a3894e))) (q (q (w 0xc7c051800b023e 0x107c0b184cd094e 0x49437740a38a26 0x2c543e388aa82c3) (w 0x3844ae42618a26 0x11343b4895e861b 0x31c32c44a7841a 0x2fc2f544cd8186)) (q (w 0x10d435540bf886a 0xd4442f44358f12 0xb4416585570376 0x17d22a5c9e513aa) (w 0x190c39645f584ae 0x201447145f98e4a 0x13f42a4859290e7 0x8bc10880e28b27)))) (q (q (q (w 0x50e11585130286 0x48408f896d0d7d 0x1bba455c1250dde 0xad2377c12512ae) (w 0x145436142b59156 0x255e2e486ca9157 0x5fe0bf82731155 0x14cc334860312ae)) (q (w 0x1bbc37286cb1796 0x2e244f448ab8ab2 0x2ec11985130dc2 0xd9417680ad0166) (w 0x212c207841514a6 0x9d436183cd0dba 0x48c133826b04e6 0x16dc37486cf023e))) (q (q (w 0x197c402882b0cd2 0x199c31c865d0c8a 0x156437786e50a62 0x14c433486030b92) (w 0x22ac36c86cb0526 0x1b6c251881c8d9f 0x1b3e36786d48947 0x8f2370c5111545)) (q (w 0x15420a9c23b02a6 0x66613a82c90332 0x582092c1250e85 0x74404442c9870a) (w 0x7465b681608113 0x2e6a1c2c51510cd 0xdcc1b846e5850e 0x98615b826086e3))))) (q (q (q (q (w 0x2fa064c0c9061d 0x119c2fa40bf84f6 0xc3e23484a0856f 0xd621b9c17d0bdd) (w 0x2c34253435986ba 0x5e60bc8bc28943 0x772253c527176d 0x274c5df417982f2)) (q (w 0x17be22f86e683bb 0x27a22a5c9d30a95 0x215431345f588be 0x57458f82b3162a) (w 0x9845c2462783a2 0x1b9e0e886270572 0xeb41d789d31761 0x1d0e18187928dd3))) (q (q (w 0xff62bc854707f9 0x59a104c2750411 0xeba3c9c26708ea 0x1f644c14867815a) (w 0x1b3c3ec48ab8a46 0x22e451f4957856a 0x214c0e2845292bb 0x2df24afc51f09fa)) (q (w 0xff44768389071e 0x5da4b2c579094a 0x136c1c783110066 0x7c42438a17026a) (w 0x15e44b28703171a 0x2c4409c8b4a92cb 0x25824b5c41f0a26 0x160446f496182fa)))) (q (q (q (w 0x14fe29f855293d3 0x3b407580db166d 0x29f60c9842c94f7 0x6040c384b309a1) (w 0x12ce58a824a830f 0x1c0c51c81f90861 0x1e5446d858308ea 0x19743388805102a)) (q (w 0x250c29682670cbe 0x109c22244318a7a 0x3e41dd83b50862 0x9ec40d44319086) (w 0x210e184843c9037 0x8ee12c82570475 0x966292841f1075 0x20ee1528a230d91))) (q (q (w 0x8ec0d0847b139d 0x5c20d0c5530a9e 0x8ee09c850310aa 0x129a08dc06f0235) (w 0x68c0a344a782ba 0x7e44a3896d15e2 0x24bc4ad81fe8347 0xae417182df034a)) (q (w 0x140e2bd89f283ff 0x204244dc20d1135 0x49c5044811855e 0x11dc117823104ce) (w 0x2c5442a8a9e925f 0xf2439042b38566 0xd84246495b8e3e 0x2c8c0b341b38366)))))))))) (q (q (q (q (q (w 0xd8640287f30902 0x14b2246c55b0c9d 0x173c17f455b971e 0xd3c520885e85ff) (w 0x193e23b8b1a8b9f 0x273e13582071479 0x2af24f9cbd30ba9 0x103c404863d09c2)) (q (w 0x288e1f9885e9413 0x8fa51cc3f5119d 0xa9451c414b8296 0x120c520423f8a7a) (w 0x2baa325c64b066e 0xfb452e4a398266 0xfb4527872e947b 0xac415485ce94bb))) (q (q (w 0x20542ce855d0986 0x1974332880506c2 0x14b42fc8b050cbe 0x106c29e848f08ee) (w 0x250443c8725110a 0x1c6c394831f0dbe 0xfb4397872d02ba 0x21e220dc7310e3e)) (q (w 0xc9c59744c391ce 0x2f44578867301c2 0x1cba2e7c15d03f2 0x130c24783ed04ba) (w 0x1cc420d85cf0e32 0x28e443b425d8df2 0x1b0c052871f02ba 0xcc0a040a584ba)))) (q (q (q (w 0x7bc0d3818900e6 0x2ce409a817115c2 0x15e0ae8afb00ae 0x2b3c425805d13dd) (w 0x251c59987190526 0x2ce451c8673042a 0x34402b871f0dea 0xfb439786c3014a)) (q (w 0x179202bc15d04ba 0x214c46a40a580be 0x113c2b84141831e 0x15c37c4189878a) (w 0x294c511840e80af 0x5420f7c9a7140a 0x2e1c20e89690bde 0x13b427e89c50e4a))) (q (q (w 0x15b42b586f9091e 0x8dc39482930542 0x16dc36188ab0322 0x14c432e86450cd2) (w 0xfb439780570e4e 0x16dc53385f484bb 0x191432f882b0cd2 0x6d220dc5310cba)) (q (w 0x285c09a8a91006a 0x106c39286f9090e 0x212c16581d704ce 0x16dc50289b304ba) (w 0x1ca429886690c06 0xeac02b87270e36 0x22ac0c883ed0e5e 0xd629486c30af2))))) (q (q (q (q (w 0x11d426a841709ad 0x201454b848f11b6 0x25fc29881d70cbe 0x1cbc01a8731054a) (w 0x150c24e403587da 0x157c2a28561032a 0x197430188150d92 0x1c6c4bf85310cd2)) (q (w 0xd3415283ed0e5e 0xfac20083fb0e62 0xd602b8727006a 0x10541f98a130c39) (w 0x294c4d3840f03de 0x201431c825d93ca 0x197c33386031056 0x1c6c39485310cd2))) (q (q (w 0x1c8c1f6872f0972 0x6342a74035806a 0x212c24181b9037a 0x279442f82a10f7a) (w 0x6362ef8649140a 0x290c4f281db03dd 0x269c20789c307e6 0x180c396871b0e52)) (q (w 0x197c402882b0cd2 0x15c2ad86670c72 0xd601a83ed0e5e 0xd40f7c3cd0e45) (w 0x76c52140358e3e 0xfee2a58414869b 0x63201ac03512b5 0x197c40286690c06)))) (q (q (w 0x63629a865d0c8a 0x233a20bc1170e61 0x14f41fa8a2d1342 0x1be40fc81170e62) (w 0xd438c8057171e 0x1be220dc3ed0e5e 0x103c39683f5082e 0x14b4333863916ca)) (w 0x1cbc01a87190836 0x41787da 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,959366236432547868),(26,100617394069556),(27,1098981675319574661),(29,108312969494662),(30,72543998668459206308331653),(35,886458763716739102561779728391),(36,8120336392),(37,4605276765716546283459627806396654829693403202),(40,122607224676495),(41,13825794191),(43,127005875404852),(44,1035941177416278183),(66,108312969576589),(68,122608365469839),(75,53198639728292136364343429),(81,127008962437301),(82,14647012041997536010244),(83,954868684588482621),(84,100067639189659),(85,7748474768760792842387),(95,5704687645),(100,69218862224589580804358277),(105,218257487486980),(113,80273342496881),(132,1720444884764966935),(138,9408924951217087725728),(139,9408924951217222000800),(140,9445881516149314232496),(141,905320293735932037),(142,1787965339640979460),(146,89618654216292),(149,11363649242107861958661),(150,1315079681447600132),(151,1315106069726666756),(158,99517413433477),(160,5172618633494152180603390147264674),(161,8449455562004655816817),(162,1121527164602957921),(163,1026919682631049348),(165,11437260579116543033351),(168,32038674285319895036256262),(169,93702598165046504173256710),(176,1966243),(177,127008761110663),(178,74357461319984127709347991),(179,208915732987964),(180,1035927981531652230),(181,1603343596663906340),(182,69825498456117),(188,18611342099260499994968268333807779889),(189,1769972931565568044),(191,117108927635517),(193,117107787350148),(195,5172633491494854327308035040927906),(196,5172633493308279950220325446541462),(198,20106845328597185765002808552726216769),(199,102266259734690),(204,14020966714974589665325),(205,93098061459272188503171076),(208,34714120668191289106941155690812731265796429545494),(209,42540184495353121949754427684775338150),(212,73751559406503730701631636),(213,1121523316177797284),(217,15906668685),(227,105016045478050),(228,42540468498610616544949466179386720444),(230,9408924972110560436392),(232,12953395363),(234,16040190086),(238,1783634381123362862),(244,77378373722796522057474193),(247,110512998973492),(255,5192928282312656385221114383827088),(260,299613528476544799993112223766),(261,14646976032994075500562),(268,71333560125763489279221905),(276,1148550411634647241),(277,103366241058964),(282,18790932500),(285,8449478080004202217634),(287,8523620417),(288,229253879201852),(289,9076797992246309183655),(292,104465886920854),(296,23689609236),(297,9408695262138332397718),(300,127008962584742),(302,517287690648452584203586349774876887760961),(303,619043772936270750636192448662),(304,8449478085502700003490),(305,140754199961781),(321,9408852893622244491421),(328,103915929854108),(332,175930383802427),(342,270246217768943636),(345,477902588124312915239213531269),(346,140200686117036),(347,32945590051500394952376348),(352,13208337187768711503919),(354,139650796011693),(356,140204443983974),(361,954875284611965065),(363,636375536251859229494211821730),(371,80273342496835),(374,102769025321353052179496980),(375,13208949690512576405571),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(383,262470492258846274375257702404),(384,3689691126247949647876),(387,15369674915),(390,127005875388551),(391,33854018585804027250196524),(392,954875284611965060),(393,1026937276696404100),(394,1026937276964839556),(395,3456759802610970293228846919682433648594952196),(396,179225630400518),(397,981896882443313314),(398,1148544913740783817),(404,5192928280801130306435090243305606),(405,8412530535465772695652),(411,15053020595190753755202),(413,923326993851793540),(414,102770058244436240212721684),(415,2150170653798360943369593620054020),(416,932334193106534532),(418,1711434935388610605),(419,986377388634980484),(420,169328750534692),(421,1031444175731146949),(422,6490650879657268016648745269076015),(427,10478097448975510773780),(428,76775681912113108056670382),(431,9408911456361728368806),(432,15385156571807825543213),(433,13208337187768711651407),(435,108211847831768195333365839),(436,2150170653798176453410861072367660),(438,74356059173766546995822742),(439,1080995317645107374),(440,1148531717184864399),(441,8412539555311223431337),(442,8523817020),(450,117110606307475),(465,75566940623001156706558099),(466,140202431004822),(468,74357940935341589365407891),(472,102762421355449467036540948),(473,940867074691396281538810707988),(475,9003042556544038502549),(476,66498779337642041645703302),(477,109961632456725),(478,1148555359906488510),(480,15385071003414905258044),(490,14093884496543895789647),(495,15385134048311459332122),(496,122608030015634),(502,16711581748),(509,7708187255892936311700969948192828),(510,1148550411634614491),(511,633902378211994207992644591822),(520,69825498578999),(521,193520556703823),(523,6752319066878062788625),(528,15436906723),(533,107598567378292548068548676),(535,13134550211474074664996),(536,557133471090417091295136358429),(537,123704857116804),(538,954873082634739762),(541,129757741613220),(543,9003042556540749717573),(544,6247229765882061438279230744051718),(546,66527701934100),(549,130857387729097),(550,1098977826827509908),(554,130857387475110),(556,140204444623077),(557,74357387384380798763606178),(562,1261054628464869384),(565,107),(566,4464580486932766097461),(567,208914457567291),(568,229255758520380),(569,14093884496544365289527),(572,7859209291242790887558),(574,208914792947741),(577,13429734148748914294828),(581,131957301805228),(582,13540410107939457957927),(585,279808000370424893023302664236),(589,8215262291120861381497029038063620),(590,314470321470415540720478142508),(591,7583834157),(592,74357940782199410422628500),(593,60819442221795472521859221434713882694),(595,1040455771018903721),(601,74356059173768746019111074),(602,208914793406547),(603,1144045712428351662),(608,8120664115),(611,208915733028965),(612,1819482839713095684),(614,1080963426908545158),(616,77078245444448234050519202),(628,572023680109404210),(629,134702926586022),(636,116011228913830),(639,134155788198051),(641,9408924972109620846768),(644,1085493419445756077),(654,277331515939669825596911108140),(668,17181909236),(671,25502113852),(674,210015244501051),(678,46733271146516),(685,13873032533796069515316),(692,633883637795466583818462560413),(694,1153061708313116862),(695,1103494072113733764),(698,140204444647649),(709,1751936540138848260),(710,170432825581606),(711,1751958533056086060),(712,32040297616812779986280454),(713,9408970008103478436002),(714,1823994134176776196),(715,1842008532686258180),(716,636376444274583181753176203433),(717,27985395820),(718,3481969),(719,382838957232390164),(720,3547445),(721,114861087454136391298752580),(722,2435051291319650533380),(724,3252489),(725,2400525),(726,3350797),(729,207266130042957),(730,3514649),(731,3547417),(732,3547421),(733,3547423),(735,3219749),(736,3252517),(737,2150158270771006118243477641109550),(738,479136350120307329687736308224544133709861),(739,3186983),(740,175934678769724),(741,3252519),(744,487342837754783080039613353399110532284482),(745,1783483730447679532),(746,1819512527466643500),(747,1842030525603495980),(751,14942340130748496445506),(753,1387155418031472676),(754,1787965337157812228),(756,1026930671908069381),(757,46733271130132),(759,108209191577182775024566279),(761,3547447),(762,3992214526894656620124988110064459950260895748),(767,292768063860949012),(768,436900845264027708),(769,3547457),(770,3252551),(771,59380138115132),(772,32040223973969267557703684),(773,33853944789819434383802372),(774,869287647822094469),(775,2990417),(776,224305607139334),(777,32038969482774016138862596),(778,80273342496875),(779,14610298737421724516418),(780,92368775725188),(781,1026900988382969956),(782,277330608654923736974124138512),(783,109960961769604),(784,226506643775508),(785,229253879201812),(786,4169450606599229538352),(787,1040437629077069993),(788,59379332571156),(790,954843394345042004),(791,864771401797632064),(794,23690420328),(795,69824693067829),(796,3514721),(797,1143994578694602878),(799,15385093521413042249796),(800,3449189),(801,544997684097597508),(802,3383655),(803,6752310062980900307046),(805,8276163986573572531335493967167532),(806,30830043577577798159638532),(807,1010273924179175291839989817410),(808,7748194942240954458372908090081324),(809,4501514521223411597392),(810,9076667379610442629270),(811,1153027619224346784),(812,131951194325124),(813,819735405523927094),(816,3121529),(817,1279072325979054100),(821,1035908187637710950),(822,1008886589873487968),(824,207266465587301),(829,5704785973),(830,69825498669118),(832,1148524020133961863),(835,657604719426961424),(838,4169455102501000355844),(843,14093884491595489198127),(846,16108069005),(847,1098977825819983900),(849,98966516178965),(852,544992733879042096),(858,1783483730917580844),(862,1153027620231053373),(864,140204444229813),(866,544971292596912164),(868,175930383802428),(870,572023680109387824),(871,1148523470914871417),(872,1117012568181407864),(873,140204444623079),(875,572023680713687141),(877,13208413748962578186278),(880,75566940564456010818404530),(881,13208413752811003355174),(882,9002880402216092803241),(883,477902588124366960081593376873),(884,940937192241310437846305849420),(885,1040457421293019302),(886,100617260703879),(887,15503483006),(888,743160466218213477),(896,7859128224801036189853),(903,25502253107),(910,9408969986663605567636),(917,135252682399907),(922,4464580473187864035348),(929,9003096602489420095689),(934,4464580473187998277652),(941,9445881521098123124919),(946,77380661294713593589498018),(948,9408663734191759048854),(950,544992733879058492),(952,66524816064541),(954,9445881516151260635312),(955,34156176199688194714189870),(956,139650191073343),(957,4464621029774571585553),(959,73752924623208216073109653),(961,1116972980930379896),(963,9002835366219214913669),(969,208923115626623),(977,9445818464106672685228),(984,851279847053607069),(990,108210667240147478123126831),(995,869298644079460514),(1000,869298643609600157),(1002,9445818459157327061168),(1004,1148522920622260386),(1008,175926223011895),(1009,8855473083358559150134),(1010,436900846606131222),(1011,1107989974220185750),(1012,846776247090651269),(1013,210015244501054),(1014,14093884491596093464641),(1015,1711554782625964100),(1016,4685909895568832315412),(1017,3416421),(1018,1121499673590669476),(1019,1387155418501308469),(1020,1387155418501275701),(1021,3383607),(1022,1265545583842869270),(1023,279253417023684628),(1024,77378373754332164943773841),(1025,210015244525623),(1026,3416445),(1027,5172492351217068816115931840487574),(1028,67077457846366),(1029,549494686386733133),(1030,130857387319462),(1031,8855419053362740609158),(1032,14094708658023879335958),(1033,1396149973036736534),(1034,3383679),(1035,3137917),(1036,135802303979668),(1037,169328347856925),(1038,13208364209916567396422),(1039,136902083248192),(1040,572023680512360510),(1041,11437553349376742924335),(1042,15237582613718174720022),(1043,2271904730338006202848682145497134),(1044,572024230268117086),(1045,3416405),(1046,436900846606368788),(1047,1878030185027371028),(1048,3121273),(1049,2891897),(1050,436895898468384788),(1051,1040455772025577641),(1052,631424987049895369756034728126),(1053,572024229194113084),(1054,210015244632158),(1055,3449173),(1056,2531449),(1057,9003042556543233196165),(1058,132506655170767),(1059,900799097895395409),(1060,2629753),(1061,66524816064560),(1062,8486529217774857560160),(1063,2629943),(1064,77380661164111952100982929),(1065,1148555905367113890),(1066,869296994543542434),(1067,544965795038658580),(1068,1387138925356941332),(1069,38387859353256356462649382),(1070,869296994543485073),(1071,262470492037476332793191841836),(1072,1117003217701371920),(1073,105565197238357),(1074,1098981675319402643),(1075,186926976639058),(1076,9445818439365111021737),(1077,905332937381265540),(1078,3088693),(1079,1148522370866495638),(1080,1107989974219931795),(1081,27985436732),(1082,3416373),(1084,1071983718196240553),(1085,869295345141883030),(1086,77078097884006443927306402),(1087,3514709),(1088,869296994006646920),(1089,14295662644),(1091,8855464076159304409142),(1092,1026930674324349033),(1093,544992735221219348),(1094,63777589254200074196631684),(1095,140198672515126),(1096,1531270607113969684),(1097,1040442026653720711),(1098,8892402623948336406704),(1099,869294245496037512),(1100,9150490364358582894712),(1101,100617462005910),(1102,1085473624411127944),(1103,25503309946),(1104,8188272700),(1105,1144014920800567422),(1106,46733807763476),(1107,9187518980838741319813),(1108,46734747287572),(1109,77380661380303427321823394),(1110,175930383802416),(1111,186922681139219),(1112,1441214007528095761),(1113,9002857884217687482516),(1114,1085473625552068770),(1115,69827109330999),(1116,9408924972108614082722),(1117,9003092097790079475845),(1118,3984789487985929674774),(1119,436900846606131229),(1120,67076719509564),(1121,8855464092651978825812),(1122,1261074419808641029),(1123,1603343596663906372),(1124,1441221704109449264),(1125,9113723013288842141860),(1126,1697903792319922196),(1127,572024229395677246),(1128,170427993702438),(1129,209465488711735),(1131,23624147041),(1132,2454434025279855001543575337312278),(1133,25502408812),(1134,1531270608053510173),(1135,140754200477877),(1136,140754200461543),(1137,25502408764),(1138,140754200461495),(1140,1080989267109191734),(1141,69823350931511),(1142,1153054011731607725),(1143,1040437078246555702),(1144,549498532529684540),(1145,14905446628856175190060),(1146,131956697792621),(1147,170428664832038),(1148,140754200477925),(1149,1843363),(1150,73752924623181822558904340),(1151,1711554781082255380),(1152,1396146124611698710),(1153,9076897086833690108082),(1154,186926976639044),(1155,1396161517908705302),(1156,1031448573777313925),(1157,153935184723973),(1158,208915397189701),(1159,25501859891),(1160,229253879078941),(1161,1098981675453816996),(1162,69825498357789),(1163,8120352788),(1164,208915397484645),(1165,1711434936193818669),(1166,2398355982998929981462),(1167,1153054011731583152),(1168,1860056472475148343),(1169,175926222913565),(1170,1711467374136098853),(1171,819740899793092629),(1172,815232904535613541),(1173,14093884496544566927454),(1174,631419243840446821342454792354),(1175,73751153519569167631310949),(1176,3121509),(1177,1116993323036344440),(1178,1148555359034024119),(1179,1035947774888738918),(1180,1157565304919687264),(1181,614092010897345138692159750264),(1182,1144046262788087982),(1183,3456759802610970300657393923559915562748493828),(1185,69827109388348),(1186,9408708777335999340706),(1187,1148524020133937318),(1188,572023680109625406),(1189,103366240837765),(1190,1121500773102297238),(1191,9003042556540749947013),(1192,124807187701924),(1193,124806717800596),(1194,9445818464106471563440),(1195,1148522920622260345),(1196,25569468520),(1198,77077913371531360832331938),(1199,77078282337941328869294242),(1200,105565801275548),(1201,1031441424804364421),(1202,631422266118165427859403776105),(1203,1108000967121166407),(1204,13208364209916567396390),(1205,69823915646403678127333508),(1206,1085473624411127972),(1207,9445602261084432236694),(1208,1324087980348203017),(1209,1148524020133961878),(1210,77380661380305077797257391),(1211,116558702747783),(1212,1121500773102297223),(1213,9445881518900173586611),(1214,17047396478),(1215,69827109068848),(1216,819740898450972726),(1217,633902378211998707192077582498),(1218,1035913683047817277),(1219,109961632292925),(1220,767600205018338591858888204310),(1221,9445818439364506919072),(1222,1080990369707925609),(1223,109963377123391),(1224,58337644489923968843964578),(1225,1878060425221546020),(1226,436895898468384797),(1227,46733807747080),(1228,77380661164111952570761376),(1229,73752924623181824371146837),(1230,126033652911562739270451205),(1231,17046683732),(1233,123314603042287727034376258),(1234,64079746868077093224218708),(1235,23623114843),(1236,1720545490481430583),(1237,1531283802394566676),(1238,69825498693694),(1239,193522570109019),(1240,1531270605033340933),(1241,18791178259),(1242,9408956492908831801464),(1243,46733405380628),(1244,207266465112117),(1245,1031424932129874068),(1246,66527768879149),(1247,14094708658021262041135),(1248,62871559003799854209179781),(1249,193521630584909),(1251,170428463505458),(1252,572010485298765879),(1253,614090803299736137216784990368),(1254,1878063174000615460),(1255,292768064599416854),(1256,1085493417432424612),(1257,3113067),(1258,25501900859),(1259,25501851677),(1260,1148555359906676926),(1261,1720444884831576111),(1262,22817710147),(1263,77077913330981370322133154),(1264,13208337187766832357414),(1265,1396146124343336982),(1266,208928684646445),(1267,1878058225996832845),(1268,1121531563320287413),(1269,544992733677674546),(1270,841831266974903526344485814276),(1272,66527432982536),(1273,262468980437398880948345544710),(1274,13134568226422474448964),(1275,9445881489759759950000),(1276,66527432966152),(1277,56494340003890612084253989675800248324),(1278,1148550411634622665),(1279,1080989268317249641),(1280,1098999269653250196),(1281,10134429704),(1282,21475369019),(1283,1148544911861473446),(1284,486442092378726455),(1285,572023680109649982),(1286,104465887043734),(1287,1148550411634393254),(1288,15385052987366054699085),(1289,175926222905361),(1290,515045020285011064108153372806),(1292,1711554781082427469),(1293,186923084324932),(1294,25502916735),(1295,9408947493957323702462),(1296,1031427681043259561),(1298,9150670547930928717944),(1299,170982581739575),(1300,23623114831),(1301,1080973868241920017),(1302,8523620412),(1303,4685909895568832315421),(1304,193520556679185),(1305,77378373745326065670439072),(1306,134153036390452),(1307,869294244891959444),(1309,15054128493345349836866),(1310,25234407476),(1311,9408924972110761820336),(1312,25502253147),(1313,792313664997628419433094979632),(1314,13208945174268498190374),(1315,115457101791187840623108118),(1316,1842000837849948164),(1317,544971292731154468),(1318,186922681647133),(1319,8120967262),(1320,8120967248),(1321,14021056786419528933453),(1322,67),(1323,170428664832050),(1324,229254953082957),(1325,11437445232199360462895),(1326,98962556829748),(1327,421967749342159459622661963987299036446724),(1328,74356059200793093166407842),(1329,25503310013),(1330,815248300919816325),(1331,186923755413509),(1332,66527433597022),(1333,1711434935858372661),(1334,210015244525630),(1335,15100969012),(1336,1080989266169765993),(1337,81304430810679363213336642),(1338,111225344855152483302383633),(1339,208914457567285),(1340,66527433597008),(1341,15090697706923750776840),(1342,107598382910851810972803117),(1343,1099008066954502308),(1344,140204444647665),(1345,815243902068105350),(1346,2039976),(1347,194071923400805),(1348,1747451633954234372),(1349,25301041260),(1350,69827109421160),(1351,1035925232349929606),(1352,9445818463006959935664),(1353,1031423832416821381),(1354,13134590746619634556964),(1355,69827109437502),(1356,1071983717189468310),(1357,66526158405700),(1358,8120868931),(1360,73751596254952032952402068),(1362,1387141674270367764),(1363,1008926177124515936),(1364,66527433252884),(1365,175926222970928),(1366,153935184896022),(1367,186922681532445),(1368,153935319310365),(1369,9445881521099398504670),(1370,130857387704521),(1371,9445881516150522241214),(1372,2302073),(1373,170437120548914),(1375,170428463505461),(1376,229253879201821),(1377,170432825581621),(1378,9445818445962918887597),(1380,186922681524277),(1381,1387176309222187044),(1382,572023680713678910),(1383,8120352776),(1384,66524816048176),(1385,262470492037476332790507159556),(1386,206716307120229),(1387,130857387499686),(1388,131957301805245),(1389,169328482099229),(1390,129757741613093),(1391,175926223028277),(1393,136898996650116),(1394,1040432131183288470),(1395,75564874335441879278264467),(1396,122113314206249757130080309),(1398,36574064795469738422878230),(1399,1144046262788145329),(1400,96768366002309),(1401,1040435979809603750),(1402,1148548762367180998),(1403,69826236915806),(1404,886453928013460644046087569414),(1406,69826371133534),(1407,208915732537373),(1408,229251731570733),(1409,131957436235919),(1410,113945944521174806136946767),(1411,1108012517094113415),(1412,66527432982548),(1413,1008905279020638229),(1415,1080962874132307989),(1416,1040457421158785193),(1417,544997684298948644),(1418,869299743725289634),(1419,15089914069593136472110),(1420,1387190602537803812),(1422,544997681681326127),(1424,1315079681447600149),(1425,13134550210374361653293),(1426,23690125317),(1427,129757741752483),(1429,32038674276312695781498884),(1430,66524815990832),(1432,1387144423049437204),(1434,8449478080004202184840),(1435,1842018981268070406),(1437,77378373722800370482413725),(1438,1116978477548609557),(1439,102766369418110528903618642),(1440,1144000075715485717),(1441,1008892084881104917),(1442,139654688678014),(1443,9076883578784056729766),(1444,7121298999746992775313),(1446,262470492295739762522475110406),(1447,1062975419631042697),(1448,1720444884026376243),(1449,564564738657337360201624387716),(1450,92369446412309),(1451,108203030288100962167349295),(1452,55012803184930330922893340),(1453,77379554359464781218594973),(1454,923327541929648231),(1455,9482774998797564321942),(1456,1035927981732978822),(1457,1396207697397194774),(1458,193521630584849),(1459,5192928283823850620791439964405812),(1460,140754200338615),(1461,9445818459157528182957),(1463,17614360195764928077432756408097587204),(1464,111225344864161882050142255),(1466,1076464776828543126),(1467,1531322839822147666),(1468,486442092378890260),(1469,1035913683047981077),(1471,1035953269896061033),(1472,15089945617330784911409),(1473,124807321936022),(1474,9371981942711529709673),(1475,8486529193585601749044),(1476,1035953269560516713),(1477,1035937873579024485),(1478,1035953272043544681),(1479,8855473082259047522356),(1480,1080990367828877417),(1481,135252212474006),(1482,1387141674538803220),(1483,11807303351597028188180),(1484,554657892874587059001559883932),(1486,1148522370865455127),(1487,9408965510005369061569),(1488,1720444884026638383),(1489,8855342471824217809008),(1490,8486529200182671515712),(1491,8855473069064907989020),(1492,8855473088856117289024),(1493,8855464081656862548032),(1494,33853833920188962826453008),(1495,1697924136976261173),(1497,153937332576278),(1498,80273342496852),(1500,32039854985043497655132164),(1501,140203236540623),(1502,18790662149),(1504,102769025321361848742297620),(1507,15503794339),(1508,544992735221162006),(1509,959356338948612199),(1510,544992730993008647),(1511,9408924967160811716770),(1512,12282282131),(1513,1824004582758588422),(1514,484579704875981214395804131905206527238148),(1515,23623360609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721405,get4 s2721405 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721405 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2014015868d0aad 0x99c32f82411116 0x272c3968b8f0ab6 0x102c02b81f7022e) (w 0x105c34483ed0e5e 0xfbc1f988830e42 0xd438c83f50e62 0x199c31c840f0df2)) (q (w 0x2dac5c34117947a 0x7f42bd887d072a 0x15c361855b0a5a 0xd438c83ed0e5e) (w 0x118425d85d083fb 0x138c50c854f0c3a 0x18e45bb841509be 0x199c41588050c8a))) (q (q (w 0x1c7c0fe865f0cba 0x15c393871b0e52 0x4341f6872f0a52 0x220c39081170d12) (w 0xfcc1f580350e32 0x29741fa873107de 0x15ec5b3875a80af 0xfd4396871f0e62)) (q (w 0x103c5b2837707d6 0x28f43338639082a 0xd601a871900ae 0x15f414181e903fd) (w 0x1c7c01a81ee80af 0x154c42a86bc806b 0xae43ad853b0a92 0x7be14d858e822f)))) (q (q (q (w 0x29042a784df0dd1 0x1cbc527872283fb 0xc7c59f41ff87da 0x2bb411e872709ce) (w 0x27ec06d80eb0086 0x1c6c23b84bb097e 0x1c7c03883770be6 0x2ec37c8b650d12)) (q (w 0x10541b282ed0166 0x1ca40ff86670c72 0x197c402882b14a6 0x1c5c29886690b6e) (w 0x1c841f6872f006a 0x2922141c7231106 0x118c4e6864f1646 0x153c2ab81fd09ba))) (q (q (w 0xd9417680bb0506 0x1c6c3948a53082a 0x19a42db872103fe 0x197c40287f31056) (w 0x220c29886670c72 0x7f61f6872f0e46 0x1874075805f166d 0xbb41f780d9066e)) (q (w 0x7f4529841506ca 0x16dc41588050c72 0x14c4334865f0cce 0x1c6c39488830e42) (w 0x1cbc39180350e2e 0x140a01ac1ff07da 0x36410441fd83f2 0x13c0b441ff8fc2))))) (q (q (q (q (w 0xd653780348413 0x1ada141c34307fd 0x45401a43ed816e 0x105e153831687ff) (w 0x257220dc7c70069 0x180c0ff444f8726 0x142225dc5310cd2 0xedc11544c3883e)) (q (w 0x1fe21dbc51512a2 0x101c4da454b9082 0x1586155864c8ab7 0x23022e7c71d0069) (w 0x20ac13d88dd09be 0x27a22e8c4150c66 0xf443ca45f98a36 0x193601a85f90c93))) (q (q (w 0x27b2327c4050505 0x2f42a6467394ce 0x1fec49f87f88d13 0xbf42d885af10ea) (w 0x2ecc15582a7073e 0x3644db88a9114a 0x1e62346c0bd0406 0x99c2a646bd8da6)) (q (w 0x2f42c081f905ca 0x1b0e381850d0f12 0x192436185810a71 0x1e2a29cc64d07a2) (w 0xefc437464d879e 0x28b43cc82b90eb6 0x13b427983cf0f16 0x9ec552873711ca)))) (q (q (q (w 0x5a21dfc0b50b02 0x16d455841cb8396 0x291426a46c38bce 0x137c2aa8475084e) (w 0x68c1da83af0292 0x143425387890f1e 0x1cdc47284ef09e6 0x21fc33c827b0d86)) (q (w 0x17842f385a10c8a 0x7e410d8423077e 0x206a0d1c0b50b02 0x1cdc10183bf8d86) (w 0x16040d1878d16d2 0x18dc35e878e8347 0x15563c887630d1a 0xa4c2f0c3f50fe1))) (q (q (w 0x1f444fb82dd0f32 0x1e342aa873706e6 0x1e2405e851b11f2 0x16040fc86d50436) (w 0x1aac08783cb0f16 0x289c56141a38346 0x14e40d1870286e7 0x16c4273882e8347)) (q (w 0x139e05e8bb31152 0x68a29cc49d061d 0x17e401a41a387a2 0x155632481a38346) (w 0x14c22fcc1271631 0x231408e46379372 0x10a421d87be8d7b 0x11d441583b505f2)))))) (q (q (q (q (q (w 0x215c222865f024e 0xf243d280bd0a62 0x1b0e2aa87db0f2a 0x182a1aac3550c15) (w 0x11141da802d0852 0x14c432f882b10ae 0x8f40df8b6e8c17 0x1e5236fc2031026)) (q (w 0x36c19f46e9879a 0xe7c1ce8023069e 0x103c073841501da 0x16dc05b83af155e) (w 0x18e432f882b0cd2 0x2f0219fc5310cce 0x26cc2cb46f59452 0x18603085b7066e))) (q (q (w 0x1822cbc3c90f49 0x269c51883f300be 0x20cc5278acf0cd2 0x3643be87cf0a62) (w 0x1be61e480618f4a 0x1eca38bc33f0b2d 0x243a37cc7db0df2 0x52416d88d104ce)) (q (w 0x1f7444b8175056a 0x1c42f98805116e 0x1c44334865f03ee 0x1e5437c86990a62) (w 0x1b0c01a85550fb6 0x1ada16dc6e90f66 0x1f3c3ca810d0e2e 0x1ecc2aa87db0efa)))) (q (q (q (w 0x18237cc2db0dd2 0x214c13240618a2a 0x2c2238bc18f056a 0x2a840568b35131a) (w 0x19640ba889302ae 0x1fa403088651746 0x58406c81130512 0x1f6c3ca86990f66)) (q (w 0xd416d86e90aaa 0x1c5a0abc6f90d86 0x22dc55087dd01fe 0x83c34c811300c2) (w 0x79442a81ed03ee 0x1f6c0b0815705b2 0x1ecc36180350aaa 0x18638882db0dd2))) (q (q (w 0x1c4451089910475 0xb645cc415782c2 0x99211dc2890f8e 0x44c27a881901fe) (w 0x225c16a81f70966 0x2f445d181751102 0x3fe0b0823b041a 0x4dc3f4860d0225)) (q (w 0xa4c50587dc84cb 0x14a406f87e712e6 0x3fc0ad82650cb2 0x584313898d0476) (w 0x1d1401a81570f66 0x15543ed879500c2 0x9ec26040ff8e22 0xf243ca423b9036))))) (q (q (q (q (w 0xae42f087dc84cb 0x85406f824d0526 0xf1216cc0bd0a52 0xc8402d82490112) (w 0x58432c888d02b6 0xb5408d405b8a52 0x63a044c161162a 0x93410988550236)) (q (w 0x58443d805b0112 0x43416c8ba30a52 0x34455c8bb280b7 0x1f6a02dc7db00b6) (w 0x842d240898a62 0x2ab44d980ed01ae 0x22433488cd0b6e 0x16c35b8113011a))) (q (q (w 0x1df413287a5017a 0x1843a280ff0e22 0x16e3d985550f2a 0x16dc3ca8bb30b2d) (w 0x34440340898cd2 0x2cec2c282b90112 0x16c030874502c2 0x19a42d0823b0d6e)) (q (w 0xbb2044c5550fb6 0x2f42078a5307e6 0x201441586690b6e 0x23633386390cbe) (w 0x1f6c29880890e21 0x28cc38840898aaa 0x5842c2896f0f8e 0x189c4c640ff92e6)))) (q (q (q (w 0x14b43ed426594e2 0x187402f867285ab 0x3944f3841507e6 0x29843f483ed081e) (w 0x38406f87110cb2 0xf243d289a70a52 0x199c2db882b0c72 0x99416a86690cbe)) (q (w 0x1f6c0b081570f7e 0x1df43e787950aaa 0x3fc06880610e8a 0x155402d8089006a) (w 0x16e3d980610e8a 0x186298886d0475 0x22607080df0cb1 0x16e3ca83cd00b5))) (q (q (w 0x59a07fc4011155 0x7d4562415792b2 0xb564a580348477 0x2b7216cc0bd1199) (w 0x92216dc47505f2 0xd2190c04f009a 0x2d6c38143ed93be 0xf3436a805b0b06)) (q (w 0x27dc21887988983 0x1b5422d8a610f1a 0x2fc01a44318a52 0x1aac38181f90862) (w 0x1e2402d85830982 0x2f5a218c3cd078e 0x14b422dc6670c72 0x13d622d85308983))))))) (q (q (q (q (q (q (w 0x89a2c2c5111401 0x235c08b4597833e 0x2f5c3cc41178af6 0x199c4028639022e) (w 0x1b5438185310cbe 0x45e218878b00b6 0xd441c1860f0905 0x120e19783c48707)) (q (w 0xaa615482b110bd 0x1b74158ca610e0d 0x18360fc8a648bc3 0x19b42f0894b0e0e) (w 0x834259805501be 0x28433645e18dba 0x4c408d80690456 0x1c1c14381f5112e))) (q (q (w 0x28601a85290bc2 0x13c44a483eb0905 0x189c3728897109a 0x984149820d0caa) (w 0x14a438386dd0fce 0x10c402d84f50142 0x2a3a050c035022e 0x46e16e88691172)) (q (w 0x24e434089470562 0x1b743db85230572 0xe5426c41f5841a 0xa242bd81150226) (w 0x1f1c0e78281116a 0x1f1c0aa87150242 0x14a425941158242 0xa1c08a89470dee)))) (q (q (q (w 0x14a41254115841a 0x1b9c38a4281841a 0x252c15987148563 0x226c37b82811146) (w 0x1b6c4b3840e8503 0x189c37287cd09e2 0x2c540a48715041a 0x9843e18247048a)) (q (w 0x18e432e86450dee 0x91e158852d0cce 0x228c4a5860d0e29 0xa0429482470fce) (w 0x10c408b811503ea 0x1cac08d41f580b6 0xae42bd8681128e 0x28408a81f50a46))) (q (q (w 0x83408b843100b6 0xc6c1e240a1806a 0x45e0f582dc822b 0x107c588859912d5) (w 0x7ae1e887368237 0x5a0fac2690fed 0x2c422042478752 0x138453542618442)) (q (w 0x13bc27984a68503 0x14141e188368563 0x2d7c2b1824b0567 0xc6e472815d0a32) (w 0x146412582b30491 0xb5c2c342b382ba 0x14641e7808915e2 0x2b94472815d02c2))))) (q (q (q (q (w 0x74c49e88370a0a 0x74e158831b0566 0x74c43c83c31531 0x56450341d382ba) (w 0xb5e2bb88e08567 0x175a0e9c1d303d5 0xa04110431b84ea 0x15e08780568503)) (q (w 0x2a121d4c7b1045d 0xea45aa41d383a6 0xf443c543a9815a 0x1862220c3cf0787) (w 0x237c01a448381be 0x7ac15888e489e3 0x68e25c81a28563 0x68c2b1c67b0df9))) (q (q (w 0x7ac13180350e0a 0x23840e9850d0562 0x14361e8874e8563 0x16660e982b10b02) (w 0x9dc1178a830d41 0x8341868a2d04ce 0x16040f588630a1e 0x11042cc81d30562)) (q (w 0xc3417b84a68bc3 0x5745e8820d114e 0x5b401a44a783d6 0x5b62cc8441094e) (w 0xf2c38245998bc2 0x26920b6c16d0b32 0x1c522ccc6ad018e 0x1d8433d8035094e)))) (q (q (q (w 0xac42c0857302da 0x5b44cf44a783a6 0x129c0e982b10ae6 0x74e1e8879882db) (w 0x11dc3f988050b45 0xd40658a368563 0xc2c56c83b6894f 0x143c20f84390356)) (q (w 0xede14a89ce8357 0x46a2c0c29d02d9 0x46e29b841f1176 0x14de369823f03a5) (w 0x168e1fa82af119d 0x178642889451001 0x11dc40289251399 0x183e13382408c1b))) (q (q (w 0x203a30cc32708a9 0x3aa313c0170026 0x28ac34c468181b2 0xbdc0af86188d33) (w 0x6ac08d4145828a 0x146401a88df0272 0x110429b86488237 0x1dda0d5c5550a1a)) (q (w 0x168c0b64497892e 0x271a28cc4410a7a 0x1884314898f0ff6 0x51425888b3015a) (w 0x23d411b87e910ca 0x1d3c0d584b90236 0x143c28c81d305ae 0xf2c3c4816d006a)))))) (q (q (q (q (q (w 0x180c2e441458882 0xacc2c98679077a 0x1ec414685570962 0x1d3c47a814504ce) (w 0x6ac25c811b02c2 0x143c28c81d305ae 0xbb20a2c3d1006a 0xdf41bc85b7107e)) (q (w 0x155c30386790cea 0x23d43c48987016e 0xf443c8874f0d56 0x14640e982d7028a) (w 0x12e401a850f0236 0x2a141e584410356 0x5161e887888237 0x85c12341ab8796))) (q (q (w 0x179c2da8234848f 0x2d40b682031036 0x94420a42b38236 0x46c33d850c84a3) (w 0x80c52b42d7903e 0x17ec3fd816d0236 0xb5c2c0811b15be 0x46c1b981d285af)) (q (w 0x15dc4cc41d382da 0x3644238250877b 0x153413383bd021a 0x1aac3818555017a) (w 0xf2c0b6811b0f12 0x110c0e982c907a2 0x46e22082b305ae 0x12a0b6c0d11025)))) (q (q (q (w 0x2464329866f06fa 0x1074248847708ba 0x12e29e83d50a7a 0xd20e9c29503dd) (w 0x178401a41ef8512 0x4fc143822c8567 0x14f41fa8828827f 0x205c26342c98922)) (q (w 0x137c414404b8096 0x2a14298871285af 0x16dc5aa8234877b 0x1c4c29880f90cd2) (w 0xf243814235950a 0x8d4263c7050883 0x18740528616846b 0x10544d389b307e6))) (q (q (w 0x3ac5298bbd081e 0x20ac33485b701b2 0x199c31c865f100a 0x1bfc26380a58a62) (w 0x131e54287130e1a 0x68402184e111a1 0x26cc4d38b650b4a 0x197c40285f3011a)) (q (w 0x2ef407586670c72 0x36429886690b6e 0x1c14207841506ca 0x1c3437f87030792) (w 0x199c31c84c7058e 0x8d454287130a62 0x1c3404683bc8343 0xd411aca850e26))))) (q (q (q (q (w 0xef61e4870512e6 0xef61de80e10905 0x49c38482651625 0x2a0c11584b90286) (w 0x1c4c01a80a10512 0xef40038235150a 0x1c0c37d83c90e0a 0x2c2425f8250846b)) (q (w 0x1c140508b55088a 0xd450680d10882 0xae4542871300c2 0x8d637d82350d42) (w 0x8d201bc0370069 0x1c0a0d0c7150342 0x68411ac707079a 0x5340a789f28343))) (q (q (w 0x2a1427a8712829b 0xa261e687070342 0x1c1a1dec4290769 0xec42f14429879a) (w 0x19a42d084e509c6 0xec605e865f1056 0x12ea241ca850e25 0x32c01a44bb853a)) (q (w 0x12fe2408a7c8197 0xd2263c92f0069 0x11ec3034519929a 0x84401a447b86fa) (w 0x29ac0c98aca8423 0x64e13889bd05a2 0x14de315867911fd 0x180c165810301cd)))) (q (q (q (w 0x9dc2dc80fb0b6e 0x14dc2dc80fc8207 0xa3614680348b03 0xd2098c1310069) (w 0x8c401a422d845a 0x4f609e80348463 0xd22c9c7e70069 0xa1c01a422f845e)) (q (w 0x8ce1198034850f 0xd2115c22b0069 0x31c01a456f8ade 0x30e0618034818f) (w 0xd2062c0c50069 0x143c01a40cd819a 0x145628a80348a1f 0xd2289c5130069))) (q (q (w 0x83401a4137826e 0x83e1078034841b 0xd2142c2850069 0x86c0a341398272) (w 0x16d64898034828f 0xd22f0c7f50069 0x86c05445e78f62 0x98e13180348153)) (q (w 0xd2303c98b0069 0x113401a461992e6 0x6a60d48034889b 0xd2315c93b0069) (w 0x254c01a465392a2 0xa4610d82908d43 0xd2361ca0d0069 0x6401a46d38e02)))))))) (q (q (q (q (q (q (q (w 0x1b964bc80348033 0xd2373ca930069 0x26ec01a43b98772 0x11e623c80348dd3) (w 0xd2360c6c10069 0x24a401a432b8656 0x1bee10d8b0a8df3 0x1a8a380ca610069)) (q (w 0x86c58746a38436 0x1c6651080348437 0xd234fc69f0069 0x2d6401a471b9196) (w 0x1c7e43280348e3b 0xd21c2c3850069 0x142401a44a18942 0x133626680348a13))) (q (q (w 0xd20a1c1430069 0x28c01a472192c6 0x1c8e44d80348147 0xd2392c7870069) (w 0x99401a472793d2 0x16662cc803484cb 0xd21d4c3a90069 0x183401a44c38986)) (q (w 0xd609f80348c1b 0x4ae17e88910255 0x8e01180210679 0x1e7a09fc0d9122d) (w 0x210a394c7a70236 0xfdc154472d883e 0x2f409f42a987f2 0x3044ce8226827f)))) (q (q (q (w 0x1cbe33485a10cbe 0x168441580231215 0x1cc6334865f0b6e 0x1b5a3c3c0b7122d) (w 0xf9c31346d788c6 0xf8414143e587ca 0x138c22340f781ee 0x95c4ed85c28507)) (q (w 0x55c58284c51482 0x19942ce865f100a 0x16cc32e88151042 0xac212bc53d0a5e) (w 0x290442f83e185f6 0x8ca1f3c477100a 0x23da223c20f050a 0x1a8421e44c5909e))) (q (q (w 0xc6e135831a8b87 0xece4fa89310765 0xa0643a88050501 0x1d72328c53d0ca1) (w 0xb4595466580b6 0x20144c982b113ae 0x10142b347b188ee 0x12ea3e3c5210a8e)) (q (w 0x1d3a3eec7670f42 0x26ac30547e7879a 0x45a305c82b088a 0x74c54441178af6) (w 0x1fa6107892c83a7 0x154611084e10aa1 0x287a3fac83111b5 0x31411844f789ee))))) (q (q (q (q (w 0x200656c822a8fef 0x2ada361c0890d85 0x9cc47148078af2 0x15161fa8544901f) (w 0x120a409c4f50e29 0x1a5a11ac235149e 0xea41d742a38546 0x197c283839b1056)) (q (w 0x28c0b28531078a 0x73c14485630a26 0x1afc2258259063e 0x149420f823507d6) (w 0x1104382811b0e26 0xbe4093833c82cb 0xcf605e84370872 0xe6e24782af152d))) (q (q (w 0xed20b2c1650e05 0x294438943a9887e 0x10de1e6870707a2 0x112221fc1791485) (w 0x17c021861d08c2 0xeb456784e3008a 0x2ec59b860901a6 0x16dc19b861705da)) (q (w 0x191432f882b0cd2 0x2864224c5310cba 0x1bfc38683ef086e 0xf3438382350846) (w 0x14c432f88051056 0xf4438984410e0a 0x1c1a0b2c1650e16 0x59411a83cd07e6)))) (q (q (q (w 0x8d61f7818c82cb 0x14da0b2c1650e05 0x37c1e244378206 0x632225c529074e) (w 0x1822271c3ef07e6 0xeb41d7834f0176 0xed41a782ec875b 0x1a5e48282328ac7)) (q (w 0x1afe29789110cbd 0x273424f8a770b89 0x18e440284770c7e 0x29c429a865f0cce) (w 0x269c30e45c58e26 0x2844322863906c6 0x29e432f865d0cce 0x1bfc3868b7f0a6a))) (q (q (w 0x1c2c20e84410e0a 0x138a1b1c1650e12 0x1c2c1b18b7f1462 0x20cc20783eb039a) (w 0x13d438a84b902ca 0xa2437e8a850e26 0x736214870d0dfe 0x1712144c0ad0465)) (q (w 0x1bf41e68707150a 0x1bfc38685590342 0x110438281650e12 0x120c40981cd0e22) (w 0x30409541658852 0x4ae0b287028183 0x59605d8bd30991 0x4aa0d0c2c505b9)))))) (q (q (q (q (q (w 0x46c49b41cd83ca 0x1ba409541e58da2 0x4d609a812a858b 0x4aa1b1c7190255) (w 0x85c573415d82ba 0x35406d858a842f 0x119402181528853 0x16f42e384291202)) (q (w 0x52446841538336 0x16dc2d081528337 0x10a629886690be6 0x2a6c29884df1515) (w 0x20ac40287ee8883 0x10a6101842888cb 0xfea16bc2d71059 0x197c40286690c06))) (q (q (w 0x2b4a1fdc6670c72 0x4dc0954483829e 0x5de0bb812a826f 0x4aa098c1310255) (w 0x4e4095415f82be 0x13bc282822e8273 0x3d607a87168993 0x1e3a271c8470d31)) (q (w 0x5bc095404b8096 0x5660ac812a82df 0x162e2768501045d 0x17163ce86f90f49) (w 0x1d1a2e3c1310569 0x4aa2d1c53d0b46 0x1c04095469990aa 0x5ce0b9812a8dd3)))) (q (q (q (w 0x2e7a37ec89d0255 0x1bfe2038bbb09fa 0x1dd40fe835b154e 0x15ec3e386dd1172) (w 0x2b5a0fec12b094a 0xdac187435b8952 0x2de05b888a8953 0x1b7610686ed0255)) (q (w 0x4aa376c7250255 0x1b3c161415b82b6 0x104a367c1850e56 0x9c458b885f1346) (w 0x1c0e27a879a8e03 0x13c22b7c56f0871 0x134c25b85170cf6 0x1b2c08d8659030a))) (q (q (w 0x61617880e30aaa 0x6142b9823f0c75 0xbc407185550d96 0xe2c31684330cda) (w 0xd7419c86590626 0x5943394185862a 0x16dc20e83670bde 0x191432f882b0cd2)) (q (w 0x14b433386390cba 0x2f41da4165833e 0x10bc4fa81650717 0x14b432f882b0fe6) (w 0x18545e3866b1712 0xc4c17882f905ce 0x19b40c287830c36 0x2e220b2c62d0866))))) (q (q (q (q (w 0x5920c2c6d5178e 0x25b431741658306 0x197c402816702fe 0xec090812b0a62) (w 0xbc459384750cb2 0xa7c478416782ca 0x133c0b841838a7a 0x5fc0c186c716d2)) (q (w 0x1bcc09581d10d96 0x484593847502ce 0x196401d816505e2 0x2b405e823082cf) (w 0xbc4091850b11fa 0xec0b2862d0a7a 0x2f4289417f85ee 0x11d44158439076a))) (q (q (w 0x1e0c29887f50cbe 0xbe40b3862d02fe 0x59e17b803b02ca 0xed423a80bd0add) (w 0x14c432f882b08ca 0xbe45e58b5d0c5a 0x108c09282f70076 0x496178816702ca)) (q (w 0x19640b384590ded 0x59417881250de6 0xf2c1e88310824b 0x594178850b09fe) (w 0xed4133828882cf 0x20ac1c5882b0482 0x48e091852d0cbe 0x144c32f882b0715)))) (q (q (q (w 0xbe431681230a5a 0x59c3c181250076 0x59418382f102ca 0x642cc403b85e2) (w 0x49627d82428247 0xd20b2c5210c9d 0xaec08b40358a26 0x59e08681e8822f)) (q (w 0xdb20bfc20d0965 0x15e407f41839726 0x746233851c81ff 0x1b3a0f4c5130b85) (w 0x46c41c42438316 0xaee23488268513 0xbfa0c3c18b030d 0x126424b418b85d2))) (q (q (w 0xa06139828085d3 0x622178c45f0945 0x2ec01141898a3e 0xbfe20e85ee8047) (w 0x83411b888f0ed1 0x7b60f6812a860f 0x4aa0f8c1f10255 0x7dc09541338266)) (q (w 0x7e60fc812a83ef 0x4aa0fdc1fb0255 0x1c409541e783ce 0x1ae035812a80e3) (w 0x4aa032c0650255 0x554095406980d2 0x4ee09d812a82ab 0x4aa037c06f0255))))))) (q (q (q (q (q (q (w 0x5d4095417182e2 0x22b446c86c88257 0xb2a0bac29f01b2 0x10f2189c84b11b2) (w 0x18b21b6c5130272 0xf141e580d109ce 0xe2e28d82f505e6 0xdb2217c13513a1)) (q (w 0x18b45538531011a 0x185430f83c9079a 0xd1c19d803b05ee 0x116420444678682) (w 0xd1c1e7836d0716 0x142c21e81270682 0xec32c878305ee 0x10260ae84568717))) (q (q (w 0xf121c5c4670715 0xbd617982f51406 0x26bc4158b4d0ce5 0x18ec32d865f01b6) (w 0x14842948531159e 0x20cc20783eb05ea 0x1a1c316837b06fe 0xccc02e80710792)) (q (w 0xb9c30a8a5106ee 0xf34553838b0c36 0x187c19d8341068e 0x10f217ac03b05e6) (w 0x13845d7433b8a22 0xbd21a0c6c50a62 0x92a1a3c783023e 0x1022233c52312f6)))) (q (q (q (w 0x11d422244098a4e 0x10f42858783017a 0xe2c08f843b05ee 0x61417a44978076) (w 0x128e24b8533030b 0x129437782f308a1 0xbce31d82f70cb2 0x20ac05e83bd05b1)) (q (w 0x10cc33643bd8cbe 0x128c1de844488a3 0x125e24b861b017a 0x38c33d85550c5d) (w 0x18b224bc4970f06 0x5c2251c4970796 0x1e0c17a811f0242 0x12ce32c81f90946))) (q (q (w 0x18ba25bc1550fa1 0x198440744b38966 0xd9c1fd44d38a62 0x14fc179866b083a) (w 0x199c40286450c72 0x61429a865f0cba 0x14841a3833b0c36 0x12cc13984d30c76)) (q (w 0x18b417b803b05ce 0x11442518783092e 0x7762f281dc8077 0x1e0a17bc51f05e5) (w 0x276c5d6433b95c6 0x201429f83fa868f 0x10541b283fb8cbe 0xbd2228c6670c72))))) (q (q (q (q (w 0xec07180a10486 0x222a071c5290676 0x772121c0ad04ce 0x2cc0eec2ff0f7a) (w 0x19ac0fc862f0dea 0x2f1c08f812102e2 0x614533861f05ea 0x196430a82e70c36)) (q (w 0x19a42db8603176a 0x191432f88051056 0x14c433386390cba 0x47e19d84330cda) (w 0x1a7c1338451149d 0x47c289838b146a 0x38c32d8531067e 0xb9c219866d176a))) (q (q (w 0x38e19d803b0c2a 0x88a08fc2f70c75 0x3a605c80e90042 0xc60188bd101c5) (w 0x1bc4ab813302e5 0x2bcc0998b148243 0x9dc21b418582e6 0x1652173c6b9167a)) (q (w 0x198a17bcbd3115e 0x27221c5c6b9167a 0xdfc03144a387ea 0x2cdc00283370b4e) (w 0x63a002c0bb0086 0x104a021c1f103ce 0xc2401e41e786f2 0x5744a3403d8276)))) (q (q (q (w 0x1214185843a8613 0x884014812e8617 0x5ec13682050692 0x4ec0b8417b8b7e) (w 0x56c0708248840b 0xb8e15c82e281c3 0xf9a055c0f30155 0x3ce23b880508de)) (q (w 0xc8e191815f08a9 0x5da1a4c3910135 0x4ec484441383f6 0xae43614455883e) (w 0x20545a889c688df 0xabc334865d0be6 0x84c0c244b38a5e 0x7b40e68147031e))) (q (q (w 0x51e0ae812b02e6 0x6160bb8b6102e5 0x84c1248155031d 0x5da109c7690fb2) (w 0x57409544d383e2 0xb4015885889cf 0x13ee1368b9489e3 0x168432289e1043d)) (q (w 0x87e29986690cba 0x4c419d87d90dc9 0x71c0b844ff826e 0x1ac209450b8496) (w 0x20f416083688827 0x107424e855d103a 0x4a421642c18a7a 0xf243c541298902)))))) (q (q (q (q (q (w 0xb7228ec79b06d3 0xe92299c2b903f2 0x2f4554432d865a 0x1342438b528abb) (w 0x4c20283a5179e 0x132c007800710d6 0x3e15c80e0800f 0x5c2191c4a50645)) (q (w 0x55423344cb8262 0x171c1154467895a 0xa4408b456f85ba 0x15ce0ac8b468523) (w 0x166624381f109b5 0xbc22d3c1390875 0xbc636d881d091a 0x129451f88ed12bd))) (q (q (w 0x1ce0178072891b 0xb72088c1110565 0x12c40c7841b03da 0xace2b5856d0a92) (w 0x38a2b4c10f0ad1 0x3600b8013001a 0x7e4281891f0712 0xea009c4a507fa)) (q (w 0x5e00a800b0022 0x6b4003816902e1 0x113c2008bcf0476 0x12b408c8a91002e) (w 0x1e1c981f909b2 0x6b60d381ad02ed 0x1d4211dc1370461 0x2e0419b43899792)))) (q (q (q (w 0xf6629583d8889f 0x7fa2dfc36710bd 0x29a20ffca55053a 0x170e29a827308a2) (w 0x7a411582f90c1d 0x2b242e145ef8272 0x170e29a865f1056 0x2cc05d81dd06a9)) (q (w 0x1c3a307ca1b1482 0x7640dc82390706 0x192c2eb829b059e 0x294c4f2841506ca) (w 0x19a42f98603149e 0x2a7433386391056 0x197c40289d313aa 0x114420741b98a62))) (q (q (w 0x199c31c8767014e 0x76625f8ad0814f 0xed2023c4dd008d 0x2f416c844505b6) (w 0x17ba167c65f1056 0x1cca16dc3630486 0x126c36f4383814a 0xb2c14a88f303a6)) (q (w 0x74e52582730326 0x90e162824306c5 0x7fa24dc67b0e9d 0xb1225fc6690c06) (w 0x17d226ec6dd099a 0xa5c4d983c10bd2 0xb4447a878d03be 0x1e443b184dd0eda))))) (q (q (q (q (w 0x16dc301865f0f2a 0x14b432e86450cd2 0x1cda1e0c0b70d56 0x180c1e085e98fc2) (w 0x126c5c8852d0cd2 0x8aa1e0c78f0e9e 0x133447a878d0de2 0x1cdc36e8363130e)) (q (w 0x180c0ff878f04ce 0x1e441e0852d0cd2 0x1e245c8849b0e9e 0xa041de83548783) (w 0x2f4236865f0e5e 0x3fc0c889650a6a 0xf0425c854b0e6e 0x152e139801707b2))) (q (q (w 0x3424480830369 0x260c2b581310a8e 0x14842008579100e 0x10ca041c293051a) (w 0xa36115813d0186 0x2dc3b680830d55 0x261a041c1f10daa 0x4c40418267051a)) (q (w 0x1b5439b80ff0dba 0x20e2a583c107b2 0x259436a80ff0e6d 0x20e1e083d90106) (w 0x19a4301879103fd 0x7fa041c0830a62 0x20c3c4428d8f8a 0xad416f40838e9e)))) (q (q (q (w 0x7b407a42df83da 0x5541158177099a 0x251c06f813705aa 0x834374861908de) (w 0x3d600781610a42 0xae429984670fa1 0x10ce3e280a48783 0x43c0f782df05c9)) (q (w 0x59407a42df8afa 0xb842a4869881eb 0xa4c55f42e18ad6 0x2fc35542e185c2) (w 0x43c170405780ae 0x80c3fc843504ce 0x15e2be80570e6e 0xeec087caa90e6d))) (q (q (w 0x168402b82df01ea 0x2e4429686690be6 0x1004041857d0a42 0x5ba02bc3d911f6) (w 0x15bc4bb81cb00e6 0xa1c098811105ba 0x7e42be83ed05be 0x17cc55d40f58106)) (q (w 0x80c35586690ad2 0x10c439b86bf0a5a 0x2f3c0be896501ea 0x23ec02b84b903f2) (w 0x20c1ec857d0802 0x2c0430540578f12 0x20e298865f0406 0xa5c380844f05a1))))))))) (q (q (q (q (q (q (q (q (w 0x79c2ef8ae90542 0x2b2433486031386 0x18e44d3865f1056 0x284c2ea40f58cce) (w 0x35c01185950b4a 0x2ecc4d989f9172e 0x180c07a821b03ea 0x2b2433485a10b6e)) (q (w 0x11ac29a865f1056 0x185c01180d281eb 0x269c0f389c313f2 0x18e433485a10712) (w 0x197c4158ac90cce 0x1d74088c0bd0a6a 0x169207ac46b01ea 0x8c02086130ef6))) (q (q (w 0x27e448b8b971366 0x19a42d085b70c06 0x14d432f882b1592 0x3d43a987b30df6) (w 0x284c2e9404188d6 0x26cc06b80d30b4a 0xef43aa40f58046 0x170c05e8445059e)) (q (w 0x67c1aa41cb8a6a 0x1cbc2368227077a 0x1d4c37d82730502 0x168402084b90396) (w 0x10629a86690cbe 0x2e5c0fa8ac901e9 0x180c2db882b017a 0x12448b86690cbe)))) (q (q (q (w 0x11ac42080bd0a62 0x67e167853081eb 0x10602080f5174a 0x2c2207ac4b90105) (w 0x19a42db8a550d7a 0xf3402041cb8a62 0xf3402b404180ae 0x8406b806283eb)) (q (w 0x16844fc8227122e 0x87a031c52f0cd2 0x27c40978971008a 0x2e42ca80d30bea) (w 0x17042e580630162 0xa5c35a85d50b52 0x197432286690b6e 0x22c4022c1bb0a5e))) (q (q (w 0x2b7c596819300c7 0x180c3b387a104e6 0x197c40286690b42 0x1e7c3d284610a5e) (w 0xc5a06bc0410ea2 0x1aa43a6829503be 0x2c7410185f30eda 0x14bc33485b7118a)) (q (w 0x2c40e5421b88c2 0x9c41348a5f0ba6 0x80c58e88c50436 0x19a42f985b701ae) (w 0x1e843d284610a5e 0x1043cf87510ece 0x72e139875081af 0x245c2e9802101a5))))) (q (q (q (q (w 0x16844fc84fb044e 0x1792010c52f0cd2 0x114309821b979a 0x8405880b90d6a) (w 0x2b7c59681930376 0x19a42d0860304e6 0x1d9c297865f100a 0x2c40e940218f42)) (q (w 0x80c46281cb0e6a 0x168440286450042 0x197430185f30b6e 0x1e8429786690cbe) (w 0xa02010c7510ece 0xd020e5c4fb03a2 0x1ad40e885c1025e 0x20142d08193140a))) (q (q (w 0x14c433486030cbe 0x78c51881cb0172 0xb2c0dd817b0bb6 0x64c333863915a2) (w 0x180c32f88050b42 0x4be13985310cd2 0x117c25c879b0f42 0x1e7c3a880d70042)) (q (w 0x8602b83cd0082 0x2be2020c0a70ea1 0x35e20e82ff0632 0xf4119821105e9) (w 0x27ec09c8513007e 0x2cc05d81dd0e7a 0x158c1338071015a 0x2d941b284510d16)))) (q (q (q (w 0x1cec20a840f1386 0x12e40b0846b14aa 0x20ac33485b70c06 0x1974322865f100a) (w 0xf629686670c72 0x4c411580ad05d9 0x11441b2876504ce 0x270c207841507d6)) (q (w 0x16dc25c816113ba 0x18e432f882b0cd2 0x1eaa01fc20d0cce 0x12e426e84cd0df2) (w 0x9dc05b417b8dba 0x5ec0e8c6af0397 0x14ac2c4803d007e 0x12e4235802100ae))) (q (q (w 0x162401f403d8a5a 0x14b401e87ad0e7e 0x12e423580210a56 0xfe01f8534807b) (w 0x103c1b28a190469 0x1ecc3be817b94f2 0x197c402882b08d6 0x74e29686670c72)) (q (w 0x27942b1860f0319 0x29e420783651432 0x180c2358a550e76 0x201441586690b6e) (w 0x18e432e86450cbe 0x5ea0c6c52d0cce 0x197c402882b13ba 0x5ee29686670c72)))))) (q (q (q (q (q (w 0x134a0eec0bb03b9 0x344183821f8262 0x7744fc891700ba 0x1dac12187ab1366) (w 0x840e9818d02f6 0x16dc301803d08d6 0x191432f88050cd2 0x9720bdc52d0cba)) (q (w 0x18e40bd87ad0ee6 0x199c301882b100a 0x11ac29686690cbe 0x181406b403d807a) (w 0xfcc2ef86170b9a 0x105420787551432 0x191431c89a705b6 0x199c2db882b100a))) (q (q (w 0x14b4334865f0cba 0x1d2c3ab87530e66 0xf6010846b007a 0x190c0168b5717a9) (w 0x191432f87f3083a 0x7fa06bc52d0cba 0x274c25f417b8f5e 0x14b40c6c65f100a)) (q (w 0xbec21541d3807a 0x89e4d3844883bb 0x1d640f389c3082a 0x150406b42358eae) (w 0x273423b89190aae 0x197c4028a55046a 0x1d6429686670c72 0x1d4c05287530eae)))) (q (q (q (w 0xf452a81d30eb2 0x2b4222403d8042 0x74e306847701af 0x10e417c85050d2d) (w 0x11d411ac5130876 0xf60fa803c8487 0xd8c28581550bcd 0x122a12ec20d0272)) (q (w 0x10e41818331035a 0x9a6289813906da 0x14c433486030519 0x26345d484dd0fc6) (w 0x10da138c4610972 0x2e9c140cb7b130a 0x12e42308ba904e2 0x89a138c03d0042))) (q (q (w 0x294c20a840f06ca 0x199c41588050c72 0x117c29882278cbe 0x2954235873b0e7e) (w 0x180c0dc817a851b 0x21320bdc5310cd2 0x5ec211845f0866 0x89a0dcca55051a)) (q (w 0x89e22f8531153a 0x180c52c826b087d 0xd94334865f08a2 0x29444d3840f0a62) (w 0x89c3b987b91066 0x6e412e846b109a 0x8401e82710a42 0x2c00880e28373))))) (q (q (q (q (w 0xcfc359400b802a 0x108c22f884d0f8a 0x4652a828d02f6 0x3b40eb805d02ed) (w 0xb1413380ad15a2 0x19a42db813906c6 0x89c42640158a62 0xa043594015802a)) (q (w 0x6e4008846b002a 0x84005803d04e2 0x1d643a583828023 0x20ac40288fe802b) (w 0x187404880ea82f7 0x10541f9810506a6 0x3c40bd8633081e 0x14dc2db85b901f6))) (q (q (w 0x1a9c13380ad0b02 0x5412e8363058a 0x1d2c3ac8753174a 0xf401082710022) (w 0x15c1e685210016 0x5625d87388023 0x443b387a10ea2 0x48c37c879c807b)) (q (w 0x3e401e86dd09ba 0xf600887a50042 0x4163a880a70a69 0x1e94230879b007a) (w 0x15c1e680110f3e 0xc6c30882f0807b 0x180c3d081fe8373 0x14d2113c5350cd2)))) (q (q (q (w 0x9d40dc427187f6 0x1ef417f836704e2 0x9743ce8a05083a 0x191431c82270e72) (w 0x197433386030b6e 0x1d442ac85350cd2 0x14843cf87670f42 0x8436c803d0972)) (q (w 0xf600881050022 0x1e843a8825d0029 0x8436c85210ece 0x1e7c01e845f0f3a) (w 0x29c29840158022 0x443a8879b002a 0x5ba008c057079a 0x189a00ac245038e))) (q (q (w 0x5842a38853010e 0x1184167852c8043 0x10a201ec01100b6 0x1cfc29880bd0e62) (w 0xf62118a55007a 0x2ecc0f389a71771 0x199c31c86690b6e 0xec406081dd010f)) (q (w 0x29543a0873b0e7a 0x1fcc41586690b42 0x1572053c5350cbe 0x87422240c1931a) (w 0x30405341b9939a 0x4402d803d131a 0x2d2201ec057079a 0x8c04340a783ee))))))) (q (q (q (q (q (q (w 0x2f423589c313f2 0x199c31c86690b42 0x14d432f882b1592 0x13cc19e402380b6) (w 0x84c1268b83035a 0x2c244fc80d100ba 0x20ac33485a10a46 0x4aa043c52d0cbe)) (q (w 0x7dc03880a7096e 0x8c37d80868183 0x4401e82b902c2 0x21e1c08a508047) (w 0xae40b080c10d2a 0x2e9a0eec05b08c2 0x11843d681dd017e 0x15c008805b0046))) (q (q (w 0x29c3494023807a 0x11145b28267077a 0x18e405e82b90d12 0x2fe4c685350cce) (w 0x1bec3d584770889 0x246435840bf817e 0x20141d784df1222 0x263429a865f1056)) (q (w 0x16c01180bf0d46 0x15c1e6803d0022 0x7bc32982688047 0x1c40bb403d8272) (w 0x1a120eec1f7017f 0x274c5b2868b067e 0x197c33388050c72 0x99c121421d94aa)))) (q (q (q (w 0x1abc5a180b7088a 0x4e401e81dd043a 0x44011805700b6 0x876296865f1056) (w 0x153c30684df10cd 0x201441588e90e7a 0x4c415a80a6844f 0x2b4306822b0d26)) (q (w 0x7bc5b282271552 0x14b433386390cbe 0xcfc0e986b08487 0x16c121822713a6) (w 0x201452a80110046 0x8aa0e9c52d0cbe 0x1ec2121c1ef01ae 0x49c12186af08fa))) (q (q (w 0x107423b8b57085a 0x1ebc3d6873b0f56 0x2014322821d03a6 0x14b432f865d0fe6) (w 0x74e008802300b6 0x1f1419f803d174d 0x11844c687e30f5a 0x15c02d8a5503a6)) (q (w 0x276201ec0110046 0x74e1f58645148a 0x270c3048ac10cbd 0x1ac40f389a70a5a) (w 0x201425a83ae843b 0x14b432f82439056 0x2b42358635043a 0x1ec424a8968843b))))) (q (q (q (q (w 0x14b4310865f0c8a 0x1abc23b80b704fa 0x31c10e87ad0f56 0x524132822b015a) (w 0x92c1b1801b026e 0x834374846f08d6 0x16c0b0803d0572 0xf3429080110046)) (q (w 0x79c241402380ae 0x2aa439c403d91a2 0x16c011879f08c2 0x11c130421d8022) (w 0x19a42d085f31142 0x197c580865d0c8a 0x1b7a023c2030a5e 0x2c4023826d01b2))) (q (q (w 0x1e84580821d0172 0x197c10184230ece 0x1ce429786690be6 0x16c011879f08c2) (w 0x2e7448b40478022 0x34c10d40b98442 0x1a42069c1e70c2e 0x58415c80c1010e)) (q (w 0x15c008805b0046 0x1ab2043c0230f36 0x11c04380c180c2 0x2aa2023c1f50046) (w 0x19a42f989eb082e 0x2942043c2030a5a 0xb40f3818b06fa 0x11dc3218a951482)))) (q (q (q (w 0x20143f9841d0f42 0x14b433386390cbe 0x1e6c3cf805b08c2 0x8c023879d0022) (w 0x1e72023c057079a 0x16c093813902d6 0x4402380230f3e 0x2d940ee8690808f)) (q (w 0x18e432f87f3008e 0x11843cd85350cce 0x4402d80230f3e 0x8e02b83cd00ae) (w 0x4d42438b4f02ed 0x1f540068405179e 0x11e2bd81f90232 0x1664149816d0659))) (q (q (w 0x10142a38bcf0ad6 0x7e408c87d5001a 0x5ae29080170af6 0x2f416786f50e79) (w 0x197c41586690b6e 0x1d0429886670c72 0x1a40b4416d8e76 0x7e408b817702e2)) (q (w 0x5b405e80f482d3 0x6cc26d40f58046 0x44c1ca80710136 0x7e408c80470116) (w 0x21b405c40478af6 0x14cc13380bd0a62 0x8c2bd80f50572 0x10c400340b98022)))))) (q (q (q (q (q (w 0x15ec25c80570172 0x297a003c0110046 0xa9c22f841d0252 0x2afc11e879d037e) (w 0x1fcc00f80b102d6 0x197c56789170be6 0x15c29880d90cd2 0x1d9c3d080110046)) (q (w 0x1c39c82030f3e 0x119c3e880c0803f 0x1c00f82b90a66 0x44011857b002e) (w 0xb742e38168800f 0x12e4050857b03f2 0x25541ca8112802f 0xffc20d84ad09b2))) (q (q (w 0x5c00fc1ef0af6 0x44011800703f2 0x1cca003c00b00ae 0x2eac0884011827e) (w 0x1d4c008815d04b2 0x126c33d87590eba 0x4624d83cd000e 0x19ec47780bd0105)) (q (w 0x129425c849b15ae 0x32008c0070022 0x13f42468bbb071e 0xff42bc84011566) (w 0x7b40998170802f 0x47c40684b10282 0x2f4427584f90a0a 0xae40ae8309001e)))) (q (q (q (w 0x1c00585590e6e 0x26c421440238022 0x6e423840578bc6 0x20e3ca878d11ea) (w 0x108c02bc0bd00ad 0x295410184430106 0x197c41586690b42 0x118c02b40838a62)) (q (w 0x1c22187950106 0x19a42d08a550406 0x8c298865f1056 0xc2428284088047) (w 0x11140cf88e880af 0x4418f8057017a 0x13c40a94057800e 0x2f422283b508ee))) (q (q (w 0x16842db85f30406 0x14c432f882b0cd2 0x295402d844300ae 0x8e00380230022) (w 0x4aa02bc19b04b1 0x1bfc006408383da 0x2e6252857b0f8e 0x103429d83eb173d)) (q (w 0x199c40286390a9e 0xddc23a85310cbe 0x12940fe850309aa 0x1c01181f90af6) (w 0x140449a40238022 0xf3439b40c18612 0x1c00880230182 0xd744004011827e))))) (q (q (q (q (w 0x144c21c843d0efe 0x1d3a011c41f0272 0x7443a9403f807e 0x1d740e586b68183) (w 0x1f6409e80c1007e 0x1b7457989ff023e 0x8340ae80a317a2 0x1c00585590e6e)) (q (w 0x14ac2c4846b0022 0x11d417c8440807f 0x4e42898439087a 0x29041a640c1883e) (w 0xdf4301880501e6 0x29e4334865f06f2 0x221c474873d0a6a 0x1ccc39d849f0182))) (q (q (w 0x3ce2358a550e8a 0x1b745798121023d 0x3cc106815d17a2 0x440038559007e) (w 0x4dc28585b4807f 0x1b74229811f09de 0x3ce106815d17a2 0x179c11780370e39)) (q (w 0xa2414987710d4a 0x1414419840f07d6 0x27f40ac84fd09de 0x1cec39b832315ae) (w 0xfc25280f30e66 0x1c28f800b0ab2 0x83c116403f8022 0x3d620f836c81e7)))) (q (q (q (w 0x446034806f023d 0x29ec47980951095 0x29541bd83370bbe 0xdfc29886690b6e) (w 0x1cb40af811e812b 0x14c208cc2590a26 0x6342984121897e 0x9fc2e085f68253)) (q (w 0x11142a08b231642 0x11dc48c84250aae 0x1fcc40289cd0c7e 0x30432f87551756) (w 0x1d643ae833f0a62 0x295400880070252 0x12ec3a940c1807e 0xfc52a80c10f5e))) (q (q (w 0x12e452a80a48183 0x14c432f880513a6 0x23da094c0c1007e 0x179c264413f8292) (w 0x12945078af502b2 0x5a6094878a82a7 0x17cc0b4813f15ad 0x4a43a985310cd2)) (q (w 0x1c01f80c1094a 0x11dc06b86f8807f 0x4a60ff873a8183 0xc740c78247023d) (w 0x144c3a1872d0ae6 0x156420f84c30272 0xc2209fc3230a3e 0x3043ca4169841a)))))))) (q (q (q (q (q (q (w 0x1c00880230f1a 0x5b620f826882d7 0x1cf4113865f15a9 0x14483418d910e) (w 0x10540738acf075a 0x269c06c89b303ce 0x17cc2db882b0c72 0x14c4334865f0cce)) (q (w 0x5b40c680c10f76 0x5a452a816b00b6 0x160038011007e 0x15ec252891f0171) (w 0x143c5405b83f2 0x2e6003803f00b6 0x2e40b680c10f55 0xfc02d80050f66))) (q (q (w 0x442002c0070022 0x122c01a81ad0422 0x144c21c843d06ba 0x8a01ac41f0272) (w 0x1c0088005079a 0x1f9c0e586aa807f 0x2bcc08f87d9027a 0x8340ae8bd10dba)) (q (w 0xf344ff85590e6e 0x1c0028011007e 0x3440c4403f8016 0x17cc11c823d0526) (w 0x141c0a485310cd2 0x8cc0b782010a02 0x69c0d883110066 0x10f43bf835d0916)))) (q (q (q (w 0x107c09c85130872 0x7fc3a74033800e 0x14b433486030f22 0xcc1e689ff0173) (w 0x4420083cd007e 0x1c0058017000a 0x2b40874033800a 0xad40f682870ade)) (q (w 0xf34159802313fe 0x5a42be80130802 0x2c00880050066 0x79a002c0070a3e) (w 0x14d433382710c72 0x5743c482591186 0x143d28767000e 0x75c05f86908023))) (q (q (w 0x180c3c48ad11162 0x14c45258669024e 0x1e6c13980110e72 0x4600287510f4a) (w 0x1743c48259028d 0x14d433485b701d6 0x1e22009c15d0016 0x57400988c304b2)) (q (w 0xae40ae824901a2 0x1582009c005000e 0x23445de8acf0162 0x80c5548abf01b2) (w 0x14c433485b70be6 0x1c01fc4430067 0x4400987390ece 0x15c3c440bf800a))))) (q (q (q (q (w 0x80c00380bf1186 0x1ce429886690be6 0x4600280110026 0x12940ae8ad70f11) (w 0x4e00280070022 0x174c0b8811d16c5 0x64c14d829503ae 0x49c0148adf15a2)) (q (w 0x20141398a4b1662 0x197c30185f30b42 0x4c39c85310cd2 0x1d9c3d0805b0ea2) (w 0x460038011000a 0x44009c3cd0f11 0x4f40824011800a 0x93c46187d90112))) (q (q (w 0x8340ae80a315e6 0x14003851f0016 0x1f7439c40298022 0x143cd82c70052) (w 0x15e00287888053 0x2b402b80350b89 0x16dc2ac80d901ce 0x5a439c85310cd2)) (q (w 0x1c00880290ea2 0x4e0028013000a 0xc8c18f812302a5 0x14c402080f900ae) (w 0x4c02d80170f36 0x1400580070022 0x1f6402184ca800b 0x8340ae8af3057a)))) (q (q (q (w 0xafc5ba84d0800f 0xdbc092401182fa 0x44124886f13b2 0xe94197809c8023) (w 0x1b404b4013865a 0x217458180130112 0x14842a381870ae2 0xd7a009c10d0572)) (q (w 0xae404c8b0300a6 0x125c197844a802f 0x5a014c06d00ce 0x4c006807f071a) (w 0x1f432a400d821a 0xdc408a80990a0e 0xce408682b90a42 0x1342009c3870686))) (q (q (w 0x2640f98b030042 0x4c04480791382 0xa40068339070e 0x1404008400d821a) (w 0x4e1d484448023 0x50a00bc6530efd 0x83c4814021899a 0x860f780208053)) (q (w 0x9042ab802b06a9 0x1cda015c80502f6 0x180c3c8803583fe 0x1d3c5c885350cd2) (w 0x14e05689168083 0x10600283c90081 0x2b7c0c980631485 0x79c4d382731386)))))) (q (q (q (q (q (w 0x8dc235878f0ec6 0x201433485a10c06 0x14d433386390cbe 0x2b4081801880af) (w 0x145436e8765089a 0x19a40028057041a 0x14ac2c487950a6a 0x235c5c8804102c2)) (q (w 0x2e4429a86670c72 0x1200cc74f0f16 0xf2400c40418792 0x180c2f44019800a) (w 0x15e13985310cd2 0x15602c80550789 0xd202cc13902dd 0x1e4429886690c06))) (q (q (w 0x18e3768088806b 0x6600283c70031 0x834374803708dd 0x269c4e1803c80cf) (w 0x36455480e90162 0x19a42d085b70be6 0x80c29a86670c72 0x1e2c3c787910e6e)) (q (w 0xf1c52a8b910f2a 0x44126406d800a 0x322008c00b0a42 0x231c347878d0276) (w 0x270c0c580d300ba 0x2c44d381e701d6 0x1d8c0308b090d56 0xeac3ca878b0f1e)))) (q (q (q (w 0x1fcc33485b7000a 0x14d433386390cbe 0x6c068846b1722 0x6415c80110112) (w 0x1b600283c700da 0x19a03cc2b513b1 0xf2033c00b0a42 0x8c43558201015e)) (q (w 0x231c3c68139094e 0x270c5de80ad0316 0x36455481e7134e 0x17cc3c885150756) (w 0x197c3f986690b6e 0x1cdc29a86670c72 0x29543ca878b0f1e 0x1b428a83c700ce))) (q (q (w 0xf240028b910032 0x4ec0bb4019800a 0x1ebc094403d80de 0x1b61e4873680cf) (w 0xfc00c407f800a 0x10f201fca5500fe 0x25e1a585850bf2 0x151c1f180a90dc1)) (q (w 0x14441d08521012e 0x1aaa04bc41f000a 0x1cdc04b8adb07ca 0xfc4ff841f1776) (w 0x210400280190792 0xc9c10a80e2807f 0x148404483c504a6 0x23d4535409782ba))))) (q (w 0xa2404b853b08aa 0xf241d08adf0526 0x201433486030032 0xfc00285350cbe) (w 0x26600283c90e9e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17114497145),(3,9408924972107942871092),(5,163),(6,2843671722104706622929304151961646668192587829),(7,140200686051463),(8,77077876473537963310375062),(9,841872979638681768753896267796),(10,57733181580107307937882248),(11,604183957996758822214448619572),(12,1148549861811667065),(15,631422265232636137881312968756),(16,72543998654944558195810356),(17,8855477612802817458228),(20,9076897086833690107956),(21,15385089015613317677100),(24,824250002347991174),(25,4464580496278480674869),(26,109963377582145),(27,1098981675117879348),(29,80273342496821),(30,125907571703941),(31,9408920463560445730869),(32,17114407033),(33,132503634845858),(34,11053788213385055230297984622025672765854835900432),(35,42374030981016566744893947463129596038),(36,8120336392),(37,569512869048237617673346490434),(40,122607224676495),(41,10000211990),(42,609136020754335174339824246919),(43,900819989152931893),(44,1031421082832273460),(45,140203907670209),(48,8120606749),(49,9003092072496278700084),(50,9731907719),(51,11806925113554323112001),(52,13490004103),(53,9731907717),(54,14295679030),(55,13490004101),(56,13490069641),(57,900801848755167366),(60,9408965508355497402540),(63,140199947345974),(65,106114483273864),(66,108312969576589),(67,20106723629187500101167138924954746884),(68,131953677492356),(70,13909390025412540276789),(74,20106723611852411243351442520497553425),(75,631421964108116494581597921412),(76,631421963849862067649428389941),(80,869295341517537332),(81,127008962437172),(82,36574138591449935994437687),(83,869299194304897169),(85,7748474770410060284051),(91,544992735221219357),(92,900825486711390263),(97,86321663205428),(98,117107988783156),(99,86321663090740),(101,117108525670452),(102,117107988668468),(107,81921737326677),(112,12752183431),(113,9798992004),(121,1098981675722113076),(122,127008962543668),(123,633902378211994207990228148370),(127,9408924968809408069794),(132,1720444884764966935),(139,1148550409084174511),(140,69823915596844288667795508),(141,2040039),(144,66527567552567),(149,11812520072),(150,1315079681447600132),(151,36574138591451586067177525),(152,11611185204),(153,11611185285),(154,15369347237),(155,11074052148),(156,15369281588),(157,15369281669),(159,77077913371533559385571380),(160,5172618633494152180603390147264674),(162,16711843924),(163,69823878667337790664015925),(165,11437260579116543033351),(166,2150190459327278751542655389589525),(168,32038674285319895036256262),(170,12282355879),(171,572023680378142780),(172,15503581351),(173,12282290311),(174,15503646887),(175,15503515783),(177,127008761110663),(178,1153061708447400155),(179,9445602261083559796881),(180,1148544911525994548),(183,96768164659336),(184,11812520100),(185,11141415048),(186,96718751587158889660424247),(187,11812503688),(188,18611342099260499994968268333807779889),(189,229253879136276),(191,74356059173765447081541684),(193,9076667379610174193814),(194,1035927980860309638),(197,32039855012066195602448388),(199,102266259734690),(201,114859760166772155756224557),(204,14020966714974589665325),(208,77380624270623806024188077),(209,16712081601),(212,73751559406502079957729332),(213,2039892),(214,15906218120),(227,105016045478050),(228,42540468498610616544949466179386720444),(229,544992735221260317),(230,12953460911),(233,8377266591293049386123739257364518),(234,16040190086),(236,881449881814611783035094794285),(238,110513871945873),(242,981897982155620454),(243,193521630584911),(244,1031432077814431796),(245,16711598134),(246,12953460909),(247,106115556941876),(248,16174686381),(251,12953460881),(252,16174817457),(253,16174686353),(255,1441218408326111287),(258,125905893900421),(260,1035927981531652233),(261,14646976032994075500562),(262,12282388532),(263,12550823988),(264,12013690932),(265,1148518521837469846),(267,9224227824150619857043),(268,71333560125763489279221905),(271,132502762094644),(276,1148550411634647241),(277,103365100077108),(278,1098981675118133300),(279,1098981675118002228),(280,1098976176620339252),(281,9002857882567748780084),(282,102767402561873950525792308),(285,1098976175546474548),(287,8523620417),(288,229253879201852),(289,1878063173799157780),(292,104465886920854),(296,53331682836500),(299,314473344153989548355024126018),(303,619043772936270750636192448662),(305,140754199961652),(306,72543961761470703555387444),(321,13208364209916567248934),(322,103916399468596),(323,106115557072948),(328,9408924951216685023285),(332,175930383802427),(337,14093884491595489222703),(340,38387305910391853193617452),(342,270246217768943636),(344,1878063174000615492),(346,140200686117036),(347,32945590051500394952376348),(349,277332120254960645426268094510),(352,4259929638372424429939190039788397352238661676),(354,125906363514932),(356,69826572509281),(361,954875284611965065),(362,103363288014900),(363,4685968444013859741716),(364,207263646523428),(369,9445881489759424348320),(371,1116978477548609601),(372,38387564236884622717763642),(375,13208949690512576405571),(377,9076838496052364476542),(379,14943393970311716192260),(383,13209129831199069216775),(384,3689691126247949647876),(388,1148544911525994674),(389,1085493418573537444),(390,127005875388551),(391,33854018585804027250196524),(393,792318199059693735408094863382),(394,1026937276964839556),(400,104465886683271),(401,1148550411634417799),(404,5192928280801130306435090243305606),(405,8412422444675662381108),(411,15053020595190753755202),(413,80273342496888),(415,36573917189982056488558621),(418,1711434935388610605),(419,7748194942241286634869824764084240),(420,72845344589564887233036424),(421,1031444175731146949),(427,10478097448975510773780),(428,76775681912113108056670382),(429,1085494517279613094),(431,9408911456361728368806),(432,15385156571807825543213),(433,125906699345972),(436,15034130528),(438,125909249589300),(441,69825498374197),(442,8523817020),(450,117110606028852),(453,85842883480326750016806972),(461,131400163336247),(465,75566940623001156706558099),(473,267426484357436309217093320724),(475,35738087776278),(476,66498779337642040034902068),(479,30240126943261),(480,77380661380287484403138717),(481,16711942240),(490,14093884496543895789647),(495,15385134048311459332122),(496,15385093521413042249805),(498,1080985420899664029),(499,567609765519758759037375278585479487143980),(502,77077913330981370321977396),(516,127008761233591),(520,69825498578999),(521,132502158188677),(528,15436906723),(535,132506520682669),(536,1013416031312355440),(538,954873082634739762),(541,129757741613220),(547,9002853371271070253108),(551,2292174755704676234238833057022001),(554,127008962683013),(556,140204444623077),(557,25301082209),(562,229255422844996),(565,107),(569,14093884496544365289527),(572,7859209280796557885492),(573,62128917159996),(574,208914792947741),(585,279808000370424893023302664236),(590,314470321470415540720478142508),(591,7583834157),(592,74357940782199408342237236),(593,69825498456119),(595,959372834509135924),(596,33854018585813373099032620),(601,572023680512360503),(605,544993833457819703),(608,69827109388385),(609,1085494519158644788),(610,176475978784806),(611,73751042703977494428295220),(612,124807187431476),(614,1080950232232017972),(625,1080973871396167761),(627,127005875372168),(628,572023680109404210),(629,134702926586022),(634,8523817057),(635,1148548762098712766),(639,631424682420066464851131564084),(644,1085493419445690420),(645,74355911599816155940028578),(646,16711680064),(647,16712114228),(649,16443547700),(650,16443416628),(652,1121500773102043188),(654,15033172052),(665,9445881516148374601911),(667,237500216344596),(668,21103766337811040899765554716277588012),(671,25502113852),(674,210015244525627),(678,46733271146516),(680,14020912664082144206868),(682,16711688304),(685,1148554259388268664),(689,102769025321353052380839956),(694,1153061708313116862),(695,77380661164111953040408628),(697,1108018014988288175),(698,140204444647649),(704,382838955621646348),(709,138001326964788),(710,170432825581606),(711,1751958533056086060),(712,32040297616812779986280454),(713,1107989974219931700),(715,11363685274753373151252),(716,1153054011127627949),(717,27985395820),(718,3481969),(719,382838957232390164),(720,3547445),(721,1116992771669819489),(722,2435051291319650533380),(723,129757741613108),(725,2400525),(726,3350797),(729,207266130042957),(730,1098981675453677620),(731,3547417),(732,3547421),(733,3547423),(735,32705024210730899812234325576855271817611682627628),(740,175934678769724),(743,9408969986661927780404),(744,436895898468261917),(745,1783483730447679532),(746,1819512527466643500),(747,1842030525603495980),(752,1121499673590530100),(754,1787965337157812228),(755,851275997957562420),(757,46733271130132),(761,3547447),(767,292768063860949012),(768,436900845264027708),(769,3547457),(771,9445818439363969941556),(772,32040223973969267557703684),(774,15385251152348003999796),(777,32038969482774016138862596),(780,1148524020133707828),(782,277330608654923736974124138512),(784,226506643775508),(785,229253879201812),(786,4169450606599229538352),(788,59379332571156),(789,614092010897345122198344368180),(795,69827108986933),(796,3514721),(800,3449189),(802,3383655),(803,6752310062980900307046),(804,16712073328),(806,16711745632),(808,945824577209174883543120560172),(809,124807187562548),(810,9076667379610442629270),(811,1153027619224346784),(818,16107044928),(824,207266465587301),(829,5704785973),(830,69825498669118),(832,18790932488),(836,5704745013),(838,32040334703977153335582773),(846,16108069005),(848,124805576818740),(852,544992733879042096),(864,140204444229684),(868,175930383802428),(870,572023680109387824),(872,1117012568181407864),(873,7859114711802325475380),(875,69827109462117),(877,13208413748962578186278),(878,12282028084),(880,75566940564456010818404530),(881,13208413752811003355174),(883,1031422181739896884),(884,9076667382909312974900),(885,1040457421293019302),(894,132504104517768),(897,1008922873287352404),(909,9113723013288842002484),(911,1098981673708707892),(912,1031441424602669108),(913,100616455241780),(915,1121531563320287284),(916,116556286443604),(919,1697903792789823493),(941,9445881521098123124919),(946,77380661294713593589498018),(950,544992733879058492),(955,34156176199688194714189870),(956,139650191073343),(959,73752924623208216073109653),(963,66526157971478),(969,208923115626623),(977,9445818464106672685228),(984,8458044611211996660175288458903581),(990,108210667240147478123126831),(1000,869298643609600157),(1004,1148522920622260386),(1006,954829647093702711),(1009,8855473083358559150134),(1010,436900846606131222),(1011,15101067328),(1012,5172586445540940328912192267370548),(1013,210015244501054),(1014,14093884491596093464641),(1016,4685909895568832315412),(1017,3416421),(1018,8523817068),(1019,9002970472558433034292),(1021,3383607),(1022,1265545583842869270),(1023,279253417023684628),(1025,210015244525623),(1026,3416445),(1028,67077457846366),(1029,549494686386733133),(1032,14094708658023879335958),(1034,3383679),(1040,572023680512360510),(1041,11437553349376742924335),(1042,15237582613718174720022),(1044,572024230268117086),(1045,3416405),(1046,436900846606368788),(1050,436895898468384788),(1053,572024229194113084),(1055,3449173),(1058,132506655170767),(1060,2629753),(1061,66524816064560),(1069,38387859353256356462649382),(1071,262470492037476332793191841836),(1072,1117003217701371920),(1079,1148522370866495638),(1080,1107989974219931795),(1081,27985436732),(1082,3416373),(1086,77078097884006443927306402),(1091,8855464076159304409142),(1092,1026930674324349033),(1093,544992735221219348),(1098,8892402623948336406704),(1100,9150490364358582894712),(1103,25503309946),(1105,1144014920800567422),(1108,46734747287572),(1110,175930383802416),(1115,69827109330999),(1118,3984789487985929674774),(1119,436900846606131229),(1121,8855464092651978825812),(1122,1261074419808641029),(1124,1441221704109449264),(1128,170427993702438),(1129,209465488711735),(1137,25502408764),(1140,1080989267109191734),(1141,69823350931511),(1144,549498532529684540),(1146,131956697792621),(1147,170428664832038),(1148,140754200477925),(1150,73752924623181822558904340),(1158,208915397189701),(1162,69825498357789),(1163,8120352788),(1164,208915397484645),(1165,1711434936193818669),(1166,2398355982998929981462),(1168,1860056472475148343),(1169,175926222913565),(1171,819740899793092629),(1173,14093884496544566927454),(1177,1116993323036344440),(1185,69827109388348),(1187,1148524020133937318),(1188,572023680109625406),(1191,9003042556540749947013),(1200,105565801275548),(1210,77380661380305077797257391),(1211,116558702747783),(1214,17047396478),(1215,69827109068848),(1216,819740898450972726),(1219,109961632292925),(1220,767600205018338591858888204310),(1223,109963377123391),(1225,1878060425221546020),(1226,436895898468384797),(1227,46733807747080),(1229,73752924623181824371146837),(1231,17046683732),(1233,123314603042287727034376258),(1235,23623114843),(1236,1720545490481430583),(1238,69825498693694),(1239,193522570109019),(1241,18791178259),(1243,46733405380628),(1247,14094708658021262041135),(1249,193521630584909),(1251,170428463505458),(1258,25501900859),(1259,25501851677),(1261,1720444884831576111),(1265,1396146124343336982),(1266,208928684646445),(1272,66527432982536),(1274,13134568226422474448964),(1278,1148550411634622665),(1279,1080989268317249641),(1282,21475369019),(1284,486442092378726455),(1290,515045020285011064108153372806),(1294,25502916735),(1298,9150670547930928717944),(1302,8523620412),(1303,4685909895568832315421),(1304,193520556679185),(1309,15054128493345349836866),(1312,25502253147),(1315,115457101791187840623108118),(1318,186922681647133),(1319,8120967262),(1322,67),(1324,229254953082957),(1325,11437445232199360462895),(1327,421967749342159459622661963987299036446724),(1329,25503310013),(1332,66527433597022),(1334,210015244525630),(1337,81304430810679363213336642),(1338,111225344855152483302383633),(1340,66527433597008),(1343,1099008066954502308),(1344,140204444647665),(1347,194071923400805),(1350,69827109421160),(1354,13134590746619634556964),(1355,69827109437502),(1362,1387141674270367764),(1365,175926222970928),(1367,186922681532445),(1370,130857387704521),(1375,170428463505461),(1382,572023680713678910),(1383,8120352776),(1386,206716307120229),(1391,175926223028277),(1399,1144046262788145329),(1403,69826236915806),(1406,69826371133534),(1407,208915732537373),(1410,113945944521174806136946767),(1411,1108012517094113415),(1426,23690125317),(1435,1842018981268070406),(1438,1116978477548609557),(1440,1144000075715485717),(1442,139654688678014),(1451,108203030288100962167349295),(1458,193521630584849),(1464,111225344864161882050142255),(1468,486442092378890260),(1474,9371981942711529709673),(1477,1035937873579024485),(1478,1035953272043544681),(1480,1080990367828877417),(1488,1720444884026638383),(1490,8486529200182671515712),(1492,8855473088856117289024),(1501,140203236540623),(1502,18790662149),(1511,9408924967160811716770),(1512,12282282131),(1513,1824004582758588422),(1515,23623360609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721405 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc0b7805d13e1 0x12c4068814103da 0xd7c12484eb0a0a 0x26415c8309012e) (w 0xfc00c815d0742 0x141e3800b000a 0x159410a825e8133 0x25c0b1845301c6)) (q (w 0x1154288841f0112 0xfc0ae809913fe 0x641e483a10a42 0x180c033403f800a) (w 0x141e4803480cf 0x25e00283c90e9e 0x13240af83270fd1 0xf941dc8131045e))) (q (q (w 0xe8425381ef0196 0x1e204cc00b0a2a 0x264098858b095e 0x1425381ef0196) (w 0x52a03cc03f0032 0x2bc42f85a50556 0x2ef45b2847d13ae 0x270c07389a713e2)) (q (w 0x1e4435580d903ce 0x17cc03c80050792 0x197c40286690b6e 0x1e2c29a86670c72) (w 0x1452a83c90e6e 0x141e48795012e 0x38c066806280f3 0x57436e8bd10e46)))) (q (q (q (w 0x57c58340638a2a 0x151c370821105e6 0x107c5dd843d0696 0x1e44ff84550272) (w 0xfc28a8063078e 0x14842ac80190792 0x21a00cc0050742 0x1e4455f88c50556)) (q (w 0x19a42f985b70f1e 0x64452a87370a5e 0x2c00c852110fa 0xfe00280970792) (w 0x110c52a80330e6d 0xce01f80050792 0x194255805502dd 0x33428080e30ace))) (q (q (w 0x15bc253822d0226 0xa1c0988607070a 0x25c0fc857b10fa 0xf2428a83a10a42) (w 0x2c00280330032 0x16c05c807e8067 0x1400c80330792 0xf2402b874e8067)) (q (w 0x1f4410c403f800a 0x12ac1cc80610d56 0x4d42cc84d50616 0x7e40028b8d090e) (w 0x148443e817d0af6 0xf2402ac00b0032 0xfe0198005007e 0x21f414386530a11))))) (q (q (q (q (w 0x2e3409c80350e9e 0x64290803f0792 0xce00580050066 0x16c3a787910975) (w 0x295401983c90e6e 0x4ba019c0050032 0x54201ac46b0846 0x1dcc3b786db140a)) (q (w 0x16fa000c2eb0002 0x114502841d1462 0xd4000878f0f1a 0x191431c81930a7e) (w 0x6ec30185a1100a 0x19a432f865d0cce 0x9cc29a86a90eda 0x8dc23580190972))) (q (q (w 0xa2c16e40018066 0x7e42bd887d0572 0x4030874f0d56 0x2c01980190a42) (w 0x15ec17140018f16 0x141e48000806b 0x180c56f874e8003 0x13dc14985350cd2)) (q (w 0x16c1e4815d08a6 0x642908001094a 0x1d3a000c033000a 0x1045c58055025e) (w 0x1400c84b906d2 0x2b7a000c00108d6 0x1d3c27b82931092 0x16c1e4815d08a6)))) (q (q (q (w 0x642908001094a 0xf12000c0050066 0x14541d084a108f2 0x33411d403f8016) (w 0x1b7401f80df01c6 0x41f68515041a 0x6429080050066 0x1ac04d40018016)) (q (w 0x141e380008033 0x224438803a8003 0x41f58a4e8067 0x14000840106d2) (w 0x10ea01dc7990003 0x2e8442f403f8276 0xa943ef4041893a 0x1563fe80e6808b))) (q (q (w 0x1e9c02bc3c90f2d 0x18e1e6879680c3 0x51c5e8806f1131 0x1e5c032c00b02ba) (w 0x3c15c803280f3 0x2bbc10240338a42 0x2f44229832501c6 0x107c0ae840902c6)) (q (w 0xfd416b407f8a52 0xf7453940878922 0x67401280fb00ee 0x167c2dc837d0702) (w 0x14dc2e88581117e 0x1e043e9827b00c2 0x1ae405a87b50fb6 0xfcc1be885e804b)))))) (q (q (q (q (q (w 0x1f9412882ab073a 0x9e406c89b71152 0x1e9c05e868904da 0x1f6c3c087d300ae) (w 0x243418040978f6a 0x17c26f839f1232 0x20ac40280e5075e 0x20d431e86330b6e)) (q (w 0x34434d838116ca 0xae405e8011001a 0x1f6c3e582c90fbe 0x11d401f400d8016) (w 0x201448c854f0f82 0x20b4182863309be 0x341f5855b081e 0x1f7c019801b0f2e))) (q (q (w 0x15c3d380bd0592 0x2022006c7db0f96 0x14f41fa87c108ee 0x463ed87df00fe) (w 0x1e409d894f02e5 0xae418484eb0a0a 0x340ae80110066 0x1ed401280970e8e)) (q (w 0x80c1df86b8801b 0xe4404580188023 0x6bc2ad84070676 0x21bc1098329042a) (w 0x1ec04d40198016 0x962ad80510722 0x12ac0ea83490da1 0x2f3c2b68547035e)))) (q (q (q (w 0x24cc03580250eb6 0xa4402381130032 0xd4299800f0572 0x7e448a87df0af6) (w 0x1ae43da80110e8e 0xc32008c00b001a 0x49c01882250402 0x1d1c0ae84e702e2)) (q (w 0x2bfc33c85a1154a 0x4402d87df04f6 0x340fc86b9016a 0x265c01682f68023) (w 0x5bc1e4805d0f4e 0x49c0a4814f0f2e 0x1fec2ea822311a2 0x16bc15588751056))) (q (q (w 0x1ffc13682790b62 0x1e043e982ad01ce 0x1f2c06c820303f2 0x661b987df00b6) (w 0x64012c0bd00c1 0x6d200cc00d0f6a 0x60c07180810266 0x9241268155042a)) (q (w 0xf02019c52901c2 0x135a01ac00b0af6 0x10424783db144a 0x202c3e583d51052) (w 0x1e043e987c100ca 0x28b413c826d03f2 0xfd429e880908ea 0x1fc41498032807f))))) (q (q (q (q (w 0xf2401e87a71266 0x20540fc8797007e 0x202423a8bd70c62 0x28b413383f50a7a) (w 0x1d1c01280350fbe 0x1ed400680110032 0xf2433d87a6801b 0x18c00687970ebe)) (q (w 0x46005818e801b 0x1f6200cc00b0bcd 0x2c36940258016 0xd600587648067) (w 0x71a01ec00b02cd 0x2c0bf403f8016 0x11e00580fe8083 0x13fa00fc00b003d))) (q (q (w 0x2c00a40518016 0x17e0058146802b 0x1ba2021c00b0085 0x2c28540618016) (w 0x1ae005821280cb 0x1a03cc00b027d 0xfbc3bb40078016 0x1e3c05e80868017)) (q (w 0x199408d83cb0f12 0x19ec3c4407b801a 0x341e5807b0103 0x1e6400683cf0f16) (w 0x21e2bb88f880f7 0xb7427181d70c49 0x1a3439b82b9007a 0x1d8c21a854d04ce)))) (q (q (q (w 0x117433d874f0f22 0x1e2405e87950c52 0x15dc043878d11ea 0x1e243c7867b0e9e) (w 0x341e5851b0236 0x341e7878b00f6 0xf41e8800c807b 0x10ec1ac82d2807b)) (q (w 0x7c4243813502ee 0x68c3a7407b82fa 0x5da01ec00d007a 0x202045c1710412) (w 0xf4401e800d0796 0xb40c5400d801a 0x1ed41e98796805b 0x1bc03480e2807b))) (q (q (w 0x21e28b80868103 0x92a04bc6370019 0x43a4409982aa 0x58c282830c8137) (w 0x7e437e81710062 0x43e6403182ba 0x2a627a800c813b 0x1d82057c4a90fd5)) (q (w 0x43db40b18002 0x2e600087d6816b 0x154205fc0010f09 0x1952060c2790b2e) (w 0x32629480df042a 0x1cda065c0010f85 0x202069c74f0062 0x1aea02fc05f17a2))))))) (q (q (q (q (q (q (w 0x143d440818002 0x3841e4803a81c3 0x14c423580a9011a 0x1684060408d801a) (w 0x2a632f88050cd2 0x1cda060c0d30f1d 0x27d2069c74f0862 0x17a074c90d08fe)) (q (w 0x1cec18f815d0dd6 0x17e3d6878b0ea6 0x1fc44488f51519 0x1564006878f0e6e) (w 0x25c02f83cd0972 0x7e444a407f811a 0x3041e6805e81d7 0x23403f8665012e))) (q (q (w 0xbbc154892a80bf 0x201432288151236 0x14bc32f865d0b66 0x3425c8461159a) (w 0x49c16c407f8a7a 0x2f4024805d02ee 0x1d4c29881f90a3a 0x126006807f0cca)) (q (w 0xf34006863701a5 0x23402f807f0092 0xec1e980e08093 0x2341e680b480bf) (w 0x11ac024800d0076 0x1b2443985fc8093 0x3402f807f84e6 0x2d202fc0bd0092)))) (q (q (q (w 0x234006805f00fe 0x1fc024405f8092 0x180c30982ca80ff 0x245c33480a90e5e) (w 0x1ea4139800d0a62 0xec05a83d3000a 0x17c03f80b9017e 0x36006808d0092)) (q (w 0xb0a024c1c10575 0x2f44055824d02aa 0x17e2948215074e 0x12ca014c00d0051) (w 0x2e40ff407f8922 0x25e0e68010811b 0x11d4054c6530871 0x200c3c540ab84ce))) (q (q (w 0x197440a83c90076 0x8443fb40bd8a62 0x2f61e380bc817f 0x15a05fc00d017d) (w 0xf1c3c540bd817a 0x2f605e806c8183 0x5c40b9803f0641 0x2fc39080e302b6)) (q (w 0x834289813906c6 0x20ea01fc0bd001a 0xf2c01f40bd87ea 0x6940d680a8807f) (w 0x3409c81770a26 0x1445b87a88153 0x17740f140bf807e 0x25459b8bd31346))))) (q (q (q (q (w 0x293c20a83f10ac6 0xb2c411819501b6 0x11ac46489af0626 0x16dc2f98603053e) (w 0x18e432f882b0cd2 0x7fa04ac5310cce 0x180c00280950fae 0xfc05f85310cd2)) (q (w 0x25427a809a812b 0x2ac3fa409594aa 0x1ea4289813906ea 0x2ae006803f000a) (w 0x8ac32980ad0025 0x20ac00685130272 0x1aec0f785310cbe 0xfc00287d7067e))) (q (q (w 0x2ac45b8761001a 0x25401f800514aa 0x1c7c16a80e28027 0x28b205fc00d03de) (w 0x249c47e865304ce 0x5c40bb804f017e 0x1ce4289813903f2 0x1d24006853d007e)) (q (w 0x4c04a8733000a 0x2a404b404f807e 0x8b4034820f02ee 0x4e428981ef0042) (w 0x3d43f14021801a 0x1a944ca8a7905f2 0x77434583810042 0x13c39b87450272)))) (q (q (q (w 0x4c39c80950e66 0x8d2009c00d007e 0x344158805113e 0xd1c1bf8538809f) (w 0x232420a8473137e 0x17f42f686330cfe 0x26b433e83f1009e 0xa7c133826b04ea)) (q (w 0x3429e813911d6 0x8ac329899a812b 0x2543af81ef012f 0xfc3d385130a7a) (w 0x36e00681390fa6 0x5e459b814f1239 0x269c1db89b7066e 0x10541b280d9053a))) (q (q (w 0x1f4c51880f5881e 0x1e43e5803f0f4e 0x1f6c06d87df0f2e 0x11942f640ff801a) (w 0x3d447b8351069e 0x21840fd80590292 0x1e43e580ff0d36 0x1f7c3ed87d30f2e)) (q (w 0xfc3d3841501b6 0x2cc1d74059801a 0x138426f8a5b14be 0x1e413387cb009e) (w 0x1f4c21187970056 0x275441587db0272 0x3401f87a7100a 0x180c2f9880513ca)))))) (q (q (q (q (q (w 0x16431e8633164a 0x36c3ef803f0f4e 0x2fc034877e8057 0x7e4115865302ee) (w 0x4e401f851303de 0xac3af4059801a 0x25a015c7db00b2 0xaa02cc00d0a26)) (q (w 0xae009874714aa 0x65c06a801d14bd 0x3b43e5829b052a 0x8a4165892301ce) (w 0x17ac2fe85ed0b62 0x1e9c13b817b0b02 0x1f7c3cb87d3007e 0x168a00ec7db0946))) (q (q (w 0x7c08b40978026 0x4e403c81f90116 0x2cf400e875f001a 0x29543a3802b0d72) (w 0x1e9c3ed80970fbe 0x4c3cb803f0026 0xae251875e803b 0xdb421d8a630ca5)) (q (w 0x20ac4028aaf05f2 0x77434d8b650c66 0xfc3d380210d72 0x1e600681390972) (w 0x7840a4886102dd 0xa742ff805503ae 0x1d7c09c805581b2 0x40204bc00d00f2)))) (q (q (q (w 0x1a740b280f707d2 0x10f421c81190606 0xfc11985050422 0x148409c8513088e) (w 0x182412040b3801a 0x11ec2fe83f307de 0x2cc13382cb0c02 0x1f4c2058423053a)) (q (w 0xfc3d387df0972 0x25c05680bb0b12 0x12e401f87a70816 0x7403c802b0ebe) (w 0x152015c0130e8e 0x1e43af802b167a 0x1d1c01f87a70272 0x76006801d0026))) (q (q (w 0xe741bc87770b35 0xaac15385b109be 0x26dc07388a904a2 0x743cb402b81b2) (w 0x133c0bb40138026 0x15601f8788803b 0x1e6006828501e5 0x16200bc0170455)) (q (w 0xf44009409784ce 0x1e4404a87988167 0x3402a85131502 0x99c4698552812b) (w 0x2a043b0853d00b2 0x68c3a885130272 0x254006803f0026 0x16600980b314aa))))) (q (q (q (q (w 0x144c540823f0e91 0x3400981a30e66 0x166009864900b2 0x3401f8513002d) (w 0xcc426681e8802f 0x256006813900d2 0x10e419881ad051d 0x8ac35081e9041e)) (q (w 0x3409c85130462 0x3409c80168177 0x5cc0e28010817f 0x1e404a81770152) (w 0x1e600681390a26 0x2a02ac0b300a9 0x22f430083b707e6 0x6dc52a898f01b2))) (q (q (w 0x2fc13380590032 0x14da005c00d0166 0x180c1078231015a 0x75c0d282d1051e) (w 0x15400589610116 0x144c09c80bf04ce 0x2cc16380130236 0x1c4345400b801a)) (q (w 0x25dc319818516ca 0x249c4c080bb02f6 0xb1c25c813900f2 0x2c39c811b00b2) (w 0x1cdc0068013007e 0x2484337400b8016 0x99c248853d0aa6 0x21c3cc4055817e)))) (q (q (q (w 0x2cc3c780550e9e 0x4c02c800b0236 0x8c2005c01303d6 0x342c94013801a) (w 0x166006822e80ab 0x8aa038c00d050d 0x340624079801a 0x25600680cc810f)) (q (w 0x143a059c00d0259 0x3428a40bb801a 0x3360068512818b 0x16d206ac00d0419) (w 0x342f040db801a 0x3b6006851881cf 0x98a00cc00d0031 0x3430c40f3801a))) (q (q (w 0x3fe00682d481ef 0x18aa080c00d0351 0x343294103801a 0x43e00685ce820b) (w 0xca088c00d0415 0x3401b4033801a 0x44e00686e6806f 0xcaa08ac00d0d81)) (q (w 0x3438d4119801a 0x47e006871e823b 0x1282091c00d0709 0x3415b4125801a) (w 0x28e00680a2824f 0x1c8a020c00d0081 0x342634129801a 0x4be0068726825b)))))))) (q (q (q (q (q (q (q (w 0x282099c00d04c9 0x3426140a1801a 0x4ee006860c826b 0x7ba061c00d0185) (w 0x34266413d801a 0x31e00680c6827f 0x4e20a0c00d0f61 0x342644139801a)) (q (w 0x4de00681368287 0xd8a098c00d0261 0x341624147801a 0x7e006801e8297) (w 0x1420a7c00d043d 0x342d34051801a 0x54e00686dc82a3 0x8a030c00d00c1))) (q (q (w 0x340b44023801a 0x1e006800682c3 0x208413582750951 0x154a006c9431292) (w 0xfc3cd8139012e 0x14c432f88050a7a 0xfc00580050f6e 0x2fc13388ea812f)) (q (w 0x33454083d10f6e 0x2c28d812f0ea6 0x2c04b87b50f66 0x180c2348174812f) (w 0x29542988669152e 0xf3c03180bf853e 0x2874027412f812e 0x12ea0b1c53d100a)))) (q (q (q (w 0xf3c03141658172 0x25c52a812f02ca 0x121401481e4825f 0x14942b98a7f0022) (w 0x1f2c20f8135108a 0x38a014c139019a 0x47447c40c7818e 0x47609c803f0afe)) (q (w 0x166402189750021 0x5c2021c3930af2 0x7e4075808b039e 0x5c3c984d481d7) (w 0x123c3a7858303f2 0x197c4028139152e 0x13a00bc2af0a62 0x13e29e837504ce))) (q (q (w 0x25c09783cd002d 0xdac024858c802f 0x12629e855f152e 0x141e680170f31) (w 0x195a00bc097007e 0x5c404580eb0832 0xa42c181f90886 0x4bc09c80170ebe)) (q (w 0x47200bc097079e 0x4bc332402987ae 0xf3439d4017802e 0x4e40b140978016) (w 0xfc39c85310cbe 0x2c39d83cf0e8e 0xa43a340eb802e 0x1cec0758749000a))))) (q (q (q (q (w 0x2c01f80170e8a 0x14c40338668802f 0x3ae1e887b48053 0x1e6c298804f0cbd) (w 0x3ac09c800b007e 0x13e005878b0016 0x20ac32282831499 0x10e2075c65f0cba)) (q (w 0x154c23a8267020a 0x8a082c0cd0a9e 0xf340274023879a 0x12e45c8807e823b) (w 0x4743c7811d002e 0x13c1e7811d0f2e 0x5c25c803f0046 0x3c41ef4023809e))) (q (q (w 0x13e2a183f7073a 0x1ed203fc0e10f4d 0x137c08240b5816a 0x1d840108b41075e) (w 0x180c4158805011a 0xec29886690cbe 0x5c25c803f000a 0x1fc03181390046)) (q (w 0x8c00580b5007e 0xf44005878a802f 0x15d45a2400b802e 0x8c06680170016) (w 0x5e058875e8017 0x1cda010c00b012d 0x932005c0210016 0x19a406886030b92)))) (q (q (q (w 0x99c06a8531122e 0x860a580ad028e 0x14a401040238016 0x8fc3d440218016) (w 0x1e9c1e784590f36 0xfc3d2803f0042 0x3bc0bc82cc8077 0xd941a983dd020e)) (q (w 0x16e420a840f01f6 0x160429b85fd0c66 0x1e043da86b902f6 0xec0a580ad04ce) (w 0x55400c846b0042 0x14a406a813900ca 0x542046c00b028e 0x33c01c802f003a))) (q (q (w 0x4412d80ed01be 0x3cc1e8845900f6 0x1940aa8019011a 0x4e405180d5007e) (w 0x2c294814b028e 0x7432487da803b 0x1d434d401d8042 0x24cc20982a50ca2)) (q (w 0x4412a825b049a 0xed417c8357085e 0x19d433f85b9107e 0x238c0b185810a6e) (w 0x1e040a580ad04ce 0x6435c80a30f96 0x35409c806502aa 0xe600581470a52)))))) (q (q (q (q (q (w 0x53c021839700e5 0x15e402381810b32 0xf3c3ed80390fbe 0x2c0a58153003a) (w 0x38a00ec0210076 0x52c06a81130186 0x28b400b40218016 0x14a4030875304ce)) (q (w 0x5e00e800b028e 0x5c22c8a2d0ec1 0x1843ae82670ea6 0x7400581470a52) (w 0x51c29480610fce 0x1e9a00bc01d0016 0x7601f80ab0356 0x75c01a80450599))) (q (q (w 0xfac43081770152 0x17f4319840f16ca 0x8c3da817b0f2e 0x99c09c80d50b12) (w 0x12e40a580ad028e 0x2c29482c7002e 0x113c1664035803a 0x3ec4d380ef020e)) (q (w 0x103c1bc87630d56 0x17f431985b9082a 0x1e2c0bd847b0a6e 0x99c00e803507a2) (w 0x5c0a580ad028e 0x2c0a9802108d6 0xf3c0118062803b 0x760058529003a)))) (q (q (q (w 0x14343af8ba9016d 0x18401087510d4e 0x28c01f852902a6 0x12e4005814704ce) (w 0x13a2005c01d002e 0x29b2001c0030222 0x1e9a00bc5590ef2 0x205400b401d8e06)) (q (w 0x104200bc5310cba 0x163c2ec81e3011e 0x16ec46489e30216 0x1a0c13a85fb0be6) (w 0x200c05e83b7104a 0x1f4c14f80d907ea 0x8629e80170e8e 0x8e39988b70ebd))) (q (q (w 0xa43a940218042 0x38a010c0210f6a 0xd60628123006e 0xde043809501c5) (w 0x31404a81370025 0x38c04381248027 0x3140a980131266 0x35429484f50f4e)) (q (w 0x37c09240398042 0x54c00980e3010e 0xee29480c501aa 0x8601080390f36) (w 0x164200bc01700ad 0x216c15181df01ba 0x22b440885450fda 0x17cc301829f07ea))))) (q (q (q (q (w 0x14bc32e88150cd2 0x1e8439c84b91186 0x8400b87a70016 0x5c01487b4802f) (w 0x860118752802f 0x5e00e803b002e 0x14c433484f500cd 0x1d1c25187b4803b)) (q (w 0x217a00ec021003a 0x14f41358a5913b6 0x6543f583f907ee 0x1eac15288ad0d92) (w 0x19a4301865f0ed6 0x2c298865d102a 0x8600b84f508d6 0x2bdc4d681c3024d))) (q (q (w 0x3e41fa8a2d15fa 0x92a014c7530047 0x29a41498ba502ba 0xfd400580d5145e) (w 0x843a980290d4e 0x5e00e8529002e 0x5c3af823f0f69 0x7609b8078802f)) (q (w 0x18401a402181c6 0xa606a852902a6 0x7607180950039 0x1b2010c13f0041) (w 0x38a01ac029116e 0x54c09881370192 0x2f5c54380a08073 0x2c3ce88b70e72)))) (q (q (q (w 0x1bf201ac017006a 0x19c434087b300ba 0x16dc2f9858d0292 0x2c3d585310cd2) (w 0x76091801c8077 0x1e6c014803b0e75 0xd6a01ac017006a 0x109c311403b82b2)) (q (w 0xfe20788090c66 0xfa011c2c70045 0x249c29e84c107ea 0x10e00580a10e7a) (w 0x2b5429681330e79 0x8c02184b908b6 0x30c06340238016 0xd445b80228087))) (q (q (w 0x117c0244023802e 0x296442f836108c6 0x271c10384e50cbe 0x7044d483f707f2) (w 0x197440a80d9148e 0x19a42f9858d055e 0x1dac3d580458a62 0x8c01a800b0f5e)) (q (w 0x1cec36b80a0806b 0x5c01187ab006a 0xabc4d640238016 0x175a01ac7b507ea) (w 0x1f2a033c27d04de 0x9bc3ed82c10062 0x1ae40278645102a 0x28b42408477007e))))))) (q (q (q (q (q (q (w 0x2b402186330c62 0x1e4405840f15ee 0xe41fa80610f4e 0x1d1c29481530052) (w 0x14f43e98781006a 0x8c00587b50f82 0x10c02c4017802e 0xf4411f874e8047)) (q (w 0xc600b83c3002e 0x1d8c3c687910095 0x15541e8811b0016 0xf443c580170062) (w 0x208c4254017802e 0x14c414f86690be6 0xd61e680168063 0x3a201fc00b0f1a))) (q (q (w 0xfdc006885f08be 0x20844a489db06d6 0x20543f982a50d9a 0x19a430182990cba) (w 0x14bc32f8805068a 0x682006c03f0a7a 0x11a4006404b80e2 0x16614f8a551042)) (q (w 0xcd429f826b061d 0x205401881990092 0x180c2f9880514b2 0x2a5c334865f0cba) (w 0x295414f803f0a62 0xf1c3ee40318a7a 0x5c02c845f0062 0xc2e94031807e)))) (q (q (q (w 0x1b34502800d13b6 0x197440a86690c06 0x14bc32f8805068a 0xc4235803f0a7a) (w 0x28140cc80ae8007 0xa944bf8a97037a 0x201433486030a7a 0x14c432e88150cbe)) (q (w 0xfc001c00308be 0x12cc2348044801b 0xe6c3d1403194aa 0x1f9c2c181f90096) (w 0x2c11b80170ab2 0xf340694045801a 0x36022800d002e 0x212c02e81d709cd))) (q (q (w 0xa4c12780d1159e 0x354293815d0496 0xfc0018664808b 0xd43cb4003801a) (w 0x5c1e78003001b 0x12602f80e28007 0x12e0a980431266 0x9d41e383e70e71)) (q (w 0x2c1432f849904d6 0x23a4297825702ae 0x5c235873d110e 0x14f452a80030972) (w 0x16600680bf0016 0x1b3441084bd1519 0x2c0018889054a 0x3043c4405d806a))))) (q (q (q (q (w 0x12c004802080bf 0x23c413382770d72 0x12e42ac8153054a 0x1f0423b853d058e) (w 0x16402e800b0006 0x241e780168013 0x163c2de80b28013 0x5c205805e8097)) (q (w 0xc2318031006a 0xc601a8737007e 0x5c006c3cf0019 0x5c018800c806b) (w 0x2a341748108801b 0x1ac402789d70f0e 0xe43ce80790232 0x14a40a980610052))) (q (q (w 0xc25c81330ede 0x197440a865f100a 0x243aa800b0a62 0xc36b800b001a) (w 0xbc0444003806a 0x14a402081290106 0x2c3dd84ba8013 0x2c52a87c10e7a)) (q (w 0x2e4090809a801b 0x18e407a40178006 0xa62f685f114b2 0x53424082751179) (w 0x26dc1db802911ee 0xb2a014c0d9053a 0xa2017c26b052a 0xf2403f87d314aa)))) (q (q (q (w 0xc00680170e8e 0x23dc1f385ec8063 0x2aac0a683f303b6 0x11dc22e802b1412) (w 0x131201ac02f093e 0xac01a83b7029a 0xc4015c49f01b2 0xf2403f87d314aa)) (q (w 0xc00680170e8e 0xc61e680b4801b 0x1fa006c003001a 0x1e5a01ac00305ce) (w 0xe8a006c00d002e 0x26201fc0e3021e 0x10629180d5057e 0x25f201bc037007d))) (q (q (w 0x31401b403f8006 0x14c08040378a46 0x56c127824b01a2 0x148c0208033006e) (w 0xb1c0628013007e 0x3406a84430842 0x228c024403f8016 0x12600181530086)) (q (w 0x1e42e9826703b1 0x12400d81370bca 0x20402189b3140a 0x54c17f87bd0396) (w 0x180c2db87f30c8a 0x1074334865f0cba 0x1e143e18b850a62 0xfc03f80050fae)))))) (q (q (q (q (q (w 0xc0068443058e 0x5406d403f8016 0x92c02680250262 0xcc01b815b049e) (w 0x148c06a80c50026 0x24cc03540138082 0xc3ef8131026e 0x10c00c8078802b)) (q (w 0x3bc227861c804b 0x3ec1f983530126 0xb3420789a7082a 0x16042fe86330b72) (w 0xc413b817b0a6e 0xa4c3cb80318006 0x1e043e9893300aa 0x9435c8b3d0a46))) (q (q (w 0x1fc0208153002a 0x3401f87df0026 0xc16384430842 0x1f4c01840338016) (w 0x1ae403f8b3d0f02 0x4c0a98015004a 0x10416384430842 0x1f7c29180550526)) (q (w 0x2c001800d007e 0x2dc2018c03f0f2e 0x3bc0ce804b0926 0xe2c07d80fd085a) (w 0xbec2dc86410b3a 0xecc33c86750cee 0x1f6c22e84770aae 0x1f0420e87810fa6)))) (q (q (q (w 0x9435c8277167a 0x1fc0208153002a 0x3401f87df0026 0x6c16384430842) (w 0x6e00580030066 0x18cc07280910829 0x2d40bd85810b62 0x104c0a7869b008e)) (q (w 0x9dc03f8b3d00de 0x54c00a80250d72 0xb1c22184210026 0xfc00687df0082) (w 0x6c01880d10066 0xfc3cb800b0006 0x5600b8056801b 0x13bc28280190045))) (q (q (w 0x1e5c4fe803b0646 0x5c3ef800d0f96 0x5c00a80350006 0x270c52c86328037) (w 0xbc2278aaa8047 0x20144c48918804b 0x942fd85fd0ff6 0x28241f583ef07e6)) (q (w 0x1624011847701b2 0x1f043e98a55058e 0x1f7c3e5851f0e8e 0x1f6c205800d0e52) (w 0xc00a80170036 0xf8431940158016 0x18c05a401b9386 0x560018017002a))))) (q (q (q (q (w 0x10843e680130009 0x3fa009c00b0006 0x35409b817300ca 0x4a00bc15d0a4e) (w 0x54163800d008a 0x1c00b80888027 0x1f2c0ae86470fbe 0x4c00a800301aa)) (q (w 0x4b43ca4007801a 0x36005878d0f1e 0x1c0a283cb000d 0x561e880068027) (w 0xa200bc0030f32 0x46c3df87c90f9e 0x5c540801314aa 0x9600580070176))) (q (q (w 0x1e343c787910055 0x4c52a811b07a2 0x7ac0058025000e 0x543264025800e) (w 0x9600380250053 0x2ec00b8a810c91 0x47c0284017800e 0x2ec295801901ce)) (q (w 0x660128041000e 0x1c163858701e5 0x16ac03b402b804a 0x2a5453a819d0166) (w 0x16e4320859d01fa 0x19d433b82fb05fa 0x2b42ab83b30cf2 0x23d4355898708ba)))) (q (q (q (w 0x543c6878f001a 0x12e4009802b0032 0x1c05d811b002e 0x2c205802501aa) (w 0x340148006801b 0x36001899e800f 0xc3c287d70149 0x4ea009c0030e92)) (q (w 0x4c231847701ae 0x1f0c298865f001a 0x4e00580030fbe 0x4c3db83cd0f31) (w 0x124c07540138006 0x9f41378ad5013a 0x5240ae86bb134e 0x10c00d8a871116))) (q (q (w 0x18403c80ad0012 0x118c29481530072 0x4c3e187850972 0x1c3b087df001a) (w 0x1f7c050800b0006 0xc00980070ec2 0x197c24a8140802b 0x1914296809d0dc6)) (q (w 0x18840a4815d04fa 0x118c23b80091116 0xe403c80ad0972 0x10c4001852900c2) (w 0x18403c80430d76 0x1edc29481530072 0x1f0c009800d002a 0x1c3b087df0fae))))))))) (q (q (q (q (q (w 0xad2004c00b0006 0x7416e8069029e 0x360fc857b003e 0x1e5a000c0010011) (w 0x1994000875f001a 0xc03f8009000e 0x264c1bc802c801b 0x29044e184150562)) (q (w 0x199c402863908ee 0x2e423185350cbe 0x2c001800d0196 0x36001807f00ae) (w 0x3403f80010079 0x4c415a40018006 0x7c08b82dd0116 0x1d7c0fc857b00b6))) (q (q (w 0x2400083ab000a 0x85c010400d800e 0x115c258815f0022 0x1f2c15a831f156a) (w 0x50c03c845d0262 0x137c1d780ad0276 0x20ac40289190a76 0x4f43ed85210f82)) (q (w 0x41d580050ebe 0x4600580070012 0x29c04f807d0569 0x21841bb81f7021a) (w 0x18cc5b284150d36 0x1c3af813d0022 0xeac00287b50fb6 0x2a52008c0090002)))) (q (q (q (w 0x9c3208077033a 0x155c2c083b30cea 0x191420e8b5700ce 0x4e2d684770c42) (w 0x57c0ac8a150629 0x4ac1998137010a 0x1d7c0fb831f03ba 0x2400083ab000a)) (q (w 0x4a00ac00b000e 0x28ec00a87cb08ba 0xddc01187810fa6 0x2d94430869b082a) (w 0x1f0459e82430c66 0xeac00286b90f6a 0x4400580090002 0x143a3800d0fb6))) (q (q (w 0x1e5c00080090756 0x400483ab000a 0xeac0028797079a 0x14ca006c0090002) (w 0x74c31040138af6 0xae40088b3d16f2 0x13b406a89470292 0x1ed43cb845d08ee)) (q (w 0x5843e580130fb6 0x3c29180610206 0x34003875f01ee 0x41d580050f82) (w 0x15aa005c00b0012 0x2c2be81c90806 0x18408184ed0026 0x3dc00782b902c2))))) (q (w 0x143af800d0a46 0x1c00480010756 0x1d3c002c3d10003 0x143cc4007800e) (w 0x45400340038006 0x30002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h16 h20 h28 h36 h44 h46 h58 h59 h62 h64 h79 h92 h107 h108 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721405 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1235,(R u107 Z2414 107),Z3618⟩,⟨Z290,Z1527,(R u62 Z2771 62),Z3883⟩,⟨Z722,(R Z1735 u36 36),(R u121 Z2941 121),(R Z4021 u20 20)⟩,⟨(R u85 Z1062 85),Z2031,Z3308,Z4097⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z1311 u28 28) u58 58),Z2537,Z3707⟩,⟨(R u65 Z434 65),(R u15 Z1561 15),Z2829,(R Z3943 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u107 Z1800 107),(R u121 (R u107 Z3037 107) 121),Z4039⟩,⟨(R u21 Z1085 21),(R u121 (R u107 Z2093 107) 121),Z3339,Z4118⟩⟩,⟨⟨(R u1 Z90 1),Z1378,(R Z2593 u116 116),Z3778⟩,⟨Z479,(R Z1600 u79 79),Z2875,Z3983⟩,⟨Z928,(R u101 Z1894 101),(R u62 (R u57 Z3112 57) 62),Z4059⟩,⟨(R u21 Z1142 21),(R u108 (R u107 Z2204 107) 108),Z3491,Z4145⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1488 85),Z2652,Z3860⟩,⟨(R u107 Z558 107),Z1656,(R u57 Z2925 57),Z4002⟩,⟨Z980,(R u101 Z1941 101),(R (R Z3236 u59 59) u64 64),Z4078⟩,⟨Z1202,(R u101 Z2317 101),Z3563,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1251 57),(R Z2432 u79 79),Z3635⟩,⟨(R (R Z350 u69 69) u79 79),Z1538,Z2795,Z3901⟩,⟨(R u15 Z743 15),Z1754,(R u121 Z2945 121),(R Z4026 u20 20)⟩,⟨(R u85 Z1068 85),Z2045,(R Z3316 u126 126),(R Z4103 u36 36)⟩⟩,⟨⟨(R u1 Z43 1),Z1334,Z2560,Z3713⟩,⟨(R u65 Z449 65),(R u15 Z1569 15),Z2839,Z3948⟩,⟨Z901,Z1814,(R u121 (R u107 Z3041 107) 121),Z4044⟩,⟨(R u85 Z1107 85),(R u121 Z2109 121),Z3353,Z4123⟩⟩,⟨⟨(R u1 Z103 1),(R Z1388 u92 92),(R Z2618 u59 59),Z3816⟩,⟨Z503,(R (R Z1628 u28 28) u64 64),(R Z2885 u64 64),Z3987⟩,⟨Z936,(R u101 Z1901 101),(R u121 Z3144 121),Z4064⟩,⟨(R u85 Z1159 85),(R u108 (R u107 Z2251 107) 108),Z3500,Z4150⟩⟩,⟨⟨Z177,Z1501,(R u37 (R u21 Z2716 21) 37),Z3864⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4007⟩,⟨Z988,(R u37 Z1969 37),Z3259,Z4082⟩,⟨Z1216,(R Z2376 u126 126),Z3570,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1271 121),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3651⟩,⟨Z366,(R Z1551 u126 126),Z2811,Z3907⟩,⟨Z823,Z1760,(R u121 Z2980 121),(R Z4030 u20 20)⟩,⟨Z1076,Z2053,Z3321,(R Z4108 u36 36)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1338 u92 92),(R Z2566 u58 58),Z3758⟩,⟨(R u12 Z462 12),(R u15 Z1573 15),Z2850,Z3953⟩,⟨Z920,(R u108 Z1859 108),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4049⟩,⟨(R u85 Z1111 85),(R (R Z2141 u44 44) u58 58),Z3433,Z4136⟩⟩,⟨⟨(R u65 Z125 65),(R Z1392 u92 92),(R Z2641 u116 116),Z3826⟩,⟨Z512,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2905,Z3992⟩,⟨(R Z957 u20 20),(R u37 Z1908 37),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4068⟩,⟨(R u85 Z1169 85),(R u108 (R u107 Z2257 107) 108),Z3519,Z4155⟩⟩,⟨⟨Z186,Z1511,(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨(R u15 Z622 15),(R u101 (R u65 Z1692 65) 101),(R u121 Z2933 121),Z4011⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1997 101),Z3263,Z4088⟩,⟨Z1221,Z2390,Z3578,Z1221⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1282,(R u108 Z2479 108),Z3668⟩,⟨Z401,Z1557,Z2815,Z3914⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1787 u36 36) u43 43),(R u121 Z3027 121),Z4035⟩,⟨(R u21 Z1080 21),Z2059,Z3328,(R Z4113 u36 36)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1363 u28 28) u59 59),(R Z2589 u116 116),Z3762⟩,⟨(R u12 Z473 12),Z1586,Z2859,Z3958⟩,⟨Z924,(R u101 Z1889 101),(R (R Z3100 u92 92) u116 116),Z4054⟩,⟨(R u21 Z1130 21),Z2168,Z3458,Z4141⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1452 21),(R Z2645 u116 116),Z3835⟩,⟨(R u15 (R u12 Z518 12) 15),Z1646,(R Z2910 u116 116),Z3996⟩,⟨Z969,(R u101 Z1932 101),Z3211,Z4073⟩,⟨Z1190,(R u108 (R Z2275 u76 76) 108),Z3545,Z4161⟩⟩,⟨⟨Z284,(R u62 Z1518 62),Z2765,Z3879⟩,⟨Z671,Z1712,(R u121 Z2937 121),(R Z4017 u20 20)⟩,⟨(R u21 Z1052 21),Z2019,Z3298,Z4093⟩,⟨Z1226,(R u15 Z2402 15),Z3613,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1239 57),Z2416,Z3619⟩,⟨Z293,Z1529,Z2776,Z3886⟩,⟨(R u15 Z736 15),Z1750,(R u121 Z2942 121),(R (R Z4022 u20 20) u36 36)⟩,⟨(R u85 Z1064 85),(R Z2034 u36 36),Z3310,Z4098⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1312 u28 28) u58 58),Z2541,Z3708⟩,⟨(R u65 Z441 65),Z1562,Z2830,Z3944⟩,⟨(R u85 (R u65 Z873 65) 85),Z1801,(R u121 Z3038 121),Z4041⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),Z3341,Z4119⟩⟩,⟨⟨(R u1 Z91 1),Z1381,Z2594,Z3780⟩,⟨Z491,(R Z1603 u79 79),(R Z2880 u64 64),Z3984⟩,⟨Z929,(R u101 Z1895 101),(R u57 Z3117 57),Z4060⟩,⟨(R u21 Z1144 21),(R u108 (R u107 Z2205 107) 108),Z3495,Z4147⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u85 Z1490 85),Z2658,Z3861⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1657 u92 92),(R u57 Z2926 57),Z4003⟩,⟨Z982,(R u37 Z1959 37),Z3246,(R Z4079 u36 36)⟩,⟨(R Z1205 u20 20),Z2325,Z3564,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1256,Z2435,Z3639⟩,⟨(R (R Z352 u69 69) u79 79),Z1540,(R Z2803 u126 126),Z3902⟩,⟨(R (R u15 Z749 15) u16 16),Z1755,(R u121 Z2974 121),(R Z4027 u20 20)⟩,⟨(R u85 Z1069 85),Z2049,Z3317,(R Z4105 u36 36)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1335 u92 92),(R Z2562 u58 58),Z3715⟩,⟨Z455,(R u15 Z1570 15),Z2840,(R Z3949 u36 36)⟩,⟨Z903,Z1848,Z3052,Z4045⟩,⟨(R u85 Z1108 85),Z2117,Z3375,Z4133⟩⟩,⟨⟨(R u1 Z104 1),(R Z1389 u92 92),Z2632,Z3817⟩,⟨Z504,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2888,Z3988⟩,⟨Z953,(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121),Z4065⟩,⟨(R u85 Z1166 85),(R u108 (R u107 Z2252 107) 108),Z3501,Z4151⟩⟩,⟨⟨Z179,(R u62 Z1504 62),(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u121 Z2930 121),Z4008⟩,⟨Z1016,(R u37 Z1972 37),Z3260,Z4085⟩,⟨Z1217,Z2382,Z3572,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1274 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3661⟩,⟨Z369,Z1553,Z2812,Z3910⟩,⟨(R (R Z825 u76 76) u79 79),Z1762,(R u121 Z2981 121),(R Z4031 u20 20)⟩,⟨(R u21 Z1077 21),Z2054,Z3322,(R Z4109 u36 36)⟩⟩,⟨⟨(R u65 Z65 65),Z1339,(R Z2567 u58 58),Z3759⟩,⟨(R u12 Z463 12),Z1580,Z2855,Z3954⟩,⟨Z921,(R Z1867 u116 116),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4050⟩,⟨(R u85 Z1112 85),(R (R Z2142 u46 46) u58 58),Z3434,Z4137⟩⟩,⟨⟨(R u65 Z126 65),Z1393,(R Z2642 u116 116),Z3827⟩,⟨(R u15 (R u12 Z513 12) 15),Z1636,(R Z2906 u116 116),(R Z3993 u36 36)⟩,⟨(R Z959 u20 20),(R u37 Z1909 37),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),Z4070⟩,⟨(R u85 Z1170 85),(R u108 Z2260 108),Z3521,Z4156⟩⟩,⟨⟨(R Z189 u76 76),(R u62 Z1513 62),(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨Z650,(R u101 (R u65 Z1698 65) 101),(R u121 Z2934 121),Z4012⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1999 101),Z3295,Z4089⟩,⟨Z1222,(R u15 Z2391 15),Z3579,Z1222⟩⟩⟩,⟨⟨⟨Z35,Z1288,Z2488,Z3670⟩,⟨Z402,Z1558,Z2823,Z3915⟩,⟨(R u21 (R u1 Z847 1) 21),(R u107 Z1796 107),(R u121 (R u107 Z3028 107) 121),Z4036⟩,⟨(R u21 Z1081 21),Z2064,Z3331,Z4115⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1364 u28 28) u59 59),(R Z2590 u116 116),Z3763⟩,⟨(R u12 Z474 12),Z1588,Z2862,Z3960⟩,⟨Z925,(R u101 Z1890 101),Z3105,Z4056⟩,⟨(R u21 Z1131 21),(R u108 (R u107 Z2198 107) 108),Z3467,Z4142⟩⟩,⟨⟨Z139,(R u85 Z1475 85),Z2646,Z3854⟩,⟨(R u12 Z520 12),(R Z1653 u92 92),(R Z2911 u116 116),Z3999⟩,⟨Z970,(R u101 Z1934 101),(R (R Z3232 u59 59) u64 64),Z4074⟩,⟨Z1191,Z2276,Z3546,Z4162⟩⟩,⟨⟨Z286,(R u62 Z1519 62),(R u62 Z2767 62),Z3880⟩,⟨(R (R Z694 u16 16) u46 46),Z1729,(R u121 Z2938 121),(R Z4018 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2020,Z3299,Z4094⟩,⟨Z1227,(R u107 Z2409 107),Z3614,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),(R u107 Z2420 107),Z3620⟩,⟨(R Z298 u69 69),Z1532,Z2791,Z3896⟩,⟨(R u15 Z737 15),Z1751,(R u121 Z2943 121),(R Z4023 u20 20)⟩,⟨(R u85 Z1065 85),Z2043,(R Z3311 u126 126),Z4101⟩⟩,⟨⟨(R u1 Z41 1),(R Z1313 u58 58),Z2551,Z3710⟩,⟨(R u65 Z443 65),(R u15 Z1563 15),Z2837,Z3945⟩,⟨(R u85 (R u65 Z875 65) 85),(R u107 Z1808 107),(R u121 (R u107 Z3039 107) 121),Z4042⟩,⟨(R u85 Z1104 85),(R u121 (R u107 Z2102 107) 121),Z3351,Z4120⟩⟩,⟨⟨(R u1 Z92 1),Z1384,(R Z2615 u59 59),Z3784⟩,⟨Z495,(R Z1605 u79 79),(R Z2881 u64 64),Z3985⟩,⟨Z931,(R u101 Z1896 101),(R u57 Z3118 57),Z4061⟩,⟨(R u85 Z1156 85),(R u107 Z2222 107),Z3496,Z4148⟩⟩,⟨⟨Z173,Z1496,Z2700,Z3862⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z1658 u92 92),(R u57 Z2927 57),Z4004⟩,⟨Z983,(R u37 Z1960 37),Z3252,(R Z4080 u36 36)⟩,⟨Z1213,Z2362,Z3566,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1265 121),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3644⟩,⟨Z353,Z1543,(R Z2804 u126 126),Z3905⟩,⟨Z817,Z1757,(R u121 Z2975 121),(R Z4028 u20 20)⟩,⟨(R u85 Z1073 85),Z2050,Z3318,(R Z4106 u36 36)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1336 u92 92),(R Z2563 u58 58),Z3735⟩,⟨Z459,Z1571,Z2841,Z3950⟩,⟨(R Z904 u20 20),(R u108 Z1849 108),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4046⟩,⟨(R u85 Z1109 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3380,Z4134⟩⟩,⟨⟨(R u65 Z116 65),(R Z1390 u92 92),Z2636,Z3820⟩,⟨Z505,(R (R Z1630 u16 16) u64 64),Z2889,Z3990⟩,⟨Z954,Z1905,(R Z3155 u126 126),Z4066⟩,⟨(R u85 Z1167 85),(R u108 (R u107 Z2254 107) 108),Z3505,Z4153⟩⟩,⟨⟨Z180,(R u62 Z1507 62),(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R u121 Z2931 121),Z4009⟩,⟨Z1021,(R u101 Z1987 101),Z3261,Z4086⟩,⟨Z1219,Z2385,Z3574,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1277 121),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3663⟩,⟨Z372,Z1554,Z2813,Z3911⟩,⟨Z830,Z1763,(R u121 Z2982 121),(R Z4033 u20 20)⟩,⟨(R u21 Z1078 21),Z2056,Z3325,(R Z4110 u36 36)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1340 u92 92),Z2586,Z3760⟩,⟨(R u12 Z471 12),Z1583,Z2856,Z3956⟩,⟨Z922,(R u37 Z1879 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4052⟩,⟨Z1128,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3437,Z4138⟩⟩,⟨⟨(R u65 Z128 65),Z1447,(R Z2643 u116 116),Z3829⟩,⟨(R u12 Z515 12),Z1640,(R Z2907 u116 116),(R Z3994 u36 36)⟩,⟨Z967,(R u37 Z1911 37),(R u62 (R (R Z3183 u46 46) u58 58) 62),Z4071⟩,⟨(R u85 Z1171 85),(R u108 Z2263 108),Z3524,Z4157⟩⟩,⟨⟨Z261,(R u62 Z1515 62),Z2753,Z3876⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 (R u65 Z1703 65) 101),(R u121 Z2935 121),Z4015⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z2000 101),Z3296,Z4090⟩,⟨Z1223,(R u15 Z2392 15),Z3598,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1305,(R u57 Z2490 57),Z3689⟩,⟨Z404,(R u15 Z1559 15),Z2824,Z3941⟩,⟨(R u21 (R u1 Z849 1) 21),Z1797,(R u121 Z3029 121),Z4037⟩,⟨(R u21 Z1082 21),(R u57 Z2070 57),Z3333,Z4116⟩⟩,⟨⟨Z87,(R (R Z1365 u28 28) u59 59),(R Z2591 u116 116),Z3764⟩,⟨(R u12 Z475 12),Z1592,Z2863,(R Z3981 u20 20)⟩,⟨Z926,(R u101 Z1891 101),(R u62 (R u57 Z3106 57) 62),Z4057⟩,⟨(R u21 Z1133 21),(R u108 (R u107 Z2201 107) 108),Z3488,Z4143⟩⟩,⟨⟨Z141,(R u85 Z1482 85),Z2648,Z3858⟩,⟨(R u15 Z529 15),(R Z1654 u92 92),(R u57 Z2923 57),Z4000⟩,⟨Z971,(R u101 Z1937 101),(R (R Z3233 u59 59) u64 64),Z4075⟩,⟨Z1196,(R u37 Z2291 37),Z3550,Z4164⟩⟩,⟨⟨Z287,(R u62 Z1520 62),(R u62 Z2768 62),Z3881⟩,⟨(R (R Z697 u16 16) u46 46),Z1732,(R u121 Z2939 121),(R Z4019 u20 20)⟩,⟨(R u85 Z1060 85),Z2025,Z3300,Z4095⟩,⟨Z1228,Z2411,Z3615,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1248 57),(R u107 Z2425 107),Z3632⟩,⟨Z336,Z1537,Z2792,Z3899⟩,⟨(R u15 Z740 15),Z1752,(R u121 Z2944 121),(R Z4025 u20 20)⟩,⟨(R u85 Z1066 85),Z2044,(R Z3314 u126 126),Z4102⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z1314 u28 28) u58 58),Z2553,Z3712⟩,⟨(R u65 Z447 65),(R u15 Z1565 15),Z2838,Z3946⟩,⟨Z883,(R u107 Z1811 107),(R u121 Z3040 121),Z4043⟩,⟨(R u85 Z1106 85),(R u121 (R u107 Z2106 107) 121),Z3352,Z4121⟩⟩,⟨⟨(R u1 Z102 1),Z1385,(R Z2616 u59 59),Z3810⟩,⟨Z502,Z1606,(R Z2884 u64 64),Z3986⟩,⟨Z934,(R u101 Z1898 101),(R u121 Z3143 121),Z4062⟩,⟨(R u85 Z1157 85),(R u108 (R u107 Z2250 107) 108),Z3498,Z4149⟩⟩,⟨⟨Z174,Z1500,(R u37 (R u21 Z2710 21) 37),Z3863⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1659,(R u57 Z2928 57),Z4006⟩,⟨Z985,(R u37 Z1961 37),Z3258,Z4081⟩,⟨Z1215,Z2373,Z3569,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3645⟩,⟨Z363,(R Z1550 u126 126),Z2806,(R Z3906 u36 36)⟩,⟨Z819,Z1758,(R u121 Z2976 121),(R Z4029 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2051,Z3319,(R Z4107 u36 36)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1337 u92 92),(R Z2565 u58 58),Z3756⟩,⟨(R u12 Z460 12),(R u15 Z1572 15),Z2849,Z3952⟩,⟨(R Z906 u20 20),(R u108 Z1853 108),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4047⟩,⟨(R u85 Z1110 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3432,Z4135⟩⟩,⟨⟨(R u65 Z117 65),(R Z1391 u92 92),Z2639,Z3825⟩,⟨(R Z507 u76 76),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2900,Z3991⟩,⟨Z956,(R u37 Z1906 37),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R Z4067 u36 36)⟩,⟨(R u85 Z1168 85),(R u108 (R u107 Z2255 107) 108),Z3517,Z4154⟩⟩,⟨⟨Z183,(R u62 Z1510 62),(R u101 (R u85 Z2742 85) 101),Z3873⟩,⟨(R u15 Z621 15),(R u37 (R u1 Z1678 1) 37),(R u121 Z2932 121),Z4010⟩,⟨(R Z1036 u92 92),(R u101 Z1996 101),Z3262,Z4087⟩,⟨Z1220,(R u15 Z2386 15),Z3575,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1280 121),(R u108 Z2478 108),Z3665⟩,⟨Z400,(R u15 Z1556 15),Z2814,Z3913⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R u121 Z3026 121),Z4034⟩,⟨(R u21 Z1079 21),Z2057,Z3327,(R Z4111 u36 36)⟩⟩,⟨⟨(R u65 Z69 65),Z1341,(R Z2588 u116 116),Z3761⟩,⟨(R u12 Z472 12),Z1584,Z2858,Z3957⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),(R u108 Z3090 108),(R Z4053 u36 36)⟩,⟨Z1129,(R u108 Z2158 108),Z3439,Z4140⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),(R Z2644 u116 116),Z3830⟩,⟨(R u15 (R u12 Z517 12) 15),Z1641,(R Z2908 u116 116),Z3995⟩,⟨Z968,(R u37 Z1912 37),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z4072⟩,⟨Z1182,(R u108 Z2266 108),Z3525,Z4160⟩⟩,⟨⟨(R Z270 u5 5),(R u62 Z1516 62),(R u62 Z2764 62),Z3877⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),(R u121 Z2936 121),Z4016⟩,⟨(R (R Z1041 u92 92) u116 116),Z2011,Z3297,Z4092⟩,⟨Z1225,(R u15 Z2398 15),Z3601,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1310 u28 28) u58 58),(R u121 Z2516 121),Z3694⟩,⟨Z405,Z1560,Z2826,Z3942⟩,⟨(R u85 (R u65 Z862 65) 85),(R u107 Z1799 107),(R u121 Z3036 121),(R Z4038 u36 36)⟩,⟨(R u21 Z1083 21),(R u57 Z2074 57),Z3337,Z4117⟩⟩,⟨⟨Z88,(R (R Z1366 u28 28) u59 59),Z2592,Z3776⟩,⟨Z478,Z1597,Z2871,(R Z3982 u20 20)⟩,⟨Z927,(R u101 Z1892 101),(R u62 (R u57 Z3111 57) 62),Z4058⟩,⟨(R u21 Z1140 21),(R u108 (R u107 Z2203 107) 108),Z3489,Z4144⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1487 85),Z2649,Z3859⟩,⟨(R u107 Z554 107),(R Z1655 u92 92),(R u57 Z2924 57),Z4001⟩,⟨Z972,(R u101 Z1938 101),(R (R Z3234 u59 59) u64 64),Z4076⟩,⟨Z1197,(R Z2299 u46 46),Z3557,Z4166⟩⟩,⟨⟨Z288,Z1521,(R u62 Z2770 62),Z3882⟩,⟨Z698,(R Z1734 u36 36),(R u121 Z2940 121),(R Z4020 u20 20)⟩,⟨(R u85 Z1061 85),Z2026,Z3307,Z4096⟩,⟨Z1231,(R u107 Z2413 107),Z3616,Z1231⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
