import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2695762 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126456051843126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 1695823) (lf 3113068)) (node (lf 3154255887) (lf 132503030833321) (lf 9076798002144061472918) (lf 3506485)) (node (lf 963870385950048390) (lf 12550824091) (lf 1603340847750594596) (lf 3342701)) (node (lf 53330676293657) (lf 565315) (lf 7584210991) (lf 98966515908636))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 16040845519) (lf 3187075)) (node (lf 7748434236364146507923) (lf 12282405043) (lf 1826911) (lf 3342663)) (node (lf 972865490711134356) (lf 106115557187765) (lf 13208364209366475784230) (lf 3187075)) (node (lf 811043) (lf 112163408068740) (lf 1657386792527724592) (lf 12214255651))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 132506252353681) (lf 3408153)) (node (lf 99516339658901) (lf 103915996995733) (lf 123710025195735) (lf 3539285)) (node (lf 6936696433977169445004) (lf 4362592303) (lf 132506789404841) (lf 83572547584016)) (node (lf 99517413499013) (lf 1035945575395639430) (lf 2007267) (lf 1925283))) (node (node (lf 92918464454791) (lf 11745419407) (lf 186922480205844) (lf 3227943)) (node (lf 47832446984211) (lf 105015642841239) (lf 123709622460577) (lf 3228003)) (node (lf 4362346525) (lf 1441187619047702576) (lf 7584194661) (lf 11275534360)) (node (lf 127004935774343) (lf 1925327) (lf 2023639) (lf 105565196386356)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 6375989319) (lf 25502253116)) (node (lf 6493974569610265067656) (lf 106114751733905) (lf 14564384921) (lf 3424567)) (node (lf 1261025489527685140) (lf 4362575931) (lf 130307497435301) (lf 3408241)) (node (lf 123705863938201) (lf 1614019) (lf 110620845065368920025317422) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 7583965263) (lf 3293443)) (node (lf 3556941843) (lf 12282388627) (lf 53332690001999) (lf 3457353)) (node (lf 1269787) (lf 106115557138589) (lf 127008828350631) (lf 3416479)) (node (lf 1859747) (lf 6912860231) (lf 9445818464107210014928) (lf 1597475))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 3288719375) (lf 745555) (lf 3522841)) (node (lf 810733704834072708) (lf 1098981675319574692) (lf 1843297) (lf 3473751)) (node (lf 8117414155484147122316) (lf 4228309039) (lf 15638241449) (lf 11275468816)) (node (lf 8412526040113757855906) (lf 180325276237892) (lf 2023635) (lf 12215189558))) (node (node (lf 92919001391241) (lf 1450033) (lf 1540282755446358038) (lf 3195179)) (node (lf 47832446984199) (lf 1107989974220161190) (lf 9445746397716005126304) (lf 3391845)) (node (lf 6509830169) (lf 1441187618913386528) (lf 7315693613) (lf 10201096216)) (node (lf 6715398561535624495238) (lf 1679437) (lf 16577650871) (lf 123157382692916)))) (node (node (node (node (lf 1335443) (lf 125357211287616) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 100949364644900102929432590) (lf 210014103650366)) (node (lf 7674638256168252850312) (lf 8855234388183685070992) (lf 1558297154224275482) (lf 3178813)) (node (lf 88520954929301) (lf 35738221977629) (lf 9003056068993060733092) (lf 3539313)) (node (lf 106113677861009) (lf 1613893) (lf 1080995317913600174) (lf 126454307012636))) (node (node (node (lf 13221601413) (lf 16107044931) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 7584096337) (lf 3416479)) (node (lf 3556974613) (lf 33538661834773) (lf 794719) (lf 3293515)) (node (lf 10404369013426366930962) (lf 864795044787617948) (lf 8781695141208057757862) (lf 3539325)) (node (lf 10773132750418740527108) (lf 56630687883271) (lf 9445818464106941382832) (lf 15033172003))) (node (node (node (lf 13355901063) (lf 131956697071716) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 14698602707) (lf 3522845)) (node (lf 47830433718291) (lf 1098981675319459988) (lf 1585320401457250336) (lf 3318163)) (node (lf 6375858209) (lf 106115691372719) (lf 893035) (lf 13087408144)) (node (lf 56628540203047) (lf 180325276221448) (lf 1859795) (lf 14362673238))) (node (node (lf 42333143965709) (lf 11216124826914795126800) (lf 119311441748167) (lf 3457327)) (node (lf 118207768879239) (lf 9076653868811560468630) (lf 6913040483) (lf 3359079)) (node (lf 18143888220177) (lf 141300197728433) (lf 132507057627309) (lf 125354526933016)) (node (lf 92919941079177) (lf 14027432133) (lf 1153056760913527000) (lf 15772057652)))) (node (node (node (node (lf 1409359877) (lf 131954281152576) (lf 1409359877) (lf 1409359877)) (lf 1532067) (lf 14027448463) (lf 17248821441)) (node (lf 10134659219) (lf 3959857203) (lf 123709890977949) (lf 3440961)) (node (lf 119307280507017) (lf 4094074925) (lf 61029808365607) (lf 3506547)) (node (lf 1335331) (lf 565253) (lf 62129856946225) (lf 1376291))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 132506252353743) (lf 3383707)) (node (lf 86321931657363) (lf 1387137825643986964) (lf 6376054863) (lf 3391829)) (node (lf 33537319477269) (lf 4362592315) (lf 132506789404901) (lf 3441023)) (node (lf 125905692598437) (lf 127007486173319) (lf 679987) (lf 15435874339))) (node (node (node (lf 1677795335) (lf 16107044971) (lf 1677795335) (lf 1677795335)) (lf 11879702695) (lf 22817685572) (lf 3178789)) (node (lf 30238247673863) (lf 1396146124410372118) (lf 123710025179297) (lf 3473761)) (node (lf 10551960982613844475918) (lf 105015844192430) (lf 1958123) (lf 131951059927056)) (node (lf 100617059377319) (lf 1794253) (lf 2007269) (lf 1376363))) (node (node (lf 112710479126669) (lf 106114751783057) (lf 9076798002144061571270) (lf 3375413)) (node (lf 819738705199775878) (lf 12685107355) (lf 1876069) (lf 3506535)) (node (lf 53328528777233) (lf 1153027620231151776) (lf 1957999) (lf 131951596797976)) (node (lf 128104984289445) (lf 13758931085) (lf 140753999036632) (lf 13087719478))))) (node (node (node (node (node (lf 1106053) (lf 12214689846) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 5436465223) (lf 25502253116)) (node (lf 5301739535) (lf 106114751766673) (lf 9076798001593970114710) (lf 3522869)) (node (lf 1253401) (lf 16845856923) (lf 1603336999258325028) (lf 3211631)) (node (lf 53330676293649) (lf 581699) (lf 7449927759) (lf 100066027552796))) (node (node (node (lf 4630814725) (lf 15301640259) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 16040714383) (lf 3195139)) (node (lf 1220629) (lf 12550840499) (lf 53332690034775) (lf 3375433)) (node (lf 972861642219094152) (lf 106115557187741) (lf 1612345298024710182) (lf 3219847)) (node (lf 1351843) (lf 125357547602052) (lf 141303419363565) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 1080987069898670284) (lf 3424537)) (node (lf 99516071190661) (lf 99517816152213) (lf 123710025162959) (lf 3359063)) (node (lf 8117288054694580748428) (lf 532543) (lf 15638257833) (lf 85771570872336)) (node (lf 125906229502117) (lf 5436399685) (lf 2007251) (lf 16107044899))) (node (node (lf 92919001325703) (lf 16040452263) (lf 22817570836) (lf 3309863)) (node (lf 3691175943) (lf 100617327796375) (lf 141302345441441) (lf 3309923)) (node (lf 6509830173) (lf 1441187619047702560) (lf 7584194637) (lf 98966247473176)) (node (lf 127005875364007) (lf 1794243) (lf 2023607) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 7449731143) (lf 25636487262)) (node (lf 7674566190327676371080) (lf 132504104607913) (lf 15101272217) (lf 3473719)) (node (lf 1261021641035644936) (lf 4094124085) (lf 9003074085041039229124) (lf 3441009)) (node (lf 106113677893777) (lf 1630403) (lf 132507192058063) (lf 117658213859356))) (node (node (node (lf 13221568645) (lf 1925187) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 6510223437) (lf 3326211)) (node (lf 29139004497941) (lf 12550824083) (lf 6510338135) (lf 3490121)) (node (lf 1946378259) (lf 106115557073053) (lf 131407143297191) (lf 3441021)) (node (lf 1351717) (lf 6912925767) (lf 9445818464107210014896) (lf 1335363))) (node (node (node (lf 13355786375) (lf 126459138850916) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 679955) (lf 3244315)) (node (lf 1237015) (lf 1098981675319574676) (lf 193520556818512) (lf 3490135)) (node (lf 8117414157133615890572) (lf 516151) (lf 16175145129) (lf 98965710602256)) (node (lf 8412490009117514285188) (lf 1477224662940811272) (lf 2023603) (lf 12886278208))) (node (node (lf 684626317392527492) (lf 62126769446959) (lf 1540278906820018198) (lf 3244331)) (node (lf 100615582834835) (lf 1107989974220161174) (lf 9445746397715736690848) (lf 3424613)) (node (lf 4362346513) (lf 141300197744829) (lf 110016382146554406048989228) (lf 13087473688)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 17249001689) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 14027448519) (lf 210014103650366)) (node (lf 7674638256168252833928) (lf 8855301943827497320592) (lf 14967087323) (lf 3350935)) (node (lf 84122774184073) (lf 4362575925) (lf 9003074083391570215076) (lf 3359091)) (node (lf 123705863905425) (lf 630853) (lf 1076488969238724782) (lf 10469859356))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 6510223377) (lf 3449251)) (node (lf 1946329093) (lf 33538661720085) (lf 6376087639) (lf 3342667)) (node (lf 119859250946194) (lf 851282596235411612) (lf 9076843046387410583718) (lf 3359103)) (node (lf 10773348923200854310916) (lf 98531217821735768159698950) (lf 9445818463007429755056) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 15435915366) (lf 13356032135) (lf 13356032135)) (lf 4228243471) (lf 14430134419) (lf 3408159)) (node (lf 1677910023) (lf 1499191) (lf 1585320401457250336) (lf 3375457)) (node (lf 6375858199) (lf 105565935583414) (lf 909419) (lf 117657408552976)) (node (lf 56628540137479) (lf 12175328519692063703106) (lf 1859763) (lf 15033761888))) (node (node (lf 9887797121270329483268) (lf 106114751783081) (lf 119311441748119) (lf 3178801)) (node (lf 118209782161559) (lf 1531963) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 35736342732825) (lf 141300197728417) (lf 130307497500845) (lf 126454038577176)) (node (lf 97318121824393) (lf 15906513101) (lf 140753999134952) (lf 131953475846196)))) (node (node (node (node (lf 2483101701) (lf 14362001475) (lf 2483101701) (lf 2483101701)) (lf 1925307) (lf 14966972615) (lf 141303419248833)) (node (lf 14161191059) (lf 3557187603) (lf 123709890863261) (lf 3506497)) (node (lf 119307280490633) (lf 4094074909) (lf 61029808136231) (lf 3539315)) (node (lf 303139) (lf 6778560517) (lf 1657386792662171728) (lf 1376419))) (node (node (node (lf 1543577607) (lf 14362173526) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 123709085573265) (lf 3178765)) (node (lf 99516071190675) (lf 11363464594523139899412) (lf 6376054863) (lf 3424597)) (node (lf 10478020867438799962132) (lf 35738356211759) (lf 15638257893) (lf 3473791)) (node (lf 99517145063557) (lf 127008023044231) (lf 203416228479026) (lf 15436374118))) (node (node (node (lf 1677795333) (lf 16108052592) (lf 1677795333) (lf 1677795333)) (lf 12819243183) (lf 186922480205844) (lf 3227941)) (node (lf 47830433718279) (lf 1396149973036613654) (lf 141302345490593) (lf 3490145)) (node (lf 1318945) (lf 1581121) (lf 1925347) (lf 85772107743256)) (node (lf 127005338443943) (lf 1925325) (lf 2007221) (lf 1925288))) (node (node (lf 112710479093893) (lf 132504104607919) (lf 8191327264458147414166) (lf 3391797)) (node (lf 963853893275631750) (lf 16845873339) (lf 59930162520101) (lf 3539303)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 7584211047) (lf 10469269532)) (node (lf 128104447385737) (lf 15906611405) (lf 140753864818904) (lf 117659958689846))))) (node (node (node (node (node (lf 1204357) (lf 15772074038) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 6376005711) (lf 3113020)) (node (lf 113261375774854) (lf 132504104607917) (lf 15101272279) (lf 3359031)) (node (lf 18143619768341) (lf 9224227824150620029082) (lf 13134568224772871192612) (lf 3342703)) (node (lf 88521223381137) (lf 680003) (lf 7449927727) (lf 105563585773596))) (node (node (node (lf 78582687194285503361908741) (lf 15302418532) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315267629) (lf 1712209) (lf 3227907)) (node (lf 1677893651) (lf 12148170899) (lf 6510338139) (lf 3408201)) (node (lf 972865490711134344) (lf 103916399665309) (lf 1612349146650951718) (lf 3375485)) (node (lf 1368227) (lf 1630279) (lf 141303419363505) (lf 12885426211))) (node (node (node (lf 9597689991) (lf 15033262176) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 1728595) (lf 3473689)) (node (lf 99516339626117) (lf 103915996881045) (lf 123160269373646) (lf 3408215)) (node (lf 8117414157133615939732) (lf 4228341815) (lf 16175145189) (lf 9663963152)) (node (lf 125906229436549) (lf 4765294601) (lf 2007219) (lf 16107462768))) (node (node (lf 84122371432581) (lf 16040583343) (lf 1761367) (lf 3326247)) (node (lf 5838659591) (lf 105015642742935) (lf 8302034753247350751392) (lf 3342691)) (node (lf 2214797329) (lf 11806208975238779502624) (lf 7584194605) (lf 100065759117336)) (node (lf 127005338427527) (lf 1925339) (lf 16577781975) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 7449862223) (lf 25636487230)) (node (lf 7674638247921714299016) (lf 132503030800529) (lf 123159866687640) (lf 3506487)) (node (lf 1261025489527685128) (lf 4094124061) (lf 9003074085041039229092) (lf 3457393)) (node (lf 123705863938193) (lf 1728707) (lf 132507192058031) (lf 123155772080156))) (node (node (node (lf 10000375941) (lf 1597547) (lf 10000375941) (lf 10000375941)) (lf 7315234829) (lf 7583965261) (lf 3350935)) (node (lf 1946361877) (lf 6863008549520194945170) (lf 6510338135) (lf 3162443)) (node (lf 3959660571) (lf 103915996946589) (lf 9076870068535266394310) (lf 3473789)) (node (lf 55528894341157) (lf 5839052807) (lf 8892402629997261095088) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 15301697636) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 6107619411) (lf 3391773)) (node (lf 1677910035) (lf 1098977826827436180) (lf 1585320401457250336) (lf 3539287)) (node (lf 4228128791) (lf 516143) (lf 1080992019110461608) (lf 100065222246416)) (node (lf 8412526040113556504708) (lf 180324605132808) (lf 2056403) (lf 1376323))) (node (node (lf 1155085) (lf 62126769446957) (lf 1540282755446259734) (lf 3309867)) (node (lf 118207768879251) (lf 1107986125593821334) (lf 9445746396616225063072) (lf 3457381)) (node (lf 6509830161) (lf 141300197744817) (lf 132507057823949) (lf 117657945423896)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 17248985305) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 12885778496) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 14966989007) (lf 17248952545)) (node (lf 1543675923) (lf 1466419) (lf 14832853147) (lf 3375425)) (node (lf 119307280507029) (lf 4362575917) (lf 9003074085041038983332) (lf 3391859)) (node (lf 123708011454617) (lf 6778626117) (lf 1974385) (lf 15771861020))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 7583965201) (lf 3514795)) (node (lf 3557007381) (lf 1387141674136125476) (lf 6376087639) (lf 3359055)) (node (lf 1286173) (lf 1564735) (lf 9076870068535266164902) (lf 3383707)) (node (lf 99517413531813) (lf 127008023109831) (lf 811091) (lf 15301640227))) (node (node (node (lf 1122313) (lf 15772467302) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 981902380672499858) (lf 3440927)) (node (lf 3691192343) (lf 1396149973036711974) (lf 193520556703776) (lf 3408225)) (node (lf 10551960982613844508694) (lf 105565935583406) (lf 876643) (lf 123154966773776)) (node (lf 10846928735012479320070) (lf 1695949) (lf 1728691) (lf 15302197348))) (node (node (lf 86321394720901) (lf 97318524493969) (lf 119311441649815) (lf 3211569)) (node (lf 118209782145171) (lf 4228358203) (lf 15504023779) (lf 3424615)) (node (lf 53328528777241) (lf 869299194305052832) (lf 1080994218401956012) (lf 10201423896)) (node (lf 128104984289447) (lf 14832738501) (lf 140753999134936) (lf 105565330604086)))) (node (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 16040714439) (lf 141303352131776)) (node (lf 10403111059) (lf 3959873587) (lf 123160135155916) (lf 3522881)) (node (lf 119307817394313) (lf 4094009373) (lf 1612349146651181126) (lf 3252619)) (node (lf 319523) (lf 6778626117) (lf 1657386792662171696) (lf 12080021539))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 132506252353741) (lf 3244301)) (node (lf 99516339626131) (lf 1387141674136010772) (lf 778327) (lf 3473749)) (node (lf 10478020867438799912972) (lf 4362592311) (lf 128108608659625) (lf 3506559)) (node (lf 125906229469349) (lf 963883583311200390) (lf 2023669) (lf 1925155))) (node (node (lf 1677860873) (lf 16040468655) (lf 22817685524) (lf 3309861)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 123709890961617) (lf 3514795)) (node (lf 2214830105) (lf 35738356260913) (lf 2056427) (lf 10200834072)) (node (lf 100616656707719) (lf 1695939) (lf 16443547829) (lf 16107503728))) (node (node (lf 918828891648401540) (lf 106114751766697) (lf 9076798002144061571222) (lf 3424565)) (node (lf 963870386017198226) (lf 12819325083) (lf 55531981545509) (lf 3178861)) (node (lf 35736342700049) (lf 1153027620096835744) (lf 62129856897103) (lf 10940022812)) (node (lf 792726454291169416) (lf 14832738445) (lf 16846119099) (lf 123157516910646))))) (node (node (node (node (node (lf 1335429) (lf 131953610063926) (lf 1335429) (lf 1335429)) (lf 876591) (lf 7449747535) (lf 25502253116)) (node (lf 97316510998665) (lf 132503030833297) (lf 123709622509721) (lf 3408183)) (node (lf 10330320810210796666888) (lf 1548349) (lf 1603340847750348836) (lf 3375473)) (node (lf 106113677893785) (lf 811075) (lf 7449731119) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 15435874371) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 6510223439) (lf 3252619)) (node (lf 1946329107) (lf 12550856883) (lf 6510338139) (lf 3424585)) (node (lf 972865490711117960) (lf 106115557138605) (lf 128108608413863) (lf 3391869)) (node (lf 1466531) (lf 5839118407) (lf 141303419347121) (lf 12886237248))) (node (node (node (lf 10134560903) (lf 15772418144) (lf 10134560903) (lf 10134560903)) (lf 4228259887) (lf 712787) (lf 3490073)) (node (lf 702645114753925252) (lf 846776247694688404) (lf 122610177982670) (lf 3424599)) (node (lf 8117414157133615939724) (lf 516155) (lf 132506789388457) (lf 10939924496)) (node (lf 6641602578041397330052) (lf 5436399625) (lf 2023651) (lf 12080971828))) (node (node (lf 92919001325701) (lf 16040452239) (lf 1540282755446358086) (lf 3162411)) (node (lf 5838921751) (lf 855784546461073558) (lf 9445746397716005191840) (lf 3375461)) (node (lf 4362346521) (lf 1441187619047604256) (lf 7315693645) (lf 105563317338136)) (node (lf 127005875298439) (lf 1053962173398220994) (lf 16577781943) (lf 117659824472116)))) (node (node (node (node (lf 1597575) (lf 123158187999296) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 7449731087) (lf 25636356158)) (node (lf 7674638256168252850316) (lf 132504104607889) (lf 6376087635) (lf 3522871)) (node (lf 1261025489527668744) (lf 35738221977645) (lf 8707908163813707907236) (lf 3482023)) (node (lf 123708011454621) (lf 1859779) (lf 131407143362735) (lf 125354795368476))) (node (node (node (lf 11074117765) (lf 1925315) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 62128917192781) (lf 3375365)) (node (lf 1677893637) (lf 1482805) (lf 6510338127) (lf 3244363)) (node (lf 6107144219) (lf 864795044787683500) (lf 9076870068535266394278) (lf 3506557)) (node (lf 55528894275589) (lf 6912794631) (lf 9445818464107209818288) (lf 14362632278))) (node (node (node (lf 11208417415) (lf 15772450916) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 5839151123) (lf 3440925)) (node (lf 30238247673875) (lf 9002857884217955877012) (lf 193520556818464) (lf 3391835)) (node (lf 6375612439) (lf 106115691405495) (lf 1925227) (lf 105562780467216)) (node (lf 1368103) (lf 180325276237832) (lf 2056371) (lf 1597608))) (node (node (lf 24740957921293) (lf 62126769446929) (lf 12617996332616565440534) (lf 3326251)) (node (lf 100615582834823) (lf 1107989974220062870) (lf 1859683) (lf 3506533)) (node (lf 6510092321) (lf 141300197744801) (lf 132507057823917) (lf 123155503644696)) (node (lf 97318121824421) (lf 7315496973) (lf 17248887001) (lf 12080472116)))) (node (node (node (node (lf 1089541) (lf 15772155968) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 16040730831) (lf 17248952513)) (node (lf 5570207763) (lf 3691421747) (lf 9224371956933029675162) (lf 3408193)) (node (lf 119307817394327) (lf 4362575901) (lf 1892455) (lf 3424627)) (node (lf 123708011454609) (lf 827461) (lf 62129856946257) (lf 131951865233436))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 62128917192721) (lf 3547567)) (node (lf 3556941829) (lf 1387141674136125460) (lf 778331) (lf 3375445)) (node (lf 33537051025429) (lf 35738356244535) (lf 9076870067985174806694) (lf 3408255)) (node (lf 95119098552453) (lf 118211393151111) (lf 811059) (lf 15302156388))) (node (node (node (lf 1140924423) (lf 131956831289446) (lf 1140924423) (lf 1140924423)) (lf 91277957943850287122137102) (lf 5570600981) (lf 3522847)) (node (lf 5838675991) (lf 1396149973036711958) (lf 123710025179345) (lf 3440993)) (node (lf 10551960982613844508686) (lf 105565935550638) (lf 1941739) (lf 15771762704)) (node (lf 10847144907794593103878) (lf 1679555) (lf 9224480056518695862450) (lf 15436415078))) (node (node (lf 95118293082253) (lf 132503030849705) (lf 118211661586583) (lf 3309873)) (node (lf 118209782145159) (lf 12819341499) (lf 8634112179769926238370) (lf 3457383)) (node (lf 35736342732817) (lf 1153027620231151792) (lf 1067481769849749676) (lf 15771828248)) (node (lf 128104447402121) (lf 15906480325) (lf 135256306680024) (lf 12214362166)))) (node (node (node (node (lf 2483134469) (lf 15033172035) (lf 2483134469) (lf 2483134469)) (lf 1417261) (lf 13893165199) (lf 3162371)) (node (lf 14161207443) (lf 3691405331) (lf 121510666272924) (lf 3547567)) (node (lf 720660063086346376) (lf 95507501207548606221221916) (lf 1612349146651181094) (lf 3449251)) (node (lf 417827) (lf 125907840311429) (lf 1657386792661942320) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 131955757547606) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 123709085556881) (lf 3375385)) (node (lf 86321931657349) (lf 103915996995749) (lf 778319) (lf 3490133)) (node (lf 88521223397525) (lf 4362592311) (lf 16175145191) (lf 3539327)) (node (lf 125905424130181) (lf 1035941177349128326) (lf 2056437) (lf 1335403))) (node (node (lf 84122371432583) (lf 12819226791) (lf 186922480205844) (lf 3211559)) (node (lf 5838659603) (lf 105015642841255) (lf 141302345474265) (lf 3539297)) (node (lf 2214830097) (lf 35738356260897) (lf 1941613) (lf 10939990040)) (node (lf 127005875314855) (lf 1794255) (lf 2023655) (lf 100067638165556))) (node (node (lf 1140973575) (lf 97318390276241) (lf 9076770979996205891734) (lf 3473717)) (node (lf 963870386017198214) (lf 16845889723) (lf 1603340847750594628) (lf 3309933)) (node (lf 53328528744465) (lf 1597507) (lf 7584211023) (lf 11275567132)) (node (lf 1044931881915957412) (lf 15906480269) (lf 138004414546106) (lf 125356540198966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba42ec3ab08cd 0x1b5a173c2e70b96 0xb42177c6430e3e 0xbaa163c2c70b8a) (w 0x6ec163485f8542 0xd2c3074861818a 0x2196223846890c7 0x219e319872b0c01)) (q (w 0xe5c28388698dd6 0x1ca4374486b8ac2 0xada437c70910db 0xb2a438c2970162) (w 0x1cd436148738652 0x1a1243bc6a310eb 0x21ee31f88798e6a 0x2c414b810905ae))) (q (q (w 0x21fe258886290fb 0x1b54440c7290e4d 0x133c442c6011107 0x1452444c567110f) (w 0x6ca287c50f0b82 0x430f86210cb2 0x172c2e9852e8a2b 0x223606e81089117)) (q (w 0x4ca447c57b0c19 0x22460a1814b05f2 0x183a449c8750c7d 0x1b1c44ac6330e72) (w 0x22662dc8468912f 0x39c44dc29705ad 0x227e223845c913b 0x228605d80c30029)))) (q (q (q (w 0x1c94451c7350e65 0x1814453c60f114b 0x11aa455c4bd1153 0x11a2456c44701ce) (w 0x111c07384bd112e 0x11ec2e48480915f 0x12062de82ca88f7 0x1804458c8810e11)) (q (w 0x2ac15b48b38b36 0x22de278851c916b 0x1ada326c7290c99 0x116c45cc6c30e6a) (w 0x16ea22dc44708ce 0x1a5a389c6390e26 0x16f42fc48bb8e52 0x1cd436945fb8bf6))) (q (q (w 0x134c45fc733117b 0x230e38f867c9183 0x231637b870f0d91 0x140a463c8790cf1) (w 0x1ca435c48c98b6a 0xae2466c6d51197 0x1b0a467c6310cf6 0x1b5426a48bd917a)) (q (w 0x234e35c863111a3 0x184246ac8bd08cd 0x1b6a46bc6390e66 0x22ec33d48d98dba) (w 0x237638f86ba91b7 0x237e09e84610c9e 0x872470c1bd0a21 0x68c0da81bd109e))))) (q (q (q (q (w 0x239619f860e91c7 0xd9a473c7350d29 0x23a639986390d2a 0x1a52475c7350e49) (w 0xd9c16a88ed90f2 0x23c60da821c91df 0xb52479c27d0439 0xdf2127c253049e)) (q (w 0xa5c15c42538516 0x23de39a870691eb 0x16aa47cc5e30bed 0x1ca438448fb8516) (w 0x19b436886b091fb 0x17d247fc20907a6 0x77417649018bc2 0x24162f185f49207))) (q (q (w 0xb2a483c5db0f8d 0x103c3054909854a 0x242e1458376881f 0x19be104862d0cdd) (w 0x218a486c5c308fd 0x1842487c4d1117e 0x171417649118af6 0x245615082ca9227)) (q (w 0x19ea48bc22f0439 0x1b74340467b8e52 0x1c3c35e49198d7e 0x140c22f891b8dda) (w 0x77c2f38534923b 0x24860ec82e6923f 0x1182473c8e70e65 0x249615d89238b72)))) (q (q (q (w 0x1afa493c8d308c5 0x6543f046bf8dba 0x65440649298fd2 0xa2c102492b906a) (w 0x6240c3880e925b 0x68c0d28200925f 0x24ce39a86f09263 0x175417649358dce)) (q (w 0x19b410449378b92 0x23de47b87328cdb 0x23dc30649398b3e 0x24f60f082029277) (w 0x223a49fc28b06f5 0x30409348e991d2 0x17a41764941830e 0x250e0d281a70f46))) (q (q (w 0x1caa4a2c8ed06c5 0x1c7c39548c39186 0x25264618604928f 0x16824a5c1df0fa1) (w 0x15dc2d6494d8e12 0xb5443c8724929f 0xb524a8c33f0c0a 0x9641ba4953867e)) (q (w 0x2e400a495584be 0x251416a4957817e 0x14343b84945867e 0x1c9a4acc55f0ac2) (w 0x256e1b188bb9176 0x49a4aec31312a1 0xfdc2ba495f817e 0x17f62fe85d692c3)))))) (q (q (q (q (q (w 0x225616a88950d11 0x1b1a4b1c33f0956 0x259e39c89658e3e 0x16e4472896988ce) (w 0xd9a4b1c4ab12c6 0x1a9a4b5c16f0686 0x1b5e36b896d8e3e 0x1ce44b7c71f0d11)) (q (w 0x25ce38e862492e3 0x21fa4bac0010cd6 0x8ec2ba49778e66 0x8124bcc50b0a22) (w 0x25ee2ba82350476 0x1aba4bbc63912ed 0x25ce1e9800112e6 0x175c17582ff0bfd))) (q (q (w 0x2214265497d8552 0x25fe3938604910b 0x39c3b249818c62 0x261644186049307) (w 0x23c4166498789aa 0x1d940ef876091e3 0x262e15082cc9313 0x1b0c4c6c4ab08cd)) (q (w 0x11644c7c6b70c72 0x17643b883971323 0x1ca43524993888e 0x264c2fb49958d72) (w 0x177c1d28465091a 0xd9a4c9c5270992 0xc1c1654997867e 0x266e2db82d49333)))) (q (q (q (w 0x2124cec29705a9 0x22fc307426184c2 0x18ae316862a933f 0x1ab2316c2a50141) (w 0x18ee1e9863b0e42 0xe441cb88e10ee1 0x8d42d3896091c3 0x6f428682050a22)) (q (w 0x185c4ae876692c3 0x56c493495d852e 0x2841ba89a18146 0xbfc18182fb0c3a) (w 0x11c423a82ab0bae 0x6fc2fb89a3802a 0xfdc10e851103de 0x13241c5897b0ae6))) (q (q (w 0x8722b9c053034a 0x6e40df85f71346 0x25742b9850d03de 0x13241c589610ec6) (w 0x1ddc02981cf034a 0xbec16445738eca 0xa0410e82a30bae 0x56c46849a3840a)) (q (w 0x187439383750c62 0x175c17f82fb0c02 0x87400a84710556 0x6e40df855f0bee) (w 0x1dc4288850b03de 0x13241c58391072e 0xaae3bb8053034a 0x15840f885730ee1))))) (q (q (q (q (w 0x18c4393860112b2 0x1de415583c90d4a 0x16e416a41f1874a 0x1a1435c82ab88b2) (w 0x1a8c35286390c62 0x1d8c19f88e10792 0x7c430b895d0ece 0x7c63b281cf074a)) (q (w 0x11642b9c5b509fd 0x1ba631886b90dd2 0x1de41e485610d4a 0x1d8c3b8895d072e) (w 0xe940f885db0bb2 0x1c920f8c765039e 0x256630088e192ee 0x1d0414685ad0abe))) (q (q (w 0x109421884330ef2 0x77c0ed876503e2 0x14a429585270bbe 0x2f400a41f18eda) (w 0x1d6c15082cb018a 0xc1c18983170ec6 0x1ce42c4860c92bb 0xb5425786890c66)) (q (w 0x23642654689912a 0x21fc25889a58e7a 0x264c0f88760934f 0x180443a872483e3) (w 0x18042cb860a9327 0x1b4c39287390996 0x1b0c36386390c66 0x1b7436549a988ce)))) (q (q (q (w 0x24224d6c68d1357 0x218400a8909817a 0x26c6153821c935f 0x133c302835f0c1d) (w 0x18cc36987250e72 0x119c36186c70c72 0x26724d9c44706bf 0x2d422e49b5867e)) (q (w 0x26e62d48778936f 0x17ca4ddc5db0be5 0x26fe29389bd8bbe 0xd2c44a49c183e2) (w 0x10c426949c38962 0x271e44184d4938b 0xc4c0e789511311 0x18cc35d84590b72))) (q (q (w 0x272618986050e56 0x1d840ef887f0ec9 0x272e39286390e66 0x8744e6c34f06f1) (w 0x964145828503d2 0x157c2b087790b56 0x6943028601060e 0x149c02989cb0eee)) (q (w 0x27243b381f10a56 0x1d8c2ec8771072e 0x26e24e5c9c10bb6 0x180421284310abe) (w 0x18cc36a872b09aa 0x26e635c86bb0c62 0x1d0421989a71311 0x118c05a875b0316))))))) (q (q (q (q (q (q (w 0x1d9c4e5815b1372 0x1d8c3b883971392 0x149c4e085db0bb2 0x133a0f8c1f10a56) (w 0xe5c408474191aa 0x26261c583bc91ab 0x26e63ff8561100d 0x18124e0c44708cd)) (q (w 0x10c426a495b92b6 0x272e4c284ce9393 0x273e2d882350b51 0x15da4e8c9ad08d9) (w 0x180a4e7c5a9139e 0xc4c4a249d39176 0x180a4eac2970302 0x1b7435549d78aca))) (q (q (w 0x27662cc86028d57 0x270a324c6370c91 0xe5c23149c3852e 0x277647d89b893b7) (w 0x157c2b088fb0fe5 0x277e0c0899691f7 0x1d2c02e83970795 0x1fcc2d4828d084a)) (q (w 0x2384300855f0ac2 0x16ac3f948e1874a 0x25644f0c55f0ac2 0x1f7c295852711c2) (w 0x1162470c5db03be 0x1a9c4704959872e 0x1f8413489de91c3 0x1cac30088fb13c2)))) (q (q (q (w 0x2b43c048fb8d32 0x23ec31988e093bf 0x14ac29385db0fbe 0x149c2ef85f303be) (w 0x23ee2ec85f291c3 0x238429385df0fd6 0x278646e872a91c3 0xe4430089e388c6)) (q (w 0x279628685110abe 0x1ffc39786bf13b5 0x2c418989d50c0a 0x279e4ed87fe93ab) (w 0x188432c83970365 0xb6406c80010c3e 0xc640cd802313ce 0x16e422582b70572))) (q (q (w 0x1aec231845d0702 0x18e431986850cfa 0x19f605887250e56 0x27a631386250001) (w 0x1fd24f5c1cf1385 0x18042af89eb13ba 0x149c0e789d50cfa 0x26fc2ec81df0a56)) (q (w 0x149c2ef89bb11c2 0x26fe2ec89e491c3 0x16e431986bb08b9 0x252430282b70e56) (w 0x27762ec850a93ab 0xf2e23189950795 0x263e223898f08b9 0x27b612f825906ed))))) (q (q (q (q (w 0xf244f7c4250b51 0x18042af85610fba 0x18c431986a50e56 0xe5c23186b90d76) (w 0x27c60d589bf0faa 0x10943a4817f09a9 0x1f2c2d585a9051e 0x181430083130abe)) (q (w 0x18c431986d50e56 0x118c3ee86b90d76 0x16a6058839710d6 0x27c42d488fb0fa9) (w 0x149c2ef83a50162 0x7c447085290a56 0x27c621289a68b53 0x16ac2d883f30aed))) (q (q (w 0x177c48385f287e7 0x16a40f888e10a4e 0x238618386048b53 0x18cc34286bb0555) (w 0xaae392872b0c72 0x16b401b83f10741 0x11442fe49f38a1a 0x15b410e83e70bfb)) (q (w 0x1faa4fac5570ade 0xc4c4ea49f7872e 0x1f1c4fdc0b113f3 0x27fe337870493fb) (w 0x251434483150612 0x1e643ec87c9067e 0x10942af85ac8d13 0x1cac500c4d50c02)))) (q (q (q (w 0x1aec31886330daa 0x16e43444a038d72 0x1c94500468988b2 0x1c8c3114a058da6) (w 0x154c2c480010e06 0x18340cf80d9095e 0x1c0e16a82db11ca 0x1802503c3970ffd)) (q (w 0xf4c3938a0987da 0x189c34b86af0c62 0x161c31284a506ce 0x183430782070496) (w 0x2bc39987030002 0x280c502845d0c72 0x3641c085950302 0x16e40cf82db019e))) (q (q (w 0x28c4cc420785aa 0x27dc22e86050bb6 0x18c428786b90e4e 0xd9c0f4869703de) (w 0x81c13482590b4e 0x69416a82950b72 0xd6c30e8181039e 0xb4c4fd83910992)) (q (w 0x28141348366840f 0xe5c2b545878d2a 0xf4c35686210dfa 0x15441f684a5095e) (w 0x181430084cf062a 0x18c431a87270db6 0xe041b386970d36 0x1c9c36d8a0087db)))))) (q (q (q (q (q (w 0x1a5c34d86310c6a 0x5405e877e8c4b 0xa8416582c90066 0x281c0ef86278bb6) (w 0x1e0a31ac1a513ee 0x71431380151212 0x1f1a313c5d9037a 0x189c356c7df03be)) (q (w 0xc5c31a85d90a22 0x9a43128363060e 0x18e4342820707da 0x6040d285170b0e) (w 0x13241ad861d0b2a 0xbaa103c9fb0722 0xfb60d281e31362 0xfb43ef81bd0f91))) (q (q (w 0x17dc288855708ea 0x177c2ec89dd0ade 0x18961c885290a4e 0x176c42f84750bed) (w 0xcfc31289f7140e 0xe2c4fd8207066a 0x14ac29380530bbe 0x13241ad861d0a52)) (q (w 0x18961cb87d4840f 0x27d2313ca0703be 0x6940f183ed05be 0x1f7a31ac5570ade) (w 0x87423182a30162 0x169c2b789f51406 0x7bc4f946db900a 0x76c36d89dd0a1a)))) (q (q (q (w 0x1b6e2ec81a50bbe 0x1c0e2ec89f313b9 0x149c1c586db0f91 0x1b6e1da85290a56) (w 0x1c0c12c81ef03d1 0xaac300855f0a1a 0x6941c586db067e 0x14ac2938053039e)) (q (w 0xd6c30e81810a52 0x25f236dc5d90992 0x541d083d907b6 0x1c0e4ee850d006e) (w 0x11d423886db0c6a 0x177c1c585d90bee 0x14a42938053034a 0x13241ad861d076a))) (q (q (w 0x24543e34635840e 0x18c43938605060e 0x109405884d50daa 0x1b6e50185ad08c6) (w 0x217c2ae82ff0439 0x7260e482a10bae 0x1b6c4bec0a308c5 0x8bc0e446db9406)) (q (w 0x266615082c88393 0x181418984330e95 0x118c35d86330e56 0x2c43e349f3924e) (w 0x8c44cc89f313eb 0x175a143c181050e 0xfb415389f385fe 0x28060f181a5043a))))) (q (q (q (q (w 0x1b6c0e482870fb6 0x177c2f6847508e2 0x14a42958527034a 0x7260f181df0302) (w 0xd9a143c6370d1d 0x280c31882690d2e 0xb542dc84590d72 0xcfc2c386390d0a)) (q (w 0x73c4fe81df0fbe 0x18740c0852b0a4e 0x27ec10384c906b6 0x7bc0f989a28db7) (w 0xa9400a49a3834a 0x283616588611417 0x18c43938605060e 0x2b426a87830daa))) (q (q (w 0x16b423184250146 0x69440289a31406 0x11640f78a029347 0xb5414a85b90592) (w 0x18e43028685060e 0x268c19f85870556 0xaae0c081cf03b6 0x91412c8a030d11)) (q (w 0x11c40e482ab03d2 0xe2c36d85db0bee 0x73c0d285df0a2e 0x14a4295852700a6) (w 0xd6c30e85950302 0x72631a82070992 0xc94155c1db0439 0x6ac16887c9065a)))) (q (q (q (w 0x6943ff87830a0a 0x175c17f83548b0f 0x161c0f182a110be 0x177c2ed85f708ea) (w 0x254c35685290a4e 0x28c05686850dd6 0x18cc22285b50b72 0x1cac22c84630c72)) (q (w 0x169c3008a03140a 0x27ec0e485570abe 0x60430e82070c6a 0x149c0e784c906b6) (w 0x7262d481f10a56 0x18cc35d89f508c5 0x1fca103c6010e56 0x1f842b085878c2e))) (q (q (w 0x185c3e546358fd6 0x1f542b087dd0d13 0x1c0a103c2070d5b 0x27d44f246db8bb2) (w 0x1b6c2ab8a010476 0x81c2ec85f708ea 0x6942ef838b088a 0x77c294852700a6)) (q (w 0x11d423886da8e07 0x1b6e1c585d90bee 0x1cac300855f040e 0x1c0c22c86bb0c66) (w 0x149c02981a50bbe 0x1832103c1df0a52 0x11c45004703866a 0x17dc2ab823b08ea)))))))) (q (q (q (q (q (q (q (w 0x189c2ec89dd0a22 0x177c16982070722 0x1352103c5290a4e 0x185c403843102d2) (w 0x2c447a46278fea 0x1b5443f862691eb 0x1c9c31c86310e66 0x27742af86010e4a)) (q (w 0x268e21889a68c4f 0x27d63f086170fe6 0x23d431bc6370d05 0x26fc23181ab0d82) (w 0x189c1c889f50162 0x27d614480928d07 0xfc41fc874d0f92 0xe840ad817f00aa))) (q (q (w 0x10c401b89270796 0x185c0588807137e 0xe4434187f50fbe 0x189e1d2838b0c4e) (w 0x185c35d89b910cd 0x1802341c7f513ce 0x82233ec5610cfa 0x27ac341486792ea)) (q (w 0x1a941e449758162 0x1fcc39384310c62 0x18d44fb86170c02 0x189c4ba89bf8fc2) (w 0x14a429383a5040e 0x81e0e485a903e2 0x144401583f70741 0x176c0de89610a1a)))) (q (q (q (w 0x85436d81e88c4f 0xa941ec85d70bfe 0xdc00a83a108a6 0x6941c589dd0a1a) (w 0x1fd236dc5d900a6 0x25e430b897590fe 0x7a410a85ff07b2 0x28024f3c5d9034a)) (q (w 0xa942eb89e701ea 0x70c0e2801508a6 0x17640d285df0a22 0x82c344857493cf) (w 0x118c051898b03d2 0x279c1c8850907ee 0x18e431987330d76 0x189c30087250e56))) (q (q (w 0x6941c585570abe 0x16a4294852700a6 0x142610381c90bb2 0x6f41d083db0db5) (w 0x14244ee850d006e 0x149c2ef838b040e 0x1352284c5d90a52 0x10c43ee46278dae)) (q (w 0x1b6e4a482b68daf 0x18724f3c9fd0f95 0x10c41e449eb8992 0x19ae335820893fb) (w 0x1804500c9e108b9 0x281639286009407 0x18e439981df12e9 0x235423187cb0d6e))))) (q (q (q (q (w 0x1ab430049758c2e 0x18ce35d86330e56 0x118a357c6af07a5 0x26ba312c6330c4a) (w 0x268c42846338652 0xc8410e49af872e 0x118c4bb86b6941f 0x18940ef8683135e)) (q (w 0x14242d481c912ea 0x180444086a48c4b 0x10c42b083970792 0x25d63c787970d07) (w 0x21ac21889a70ffd 0xb2c0d582a10fba 0x25d4194863305a2 0x13241d2838b0c3a))) (q (q (w 0x18ce2ed8053034a 0xcb619683250439 0x1e1434481db141a 0x176c3198617102e) (w 0x6941c581c9040e 0x28c28485a900a6 0x7260f88625015a 0xb4416581bb1415)) (q (w 0x173c17d88f0840f 0x1c3c38642d18aba 0xf222e7c6d90a13 0x21b43524625872e) (w 0x1a2601982ca8c67 0xae236cc2370595 0xd2c43e470d8162 0xcfc47748f181aa)))) (q (q (q (w 0x1aa638786a892ef 0x2c44ef49af8c8a 0x282e4d7810e93bf 0x2392506c99508bd) (w 0x23c2508c6390e66 0x1ae42314a1382d2 0x1743a44a158c62 0xbbe17784d4942f)) (q (w 0x1e1250cc0d505b5 0x43250dc18102ea 0x232c3204a1d90f6 0x188430f8000943f) (w 0x18861a58a188c3f 0x175a510c95503d1 0x21d433c4a23813e 0x2234449846a944b))) (q (q (w 0x263a449c44701ba 0x12ac4d94a278162 0xe9451389069367 0x241e0ef87d103be) (w 0x203430b867d107d 0x73c3f3883713f6 0x19f648385d90bb6 0x1c9430089630c69)) (q (w 0x37423586c30c72 0x19f42238a270fbe 0xe942ed85d9120e 0x287c084467d839e) (w 0x287c22e490788ba 0x66c0cf870c944f 0x177c24685f68e1b 0x16a433e85270992)))))) (q (q (q (q (q (w 0x11aa0e4c1f10392 0x117435b86390d86 0x16a60ef87ca83e3 0x1a6431cc71f0c85) (w 0xb6a33ec1090c87 0x12ac3a04a29867a 0x28b6223898c9457 0x9542c4833913fd)) (q (w 0x20fa517c60b0c1e 0x7144a74a318862 0xb1c15280150c3a 0x253e2ed85f30596) (w 0x256a321c6430219 0x1c9c3004a33867e 0x28d62b086318c62 0xbaa51bc5d90a19))) (q (q (w 0x128423e4a398b8a 0x1a5c1b14a3b8196 0x28c61da8a30947b 0x134a51fc6d51391) (w 0x290e2368a41917a 0x16b42ff820f0aed 0x12ac3e84a458aba 0x16a62d487f4948f)) (q (w 0x2902524c72f0c09 0x12ac4038a2d0862 0x292e032808a9483 0x201a526c4890bed) (w 0x2902527c83f12c6 0xe940e7896302de 0x1d4c03480909483 0x5bc1b3826904de)))) (q (q (q (w 0x1e2c0c287528123 0x25141b3831104de 0x1cd434a809102b6 0xa5c19f89b50d0a) (w 0x107c2098a410ff6 0x293c029838b077a 0x22ba048c1cf074a 0x234c4db46858696)) (q (w 0x56c09348af888e 0xc6c05a86da91a7 0x251603387d08db7 0x48403489570e85) (w 0x56c0b680cb024a 0x133c16e831b0d5a 0x1b4c34786050c02 0x1cfc39a869f0e4a))) (q (q (w 0x12c443f834b0e66 0x14c1c581a5039e 0x1a3e14b85ed0bb2 0x1ca419e816f1479) (w 0x28f618986050e4e 0x272a347c1c90d1e 0x132a520c31302de 0x1ca436a8a4f8862)) (q (w 0x201c3008a518e4e 0x29043fa86171372 0x1a3e2ec868f0962 0x272a529c9490575) (w 0x133a52ac31b02c6 0x4840ad8a57933e 0x25d252cc33512ae 0x295452c87850c2e))))) (q (q (q (q (w 0xe942ef8a391482 0x12c42f685d90716 0x11b4356899292eb 0x32c07987d11366) (w 0x17641d284b112ea 0x25d62b086008d5b 0x69434781df0d59 0x1f42347c1c900a6)) (q (w 0x6844ff46ad8912 0x101c12a85bb0b12 0x8ac2cb830b0562 0x132c305860f0aa2) (w 0x1ce438c86010c0a 0x1c7c36e87250da6 0x1b0c36386cb0e6a 0x1b1e2238a2d131e))) (q (q (w 0xc0618183010bad 0x1fea181c4ab0d8d 0x145c0e789c30d8e 0x180a4c9c4b1074a) (w 0x1b1a4e1c5650632 0x1f4425883a50a2e 0x177c526899303be 0x1a3e34781c90a4e)) (q (w 0x119a363c8bd0995 0x12b41af499392ca 0x27fe03a8a4a86bf 0x11aa17cc2f9065d) (w 0xf22197c2dd135a 0x5bc2674a418d46 0x296e2ec85f694b3 0x295a52ec5db0bed)))) (q (q (q (w 0x297e258834302de 0x297c2fb85d9137d 0x177c2448a5d074a 0x26fe34781c90a4e) (w 0x26fc3f383a51365 0x12ac4d44a618d1e 0x29843f086170fe6 0x1a3c1d287e7088e)) (q (w 0x288446a468f937e 0x81c16589dd0542 0x1164183855f0722 0x1c9435b86050c02) (w 0x28ac361815b0e6a 0x22841d28447131a 0x176c1c58053034a 0x28864d387fa9353))) (q (q (w 0xb2c507c327141d 0x28c451082a103c6 0x14a44d4880d0c2e 0xf842ed81a51142) (w 0x724293868f077a 0x26a602989bf0716 0x253a510c2370661 0x540f481c104b2)) (q (w 0xb1c16582a50542 0x7062ed81a5040e 0x1aec22c84470fa1 0x144439583910e3e) (w 0x16b42af85770c12 0xc1c1ad82bf0c3a 0x20fc4358836840f 0x1c9c39486c5145a))))))) (q (q (q (q (q (q (w 0x175c0e28a450c0a 0xb340d5801508aa 0x1fea15fc5db1142 0x1ca439b89b310fe) (w 0x27742af86090e4e 0xafc00283a10396 0x76c0f18207059a 0x14a41d2820b04b2)) (q (w 0x70418383df0bb6 0xf5420989a906b6 0x22844df83bd07c2 0x132434781c9034a) (w 0xe2c02985270a56 0x12c426742078bbe 0x1e2c394817b0daa 0x27c22a42bf92fe))) (q (q (w 0xcb44d982be8a53 0xd6c0e08307040e 0xf841ea84131352 0x26fc34788a1077a) (w 0xe2c1d285df034a 0x1324295852700a6 0x2443f341c18392 0x6940f483a51366)) (q (w 0xc0c406409180a6 0x2461d280910fc2 0x28b45188625106d 0x1c9c39486a50d8a) (w 0xc1c103c3a50c0a 0xde417e8358857f 0x15de4ab8187028a 0x111c4c781391455)))) (q (q (q (w 0x1e2a09cc31b0fce 0x81c09c87810606 0x273c04882bf0aee 0xf541ef8413093a) (w 0x176424483bd07c2 0x6944dd85f30bf2 0xe2c1d285df0a2e 0x1324295852700a6)) (q (w 0x1f1a048c1c10392 0xe9428b87d10606 0x23dc2ce41398912 0x176c09c42078c16) (w 0x77c2f985f90273 0x7040e485270bbe 0x177c09c85f2857f 0xafc04881db0bf6))) (q (q (w 0x24629381c90382 0xada09cc48b0bf5 0x23b416d41c1918e 0xfdc28641c986ce) (w 0x2972181c511057f 0x278422c43bd8916 0xc4c1b445778c12 0x189633e83688bf3)) (q (w 0x183a33ec7350dcd 0x1aee25e868f8686 0x1812450c31b13a9 0x2d44a7c89f13c2) (w 0x287450c49578636 0x26a619f80d512ff 0x175a49dc93b0b39 0xf942ad882f0a52))))) (q (q (q (q (w 0x12f423645298aba 0x16d428e49bf8756 0x283a50ec46b1433 0x28c61bd837904f2) (w 0x2402522c0ad0f05 0x15ec3054901890a 0x4b409788fe94c3 0x1cce33e873294c7)) (q (w 0x1ce249cc9390c15 0x18542f94a658e3e 0x29a62ef853f14cf 0x29ae105820f06a9) (w 0x177c29d84f50a65 0x1400180fa94db 0x29c64ca83d094df 0x176c539c6191201))) (q (q (w 0x251e4a386ea94eb 0x29e62838a778c06 0x3144cc82f70661 0x130c23c4a7b8066) (w 0xdec0c7833294fb 0xa84344899894ff 0x114426084788d13 0x3d4229847e9503)) (q (w 0x136423f4a838bd2 0x22e422e44d98906 0xcac10e4a8590ca 0x126409943238646) (w 0xdf411981410296 0x289c0834233831e 0x2a2646a845e950f 0x147c30188eb0de1)))) (q (q (q (w 0x1812378c4f10ac2 0x231423548eb9402 0x23aa545c5251403 0x72c1644a8d815a) (w 0xdf2547c20f0546 0x26bc0834a91831e 0x1ca43794a93879e 0x14402982ec952b)) (q (w 0x2a660d582c6952f 0x23fa54dc41d0b21 0xf3254ec5830b0a 0x1c7c385487790ee) (w 0x2a7e12f81ea8e17 0x2a862ea893705d6 0x2a7a551c0490249 0x11fc17682eb152e))) (q (q (w 0x15ec3784a9f81e6 0x111c1d581f08de3 0x49c01482cc83e3 0x12f44314aa58186) (w 0x2aa649a8500954f 0x148a437c86f0b39 0x1b2c2db86dd0df2 0x2d418d89248d97)) (q (w 0xdf41a88322924b 0xc8c4e64aab86f6 0x2aac142827b043a 0x11ac365832e939b) (w 0x2ab64f086068d97 0x1c7c3754aaf88c2 0x2ac648d84fe8dd7 0x1bda532ca650de9)))))) (q (q (q (q (q (w 0x2a5435c46f78e1e 0x111c4fb845e8d73 0x2ace0798942952b 0x130c2754a9f953e) (w 0x126c2764ab58872 0x12642734ab7887a 0x289415d4ab98982 0x1fc04088669577)) (q (w 0x5540ac812d0256 0x1584301407f82be 0x2af645c84588257 0x29e61cb856114f1) (w 0x249635e867f1249 0x2afe23f852705d9 0x32c1764ac181e6 0x1c3c3764ac3839e))) (q (q (w 0x49401381208ddb 0x177c29d8a5a958b 0x2b2629f85fa958f 0xbdc5104acb8c2a) (w 0x1a9a510c2cd0596 0x9641bd46a78e16 0xcd406582ea8e17 0xd44142821c959b)) (q (w 0x2b3e1bc837d069e 0x872568c1e305d1 0xa41634ad3869e 0x28c54c4ad5804e) (w 0x2b5e22388389533 0x1b0a56cc3ab107d 0xe5c23585030cfa 0x245a33ec4f10756)))) (q (q (q (w 0x12c29946c384b6 0x180445885a0922f 0x2b7639b860c95b7 0x2b7e2e085d30591) (w 0x10d41e84ae18a1a 0x17042e982cc95c7 0x2b9e1a588aa95cb 0x298a315c62b0001)) (q (w 0x57c09d813d00de 0xdec13285ae80df 0x39c0f84ae984f6 0x298c18e806e95d7) (w 0x5640aa80830102 0x2060af864f0caa 0xc1c041c33506f1 0xd4438582e882b3))) (q (q (w 0x19560f382ec8c9f 0x22aa531c2f706a9 0x7141664aed8686 0x98c1744aef8bba) (w 0x217c12f82ec95e3 0x13c428f4af38542 0x2b462f38ad095eb 0x298a57bc5e710bd)) (q (w 0xb3257cc85f15e6 0xc08046d98db2 0x28341e64afb800a 0x1c9c47e859c941b) (w 0x23f618b8aec8e4f 0xd9434ec69f0d39 0x10d42d04afd8e7e 0xeac278852295ff))))) (q (q (q (q (w 0x1aec4b384689603 0x2be41654b03897a 0xeac5454b058542 0x18644824b078af6) (w 0x2a32585c5db1613 0x26c2eb4b0d888e 0x3fc00580fc961f 0xeac22386ca81fb)) (q (w 0x1b2e02782e881ff 0x1bd2588ca650c21 0xb4c55946f58e3e 0x82c10a83329627) (w 0x2c5627a852c8667 0x264a542c4471509 0x1aea4c9c739097a 0x195a57ec34315fa))) (q (q (w 0xc5c3c146578d3e 0x2c6618b8790962f 0x40615082a50201 0x72a58dc4bd0c1d) (w 0x98258ec02f0472 0x68c58e4261809a 0xab60d382ac963b 0x164a2ffc55d0bfd)) (q (w 0xe2c1df45938ab2 0x13de1c784f6877f 0xe8222ac38d08a9 0xe241d143a18712) (w 0x7a60d281e88747 0x7aa0f6c1a503d9 0xe2c1e041eb834a 0x16462ac85908783)))) (q (q (q (w 0x72a2bac5570ae9 0x68c0e341cb8346 0x7360d181cc838f 0x217a58fc5db1331) (w 0x176c4c54b218bc6 0x2c8e2f189ba9317 0x2a6a361c1a30d85 0x3044394a9b8ab2)) (q (w 0x15ae2a8856a90e7 0x752240c5cb0901 0x6740eb41d5833a 0xece1c183b283af) (w 0x16220d8c19b0361 0x155427945898aa6 0x6ce0cd81b289e7 0x28e24ffc18513fd))) (q (q (w 0x35c4df4b258bc6 0xfb62f383ec937f 0x25ea168c5bf05a1 0x2d4450497b8aae) (w 0x2a3e10c8a8e9143 0x2a824d4c1671351 0x12e420745c98b92 0x2a862f28ac0881f)) (q (w 0x258254ec5531539 0x1dac4ae49618bb6 0x8ce107823292bb 0x145254fc2d3153d) (w 0x18a400045158336 0x631180008c53 0x822012c62f0049 0x19a410446238cce))))))))) (q (q (q (q (q (q (q (q (w 0x95e33882568413 0xf4a317c6b107a5 0x1ad420843d38d66 0x124636784908823) (w 0x13ca333c6e109e5 0x1b8c27946698dca 0x19c638a85ba89e7 0x16ea358c7170b75)) (q (w 0x1c642dd46b38e36 0x104639a84108b77 0x19c2248c7290921 0x1c3c12b46718e52) (w 0x1ac638f86b084af 0x1942323c6dd0c8d 0x1c8431146518d3e 0x639180008c47))) (q (q (w 0x196a104c7230411 0x1c74330465b8e3a 0x199e38e86668cc3 0x18ba314c6d10c51) (w 0x1a4c332462f8da2 0x1a4e41780148ccb 0x521eec3dd0029 0xe2400a438d871a)) (q (w 0x1a7e3d480148713 0x5235ac82d0029 0xe2c00a437f86fe 0xe3e1c780148717) (w 0x521ebc3d70029 0x1f3c00a43e387c6 0x1b4641280148d9f 0x5236ec80b0029)))) (q (q (q (w 0x207400a46e19066 0x1b963fc80148dc7 0x52387c8290029 0x208400a47158ed6) (w 0x1c663f280148e2f 0x5238dc7510029 0x4c1f340158f12 0x2600483e68027)) (q (w 0x1a4a007c00f07cd 0x6a427b43e78f82 0x1a4e0cc869e89ef 0xdfa34fc7bf0d69) (w 0x6a41c7437f8f56 0x1a262ed8688871f 0x13ca334c1a10cd1 0x68433344f38342))) (q (q (w 0x1ad63cd86ce8ccf 0x1b72367c7b70da1 0x1f1437046d18f4e 0x1b863d786e28dbb) (w 0x1c3a371c7a30dc9 0x1d7c38a46e58f76 0x1c563d987168e1f 0x1c6a38bc79f0e31)) (q (w 0x1df400a47198e8e 0xfb61f682e6802b 0x257238dc54912c1 0xcac119471d8ebe) (w 0x1c7e2f48a9e8467 0x1c8607780eb0da1 0xa6e14d829910cd 0xb3436c80290395))))) (q (q (q (q (w 0x3bc07583888e47 0xcf407382d68e53 0x77c2f385328e6b 0x1d4614382d68e8f) (w 0xd2c553876b8e7e 0x39c3d4c2970f13 0xa4e12d82928f83 0x1f3e137856115fd)) (q (w 0x1fb23f2c3ab0fd9 0x1cd23fcc7f30af6 0x6ec166480b852e 0xc5c3c0481d8542) (w 0x7741c648218626 0x70444e4825926e 0x1ad20e0c33d052e 0x2192414c0ef01d6))) (q (q (w 0x3ac38b482d912e 0x77c297482f81de 0x9e41418ad29067 0xb22433c37d06f2) (w 0x2a3c151895d8066 0xb1c58e814a92c3 0x112c2248972951f 0x2a7e056846292e7)) (q (w 0x249a560c43107a1 0x287c2314ad3815a 0x2b4593c10f15ff 0x189e31383d09653) (w 0x16d416381ab0a05 0x21b423184590146 0x248c15b4b2b9196 0xb2a596c67b1196)))) (q (q (q (w 0x8724b0c2a312c2 0x27a2141c28304f2 0x12943074b2f819e 0x129e25384ce9663) (w 0x129459888bf099d 0x33c14f82d69663 0x29406681089667 0x2cde2dc82d6966b)) (q (w 0x18fc465887908ba 0x2ce606a81090c82 0xf4259dc57b15e9 0x15ec28e46a78d4e) (w 0x4c3684b3d89e2 0x24a59fc009001e 0xd1c3074b4180ea 0x68428087b49687))) (q (q (w 0x3645974b458336 0x2d1e06a82d6965f 0x13fa5a4c8a30c7d 0xe1c4118b4b8ac2) (w 0x15443014b4d8702 0xc7e348831e969f 0x1a46123824b0c19 0x2d461c2838108b1)) (q (w 0x18225a9c5510c01 0xe743744b558446 0xc24302439d8ace 0xfc020852296af) (w 0x2d6e27884fe96b3 0x182a098c13102ad 0x16dc27f41578aa6 0x2d7e2788b5896bb)))))) (q (q (q (q (q (w 0xe225b0c33906c5 0xc245b04b63806e 0x4c6124813096c3 0x1b3a124c43307a1) (w 0x2d960048013001e 0x2d8a112c22516a9 0x32c23d4b558346 0x2cfe40b8b3e96c7)) (q (w 0x2d9e2a8855509fd 0x15aa5b4c5790e05 0x162237fc62f0dfe 0x78c29745898e0a) (w 0x3c37047058b1a 0x2dae41e80130012 0x2db65ab88bb16c1 0xd8a5b7c44908b1))) (q (q (w 0xf425b8c6390d32 0xf32322c6450d52 0x251c27f4b738736 0x2dde1d2847a96eb) (w 0x354086887b0c41 0x101620284ce8c43 0x176c4cc86890395 0x21ee2c685348397)) (q (w 0x178429f85f708ea 0x6ac1838b1e96f3 0x2df625889ca96f7 0x2c8457c8a6b0395) (w 0x2dfe18b895a95f3 0x18ba5c0c9d306c5 0x1aba5c1c4af094a 0x18425c2c4af094a)))) (q (q (q (w 0x2b459c4b878e7e 0xa1413d821c9713 0x69c0d182c8850b 0x2e360c5837c9717) (w 0x2e3e24185d10a65 0x2cac5c8c3071301 0x2e562b086e89727 0x2e2a5cbc28f06f9)) (q (w 0xb5a3bec77d0652 0xda25ccc69510f2 0x2e6e18a856513a6 0x14cc296826303d1) (w 0x2e7e4668462973b 0x172227bc55b09ed 0x11de16984771286 0x172626788cd08b9))) (q (q (w 0x1832466c95d0595 0x114c1c649439146 0x133c45f860a92bb 0x2e8e20b85909743) (w 0x13fa124c05d0491 0xb5a1cac3950ace 0x2e9e06a8ba5867a 0xf441e480590765)) (q (w 0x101620284d48767 0x2ea619d81d105a9 0x18a459781d305b1 0x14725d5c66d0cd6) (w 0xf22203c4070806 0xba25d6c3830702 0x8a40d84baf83b2 0x28a606a8a288363))))) (q (q (q (q (w 0x17d25d8c3130c05 0x22ca5d9c5e10912 0x19c439b4bb58af6 0x81e2bd8206976f) (w 0x1cdc5dcc8810255 0xd4c10a83569777 0xd5e2b0893a86a7 0x184249dc4550bad)) (q (w 0x2afc38f4bbd8e7a 0x2f0656387d4977f 0x1952391c723024d 0x15cc23046558bce) (w 0x1cac46e86eb0ae7 0x1a9c3e74bc38c12 0x16d455746a7886a 0x2f1653b84fe955f))) (q (q (w 0xefa5e3c0f30241 0x11f423f84c30096 0x245e02489169793 0x2f2e369887508d1) (w 0x48a268c88309a1 0x2f12441c2ed0092 0x2f361898bc58ac2 0x290a5e5cbcb099d)) (q (w 0x3cc23e4a438866 0x29562588a54979f 0x22a25e8c9810e6d 0xc6c4e54bd38636) (w 0x98c29581ea97ab 0x1940934bd780a6 0x2f6e43a886497b3 0x24dc23f4bdd8d6e)))) (q (q (q (w 0x106c1df4bdf81e6 0x1784229847f08fa 0x15f41d4851c97c3 0x167c2e784d48afb) (w 0x2f8e07388648b9f 0x2f960908047024d 0x18225f3cae50a21 0x2af442e49c7938e)) (q (w 0x14325f5c39717d3 0x132a5f6c56f0386 0x14fc2f94bef8da6 0x5ec4574bf18bbe) (w 0x2e405f86b4915f 0x14b4048852e97e7 0x15ec4d58bbc97eb 0xeac4d94bbd90ba))) (q (q (w 0x21744c086c497ef 0x13d44ee4bf9888e 0x99457849dd8a76 0x2fee05e86b495e3) (w 0x2c825fec1e714d9 0x1b2e15085e30d96 0x2ffe2af84250b5d 0x11b254fc397153d)) (q (w 0x13c0f54c018756 0x26402786b49807 0x2fd2602c2eb05d2 0x301e2ef853b09ea) (w 0x30262ef853b0be5 0x1042605c57f0c15 0x228c2bf83a7081e 0x104624685fa881f))))))) (q (q (q (q (q (q (w 0xa0e0c5828306f9 0x166a5a5c4f11695 0x15ec53088f791ee 0x22ce2b088b2981b) (w 0x1c92607c05d15c5 0x24cc50e4c119286 0x2f6c31f4a1d90ea 0x26641a786c297b7)) (q (w 0x1a8e35183ce9827 0x117a60aca650c19 0x2ab422e4c179562 0x2c1e2238b069833) (w 0x2be260dc0c515dd 0x140260ec5e301ee 0x3145fd4c1f89e2 0xc54112836897f7))) (q (q (w 0x6740cf82d4844b 0x308606e846a85ab 0xdf41bc82fd0d85 0x30964658b509847) (w 0x309e2ec84f50bad 0x139a614c297056d 0x5d45944c2b8c32 0x2bfe57f81089653)) (q (w 0x30aa616c0ad02ea 0xd2c0aa4c2b832a 0x21fc258873f0cae 0x257e033895e82ab) (w 0x552617c17509a9 0x150c1df415581aa 0x309661286c49863 0x225a619c1810211)))) (q (q (q (w 0x1f3261ac4ab067e 0x183261bc8310a96 0x1cdc392836113b2 0xc4c33887130d2e) (w 0xcfc1c38385052e 0x30e62bc8c0693b3 0xada615c48b1855 0x6f416349199232)) (q (w 0x1ee03d88909877 0x116261ec16112b5 0x1541e64c3f9196 0x310e05a82b69883) (w 0xb5a611cc23058d 0x13aa622c0d5066a 0x6540904c478876 0x19e415b4c498916))) (q (q (w 0xa5c5a34c4b8e26 0x31362ef85f0968f 0x3e2627cb2d0d89 0x2e641b14c518912) (w 0x314e0b484ce9733 0x17ea62ac5db0595 0x1f3262bc48b0c32 0xc4c0954c598a86)) (q (w 0x177c29f85f098b7 0x313629d8c4c98bb 0x16ea5a3c34b168d 0x317e1c38385052e) (w 0x11f2630c5490f99 0x208a631c47900a2 0xb240d581bd0a06 0x18143f18295060e))))) (q (q (q (q (w 0xe041c28c5f0e26 0x1cbc35e86ed070e 0x2d4435b87cd0d7e 0x176c62f87e298cb) (w 0x1fdc5a886bf18ca 0x2d4639b887e8fef 0x178424286150be1 0x317e1d085108be3)) (q (w 0x2702632c04f08fd 0x17ea612c383184a 0x1740864c678a8a 0x31ae031820298d3) (w 0xd8a636c2970ce1 0x31c619e8c6f82ce 0x2ec15284530141 0x97c1bd4c7381da))) (q (q (w 0x9042ba4c7583fe 0x31e627a851098ef 0x275a63dc193024d 0xa5c5d249d7862a) (w 0x9bc21a859e974b 0x31fe11f857498fb 0x2eb2640c5430bed 0xe0c28e86f90d56)) (q (w 0x17ea5d6c57b070e 0xc4c15a4c838a96 0x2e1e1438b86990b 0x3092643c8c10c21) (w 0x122440d8c258956 0x287c0854c89903e 0x18c033837e9917 0x323e25684ce991b)))) (q (q (q (w 0x5160c380c10289 0xd8a648c1e10401 0x77c5e44c9382de 0x3234154845305da) (w 0x1f343fb80f30bd2 0x32360ef82009793 0x1fdc64ac5e314b5 0x220e0778882992f)) (q (w 0x325a64cc69d06d1 0x122c6444c6198c2 0x30c43e64c6198c2 0x11f423f841b00a6) (w 0xbac2e285d50bee 0x1fdc07985e905ce 0x10c44d04c898912 0x7dc41881250246))) (q (q (w 0xe042fb87cd0a96 0x12243fb80f30bd2 0xefa4d0cc251036 0x11fc20d8a970122) (w 0x3cc2f485c308fa 0x32243fb82df0912 0x2be2644cc251036 0x3cc2f4854d0c2e)) (q (w 0x268664489a095f3 0x209c41884311759 0x17dc3e68c590a96 0x17a44d082ed0b8a) (w 0x206c24487f701e6 0x2f2409249a1984a 0x170c23e85fb09b6 0x178c4d0881f0916)))))) (q (q (q (q (q (w 0x2efa5e4c7f701e6 0x130c54b8bc91862 0x170c2e2847d08fe 0x268440f848b0bc6) (w 0x2c125dfc7f701e6 0xc5c3f187870182 0x1bb4396812b0626 0x18644188809169a)) (q (w 0x3cc5df85f50c2a 0x122c2f18c611046 0x2efe3fb89a1103e 0x1b9c5e4c8a30d75) (w 0x18644188809169a 0x178c63085f50c2a 0x1fdc4d0881f0916 0x117a612cbbf1036))) (q (q (w 0x30da62cc381070a 0x6243c34b4d969a 0x316405180b50242 0x31040934c378916) (w 0xe0e1c083830312 0xe041c280b508c1 0x1e1c05f83829883 0x3bc075837f1882)) (q (w 0x1bbc35586bf186e 0x268440f848b169a 0x176c3f18c610fee 0x2f243924383984a) (w 0x20c418987878256 0x17ec62b86151012 0x30942ed87e30706 0x208c2458bbf1036)))) (q (q (q (w 0xe0e4d0881f18c2 0x2f7a4d0c1df05d9 0x2d362f480490096 0x2efe3a385d305d9) (w 0x2f2615085dd0599 0x17740de80bb0599 0x2f260de8bc897bf 0x11ec23e83bb12b9)) (q (w 0x9742c8495d8bca 0x23ce13988f2984b 0x30de0ed82770405 0x23fa620c5e705d1) (w 0x71a62cc3450692 0x9440ea4c61806e 0x1d1a644c51d0a46 0x2dc3154c9789ea))) (q (q (w 0x4c3874c9b8152 0x32763bb8009001e 0x327e019802703f9 0x181214dc29b056d) (w 0xc643024ca18636 0x10cc0b684d29947 0x3cc243847a994b 0x325e29e8c96994f)) (q (w 0x177c3dc83ab12c5 0x111c6104963833a 0x122c346875d1356 0x1ee43d889530756) (w 0x67c0ce85df12c6 0xb6414386b292c7 0x6840cf819d01ba 0x67c64246b3888e))))) (q (q (q (q (w 0x26ac4324c858336 0x2274073868d1953 0x12ac3898bee9957 0x12243d68431088e) (w 0x16ea5f7c1a1033e 0x67c22384ab1952 0x176c58245bb8342 0x15243cc4ca98bc6)) (q (w 0x5bc2238bca995b 0x2f243cc4caf895a 0x19f6223867c9963 0xeac58088c508d9) (w 0x28c0658ca89967 0x272a654c10f021a 0x32cc3dc4cb5862e 0x15242a184bd0f6a))) (q (q (w 0x11c07b82030f5a 0x2bba659c0cb033a 0xbfc5874cb78186 0x77c10e869309ee) (w 0x1ef40cc81b503ba 0x2c3e2f185db0542 0x2c0a65cc57b0f71 0x3dc3d68cbb888e)) (q (w 0x26406580c50d26 0x2dc65b88108997b 0x7e602781f91965 0x59c05180cb16e1) (w 0xcd465e877b062e 0x8c464f4b718d96 0x1f0a53dc2e514f6 0x152c64fc7b510d6)))) (q (q (q (w 0x1f0a659c19b0a92 0x157c2d389c70862 0x175c3d884f70a1e 0x7c43d68473090a) (w 0xcc417d87b90196 0x17dc2f982050462 0x29ec17481df1966 0xd6c2f185db0542)) (q (w 0x1a2418b81670146 0x1a4c0138033006a 0x32f43bd809916e2 0x251c5a244738f32) (w 0x32c43da85610256 0xb2c18386150f86 0x1e622d3c5db0542 0x28042914a7b8a86))) (q (q (w 0x111c53d87b90756 0x169c59189010f5a 0x169e2ed81a1033a 0x2c8c500ccb30f31) (w 0x1e642a5861c96e3 0x32a265ec35b1963 0x1a64101863900aa 0xcd417b83630d86)) (q (w 0x178c15087bd05d2 0x288a654c30706b6 0x77c34982d109ee 0x6ec654804f03b2) (w 0x178c0cc87991792 0x2dc465e87b10302 0x262c2ed82cb0b4e 0x11ce15080cb08e6)))))))) (q (q (q (q (q (q (q (w 0x80a2d3c4851615 0x11c02781f91826 0xb2404c86930d96 0xa843de86890596) (w 0xd445d741f98bb6 0x1e640fc8a0f1447 0x1ef40cc84730f4a 0x1eb20fcc5e30542)) (q (w 0x2a1a239c485161a 0x1e940b9844701ae 0x2c841508a210146 0xcb43bd85db141e) (w 0x1ef42f181f915e6 0xe942914a878332 0x1c9425089330906 0x2a1c3d6860514ae))) (q (q (w 0x81402a84730f62 0x67404d8cb30bee 0x8c418383350342 0x5cc17b821d046e) (w 0xcb451087a50ef6 0x2bcc3de8a0f1642 0x77c3dc85db0332 0x178c15081f905da)) (q (w 0x9c659820488e7 0xbb40ee84730d26 0x283c150832d1442 0x87411b82310bb6) (w 0x2bcc0cc8b2105ee 0x1e643de85e303f2 0x1e640de8b0e8333 0x66434482cb0592)))) (q (q (q (w 0x7e45908af305da 0x6662f185db0542 0x6840ce83ab0a45 0x1bdc39d86ba83f3) (w 0x6840ce857b0a3e 0x1cec3818b20846f 0x147c3d686f701e6 0x29ec3dc857b046e)) (q (w 0x17d43d286150f86 0x67424583bd1616 0x1d742f185db0342 0x12c453042378332) (w 0x15ec28f86f70e76 0x140a239c1a1033a 0x2a1e43687bd872e 0x2eca587c1a10336))) (q (q (w 0x1bcc0fc87ad15f2 0x152c2a287b5161e 0x1d742ed84730f86 0x1ee411b87b10332) (w 0x185c4d987a488e7 0x2fbc3d687c30756 0x11cc2fb85f30912 0x1d742f185db0f72)) (q (w 0x11ce11b87b10332 0x2c1435b80a3113d 0x111c30b80cb0e26 0x2fbc3d687c30b76) (w 0x67c2fb85f30912 0x1d742f185db0342 0x66611b87b10332 0x1ed42b088691689))))) (q (q (q (q (w 0x11cc53d8198846f 0x11ce550871e8333 0x16ee3dc857b0a3d 0x1ef2434c0f71205) (w 0x1a4a550c1a10336 0x2a7a57cc0ef01d6 0x9c1004b0f9196 0xd4449040278376)) (q (w 0x2dc65a681249243 0x2fbe0cc80e70f41 0x17ec2f989630f59 0x56c26a49639202) (w 0x32a60fc87b89827 0xb561b388ed05a9 0x2eca476cb110a3d 0x25c43064b118bb6))) (q (q (w 0x6744a9833f1967 0x32f60cc87a1033e 0xac65fc3f70741 0x330e2a587989983) (w 0x176c2fa8cb10bed 0x16b2658c4c90bc2 0x10942af85af0bde 0x135430082690f86)) (q (w 0x1d740c082d51392 0xcfc1ad8cb10912 0x1a1c4408cbd0af2 0x1e844a9868d11b2) (w 0xb560ce819f0332 0x185453d8cb90f85 0x1ec424289010bee 0x17842ed8cbd05aa)))) (q (q (q (w 0x254e2a48c9e85ab 0x2b8264fc9330a3d 0x181430083070abe 0x32c605189e495c3) (w 0x1dec1948c3b15be 0x1cbc46c89c902ea 0x1ed43cc81bd15c2 0x17cc30b87c310d6)) (q (w 0x66c244875d1402 0xb543d285e10bb6 0x2b8450085f695c3 0x1ec2570c5e10bb6) (w 0xb543d28ae114e6 0x111c38942d58bb6 0x1402570c1a1033e 0x66c2b08ae10dce))) (q (q (w 0x2c1c3dc4ae18342 0x17cc3ae85df01ba 0x32b430c819d18ae 0x1e842ed82d50f5a) (w 0x2b843da4b078332 0x2b8616a87ad160e 0x2c1e33886c51841 0x67c62b875d088e)) (q (w 0xeac0cc87a10342 0x2b843e18a690f72 0x330c16a87ad0bb6 0xb72570cae10f86) (w 0x67c0ce833f17de 0xb543d681990f42 0x32a25f7cae10f4a 0x1acc3ae4a7b94f6)))))) (q (q (q (q (q (w 0x15ec3dc85df077a 0x18344b186150f86 0x1bdc39f8a7b067e 0x1e945f7868b050e) (w 0x176c0cc87a115c2 0x19c2345c2d50f5a 0x1ace0d0819f088e 0x1ee42b08aa903f1)) (q (w 0x15242a187c30f6a 0x6840cd87990a96 0x258e16a87ad03f3 0x2f9a53dc19b10d5) (w 0x117422c80a30722 0x2b8638986b69553 0x6840cf84471552 0x258c16a87ad0bb6))) (q (q (w 0x29ee53d87b5037a 0x182c5308c390f71 0x2f9e255860a9553 0x123253dca7b0f31) (w 0x1b144e04bef8206 0x1ee425583ab0d66 0x176c30b85f30bbe 0x1ec453d87c312c6)) (q (w 0x258e16a87ad0d16 0x12ac359873711c9 0xb543d681990f42 0x1a2c3d889630f4a) (w 0xb5621984d48333 0xb62345c1db10f5 0x10744c4487b81ce 0x47a53dc52f12c7)))) (q (q (q (w 0x1a4a654c0ef00c6 0x47c17680670552 0x1a4e2f381df1952 0x1d140b684ad1485) (w 0x1a4c0658af913fe 0xf044c4841f0826 0xf066548465074a 0x1ed45a285610f85)) (q (w 0x323a349c5490a96 0x2aa411b474582d2 0x315c3d887370956 0x290e570895893ff) (w 0x67c2f985d90f6a 0x2a82554c4470342 0x1ed43dc8b01126a 0x2a860ce85450a7e))) (q (q (w 0x21ee0cf819d10f5 0x21ee43d86b30d0d 0x294a570c2a705d1 0x66c0cf831b016a) (w 0x294a57cc1990f3a 0x6643ce819b033e 0x66c550895294a7 0x178c30b8aa892a7)) (q (w 0x27fa550c87b0f42 0x254c55087c30d66 0x67c52146b38f32 0x4aa4a9c4470342) (w 0x325a4ffc7130e4a 0x2fe43a087b9074a 0x1ed4223815b095a 0x122c3d8879912a6))))) (q (q (q (q (w 0x1e9443d87a10626 0x290e0cc879d0d66 0x325c3dc84ad17f1 0x28c3cc8a430782) (w 0x2be43d8877b14a6 0x6643ce83130916 0x254c3da86b30f4a 0x17da1e0c87b0f42)) (q (w 0x1ed42ec83c103f2 0x21ec3d085e312a6 0x1a0435f845c83f3 0x6643ce80b1088e) (w 0x1d740cc879d0e1a 0x105427641f983f2 0x105624285fa8783 0x3212359c7310c09))) (q (q (w 0x6643ce83131292 0x56c21289268ef7 0xc1c2af837d0b66 0x18dc37682bb0a0a) (w 0x2c44ed86c10d7a 0x1ed43d8875d072e 0x17ec2ec84850912 0x67c145854b0be6)) (q (w 0x6643ce81a10336 0x185c0fc87ad0bc2 0x1c7a0cdc77b0f4a 0x1e620cfc5c30b8a) (w 0x27742dd419b8336 0x1d7405884630722 0x1ed42ec85f70912 0x1a4c300855f0ac2)))) (q (q (q (w 0x1eb42f081a1033a 0x1e740cd87c303f2 0x1bb433c89330332 0x1cc434086bf0cfe) (w 0x1e720cec7990c6e 0x6660ce81990e1a 0x12242fb85d9046d 0x1eb42f081990eba)) (q (w 0x28040cd87c303f2 0x66e03381268333 0x16ac2d984170b25 0x68601b83a0833b) (w 0xf420fcc30706f9 0xe0c3b4423780aa 0x13ce1c384f28707 0x19a2282c3870ccd))) (q (q (w 0xffc63b4387870e 0x199e2ef8bf48b77 0x21a2334c5df184d 0x150461b467f8bd2) (w 0x51619481448d27 0x2f822a0c5410d15 0x5ec5bf468b8016 0x1c7e1398c748e1b)) (q (w 0x2afa3aec17515a5 0x9b45cd47698bce 0x103e25c840e8ef7 0x14d22d3c5a71839) (w 0x2f7a298c5310b8e 0x12ac5de4535854a 0x103e214840e8f33 0x2a123cec5e30be5))))))) (q (q (q (q (q (q (w 0x1ae458047a181ba 0x113c068846a8f4b 0x1ec62a5879c8f5b 0x1c823dacbdb0211) (w 0x3740f847b98186 0x21a62dc88ea8f87 0x91c43dc99b0a3d 0x15844e342478496)) (q (w 0xeac28e49538862 0x2d92500c4f11337 0x7741004a43909e 0xc0644a5380c6) (w 0xeac23540c98016 0x232c50484589543 0x30c5ec4a099102 0x3b405d81209553))) (q (q (w 0x10c42198758957f 0x58c0b6874295a7 0x17142de89a095f3 0x240098718968b) (w 0x139a5b2c757001e 0x22f443243c18782 0xe644b948bd8996 0x6642b1845d08c6)) (q (w 0x10f424d84e896ff 0x2ef64608a609737 0x2f66027805308f5 0x66425984b911fd) (w 0x2f7e34e836097b7 0x10ec0044be18e62 0x59c0864bf5887e 0x28be0cc8a2e97f3)))) (q (q (q (w 0x20203fc19900fd 0x66403740818332 0x2a760cc8a9c80df 0x230fc1990c3d) (w 0x6644b940018332 0x18ae0cc862a92e7 0x18a24f4c19913d1 0x66433646298332)) (q (w 0x19be0cc866e8cdb 0x188a335c1990cd5 0x66410446238332 0x23fe0cc88fe8413) (w 0x2eaa597c199165d 0x66462c4bab8332 0xa6e0cc829a983b 0x16ca0ccc1991935))) (q (q (w 0xd0c6374c27884a 0x150c2a4884a986f 0x31be2ef880098b3 0x75a63ac8f90bee) (w 0x183a63bc6290cc6 0x19b2642c3430962 0x2b6442b4c8f8c52 0x23e264dc54b0a86)) (q (w 0xbb2656cb450a86 0x14f42974cb99116 0xf4a65ec4f503be 0x73c59d4cc38332) (w 0x1cfc34e83629677 0x5bc1a18c85198b 0x13c42bd88ec990b 0x19b43258130998f))))) (q (q (q (q (w 0x492098c62913d2 0x19840ea464b80d2 0x10c42cf41d58cd6 0x332e2a48c949993) (w 0x492666c4ab14ad 0x3c38a4ccf80c6 0x334642380130012 0xf22669c62b07a5)) (q (w 0x2a4266ac427074e 0x32cc4ce4a918646 0x32ce0e885850692 0x114c2f480f508f9) (w 0x80c01481fe99af 0x90411f814a8053 0x14c40d282aa8483 0xadc01085148557))) (q (q (w 0x6641c34515856a 0x14ca0ccc3ab075a 0xe1e2f281e10776 0x336625484a30d5d) (w 0xb9c17581d91361 0xc4462149b18bc6 0x310e1c98cd28623 0x334e22c80b3014e)) (q (w 0x1f6a4d0c5e71341 0x37416b4cdb8a86 0x35c2344cdd852e 0x1adc43a8cdf897a) (w 0x14de0ef853699c3 0xf6c28581a10a19 0x32f20d0c55b0aae 0x3cc5a24ce38bce)))) (q (q (q (w 0x33960258988968b 0x20ca287c50f109d 0x14c29648338bce 0x339e2ad85590a5e) (w 0xb2c2eb809b07cd 0x23362ad855d119a 0x75a674c0c10eed 0x3cc1764ceb84a2)) (q (w 0x2f1618d8bc499db 0x334441e84470f31 0xf841ed848b0912 0x1832677c33507ca) (w 0x15ec1ab4cf1953a 0x183c25b8a9c86af 0x17640d04cf38c1a 0x2dde5bb852499eb))) (q (q (w 0xbaa67bc56511fd 0x33d2601c2e91806 0x25d45214cf98a92 0x167c384888119f2) (w 0xf941f083db086a 0xa245b282690af6 0x216c1ed83e507c2 0x2152521c7db0516)) (q (w 0x10525b2ca4319b6 0x199c4c488470c32 0x15645b2852d19ce 0x21542ef855b07c2) (w 0xd41d04a439486 0x315c3338cd096cb 0x1434630850a99f3 0x2a8e0278aa298c3)))))) (q (q (q (q (q (w 0x26741898bb90d0d 0x213c2ed885b0fe2 0x33f6079812499f7 0x155c1c883970a1d) (w 0x12ac61a846c8a1f 0x3406223895899ff 0x85c42788e30a19 0x238e2ad85570436)) (q (w 0x20ce2ad85591065 0x156c2ac8cdb0ccd 0x33a43ca4d03908e 0x3416189836099d3) (w 0x17da683c4851311 0x341c5658ac719f6 0x14bc673852d039e 0x156419f85df0a86))) (q (q (w 0x290c40b855b07c2 0xd9a67dcd030fb6 0x11f2681c34302ce 0x150c4194937926e) (w 0x33ee3ed8cfb100a 0xba2684c2b308c5 0x17744714d0b8542 0x14a417648e3909e)) (q (w 0x14a62f185db0542 0x2cf41898b2d0de5 0x1854427885b072e 0x290c40b879d0342) (w 0x2a82686ccfb10aa 0x32c1898397189e 0x17142ec82ed109e 0x14a43f880b11a1a)))) (q (q (q (w 0x111c52188170bc6 0x33ec42a883d0756 0xf2430a89ee8a53 0x238c447839710b6) (w 0x1aa439e8cdd0fe2 0x1b3436489ab050e 0x14a4402833f1842 0x1ddc41e84470756)) (q (w 0x155c2ac848b090a 0x33ec42a8a43102e 0x12245fb883c8a53 0x33ec42a8a43102e) (w 0x2b0442d4c4f908e 0x1d5c100828d00aa 0x25b428182490356 0x13c434b869910da))) (q (q (w 0xe5c4b58cfb10aa 0x205c1348cf5109e 0x25ae29488471486 0x14a44b58c4f0eed) (w 0x17141aa82e88a53 0x86c10b85e311f2 0x236e46d836092d7 0x2b0630a835710b5)) (q (w 0xcfc1b089810d2d 0x176c3f88c4f8626 0x3436521881704d2 0xb2416680c10661) (w 0x344610d82111a1f 0x17dc2f086851079 0x14a44b588051a1a 0x171417445299486))))) (q (q (q (q (w 0x20142f188f912d7 0x1f6a686c335067e 0x6041b345298a52 0x1e5606087949a27) (w 0xd5a674c17b19d1 0x216c2a4884f04d2 0x215429487db0a96 0x290c40b834319f6)) (q (w 0x16f42e582c88a53 0x2a8c07981ec9a2b 0x7cc0f54d17824a 0x14c63241f38092) (w 0x7d40f7850c98cb 0x3466294855b0aae 0x1f6a68dc053077d 0x3141984d1d91c6))) (q (q (w 0x262c2eb809b07ce 0x7b42f182a1163e 0x86c10b855d0422 0x7bc67d8a430ab6) (w 0x18921f3c5290bb6 0x9a4688877701aa 0x176c0f78a43102e 0x14a41f381dd100a)) (q (w 0xb0616083070146 0xb04312c18119d1 0x3fa160ca43102e 0x122c3bb80ff81ba) (w 0x215448085fb107a 0x176c19f81cf19f6 0xf9c0ee880503ea 0x2b0452188170a52)))) (q (q (q (w 0x290c40b8269067e 0x77440281f511c6 0x33ec42a852907ce 0x73c13488ee9583) (w 0x18941f381dd100a 0xb2414a8a43102e 0x2b0442382c10bb6 0x205c19e852903de)) (q (w 0xf9c0ee88051486 0x6044bb42c18a52 0x73c521881704d2 0x211c1f381dd100a) (w 0xb0416682951582 0x189629485db03de 0x56c5808c990df5 0x1ddc244811f107a))) (q (q (w 0xc1c2e585f70c4a 0x13c16082c7059a 0x9a42ed88e307ce 0x73c42a8a43102e) (w 0x7d410b8cfb03e6 0x17e2160c52903de 0xf9e521881704d2 0x73c34a88791369)) (q (w 0x205c16087f10a52 0x122449d45f99486 0x56c55185ed0bd6 0x2c15685f907ce) (w 0x85c2ae82d303da 0x33ec2ad83e50436 0xab616087f10a52 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,124521868339641412000743429),(19,8560104494653659848837),(20,1044931881915957381),(55,47189743978924118719482548885188149265),(61,544759511306622050728527675525),(63,47522051017481406482645613344060481540),(64,69786619946881769815988435559662125073),(65,1153027620096704575),(72,127006949040225),(100,98966516703367),(126,117659959230615),(127,3800421126440300625945),(128,963869838073323654),(149,208914793406524),(152,214020291254243630300654520572190951057104303491694596),(156,140753059455129),(162,8117436686676624883865),(170,436879402572398617),(171,25636462686),(172,1153027618216861757),(204,30226798337544528532512789),(205,7969754636150751002757),(206,77380144848956866029813934),(207,74055192926565672638808217),(208,134156191072485),(216,1315111018065862660),(217,1315106069726666756),(224,3210026235790281318420),(227,810742502202318980),(228,19647332212727234408218646),(229,8412562074958963245224),(230,1026919682631049348),(234,32038674285319895036256262),(235,1324114368627269638),(244,819750800968704134),(245,1035923583082487942),(246,1035927981531652230),(248,56630687481876),(249,1035925232752582793),(252,1153027619291398205),(259,508966138433749040),(260,1769972931565568044),(274,1711543784623677472),(281,77379554359459282855035026),(283,180329101525060),(288,8744747577974843482260),(291,108210298300736012535848998),(292,1477234008655077393),(295,1396146124410445839),(297,9445818439364976648352),(299,128452426897000134244352014),(304,13825794191),(321,633896029395852148002358796433),(322,8892384591956164354210),(323,3547447),(329,8855301951524280041616),(333,51177427936563469212387987540404125700),(341,589330189420618157237992784041),(342,9482684897117263306807),(351,73753035317191154129739940),(352,129204764418217),(355,103366241058964),(360,75867068865325044331724948),(362,193520556310545),(371,104465886920854),(375,154487893917728),(380,864795044384964763),(384,9076897086833086128283),(385,9003056068993060806820),(392,1387144422915194909),(399,117268165960611931365933084),(401,8633945525139679756445),(406,8633927506343123763357),(407,215426352397781691466688806934),(409,103915929854108),(425,12886466742),(427,508963389520199728),(431,436896998114246721),(447,80273342496835),(449,548888),(451,8560329705974398263431),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(458,195719848542285),(462,27985223757),(464,13691822212),(465,15302434948),(473,812187196989031197201966596121),(478,1108013066782941337),(479,126457663250566),(480,9445746396616225054880),(485,360326457660178440),(489,15053020595190753755202),(491,923326993851793540),(494,932334193106534532),(497,986377388634980484),(502,8634116662475879710870),(505,633898146676450631113330000044),(514,193520556695584),(515,1612345298024800335),(519,227056735150159),(520,1153049062989807768),(522,140753059455191),(554,119861130453138),(557,423386198426812436),(569,576945348234292206312541716633),(571,69521167678161807717236870),(573,999917878962077846),(576,135802303979668),(584,1878052727767580698),(595,193520556793888),(616,1715924790650994720),(620,74357239909522245437104278),(633,222108194734179),(635,15436906723),(642,218259904036963),(644,3481969),(647,129208186863685),(650,6247229765882061438279230744051718),(660,15772033190),(664,1071984270166769830),(666,1031423831812808851),(667,74357719596934552016576681),(672,9076883578782177681577),(693,13429734148748914294828),(697,13135613063734913171476),(698,131957301805228),(699,59379131383868),(702,1612350795918622799),(707,1157531219186810932),(708,15053047628335000698926),(712,131957436039342),(713,131407076245678),(723,68917073721241569603158151),(724,1040437078246555702),(733,16108069005),(740,436900846404632596),(743,4169459609949052469280),(760,1099010815800647895),(765,17181769944),(766,74357940935341591244529842),(767,16846110906),(783,1751936540138848260),(784,247718872373993480),(785,1751958533056086060),(787,436893148883714056),(788,1823994134176776196),(789,1842008532686258180),(790,7748447747163028619411),(791,14942340130748496445506),(792,3416172),(793,2924873),(794,9482653373565111894068),(795,3547445),(796,3449113),(797,9924825742699498405954),(801,1445673074249875464),(802,154486752968712),(803,3514649),(804,3547417),(805,7969754636150751019153),(806,3416349),(807,77380329122715877623849120),(808,3547421),(810,1040432131183132807),(811,3547423),(813,3252517),(816,3252519),(818,3350823),(819,1071984270166999137),(820,1126026915805282482),(821,1783483730447679532),(822,1819512527466643500),(823,1842030525603495980),(824,229254751731762),(829,3416373),(830,463926292795129878),(831,968374537145360519),(833,62129185759302),(834,712759),(836,103366375415941),(837,1035946675980648595),(839,25636356161),(840,25635987503),(841,1085494515534733448),(846,3547457),(847,80273342496875),(849,226504764604424),(851,4169419061608480645128),(852,3481929),(853,3514697),(854,119308287156310),(855,14610298737421724516418),(856,231453774987314),(857,3539004),(858,92368775725188),(860,2941269),(861,25636298817),(863,3514709),(865,1053947328648847525),(867,188572754493520),(869,104465887043719),(871,1026900988382969956),(872,864771401797632064),(875,131952670416977),(876,1098977826827509908),(877,3557179421),(878,1080944183911415920),(880,963850593599782998),(881,819735405523927094),(882,1035908187637710950),(884,229255422976068),(885,3449189),(886,3481957),(888,508963389520183334),(890,3449191),(891,3481959),(895,2271899778577775274351287710793772),(897,25637150830),(898,74357830281905344559374511),(901,9445602264932722991264),(902,53330676531229),(903,684627416702812184),(905,227055728476210),(906,1008886589873487968),(907,810728206269186100),(908,657604719426961424),(909,77682118017914992174899336),(910,73751227189444172354920472),(911,77379812613877415105822880),(912,7084373967159050666048),(913,4949472509237594499126244993605780),(915,1715933587817988144),(916,7268841412844082880644),(921,3137893),(922,1396163717603188786),(928,3579091736498885148704),(930,193520556761113),(931,8560329705973257527465),(936,1950092727203282966),(942,436893148883689497),(948,576949881743031782161245421718),(949,1724912745834758166),(957,62126769414176),(958,1098984424098521116),(963,508962289069072444),(964,47832447205398),(970,1058445428503257116),(972,4169428084752130916414),(974,140753864818871),(976,423386197419827220),(978,1535784104560877606),(980,47832447229974),(982,1540278906014343187),(984,1153055661200171177),(986,3468379716618840883220),(988,58035191665068833410031680),(990,195719848542244),(992,5838921781),(993,463918594066161684),(999,1657386792057839633),(1010,1035926876180766772),(1019,1491011),(1020,1080990366486618164),(1029,1396163717603188789),(1038,9002835366219214913669),(1040,98966516015165),(1042,63777589254200074196631684),(1044,824251101054427268),(1046,51682885484566),(1047,6752319063033396625460),(1049,1058473471284535465),(1070,1540287703718486098),(1071,1107989974220185750),(1072,846776247090651269),(1073,25636356151),(1074,188022797295638),(1075,633896029395852146353091379345),(1076,4026949652),(1077,7584129060),(1078,3416421),(1079,1607847196761096240),(1080,1387141674270367769),(1081,9002880402216092672153),(1082,3383639),(1083,188570942341128),(1084,3383607),(1085,108210298332287599078989862),(1086,2287643992258695602198),(1087,25636380727),(1088,3416445),(1089,74356907723996135383269511),(1090,59380138229840),(1091,59380138229792),(1092,454916894987231264),(1093,1071984270166614182),(1094,10330568524683647590420),(1095,210014305050686),(1096,66498963579883003948712076),(1097,3210048751038095368212),(1098,423372453524684838),(1099,23019110462),(1100,1540282755446104086),(1101,1396149973036736534),(1102,1396163717401862197),(1103,22817726484),(1104,434205),(1105,3383679),(1106,3137917),(1107,25569247294),(1108,6308741180),(1109,5838979132),(1110,188022327394359),(1111,3579060207452061868061),(1112,3121521),(1113,62129789771856),(1114,11363464594523139842073),(1115,1612349146651205702),(1116,2810197),(1117,3121473),(1118,436900846740570134),(1119,3137889),(1120,1724931989905735712),(1121,3121461),(1122,2941271),(1123,2548021),(1124,1603336998251692068),(1125,3416405),(1126,74357940975856943178858630),(1127,1878030185027371028),(1128,228704928792608),(1129,972861642084778017),(1130,125357211033664),(1131,227056533880894),(1132,3514721),(1133,1391648023146627120),(1134,3449173),(1135,24785488329527494355091468),(1136,3113149),(1138,210013029670967),(1139,3137857),(1140,4169428067158266871840),(1141,5503418388),(1142,4058747620860099018790),(1144,30240126795801),(1145,8633945523490613698722),(1146,1387138925356941337),(1147,1724940787072729168),(1148,134155989614775),(1149,140753999036645),(1150,5839003677),(1151,262470492037476332793191841836),(1152,140753864761559),(1153,9076622340864785694855),(1154,140753864687799),(1155,369312763308326932),(1156,1098981675319402643),(1157,9445818439365111021737),(1158,9076901584935490994326),(1159,436900846270603296),(1160,1720437186975481918),(1161,1108020210789826710),(1162,1098981675453816980),(1163,9076843046387410083975),(1164,1535760461839351828),(1165,2924885),(1166,3726683700737352171540),(1167,8781695141206178586793),(1168,869295345141883030),(1169,186921540542484),(1170,1909563628957499421),(1171,436893148883714068),(1172,6641553030194527731764),(1173,7895931627206777421888),(1174,8892375584755768656008),(1175,725165861937872960),(1176,127554691555464),(1177,3383655),(1178,2941285),(1179,74357129233564150579642518),(1180,508967237341282352),(1182,8560329678483520290951),(1183,9445818439365110866080),(1184,7969862734086948462728),(1185,27716862014),(1186,963854442091814998),(1187,3121509),(1188,2531388),(1189,1040449173949046870),(1190,1873559574641508400),(1191,5838962708),(1192,292766964819312678),(1193,508962289740120096),(1194,869298093920936096),(1195,5838905373),(1196,22817841234),(1197,35738289143840),(1198,69823657410009289765077124),(1199,7969754636151019479173),(1200,9003038032051945513128),(1201,131406002446470),(1202,3449175),(1203,3137879),(1204,1724930340168548422),(1205,1108020211259728038),(1206,3449161),(1207,3449143),(1208,3137847),(1209,32039596730626465721270276),(1210,25502294117),(1212,604187283354563639420124758212),(1213,8855504636049311998088),(1214,22818234436),(1215,18740379517029239962648584),(1216,3416124),(1217,819738700903809047),(1218,2891836),(1219,53331683147808),(1220,117661570228358),(1221,100617461989524),(1222,1540284404713799750),(1223,53332152991764),(1224,436896998114246724),(1225,210562315862086),(1226,2793801),(1227,1441187618577842208),(1228,1098981675453816996),(1229,1612349146651181143),(1230,1396149973036736550),(1231,23690199102),(1232,1040432131183288470),(1233,7584096311),(1234,210562987049040),(1235,6510215223),(1236,292764214899187720),(1237,3514711),(1238,2810167),(1239,2695449),(1240,70729171034457117501440150),(1241,53332152991809),(1242,1396151622304178214),(1243,186922480082973),(1244,1080989267109191734),(1245,140753999036597),(1246,140753864818919),(1247,188023401275417),(1248,188022797295686),(1249,208914793013293),(1250,1585329197751713824),(1251,486442091439161376),(1252,193521630584864),(1253,53332622671904),(1254,633898146528692003996467200157),(1255,633898146676450631113330262220),(1256,1400671166997774358),(1257,21542830140),(1258,4026966036),(1259,208914793111597),(1260,508943595894923317),(1261,22817841172),(1262,129757876101316),(1263,98966515687445),(1264,3121493),(1265,25569034260),(1266,9003056068993060470804),(1267,105565197238297),(1268,1787965337157812228),(1269,141303351869537),(1270,1153027620096827559),(1271,9445818464107210014801),(1272,14026547255),(1273,74357940935336641831592114),(1274,62871263824369476659413128),(1275,125356405727284),(1276,4362510356),(1277,4362510361),(1278,1477242806694625348),(1279,4169419078102296264754),(1280,1612349146651205719),(1281,7248429076),(1282,3375212),(1283,125356539945014),(1284,27985068109),(1285,1481701871268823048),(1286,369333656914919432),(1287,8633945525140149616802),(1288,227055459901495),(1289,53330005368857),(1290,27984953364),(1291,92368640614409),(1292,1612349146651058246),(1293,864776896871931929),(1294,15237506057473788264470),(1295,2793753),(1296,73751559406503730701631636),(1297,9076667379610442653865),(1298,2810165),(1299,18858262548),(1300,1396151622304055321),(1301,436896998114246688),(1302,188022998622278),(1303,945820043848148902110520942636),(1304,633896029395861152452834492561),(1305,35738154885152),(1306,27985322085),(1307,1062977070778040484),(1308,1108020211259728022),(1309,9076770979996205047831),(1310,53330676473909),(1311,228706002673696),(1312,226504764604484),(1313,15772164273),(1314,819740897712480277),(1315,117659019255903),(1316,3506236),(1317,62870046267194771252543621),(1318,1108019664322748569),(1319,193521630584926),(1320,209464549187678),(1321,8560113501852780404871),(1322,6509994013),(1323,53332622688288),(1324,193520556818497),(1325,135255501349080),(1326,135255501242549),(1327,794689),(1328,210014305050718),(1329,105565935607982),(1330,3137895),(1331,1108019664926867681),(1332,134156593717473),(1333,12886466733),(1334,127008962560166),(1335,117657945956485),(1336,187472101801992),(1337,134155519844545),(1338,123709488111797),(1339,23958749244),(1340,62129185456164),(1341,609136625549358436973200851078),(1342,74357239914028594649227462),(1343,5192853989890187460090664479752364),(1344,9076811514592278274246),(1345,972895730301067411),(1346,51682885156884),(1347,229254953189412),(1348,12544812896396155289620),(1349,33249260460539738727956502),(1350,45084003508249),(1351,564567155771003225575670390932),(1352,633896030576466281221154160797),(1353,24181099080591836279111688),(1354,12544812889799420968980),(1355,1107994922022486151),(1356,103366240018453),(1357,131957435981998),(1358,33551491928950896100589612),(1359,186923754954777),(1360,1540287703248683030),(1361,972869339471618183),(1362,73752444805181622010978437),(1363,25636298807),(1364,7969808679346279424133),(1365,633896029395829624506663829661),(1366,22885007420),(1367,486443190145482772),(1368,1535786853340037188),(1369,968374536138596406),(1370,77380144799408473029337248),(1371,77380144799408472357863581),(1372,77379554476576516559077533),(1373,12654736679682808512532),(1374,23019012164),(1375,7969961813278951940243),(1377,1107986125592780823),(1378,972865490711134341),(1379,15504023768),(1380,140753663484120),(1381,132506655138008),(1382,1107986125592977431),(1383,633898146528692006746655572128),(1384,1040435979809603759),(1385,131951059804241),(1386,103366240837765),(1387,126458199326803),(1388,1080981565830127687),(1389,62129655382064),(1390,27918188606),(1391,124807187701924),(1392,1107989974488637606),(1393,1477242804748034056),(1394,124806717800596),(1395,5838962743),(1396,77380144848943669407244448),(1397,56630687752212),(1398,5839003708),(1399,1031423832416747653),(1400,1108016912255041711),(1401,1107986125795221654),(1402,1612349146651205670),(1403,1040435979809628310),(1404,85771571437601),(1405,117659959222405),(1406,391848905736060960),(1407,306262368525139988),(1408,1612345298226176038),(1409,47834259267606),(1410,74357940782199410422628500),(1411,29621892683360896285032473),(1412,1099002018633621687),(1413,1013428676367671477),(1414,47832782577689),(1415,229254952624153),(1416,140751918243993),(1417,118209782243481),(1418,9076870068535266418886),(1419,819740898450972726),(1420,1035913683047817277),(1421,25636298814),(1422,125355601207437),(1423,103366375415972),(1424,104465887043734),(1425,140753059111093),(1426,134702926586006),(1427,306262368525123592),(1428,436886549196644360),(1429,1878104410854039620),(1430,1878038432035807252),(1431,14647012062339038109700),(1432,53332421361696),(1433,1396149973036507155),(1434,153933775577107),(1435,1396161518378606614),(1436,279253415614423060),(1437,1612380483403702373),(1438,1612350795918647366),(1439,981897982156210240),(1440,62870636594536924620849285),(1441,25636356155),(1442,9039945045841385169049),(1443,170427993727001),(1444,3137817),(1445,1603343596663906372),(1446,7969961814377993674887),(1447,25502244924),(1448,27918082103),(1449,3113067),(1450,108312969494662),(1451,25501900859),(1452,1612345298024325127),(1453,1603340847884836932),(1454,1603340847750348851),(1455,1612345298225651719),(1456,175926223003680),(1457,999917878962077719),(1458,13691822229),(1459,195720251220036),(1460,25637544127),(1461,981902380337037398),(1462,4362559520),(1463,22817759300),(1464,65289927183388373549236359),(1465,1477236207812411397),(1466,1715930838434857028),(1467,886432171481282684980134993958),(1468,73753367367585630828937367),(1469,100617461145637),(1470,6510051360),(1471,841833382890330332720156278790),(1472,486424498045157408),(1473,14942340134597927993410),(1474,14610298741271156064322),(1475,170981440864318),(1476,279253415614455833),(1477,134153036538019),(1478,9445602263833278390417),(1479,609136625549340423124380074134),(1480,3416253),(1481,229260321923140),(1482,229255758520388),(1483,9445818439364976574609),(1484,19647332235249081641074710),(1485,77380144799411770892746909),(1486,609136625549358428175966994566),(1487,23689986068),(1488,60479649857568),(1489,131957436063918),(1490,1396151622304178198),(1491,1396151622304153625),(1492,11437445232199360462895),(1493,3456759802610970293228846808983953707041439748),(1494,62129319837763),(1495,9076653868811560542377),(1496,208914457567285),(1497,140753864679577),(1498,62129655570512),(1499,210563054059570),(1500,229255758520380),(1501,210564060848188),(1502,4169428084752600662048),(1503,609136625549232319139190980758),(1504,127008089899108),(1505,486444289657110548),(1506,4169419078101356683293),(1507,7969961814378463568020),(1508,1031424932129874068),(1509,3579091736498884837398),(1510,4169419078101356781621),(1511,74357129233564152391721113),(1512,3137596),(1513,51681207689245),(1514,436900844458475549),(1515,131404995559591),(1516,999917878961823879),(1517,262472003526792244406432153644),(1518,187473041481750),(1519,1950094376940568624),(1520,1715907196317302832),(1521,188022797295671),(1522,972865490711117959),(1523,210014103674967),(1524,463922444504809540),(1525,463926293265309778),(1526,73753367372096930460377261),(1527,123159866687513),(1528,140753864892647),(1529,756691059329900678),(1530,8634089656273022886021),(1531,56631359103041),(1532,1261043631469543432),(1533,815243902068105350),(1534,1040457421293019271),(1535,9445818464103182475345),(1536,1540287703718486038),(1537,74357424264358147099312296),(1538,74355948493304303493226628),(1539,130857387728993),(1540,140753864810725),(1541,210014304976975),(1542,508966138433749072),(1543,1477242804748099601),(1544,25569378366),(1545,193524851810384),(1546,24092983358),(1547,3984951637365200814100),(1548,59379131318292),(1549,1031423832416821381),(1550,262470492037476332793527459884),(1551,1603340847884836900),(1552,12617964804669589348377),(1553,633896029395852145253445492884),(1554,131957436039345),(1555,9445818463007429492817),(1556,1387141674270367764),(1557,1013431976714576025),(1558,436886549196644374),(1559,1585320400517308441),(1560,1049451976231035014),(1561,10330613566177009647636),(1562,1544788004341030967),(1563,175926223011865),(1564,127008961847393),(1565,1031427680908943508),(1566,35738289143837),(1567,27985068100),(1568,1040435979809603750),(1569,262470492037444807593115566084),(1570,1396220891536703513),(1571,77379554490087314904318097),(1572,1013416029299327124),(1573,3615931166605422510100),(1574,1153055660529459416),(1575,35737819324464),(1576,8006855301975522820230),(1577,193520556818457),(1578,103366241173652),(1579,127558449897625),(1580,128104446869604),(1581,1711429987586285621),(1582,1153055661200564440),(1583,73753035317191154062360708),(1584,604186074354943536044875022504),(1585,9076798002144061571207),(1586,9076770979996205637767),(1587,140753663467736),(1588,1261025489527685137),(1589,8560081976655523029127),(1590,1878054926186635317),(1591,135801900679222),(1592,1441187618913443865),(1593,968373436022988947),(1594,1099005866923573302),(1595,30830043577577798159613956),(1596,9003056070092773687460),(1597,8302007694811383079048),(1598,1657386792661819409),(1599,131957301805245),(1600,1108019664255647913),(1601,140753663361193),(1602,6510092348),(1603,4058720597062372016160),(1604,108209708004949294739537926),(1605,1535741218305245192),(1606,8560329682331811217544),(1607,262463237744553761983627837444),(1608,8560329674634894049415),(1609,1441205211435089980),(1610,127558718521527),(1611,1040457421293019305),(1613,1049456372263813191),(1614,981897982155882520),(1615,1860047126156558374),(1616,25501802525),(1617,25501802541),(1618,193520556818449),(1619,8302034750497363517593),(1620,6752269527285920596103),(1621,423386197889835061),(1622,1040450273460691094),(1623,53332152950806),(1624,9003056068993060470933),(1625,56628540252207),(1626,436900845263781917),(1627,1031423832416788613),(1628,74357719601440899416244374),(1629,5839003670),(1630,9076870067985376010409),(1631,15906414724),(1632,15906414729),(1633,262470492037476332792856092678),(1634,1724914395572043808),(1635,4169428086951623770150),(1636,1657386792662081584),(1637,125908578394281),(1638,53332152926240),(1639,7969754636150751019143),(1640,1008926177124515936),(1641,6896281735733753003434645613879302),(1642,1477234009930588228),(1643,999917878961954963),(1644,119687567288493311217205314),(1645,15772492007),(1646,11437373172956055117849),(1647,188022327492633),(1648,187472571678745),(1649,1071983720276615337),(1650,117661570228361),(1651,1108014716520554631),(1653,1324119320187691014),(1654,9076766458802244731033),(1655,8670947100776257691751),(1656,945817323174641849851623981100),(1657,115456216144786130077171756),(1658,15772483813),(1659,2292182188181057955849465059819566),(1660,4827787959671130970311132712542361),(1661,15772475569),(1662,7969961814378463568008),(1663,3579060201954503745558),(1664,22817841239),(1665,175926222913561),(1666,1441187619047645232),(1667,1013429226996031622),(1668,1531261260795387941),(1669,1107989974220185766),(1670,8671014668515435618367),(1671,604172774473611121171744719001),(1673,11806353092076257017881),(1674,135802303979684),(1675,569517707998417786279260528776),(1676,1099007517064044713),(1677,126457663250599),(1678,129208187002980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695762,get4 s2695762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3435589fd10b5 0xeac58087570df2 0x211c4278183072e 0x205c2f6848b1a32) (w 0x73c67d88551486 0x32c0f843e78a52 0x49c09280a30abb 0x7cc42a883d07ce)) (q (w 0x56c294821719f6 0xf9c2448d1687cf 0x85c67d81f302b6 0xd5459241f38a52) (w 0x86c079848911f2 0x14a40fa82171486 0x2bf210bc2ad100a 0x290c40b82690626))) (q (q (w 0x20f40f982c10fe2 0x143c4c841f3842e 0x211c41e84470756 0x7cc2fd848b0912) (w 0x7bc0fa8cfb10aa 0x27ec3bb41ef8a52 0x290c40b81ef03e7 0x7be3ed82c10fe2)) (q (w 0x7d62ad8557146d 0xeac1bd815b1455 0x211c41e8cef088e 0x33e462b848910aa) (w 0x156c1f283e107b6 0x15640f785ab10b6 0x300210bc5fb0aae 0x3745f3873912ca)))) (q (q (q (w 0x178441e857b0956 0x21e46228376855b 0x2c44ea8a05060e 0x176414b884f0ac2) (w 0xab44dd85f30fe2 0x216c2ad866710aa 0x155c2ac81ef0b56 0x13fa160c2170eee)) (q (w 0x13c41cb8a1d0dce 0x213c1d5857b0ac2 0x216c4de81a110aa 0x155c2ac81ef0b56) (w 0x6862fd8485107a 0xe5c1edcce108bd 0x17643f8884f0162 0x37422381a10bb6))) (q (q (w 0xb044238485107a 0xb062fd82170eee 0x199c223879910a9 0x122c2448847107a) (w 0x7bc2d5885b0ab6 0xf962fd85570ab2 0xf9e2ed89fb0fe1 0x199c42a82ad0be6)) (q (w 0x7bc2d5885b0ab6 0xf943bb85570ab2 0xab61608817067e 0x33741cb8b2d0d0d) (w 0x1fc442783130162 0x3740d085db0bb2 0xab44238485107a 0xcfc2fd83e50eee))))) (q (q (q (q (w 0x23fa0d0c2c1102e 0x10bc203888f049a 0x112418c830b0a3e 0x15ec5da89331146) (w 0x281450189d509e2 0x156c2a7866710aa 0x176442785611056 0x155c0f785ab10b6)) (q (w 0x85c3bb80b10ab2 0x178c2f98b230fe2 0xf6a156c1a1100a 0x121441e8397088e) (w 0x1ddc05882ad108e 0x2c8c3f885fb042e 0x178c2f985d9109e 0x2f3210bc1a1100a))) (q (q (w 0x20cc42a84f1072e 0x1fc410b88170fb6 0x216c2ec884f1646 0x155c2ac81ef0b56) (w 0x68440285e30be6 0x85e2f08a4c8343 0x33d421888b3109d 0x156433388550af6)) (q (w 0x211c30b885b0ab6 0x1842156c1a10c32 0xcfc61a88990ed6 0x205a160c4ab01ba) (w 0x156c333885517ee 0x85c41e8559055a 0x6ac0ff43db8bb6 0x10be1898c8487cb)))) (q (q (q (w 0xf6c3f882ad102e 0xb5c04a851487b7 0x4ac0e98297056e 0xa1c18989b513ae) (w 0x1cdc440873f0c6e 0x347204ac33f111e 0x1e5462a450f8256 0x1fc42e58307062e)) (q (w 0x21542f18805012a 0x211c30a885b0bbe 0x684156881707b6 0x2543f8850f1056) (w 0xcfc44787371102 0x177c2f18855100a 0x216c15688171056 0x6841ed88470c2a))) (q (q (w 0x20140e789b48a1f 0x156c2ac88330a5e 0x223c0e78d0c8a53 0xa1c29488550de2) (w 0x4ac39288a30e62 0x143c52e87f10626 0x216c15688170916 0x6841ed88470c2a)) (q (w 0x296c42745298fb6 0x211c245850f0a52 0x2e5436a43db87b6 0x14a65988cf08a1f) (w 0x201415086cb1199 0xc1c2948335067e 0xe744518605044a 0x1b54369869d1102)))))) (q (q (q (q (q (w 0x16b421284d50dbe 0x60430e885516da 0x155c2ac84c90cce 0x6840f7882b0ab6) (w 0xf6c3bb82ad102e 0x339c683852c8a53 0xf862ad83e10ab2 0x13c4500893509fd)) (q (w 0xe5c1f088550af6 0x121442d883d0ac2 0x68429488470c2a 0x7ca1f0cd1d0bee) (w 0x1fc4156881707b6 0x146c44a41f387c2 0x12ac61a8cff1132 0xb0606e833f0582))) (q (q (w 0x15843ed83e50a01 0x1cdc43681ef09e2 0x6f40fa43e1911e 0x25442787f10fb6) (w 0xa1c16d81cf07c2 0x185442d888f0e7e 0xcfc06e82c1108e 0x178442a8805107a)) (q (w 0x20ac0f985df0bc6 0x1ddc15688170342 0xab440b83e707b6 0x336c0d0c3db0eee) (w 0x213c2a487da83e7 0xab62a587da83eb 0xf6e0d082c190b6 0xf862b084311769)))) (q (q (q (w 0x7cc42a81a10582 0xe5c28784ca8583 0xab40d043e58862 0x1bbc35f8d00855b) (w 0xab442d856109fe 0xe5c0f9885509e2 0x211c30c8901107a 0xcd444742ad8582)) (q (w 0xe5c27f86e71146 0xdda1f3c4f10ac2 0x7bc10d821114fe 0x7cc42a83db07ce) (w 0x211c30c82ad0bb6 0x7be0d081f50582 0x1bd442e85b51335 0x12ac5f3873912ca))) (q (q (w 0x12c40b48bbc83e7 0x15ec5dd860c83eb 0x86e25584ca8423 0xd7444742ad8862) (w 0x1c1c39d812b0b3a 0x1bcc49986f71102 0xf22160c57b0ac2 0x23421aec4ff0c66)) (q (w 0xf6e2188397172a 0x142427f83c30b35 0x223c39b873b10da 0x15841608b3d0686) (w 0x213c42d84f10af6 0x150c2a4854b10aa 0x7bc40b81a10fb6 0x225c44c876a8343))))) (q (q (q (q (w 0x7be19f80dd11ca 0x18041f3c9e112b1 0x146e4b48a608a1f 0x266a294c2c11679) (w 0x146c39c85b50dea 0x146e1d5857b14c2 0x4aa02fc05f0249 0x239c1b0454f97c2)) (q (w 0xe5c22f4557911e 0x156e06781088ab3 0x13fa2d6c1cf15e9 0x182a0d8c5030362) (w 0x2cb22f5c4af0b06 0x2dba2fcc0b1072e 0x188c37e4625872e 0x16400086748c67))) (q (q (w 0x27a2000c27100b6 0x36c315444f889e 0xc2c301467581a2 0xc5413683608dcf) (w 0x1bde05887a08de3 0xa74104c2090cbd 0x158c300465f83ae 0x1bf62cc86008df7)) (q (w 0x21aa0ebc20903ad 0xce433642098356 0x111c50447578682 0x1e5622085ae8eef) (w 0xb523d0c3971191 0x2f436741838306 0xc5c30242d5818a 0x18ac1d8846a8fb7)))) (q (q (q (w 0x2f405043b18cea 0x18ac31283d28143 0x1fc62b486028ceb 0x201624c849b167d) (w 0x183240bc4470ab1 0xf14085482b867e 0x20ce223845f08d6 0x12cc25c877707a5)) (q (w 0x211e1d383d2907b 0xc3e18781ad0579 0x2a3a3f8c3150fe1 0x213e0c380c10652) (w 0x87242ac1e70a65 0xbb41a78351034a 0x166a42dc1a105d6 0x1c4a201c4030816))) (q (q (w 0x66622383970332 0x183a205c163099d 0x694174489985ea 0x68410e48b3834e) (w 0xfb60d083ec843b 0xfca38dc1a10e35 0x68419643f38342 0x23260d08978865b)) (q (w 0xc8a466c1a1141d 0x6844e743238342 0x238e0d08aaa91a3 0x2b3a361c1a10d85) (w 0x68451848ef8342 0x260d08008926b 0x3a433c1a110cd 0x684009400f8342))))))) (q (q (q (q (q (q (w 0xa160d082848027 0x308a49dc1a11399 0x68414149698342 0x23ce0d088f28507) (w 0x26c24bbc1a117e9 0x68454849798342 0x6860d082aa9323 0xaae0c381950f19)) (q (w 0x21ca4d8c0090e2d 0xcec33648738bba 0xc7e311831e936b 0x273600480130dc5) (w 0x2a824e7c8cb12b1 0x3c4d849fd9172 0x6e42b7850c9363 0x2d4155456f8a8e))) (q (q (w 0x7b2507c929140b 0x4c35a4a1d80c6 0x6e41024a318012 0xde41a788f2946f) (w 0x2c43b24a4386fa 0x2d646444a4d8fbe 0x2a3e29e8c7894ff 0xad428a822106c1)) (q (w 0x2a4618b877e8a2b 0x2aae3b780b10fd1 0xb32560c3ad08d5 0x140a567c1a70346) (w 0x2c43f94b2589e2 0x2d43b14b2d8ef2 0x1dc25acc9df0eb6 0x2b025b6c7eb0162)))) (q (q (q (w 0x1a40934ac181d2 0x2eee2b0850696df 0x2a3e2ee81bd151d 0x2ef61d584f106b9) (w 0x2f861d28c970fc9 0x2fd605c80bf0e29 0x30060ca81890f09 0x308e2ee81bd1331)) (q (w 0x1d3261ac4f11911 0x3c00a4c45886e 0x1d92644c0090026 0x3143874a45948a) (w 0x1ff264cc75b017a 0x11c0fe4cdb81ce 0x339e15489a099c3 0x33a60c481930e85))) (q (q (w 0x2732518c00f1461 0xd3c10e49cd801e 0x33c615089a099df 0x4162558105099d) (w 0x33ba67ac1df1881 0xe646214cef86a2 0x294057862a9887 0x33ee2c0860c99f3)) (q (w 0x33fe0f0853d0401 0x32f263cc1bd18f1 0x32f62f38c971536 0xd82680c61b1275) (w 0x26843dd43618d22 0x7340ff4d0d834e 0x19843574d118052 0x89e11381b28cc3))))) (q (q (q (q (w 0x290c47182730645 0x2ab268cc1871a2f 0x49a68ec9b70636 0x262c3cf4d1f83f6) (w 0x23145804d218346 0x18543fc48c59542 0x17645f0879d1516 0x1faa545c7ed0a92)) (q (w 0x23163f68a8b118a 0x150c53dca7b0a65 0x348e54d852e9517 0x34962a1853314d2) (w 0x624245895f105d 0x34a654b85329a4f 0x34ae0c4848b0241 0x32ea696c0cb1605))) (q (q (w 0x176c5828d2f8196 0x34c6051835b0bc6 0x1ce44b287e508cd 0x231406d86289a67) (w 0x87c0e781df0cda 0xd0419c897905ce 0x1faa10fc7e3066a 0x36c5f083a70cea)) (q (w 0x1ddc4b2886508ce 0x183c39b87391196 0x1d8c05280af043e 0x34842238d2f1a56) (w 0x34c43f184bd0146 0xce63f289b2843f 0xce42a181df177d 0x111c4d983a51a5a)))) (q (q (q (w 0x41443243398bc6 0x1fa2082c9ab11b2 0x87e698821f0672 0x34c410f88fd0f01) (w 0xce64e786d4843f 0x13dc2eb809f0719 0x25e60b78bca8ceb 0x25645dfc9e112e9)) (q (w 0x219419a889697c3 0x2c140ec80cb05d2 0xa841658329065a 0x1b6442d8b04912f) (w 0x2e443624d318542 0xb2c69880cb10ca 0xa8425e85e30bb6 0x349c6244b918146))) (q (q (w 0x17bc13080289a4f 0x22447180930832 0x32943a5828900ea 0x19c4af88750da6) (w 0x61c065882f10ca 0x238c3cc858680eb 0xbac13e87ed066a 0x1c5c154885b1342)) (q (w 0x1fa403a811f00ce 0x111c0c38ca91a4e 0x345a03ac4bd0bc6 0xc7a044c18f0c32) (w 0xbd412a822b8456 0x183c30586050c02 0x414397873d04c3 0x1d43b180890fd2)))))) (q (q (q (q (q (w 0x1f840518135097a 0x6540cd882e80eb 0x334a082cc490916 0x1041d388cb0922) (w 0x1d045e586d5026e 0x1f8c0b184cf1396 0x12f408287e9088e 0x1f8403a878116b2)) (q (w 0x1d60518d211722 0x1d2082ca231199 0x35c5814075843e 0x23aa10fc447026f) (w 0x1743534419862e 0x29bc0634587872e 0x23ae0c08ccc8f33 0xba412d8ce101f5))) (q (q (w 0x178c150832d03b2 0x20941c789f29723 0x34c405e80c506aa 0x2bcc17681a503ba) (w 0xd6c1508d2f1642 0x2e42412c5db0bc6 0x2882162c0bd058a 0x20942ed82a106b6)) (q (w 0x77c16886749723 0x2e4436582e903b2 0x2f244c582cb0376 0x7662ed85e30542) (w 0x30c168c4190029 0x1e6404c844701de 0x1d423281d90132 0xd5445941d9904a)))) (q (q (q (w 0xd6c0ec82130432 0x2ec16841d98bc6 0x1ec2168c4470186 0x299429246758c2a) (w 0x19d43cb857b111e 0x1e44475878d0756 0x1e6622384190eb6 0x232c0688c4308bd)) (q (w 0x12cc25c85250de6 0xb443cc40d181b6 0xcd40e781dd1a62 0x7646788b2105da) (w 0x176c2f182a100ea 0x7c437241d9904a 0xc07780c685a3 0x6d467747998132))) (q (q (w 0x348425e8896904b 0x20b244bc5db0bc6 0x1b443658335097a 0x1b2c07d48eb8196) (w 0x6d423288eb19de 0x30423282c5163e 0x1e9a162c0c5017a 0x209436846cb8efa)) (q (w 0xbb419681dd163e 0x1b2c1628b2115e6 0x176c44b80bd018a 0x76415081350bc6) (w 0x1b144658a88858b 0x111c5e484bd10ca 0x1e6407d46cb8196 0x119436587b90132))))) (q (q (q (q (w 0x23346778bae8d97 0x178c1508c550db2 0xa8408246d98bb6 0x29742a182d0820b) (w 0x41434480c7022a 0x1b2c36c80990f32 0x17d2168c0cb0bc6 0x2e2c063836b022a)) (q (w 0x1c3d38acf1166 0x176c2f182d10022 0x1b2e183894e85a3 0x13dc04d89f30439) (w 0x2c7c61186d1036a 0x176c51086cb0d12 0x6945798b2119e2 0xa842f182ed03ba))) (q (q (w 0x216c0da8b1e89ef 0xbb40d284f7020a 0x76416285e305a2 0xa20ecc0750542) (w 0x80a162c54b04ee 0x107410e828119ca 0x222c3a382651536 0xa9c2e982e70a86)) (q (w 0x34ca168c5e305da 0xb4422386bb097a 0x11940ec879f1a5e 0x1b2e4c986ba89ef) (w 0x1b663f587a51529 0x1fa23bec7ed0bb2 0x111c3f288c51366 0x146a3d2c1df039e)))) (q (q (q (w 0x1fcc3fc876301a2 0x1fa42fb86750916 0x1f9436c89b30a92 0x178c3f18075088e) (w 0x1e940ef87ed039e 0x73c03a877d03b2 0x3460ec84f703be 0x13de29184ef13c9)) (q (w 0x117446586d50e89 0x1ae635c8b3c8a47 0x152c1bb8b690b55 0x18143f983070516) (w 0x1cbc2af86350ac2 0x1adc35f8a031146 0x1f842ec87eb08ba 0x15242b087ea8c6b))) (q (q (w 0x186433a879d0fe6 0x1fe430b879c8db3 0x263c5f38a611936 0x228c36c87e90956) (w 0x119422e86b71406 0x2a1236cc7ed088e 0x32c30c87e90956 0x150c0ef82d10f3a)) (q (w 0x111c23286350db2 0x76406887e10f3e 0x150c4de407580ea 0x182c61c87ec81a3) (w 0x22c409541d994c2 0xf9e1f386048c6b 0x2b0467c46d9862e 0x232c41e89ab08be)))))))) (q (q (q (q (q (q (q (w 0x1d1622386870d1a 0x22323bec58d0a5d 0x111c22f87a5943e 0x39c2568978904b) (w 0x11740b987a4907b 0x111c4fe89588f4b 0x225e0b48bca911b 0x191c458c9ab1065)) (q (w 0x2316343868d1196 0x1a8a475c0e7195d 0xdd2207c40f074e 0x2f9408046a38316) (w 0x3040c48d2b059a 0x17d2080c48b0bb6 0xf9c30c83071a2a 0x4043c186d90fea))) (q (q (w 0x176c245844708ca 0x7ec33e8c748203 0x30469581270196 0x6ac24585db0312) (w 0x315c2a5880692f3 0x1e0c36c87f510d6 0x111c08081ab12f2 0x25e630a85fa8203)) (q (w 0x1a1408049938a96 0xc1c1f3410180ea 0xdd24f2c0c1058e 0xc1c19a815b0516) (w 0x183c26788070fea 0x12ac15686d907ce 0x25d440349f3888e 0x12ac517826093fb)))) (q (q (q (w 0x140c28384f10ad2 0x1cdc09a89e50356 0x16545c986a519aa 0x1bb435f872f13fa) (w 0x1d422389590d7a 0x9844f9878284c3 0x1ff45c986d50e6e 0x40427c8075140e)) (q (w 0x157c2bb41018d0a 0xc1c288850d0722 0x15240de8c3b15ca 0x3042ed84470ffe) (w 0x15de2f7820484c3 0x40403a868504c1 0xcc430b857484c3 0xa8c11f83f70be6))) (q (q (w 0xb34288850d0b96 0x15242ed8c3b15ca 0xeac27b4331837a 0x33fc1008801039e) (w 0x1b8c35b80631266 0xcc405180c308ba 0x1ffc2a481bd0a6a 0x223a198c5db088e)) (q (w 0x279639284f79146 0xcc24f9ccbf0a19 0x1d408082610d0a 0x30419682c68203) (w 0xeac35c845e84c3 0x111c4008a07100e 0x1ae634e87108663 0x1c4662c8c911095))))) (q (q (q (q (w 0x140c37786bf12b1 0x111c50fc4f113fb 0x14a44034a2f872e 0x20041d588010fea) (w 0x3743a8873094cb 0x204c3b9812b067e 0x2c1c3bc475190ae 0x2cf433886f2952b)) (q (w 0x2b6254ac4f1152a 0x1d442788a9513fe 0xb1c1668307052a 0x2d7416b475188ca) (w 0x7bc35e87450dda 0x158419f80dd08be 0x215c4098773072e 0x2cf43bc49ff888e))) (q (q (w 0x1adc43a89331842 0x111c1cb83ab08be 0x29943a880a313fe 0x1fdc22386150c32) (w 0xca453247518bb6 0xb1c3428331148a 0x28c342833093ff 0x1d444dd854b13fe)) (q (w 0x1ffa198c10100ea 0x1d419887518d0a 0x76c13a81fe8663 0x34940f086e293ff) (w 0xb1c56f8861017a 0x1d343c189ff065a 0x1d943fa85870db2 0x186453487a3100e)))) (q (q (q (w 0x161e2ed8543137a 0x3740f7874505ad 0x1b6640c8779067e 0x27fe183844707cd) (w 0x73c1004a45858e 0x37408582db00aa 0xa1c40c8779067e 0x1afc39789750c92)) (q (w 0x111c1cb845f0d82 0x291405185430202 0x40403a84470b0e 0x150c4de861914d2) (w 0x1a1a2c3c3310bb6 0xc1c14a82d71302 0x291606e82c7059a 0x12c196825d0a61))) (q (q (w 0x73c38882c903fe 0xb5c16d82d5052a 0x28c20c88c50f1e 0x204406e833f148a) (w 0x161c3ff87b70ee2 0x145c2a189bd0c32 0x176c03a84470662 0x152c533425d8202)) (q (w 0x10662bd81f28663 0x1ff440385879002 0x2ef2522c6850e23 0x26e440388010862) (w 0x29124dcca070ffa 0x12342fb854b0a86 0x176c03a846504ba 0x15e44f7425d8202)))))) (q (q (q (q (q (w 0x27be1d58a010792 0x27fe12e89ff1a29 0x1ffc3b887c31095 0x177c16689ff0146) (w 0x176c03a825d0b96 0x21ac403425d8202 0x28be517877293ff 0x37433e886b10ad)) (q (w 0x16dc4fe4a65945e 0x21ac1cb84470db2 0x29942a189bd0c32 0x4042ed80750fee) (w 0x9740d5807513fe 0xeb402c88768db3 0xcb41228c771582 0xb6c16b82950596))) (q (q (w 0x1d1606e84470e8a 0x1d419886d90ea1 0x287c40046d98bb6 0x7ba43bc397088e) (w 0xca4409833f0e8a 0x29405784810f22 0xb723a2c0a3015a 0x3074332860d19d6)) (q (w 0x12cc2b4856707a6 0x30844328507074e 0x21d445186ed1582 0x1adc35e85b7050e) (w 0x1d1422f891d0d82 0x21dc51780dd0cfa 0x68c2ed87f7088e 0x19f61cb85df0356)))) (q (q (q (w 0x1b6412e810100ea 0x26e236cc0750ea2 0x17dc2a5854314ca 0x6ac2ed80750cfa) (w 0x119436c848d04ba 0x97603a87510202 0x19f605681731049 0x143236cc5df1901)) (q (w 0x31e4068871b1982 0x6f42a485db09ea 0xfdc19885748e8b 0x144428685cb047e) (w 0x176c57282cd058e 0x253a198c1bd0a92 0x32c456f83070146 0x6f42a485db0662))) (q (q (w 0x172c65882cc8663 0xcc424648258b8e 0x15240de88250bee 0x4042ed846504ba) (w 0xa8c0da821c8203 0xcb412ec2cb058e 0x21de2b18cf68663 0x40403a86850fbd)) (q (w 0x2a2c00181cc80eb 0x16f41008203045e 0x126c00941018b82 0x2ac422c422f8932) (w 0x225e2568896929f 0x26e622f801b1915 0x2b024ffc2510c19 0x22e622389591172))))) (q (q (q (q (w 0x31da50fc26b06cd 0x1914086403d807a 0x28be1d088c88c8b 0x264a532c6a9079d) (w 0x122c5854a678916 0x6f441289ba952b 0x157c4a74ab18a92 0x24cc1cb84f113de)) (q (w 0x256435e86a90d6e 0x176c558494f888e 0x126411789b093df 0xb5c61f8686845f) (w 0x27024d8c297067e 0x12e41d388e512ce 0x259e39b86ba874f 0xd824d8c4471361))) (q (q (w 0x9ac33543418682 0x270602c810a86c3 0x77c16840db81b6 0x2b961d58b3c9563) (w 0x34ac5f280eb0d9d 0x1e3c245818912be 0xabc05180b516da 0x2bb61898aec960f)) (q (w 0x16645d84b2180ea 0x3744628cdc8b33 0x1abc550850496d3 0x12e425986711356) (w 0x20b4343868d0726 0xa5c22382d71362 0x18dc28a4505867e 0x3a407086b30d3a)))) (q (q (q (w 0xa5c189833f0a0a 0x191c35f883281d3 0x145633c868110ea 0x77c545483390e2) (w 0x2db64fd80749363 0x146a5c8c48b158d 0x2ef63b98baf897a 0x20ca61cc9fb0ec9)) (q (w 0x1442419c0b101ba 0x296261dc5bd0b8e 0x29664c086d5095a 0x111c34283e70ffd) (w 0x13ec3014c3f8626 0x19ec4408671056a 0x19ee61f8074856b 0xd7e42583ab06bd))) (q (q (w 0xe2a61fcc1515e9 0x111c5f54c77952e 0xeac22386ca97d7 0x7b612c81ec98f3) (w 0x32aa640c31314b1 0x257c3c24c8b867a 0x1b1446589b71802 0x122c39084bd10ca)) (q (w 0x1c8606584470c32 0x150c0ef888b1881 0x182c42183350af2 0x26ac39e8a611636) (w 0x185c42484bd10ca 0x1c860658721101e 0x20646568baf1025 0x324630c848b0c2a))))))) (q (q (q (q (q (q (w 0x212464dcbaf1085 0x1ecc40786171562 0x1d423287211922 0x324634287f48e43) (w 0x1a143fe4ca58c32 0x2c843908ca51953 0x2c425e8a848e43 0x111c2b08a02994b)) (q (w 0x152452d4cab8162 0x329606b8ca494b7 0x19640d980231371 0x32943b340238c46) (w 0x6ce59080750c32 0x1c840d98ca50edd 0x10c445e41b380ea 0x2c42914721895a))) (q (q (w 0x18cc2b549b9888e 0xe5c18582550c67 0x18046518be70c1e 0x1ddc39e84590c0a) (w 0x1b144d588cb1102 0x1dde255844710ca 0x21965be814d1155 0x1b54307814d099d)) (q (w 0x117435b88cb1146 0x16143368629016e 0x2194185831903e6 0x2ac440980df01ca) (w 0x202403a844708ca 0x324406584ab0f4e 0x18742ca80750eee 0x1dde0d98b210992)))) (q (q (q (w 0x10c4363c6c710b9 0xa245a048ab895a 0x109403387970eb2 0x1b7405a815b02da) (w 0x3ac5428bcb117a 0x5b622380cb01de 0x47c21980690eb1 0x2f2c45e80a302b6)) (q (w 0x7ca45ec447150a 0x2dc4f4866b0b0a 0x2b644c74a8580ea 0x21941858319150a) (w 0x215c45e80df01ca 0x1de4255816d1562 0x185c03a84650f8a 0xac40cc40df8706))) (q (q (w 0x227c22c898d10ca 0x1b5436988cb10ea 0x39622384310996 0x111c5f385971405) (w 0x6cc072807482db 0x1ddc06f8721095a 0x201a06fc1b30706 0x15e45f340e58d0a)) (q (w 0x1ffc3698c071146 0x1a145f082ad0e22 0x132a0ccc4c9088e 0x232c45186d502da) (w 0x5b6223845d0d6e 0x6cc3bb86170331 0x1ddc30b80df01ca 0x5b6255816c81bf))))) (q (q (q (q (w 0x37a0ccc4470a45 0x37e0d980751372 0x6ce479836d15c1 0x141416b82b50d0d) (w 0xcfc14b8313088e 0xad60ae89068563 0x1804265857917fd 0x26c21b6c4ab17ce)) (q (w 0x2bb43b345058bc6 0x12f45ee452380ea 0x111c10f8a8901ae 0x176403a85230162) (w 0x148e53380df0f62 0x1d943b380e70561 0x3743d442b18fee 0x148c158821f0fea))) (q (q (w 0x1e72158ca6700ea 0x17ea291c5490bb2 0x150c40947218a86 0x122c25e85fb0a36) (w 0xac459087671032 0x111c5f0477781be 0x21960fb82ec8f53 0x1cd245ec0e71119)) (q (w 0x1dda39ac8ad135a 0x4024c7c07513f6 0x178c0ef8505122e 0x4062a180d10b82) (w 0x158460b84f11026 0x263c40c881111aa 0xabc22384650a46 0x1ddc05882b101be)))) (q (q (q (w 0x32ac40c498f80ea 0x1d4158877716da 0xb6412680228563 0xc2c18c88f519ba) (w 0xac44198515118a 0x2db43fa829701ba 0x1ddc0588447131e 0x148c080402380ea)) (q (w 0x59c19e887c8203 0x253c52c88428563 0xc4c15784650202 0x145606f854b00ea) (w 0x1454420810106bd 0x1d4157844708ca 0x215a1afc0df0a46 0x1ea4424451597c2))) (q (q (w 0x20ce2568bea8eef 0x40422385150eee 0x37c03a82af08ca 0x22ac425451586be) (w 0x145442088510202 0xabc223846506be 0xd7e06f852300ea 0x128c53f83950cc1)) (q (w 0x24cc37684a98952 0x223427883ab17d6 0x256440986b70d7a 0xd7c40788110202) (w 0xabc22384650706 0x148c169802300ea 0x664407435f81be 0x1d41af80b116da)))))) (q (q (q (q (q (w 0x13e433d41998046 0x1fdc07487fc86bf 0x14562a488fa81d3 0xd7c03a842f01d1) (w 0x27a2011c1990046 0x27f40708cd9035e 0x13c44468beb072a 0x1af437688b9072e)) (q (w 0x3242070c44712b2 0x3062011c0230332 0x1e441838561016a 0x299c0448a4310ae) (w 0x210c3b987bb032a 0x4942e2886481d3 0x315c24581950bea 0x152c4a741998bc6))) (q (q (w 0x1d6c5e2877906bf 0x13c40cc875f0112 0x198644680cb072e 0x1ecc1558d170f19) (w 0x2f141af88488cf7 0xe5c330876f0cf6 0x404074435f89e2 0xabc223846506be)) (q (w 0x3a4342880081d3 0x1986342876486bf 0xfca33dc54318ae 0x2abc5e2477784ca) (w 0x21f605a88658636 0xd7c074867b1951 0x28c02a8a0c86bf 0x122c0ca8c49024a)))) (q (q (q (w 0xe5c07484471306 0xd7c44680cb0756 0xd7c074888d19b6 0x3a601180df00ea) (w 0x215c1afc28b06d9 0xdf233dc4650202 0x309a455c1870646 0x1cbc1af48b98abe)) (q (w 0x228c46586d50d7e 0x39422389590d6e 0x37c03a82af0cf6 0x1b5435b88a30046) (w 0x256435f872f1196 0x39622380e917c2 0xeac44684a917d5 0x24cc03a84f101c2))) (q (q (w 0x256435e86ed0d6e 0x3a41c180e5088e 0x396105877681c3 0x3a60d181a503fd) (w 0x7321afc0d71119 0x177c54544a98052 0x1d465280e08cf7 0x1dde0ad88f081c3)) (q (w 0x1dc2462c15b06f9 0x29924a7c84114ce 0x16c43648055084a 0x97c13288ad0406) (w 0x63c4c8837b1307 0xaea4c7c28b01d2 0x157c31b850d0356 0x26dc18d8d1d0d82))))) (q (q (q (q (w 0x263c5ac875b135b 0x1d943b982970756 0x148c157844714ce 0x17642f985c701a2) (w 0x260c455498f8a96 0x2d4507878d06f6 0xa2c074835b055e 0x6ac55d88ac9307)) (q (w 0x22ac1be871f060e 0xa5c074835b125e 0x22b44d6878c915b 0x210c14b83ab1306) (w 0x111c4c7876f0ffa 0x171c06885230516 0x253c2a585d90be6 0x24be68c878e915b))) (q (q (w 0x217436288cb136e 0x1dc4080884b095a 0xabc22384650a46 0x1b4c39e836c929f) (w 0x1b1443a89ab1102 0x1a1442e880086db 0x3441b684ab088e 0x3a44a787510bb2)) (q (w 0x1d4456828b0a96 0xdb6070802301be 0x315c0cc855d18b1 0x148c4208771160e) (w 0x15762a487508333 0x1d464208c570ee1 0x3443308c571489 0xdb42ae87510bb2)))) (q (q (q (w 0x37c01180e10332 0x1064428419980ea 0x24ba2aec54918b2 0x1c42456c7ff0f6e) (w 0x22b42ec852301a2 0x255c2ae85fb091a 0x1d426484650d0a 0xdb4070802301be)) (q (w 0x35c0f840238332 0x1d4652802281bf 0x38625686f68047 0x298200dc01b0799) (w 0x9d410e41999146 0xcdc4da41f184fe 0x9fe1d5873484eb 0x13aa1b6c3431221))) (q (q (w 0x178c40043cd8916 0x132a275c5f3137a 0x151440343398672 0x258c5ce455d8ffe) (w 0x1c4604c82ec8def 0x73c53648ad83d6 0xe04621492f874a 0x12f40ae87b48703)) (q (w 0x27b460147b581ae 0x39c3c4494f85d2 0x258e02785328f13 0x80a4c1c2a71881) (w 0x132a498c93111e6 0x1c4037498f8daa 0x348c299406f827a 0x26b614580e880e3))))))))) (q (q (q (q (q (q (q (q (w 0x89e47a822710e1 0x16aa47ac5e71971 0x307a4d8c26304b2 0x18bc3ab486f90de) (w 0x15ec60388008eaf 0xc37b49b58af2 0x961cc80248def 0xa5c19f88db056d)) (q (w 0x26e61508cb691b7 0x1c124dec5d91899 0xe144b947058bce 0x25ce2f28b8e870b) (w 0x340249bc5e9126d 0x2b3c19849ed831e 0x9765c5825c8663 0x21da412c5bd1049))) (q (q (w 0x35415848778aa2 0x91e0e882468563 0x2602207c429081d 0x2b43da49fd8636) (w 0x225e06b88968f6b 0x22b2506c55116fd 0x72c063820b0016 0xa842f186890596)) (q (w 0x5f402e810e818f 0x22b6056877e8397 0x283e0bd81810eb5 0x1e42456c8ad0ec1) (w 0x2e1c5d44a43816a 0x1832522c33f0b0a 0x29662a98555176e 0x682532c33f0f91)))) (q (q (q (w 0x8542c6869319ca 0x2a161328cbc8343 0xa6a544c1890191 0xa6e18782bd035e) (w 0xc3e0d381a505d9 0xb42545c5430f39 0xb460ef85171a1a 0x150c28280510e8d)) (q (w 0x96e12d821c8a0b 0x2aee1c7838b0e8d 0xada542ca8519c5 0x14417342998532) (w 0x182c12a860e959f 0x2b860be8c688c17 0x339a583c26f0e91 0x29ac1494b2181d6))) (q (q (w 0x162633785888527 0xd2c07389d11139 0x274628a87c6913b 0x1d325a0c5e318dd) (w 0x4b43354b6d8866 0x11b45618b0096ff 0x2b0e1d588751266 0x323a44ec4bd1139)) (q (w 0x164c2d74b87853a 0xa361468202971f 0x2ea63c881750ee5 0x20b25dbc42b09a9) (w 0x267a416c34b01ce 0x2f761bb84cf066a 0x9d25c5cb8b0f3d 0x2ffe1b4836304da))))) (q (q (q (q (w 0x20b260bc15b06f5 0xd3c4c1482d8956 0x64c27249839262 0x2dce02d8b729833) (w 0x307e0ef85e71a15 0x2062613c0630e29 0x310e25588130a36 0x19ce13886230ce5)) (q (w 0x23e25b3c39716cd 0x24362f48489121a 0x2d6a624c6bf08c5 0x31364ed891b9236) (w 0x246e1cb891b0ab1 0x24dc19a84a10c21 0x30c43ec4c5985ce 0x11f423f8c650836))) (q (q (w 0xbac2e285d511f2 0x319624480f30bd2 0x214c5638b671099 0x1cdc436855511da) (w 0x73c24485530c22 0x1482634cc65066a 0x23e42938853182a 0x11ec23e83a50b86)) (q (w 0x15542a98c690942 0x73c24480f30bd2 0x1cda290cc65066a 0x12242908c590c62) (w 0x200c07985530aa2 0x149e2c58b148a43 0xc4c398869d186d 0x170c23c45559762)))) (q (q (q (w 0x1cac3758b668c63 0x1fba58ac5510c02 0x1a2618386890626 0x1a241a18c11169d) (w 0x2c2440a4b4f8aa6 0x2f6449b4b09969e 0x2c2466b869f01ee 0x121458a884d0bb2)) (q (w 0x1e4a584c8031076 0x1cdc4fe87d90112 0x1efc58587ef02ae 0x2c562ed890482af) (w 0x1fbc2aa81571029 0x1a7a0abc551162a 0xa842ed89090cfe 0xc5c34487ef0f26))) (q (q (w 0x220461b8bb1060e 0x1cfc39b87d90d3a 0x186440a83430c22 0x1dd40ab85530aa2) (w 0x15561cb8bc482af 0x2c24250848502ad 0x55e401883b0a42 0x5a4344c4b1110d)) (q (w 0x2c40844b098aa2 0x55c5848844969f 0x55e41d85210eea 0x228c39885990c19) (w 0xadc46d86790c6e 0x22043044521852e 0xfbe1f780728b33 0x2622178c0f305e1)))))) (q (q (q (q (q (w 0xbb42c58475152e 0xdea46dc52f0a66 0x30fa54bc2030bde 0x7a2584c34903a2) (w 0x7a6297852d00a6 0x2d415b88c30c0d 0x12f45f14bc58636 0x191c35f88b097b3)) (q (w 0x2d448c89b69163 0x1c2e12f870a9233 0x21c25f1cc63077d 0x175a463cb47118e) (w 0x1d3a608c1a70352 0x25aa3a7c16702ca 0x21b45ad496b8b7a 0xa40358202982b))) (q (q (w 0x31961cb8b5a987f 0x27a2623c4c3188d 0x16f431840e381c6 0x43c00e84628c63) (w 0x232c36f8649015e 0x640844c698daa 0x2d5c3354019821a 0x1d43f34c6f844a)) (q (w 0x741c24cab8fde 0x43c231845d0076 0xe3423c403b8212 0x12145654cad8716) (w 0x153e19f854e995f 0x32de24586151629 0x23d265cc53b0a21 0x82c0f183ed04ca)))) (q (q (q (w 0x246048891287db 0x24ea489c48b1595 0xa1265ec1870c2e 0x300c1bd8cbf854e) (w 0x220c5448aa29807 0xbac176825f03d6 0x185453389050b8a 0x7f212fc5e30916)) (q (w 0xc8c1bc4883836e 0x25ac2fa4a89831e 0x150c6464cc18bc6 0x1be43558b72991b) (w 0x12144c946f994fe 0x25ee015897a9327 0x80452980671575 0x309a529cb2103be))) (q (q (w 0x152c4964a7f80ce 0x2dce30a8c5c925b 0x23ea613c5430f8d 0x176c68748fb8a8a) (w 0x8640d181a7041a 0x1b7453386b498bb 0x297438b87ab012a 0x1c00684890bc2)) (q (w 0x32bc0384cd38022 0x1ecc3718cd30f76 0x69c1aa8c8505e2 0x86410981a9034a) (w 0x178452e87170626 0x1c00886d10912 0x2acc37142f1801a 0xd5600680070022))))) (q (q (q (q (w 0x25436e854b0d69 0x1eac00680070022 0x32162a186b49567 0x1c0088ab30f76) (w 0x31743cf4ab3801a 0x4436882f11566 0xbc61aa800d000e 0x1ad21aac5490d69)) (q (w 0x1c00687bf0046 0x31763d78ab38022 0x29ea178c75f05e2 0x29ee0d481a5001a) (w 0x101c1d4c3a90791 0x32be225845c880f 0x61c3d98a550029 0x1c3af82f1032a))) (q (q (w 0x1f12669c011001a 0x11e266ac6171346 0x1b541d284cb0942 0xe5c51a843106ba) (w 0x1b3c3e284f10ac2 0x17ec28a85c30a96 0xbc42f08cd51766 0x34003875f0912)) (q (w 0x2b8c38c435d8022 0x1c008805500d2 0x25f40934cd5801a 0x1bbc35586bf19aa) (w 0x1b3c2b0839718ca 0x186453385150f8a 0x1784669835d0f66 0x2acc370848905e2)))) (q (q (q (w 0x1d7c0068011000e 0x3400380110d6a 0x1d7c5898c5c85e3 0x4400680070dc6) (w 0xf642ff42f185e2 0x304465885450aea 0x11143db85e10a26 0x11744ed86e10722)) (q (w 0x1cac46e889f08c6 0x1c008820d11c2 0x8640d481a3001a 0xb345c580a30bb6) (w 0xbc43cf81a70bb6 0xa3c1bd41a78346 0xc1c1898b8a8433 0x6a40d1830285e3))) (q (q (w 0x83428685750607 0x8361aa81a90346 0x1e6a1aecb9f0995 0xf44134805503fa) (w 0x158435287090b42 0x10c40d281a3146a 0x1c00886cf072e 0x17641064513801a)) (q (w 0x1c0088595041b 0x120a289c513001a 0x289461045a181f2 0x2c448d86e48d57) (w 0x119422380750cf6 0x1c3df81a9034a 0x313233dc011001a 0x150c38b86e50162))))))) (q (q (q (q (q (q (w 0x121448085fb0bb6 0xe5c2b0867b0dc2 0x1c28987b30c32 0x1eea33dc011001a) (w 0x1d7c0d38c570a86 0x144c3d9879b0cf6 0x3400380110d9e 0x340038595041a)) (q (w 0x165403845138022 0x177c10981a9034a 0x340038011190a 0x15ec31a859c80e3) (w 0x1bac63241a98ac2 0xbc409582138e56 0x1b9428986d10bb6 0x34003801100e2))) (q (q (w 0x228c38142f18ac2 0x1b8c39285e31166 0x1eac2bd80950256 0x1b4418980710dca) (w 0x3400380110a26 0x1c00882f10e2e 0x8343db4071801a 0x1c008859500e2)) (q (w 0x121423c4071801a 0xe341c5820d8bc2 0x1a435a42f180e2 0x2e9438b80c1024e) (w 0x1b8c472873f050e 0x178423f80cb01e6 0x32746448719090e 0x12840b3816102d6)))) (q (q (q (w 0xf741c583e305e2 0x56c038838d07ae 0xbc40b78cd085e3 0x1c41eb83dd07c6) (w 0x2ffc18a827485e3 0x15e4642866684eb 0x228c1b686110dca 0x12c421884d30da6)) (q (w 0x144e1a182f1071e 0x13fa31ac5431575 0x13c4606867b8786 0x15243678561167a) (w 0x1b3c62d87168ddf 0x1bbc2fb85d90bb6 0x1ce443688810dea 0x18d4372836d0e6e))) (q (q (w 0x121410684a10d6a 0xe2c1f1851319a2 0x1c41c683d707ba 0x284434a436d8bc2) (w 0x2e1a289c33f06ce 0x6459982d700b2 0x6631c896f021a 0xe341c584a10b41)) (q (w 0xdb42f0810300e2 0x1b942a1852c8b43 0xe3c30889110af2 0x6231ac0710716) (w 0x271466846ef8196 0x1784377847f090a 0x18d439c873d11b2 0x1684289826d04d6))))) (q (q (q (q (w 0xdb4371833f0d6a 0xf8c1bf869f0bc2 0xe341eb83dd0716 0x14da1b6c2f100e2) (w 0x244430886e50af2 0xdfe038838b071e 0xf5c1b684891939 0x144e03883e307ba)) (q (w 0xc5c38b80c11911 0x1a40c981270626 0xd9c13787190d6a 0xf8c508869506c6) (w 0x1b8c03883d707ba 0xe2c23f80f3098a 0xdb464e82f1071a 0x1c41f183dd07ae))) (q (q (w 0xbc62f084a10a26 0xe2c28985e108f1 0xd0c1788071071a 0xf7424384c485e3) (w 0x1b8a1b6c07107c6 0x14de07985138696 0x11fc289c5e90a25 0x14dc038838d0716)) (q (w 0x144c241436d86da 0xe341c5853706da 0x2bc314436d80e2 0x98c2c84537814a) (w 0x32142d0c5330a5a 0xf741c5838f0b2a 0x7d2308c51300e2 0x1b941b6870f0862)))) (q (q (q (w 0x1b3a0faccd10c22 0x184437285d907c2 0x330437a85ac87c3 0x1b3c53080f90e72) (w 0x12142ec84a108fe 0xe341c5820d0c32 0xdb419a82f1167e 0x1844372857b0a26)) (q (w 0xf5c1ee83e119a2 0x7d21b6c07107c6 0xbc459f836d14e6 0x1c41eb83e307ba) (w 0x228c31a86b483eb 0x5a421884d30da6 0x7d4079870f0962 0x1314241436d8bc2))) (q (q (w 0xe2c264836d07c3 0xf8c1ee85e1071a 0x2c3c00a436d80e2 0x1ad41bf80890e6e) (w 0x176407986cf0e1e 0x121453984a108fe 0xe2c1b68cd1041a 0xf741788b3f071a)) (q (w 0x7d403883d707c6 0xa5c3b540898bc2 0x3e458887170c1e 0x1214250847f0196) (w 0xe341c5820d0c32 0xf8c1ee82f1167e 0x17840fa807107ae 0xf7426280890dc6)))))) (q (q (q (q (q (w 0x32b207cc07107c6 0xe2c07c848318a2 0x1c404485e1071a 0xde4361837c8113) (w 0x2dac34f802281f3 0xf8c1eb83dd0112 0x122c482408980e2 0x22604486b483eb)) (q (w 0x156428382b30c05 0xe5c465886d1102 0xdfe2bd899a86db 0x1b82269c4c118c5) (w 0x1b82289c0bb0186 0x1b822acc0eb01de 0x21c22d6c06300ce 0xaea308c4470d56))) (q (q (w 0x246231ac94910d2 0x1e8422c46ab8636 0x24f222cc8cb10da 0xed4293406180c2) (w 0x1c0e30b88fa8ddf 0x15b428547198bc6 0x9e4191450b8a8a 0x216c153821c84f3)) (q (w 0x14b421084788adb 0x258c5ce476b8bca 0x17941da8a7c8f43 0x26404e81408f57) (w 0x125624a8132813b 0x50e0a182f90295 0x5de18b817706d1 0x32e217cc61518cd)))) (q (q (q (w 0x29721b4c5d909ea 0x88415e47b78912 0xc5c51942bd8446 0x216e25589ca8f7f) (w 0x155a434cac70fd9 0x5641ab4557867e 0x279430141598352 0xdf41bd8307066a)) (q (w 0x5662b0815904d2 0x1f1a0d4ca670f8d 0x166438448b38a92 0x1f1c2a481388b33) (w 0x11bc1f58bda8273 0x32c2cf859d05e6 0x80c092826903e2 0x7440c9806913ae))) (q (q (w 0x14943a585b5039e 0x1e7c3f28c7d06fe 0x15ec28b87ef0fc6 0x14244b287371102) (w 0x17dc2f087e70e76 0x1bd43e385490916 0x1f8419f888f0e72 0x4e430a87f30c32)) (q (w 0x22cc47c41398bb2 0x176424581390fbe 0xf6424d807a8273 0x7c636c87c680f7) (w 0x4e6245813910d1 0x1e020f8c48b03e1 0xd940ad816112be 0x1f9c07987df067a))))) (q (q (q (q (w 0xcc63d437f8d76 0x9a413782050e96 0x228c1bf43eb80ce 0x180c39887250d3a) (w 0x257a1bfc3eb0ac2 0x1f1c1bf88210312 0x1f8409c87eb0916 0x6a43f9437f98ae)) (q (w 0x2bf21bfc37f08df 0x1d2c41087e704de 0x136c0c9818908fa 0x122c2fd8ac502b6) (w 0x170c2ef8c570fc2 0x6a43f9837f03e2 0x216133808483e3 0xfac10081ab10dd))) (q (q (w 0x2bd40e787c700ce 0x1fcc3fc85610582 0x1fac24585fb0c2a 0x1fb462b87e10272) (w 0x1ec11741f183e2 0x24a03dc005017e 0x1822117c127005a 0x257c41082678426)) (q (w 0x1d2c2a181930fda 0x1fcc2b0826f0f8e 0x1fac0f8848b0352 0x27dc5e1437f8272) (w 0x1fac05180bf1042 0x1d2c21a8ada87d7 0xdfc245812700ca 0x4e43f5856107d6)))) (q (q (q (w 0x20842cc87ce86ff 0xdfc0c981890e96 0xdfe09c87eb0ac2 0x256a1f5c9d302ed) (w 0xdfc237447d8686 0xccc17b835886ff 0x2b6c134837d06f6 0x2b1407987ab00f6)) (q (w 0x1f9c223850e80f7 0x17d42e1807b0a4b 0x1fcc2b0848b0bbe 0x109409c87eb0352) (w 0x24a43f08619079a 0x1fb203dc4c906fe 0x24a43f5807b02b2 0xdfc3f086190992))) (q (q (w 0x1ee0d487f30272 0x4e43f585610a49 0x218c45289748a4b 0x149407987df0b33) (w 0x6a43f9807b0942 0x13241bf8929158a 0x1ee09c87eb0916 0x31941bfc733111d)) (q (w 0x329c3ef833f0a4b 0x2cf457283a50fce 0x1ec61587e10582 0x1fb409c87eb0ac2) (w 0x1ee3e381f10a86 0x9a43a58193045d 0x30341038425086a 0x19c3f6807b0942)))))))) (q (q (q (q (q (q (q (w 0x122c2b087c70a86 0x1ee0f881390fd6 0x11ba0f8c31708f9 0x1fbc03a407b80f6) (w 0x81e3f380758f8e 0x2a0c1548769077d 0x20bc5a6871708a6 0x11fc6188472845f)) (q (w 0x7d42e185c50192 0x8bc091812509b6 0x1ec41785e30916 0x208461e40c98986) (w 0x32462b87e10686 0x32610387df0f02 0x1284064859908dd 0x1662064c1390fd6))) (q (q (w 0x1fac0d487f30942 0x227c3f3422f8272 0x28c05c8717169a 0x1f7c4178d2b024a) (w 0x25d439588dd045e 0x3240c481a90fe6 0x4e43f5807b0916 0x208413783ea8193)) (q (w 0x64c0c4874b0f02 0x1fac2b084c91252 0x309c3f6422f8272 0x8bc1e68425176a) (w 0x1584064848b0bf6 0x8be3f981390fd6 0x8ba1f5c0ed0e2d 0x3c41f541a98352)))) (q (q (q (w 0xe9429487ec845f 0x1e7c117847b12ba 0x1fcc30c87e1040e 0x1ec06481a90c2a) (w 0x1ee24581390fd6 0x72a064c2650439 0x1b6209cc43305de 0x2a6c47a41a98912)) (q (w 0x1f7a103c47507da 0x1bd443d422f867e 0x62c5cb42ef850e 0x11be4f08a9e87d7) (w 0x1f1a23fc1650c89 0x18644e844db8e42 0x264c3e345998bc2 0x1d2c21a8bb48b3b))) (q (q (w 0x1fcc2b08159032e 0x1fac30c87ed0b3a 0x1f7a2ccccab0b32 0x16643e346098f3a) (w 0x16c411f80c88b33 0x22da064c2f70b66 0x1cac49986eb0cf6 0x2b72322c4f10e4a)) (q (w 0xdec18383351302 0xfdc4bd467b86fa 0x6fe0df850d0a22 0x76238bc9430d6d) (w 0x132c3f586d31146 0xf420ecc43107ca 0x6ac3de473380b6 0x17cc2e086668e97))))) (q (q (q (q (w 0x17223b4c5df0a7e 0x111c44b4781888e 0x1f964c284ca8f3f 0xf6a3fcccbf06ed) (w 0xd2418f43db82d2 0xbbc39c431f868a 0x1da2177c60d0e7e 0x17042fb43458c2e)) (q (w 0x2b22410c5df0cce 0x82c688482f8c2e 0x21be30b8c8290d3 0x18242f0882d0fcd) (w 0x152c30b85d90a2a 0x84e10986008c13 0xd142d587ed0abe 0xd162a5828b0c2e))) (q (q (w 0x56c2d5c4b11741 0xd1433dc5790cf6 0x18243f5828b0c2e 0xcac2c683f2868b) (w 0xd143e3432b8646 0x25d42da8b74868b 0x1fac4fb856112b2 0x1fcc25881d88c13)) (q (w 0x176460441d9868a 0x1f7c08087c6868b 0x11942cc86190d0a 0x219a080c1d90fd2) (w 0x136a13cc8e304f2 0x1fa42cc8619090a 0x4043f341d983b2 0x1794377410183b2)))) (q (q (q (w 0x216211808483b3 0x136e02d805913d1 0x243a2ccc5e9179d 0xcfc18f45e58962) (w 0x192e0c9864a863f 0x17562ea82e30905 0x762377c04303a9 0x109c26541d98a72)) (q (w 0xd2c64344cb895e 0xaa407a82ec8fdb 0x186c3ca482d8bd2 0x113c3574795851e) (w 0x113e255858310ba 0x1f3c2b08c150e11 0x21ee4368b4a8b07 0x314a098c05b0261))) (q (q (w 0x65c4fa48978962 0x22ce1328590914b 0xc601883f90741 0x232c1cb85610ae5) (w 0x8c412d457390da 0x9c4c5423185ee 0x9e0dd81df0a86 0x32d212dca170215)) (q (w 0x2d7c22748b782f6 0x2174236839b089a 0x259437a83950a06 0x12ac39b873910da) (w 0x24160f983ab09e2 0x1134227839b0035 0x28042368395007e 0xeac4828b0110ba)))))) (q (q (q (q (q (w 0x259439b886d0956 0x13c439c86f512da 0xfe034828c8037 0xa3606680d313d1) (w 0x2bda1cdc2f71229 0x177404d839b013e 0x245404c8af68137 0x26c2eb82fb05fe)) (q (w 0x177415084f50bce 0x143411f89988137 0x13d40f1821d0386 0x27e04d80110bba) (w 0x179c04f82a10e21 0x143411f82ce85f7 0x8720e1c5dd0386 0x14bc17d81c315e2))) (q (q (w 0x179c008809b013e 0x2bba04dc2a109ea 0x27e2ee81c51962 0x13d42f381e71a51) (w 0x2aec35a41c38542 0x13d404f809b0386 0x17745f6409b8542 0x70e04486dc813f)) (q (w 0xb3e2f383bb10a9 0x1c0d1830318bd 0x26e2ee84f50136 0x1642038c0710f89) (w 0x195217dc5ff07be 0x3dc32a42ff81de 0x2f406281c28737 0x340c0b38642889f)))) (q (q (q (w 0x26e29d809a8c87 0x1dfa36ec16b0ea9 0xfe44ee46db8db6 0x8542ff43f987fe) (w 0x112424843ff9536 0x8ae17a822a8923 0x222388c197188d 0x17740e282cb054a)) (q (w 0x8b41f747c5858e 0xfbe4d68070845b 0x15623dbc5e10f6d 0x3cc486455981e6) (w 0x149e29c852690ab 0x142a228c45109a5 0x152c01f44d38bb2 0x2564ec8094807f))) (q (q (w 0x322285c3b50ed5 0x3bc5b840c98462 0x8ae2a8822a8ed7 0x11622a9c5530b11) (w 0x82c0d04459872e 0x4e60bf81388343 0x236a063c5db018d 0x57c037417f8bce)) (q (w 0x16265a98c6e80df 0x9062dd82410285 0x127a2ddccef19e9 0x170419848db87aa) (w 0x179e2f387470a82 0x27ca482c0090385 0x13d42ee8a8f037a 0x243e30b89ba921b))))) (q (q (q (q (w 0x12c43f649198a96 0x1aec4738c368fdb 0x43406c8cf89237 0x33e42ad4929821e) (w 0x24a402d80590c56 0x88611085008ab7 0x1c52315c31b1169 0xb1a45ac0ed01e2)) (q (w 0xee429349298186 0x177c27a84d3001e 0x97e489825e8773 0x5cc19f8cc51055) (w 0x149e2a285f089a7 0x24f6194861906f1 0x13924a1c0a304b5 0x8724aec43b0986))) (q (q (w 0x15be2e982a70ade 0x42a17ac2f50aa5 0x258e02e8c0f135e 0x2dba4b6cbe30c61) (w 0x152c2f8497b8326 0x124c46d84c692fb 0xf3624583cd09da 0xdf44b086c3058d)) (q (w 0x26242d04493927a 0xa7404b8670898f 0x6c432c86230c3e 0x2c945ad80210452) (w 0x1ec2010c86d09e2 0x77c0bf40978c2e 0x10741038ce48453 0x222c47c87471262)))) (q (q (q (w 0x77c2e285d3054e 0xf540018a2e8c3f 0x188e27a85a1173a 0x143401881b90285) (w 0x13d42ec824113ba 0x112422583808287 0x2b8a120c46308ba 0x186424943818d4a)) (q (w 0x124e0c783290bb6 0x260a01dc0ad0075 0x23cc441465983be 0x182a3d8c34f19de) (w 0x9bc0bb48838956 0x159e2b3850e82ef 0x236e184829d1731 0xb6c67d888f03ad))) (q (q (w 0x8ba0ebc8791146 0x176408087e111f2 0x16743f3422f8a92 0x1764293459d80ea) (w 0x24f62e1896c8a4f 0x220402c89d703ad 0x1a5434b864311b6 0x75e0b38d0301aa)) (q (w 0x8bc2ce87f30fde 0x1ec3b181010fc2 0x1f1c2a488f90fbe 0x176403a87e7090a) (w 0x25b629b866c8c87 0x1cac39c86fd1055 0x9ac0b380d50032 0x1f7c321826d84da))))))) (q (q (q (q (w 0x1f1c2a4822f11f2 0x1f843f187ef0bb2 0x121403d87630202 0x1d43f3859d0fe6) (w 0x1fac5df860880eb 0x1d62ce87f300ea 0x5bc03dc4b114ad 0x162413a8a1e845f)) (q (w 0x29402c84db0c52 0x19244408c33021a 0x272436f86d50d3a 0x1d452f87e884eb) (w 0x18c203ac1010fc2 0xf9434184a1074a 0x16261fe81408203 0x16760bd831712a5))) (q (q (w 0xf4a304c6d5176d 0xcec68946318ab6 0x9d4597866b04d6 0x1b7c34e877b18d2) (w 0x272436a888116ae 0xe7430442758302 0x128c22687408677 0x1c042b58600889b)) (q (w 0x15ae2e2856e8947 0x33e22b7c431185d 0x136c087810d01a6 0x101459a83d30d5e) (w 0x10160b484a7176e 0x2702251c66f0945 0x2b43bc460981b2 0x12c420546438f2e)))) (q (q (q (w 0xa9405d8c548817 0x56c19a807a8dfb 0x242c129835b1256 0x24c408e837a80f7) (w 0x27bc1f9826304ca 0xc9c145854b0bf6 0x1ebc03d8321119a 0x233403a407b8c2e)) (q (w 0x13d429c809e84a7 0x23fc67d86fe813f 0x98e307860d081a 0xc9e3078c0b1839) (w 0x14e60ef8a851881 0xdcc62a811110bd 0x178c58a82a106de 0x1c0636a88968223))) (w 0x2c44ea47419196 0x1f1e2578c1c8ec7 0x241c32085b9119d 0x3efc0b1169e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2271793298505211346584496205070345),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,69952773377026010453851045877095014422),(13,115758558401770663369695298),(16,567608602384407780810456672514830122524678),(17,11342266455),(18,15200279257319177519109),(19,1040432131384615045),(20,1044931881915957381),(24,1613965),(29,841883855432492677154583322649),(30,30830043577577798159638532),(31,1085460430070161553),(47,7969714099905612619911),(48,8560329678483520364679),(55,5760466794301891623963564903137297),(56,1966243),(58,1474612),(61,72845676707539200691609686),(63,47522051017481406482645613344060481540),(64,69786619946881769815988435559662125073),(65,1153027620096704575),(66,16040190086),(68,80273342496881),(72,74357977851336739536420961),(74,508963387104223285),(75,1099010813183058089),(77,127008962437301),(78,6936696433976968110220),(79,1085494519158710445),(80,63475284052849770200481939),(99,569521333779792990280233484440),(100,77380144830929270763659426),(104,140753864810665),(109,1261055726097432583),(111,56630687506452),(112,436896996302168089),(113,14647012062338903851012),(114,77380144830940265879830703),(116,127555161366691),(124,9445602263833949544608),(126,117659959230615),(127,3800421126440300625945),(128,9039877491842276434017),(130,74356059200793093166407842),(136,7969862735188070768793),(149,208914793406524),(152,1753254225954763819422961832527388271059798458053058174982),(155,47834259267609),(156,436884899660726289),(161,326709624541782348964686844906725933555860),(162,8117436686676624883865),(170,436879402572398617),(171,7181353014),(172,9445602248435887300709),(182,62128917241876),(187,1441214007527841809),(191,596757225156504635872403407014),(193,193520556580881),(204,227056735281246),(205,7969754636150751002757),(206,77380144848956866029813934),(207,74055192926565672638808217),(208,72846340961480784500613289),(211,10939588632),(212,1099005317101199513),(216,107605171299158485925003268),(217,636375536251859229494211821730),(223,73753330478608783041175685),(224,3210026235790281318420),(225,131951194325124),(227,810742502202318980),(228,19647332212727234408218646),(229,1261043631469527057),(230,1026919682631049348),(234,32038674285319895036256262),(235,34156065406624964941316121),(236,1085494519158989007),(244,609138438975003871658447847592),(245,1035923583082487942),(246,1035927981732978822),(247,423386198091161625),(248,4362338333),(249,60480052535383),(250,1153055660126429337),(252,1153027619291398205),(259,594281345077893341827520979110),(260,11073888357),(262,1013431976379171014),(264,508963389520199740),(265,7248601189),(267,134155989606553),(268,9445818439365110792337),(269,193520556761168),(270,102266259734690),(271,5839003673),(272,13134568224772871036973),(274,1711543784623677472),(275,93098061459255695694307332),(276,596757225156504635872403407017),(277,32945590051500394952376348),(278,1207024624592855044),(279,6510092350),(280,105016045478050),(281,77379554359459282855035026),(283,180329101525060),(288,1531282152656896006),(291,13209264929289064030255),(292,1477234008655077393),(295,1396146124410445839),(297,869298643609600052),(299,128452426897000134244352014),(301,10330933365181262250004),(302,9002857884217687482516),(303,8892344054061557031062),(304,6678505071188846551193),(305,63472847843850045757980224514203009068),(307,59380540940348),(310,279806487847978715594323533849),(314,34156065550742352711573529),(316,77378373722796522057474193),(319,463918594737496114),(321,77378373745327714468077713),(322,1085473625552068770),(323,3547447),(326,1787965337627713540),(329,1080969476504428688),(332,1387141674538803220),(333,51177428023221085793878941840464576518),(341,869283249036984348),(342,193521630584919),(344,35737819324441),(346,369311114040885268),(350,1387137825576951828),(351,73753035317191154129739940),(352,1616854395546017857),(354,1085463728806477957),(355,103366241058964),(359,8560329705974398378119),(360,1040449173949063318),(362,8412530535465772695652),(371,104465886920854),(375,495452588020785190),(376,7932757550916841644097),(378,277332120254906593983395643436),(380,132506520920280),(381,1130535463905869998),(383,1040432131183157383),(384,9076897086833086128283),(385,1099005867796832419),(391,135252212474006),(392,1387144422915194909),(399,32038858784290777862602780),(401,869298643609600157),(403,7748160275083819210929260053585964),(405,42540184500305790092577785859863232669),(406,851279847053607069),(407,215426352397781691466688806934),(408,9002826355171669549204),(409,103915929854108),(412,454916894987272272),(413,55531847393312),(416,1720550983878541359),(418,17181761765),(425,12886466742),(426,1049464617057697924),(427,508963389520199728),(430,436900846270709780),(431,56631627538457),(432,119687825583426245176467500),(436,127008962543780),(438,1878060425020063797),(447,196270409703486),(448,1873559571956637704),(449,548888),(450,3911083585281550499844),(451,8560329705974398263431),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(458,195719848542285),(461,1040449723704950919),(462,27985223757),(464,13691822212),(465,15302434948),(467,47834057941047),(468,1477237307995709508),(472,8296352310013454361379438493581316),(473,812187196989031197201966596121),(476,8892371100950639181959),(478,1108013066782941337),(479,126457663250566),(480,9445746396616225054880),(485,360326457660178440),(486,77379554454054116684693657),(489,15053020595190753755202),(491,923326993851793540),(493,62129185759257),(494,932334193106534532),(496,609134207218054320003948789910),(497,986377388634980484),(498,62129185759326),(499,6778667068),(501,9445818439364976550033),(502,1044962119425319062),(503,127556302217379),(505,77380144857964065150337196),(508,127008962617485),(511,1130535463906132167),(513,1657386792527716423),(514,12987768894067814449177),(515,13209345994085242626116),(517,23623114781),(519,62128246087688),(520,1153049062989807768),(522,140753059455191),(524,62129319977047),(535,6510092341),(550,436899197473046560),(551,1080963426908545158),(552,9076811514592278274183),(554,119861130453138),(556,27985223716),(557,423386198426812436),(567,209463743324185),(569,576945348234292206312541716633),(571,69521167678161807717236870),(573,999917878962077846),(574,4362567712),(575,2951785310313561333768),(576,135802303979668),(584,229254483370010),(585,68917073622161277416874132),(586,121508518387858),(593,940868283690998363914722721836),(595,193520556793888),(596,574473093641755076055350427813),(611,609139043437913678975182946438),(613,23623114831),(616,1715924790650994720),(617,4058576463180920496153),(620,74357239909522245437104278),(621,1787965337627672585),(629,1153055660595527734),(633,222108194734179),(635,227056735281214),(642,8523413693229625057431),(644,3481969),(645,70126220951342823417462991),(647,7248584786),(649,7896021699202881994838),(650,140753999012009),(653,62129319952471),(656,34154552760099022364385300),(657,140752857784489),(658,508966138433806398),(659,132506520920279),(660,508963389520265281),(664,1071984270166769830),(666,1031423831812808851),(667,1823994134646661126),(668,8855477612800871121065),(672,9076883578782177681577),(679,4169419059958877970480),(681,33854018585804027250196524),(682,508962289807171613),(683,4169428067158132711472),(684,824242854582845526),(685,15090697696477651927065),(686,1049438776252465206),(691,6778667085),(693,72846230064824316528500898),(694,74356059173766546995822742),(695,1585329197751181337),(697,229255758520340),(698,131957301805228),(699,9482603831774214914184),(702,1612350795918622799),(705,4169428086949878964241),(707,8486321991167492415542),(708,66800715545543184231907476),(712,131957436039342),(713,131407076245678),(716,8191327264458147291289),(718,508962289740161053),(720,74357793388417197140459718),(723,68917073721241569603158151),(724,1040437078246555702),(725,7382769696),(726,7895967656007152246870),(733,69822587350213886613987490),(740,436900846404632596),(743,4169459609949052469280),(746,74357129229051205103542439),(754,53331683106848),(755,4888635188481052806275113529090196),(757,210013633912911),(760,1099010815800647895),(764,1878056573977665561),(765,17181769944),(766,74357940935341591244529842),(767,16846110906),(772,1261038133911388167),(773,25636356143),(776,3210048753788418170905),(783,72544109506565580791373993),(784,247718872373993480),(785,4990076949781591696450547596312744),(786,22817841243),(787,436893148883714056),(788,1823994134176776196),(789,1387137825643929625),(790,7748447747163028619411),(791,14942340130748496445506),(792,5679337159514505195038023350485017),(793,277331515939669825596911108140),(794,32988905898004),(795,3547445),(796,3449113),(797,9924825742699498405954),(801,1080949682677350421),(802,14056914439506230026321),(803,3514649),(804,3547417),(805,8302007703607811686545),(806,3416349),(807,77380329122715877623849120),(808,3547421),(810,1040432131183132807),(811,3547423),(812,8560329687830308921480),(813,3252517),(815,262474117966272348303336464390),(816,100065759387672),(818,3350823),(819,1071984270166999137),(820,1126026915805282482),(821,1783483730447679532),(822,1819512527466643500),(823,1842030525603495980),(824,229254751731762),(825,33853833920188962826453008),(826,1099010815330541737),(829,1153052909199818849),(830,3210039749337942302745),(831,968374537145360519),(833,62129185759302),(834,712759),(836,7248551968),(837,1035946675980648595),(839,25636356161),(840,25635987503),(841,1085494515534733448),(846,3547457),(847,80273342496875),(849,7121298999746992775313),(851,4169419061608480645128),(852,3481929),(853,45083533918237),(854,119308287156310),(855,14610298737421724516418),(856,231453774987314),(857,3539004),(858,92368775725188),(860,3023169),(861,25636298817),(863,3514709),(865,105015844151461),(867,3800466180030908219472),(869,47834259308609),(871,1026900988382969956),(872,864771401797632064),(875,131952670416977),(876,134155922505897),(877,92369446150194),(878,1008885487811174433),(880,963850593599782998),(881,819735405523927094),(882,1035908187637710950),(883,208914457518133),(884,229255422976068),(885,3449189),(886,3481957),(887,32039153918684608174850087),(888,1441214007528112173),(890,3449191),(891,4990064567963310287404147288637573),(892,5963283469650676715366617238921221),(893,25502294093),(894,103366240968851),(895,2271899778577775274351287710793772),(896,27918082073),(897,135256105328833),(898,8892375605650314944687),(901,1153027619224346784),(902,53330676531229),(903,684627416702812184),(904,77379554463065167384551569),(905,227055728476210),(906,1008886589873487968),(907,22885023806),(908,132506520658103),(909,9482657902458339401864),(910,73751227189444172354920472),(911,77379812613877415105822880),(912,140752992272553),(913,4949472509237594499126244993605780),(915,1715933587817988144),(916,7268841412844082880644),(921,1477224662806241285),(922,391851654850732082),(928,22884917273),(930,127008962420905),(931,8560329705973257527465),(933,195724143534178),(935,105562780213273),(936,8560316177025856176152),(939,262470492037476332793661743148),(942,436893148883689497),(945,4026966041),(948,1153054011731796065),(949,7969961814378463568007),(955,88514377457689),(957,62126769414176),(958,74357830281905344559308966),(960,436900846740176916),(963,508962289069072444),(964,5838921778),(970,8892402629996791210129),(972,824244503850426503),(974,140753864818871),(975,6510272537),(976,609136625549358428175966994583),(978,26297162135410487211532308),(980,7584129111),(981,8523409190731657134287),(982,1540278906014343187),(984,477902588124312915239213531269),(986,5838708761),(987,127557778710681),(988,58035191665068833410031680),(990,195719848542244),(991,35737819152413),(992,5838921781),(993,463918594066161684),(994,8449455562004655816817),(995,2150175607070007400802309477163052),(999,1657386792057839633),(1005,25501900829),(1007,238710573607624726),(1010,53332622835772),(1014,495449290693861408),(1016,208913987805229),(1019,1491011),(1020,633898145016045481903590367394),(1026,8302030241949530955840),(1029,1396163717603188789),(1035,186923755429908),(1038,9002835366219214913669),(1040,1071984270166917217),(1042,1112516666678747300),(1044,824251101054427268),(1045,210014103412791),(1046,118209782268051),(1047,132506655064257),(1049,56631627620439),(1054,436896998114205751),(1059,123314344715807602564980802),(1063,68916889154720540321357977),(1066,1044953324338995353),(1069,53332152909856),(1070,1540287703718486098),(1071,1107989974220185750),(1072,846776247090651269),(1073,25636356151),(1074,34156139355734144765370388),(1075,77378373745326065200660625),(1076,70126110063690805383864486),(1077,7584129060),(1078,3416421),(1079,132505648242857),(1080,1387141674270367769),(1081,8449478080004806123673),(1082,3383639),(1083,34156176199688194714189870),(1084,3383607),(1085,1878063173933506628),(1086,4169450604948015718429),(1087,25636380727),(1088,3416445),(1089,210013231177775),(1090,59380138229840),(1091,59380138229792),(1092,454916894987231264),(1093,1071984270166614182),(1094,56631627538454),(1095,210014305050686),(1096,66498963579883003948712076),(1097,3210048751038095368212),(1098,423372453524684838),(1099,23623114777),(1100,210013029638203),(1101,1396149973036736534),(1102,47833453879349),(1103,22817726484),(1104,434205),(1105,3383679),(1106,68009752068145200797679752),(1107,25569247294),(1108,6308741180),(1109,77378373691277921869865113),(1110,92369446961173),(1111,3579060207452061868061),(1112,1932092070575652884),(1113,131957436039359),(1114,8265109703064537825376),(1115,53332622712861),(1116,9445818460804647592017),(1117,3121473),(1118,56631627538487),(1119,3137889),(1120,1724931989905735712),(1121,3121461),(1122,1153027620096835617),(1123,32989040255001),(1124,73753330478608783041462468),(1125,3416405),(1128,77380144857964065150599372),(1129,972861642084778017),(1130,125357211033664),(1131,227056533880894),(1132,3514721),(1133,2398355985198422949910),(1134,3449173),(1135,24785488329527494355091468),(1136,3113149),(1137,77378373722804218773110941),(1138,210013029670967),(1139,3137857),(1140,4169428067158266871840),(1141,53332152950839),(1142,4058747620860099018790),(1143,77380144655277889642840224),(1144,30240126795801),(1145,869296994543542434),(1146,8781695141205171814550),(1147,1724940787072729168),(1148,134155989614775),(1149,140753999110373),(1150,5839003677),(1151,262470492037476332793191841836),(1152,140753864761559),(1153,9076622340864785694855),(1154,8855419053362740609158),(1155,369312763308326932),(1156,1098981675319402643),(1158,8560329707621384003716),(1159,1108018015055126709),(1160,1720437186975481918),(1161,132506655137945),(1162,1098981675453816980),(1163,9076843046387410083975),(1164,1108018012437782697),(1165,47833118375961),(1166,3726683700737352171540),(1167,8781695141206178586793),(1168,869295345141883030),(1169,186921540542484),(1170,1909563628957499421),(1171,436893148883714068),(1172,846776246755074181),(1173,7895931627206777421888),(1174,1085473624411111560),(1175,127008961519655),(1176,8560158547195238596744),(1177,3383655),(1178,77378373754332164943773841),(1179,8191327264456335212694),(1180,508967237341282352),(1181,77380144655275139454468253),(1182,74357977846845786507894990),(1183,9445818439365110866080),(1184,7969862734086948462728),(1185,10330933367938027298838),(1186,963854442091814998),(1187,3121509),(1188,2531388),(1189,1040449173949046870),(1190,1873559574641508400),(1191,5192905994554511962466671706652840),(1192,292766964819312678),(1194,869298093920936096),(1195,5838905373),(1196,22817841234),(1197,35738289143840),(1198,68010194893611054184792209),(1199,7969754636151019479173),(1200,9003038032051945513128),(1201,4169270419178391765009),(1202,3449175),(1203,27918000193),(1204,77378373745324965554774164),(1205,134702926586022),(1206,262463237744553761984097722374),(1207,3449143),(1208,3137847),(1209,70126220933327874010955926),(1210,25502294117),(1211,1013429776952729733),(1212,132506722246872),(1213,8302007703607811670161),(1214,1099010815330803881),(1215,18740379517029239962648584),(1216,3416124),(1218,2891836),(1219,53331683147808),(1220,117661570228358),(1221,100617461989524),(1222,1540284404713799750),(1223,228704928907344),(1224,77379554359460933263442077),(1225,132506252402857),(1226,2793801),(1227,1441187618577842208),(1230,1396149973036736550),(1231,23690199102),(1232,1040432131183288470),(1233,7584096311),(1234,210562987049040),(1235,6510215223),(1236,292764214899187720),(1237,3514711),(1240,9445818463007429484711),(1241,53332152991809),(1242,8449428503021012918326),(1243,186922480082973),(1244,1031424932129742981),(1245,140753999036597),(1246,140752992379096),(1247,188023401275417),(1249,208914793013293),(1250,1585329197751713824),(1251,486442091439161376),(1252,193521630584864),(1253,53332622671904),(1254,981897982156128310),(1255,27985223762),(1258,4026966036),(1259,208914793111597),(1261,22817841172),(1262,129757876101316),(1263,98966515687445),(1264,3121493),(1265,25569034260),(1267,105565197238297),(1268,1787965337157812228),(1269,141303351869537),(1270,8892344059559316570269),(1272,14026547255),(1276,4362510356),(1277,4362510361),(1278,27984830493),(1279,210010882039847),(1281,7248429076),(1282,7121168376110975983637),(1283,125356539945014),(1284,27985068109),(1285,1481701871268823048),(1286,102762864122339382974906374),(1287,702645111263600673),(1288,227055459901495),(1289,53330005368857),(1290,27984953364),(1291,92368640614409),(1292,1612349146651058246),(1293,864776896871931929),(1294,69519950026403262925840521),(1296,73751559406503730701631636),(1297,9076667379610442653865),(1299,18858262548),(1300,1396151622304055321),(1301,436896998114246688),(1302,188022998622278),(1303,73753330478608783041462404),(1304,119860593524904),(1305,35738154885152),(1306,27985322085),(1307,8560320671284534255752),(1308,1108020211259728022),(1309,9076770979996205047831),(1310,53330676473909),(1311,228706002673696),(1312,226504764604484),(1313,1035913683047718933),(1314,3800452653286959759407),(1315,117659019255903),(1316,3506236),(1317,62870046267194771252543621),(1318,819754098428919829),(1319,193521630584926),(1320,209464549187678),(1321,70126220757662197494333593),(1322,6509994013),(1323,53332622688288),(1324,58829375520818),(1325,135255299915945),(1326,135255501242549),(1327,794689),(1328,210014305050718),(1329,105565935607982),(1330,100066832949311),(1331,132506252026009),(1332,134156593717473),(1333,12886466733),(1334,127008962560166),(1335,117657945956485),(1336,187472101801992),(1337,134155519844545),(1338,123709488111797),(1339,23958749244),(1340,62129185456164),(1341,1108013067185864867),(1343,8264902537481343279200),(1344,9076811514592278274246),(1347,229254953189412),(1348,77379554359468629844836509),(1349,1153055660529082537),(1350,45084003508249),(1352,92369446248509),(1353,24181099080591836279111688),(1354,1013416031312847001),(1355,537324314731206919627820236936),(1356,103366240018453),(1357,131957435981998),(1358,33551491928950896100589612),(1359,186923754954777),(1360,1540287703248683030),(1361,972869339471618183),(1362,73752444805181622010978437),(1363,25636298807),(1364,7969808679346279424133),(1365,1008905282778824725),(1366,22885007420),(1367,486443190145482772),(1368,8523359632990726799510),(1370,77380144799408473029337248),(1371,77380144799408472357863581),(1372,77379554476576516559077533),(1373,574474000446768720772995268740),(1374,23019012164),(1375,7969961813278951940243),(1376,1540278906819895303),(1377,1022612828139940435103916474455),(1378,972865490711134341),(1379,15504023768),(1381,132506655138008),(1382,1107986125592977431),(1383,896320791733649543),(1384,1040435979809603759),(1385,131951059804241),(1386,103366240837765),(1387,126458199326803),(1388,1080981565830127687),(1389,62129655382064),(1391,124807187701924),(1392,1261043631469543441),(1395,5838962743),(1396,77380144848943669407244448),(1397,56630687752212),(1398,5839003701),(1400,1108016912255041711),(1401,1107986125795221654),(1402,1612349146651205670),(1404,85771571437601),(1405,117659959222405),(1407,306262368525139988),(1408,1612345298226176038),(1409,47834259267606),(1410,74357940782199410422628500),(1411,756683909819277361),(1412,495452590638030895),(1413,1013428676367671477),(1414,47832782577689),(1416,140751918243993),(1418,140751985369269),(1419,819740898450972726),(1420,1035913683047817277),(1421,25636298814),(1422,125355601207437),(1423,103366375415972),(1424,1040432130579177619),(1425,140753059111093),(1426,1603338098971279396),(1427,306262368525123592),(1428,436886549196644360),(1429,1878104410854039620),(1430,1080962876816883733),(1431,14647012062339038109700),(1432,53332421361696),(1433,1396149973036507155),(1434,153933775577107),(1435,1396161518378606614),(1436,279253415614423060),(1437,1612380483403702373),(1440,16576725046),(1441,25636356155),(1442,9039945045841385169049),(1443,170427993727001),(1444,3137817),(1445,1603343596663906372),(1446,7969961814377993674887),(1448,27918082103),(1450,108312969494662),(1451,25501900859),(1452,98966516727829),(1453,1603340847884836932),(1454,1603340847750348851),(1456,175926223003680),(1457,999917878962077719),(1458,13691822229),(1459,23891632229),(1460,3210012722242485690388),(1462,819734303528853558),(1465,1099010815733539032),(1467,886432171481282684980134993958),(1468,73753367367585630828937367),(1469,100617461145637),(1470,6510051360),(1471,14610298713230186618907),(1472,486424498045157408),(1473,14942340134597927993410),(1474,14610298741271156064322),(1476,279253415614455833),(1478,9445602263833278390417),(1479,633898146602645627224366383278),(1480,127008962781337),(1481,229260321923140),(1482,229255758520388),(1485,77380144799411770892746909),(1486,609136625549358428175966994566),(1488,60479649857568),(1489,131957436063918),(1490,1396151622304178198),(1491,1396151622304153625),(1492,8486204919017993150497),(1493,3456759802610970293228846808983953707041439748),(1494,62129319837763),(1495,7584145495),(1496,208914457567285),(1497,140753864679577),(1498,62129655570512),(1499,193520556679200),(1500,229255758520380),(1501,1603343596529418276),(1502,1035911484762939416),(1504,127008089899108),(1506,59377185079325),(1507,7969961814378463568020),(1508,1031424932129874068),(1509,3579091736498884837398),(1510,4169419078101356781621),(1512,3137596),(1513,51681207689245),(1514,436900844458475549),(1515,131404995559591),(1516,22951944247),(1518,77378373745322212547346464),(1519,1950094376940568624),(1520,7584129106),(1522,972865490711117959),(1523,210014103674967),(1524,463922444504809540),(1525,56631627595863),(1527,123159866687513),(1528,140753864892647),(1529,756691059329900678),(1530,8264848494286016135264),(1531,56631359103041),(1532,1261043631469543432),(1533,815243902068105350),(1534,1040457421293019271),(1536,1013398437112578076),(1537,348490022376541597985392620583243331420320),(1538,74355948493304303493226628),(1539,130857387728993),(1545,193524851810384),(1547,1153027620231053345),(1548,68010268698602297355346065),(1549,1031423832416821381),(1550,262470492037476332793527459884),(1551,1040435979809628329),(1552,12617964804669589348377),(1553,1031427681043259561),(1554,131957436039345),(1556,1387141674270367764),(1558,436886549196644374),(1562,108209708004950944006979590),(1563,175926223011865),(1564,819738699427659829),(1565,1112516666678870180),(1567,70124191552762044587573382),(1569,8855473088854506528832),(1570,6715263423305535332406),(1571,77379554463065167384281233),(1572,28790259732),(1573,3615931166605422510100),(1575,35737819324464),(1578,103366241173652),(1579,127558449897625),(1580,115460385735011465050636398),(1584,604186074354943536044875022504),(1585,9076798002144061571207),(1586,195720318345317),(1589,8560081976655523029127),(1590,1878054926186635317),(1592,1441187618913443865),(1593,968373436022988947),(1594,1099005866923573302),(1595,74356280534697629862477956),(1596,6912925761),(1598,1657386792661819409),(1599,131957301805245),(1600,53332152950837),(1603,4058720597062372016160),(1605,423386198091161653),(1606,1040432130579267720),(1607,262463237744553761983627837444),(1608,105565330792512),(1609,1441205211435089980),(1610,127558718521527),(1611,1040457421293019305),(1612,6678405983748827086872),(1613,1035951067181613143),(1615,1860047126156558374),(1616,25501802525),(1617,25501802541),(1618,5838905369),(1620,123157516910679),(1623,22817177619),(1624,9003056068993060470933),(1625,56628540252207),(1627,1085491217536819353),(1629,5839003670),(1630,8892199938872273248409),(1633,262470492037476332792856092678),(1634,1724914395572043808),(1635,4169428086951623770150),(1636,1657386792662081584),(1637,125908578394281),(1638,53332152926240),(1639,7969754636150751019143),(1640,1008926177124515936),(1643,999917878961954963),(1647,188022327492633),(1649,1071983720276615337),(1650,117661570228361),(1652,1013398437112283152),(1654,9076766458802244731033),(1655,869299743725289634),(1656,1040432131384615062),(1657,115456216144786130077171756),(1660,1842008533156143110),(1661,210014304714799),(1662,7969961814378463568008),(1665,175926222913561),(1666,1441187619047645232),(1667,1013429226996031622),(1668,1531261260795387941),(1676,77378373722800370482389145),(1677,126457663250599),(1678,59379131260957),(1679,70427898747191049426509972),(1680,100616253898804),(1685,1013396238090027156),(1686,83018967040065),(1687,10134151233),(1688,9076897063191639670932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f860ad88f10ff5 0x323a3c0c4ab0f01 0xc6418582550082 0x2f2c05480b714ae) (w 0x1e04515885b1742 0x2a72020c4470956 0x91c12b42558892 0xd24127858503a2)) (q (w 0x2d1c4b88862848f 0x95e18d8948849f 0x2cda3f1cbe50385 0xd2c5c447e7850e) (w 0x3d40e147e982ba 0x1fe44a747eb81ee 0x12402382e68fdf 0xa142b88b8e8093))) (q (q (w 0xf541a78cef06a2 0x15c637388fe869f 0x2f9c39b88cb113d 0x186440387fd136a) (w 0x1fec2ef80a30e06 0x150c65846e7868a 0x18d23f9c4f50bb2 0x1fd418980750146)) (q (w 0x6f403a81ab0dce 0x185c2c846358fe6 0x1fce5f387fa8dcf 0x1fe668288bb1761) (w 0xe8428681c518c1 0x26241ea88c90aea 0x14bc296820b03ca 0x1e0a0f2c4f503d2)))) (q (q (q (w 0x243403a81431142 0x138c26f81bf0c6a 0x14ec27a85d90c32 0x1f2456387fd090a) (w 0x185428a48bb868a 0x177c3fe87c91176 0x6a439b87f29177 0x27ec18987651302)) (q (w 0x1fd428681bd00ea 0x15e42ec86170b46 0x14ec27a88bb0cce 0x304c0a147f3868a) (w 0xe844c083f50daa 0x50a1fac53b121a 0x157c1fd89c702b6 0x1e0c1fa89dd1192))) (q (q (w 0x10c403a88af0626 0x6a43fd8635121a 0x13d42ec81bf1176 0x1fd43f988070a76) (w 0xfd629d890c8287 0x33941e584891499 0x76c1d2893100aa 0x177c37385a1042a)) (q (w 0xf541c888070862 0x22ec33383f50742 0x1fcc5638345037e 0xf2e29d84f50bb2) (w 0x1d43fa81431871 0x17643f981bf07ea 0x22120a1c53b09ea 0x277431ac55f0962))))) (q (q (q (q (w 0x201c21881430796 0x118a0a1c8bb0fe6 0x50c3e443cb932a 0x3a42b582288287) (w 0x14ec38285230b4a 0x2b3c5fe40e989ea 0x27ec03a452383ce 0x320403a456b8136)) (q (w 0x15ac3b047058136 0x14ec27a866701d2 0x199c07487050d5a 0x14ec64a84f50a76) (w 0x132430e83448ad7 0xb422b5c56b06b6 0x15d463042d18a0a 0x1ab64fd87608aeb))) (q (q (w 0x131e00183d5098d 0x14ec27a80850ccd 0x105c22147058006 0x105c382808c882f) (w 0x132429d84f50cce 0x325c10382d0811b 0x14ec27a81df1996 0x110e5eb8206882f)) (q (w 0x19a22b5c56b0285 0xb3c5aa82a908a6 0x332a229c53b09ea 0x199c3e580e981d2) (w 0x1c642b5853b09ea 0x105c3e547058286 0x221624488f88fe7 0x15ac0a187050fe5)))) (q (q (q (w 0x148c10389888ad7 0x78c2c7826514da 0x14ec27a8667158e 0x2b1c264848c840f) (w 0x285c08745238206 0x277c22f86c10c92 0x8d4046814915f2 0xac0998445047e)) (q (w 0x2d942eb850d000a 0x17542298a2f0062 0x83c1c882fb0a46 0x14cc2ba88c9093a) (w 0x2a6c1ea83df0842 0x17642ef82070dce 0x13d433384c90136 0x50c1a287050a76))) (q (q (w 0x187c29c408d8ad6 0x10c431a41498a76 0x221422987790a1a 0x15d410782fb1192) (w 0x26c0a486e707aa 0x13d43338af10bb2 0x81e1a285df0a76 0x81c22a8005145d)) (q (w 0x15d410782fb0bae 0x2bc437383d507be 0x199c0a4809b0bbe 0x176429d834509ea) (w 0x8ec26381c6840f 0x177c4ee83691192 0x71e29d84f50bb2 0xb8c08f815b0d11)))))) (q (q (q (q (q (w 0x82c2af8a9b0a66 0xd401585750a1a 0x17642ef839f006e 0x14ec27a86670136) (w 0xfb42c8402b8292 0xac517872907aa 0x132404d848d038e 0x199c0a48ac700e2)) (q (w 0x81c2ec853b09ea 0x168421085d48057 0x81c01584430a66 0x15ac5638149011a) (w 0x13d42ef86670e0a 0x1f4a015c1430a76 0x1f4a01bc3450c32 0x526563808d890a))) (q (q (w 0x522004c39f0011 0x246c3b041498056 0x224445087850626 0x141a284e309be) (w 0xf7c1d08b650062 0x1d468381c707aa 0x14bc0f3852d0136 0x1f4c27a85df0a76)) (q (w 0x341a01bc037158e 0x224436d41e7883a 0xa541a284e309be 0x1417d84550cd2) (w 0x15d45178b65041e 0x16840f183d507be 0x13d42ec85df0a66 0x71c01880750a76)))) (q (q (q (w 0xfdc2ba41e38136 0x78c54d820b18c2 0x14ec27a85d9038e 0x2b1c01b87d30136) (w 0x1f440a1802b0292 0x122c3e940378292 0xde0158ac7006e 0x1e1204dc8c31761)) (q (w 0x5263b3880d0f6a 0xdc3e985d914d1 0x3a420b402b8056 0xae0a1802b19c6) (w 0x1d1c297841d1165 0x150c2ef85c112d6 0x11d4168403783be 0xba417385d30e8e))) (q (q (w 0x150c47c81df0bbe 0xa40d9861c81d3 0x1c42ef820d0fd6 0x22cc210879d03be) (w 0x1d1c2e989a10ba2 0xdc07482651536 0x87c41b41438a86 0xe5c223891c838f)) (q (w 0x78c435883e83c7 0x8c40641e3838e 0x8c3b64207902a 0x81c0f1820d8eea) (w 0x97416480a30356 0x1c40d9823109de 0x174c0a185df03be 0x3a41328a9b0e8e))))) (q (q (q (q (w 0x150c01580370f3a 0x205c5ef86c083c7 0x21c55d809d16b2 0x29ac0e68c8d008e) (w 0x9a419a8a6f0526 0x8c42ef81df0366 0x23e427180e900e2 0xdc3ce80750626)) (q (w 0x21e2e989a10a86 0x21c41f85610ff1 0xdc13480e9066a 0x71c3b8408780ea) (w 0x78c1038087810e 0x1c42ef81b30c3a 0x2a6c3a3879d03be 0xac01b80e904ca))) (q (q (w 0x23a04ec1430a86 0x50e535823906de 0x8740e682f704b9 0x1ac55d80990286) (w 0xa40ff8203008e 0x1e740ef8071013a 0x268445984231746 0x99454d87470ba6)) (q (w 0x150c015803701d2 0xa4c0178a4a80d7 0x3bc32c82031576 0x294c59081170232) (w 0x1d1c2e989a100d6 0x22cc54d8ba30846 0x23e40ef807104ca 0x1ae01b80e90a86)))) (q (q (q (w 0x80c017808b0525 0x45c08c8c770cb2 0x77c0388a531642 0x6cc043861c813b) (w 0x150c01b879d00e2 0x245410385df03be 0x1e740d980fb0132 0x8c42ef81df0a86)) (q (w 0x27401b80e900e2 0x11d44c48413083e 0xdc47c80e900a2 0x20fa043c5df0a86) (w 0x81c65d883714f2 0x16ec0e682cb060e 0xe2c0d580990286 0x21c01481ff187e))) (q (q (w 0x77c03885df013a 0x104c06580e90f3a 0x23e423a8989083e 0x222c0288543006e) (w 0x1ac48f852f11ea 0x150c01585df03be 0x9a411b8204806f 0x28d456d81ab0d4a)) (q (w 0x1584218886b072e 0x1ae01187fa80a3 0xac3ff854300a1 0x14601b88070ffa) (w 0x1aa043c9e10c01 0x1e0a04ec8030912 0x1aa074cd1d1322 0xdc4018051090a))))))) (q (q (q (q (q (q (w 0x2f9c08087fa80d7 0x15e44ba87251146 0x18642e087fd0cce 0x150c28b872118ea) (w 0xdc403802b0ffe 0x111423c40fb80d6 0xf945f083a50942 0x281c22f41018d06)) (q (w 0x36c14d4117949a 0x25ec0518aae81b7 0x1f3c2da874d022e 0x2374375850909fe) (w 0x281c095872b0e5a 0x176c03a85610626 0x1ffc2a1851718ea 0x3ec3fa80510056))) (q (q (w 0xde01b880700d6 0x1f22028c43f09d9 0x2d7415b406b806e 0x1cc439586370dd6) (w 0xc4c2b0812b072e 0x1d241cb86a681f7 0x49c414805500ca 0x2d43bf81891a56)) (q (w 0xdc3b080fb0146 0x8244c540fb80d6 0x222095c075022f 0x1d8406180bb05fe) (w 0x3ec03a82a10256 0x1b4207dc06b006e 0x1ee406180bb0caa 0xabc1508b0b0256)))) (q (q (q (w 0xc1c0418b1a8257 0xdb440b8737155a 0x1f2c0ca8619088e 0x8cc14840838ac2) (w 0x2b420a1c07111c6 0x17d40a18cef0b8a 0x1c42ef86190466 0x224032877f0f96)) (q (w 0x49c5f2812101d6 0x20c05180b51802 0x3ec01b812b00ea 0x20e01b876100d6) (w 0x3ee07d80370f95 0x17143b084730fa1 0x18642fa85fb0b86 0x1ac2ef808301f6))) (q (q (w 0x3043914083806e 0x20c3ea40fb8312 0x262a041c0370056 0x15cc5dd80a30356) (w 0x1d82095c39710da 0x20e01b80830916 0xc4c2dc809b056d 0x15840588be10137)) (q (w 0x25320d9c7d50287 0x9a43a484350ae6 0x18640c788e310ce 0x6cc03883070f96) (w 0xdc03587d50ac2 0x71e04180b10056 0x17e41cb8a170701 0x18640c782790e92))))) (q (q (q (q (w 0x6cc03881c70f96 0xac01b806b0faa 0x2c6c3e841b38106 0x113c60285a7066a) (w 0xa842ef8117018a 0x1ea43e841178faa 0x4ac39b8116838f 0xac0d980750faa)) (q (w 0x2a7a08bc03700d6 0x181a043c561010e 0x1bb4397850716f6 0xe5c54f86bd0d7e) (w 0xac3ea877f0ac2 0x45c041803700d6 0x1d4450877e80d7 0x1ae01b811700d6))) (q (q (w 0x20e0568173164d 0x1f7208bccf9108d 0x2df2035c03700d6 0xdc3ee412b860e) (w 0x7361ed87d48367 0x1d840f1c4890201 0xac2ef87d5039a 0x222104c1b3006e)) (q (w 0x49c5f280eb00ca 0x11644c742338242 0xac0e387d4846b 0x1f4c10481b3006e) (w 0x30da01bc03700d6 0x1ae3b785f90d2e 0xc4c0358b450351 0x2ac4697883480d7)))) (q (q (q (w 0xac42087b300d6 0x8a2035c7fd0fa6 0x20bc0d9c5c10b8a 0x1f4c035880f012e) (w 0x1ae3fe80370a7e 0x247c48a809918ed 0x307c15085a50462 0x259423641c799e2)) (q (w 0x1aec25e83a50e72 0x3d451088350bce 0x80c023838f0132 0x33c40658229038e) (w 0x1ecc0ef8c1f004e 0x177c2ed85f70542 0x14fc5918617101e 0x1ff403580750fa6))) (q (q (w 0x10e4468406b806e 0x177c2968d0707aa 0x2b2c30a853f0056 0x26601b8a690b82) (w 0x14fc30a841501f9 0xdc489806b006e 0xc4c48d40fd80d6 0x27b43da877e838f)) (q (w 0x32c3b08cbb0f96 0x17042828a7b0fa2 0x244c5658a69090a 0x1ac01b853f01fa) (w 0x1c5c40b40fd8bbe 0x1f443b087d50162 0xbac04c83350af2 0x12142e28ab10caa)))))) (q (q (q (q (q (w 0xac5658a69061e 0x1d42ef80fd04be 0x14fc03586151646 0xd0406d4099806e) (w 0x200c3fb87f50626 0x5c43a640db80ea 0xcac06487830882 0x1e8c0ad837b06fa)) (q (w 0x1e0c094813a81fb 0x6844e68991092e 0x10e421e84dd09ae 0x3a20b8c28b0f46) (w 0x16c42d9858d0abe 0x7e40b840e98f46 0xa2c07e80e909c2 0x18dc32888a301b6))) (q (q (w 0x1b0435b869d0c92 0x170c3fd8447102e 0x2b2c53489930b7e 0x1ffc03a8a4d0f92) (w 0x185404c81030056 0x26ec03580370a7e 0x1ac01b853f0c2a 0x299c3e440db8bbe)) (q (w 0x1ac04c80db0eca 0x12ac19c406b806e 0x27452e4099888e 0x1e0a04ec42f00ea) (w 0x16343fd88ab12ae 0x243c3b4848900ea 0x1fd430b87210516 0x14fc2ef8765013a)))) (q (q (q (w 0x1f243d1806b006e 0x2c43a08462813b 0x243c03a80db872e 0x1ffc01b853f0bbe) (w 0x3a6035809d0056 0x3f639788d9112d 0x28c0308b6d124d 0x174c29882cb0b4a)) (q (w 0x1b8c0f083870776 0xc1c58b88611212 0x176c0c083970c0a 0x177c4fd80751376) (w 0x27407487f501fa 0x1ac01587ff0f92 0x1b6424680370a7e 0x13244fd80750bb6))) (q (q (w 0x1ac04e81030f92 0x17ea04ec0e90fea 0x14fc04e8a8b0366 0x132420840e9806e) (w 0x3f601b853f00d6 0x1c944518be70fa1 0x1f2c0b8c3130c0a 0x1e3c4e787368343)) (q (w 0x6ce4ab8be7088e 0x32f40d98a550f15 0x1d401580fd0342 0x15e4074809d1646) (w 0x14fc03585c10cce 0x14fc2ef8a7b006e 0xfac50b40fd806e 0x2c41cb877f164e))))) (q (q (q (q (w 0xc1c477815b0faa 0x6863b087631142 0x6940d086ad0f95 0xac2fd848902fe) (w 0x14fc04e8b2300ea 0xdc2e085c501d2 0x3a601b8bf101fa 0x123428285c111f1)) (q (w 0x1ac264853f1562 0xe2a07ec037013a 0x1d1c16785a50052 0x1ac01b853f0cce) (w 0x5fe04e882d01d2 0x2aec48f85a50051 0x23e44d0867f08ea 0x20b40bf85c10ba6))) (q (q (w 0x14fc3e585a901fa 0x3a430b87a7013a 0x1812014c103006e 0x183c5f3860b05ea) (w 0x1adc35f88a30e5e 0x109c28789590ad2 0x2662558099088e 0x2214079809110a9)) (q (w 0x1d9c04c880d0123 0x177c28b88110052 0x1ac29f85950056 0xdc0748617013a) (w 0x14fc2ef80908053 0x24604e806b006e 0x5fe1748335045d 0xb4403a857902e1)))) (q (q (q (w 0x14fc2e982a10cce 0x1ac014809d006e 0x2444a5809c82e3 0x27401485df02fe) (w 0x246048817100d6 0x3f63d780fd0fa1 0xc5c1658bfb0efd 0xa841cd8b7d060e)) (q (w 0x1d844f381810bb6 0xdc0748617013a 0x8a20b8c06b0052 0x9c47c839b071e) (w 0xdc29f85db0542 0x9e04e81df105a 0x9c0bfc42f00e9 0x3f40b8802900d6))) (q (q (w 0x10bc01440278122 0xb54582409180d6 0x26445b878f1a5a 0xac28b82ff088e) (w 0xa407486170b2a 0xa8403580270956 0x24403a85db013a 0x17dc24680370bbe)) (q (w 0x119404880750bb6 0x132429f85df004e 0x1c82013c03700d6 0x14fc48740298c32) (w 0x1214014402b8bbe 0xde0ed877c8053 0x1ae4388c490d01 0x7fa048c5db0db1)))))))) (q (q (q (q (q (q (q (w 0xfca04cc1db04e6 0x14fc105858d180e 0x3a62d1850c813b 0xf207ec33711b5) (w 0x6fc1fa403d849a 0x5c62f6854309ea 0x228c29785791055 0x18144a88725039e)) (q (w 0x6964e185708343 0x6ce01386850ed9 0x9a0efc685004d 0x278c65041f99346) (w 0x20dc3c58397016a 0x1c0c03a809d1156 0x20fc48786170516 0x177c0d981f90d0a))) (q (q (w 0x2762a183ef004e 0x6ce3b68c571069 0x1c4c15d84fd155d 0x181439887250c6e) (w 0x6ca0fcc0b50636 0x2762a1809d03be 0x77c3b68913107d 0x82434288348413)) (q (w 0x21140114209804e 0x12ec1d68cc28453 0x322c39a81c1096a 0x70614b82d30fee) (w 0x682114c2291069 0x150c2ef86d90b82 0x8de1898027052e 0x111c19f8a590045)))) (q (q (q (w 0x8e603a8027052e 0x9bc051897b0ea5 0x122c19f854f0a42 0x8e418980270eda) (w 0x82603a82090452 0x8e603a87c1004d 0x8e43b68b91106d 0x832104c2290412)) (q (w 0x150c2ef8209077a 0x82604e82070452 0x111c104883d004d 0x83440a8022841b) (w 0x297c406420d813a 0x82404e820d0453 0x121452f876e813b 0x2742a187b70122))) (q (q (w 0x1de422b8bcc8413 0x1cac5b986b10ee2 0x18142e084ef09ea 0x150c2ef84850342) (w 0xc4c4ea8297013a 0x836013820900ea 0x1dbc398869d1925 0x82403a8313041a)) (q (w 0x82403a83130c0a 0x21a2106c027067a 0x8e654d8c250a56 0x834244823700e9) (w 0x1de2104c09d0412 0xa43b780271346 0x83604e82090ece 0x185c145867b0ed1))))) (q (q (q (q (w 0x1d9c014876f041a 0xb5a106c209013a 0x2a405b86af01c6 0x236423186250996) (w 0x1cf414388cb073a 0x1fdc306873f0e6e 0xd2c1cb829705a6 0x20bc40888150af2)) (q (w 0x1edc03a8ac7004e 0x27410684891042 0x1682054c2090a86 0x208405480b78472) (w 0x142c56387b70bbe 0x6a42e084890b86 0x2a604e8543041a 0x1cdc16e8a3b10c5))) (q (q (w 0x2e54071c34b0d0e 0x2dc46a852f039e 0x204440789131032 0x142c1048ac70bbe) (w 0xa5c2e084890b86 0x9c2a187b700ea 0x27410681a90152 0x257c45a8120816f)) (q (w 0x21f43c682ab17ea 0x1d444248561072e 0x2a405b8029105e 0x2b1c2e08075070e) (w 0x83424481a90f6e 0x25d204ec543013a 0x2743e940a9928e 0x6a604e8760816f)))) (q (q (q (w 0x5de0bb86b90f9d 0x1a1a104c5db0be9 0x111c40581c11412 0x2dc48987dc8383) (w 0x2f82106c09d0352 0x1cac37584ff0b6a 0x8de2b083970c02 0x2b1c04e820d0faa)) (q (w 0x2de0d480b70916 0x1f8a106c09d0f95 0x3041948abf15aa 0x271211cc1871282) (w 0x58c52b423b82b6 0x1f52132c4b10696 0x177c137c7dd0202 0x274244882f158e))) (q (q (w 0x2743e84291816e 0x8340ef82910527 0x1f743d487d4841b 0x27410687608523) (w 0xa6e15f8368841b 0x9a15dcc5500e9 0x2da15fc20d067e 0x5bc15f8293199a)) (q (w 0xbc2149c20d016e 0x2afc0608aa917ca 0x12245e042bf8912 0x6a6149809d0352) (w 0x2dc14985df03c5 0x1f7404e87610352 0x1edc3b041a9813a 0x6a429f8293013a)))))) (q (q (q (q (q (w 0x27610680b702fe 0x249a05bc2bf00e9 0x2b4501417f82f6 0x78e18b8b0c8353) (w 0x1e2c406831709a5 0xa4e1dd8530841b 0x1e2a15fca910f95 0x2412167c80d062e)) (q (w 0x9bc3e942d1801e 0xa4614887d084df 0x142009c01305a1 0x100c1e44051831a) (w 0xb4638486a50852 0x10b41e9844917c1 0x1a942b082d10766 0x1bdc51742d18d42))) (q (q (w 0xda216ac4f503ca 0x7a2004c1c50012 0x19a41ff85ff042a 0x70c51782a507b2) (w 0xb4c2ed862309ea 0x75a0f4c5df004e 0x2743fb87d904da 0x9c19f82d30122)) (q (w 0x2443e580910fba 0x24413741d780ea 0x177c2fa8619158e 0x75c56382910bb6) (w 0x8ba0ebc0750122 0x2b2c3e987cb14ca 0x2442ef853f121e 0x9c03a81d705a6)))) (q (q (q (w 0x75e06a8bf88123 0x259416d892f1841 0x20ac39f8739050e 0x9c04e80dd067e) (w 0x8543f3873e842b 0x27406e833f1056 0x176c5344215804e 0x274081848d00ea)) (q (w 0x13d414d422f8122 0x8540a4426d8a76 0x19a41618891041a 0x9b400583ff08aa) (w 0x79c2bc83d907f2 0x5c431181e505aa 0x8bc1a284e309be 0x9c16985df091a))) (q (q (w 0x1d42ed809d0206 0x1f4a005c53b0122 0x1d400584850e8a 0x234048400b8122) (w 0x92c06a81c8811b 0x10345ab855304a2 0x1cfc3f888e51056 0x72a0a4c33f0e62)) (q (w 0x174c3aa82cb0146 0x218438a838700c2 0xc1c18b878d1212 0x19241b3836304d2) (w 0xcfc28b81490d3a 0x165429f808d02ce 0x1d42ed809d004e 0x18604884851082))))) (q (q (q (q (w 0x18743e985431375 0x121440780610bbe 0x186005809100ea 0x1840488bef0139) (w 0x23442c58a30811b 0x11042748b9b0932 0x12840f74149831a 0x14fc04e80270292)) (q (w 0x2b0408b41498c2a 0x21d431288171842 0x190431f88cb073a 0x45e22382d30fee) (w 0x1d240a48be10fb9 0x19f422380230efe 0x37408b8ae1072e 0x143a011c027013a))) (q (q (w 0x8e22380230aa2 0x8e01182070f95 0x15cc5dd83071531 0x45e1cb886d1772) (w 0x190416881670ab5 0xe5c534883f022e 0x145c011883b101a 0x27401382d30fee)) (q (w 0x197a011c0750bb6 0xb6c16b8ac119f6 0x1a1c36287370de2 0x22c208bc33f0d2e) (w 0x33ec198873d0146 0x19c414e866f048a 0x275c31783d309e6 0x1e3c08b88811412)))) (q (q (q (w 0x7bc0f183a70966 0x145c5348851067e 0x1d42ed82d30fee 0x9c04e80dd109a) (w 0x204441b87d5088e 0x184005808d0046 0x203c242880c8017 0x40c232848c8047)) (q (w 0x2360488061813a 0xac08bc2371091 0xb1a0a4c0750016 0x32c4136850d18fe) (w 0x11c41dd81e9038a 0x14ec3a281e38c46 0x20d40a4884109ea 0x9c16985df011a))) (q (q (w 0x2c01580910bb6 0x3443ea408d80ea 0x52630c83450bb6 0x28c14189630e91) (w 0x1dfc194849312c2 0x3440a483970fba 0xd1401580710bb6 0x1d4005808d0c32)) (q (w 0x526013809d01ba 0x52422380ad0569 0x1f4404e802701ba 0x23430c8a7501a2) (w 0x2e03a85db0016 0xb4c2ef81e30919 0x176c04e8103004e 0xac00584c90122))))))) (q (q (q (q (q (q (w 0x73403a853b09ea 0xac005809d0fba 0xec18f408d80ea 0xee5d0860f0afe) (w 0xec25784a507a5 0x156c37d86010aca 0x192446588811146 0x261c36f86d50da6)) (q (w 0x10c416987f709aa 0x52613287968077 0x1d4015800b046e 0x1f1c19341cd804e) (w 0x1174300844904c6 0xc3446588811146 0xe4c36a86d3063a 0x2b43ae84d5130e))) (q (q (w 0x21443c7843102ea 0xb4c3fb81cd109a 0xac0688171004e 0x1d42ed80910016) (w 0x5a42d540d1813a 0xeec2988579039b 0x242443081c303c2 0x40c24680d10652)) (q (w 0x2c2648091013a 0x1d42ed85430056 0x2363e5802b811a 0x24400584c900c1) (w 0x17f40ec83e080c3 0x27c10e85db0546 0x1e84603858d00ea 0x274081848d0776)))) (q (q (q (w 0xb4c00584c90122 0x13d429f85df004e 0x285c3a7862081a3 0xac04e813f0116) (w 0x173418282cb004e 0xfc40e7804d01a2 0x245c0078a6d0062 0x76429f83bb0772)) (q (w 0x176c15185fd065a 0x24404e8103091a 0x1d404f821d0992 0x13d40058c070b1a) (w 0xc04050400f8bbe 0x2e7423884750716 0xa8c2fe8009001e 0x9c16985df043a))) (q (q (w 0x27c27a853f0bb6 0x40c24681d900ea 0x16342648091013a 0xda2004c00b180e) (w 0x1c0d183030742 0x14fc03a85db0012 0x1a6c34889968013 0x156c31f86471146)) (q (w 0xc2425788ff07a6 0x2cc44ad8a57062a 0x1f640c0833f0676 0x1fdc00487d50f96) (w 0xb4c015809d0016 0xec3ee4009804e 0x2404681810fb2 0x26013809d0016))))) (q (q (q (q (w 0x3e16987f704e9 0x15e42b4831f0c19 0x1cbc29886010c0a 0x1afc0f083bb1146) (w 0x2f423186d10d6e 0x4d403a80a3018a 0x5a40aa4031902a 0xeec1c7862d0252)) (q (w 0xdc1628b7908e2 0xc419881db0a82 0x20343a288d51022 0x2442ed809d004e) (w 0x1d42ef80610056 0xc600580090a86 0xd8c34c863903ad 0x12c1c78909060e))) (q (q (w 0xdc34982c500aa 0x177c2ed81db0a82 0xcfc04e818100ea 0x242a180270062) (w 0x78414940378016 0xee2a18667071e 0x25cc31f84a111ad 0x80c02a8047021e)) (q (w 0x2e12023c1e10776 0x2e8459380cf09b6 0x1a7c1cb833b15fe 0x15e42d280470d9e) (w 0x31405e848d0076 0x1fdc01b83310146 0x2442ed810305a6 0x1d42ef89bb0992)))) (q (q (q (w 0xc419f809d0302 0x2c0048543004e 0x6f40748c068063 0x26ec00585db09ea) (w 0xde2a185df00ea 0x27aa018c0090062 0x177c03a89bb0056 0x2c01880090a86)) (q (w 0x9c16983528013 0x134a004c02b0012 0x9c6038579057e 0xc63bf87cb013a) (w 0x2cbc36a84a70d5d 0x232c215842700b6 0x2a7c3ae8b29185a 0x1fdc01887d5072e))) (q (q (w 0xac50d802705a6 0x243bf87d9013a 0x2e1426740318016 0x1bb436a84db16ce) (w 0x1af446580cf0856 0x276c57f8b27124e 0xee1cb82d30fee 0x2e0c12e82450cd9)) (q (w 0xc1c184831514ae 0x1e4c19f8a330676 0xec05180ad0f0a 0xee50d82d30fee) (w 0x20443c7833f0e19 0x176c01380370076 0x2c04e802b0012 0x24201bc03100ea)))))) (q (q (q (q (q (w 0x177c03a89bb02e2 0x2134007403b8a86 0x1cc46f40478b3a 0xe1431e872f044a) (w 0x136c35f84270d2e 0x260406780d900b6 0x2c9c09c89db02fe 0xe5c18b833b15fe)) (q (w 0x11c42c88510c86 0x40c01382d30fee 0xc404e803b1436 0x2c0158009006e) (w 0x1e5c3c9800e808f 0xdc04e8027008e 0x2062005c00b0012 0x2c3c28811010e))) (q (q (w 0x27401880370076 0x21da004c0090056 0x21e45a3400b8afe 0x289c12d400f8cf2) (w 0x2ac06a810a8057 0xa5c31586810c8e 0xc604e80270012 0x35416c803d1135)) (q (w 0x1aac231844b003a 0x2ac16987f70a2e 0x1a0435f867910f2 0x9c00482970c56) (w 0x26200ec031013a 0x82c0ed82730952 0xde18388c48063 0x27401dca130011)))) (q (q (q (w 0x1114015403d804e 0x11fa015c7ab0e22 0x285c3a4842501aa 0xe5c24d805109da) (w 0x2d8c01540478faa 0x11c51884c3076a 0x2c4013818f1572 0x1864242809d0012)) (q (w 0x45a015c7d30efe 0xa245c640478c2e 0x1d540b288f08097 0x210419180470096) (w 0xa41f780310f1a 0x9c157802b0a86 0xae2014c09d0012 0x28bc13681ab001e))) (q (q (w 0x177c28a8617037e 0x240588027052e 0x14ec27a85d9013a 0x26f2007c7d30052) (w 0xa400784850c32 0x277c1cb806a801f 0xabc3c2878f0626 0xa6004809d004e)) (q (w 0xae14b83130341 0xac402877709cd 0x1284127402b8f56 0x18542e085c30056) (w 0x9c2ef853f16e6 0xa42428009013a 0x2e543438b468053 0xac4408881911aa))))) (q (q (q (q (w 0x2404e80270052 0x19040e54029801e 0x1d8c04e402b8162 0x24023c80f0626) (w 0x11a014c00f0052 0x2b1a007c009001e 0xf4014800f090a 0x3544b1400f803a)) (q (w 0xa241458753107e 0x1f442a180311322 0x9c1578837072e 0x186400e878b0f5e) (w 0x3c04e80090162 0x9a00ec619068a 0x203404e80090562 0x9a004c00f003a))) (q (q (w 0x27400488350076 0x562004c1df001e 0x223a007c619032a 0x761a18c3711ce) (w 0xd2c143873f111d 0x17642a64027968e 0xa600485fb0bea 0x2272018c5e11501)) (q (w 0xee00487d70756 0x1f5412f80cb1119 0x7d42f185d90052 0x1f5c245803b0f92) (w 0x1f7201dc2af0012 0x1f5c01d8615175e 0x12cc3ab403b8012 0x146c4eb888f081e)))) (q (q (q (w 0x185450487cb0fba 0x1f5c3ec87cd0c32 0xf644084470012 0x180c3ee85971055) (w 0xc1c1e782f90f96 0x172c24080fb10e6 0xf458a82090f92 0x26ac44086a90e7a)) (q (w 0x32c23586c50d92 0x304093812100aa 0x62401d80750bb6 0x1f5c1d584470916) (w 0x59c3e5403b8012 0x28c424d8050807b 0x11e2428c471572 0x1d2026ca17164d))) (q (q (w 0xf1c61a40518652 0x24cc36a8663099a 0x1adc465805b0c52 0x2a7c59480cd01a6) (w 0x922030c169185a 0x62c3a48a171416 0x1f24030877f1276 0x1f3450981690962)) (q (w 0x243eb86170f36 0x2c450a40618162 0x178c09587ee80d7 0x295c19a834b0f92) (w 0x185c3cd81690962 0x8643a440738012 0x2a72045c15b02f2 0x22242268569061a))))))))) (q (q (q (q (q (q (q (q (w 0xcd404588871396 0xeac0f9801b0c1e 0x1f643e687d1148e 0x6e00487d70c2e) (w 0x1f242f086850fa1 0x22e30b871911f6 0x6c5d980730ec1 0x1d42ed808b0faa)) (q (w 0x1dfc3e986171142 0x1ce04587d48037 0x1d841a680610455 0x61c52b8b7d110e) (w 0xe5c09a835b02b6 0x1f4c00d84b100e6 0x1d2418383ea80c3 0x269c39b84331302))) (q (q (w 0x18449d87c910fe 0x1f4c00d86170f36 0x1d84456804c8037 0x56c0ca818f032e) (w 0xd3c601404d8036 0x2d1c21e87c90c9e 0x1ac26086871462 0x2ad403a85c5127a)) (q (w 0x1e6c2f08a751202 0xe5c02686170012 0x18600d82f90faa 0x1f5c030835f0fa1) (w 0x6c17c87d50012 0x12f42238be880c3 0x1ce1cb80090fae 0xbcc4518a9d0c25)))) (q (q (q (w 0x15a414284490cf2 0x2f142d78c4b056e 0x1dfc2c980b50636 0x13b41fd849b15d2) (w 0xa5c51883e9087a 0x1f2425084c10696 0x2ad403a819f127a 0x1f442f08a751202)) (q (w 0x1f34030876100e6 0x1f5c27886170f36 0x1f541cb804d0012 0x3152026c01b05f2) (w 0xa5419483eb1286 0x1f243e0878900ea 0x1dfc36689ed0c92 0x1e6c3da89bf01ae))) (q (q (w 0x1d8430b80090fae 0x13424287d10916 0x1864014401b8036 0x13624285e10036) (w 0x1f5c0268baf0fa1 0x13600d87dd0012 0x1b5a030c9a514c1 0x22e02687d30036)) (q (w 0x22c046c4b100c1 0x6c3ee80090fae 0x1fb200dc04d0fa6 0x15f4120404d8af6) (w 0x2364527408b8b6a 0x7440e9896c8123 0x2760b087be8133 0x882023c18d008d))))) (q (q (q (q (w 0x1f2a04fc2710ad2 0x11da050c01b14be 0x166449b847b00a6 0x30403a40ab81e6) (w 0x33615280748183 0x228c41580ab0f91 0x24e42cf84a10e0e 0x1f2c00487d70af6)) (q (w 0x1a442cf40ab8036 0x194409e40cf8b02 0x6d403a40d18d66 0x3a6164807481b3) (w 0x1d207dc2cd00e9 0xb2c03a410b90be 0x4fe19080748273 0x1d20aac2c700e9))) (q (q (w 0x2f403a40c5818a 0x2ee05d8074817b 0x1d2061c0c300e9 0x177403a41718bb6) (w 0x5fe0dd807482f3 0x1d20c5c2a100e9 0xc9403a419f8546 0x6d60de80748343)) (q (w 0x1d20ddc1c500e9 0xabc4f341bd963e 0x71638d8074837f 0x1d20ecc98b00e9) (w 0x2c8c03a41db877a 0x78652e807483bf 0x1d20f1caf300e9 0x24d403a41e5954a)))) (q (q (q (w 0x7a656f807483cf 0x1d20f7c2af0665 0x245403a41f39656 0x82e4b48074840f) (w 0x1d2106cc7300e9 0x2c4403a42159836 0x5160a280748433 0x1d2110cbc900e9)) (q (w 0x120403a42258a6a 0x8be55f80748457 0x1d2122c9b900e9 0x34c403a4249909e) (w 0x93e1578aaa8497 0x1d2082c10500e9 0xabc5ac425190e6 0x97e64c807484b7))) (q (q (w 0x1d2131c2af1659 0x98403a42659846 0x9b6412807484c3 0x1d212ec25d00e9) (w 0x2c5403a40c7818e 0x9c665b807484df 0x1d213ac7b700e9 0x246403a428394ea)) (q (w 0xa462278074850b 0x1d2149c7c500e9 0x24a403a429b952a 0xa8640e8074853b) (w 0x1d2088c11100e9 0x144c03a42a3921e 0x1ee03d8074854b 0x1d2157c6fd00e9)))))) (q (q (q (q (q (w 0x8e403a42098412 0x1d65c980748473 0x7aa158c0691149 0x4941768aa303ee) (w 0x7de007883e83d7 0x20dc00488390a96 0x1f4430c81f50bb2 0xad641a81030366)) (q (w 0x2d6a15bc4d11941 0x22045d842b994ee 0xb161bf8b4a8587 0x1ffc40380a91695) (w 0xb1e30a82188153 0xb262de85cb01f5 0xb2e1028a1d03fd 0xf541ef849f0781))) (q (q (w 0x8261648208859b 0x24ac15a8afb1589 0xad624584c9101a 0x1d4c164c3970b05) (w 0x13c42aa42d192f6 0x152461d85f685ab 0xb5441b42d98bb2 0xd4152878b05b2)) (q (w 0xc24580bf0066 0x2441c8a67107e 0x332c0bb88368007 0x6243a98afb0f16) (w 0xc093812312f6 0xad42458a67107e 0x1d4a001c9450fa2 0xb0c38487cf0c96)))) (q (q (q (w 0xc24585590ac2 0x312a019ca67107e 0x158416880a30136 0x20fc278848b0626) (w 0xa5c004883914ce 0x20dc3e880330ff6 0xd62b085248067 0x20fc41b80091072)) (q (w 0x26e3e8833f14ce 0xbb441f82c11675 0x15642f1818b04e2 0x20e4019809b0ff6) (w 0xe41b80030012 0x20e43e88a6703ed 0xc40688370012 0x8942d681c48007))) (q (q (w 0x1fec40685c7012a 0x20fc0d985fb0bee 0x1f4453385491996 0x132424580030bb2) (w 0xe00488390206 0x20340018a5f1069 0x26e2b082128067 0x20e428a8177906e)) (q (w 0x156448141b38012 0x81c0c580c3054a 0x7163d78171020a 0x3324134823b06e9) (w 0x15ec0cc86d30e0e 0xc41a82e50962 0x20e40198097107e 0x15240bb41f78012))))) (q (q (q (q (w 0x1ec417482a71262 0x1ebc2ac806703ee 0x25c41f80091072 0x56c64341f78066) (w 0xaa419a85ad023e 0x15da112c2ed05ce 0x1b841bb8123036e 0x9f415482df0b5a)) (q (w 0x6e4286423b83ba 0x23b441b84ef0a92 0x8ec1758335198e 0x664383859b0abe) (w 0x12c42bd8225039e 0x1ebc0fb89210ada 0x20fc00188350862 0x2441c8033012e))) (q (q (w 0xbac15485ac8333 0x6cc1b9836b023e 0x6640198097107e 0x61c54b819a83ef) (w 0x7f40db821d03de 0xa9c17082e311e6 0x58c15b41b780ce 0x288c19184b10f16)) (q (w 0x6640fb8559036e 0x1ebc04b883f0862 0xcc0e28003106a 0x2416a88388333) (w 0x7be3768b24836f 0x24b41cb81ab124a 0x2441c81b7107e 0x32f43c541b78066)))) (q (q (q (w 0xcd46638bd3107e 0xbb417584b1039e 0x20d400488390f5e 0xcc2e281c50006) (w 0x66a0fbc5d9106e 0x1e2c0c38d190bda 0x7dc2ac8067036e 0x1ebc0cc85d9106e)) (q (w 0x1e2a0ccc033038a 0x156408980bf036e 0x7142ec81f7106e 0x28da05fc1990066) (w 0x24842b6883704fa 0x46c08a85ef046e 0x20fc3d781990366 0x44e01980bf012e))) (q (q (w 0x20fc0898ccb02ed 0x2441c80bf012e 0x26c41c40978066 0x6ac49640bf8012) (w 0x1bb45a58503107e 0x13c41cb89db0d7a 0x20fa089c0091072 0xc41a87031346)) (q (w 0x45604b87fb0066 0x61c45580e5127d 0x1c7c16540e58516 0x1af408e86ed0e96) (w 0x1e2c05a84630226 0xa2c30b854b01ca 0xe5c04d883f00f6 0x20dc27880330f5e))))))) (q (q (q (q (q (q (w 0x20da072c0091072 0x394437883f017e 0x25e0198097022a 0x24fc1be89f10191) (w 0x1ebc14586170a96 0x1fec0198003106a 0x1fea05fc0970bc6 0xc41a85e31346)) (q (w 0x2fe04b80bf107e 0x179403d8437107d 0x1d4c258834b17a6 0x56c0c381910f16) (w 0x25c2f187fb017e 0x1f4400188350066 0xce06681388007 0x55203dc0c1024d))) (q (q (w 0x12c45a1409798fe 0x1aec1a18cc4817f 0x39605087d28193 0x8cc0928b4d17e5) (w 0x2dc04a87c901e6 0x44e5e88a60816f 0x6240608be50525 0x16c01241158916)) (q (w 0x22545228bab0132 0x62c3e48a651666 0x55409c81ab052a 0x1b42ec87cd0fb2) (w 0x1cfc14388a30296 0xc2439b888113ae 0xafc18981150ec2 0x2843e98113060e)))) (q (q (q (w 0x782012ca610f96 0x1244098406d8bc6 0xd0c6818b35021e 0x1e40a3803d0252) (w 0x17844ae84511462 0x146c63e87d10e92 0x9405182910072 0x15ec2ca87cd0fb2)) (q (w 0x1cfc32b86490d3a 0x22044eb873b0a12 0x1d8418b83090e6e 0xc1c15f8313022a) (w 0x1f2c05087d30226 0x2c1c681402594c2 0x146c3e84079831a 0x1d8403c8025090a))) (q (q (w 0xc1c15f8313022a 0x1f2c05081130fa6 0x6c530873f0d3a 0x1e624582f8804b) (w 0x2172087c52701c9 0x259408787d1088e 0x1a3a012c0250fba 0x1f2a012c0250e72)) (q (w 0x9601281138036 0x9408ac0090fad 0x46e25887d2804b 0xefa08ec4871831) (w 0x1784242803108a2 0x166c25b88768063 0x13dc38341298f9a 0x4c600d87cb0686))))) (q (q (q (q (w 0x6343b082bf0039 0x1d2421284e5023a 0x12fc0988c7d0252 0x1f4c00d84850f96) (w 0x15ec01284a10962 0xd8a094c0090fae 0x13940ad818d057e 0x28c20a3c01b0f96)) (q (w 0x51c21f843b0062 0x12143e58c7d0e92 0x1cec34e85090036 0x1f5c2bd860d0e7e) (w 0x46e250811b068e 0x1f2c01e826b11d1 0x1d8400487d70036 0x109421a8749023a))) (q (q (w 0xd3425887d30942 0x94004811b0252 0x4c4135859e823b 0x4a408e801b0f96) (w 0x1f5c012857b0236 0x43c3ee411b8012 0x12f43e8410f8236 0xc2012c025021e)) (q (w 0x256a018c00907be 0x1dfc1a18161057e 0x2aa087c01b0f96 0x2dc3a48b07086a) (w 0x2429387d70fba 0x1f440878189090e 0x722055c10f0076 0x14dc04c866d04d6)))) (q (q (q (w 0x3f419e877b120e 0x32c07b87c9007a 0x1f74631847b088a 0x121429385e1076e) (w 0xd6c3e687d90986 0xe601c80090fae 0x28c401c821f0fa1 0x1d84012849b0932)) (q (w 0x111c09b87608073 0x26201ec0ab0fa2 0x2204378824116ae 0x1cdc0e9869d1196) (w 0x15ec44782ef0e7e 0x1f243e687d914ca 0x46e3ee80090fae 0x62c66b82150d69))) (q (q (w 0x130c24285270236 0x1d840df8039007a 0x28c4200835b0156 0x94087849b0932) (w 0x552012c0e50226 0x12140f0403980a2 0x15342f080a10fa6 0xf601285950012)) (q (w 0x1d843a48189016d 0xe5c24281430b06 0x9400487d70faa 0x39401e801b0f96) (w 0x232c6848458807b 0x8449182d68157 0x7440e988cb10f2 0x2b844bf86410c7e)))))) (q (q (q (q (q (w 0x2adc518402182fa 0xf43ee8615156a 0x2843e984850062 0xe5c035802a816f) (w 0x82015c0250faa 0x9bc3e4834301aa 0x6243b08a170056 0x12140238749016e)) (q (w 0xe5c3e687d90c2a 0xf43ee80250faa 0x44c08a80a10fa6 0xae2238abc8043) (w 0xf4c33286f90761 0x1eb425984b90ace 0xac61084671542 0xe5c01d83ab0ec2))) (q (q (w 0x13c422387cd0fb2 0x843e880090fae 0x8607280250faa 0xae22380ad0f49) (w 0x111c01283e70fa9 0xee08980211522 0xe5c15f85610571 0x8401287d50fba)) (q (w 0xf600d80090fae 0x11842dc82570621 0x8b2023ca490d7e 0x17402d8b2f0c7a) (w 0x5cc0418aff01a2 0xb1c13787610f92 0x1f3415f82b9008e 0x243eb80210efe)))) (q (q (q (w 0x1f541cb801b0f96 0xec3e88485004a 0x86200dc03d0c2a 0x185400d88ad016a) (w 0xec3e880210efe 0x9cc00dc0e5007a 0x964be801a8043 0x1af201dc17f02a9)) (q (w 0xf64ed839703de 0x21e445189ff1339 0x88400d40478692 0x90c0dc801a80b7) (w 0x2444048873c80d7 0x1c643bc80090ee6 0x6a041c3350962 0xc2c30240918a8e))) (q (q (w 0x1de45d7876c8143 0x1c642ec8a730ee6 0x20e041876f0012 0x1db425e83ab08b5) (w 0x6c00487731326 0x31a05ac39704b6 0x27b405a8253050a 0x178c3b980350ef2)) (q (w 0x2d63b8875f0012 0x1d6a05bc8a712e9 0x295c0ad81631276 0x1de4258875f0c2e) (w 0x2d43b784b1016e 0xcd41a880830ee2 0x147413586ee8107 0x99400d40b58a3e))))) (q (q (q (q (w 0x121c0ca819a816f 0x1a6034801a818f 0x862068c8f70c19 0x30c093815506e6) (w 0x43e0bf801a81cb 0x81400d40e581ca 0x39453f801a8227 0xec00d4005800a)) (q (w 0xc244800481cb 0x14063801a800b 0x6a002c0030186 0xdcc11740c781b2) (w 0x1c542448219055e 0x1600180050506 0x494031c0630035 0x6a08ac0f101b3))) (q (q (w 0x25d4420811b8a92 0xd2c44787371102 0x212408a81110ffa 0x86413a88430c2e) (w 0x6a088c0090912 0x174c09c4115836a 0x444001411d8b82 0x9ec1be4111800a)) (q (w 0x121c06c41298c36 0x140788111032a 0x69c3dd40058006 0xe6060803881b3) (w 0x33605d80cd01f5 0xa72088c149100d 0x12c45ee41318376 0x23442541378256)))) (q (q (q (w 0x122400484310202 0x50e00180050bc2 0x1d43cb86d50815 0x214424483970472) (w 0x1600280030286 0x50e24485e114b5 0xa12002c003000a 0x1600180050bc2)) (q (w 0xdf41bc819f0d85 0xe60c3803904a2 0x78a019c0bb0065 0x10cc493414781e6) (w 0x1400d4149872e 0x17e0c8805e800b 0x922072c0c301c9 0x21220a5c141092a))) (q (q (w 0x2a9c40041118222 0x236415641738012 0x1420c81730e7a 0x5de52d801a82e7) (w 0x2464d417d9082 0x4440028173031b 0x5cc0c582ba82e7 0xff4025807c82e7)) (q (w 0x5140a0802f163a 0xe407c820b041e 0x31aa017c18702aa 0x70c4aa8be50bde) (w 0x68c01d825d11e6 0x5c4017818702aa 0xe615d819f055e 0x61c0aa8b1d0295)))))))) (q (q (q (q (q (w 0x4cc2c481448077 0x2f942f78a2f07b2 0xe401d81310386 0x5c415d82af033e) (w 0x5cc0178187023a 0x67c30c80f8805f 0x55401781950576 0x8ac142801a805f)) (q (w 0x32a4002402f805e 0x122c68f82088073 0x6c30c819518ae 0x1e340af87548077) (w 0x2b9c3fe404b95f2 0xec183800500fb 0x1a1462240f9805e 0x1407c84ab0fca))) (q (q (w 0x22a208ec02f060e 0x79c19a807d0962 0x1654038811d0322 0xec0178307000a) (w 0x1c2c01f801a80e3 0x444147837b06b2 0xec017813f00a2 0x216a01fc19100e2)) (q (w 0x12c01c8005060e 0xbc028803b007e 0x228c53088008073 0x2430287250d0a) (w 0x3e4258802f060e 0x185c088403f800a 0xec0178051007e 0x41400d40398072)))) (q (q (q (w 0x6c2f18a228077 0x62c0178d2104a6 0x299c00d402f8072 0xfe437801a8073) (w 0x2172025c1630f01 0x227c35b8875097a 0x14223802f0146 0xa6c5ec880080e3)) (q (w 0x28c44f86b710ea 0x14038802f0012 0x1e44051804a80fb 0x210c002802f0182) (w 0x16004807100fa 0x1e3c1cb8ac31481 0x17142ec8425097a 0xeac2f181f5079a))) (q (q (w 0x119400487910f06 0x15745338072805f 0x26ac39e8a61100e 0x200422384bd10ba) (w 0xa2025cc570012 0x12c65e85e31a32 0x40c00480d9005e 0x5643c740298916)) (q (w 0x346400d402f8f22 0xa43fe878d0097 0x40c00480d90556 0x2406c804a8053) (w 0x12e00485870206 0x180465188830c65 0x2204504873d017e 0x2fac42e86c51356))))) (q (q (q (q (w 0x12ac22388011006 0x215c56986c680e3 0x12ac0388cbd04f2 0x2406c80050096) (w 0x12e01484470206 0x1e5c5f587190f1d 0x1e443c184190956 0x61c02540718012)) (q (w 0x183a014c02900e2 0x21d44518469029a 0x104218821b0da6 0xe0c255841910a6) (w 0x1422380090206 0x220c44c84a28083 0x282439e86051946 0x2fac36289ab1102))) (q (q (w 0x21641d584ab131a 0x14004804110ae 0x1060148617088e 0x186430b818d1091) (w 0x3282014c0290082 0xa44db86bf0e5e 0xa63428447000a 0x31b439e85190c25)) (q (w 0x222020c6c51356 0x3cc3b5868b158a 0x6a025c4890012 0x122401f40718286) (w 0x70a039c0290006 0x243458ac500be 0x2d4202fc1910912 0x2ac5a8407d9302)))) (q (q (q (w 0x1f61cb800500fa 0x122400480ed0d15 0x2ae0788cce8113 0x4ea05fc9770561) (w 0x7440e989e916fe 0x194c16e844b0c9a 0x57c03f896f0d62 0x15a405f87590102)) (q (w 0x4c15c84a107d2 0x28c016831b127a 0x66c0658797059a 0x70c00b8ac512be) (w 0x186401884f10156 0x215c42c8a73032a 0x2408183831092 0xe5c04485e10912))) (w 0x1f41a58005052e 0x1cc01480030036 0x27 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2271793298505211346584496205070345),(1,14362550358),(2,12953264180),(4,231),(5,34156250072239479542202414),(7,8301904112017604403301),(9,869278848239050807),(10,702641815212294172),(12,69952773377026010453851045877095014422),(13,168),(14,508963387104264217),(16,12953460911),(17,977386678698819648),(18,134156593668311),(19,508963386433118233),(20,12953264215),(21,391848905400360985),(23,633894821761327122236935381020),(25,1098981673440272436),(26,62129320009790),(27,1153027619290587169),(28,16175079577),(29,9076667382909312974900),(30,56631627120660),(31,16175005889),(32,849258000257983160397439868967),(35,227052842557487),(36,104465886683271),(37,968374535937269873),(38,4169428084751660933152),(40,106115556941876),(45,125906363514932),(47,8855405535413610397841),(48,508963389252026448),(49,10268778631),(52,10268844169),(53,8707894630471481794700),(54,127557845835828),(55,5760466794301891623963564903137297),(56,15369691289),(57,16174817433),(58,229254952943668),(60,132506520920217),(61,7969714102104837128244),(62,869278847500820535),(65,869299743725125656),(66,16040190086),(67,62129185202201),(68,14429659283),(69,886467830992441119156901937158),(70,62129319977040),(72,16175145189),(74,508963387104223285),(75,8855504620653464682548),(76,2150190453584585946951140925186069),(77,7584145509),(78,4362526749),(79,881505190466007057498116571152),(80,25501851701),(84,8855464076158096146486),(85,7969961806681882173575),(90,487303127007551872439725161050508355837996),(91,125906699345972),(93,84122639949876),(94,86321663205428),(96,86321931657268),(97,84122639835188),(98,86321663090740),(99,11611185204),(100,47833118375968),(102,1098968479300739124),(103,1720577375378997295),(104,508967238280806462),(109,55531847196697),(111,56630687506452),(112,436896996302168089),(113,1030040469593304517625139052582),(114,103364361756724),(116,1098981675118133300),(125,1098976176620339252),(126,292766415063351318),(127,3800421126440300625945),(128,9076770979989695537249),(133,1107989974219931700),(135,11074052148),(137,127555161325704),(138,15369281588),(139,131956428546144),(141,1908965),(148,8892344059559652221088),(149,12684369952),(155,1153027619290882080),(156,1098981675118002228),(161,125908511170713),(163,9076766458802043297844),(164,454916890826014737),(170,103365100077108),(171,7181353014),(172,9445602248435887300709),(182,62128917241876),(184,2007092),(187,16510656728),(188,16443547700),(190,1108008668131786848),(191,92919806599220),(193,193520556580881),(197,12282388532),(198,123152886399063),(206,77380144848956866029813934),(207,12550823988),(208,103916399468596),(210,63140621979495804942315924278577897518),(212,59379131064345),(216,107605171299158485925003268),(222,103366375276596),(224,3911101592532161060917),(225,131951194325124),(227,47833118318617),(229,1261043631469527057),(230,7382769689),(234,32038674285319895036256262),(235,1261043633482833928),(236,100616321007668),(237,1108013066782711860),(239,140753059110964),(242,73752444791660927054290996),(244,124807187562548),(245,40878487241341520748845030621819642006),(246,1035927981732978822),(248,4362338333),(249,1878104405485060148),(252,3984951628567161487389),(259,1098981675453546548),(262,968358592548855860),(264,508963389520199740),(265,7248601189),(266,1031422181739896884),(267,134155989606553),(268,140751918014516),(270,102266259734690),(271,5839003673),(275,93098061459255695694307332),(276,117660629868630),(278,1207024624592855044),(280,105016045478050),(282,454916894987255844),(283,925797),(288,1531282152656896006),(290,1031424930250530868),(291,128461577598983638876569647),(293,9076897063189559279668),(295,1008889885857587221),(298,33551491897425698708996140),(301,85772107948053),(303,5608481308422950846488),(304,6420205617060791918644),(305,1080947480969256981),(307,59380540940348),(310,1112516666678607924),(312,1085491217536589876),(314,127557778481204),(319,463918594737496114),(321,123709488111668),(323,3547447),(326,1787965337627713540),(332,1387141674538803220),(336,9002835359620735737908),(337,1108018015055126580),(341,869283249036984348),(348,486445391383396412),(350,1387137825576951828),(352,1616854395546017857),(354,508963389520248894),(355,1085491219684073524),(356,508963389520224273),(359,963875883843239997),(362,508963389520125981),(375,495452588020785190),(385,1099005867796832419),(407,215426352397781691466688806934),(413,55531847393312),(426,1049464617057697924),(427,508963389520199728),(430,436900846270709780),(431,56631627538457),(432,119687825583426245176467500),(449,548888),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(458,195719848542285),(464,13691822212),(465,15302434948),(468,1477237307995709508),(485,22079373332),(489,15053020595190753755202),(491,923326993851793540),(494,932334193106534532),(497,986377388634980484),(514,12987768894067814449177),(515,13209345994085242626116),(520,1153049062989807768),(522,140753059455191),(524,62129319977047),(535,6510092341),(556,27985223716),(567,209463743324185),(574,4362567712),(595,193520556793888),(613,23623114831),(620,74357239909522245437104278),(621,1787965337627672585),(629,1153055660595527734),(644,3481969),(658,508966138433806398),(659,132506520920279),(660,508963389520265281),(667,1823994134646661126),(683,4169428067158132711472),(685,15090697696477651927065),(695,1585329197751181337),(702,1612350795918622799),(705,4169428086949878964241),(716,8191327264458147291289),(740,436900846404632596),(743,4169459609949052469280),(757,210013633912911),(760,1099010815800647895),(765,17181769944),(772,1261038133911388167),(776,3210048753788418170905),(787,436893148883714056),(788,1823994134176776196),(792,5679337159514505195038023350485017),(793,277331515939669825596911108140),(795,3547445),(796,3449113),(797,9924825742699498405954),(802,14056914439506230026321),(803,3514649),(804,3547417),(808,3547421),(813,3252517),(816,100065759387672),(821,1783483730447679532),(822,1819512527466643500),(823,1842030525603495980),(825,33853833920188962826453008),(826,1099010815330541737),(831,968374537145360519),(834,712759),(840,25635987503),(849,7121298999746992775313),(852,3481929),(855,14610298737421724516418),(857,3539004),(863,3514709),(869,47834259308609),(871,1026900988382969956),(872,864771401797632064),(878,1008885487811174433),(880,963850593599782998),(881,819735405523927094),(882,1035908187637710950),(884,229255422976068),(885,3449189),(886,3481957),(888,1441214007528112173),(890,3449191),(895,2271899778577775274351287710793772),(896,27918082073),(897,135256105328833),(902,53330676531229),(903,684627416702812184),(905,227055728476210),(906,1008886589873487968),(908,132506520658103),(910,73751227189444172354920472),(915,1715933587817988144),(921,1477224662806241285),(936,8560316177025856176152),(949,7969961814378463568007),(963,508962289069072444),(970,8892402629996791210129),(972,824244503850426503),(975,6510272537),(980,7584129111),(990,195719848542244),(992,5838921781),(993,463918594066161684),(999,1657386792057839633),(1005,25501900829),(1007,238710573607624726),(1008,7896026207196327354393),(1010,53332622835772),(1012,3691225113),(1013,1080982120351064196),(1019,1491011),(1049,56631627620439),(1066,1044953324338995353),(1074,34156139355734144765370388),(1075,77378373745326065200660625),(1078,3416421),(1083,34156176199688194714189870),(1084,3383607),(1085,1878063173933506628),(1088,3416445),(1089,210013231177775),(1090,1099005866857128089),(1091,59380138229792),(1094,56631627538454),(1095,210014305050686),(1097,3210048751038095368212),(1104,434205),(1105,3383679),(1116,9445818460804647592017),(1118,56631627538487),(1119,3137889),(1120,1724931989905735712),(1123,32989040255001),(1125,3416405),(1129,972861642084778017),(1132,3514721),(1134,3449173),(1136,3113149),(1137,77378373722804218773110941),(1138,210013029670967),(1141,53332152950839),(1150,5839003677),(1151,262470492037476332793191841836),(1155,369312763308326932),(1168,869295345141883030),(1171,436893148883714068),(1177,3383655),(1188,2531388),(1199,7969754636151019479173),(1202,3449175),(1203,27918000193),(1210,25502294117),(1212,132506722246872),(1216,3416124),(1218,2891836),(1219,53331683147808),(1224,77379554359460933263442077),(1227,1441187618577842208),(1231,23690199102),(1235,6510215223),(1236,292764214899187720),(1237,3514711),(1240,9445818463007429484711),(1241,53332152991809),(1249,208914793013293),(1252,193521630584864),(1255,27985223762),(1261,22817841172),(1276,4362510356),(1277,4362510361),(1278,27984830493),(1282,7121168376110975983637),(1283,125356539945014),(1284,27985068109),(1286,102762864122339382974906374),(1287,702645111263600673),(1288,227055459901495),(1289,53330005368857),(1292,1612349146651058246),(1293,864776896871931929),(1300,1396151622304055321),(1302,188022998622278),(1305,35738154885152),(1306,27985322085),(1308,1108020211259728022),(1310,53330676473909),(1311,228706002673696),(1313,1035913683047718933),(1319,193521630584926),(1320,209464549187678),(1322,6509994013),(1323,53332622688288),(1327,794689),(1328,210014305050718),(1329,105565935607982),(1336,187472101801992),(1337,134155519844545),(1339,23958749244),(1347,229254953189412),(1348,77379554359468629844836509),(1350,45084003508249),(1353,24181099080591836279111688),(1359,186923754954777),(1361,972869339471618183),(1367,486443190145482772),(1378,972865490711134341),(1382,1107986125592977431),(1385,131951059804241),(1387,126458199326803),(1388,1080981565830127687),(1397,56630687752212),(1398,5839003701),(1402,1612349146651205670),(1408,1612345298226176038),(1409,47834259267606),(1412,495452590638030895),(1414,47832782577689),(1420,1035913683047817277),(1426,1603338098971279396),(1431,14647012062339038109700),(1433,1396149973036507155),(1434,153933775577107),(1436,279253415614423060),(1440,16576725046),(1444,3137817),(1448,27918082103),(1456,175926223003680),(1460,3210012722242485690388),(1467,886432171481282684980134993958),(1470,6510051360),(1472,486424498045157408),(1473,14942340134597927993410),(1490,1396151622304178198),(1491,1396151622304153625),(1492,8486204919017993150497),(1493,3456759802610970293228846808983953707041439748),(1494,62129319837763),(1495,7584145495),(1498,62129655570512),(1499,193520556679200),(1500,229255758520380),(1502,1035911484762939416),(1507,7969961814378463568020),(1510,4169419078101356781621),(1513,51681207689245),(1514,436900844458475549),(1516,22951944247),(1522,972865490711117959),(1525,56631627595863),(1531,56631359103041),(1536,1013398437112578076),(1547,1153027620231053345),(1550,262470492037476332793527459884),(1556,1387141674270367764),(1569,8855473088854506528832),(1575,35737819324464),(1579,127558449897625),(1580,115460385735011465050636398),(1586,195720318345317),(1592,1441187618913443865),(1596,6912925761),(1608,105565330792512),(1610,127558718521527),(1615,1860047126156558374),(1616,25501802525),(1617,25501802541),(1618,5838905369),(1623,22817177619),(1624,9003056068993060470933),(1625,56628540252207),(1640,1008926177124515936),(1647,188022327492633),(1652,1013398437112283152),(1654,9076766458802244731033),(1655,869299743725289634),(1657,115456216144786130077171756),(1662,7969961814378463568008),(1677,126457663250599),(1685,1013396238090027156),(1687,10134151233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x257c0178a4310c9 0x186400780ab0386 0x12240048005032a 0xa4001808900e6) (w 0x158400d839709f2 0x3c1628842801f 0x2403e834b0026 0xaac0254013872e)) (q (w 0x3c42187fd05aa 0x122400480050202 0x4c01480030bc2 0x8d415987e4801f) (w 0xe5c2588ad306ba 0x315c2e281ea802f 0x5c4248a73032a 0x201c079892100be))) (q (q (w 0x1400d8013001e 0xc2f084890012 0x2142007c0730052 0xa4001800f00e2) (w 0x61c025401380e6 0x269c03087911002 0x1421884b114aa 0x4c01480030012)) (q (w 0xb62ec8a72802f 0xbe00488431096 0x1b3c4af8bd30f1d 0x1d441a5854d0156) (w 0x40c02580710ffe 0x1cc2448009000a 0x3c00b80130112 0xaaa018c0290006)))) (q (q (q (w 0x1cdc44080311942 0xbc009800514c2 0xa4001800f002e 0x1ff401687fe8063) (w 0x1e3c4af81c2805b 0x328400d81430156 0xd2c44787371102 0x1224002804b005a)) (q (w 0xbc009808900e6 0xa4001800f002e 0x1424067806e801f 0x1c9439686511146) (w 0xc6c65084350e62 0xaac50288450eaa 0x12fc00781950322 0x1408183830062))) (q (q (w 0x6a007c0170026 0x5d44c340138402 0xa62b18bb4802f 0x762017c0091071) (w 0x59c3ad403182fe 0x59c3b7404b82c2 0x58400a405f82de 0x1d0a037c0c30176)) (q (w 0x5840b5801500ca 0x4845f2812701d6 0x178c176401582b6 0x5403787991546) (w 0x560ad818b0916 0x19600a80c11a55 0x5c413881e50385 0x3bc07581190316))))) (q (q (q (q (w 0x49a032c15b00ca 0x5406080650916 0x5bc38a401582b6 0x1be0b786dc80cb) (w 0x30c0b780310fa5 0x5407780eb00ca 0x5c42f1824a8063 0x1ce33f801a80cb)) (q (w 0x1e340608069023d 0xc40b0816f00de 0x1ca00ac15b002a 0x5402f40318316) (w 0x1ce0048bbc80df 0x3dc3f5825f0541 0x19d43bc80730eda 0x540b881670036))) (q (q (w 0x6a037c06f026a 0xbb412f807383ba 0x540c585e300ca 0x12c0b3806f026a) (w 0xc0c1d04015802a 0x12e0e185450bb2 0xe22032c54b0035 0x18ca025c3a30096)) (q (w 0x59c4cb406f8aa2 0x1fe2c28b0880fb 0x2a040c5510dfd 0x2c45b4400b8b02) (w 0x2fe13e801a8157 0x6a067c2810035 0xa2c00d40d98512 0x3b629e801a81d7)))) (q (q (q (w 0x6a077c2770035 0x7ec00d406780ce 0x3e60ff801a81e3 0x144200dc2030035) (w 0x1f7a082c179022a 0xe341c584830196 0x85a088c4c50bc2 0x44408241198bb2)) (q (w 0x149c668870f02d2 0x6ac1eb83dd07c6 0xd541c785d90a22 0xd5408c804b0386) (w 0x41604881048223 0x11644c082b313b5 0x297c36841199196 0xe438a800f023b))) (q (q (w 0x1764288411f8386 0x24402581110346 0x276a088c38f0386 0xf42098c8cb0162) (w 0x1bb402a8c651172 0x1a940d586bd0226 0xe5c098803d13b6 0x27ec36880eb0c2e)) (q (w 0x19408f870f0162 0x15600486e50386 0x1b3a098c6150829 0x28ca02ac11100aa) (w 0xd7c36741118626 0x1b8408f870f0e32 0x70c00486e500aa 0x224c01b86108267)))))) (q (q (q (q (q (w 0x185c1d581330dc6 0x2c402a86e101d6 0x1b940e1811f0e1e 0x27ec36840378012) (w 0xde08f870f006e 0x1b3c37180dd1119 0x1854032810503be 0x1c3c1c7804b0386)) (q (w 0x243728037023e 0x1b434286e28097 0x123401b81c300ca 0x12e0258465023e) (w 0x15630a80650bf5 0x17c4151811d0e29 0xdc0b881c300ca 0x12e02586e10bc2))) (q (q (w 0x33b2036c6910ce5 0x32bc31441058bd2 0x3c409411d8a6e 0x87208fc0090ee6) (w 0x23a067c0cf01de 0x1c4a022c093008a 0x102443b8297091e 0x1474126804303aa)) (q (w 0x15ec4478a610a3e 0xc2c18c88a31266 0x2e402540438aa2 0x24e5e38ac50ed6) (w 0x2dda034c0690249 0x298462c84a1039e 0x3be2bd89331146 0x41442a841b1a35)))) (q (q (q (w 0x3252082c0090b32 0x7b400941338236 0x1b2c407413f8226 0x2442183ab001e) (w 0xc2c14c4141888e 0x3c4066804a8287 0x1402078c06300ce 0x29dc0a2c569035a)) (q (w 0x8b20a5c3190ad2 0x4f4097801f0c76 0x19c01b401f8276 0x50441a403780c6) (w 0x5360e780f8827b 0x12a03dc18900f5 0x1e0088007001a 0x360098053027d))) (q (q (w 0x2a22008c0d90d45 0x860c7837b0042 0x1dba029c1191021 0xfdc04b415f827a) (w 0x5e428685111962 0x25e27a80ed022a 0x3a2076c1011021 0x7a465840e9833e)) (q (w 0xa7c22587128203 0x1fd4002876482d7 0x42e079810a82e7 0x1e12000c05d0001) (w 0x209a0b1c16f02c6 0x46c2f9416f975a 0x1224049417f8bb2 0x1714082409381e6))))) (q (q (q (q (w 0x61e24488850b86 0x61c03282c91091 0x210c04981850eaa 0x24e03888410012) (w 0x73c0d58a8701c5 0x22401b801b0226 0x210c038884109e2 0x17dc2e182970012)) (q (w 0x313c13485e10912 0x6e04987fd00ca 0x1a202ac48500a9 0x17840bb40698326) (w 0x3462bd80d08127 0x15944e182bd0e4d 0x109c46085ea81c7 0x136c597810c830f))) (q (q (w 0x6461cc8732821b 0x1c47180bf19dd 0x24e2428092817f 0x261a0c9c9fd147d) (w 0x252461441958862 0xc2c18c866a8333 0x11241c980808337 0x220422e84630c02)) (q (w 0xebc12040819196 0x24cc46e851d0afa 0xe641e581908347 0x118c1cc811c8323) (w 0x1a0402386bf0cda 0x10a023c0b10cf2 0x220422e86010b6a 0x1acc320863f1196)))) (q (q (q (w 0xf1428e40438c92 0x54c0a885b5020e 0x1834530845d08c6 0x1cac49988a311ba) (w 0x1aa08ec57b0e4a 0x22c22e406b80ee 0x1cdc39c88cb0dea 0x1c10e407794c2)) (q (w 0x54600388668117 0x33ba0a9c0071321 0x1c13041a7800e 0x6ce0038230835b) (w 0x33a010c0070041 0x1c01d40cf800e 0x23c0428794800f 0x69c11e823f008a))) (q (q (w 0x11040cb815106f6 0x109c1d4403b8c36 0xd0c0968cf2808b 0x48405c8036810b) (w 0x22fc265408f824a 0xc2c43b40b98bd6 0x112400581cc8243 0x232c440845d0c02)) (q (w 0x27244c386d50616 0x2e0b480b10862 0x2c41138609008d 0x4403581a6808f) (w 0x2343b9406b81b2 0x24218816f0016 0xe5c18c80808017 0x135449389870daa))))))) (q (q (q (q (q (q (w 0xc2c18c82548103 0x12c45be81cd0b92 0x2e40b480810856 0x1de442b883104c6) (w 0x68a005c0090016 0x2a34392872b0b6a 0x15ec058831b1942 0x228c1a6888e811b)) (q (w 0x283425b86b710ee 0x16454940d980ee 0x36202cc3af01a6 0x28402c8077097e) (w 0x211440f8043023a 0x181202ccbb50162 0x207c0588043023a 0x32cc32d819a80ef))) (q (q (w 0x1d52023c30b008e 0x11c3fe816500d6 0x2ed42af856500b2 0x207c05880430322) (w 0x27ec407809b1082 0xc1c422808d0f1a 0xf0c50c404380ee 0x232c37a846308ba)) (q (w 0xcd444787370e72 0x10c21a87550022 0x2343c68077060e 0x2c42bd89fb101e) (w 0x1dbc42288431092 0x4624280090016 0x261a021ca7108c5 0x93c4ed40478626)))) (q (q (q (w 0x25d43228bb480b3 0x26c409406b8ac2 0x8dc0be40779022 0x36611b884a81a7) (w 0x82016c2370059 0x1e3a05fc18f017e 0xb405f806b011a 0x3642bd802702ae)) (q (w 0x24232861902ee 0xc4c00e402d8bc2 0x5dc03b80d9003b 0x178400480d3005a) (w 0x26c0bb8770805b 0x1784004802d0ee6 0x2062016c00b0022 0x50c5d5406b93f6))) (q (q (w 0x2c414b816b048e 0xa34083408d9266 0x7c097805d0d5e 0x1e5c18d815d0276) (w 0x21644188619017e 0x6bc046880700d6 0x1ef46328145072a 0x24cc35486ed080e)) (q (w 0xa1c32486370ca2 0x118c36086b70d7a 0x5dc42884f1072e 0x212441888590162) (w 0x24016877910ae 0x2e00580110bc2 0x27e402380a311a5 0x1c42f080ed0862))))) (q (q (q (q (w 0x12240078089006e 0xae4328801e8023 0xcec3cb803d0d66 0x48c0ad81850146) (w 0x28f440380f319fa 0x1b5402281830eb2 0xc4c1cb89810d4a 0x215c42c881910a2)) (q (w 0xe0c00780090022 0x22401b80710206 0x26c42040118912 0x2400888431092) (w 0x49a008c00b00e2 0x1f3c0fc80a319d2 0x1c242db85b5155e 0xe5c5dc8561179a))) (q (q (w 0x3ba00fc3131096 0x18143ff872501e6 0xc4c00f809b012a 0x53c088401f80ee) (w 0x4ea016cba511ca 0x6240518797010a 0x3cc67e812302b6 0x1bac1ca802d100e)) (q (w 0x1cac14386511146 0x18140a587310e4a 0x2064428831309e2 0x3c004801f10ae) (w 0xdc03881030706 0x2c00884890112 0x1614215806e8017 0x204443830b0632)))) (q (q (q (w 0x5a45be84b1039a 0x1654008c0b10172 0x1c0c409880909f2 0x1d9c40780090bc2) (w 0x7e2f085270e06 0x2d42016ca130ee1 0x2c00f802d0232 0x47c06d884a805b)) (q (w 0x208c00840378012 0x5a409b40118ee2 0x1b5460b84ce808b 0x1d9408c84b10106) (w 0x3ac30b8011008a 0x14c38040118b2a 0xb401b80110ece 0x672008c00b003e))) (q (q (w 0x6ac2af80f91362 0x1af43768b2518ca 0x21044218059072e 0x3ac01f8617090a) (w 0x203a016c0650012 0x44016802312f2 0x2c0328465003e 0x297c098876e8023)) (q (w 0x44005806513f6 0x14c5a887f48023 0x17dc2e185c5020a 0x12242f0807100ca) (w 0x1ff200fc42f001e 0x6c082878d013a 0x203c2fb85c30b8a 0x12242f0803900ca)))))) (q (q (q (q (q (w 0x2c008801f001e 0x50c07188fe8017 0x460d287310c6e 0x298439c896519bd) (w 0x37a00dc447097a 0x2944650401f8162 0xde4c28a4e805b 0x1163cb84190f21)) (q (w 0xb641f802d0f15 0x2c0168bd50089 0x64c3c5402d8012 0x12ac0164047907e) (w 0x11a016c00b008e 0x11e3c5876d02ea 0x5d45d484190ef1 0x2c0238045005a))) (q (q (w 0x63441a40478012 0x11e00580471092 0x114621817b0059 0x11c00780030282) (w 0x2052016c0090016 0x2042022c775001e 0x1db2023c771001e 0x3c3bc40538006)) (q (w 0xd7c3c740599032 0x1f0c3c185e302fe 0x1d6c30c80090f22 0x1e2c007825b001e) (w 0x9fc3c8406b8016 0x1de3c282970012 0x32c2c180690e85 0x4cc3c7888d072e)))) (q (q (q (w 0x1e444fd875b0916 0x1e2c03b87830012 0xb403587850016 0x662016c8a10f2e) (w 0x129425780110242 0x32cc21880290af6 0x5fa008c43100c2 0x186401040698bc6)) (q (w 0x4cc00887fa8043 0x20e4058809b106e 0x2441a881b1076 0x460058103091a) (w 0x212c07081331001 0x1ff2035c0091086 0x210405881330f86 0x40c246806b0832))) (q (q (w 0x443d480110016 0x14c20c811e8023 0x1ae005801102be 0x1ac18984ad006d) (w 0x2c008805302be 0x215c00f80588023 0x44005883f0012 0x215c56c89b2803f)) (q (w 0x7c005883f0012 0x1fea008c0111092 0x203430c80bf004e 0x2c00188390eda) (w 0x7e008802d0012 0x2fc19a80ab1001 0x47c40986190042 0x4400d80218012))))) (q (q (q (q (w 0x2fa013c01f005a 0x3c33040378c32 0x2234023406b9922 0x300404781330196) (w 0x1ac01b87670916 0x4400f8021026a 0x20e200fc027005a 0x1db400f8009003a)) (q (w 0x7a00ec00b0006 0x34bc047402193f6 0x243b9848b0312 0x7c00e802118f2) (w 0x201a00ec02d0022 0x71c40c80370f82 0xb400e800b107e 0x2bb402c40118022))) (q (q (w 0x2c00e883f0022 0x7625781868023 0x231c18387e106f9 0x203407586170ff6) (w 0x10a00fc0110016 0xc6c133805d1172 0x20dc3c58753072e 0x7c38c80370076)) (q (w 0x185c01f80eb091a 0x2441c8103101a 0x4403280b10016 0x123401f401f93f6) (w 0x7e652801e8043 0x19041b18acd0211 0x220c03740278d2e 0x1cf40508ca30c02)))) (q (q (q (w 0x1b144d588811412 0x111c0088595145a 0x20cc005801f00a6 0x7c029811f0756) (w 0xcba016c42f0016 0x12f41a58bd90082 0x1c643b280e7052e 0x243b983ab088e)) (q (w 0x57c01c876700a6 0x4400f800b005a 0x20c51c85f28077 0x32c07387650bc6) (w 0x1d9c01d8771111a 0x1dcc032861500a6 0x2c016815f0072 0xee00f80090022))) (q (q (w 0x57c01c87750381 0xec1898011005a 0xee005801f00a6 0x185401d80690ec9) (w 0x7c016815f0072 0x1bca020c0110016 0xbb40e78b01139e 0x1d942f185f30b8a)) (q (w 0x1dc444680cb0076 0xe403287730082 0x185402984470012 0x2c00f802d02be) (w 0x3d4025400b8022 0x4c0d980488023 0x4fa00fc07301f2 0x2032016c04b00ce)))))))) (q (q (q (q (q (q (q (w 0x16005876d000a 0x55201dc4a70c61 0x10600581790202 0xa021c1690099) (w 0x2c2a282750d0a 0x5cc5fb8800808f 0x2413a8003008e 0x1d9a023c00b0a8a)) (q (w 0x1784151804994be 0x15143b2868500a6 0x14a023c0470016 0x1de402c807111d6) (w 0x1012023c047100e 0x1364cf8a110c7e 0x17600581a101d1 0xa8c30b85e10821))) (q (q (w 0x2edc01d40698016 0x1a6434d863911b2 0x4ac020403b8302 0x1ae00581150236) (w 0x2c08a811b0081 0x11c0b4806a8083 0x9640d68162808f 0xb403181130026)) (q (w 0x5e408a811b019a 0x1ac1ad800b0012 0x1ae264806b00be 0x1832037c8e10081) (w 0x17ac2528565183a 0x1840148bb51146 0x11403787250af6 0x1fdc035811f0862)))) (q (q (q (w 0x1c43b24045808e 0x2fdc029406b808a 0x1140b9880100d6 0x62022c00b0012) (w 0x31c45c086990aca 0x1872035c0d5067a 0x652037c00b00a2 0x11c020830702d2)) (q (w 0x2c07d4045808a 0x1ce0058138808f 0x2ea03bc00b02a9 0x2c06140818016) (w 0x21600581708107 0x62a046c00b02f1 0x2c0cf408f8016 0x28600581bc812b))) (q (q (w 0x76a055c00b03b1 0x2c0ef40b18016 0x2fe00581f28177 0x832061c00b040d) (w 0x2c10a40cb8016 0x36e005821881a7 0x92a06fc00b0489 0x2c13640e18016)) (q (w 0x39e005827481c7 0x6c2074c00b0505 0x2c15140ed8016 0x2f600580bc81df) (w 0x30203ac00b00e9 0x2c02840c18016 0x31600580c480a3 0x45207ac00b058d))))) (q (q (q (q (w 0x2c01940fb8016 0x406005810e8067 0x31a00ac00b0029 0x2c0a340c78016) (w 0x33600580cc820b 0x2da078c00b01e1 0x2c02d40b78016 0x39600580e480b7)) (q (w 0xc203dc00b00f5 0x2c00340318016 0x25e0058096800f 0x42a083c00b02e5) (w 0x1c40af400b8016 0x32c42e884d880e3 0x342438aa301c6 0xb40318013009e))) (q (q (w 0x3607d808d019a 0x1c40068aeb00a5 0x33c04a80470146 0x33401680630226) (w 0x3ec28b8045011a 0x38c0bf400d8122 0x343b780138c2a 0x3602280fb0122)) (q (w 0x3ec08d80e30161 0x343bc80451092 0x1140048842801b 0x1dca016c079001a) (w 0xb6006802d0012 0x34016809710ad 0x40c02f8a32801b 0x3bc4078041060e)))) (q (q (q (w 0x3402285450bc2 0x3fa016c0451092 0x33c19f80f9039e 0x151404680fb00ba) (w 0xac3c680091086 0x1a4407402b808a 0x151401688350056 0x3408180451092)) (q (w 0x404c89a88057 0x1f45b08315014a 0xcfc0b3847d1672 0xb6062804a8003) (w 0x4e04880fb0025 0x26448340478056 0x176049802a809f 0x18e22380dd1605))) (q (q (w 0x5fc07d811b01c5 0x20fc03188190c32 0x34015804700ba 0x1ff40098806801b) (w 0x36a006c045001a 0x16543b7800f0c3a 0x1c92009c045001a 0x18142da81cf193e)) (q (w 0x1e341b88a8d01f2 0xc1c037861d0af6 0x10408d85f31086 0x23407d80090bc2) (w 0x3402280130b2a 0x123407181768027 0x11409e811b01f6 0xae04980138026)))))) (q (q (q (q (q (w 0x532023c0e90ecd 0x155c19f82ef04d2 0x1a1401780230af6 0xc1c0bf81770c32) (w 0x3ec08d804101c6 0xac009800d008a 0x1ac18a804e8027 0x28a45d381d10b72)) (q (w 0x8e0b380d501fa 0x1bc403e84db06c1 0x191c34a8b3503ae 0x3f4011868d10f2) (w 0x8e06a8167067a 0x20043fd8baf0019 0x36009802b0012 0x23406f80cd0095))) (q (q (w 0x11f2009c00d01f6 0x3400a80b7060e 0x34c05e804a8057 0x106006805b011e) (w 0x1044078a1b0255 0x2dc2f480070ece 0xac00680310026 0x2c343c240458126)) (q (w 0x203400980410ece 0x178c08d8007003e 0x2dc183802b008a 0x1ca006c00d01f6) (w 0x3b2009c3070182 0x1ba431484fb0cba 0x29c02b886d08b2 0x52431386d50166)))) (q (q (q (w 0xe5c0bd84330306 0xae19f804c803f 0x23fc2ad8b490d21 0x88c19d8b6107a6) (w 0xcfc01d836306ce 0x20c025403b8302 0xbf4063808a8083 0x12c04080cb00ee)) (q (w 0xb2022ca6301ca 0xd2c52b402d817a 0xc74186866e809b 0x1940738048809f) (w 0x213401588108093 0xae00682d30fee 0x1b52026c1690099 0xe5c02bc4cf00ea))) (q (q (w 0x134024402b8056 0x3452f8810809b 0x384080801080b7 0x214018802d0156) (w 0x60402b40118bc2 0x13402d87f5140e 0x12c400680110092 0x1bac04f402d8452)) (q (w 0x1a5c33b872b06ca 0x1fc00f8b830c0a 0x13c419d83171302 0x1dd43b887730eb6) (w 0x295c16987f70012 0x7e0068a0f067e 0x1c343c9803b0f1d 0x295c25284af003e))))) (q (q (q (q (w 0xb4c3fb8a0f067e 0x13c302401f801a 0x1afc03f83d30e5e 0x2a7c19d801d094a) (w 0x1d9c3c28a1b0056 0x7c40888151026 0x165400482d30fee 0x34032802d01ce)) (q (w 0x7e2378604803b 0x6ac39788e10141 0x2b454f803d0d7e 0x204c3b387f50f0a) (w 0x39c00e8a5f1022 0x3401680650012 0x283c1678b7c803b 0xb400e880d0006))) (q (q (w 0x1dcc04d87788007 0x7600680090ee2 0x2062015ca070151 0x297c40888130136) (w 0xe001800d0012 0x1b408680af0395 0x190439b89971666 0x2fc33586970d0e)) (q (w 0x28cc1838309062a 0x1fc02f833f072e 0x211440f80110ffa 0x194073876f0b2a) (w 0x244218841106a 0xc5c00f402d801a 0x39c3b7802d0f1a 0x3441a884100ca)))) (q (q (q (w 0xc420880f022e 0x4140224003801a 0x194077400b8016 0xe5c03a8700803f) (w 0x3c3bc884910a2 0xb600685e1003e 0x3401584310085 0x24008801d01b2)) (q (w 0xb42f0801f001e 0x72015c00d0006 0x228c348401d801e 0x5c36985cf009e) (w 0xf4c3c7856f02ea 0x26c01484a50aa2 0x15ec0308bb50172 0x7406c800d0862))) (q (q (w 0x24015843102de 0xc01685e1003e 0x26c4214017801a 0x2401680171082) (w 0x20fa00bc00d0006 0x5c001800f0042 0x5c01788370136 0x3cc0704003801a)) (q (w 0x20445f5811e802f 0x1e7c00684ab14be 0x2fac42b401d8006 0x1234004803f10a2) (w 0x740068465001e 0x106400fc0030956 0x28c06140218006 0x2d04400816d000e))))))) (q (q (q (q (q (w 0x2434280850042 0x1e001801f003a 0x223423280d702bd 0x210400180091086) (w 0x20da001c00d000e 0x34428800300aa 0x19405d40078d0a 0x185400387ff003b)) (q (w 0x1e00688510006 0x3c403d809d0f2d 0x121c042802501ce 0x10400b401f8006) (w 0x178440380890062 0xc00f8085004a 0x5c02a8778802f 0x206200bc00300a6))) (q (q (w 0x14023800f01ea 0x54a00bc003002e 0x186c0c780510252 0x6434c401f81d6) (w 0x1fc10980010ad2 0xcfc16987f7000e 0xa000c01701aa 0x20ec000401980aa)) (q (w 0x5c0b38019005e 0x8400f880c8043 0x7e00c80030ff6 0x7c00ec6150039) (w 0x1fa43fd401f8006 0x1e2c0018017003a 0x201a00cc019003e 0x215c42c80110002)))) (q (q (q (w 0x3a440c81670012 0x6441f8003002e 0x40f887968003 0xc074881902ce) (w 0x600b8019107e 0x3c01885e90015 0x3e34280008017 0x1c3b988bd0ec9)) (q (w 0x2ec01c80090002 0x5e001861500ca 0x3c042888d09d5 0x1854032800701ae) (w 0x5e0018001002e 0x23f406480130f2d 0x540478001010a 0x3e00b800f100e))) (q (q (w 0x3c3bc821f0001 0xd7c02c400f802e 0x5c0048857001e 0x1e3a000c0070002) (w 0x1e00687ff013a 0x1584007c5251631 0x5843c840138002 0x158400982111702)) (q (w 0x1e00383430002 0x2407380f100f6 0xc0298485010a 0x1cdc1e1887a8027) (w 0x1584294888f01a2 0x1dc43b28773067e 0x3400480010026 0x3dc38e82108027))))) (q (q (q (q (w 0x73c17482ed066a 0x1dcc2bd82c115ea 0x4c047800b0ee2 0x2404280530bc2) (w 0x212a005c00d0002 0x1fdc42687ff0046 0xd40004013801a 0xd0c000800901b2)) (q (w 0x4e0008013001a 0x9a00bc00b0012 0xc5c3ed80ad1102 0x3400a808f0f1e) (w 0x15840078b808033 0x4400c83430002 0x5c00a85e10012 0xc5405a400b8016))) (q (q (w 0xcd45c083570612 0xb0457a81cf05d2 0xbc2f1857b09e2 0x20ec41b80010ac2) (w 0x5404782d30016 0x2042005c00d002e 0x2c11b800d01d2 0x12007c0010006)) (q (w 0x5640c7878b010e 0xbc00088370c32 0x3c001800b101a 0xc1c3c34005801a) (w 0x3e34280048017 0x19c025800b0065 0x3040c4807b17ca 0x1400080030916)))) (q (q (q (w 0x3c3ff8765010a 0x1e0048007001a 0x24000801b1095 0x2002005c00d000a) (w 0x4c00340118036 0x2ebc00040078012 0x440834013800a 0x140008009001e)) (q (w 0x6c3c84007800e 0x212a007c0050002 0x240028001175e 0x28d44b3400d801a) (w 0x360008005001a 0x40028baf023d 0x6a40074011801a 0x4c56b8813006e))) (w 0x34008800b0ac2 0x1c00284650006 0x10012 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h62 h63 h64 h79 h92 h106 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695762 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),Z1958,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨(R u15 Z308 15),Z1221,Z2221,Z3569⟩,⟨(R Z564 u79 79),(R u85 Z1490 85),(R (R Z2563 u52 52) u58 58),Z3817⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),(R u63 Z2815 63),Z3944⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4086,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u101 Z1998 101),Z3318⟩,⟨Z455,(R u121 Z1265 121),Z2382,Z3651⟩,⟨(R Z614 u92 92),Z1527,(R Z2617 u52 52),Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1760 u100 100) u106 106),(R (R Z2885 u52 52) u64 64),Z3985⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),Z2057,Z3433⟩,⟨Z497,Z1320,Z2409,Z3715⟩,⟨Z718,(R u63 Z1562 63),Z2680,Z3895⟩,⟨Z926,(R Z1815 u100 100),(R u121 Z2932 121),Z4008⟩⟩,⟨⟨Z173,(R u85 Z1167 85),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3501⟩,⟨Z528,Z1379,Z2479,Z3769⟩,⟨(R u15 Z780 15),(R (R Z1628 u28 28) u64 64),(R u62 Z2764 62),(R Z3922 u20 20)⟩,⟨Z972,(R u101 Z1896 101),(R u124 (R u121 Z3028 121) 124),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4065,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨Z400,Z1225,(R u124 Z2259 124),Z3575⟩,⟨(R (R Z588 u28 28) u44 44),(R u62 Z1504 62),Z2586,Z3827⟩,⟨Z816,(R u101 (R u65 Z1692 65) 101),Z2829,Z3948⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u36 Z2017 36),Z3325⟩,⟨(R u42 Z469 42),(R u121 Z1277 121),Z2387,Z3656⟩,⟨Z618,Z1538,Z2636,Z3875⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1771 36),Z2906,Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1132 21),(R u57 (R u42 Z2070 42) 57),Z3439⟩,⟨(R Z510 u106 106),(R Z1336 u92 92),Z2435,Z3721⟩,⟨Z722,(R u63 Z1571 63),(R u124 Z2688 124),(R Z3900 u20 20)⟩,⟨Z931,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2937 121),(R Z4018 u20 20)⟩⟩,⟨⟨Z184,Z1182,(R (R Z2193 u44 44) u59 59),Z3519⟩,⟨Z532,(R Z1389 u92 92),Z2485,Z3776⟩,⟨(R u15 Z784 15),(R (R Z1632 u28 28) u64 64),(R u62 Z2771 62),Z3926⟩,⟨Z983,Z1905,(R u121 Z3041 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),Z1983,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z404,Z1231,(R (R Z2299 u46 46) u61 61),Z3598⟩,⟨Z592,Z1512,Z2591,Z3832⟩,⟨Z820,Z1712,(R Z2856 u127 127),Z3954⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R u36 Z2028 36),Z3331⟩,⟨(R u42 Z475 42),Z1294,(R u63 (R u15 Z2392 15) 63),Z3668⟩,⟨(R Z643 u5 5),(R Z1550 u126 126),Z2643,Z3879⟩,⟨(R Z904 u20 20),Z1785,Z2910,Z3999⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u121 Z2102 121),Z3458⟩,⟨Z516,(R Z1340 u92 92),(R (R Z2459 u46 46) u64 64),Z3756⟩,⟨(R u15 Z734 15),Z1584,(R u37 (R u21 Z2710 21) 37),Z3905⟩,⟨Z954,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2942 121),(R Z4024 u20 20)⟩⟩,⟨⟨Z262,(R Z1205 u20 20),Z2198,Z3540⟩,⟨Z547,Z1393,(R u57 Z2490 57),Z3784⟩,⟨Z788,Z1647,Z2795,Z3932⟩,⟨Z1018,(R u101 Z1932 101),(R u124 Z3099 124),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4075,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1069 85),(R u101 Z1988 101),(R u124 Z3309 124)⟩,⟨(R u65 Z434 65),(R u57 Z1242 57),Z2359,Z3616⟩,⟨Z600,(R u62 Z1518 62),Z2607,Z3840⟩,⟨Z830,(R u42 (R u36 Z1727 36) 42),Z2863,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u85 Z1108 85),Z2045,Z3341⟩,⟨Z486,(R (R Z1312 u28 28) u58 58),(R u63 Z2399 63),Z3708⟩,⟨Z683,(R u63 Z1557 63),Z2674,Z3883⟩,⟨Z922,Z1810,(R u57 Z2928 57),Z4003⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4154,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1156 85),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3488⟩,⟨Z520,(R (R Z1365 u28 28) u59 59),Z2468,Z3761⟩,⟨(R u15 Z749 15),(R (R Z1605 u79 79) u127 127),(R u101 (R u85 Z2742 85) 101),Z3914⟩,⟨Z967,(R u101 Z1891 101),(R u124 (R u121 Z2974 121) 124),(R Z4028 u20 20)⟩⟩,⟨⟨Z288,Z1216,Z2217,Z3563⟩,⟨(R Z559 u79 79),(R u85 Z1481 85),Z2541,Z3791⟩,⟨Z792,(R Z1655 u92 92),Z2806,Z3936⟩,⟨Z1028,(R u101 Z1938 101),(R u124 (R Z3103 u92 92) 124),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),(R u37 Z1959 37),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨(R u15 Z309 15),Z1222,Z2222,Z3570⟩,⟨Z565,(R u85 Z1493 85),(R (R Z2565 u52 52) u58 58),Z3820⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),(R u63 Z2823 63),Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4087,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u101 Z2000 101),Z3319⟩,⟨Z459,(R u121 Z1268 121),Z2383,Z3652⟩,⟨(R Z615 u92 92),Z1529,(R (R Z2618 u52 52) u59 59),Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1762 u100 100) u106 106),Z2887,Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,(R Z2058 u100 100),Z3434⟩,⟨Z499,Z1322,Z2413,Z3716⟩,⟨Z719,(R u63 (R u15 Z1563 15) 63),(R u124 Z2682 124),Z3896⟩,⟨Z927,(R u36 Z1819 36),(R u121 Z2933 121),Z4009⟩⟩,⟨⟨Z175,(R u85 Z1168 85),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3505⟩,⟨(R u15 Z529 15),Z1381,Z2480,Z3773⟩,⟨(R u15 Z781 15),(R (R Z1629 u28 28) u64 64),(R u62 Z2767 62),Z3923⟩,⟨Z980,(R u101 Z1898 101),(R u124 (R u121 Z3029 121) 124),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1970 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z401,Z1226,(R u124 Z2268 124),Z3577⟩,⟨(R (R Z589 u28 28) u44 44),(R u62 Z1507 62),Z2588,Z3828⟩,⟨Z817,(R u101 (R u65 Z1698 65) 101),Z2838,Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u36 Z2022 36),Z3327⟩,⟨Z471,(R u121 Z1280 121),(R u63 Z2388 63),Z3658⟩,⟨(R u15 Z619 15),Z1540,Z2639,Z3876⟩,⟨Z883,(R u36 Z1773 36),Z2907,Z3991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4141,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u57 (R u42 Z2074 42) 57),Z3445⟩,⟨Z512,(R Z1337 u92 92),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3722⟩,⟨Z723,(R u63 (R u15 Z1572 15) 63),(R u124 Z2691 124),Z3901⟩,⟨Z932,(R (R u36 Z1840 36) u44 44),(R u121 Z2938 121),(R Z4019 u20 20)⟩⟩,⟨⟨(R Z189 u100 100),Z1191,(R (R Z2194 u44 44) u59 59),Z3521⟩,⟨Z541,(R Z1390 u92 92),Z2486,Z3778⟩,⟨(R u15 Z785 15),Z1636,Z2776,Z3927⟩,⟨Z985,(R u37 Z1908 37),(R u124 Z3084 124),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R u101 Z1985 101),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z405,Z1232,(R u101 Z2304 101),Z3613⟩,⟨Z593,(R u62 Z1513 62),Z2592,Z3833⟩,⟨Z821,(R u42 (R u36 Z1723 36) 42),(R Z2858 u127 127),Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),(R u36 Z2029 36),Z3333⟩,⟨(R u42 Z477 42),Z1305,(R u63 Z2394 63),Z3670⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1551 u126 126),Z2644,Z3880⟩,⟨(R Z906 u20 20),Z1791,Z2911,Z4000⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1143 21),(R u121 Z2106 121),Z3462⟩,⟨(R u15 Z517 15),Z1341,(R (R Z2460 u44 44) u64 64),Z3758⟩,⟨(R u15 Z743 15),(R (R Z1602 u79 79) u127 127),(R u37 (R u21 Z2716 21) 37),Z3908⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),(R Z4025 u20 20)⟩⟩,⟨⟨(R Z270 u5 5),Z1213,Z2200,Z3545⟩,⟨Z548,Z1447,Z2511,Z3786⟩,⟨Z789,Z1648,Z2798,Z3933⟩,⟨Z1021,(R u101 Z1934 101),(R u124 (R Z3100 u92 92) 124),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4083,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1073 85),(R u101 Z1995 101),Z3310⟩,⟨(R u65 Z441 65),(R u57 Z1245 57),Z2370,Z3618⟩,⟨Z606,(R u62 Z1519 62),Z2613,Z3841⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1728 36),(R (R Z2880 u52 52) u64 64),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),Z2046,Z3372⟩,⟨Z488,(R Z1313 u58 58),(R u15 Z2400 15),Z3710⟩,⟨(R Z694 u46 46),Z1558,(R u124 Z2675 124),Z3884⟩,⟨Z923,Z1811,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4004⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4155,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1157 85),(R (R (R u42 Z2139 42) u44 44) u46 46),Z3491⟩,⟨Z521,(R (R Z1366 u28 28) u59 59),Z2471,Z3762⟩,⟨Z777,Z1606,(R u101 (R u85 Z2745 85) 101),Z3918⟩,⟨Z969,(R u101 Z1892 101),(R u124 (R u121 Z2976 121) 124),(R Z4029 u20 20)⟩⟩,⟨⟨Z291,Z1217,Z2218,Z3564⟩,⟨(R Z560 u79 79),(R u85 Z1482 85),Z2548,Z3792⟩,⟨Z793,(R Z1657 u92 92),(R u63 Z2811 63),Z3941⟩,⟨Z1031,(R u101 Z1939 101),(R u124 (R Z3104 u92 92) 124),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),(R u37 Z1960 37),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨(R (R Z352 u69 69) u79 79),Z1223,(R u124 Z2255 124),Z3572⟩,⟨Z566,Z1496,(R Z2566 u58 58),Z3825⟩,⟨Z814,(R u37 (R u1 Z1677 1) 37),(R u63 Z2824 63),Z3946⟩⟩,⟨⟨⟨Z61,Z4088,Z61,Z61⟩,(R u21 Z1080 21),Z2011,Z3321⟩,⟨(R u42 Z463 42),(R u121 Z1271 121),(R u63 Z2385 63),Z3653⟩,⟨(R Z616 u92 92),Z1532,(R (R Z2619 u52 52) u59 59),Z3873⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,Z2894,Z3987⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4135,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,Z2064,Z3436⟩,⟨Z502,Z1331,(R (R Z2432 u79 79) u127 127),Z3718⟩,⟨Z720,(R u63 Z1566 63),(R u124 Z2684 124),Z3898⟩,⟨Z929,(R u36 Z1822 36),(R u121 Z2934 121),Z4010⟩⟩,⟨⟨Z178,(R u85 Z1170 85),Z2170,Z3506⟩,⟨(R u15 Z530 15),Z1384,Z2483,Z3774⟩,⟨(R u15 Z782 15),(R Z1630 u64 64),(R u62 Z2768 62),Z3924⟩,⟨Z981,(R u101 Z1901 101),(R u121 Z3039 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u37 Z1972 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z402,Z1227,(R (R Z2271 u100 100) u106 106),Z3578⟩,⟨(R (R Z590 u28 28) u44 44),(R u62 Z1510 62),Z2589,Z3829⟩,⟨Z818,(R u101 (R u65 Z1703 65) 101),Z2839,Z3952⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4093,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1086 21),(R u36 Z2023 36),Z3328⟩,⟨(R u42 Z472 42),Z1282,(R u15 Z2389 15),Z3661⟩,⟨(R u15 Z621 15),Z1543,Z2641,Z3877⟩,⟨Z901,(R u36 Z1774 36),Z2908,Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),(R u57 Z2076 57),Z3452⟩,⟨(R u15 Z513 15),(R Z1338 u92 92),(R (R Z2457 u44 44) u46 46),Z3724⟩,⟨(R u15 Z730 15),(R u63 (R u15 Z1573 15) 63),(R Z2696 u100 100),Z3902⟩,⟨Z934,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2940 121),(R Z4020 u20 20)⟩⟩,⟨⟨Z247,Z1197,(R (R Z2195 u44 44) u59 59),Z3524⟩,⟨Z542,(R Z1391 u92 92),Z2487,Z3780⟩,⟨(R u15 Z786 15),Z1641,Z2791,Z3930⟩,⟨Z988,(R u37 Z1911 37),(R u124 Z3090 124),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4073,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R u101 Z1986 101),(R u124 Z3307 124)⟩,⟨(R u1 Z408 1),Z1235,(R u101 Z2311 101),Z3614⟩,⟨Z595,(R u62 Z1515 62),Z2593,Z3835⟩,⟨Z822,(R u36 Z1724 36),Z2859,Z3956⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u36 Z2030 36),Z3337⟩,⟨(R u42 Z478 42),(R (R Z1310 u28 28) u58 58),(R u15 Z2395 15),Z3680⟩,⟨Z671,Z1553,Z2645,Z3881⟩,⟨Z920,Z1808,(R u57 Z2926 57),Z4001⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,(R u21 Z1144 21),(R Z2112 u106 106),Z3463⟩,⟨(R u15 Z518 15),(R (R Z1363 u28 28) u59 59),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3759⟩,⟨(R u15 Z747 15),(R (R Z1603 u79 79) u127 127),(R u37 (R u21 Z2719 21) 37),Z3909⟩,⟨(R Z957 u20 20),(R u101 Z1889 101),(R u121 Z2944 121),(R Z4026 u20 20)⟩⟩,⟨⟨Z284,Z1214,Z2205,Z3546⟩,⟨Z554,(R u21 Z1449 21),(R u121 Z2516 121),Z3787⟩,⟨Z790,(R Z1653 u92 92),(R Z2803 u126 126),Z3934⟩,⟨Z1022,(R u101 Z1936 101),(R u124 (R Z3101 u92 92) 124),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),(R (R Z3314 u126 126) u127 127)⟩,⟨(R u65 Z443 65),(R u57 Z1248 57),(R (R Z2376 u106 106) u126 126),Z3619⟩,⟨Z609,(R u62 Z1520 62),(R (R Z2615 u52 52) u59 59),Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 Z1729 42),(R (R Z2881 u52 52) u64 64),Z3983⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),Z2051,Z3375⟩,⟨Z491,(R (R Z1314 u28 28) u58 58),(R u63 (R u15 Z2401 15) 63),Z3712⟩,⟨(R Z697 u46 46),(R u15 Z1559 15),Z2677,Z3885⟩,⟨Z924,(R Z1813 u100 100),(R u121 Z2930 121),Z4006⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1159 85),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3495⟩,⟨Z522,(R Z1367 u59 59),Z2472,Z3763⟩,⟨(R u15 Z778 15),Z1608,(R u101 (R u85 Z2746 85) 101),Z3920⟩,⟨Z970,(R u101 Z1894 101),(R u121 Z2981 121),(R Z4030 u20 20)⟩⟩,⟨⟨(R Z296 u69 69),Z1219,Z2219,Z3566⟩,⟨(R Z561 u79 79),(R u85 Z1487 85),Z2551,Z3810⟩,⟨Z794,(R Z1658 u92 92),Z2812,Z3942⟩,⟨(R Z1036 u92 92),(R u101 Z1940 101),(R u121 Z3150 121),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4061,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1052 21),(R u37 Z1961 37),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨Z391,Z1224,Z2256,Z3574⟩,⟨(R Z587 u44 44),Z1500,(R (R Z2567 u52 52) u58 58),Z3826⟩,⟨Z815,(R u37 (R u1 Z1678 1) 37),(R u63 Z2826 63),Z3947⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4089,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),(R u36 Z2016 36),Z3322⟩,⟨(R u42 Z466 42),(R u121 Z1274 121),(R u15 Z2386 15),Z3654⟩,⟨(R Z617 u92 92),Z1537,Z2630,Z3874⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),Z2900,Z3988⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4136,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1131 21),(R u57 (R u42 Z2067 42) 57),Z3437⟩,⟨(R Z507 u106 106),(R Z1335 u92 92),(R (R Z2434 u79 79) u127 127),Z3719⟩,⟨Z721,(R u63 (R u15 Z1569 15) 63),Z2686,Z3899⟩,⟨Z930,(R u36 Z1825 36),(R u121 Z2936 121),(R Z4017 u20 20)⟩⟩,⟨⟨Z181,(R u85 Z1171 85),(R (R Z2191 u44 44) u59 59),Z3517⟩,⟨(R u15 Z531 15),(R Z1388 u92 92),Z2484,Z3775⟩,⟨(R u15 Z783 15),(R (R Z1631 u28 28) u64 64),(R u62 Z2770 62),Z3925⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),(R u121 Z3040 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4070,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u37 Z1974 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z403,Z1228,(R u37 Z2287 37),Z3579⟩,⟨(R (R Z591 u28 28) u44 44),Z1511,Z2590,Z3830⟩,⟨Z819,(R u101 (R u65 Z1704 65) 101),Z2851,Z3953⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),Z2025,Z3329⟩,⟨(R u42 Z474 42),Z1288,(R u63 Z2390 63),Z3665⟩,⟨(R u15 Z622 15),(R Z1548 u126 126),Z2642,Z3878⟩,⟨Z903,(R u36 Z1775 36),Z2909,Z3998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1141 21),(R u57 Z2080 57),Z3454⟩,⟨Z515,Z1339,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3735⟩,⟨(R u15 Z731 15),Z1580,Z2700,Z3903⟩,⟨Z936,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2941 121),(R Z4021 u20 20)⟩⟩,⟨⟨Z261,Z1202,(R Z2196 u59 59),Z3525⟩,⟨Z546,(R Z1392 u92 92),Z2488,Z3782⟩,⟨(R u15 Z787 15),Z1642,Z2792,Z3931⟩,⟨Z1016,(R u37 Z1915 37),(R u124 Z3095 124),Z4044⟩⟩⟩,⟨⟨⟨⟨Z35,Z4074,Z35,Z35⟩,(R u85 Z1068 85),(R u101 Z1987 101),(R u124 Z3308 124)⟩,⟨(R u1 Z415 1),(R u57 Z1239 57),Z2325,Z3615⟩,⟨Z598,(R u62 Z1516 62),Z2594,Z3837⟩,⟨Z823,(R u42 (R u36 Z1726 36) 42),Z2862,Z3957⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),Z2031,Z3339⟩,⟨(R u42 Z479 42),(R (R Z1311 u28 28) u58 58),(R u63 (R u15 Z2398 15) 63),Z3707⟩,⟨Z677,Z1554,Z2646,Z3882⟩,⟨Z921,Z1809,(R u57 Z2927 57),Z4002⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4150,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1154,(R u42 Z2126 42),Z3467⟩,⟨(R u15 Z519 15),(R (R Z1364 u28 28) u59 59),Z2466,Z3760⟩,⟨(R u15 Z748 15),(R (R Z1604 u79 79) u127 127),(R u101 (R u85 Z2736 85) 101),Z3913⟩,⟨(R Z959 u20 20),(R u101 Z1890 101),(R u121 Z2945 121),(R Z4027 u20 20)⟩⟩,⟨⟨Z287,Z1215,Z2211,Z3550⟩,⟨Z558,(R u85 Z1475 85),Z2537,Z3789⟩,⟨Z791,(R Z1654 u92 92),(R Z2804 u126 126),Z3935⟩,⟨Z1025,(R u101 Z1937 101),(R u124 (R Z3102 u92 92) 124),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4085,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1076,(R u101 Z1997 101),Z3317⟩,⟨(R u65 Z447 65),(R u57 Z1251 57),(R (R Z2380 u106 106) u126 126),Z3620⟩,⟨(R Z612 u92 92),Z1521,(R (R Z2616 u52 52) u59 59),Z3861⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,(R (R Z2884 u52 52) u64 64),Z3984⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4129,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),Z2052,Z3432⟩,⟨Z496,Z1319,(R u63 (R u15 Z2402 15) 63),Z3713⟩,⟨Z698,(R u63 Z1560 63),(R u124 Z2678 124),Z3886⟩,⟨Z925,(R Z1814 u100 100),(R u121 Z2931 121),Z4007⟩⟩,⟨⟨Z172,(R u85 Z1166 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3500⟩,⟨(R u15 Z525 15),Z1378,Z2473,Z3764⟩,⟨(R u15 Z779 15),Z1609,Z2753,Z3921⟩,⟨Z971,(R u101 Z1895 101),(R u124 (R u121 Z3027 121) 124),Z4034⟩⟩,⟨⟨(R u15 Z305 15),Z1220,Z2220,Z3568⟩,⟨(R Z563 u79 79),(R u85 Z1488 85),(R (R Z2562 u52 52) u58 58),Z3816⟩,⟨Z795,Z1659,(R u63 Z2814 63),(R Z3943 u20 20)⟩,⟨(R Z1037 u92 92),(R u101 Z1941 101),(R (R Z3155 u126 126) u127 127),Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
