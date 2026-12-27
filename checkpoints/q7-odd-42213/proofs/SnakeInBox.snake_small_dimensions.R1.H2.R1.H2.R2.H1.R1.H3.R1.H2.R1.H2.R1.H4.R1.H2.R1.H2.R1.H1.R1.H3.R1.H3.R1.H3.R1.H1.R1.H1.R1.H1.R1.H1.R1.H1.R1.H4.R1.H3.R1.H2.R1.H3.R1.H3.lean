import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s2720329 : Store4 := (node (node (node (node (node (lf 57349) (lf 8486322024707295297670) (lf 1925339) (lf 3293443)) (node (lf 684626317392527492) (lf 1450033) (lf 14564384921) (lf 11275468816)) (node (lf 1237015) (lf 104465886920854) (lf 1071984270166999206) (lf 1925283)) (node (lf 6375858209) (lf 35738221944865) (lf 132507192074449) (lf 15772336214))) (node (node (lf 1089541) (lf 876591) (lf 14027448519) (lf 3162407)) (node (lf 113809185431687) (lf 132503030833321) (lf 17114587343) (lf 11275534360)) (node (lf 100615582834835) (lf 35738222026805) (lf 1007723) (lf 17047027838)) (node (lf 12953329821) (lf 581699) (lf 67076786634802) (lf 139654083887216))) (node (node (lf 7231862348606289805445) (lf 7315267629) (lf 132505178579089) (lf 3350935)) (node (lf 5570207763) (lf 92484965266054652776169490) (lf 6913040483) (lf 12080873524)) (node (lf 17593863929864) (lf 864795044787617948) (lf 1067481769849749676) (lf 125356540198966)) (node (lf 55528894275589) (lf 5839118407) (lf 8523833403) (lf 55528894275589))) (node (node (lf 13356032135) (lf 3288719399) (lf 51682885648406) (lf 3228003)) (node (lf 1677893651) (lf 846776247694688404) (lf 9003056068993060733092) (lf 12214255651)) (node (lf 119857237680274) (lf 69823216672815) (lf 140203907735759) (lf 14362894422)) (node (lf 1368103) (lf 5436399625) (lf 140203773386943) (lf 1368103)))) (node (node (node (lf 548883) (lf 97318121808009) (lf 14027432077) (lf 3211529)) (node (lf 86321394720901) (lf 62126769446957) (lf 16846119067) (lf 9664225296)) (node (lf 3691192343) (lf 8254890043) (lf 132506789404901) (lf 17046986878)) (node (lf 423372451980984334) (lf 35738154827808) (lf 9445818464107210014928) (lf 15301697636))) (node (node (lf 1409392645) (lf 1417379) (lf 16040714439) (lf 3326247)) (node (lf 44533509398537) (lf 132504104607913) (lf 14967054497) (lf 10201096216)) (node (lf 118209782161559) (lf 4362575925) (lf 2056427) (lf 13087703092)) (node (lf 12953329809) (lf 1630403) (lf 2007219) (lf 12953329809))) (node (node (lf 4764803079) (lf 11879686309) (lf 712787) (lf 3162443)) (node (lf 10134659219) (lf 12550856883) (lf 59930162520101) (lf 1597596)) (node (lf 119307280507017) (lf 4362592315) (lf 62129856897071) (lf 131953610063926)) (node (lf 95119098552453) (lf 5839052807) (lf 1144052309766652090) (lf 95119098552453))) (node (node (lf 1677795335) (lf 7449468967) (lf 119311441748119) (lf 3309933)) (node (lf 3556974613) (lf 9002857884217955877012) (lf 61029808365639) (lf 548899)) (node (lf 86322065875085) (lf 140200686117051) (lf 131407143362735) (lf 15436636262)) (node (lf 10847144907794593103878) (lf 5369282568) (lf 1153061708313116862) (lf 10847144907794593103878)))) (node (node (node (lf 1335429) (lf 792726454291169416) (lf 1062963875027648652) (lf 3227925)) (node (lf 95118293049477) (lf 106114751783081) (lf 6376054863) (lf 126453501706256)) (node (lf 47832447000599) (lf 12685107355) (lf 131957033582820) (lf 1376323)) (node (lf 4362346521) (lf 869299194305052832) (lf 9445818464106941382832) (lf 15435915366))) (node (node (lf 10000343173) (lf 1532079) (lf 7583965263) (lf 3309867)) (node (lf 7674566190327676371080) (lf 8855234388183685070992) (lf 17248755873) (lf 126454038577176)) (node (lf 963853893275631750) (lf 106115557187765) (lf 7584194605) (lf 12080472116)) (node (lf 417827) (lf 827461) (lf 1859795) (lf 417827))) (node (node (lf 9597689991) (lf 12684992677) (lf 14430134419) (lf 3342667)) (node (lf 10403111059) (lf 29140480991253) (lf 59380406698020) (lf 1278059)) (node (lf 972861642219094152) (lf 69823350956087) (lf 69826438291535) (lf 117660629778496)) (node (lf 125905424130181) (lf 98531217821735768159698950) (lf 8188166204) (lf 125905424130181))) (node (node (lf 9739988966106397196292) (lf 11879702671) (lf 122609976631495) (lf 3309935)) (node (lf 99516071190675) (lf 34088551858214) (lf 56631426072614) (lf 14362001443)) (node (lf 846764701413228684) (lf 140200551866551) (lf 1974385) (lf 1925315)) (node (lf 100616656707719) (lf 1695949) (lf 17249067201) (lf 100616656707719)))) (node (node (node (lf 1597575) (lf 1044931881915957384) (lf 7449747535) (lf 3195173)) (node (lf 918828891648401540) (lf 132504104607919) (lf 14967070935) (lf 139647641436176)) (node (lf 3691175943) (lf 12550824091) (lf 1925227) (lf 15436415078)) (node (lf 106113677893785) (lf 1153027620231053472) (lf 1007667) (lf 16107044971))) (node (node (lf 13221601413) (lf 1053944579064430754) (lf 16174948559) (lf 3244337)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 140752388227232) (lf 139648178307096)) (node (lf 18143619768329) (lf 106115557138589) (lf 132507057823917) (lf 105565330604086)) (node (lf 1466531) (lf 125907840311429) (lf 16443547829) (lf 1466531))) (node (node (lf 11208351879) (lf 15906349229) (lf 565269) (lf 3211615)) (node (lf 14161240211) (lf 29140413874196) (lf 130307497681061) (lf 1376291)) (node (lf 155035032051730) (lf 4228341815) (lf 110621361574202983892762670) (lf 15772155968)) (node (lf 125906229436549) (lf 963883583311200390) (lf 69827176415294) (lf 125906229436549))) (node (node (lf 84122371432581) (lf 16040452263) (lf 999917878962176150) (lf 3219847)) (node (lf 99516071190661) (lf 105015642742935) (lf 131407277777063) (lf 15435874339)) (node (lf 4228128795) (lf 1144019321196298414) (lf 62129789829200) (lf 17047249022)) (node (lf 127005875298439) (lf 1695939) (lf 3187075) (lf 127005875298439))))) (node (node (node (node (lf 548869) (lf 97318121824421) (lf 1053962173398220994) (lf 3326211)) (node (lf 756688309476966532) (lf 35737416622097) (lf 14564376728) (lf 98965710602256)) (node (lf 1677910035) (lf 855784546461073558) (lf 1044962122311188646) (lf 16107044899)) (node (lf 6375563287) (lf 35738289143856) (lf 141303419363537) (lf 131955757547606))) (node (node (lf 1409359877) (lf 876603) (lf 14966989007) (lf 3211559)) (node (lf 113261375774854) (lf 106114751766673) (lf 140202699612375) (lf 98966247473176)) (node (lf 118207768879251) (lf 4362575931) (lf 1941739) (lf 100067638165556)) (node (lf 106113677861009) (lf 680003) (lf 2056437) (lf 106113677861009))) (node (node (lf 1105927) (lf 4094009381) (lf 16174948497) (lf 3211591)) (node (lf 1812127763) (lf 12282405043) (lf 106993846205060452603936802) (lf 12215091254)) (node (lf 88520954929301) (lf 851282596235411612) (lf 1957999) (lf 126456051843126)) (node (lf 10773132750418740527108) (lf 6912860231) (lf 17114816731) (lf 10773132750418740527108))) (node (node (lf 1122313) (lf 4228259887) (lf 47834259308566) (lf 3309923)) (node (lf 3556941843) (lf 1098981675319574692) (lf 9003074083391570215076) (lf 12215148598)) (node (lf 119859250954395) (lf 8523341879) (lf 140203907735727) (lf 15301640259)) (node (lf 56628540203047) (lf 5436383241) (lf 1153061709118554334) (lf 56628540203047)))) (node (node (node (lf 9518817198302440767492) (lf 128104984289445) (lf 15906480325) (lf 3178765)) (node (lf 95117487743109) (lf 62126769446929) (lf 1126021967331868826) (lf 13087408144)) (node (lf 5838675991) (lf 8254906427) (lf 128108608659625) (lf 12080971828)) (node (lf 423372451980951566) (lf 106115691421873) (lf 9445818464107210014896) (lf 15772450916))) (node (node (lf 2483200005) (lf 1532077) (lf 13893165199) (lf 3162411)) (node (lf 2951695242168969035784) (lf 132503030800529) (lf 17248805073) (lf 13087473688)) (node (lf 118209782145171) (lf 4362575917) (lf 1941613) (lf 117659824472116)) (node (lf 1335331) (lf 1728707) (lf 2056419) (lf 1335331))) (node (node (lf 2617434119) (lf 12685025453) (lf 679955) (lf 3195211)) (node (lf 10403094675) (lf 12282388627) (lf 55531981545509) (lf 14362574934)) (node (lf 720660063086346376) (lf 69823350956091) (lf 69826572574799) (lf 139650191573046)) (node (lf 125905692598437) (lf 6912794631) (lf 1007725) (lf 125905692598437))) (node (node (lf 13745036271621) (lf 7449600047) (lf 122610110881991) (lf 3342701)) (node (lf 3556941829) (lf 1098981675319459988) (lf 61029808136231) (lf 1597475)) (node (lf 103914386137229) (lf 106115691372719) (lf 140203773255855) (lf 876611)) (node (lf 100617059377319) (lf 5369266184) (lf 1148555359906676926) (lf 100617059377319)))) (node (node (node (lf 1597573) (lf 1044931881915957412) (lf 1695823) (lf 3293461)) (node (lf 112710479093893) (lf 97318524493969) (lf 8523604055) (lf 9664552976)) (node (lf 3691175955) (lf 16845873339) (lf 128108541542568) (lf 1597608)) (node (lf 4362346513) (lf 1153027620231151792) (lf 9445818463007429755056) (lf 15772467302))) (node (node (lf 11074084997) (lf 1925295) (lf 5436465169) (lf 3326251)) (node (lf 7674638247921714299016) (lf 8855301943827497320592) (lf 140752388292816) (lf 10201423896)) (node (lf 963870385950048390) (lf 106115557187741) (lf 7315693613) (lf 15772057652)) (node (lf 811043) (lf 565253) (lf 1859763) (lf 811043))) (node (node (lf 10134560903) (lf 11611185293) (lf 14698569875) (lf 3178833)) (node (lf 12013723795) (lf 33538661720085) (lf 55531914428452) (lf 1925276)) (node (lf 972865490711134344) (lf 4362592303) (lf 69826438291503) (lf 125357211287616)) (node (lf 99517413499013) (lf 127008023109831) (lf 2089087) (lf 99517413499013))) (node (node (lf 84122371432583) (lf 16040468655) (lf 118211661586583) (lf 3342703)) (node (lf 99516339626131) (lf 34088551858198) (lf 60480052314150) (lf 14362632278)) (node (lf 846763051944411276) (lf 140200551833775) (lf 62129856946257) (lf 16107044931)) (node (lf 127005875314855) (lf 1679555) (lf 17248952513) (lf 127005875314855)))) (node (node (node (lf 1335443) (lf 1044931881915941000) (lf 6375989319) (lf 3227941)) (node (lf 5301739535) (lf 132503030849681) (lf 17114587355) (lf 10470227992)) (node (lf 5838659591) (lf 16845856923) (lf 893035) (lf 1376363)) (node (lf 10805813401) (lf 1153027620096835744) (lf 811091) (lf 16108052592))) (node (node (lf 11074183301) (lf 1417261) (lf 14027448465) (lf 3227955)) (node (lf 1204243) (lf 3557187603) (lf 1153043564894748832) (lf 1277987)) (node (lf 17593863946260) (lf 106115557073053) (lf 132507057627309) (lf 12214362166)) (node (lf 1859747) (lf 112163408068740) (lf 2056315) (lf 1859747))) (node (node (lf 13355835527) (lf 15906218125) (lf 5503483924) (lf 3318163)) (node (lf 7748434236364146507923) (lf 32988905898004) (lf 9003074085041039229124) (lf 1376419)) (node (lf 102814874558611) (lf 69823216705591) (lf 140203907735783) (lf 131954281152576)) (node (lf 6641602578041397330052) (lf 1035941177349128326) (lf 69826371108926) (lf 6641602578041397330052))) (node (node (lf 92918464454789) (lf 12819226767) (lf 972895731106496662) (lf 83572547584016)) (node (lf 99516339626117) (lf 104465887019174) (lf 128108608413863) (lf 15436374118)) (node (lf 6375612443) (lf 1581121) (lf 62129789829168) (lf 125358687682646)) (node (lf 6715398561535624495238) (lf 1794255) (lf 3195139) (lf 6715398561535624495238))))) (node (node (node (node (lf 155655) (lf 97318121824393) (lf 14027432133) (lf 3350935)) (node (lf 1155085) (lf 62126769446959) (lf 14967070875) (lf 100065222246416)) (node (lf 30238247673875) (lf 4228358203) (lf 1071984270166769830) (lf 16107462768)) (node (lf 6375858199) (lf 35738289143840) (lf 141303419314385) (lf 139652339056726))) (node (node (lf 2483101701) (lf 10994736881380318609442) (lf 16040730831) (lf 3227943)) (node (lf 26939175854089) (lf 132504104607917) (lf 140202699579599) (lf 100065759117336)) (node (lf 100615582834823) (lf 4094124085) (lf 1958123) (lf 105565196386356)) (node (lf 10805780625) (lf 811075) (lf 2007267) (lf 10805780625))) (node (node (lf 1543577607) (lf 7315234853) (lf 1080978823360118928) (lf 3227975)) (node (lf 3422740499) (lf 12550840499) (lf 15504023779) (lf 12886179904)) (node (lf 119307280507029) (lf 1564735) (lf 69826572574823) (lf 12214689846)) (node (lf 10773348923200854310916) (lf 5302181895) (lf 17114816699) (lf 10773348923200854310916))) (node (node (lf 13745036271623) (lf 7449485359) (lf 51682885550102) (lf 3178861)) (node (lf 29138736029701) (lf 1098981675319574676) (lf 9003074085041038983332) (lf 12885426211)) (node (lf 981886983818403986) (lf 8523341871) (lf 140203773452495) (lf 15302418532)) (node (lf 56628540137479) (lf 5369282628) (lf 1153061709118554302) (lf 56628540137479)))) (node (node (node (lf 1106053) (lf 128104447385737) (lf 13758931085) (lf 3211535)) (node (lf 95118293082253) (lf 11215908654132681342992) (lf 1826911) (lf 117657408552976)) (node (lf 30238247673863) (lf 4501284810151336230938) (lf 132506789404841) (lf 12215189558)) (node (lf 1318945) (lf 106115691323553) (lf 8892402629997261095088) (lf 131956697071716))) (node (node (lf 4630683653) (lf 1925293) (lf 16040714383) (lf 3195179)) (node (lf 114910844559501) (lf 132504104607889) (lf 17248755921) (lf 117657945423896)) (node (lf 118209782145159) (lf 4094074925) (lf 7584194661) (lf 125356405981236)) (node (lf 303139) (lf 1859779) (lf 2056403) (lf 303139))) (node (node (lf 4764917767) (lf 11879686285) (lf 5839151123) (lf 3244363)) (node (lf 12013707411) (lf 12550824083) (lf 59930162274341) (lf 15302099044)) (node (lf 7969714099905612644488) (lf 35738356211759) (lf 69826572574767) (lf 12885450816)) (node (lf 99517145063557) (lf 56630151012359) (lf 1007677) (lf 99517145063557))) (node (node (lf 1677795333) (lf 11879702695) (lf 122610110881943) (lf 3211631)) (node (lf 10182836929063844724740) (lf 1499191) (lf 60480052543558) (lf 1335363)) (node (lf 720662262378037388) (lf 140200686117047) (lf 8855513644349823500462) (lf 1925187)) (node (lf 96218610196615) (lf 647235) (lf 17249067249) (lf 96218610196615)))) (node (node (node (lf 1204359) (lf 8560081976655523119240) (lf 5436465223) (lf 3293467)) (node (lf 112711552835717) (lf 132503030849705) (lf 8523604047) (lf 15771762704)) (node (lf 5838659603) (lf 12819325083) (lf 131957033582760) (lf 14362673238)) (node (lf 35736342700049) (lf 1153027620231151776) (lf 1007715) (lf 131956831289446))) (node (node (lf 13221568645) (lf 1532067) (lf 7583965201) (lf 3178801)) (node (lf 7674638256168252850316) (lf 1466419) (lf 122060287901856) (lf 15771828248)) (node (lf 1253401) (lf 103916399665309) (lf 13429734148749317144620) (lf 131953475846196)) (node (lf 1351843) (lf 6778560517) (lf 1728691) (lf 1351843))) (node (node (lf 11208302727) (lf 15906218149) (lf 680005) (lf 3211601)) (node (lf 14161207443) (lf 32988906012708) (lf 486444291670442020) (lf 16107405424)) (node (lf 972865490711117960) (lf 69823350956079) (lf 110620845065368920025317422) (lf 126456722931776)) (node (lf 125906229502117) (lf 118211393151111) (lf 69827176546398) (lf 125906229502117))) (node (node (lf 92918464454791) (lf 12819226791) (lf 122609976533143) (lf 3252619)) (node (lf 86321931657349) (lf 30239925518358) (lf 495452590436827174) (lf 15301640227)) (node (lf 846764701413179532) (lf 864796144299327662) (lf 62129856946225) (lf 16107724912)) (node (lf 127004935774343) (lf 1794253) (lf 141304291786944) (lf 127004935774343)))) (node (node (node (lf 1597587) (lf 483373) (lf 7449731143) (lf 3309861)) (node (lf 9961593105863934074886) (lf 106114751766697) (lf 14967038159) (lf 10200834072)) (node (lf 5838921751) (lf 9224227824150620029082) (lf 909419) (lf 1925288)) (node (lf 106113677893777) (lf 1597507) (lf 811059) (lf 17046683755))) (node (node (lf 13221666949) (lf 3288703013) (lf 16174948557) (lf 3309875)) (node (lf 1543675923) (lf 3959873587) (lf 140751985574048) (lf 1335452)) (node (lf 13745371906056) (lf 103915996946589) (lf 130307497500845) (lf 13087719478)) (node (lf 1351717) (lf 125357547602052) (lf 1040507) (lf 1351717))) (node (node (lf 11208417415) (lf 8707709976289488437388) (lf 1761367) (lf 3342687)) (node (lf 1220629) (lf 103915996881045) (lf 9003074085041039229092) (lf 12080021539)) (node (lf 120407060603027) (lf 8523341883) (lf 132507192058063) (lf 139650862661696)) (node (lf 8412490009117514285188) (lf 5436399685) (lf 141304358887615) (lf 8412490009117514285188))) (node (node (lf 92919001325701) (lf 16040583343) (lf 999917878962077846) (lf 10470162448)) (node (lf 702645114753925252) (lf 104465887019158) (lf 131407143297191) (lf 1925155)) (node (lf 4228128791) (lf 35738356260913) (lf 62129789599792) (lf 126458199326806)) (node (lf 8486322024707362447522) (lf 1925327) (lf 3227907) (lf 8486322024707362447522))))) (node (node (node (node (lf 548871) (lf 128104984289447) (lf 15906513101) (lf 3178761)) (node (lf 147337511018500) (lf 35737416605713) (lf 14698569883) (lf 105562780467216)) (node (lf 1677910023) (lf 4094124083) (lf 1071983720075411622) (lf 17046683683)) (node (lf 279240770828025870) (lf 35738289045536) (lf 141303419314353) (lf 126459138850916))) (node (node (lf 4630585349) (lf 1433773) (lf 14966972615) (lf 3309863)) (node (lf 44532435656713) (lf 106114751733905) (lf 17248805081) (lf 105563317338136)) (node (lf 118207768879239) (lf 35738221977645) (lf 1925347) (lf 12080144436)) (node (lf 12953329817) (lf 1614019) (lf 2007251) (lf 12953329817))) (node (node (lf 2617319431) (lf 7315365933) (lf 1728595) (lf 3342663)) (node (lf 5570224147) (lf 12148170899) (lf 1876069) (lf 1278019)) (node (lf 88520954929289) (lf 35738356244535) (lf 62129856897103) (lf 15772074038)) (node (lf 99517413531813) (lf 6912925767) (lf 16846119099) (lf 99517413531813))) (node (node (lf 1140924423) (lf 4228243495) (lf 119311441748167) (lf 3244397)) (node (lf 1677893637) (lf 1098977826827436180) (lf 1892455) (lf 12886237248)) (node (lf 119859250946194) (lf 106115691405495) (lf 140203773452463) (lf 15435874371)) (node (lf 10846928735012479320070) (lf 4698177544) (lf 1153061709118423230) (lf 10846928735012479320070)))) (node (node (node (lf 1204357) (lf 128104984289417) (lf 15906480269) (lf 3178773)) (node (lf 112710479126669) (lf 11216124826914795126800) (lf 69825364418639) (lf 125353990062096)) (node (lf 47830433718279) (lf 12819341499) (lf 132506789388457) (lf 12886278208)) (node (lf 2214797329) (lf 141300197744817) (lf 9445818464107209818288) (lf 139653278580836))) (node (node (lf 4630814725) (lf 1433763) (lf 1712209) (lf 3244331)) (node (lf 6493974569610265067656) (lf 8855301943827497320616) (lf 14564335777) (lf 125354526933016)) (node (lf 819738705199775878) (lf 11658630518499585720364) (lf 62129722662957) (lf 126455917625396)) (node (lf 319523) (lf 1613893) (lf 2056371) (lf 319523))) (node (node (lf 4765048839) (lf 15906250925) (lf 14698602707) (lf 3293515)) (node (lf 14161191059) (lf 1482805) (lf 59380406698052) (lf 15436316774)) (node (lf 972865490711134356) (lf 4362592311) (lf 62129856700463) (lf 13087801408)) (node (lf 125906229469349) (lf 56630687883271) (lf 892989) (lf 125906229469349))) (node (node (lf 1677860873) (lf 12819243183) (lf 119311441649815) (lf 3244399)) (node (lf 86321931657363) (lf 34638307680295) (lf 60480052543526) (lf 1597603)) (node (lf 846764701413228692) (lf 140200686117039) (lf 9372026984762365821102) (lf 1597547)) (node (lf 127005338443943) (lf 181426532761666) (lf 141304358904001) (lf 127005338443943)))) (node (node (node (lf 1335431) (lf 1044928033423917192) (lf 6376005711) (lf 3178789)) (node (lf 112711552966797) (lf 106114751783057) (lf 1576329145188270158) (lf 131951059927056)) (node (lf 47832446984211) (lf 16845889723) (lf 131957033566376) (lf 15302197348)) (node (lf 88521223381137) (lf 9445602264933595480224) (lf 1007699) (lf 139653412798566))) (node (node (lf 11074117765) (lf 1925307) (lf 1513271052884099088) (lf 3211569)) (node (lf 7674638256168252850312) (lf 3691421747) (lf 140752388292768) (lf 131951596797976)) (node (lf 18143619768341) (lf 106115557138605) (lf 132507057823949) (lf 139650057355316)) (node (lf 1368227) (lf 6778560517) (lf 1126034062429536434) (lf 1368227))) (node (node (lf 13355786375) (lf 12684992653) (lf 679957) (lf 3293521)) (node (lf 12013756563) (lf 32988906012692) (lf 59380406452260) (lf 17046929534)) (node (lf 1269787) (lf 8523358271) (lf 110621361578709332567638062) (lf 12885778496)) (node (lf 125905692565637) (lf 127008023044231) (lf 69827176546366) (lf 125905692565637))) (node (node (lf 92919001325703) (lf 11745419407) (lf 999917878962176198) (lf 3187075)) (node (lf 99516339658901) (lf 34088551759894) (lf 131407277777095) (lf 15302156388)) (node (lf 2214813719) (lf 1144019871287689390) (lf 62129722499121) (lf 17046683715)) (node (lf 127005875364007) (lf 1925325) (lf 3162371) (lf 127005875364007)))) (node (node (node (lf 873787397950718084) (lf 483375) (lf 7449862223) (lf 3326245)) (node (lf 96216999387271) (lf 97318390276241) (lf 17114587351) (lf 10939990040)) (node (lf 47832446984199) (lf 1548349) (lf 876643) (lf 16107503728)) (node (lf 10805813393) (lf 565315) (lf 679987) (lf 17047576702))) (node (node (lf 13221798021) (lf 4094042157) (lf 14027432081) (lf 3178813)) (node (lf 3422724115) (lf 3691405331) (lf 1859683) (lf 1376412)) (node (lf 17593863946248) (lf 864795044787683500) (lf 1080994218401956012) (lf 117659958689846)) (node (lf 55528894341157) (lf 1630279) (lf 1007675) (lf 55528894341157))) (node (node (lf 13355901063) (lf 1433647) (lf 51682885648454) (lf 3162467)) (node (lf 29138736029715) (lf 134702322458773) (lf 8707908163813707907236) (lf 12080930868)) (node (lf 120409073885339) (lf 4228309039) (lf 132507192058031) (lf 14362001475)) (node (lf 8412526040113556504708) (lf 4765294601) (lf 140204578824383) (lf 8412526040113556504708))) (node (node (lf 92919001391241) (lf 16040452239) (lf 999917328870719638) (lf 10939924496)) (node (lf 810731505810817156) (lf 100617260679318) (lf 1071984270166999238) (lf 1335403)) (node (lf 6375612439) (lf 35738356260897) (lf 62129655382064) (lf 14362173526)) (node (lf 8486285992611741450374) (lf 1794243) (lf 3252619) (lf 8486285992611741450374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117a3d1c34f0709 0x16a417547a5878e 0x74c19e82e185c2 0xb0c17e41d381f6) (w 0x3ec0e682e085d7 0x1ea62de85d88f4f 0x112423047ab86c6 0xda41b782388f5b)) (q (w 0xdbe2cb85d886d3 0xb5a3d7c40d0131 0x1ece15b87b181d2 0x11da3dac33905c9) (w 0x167417a47b7894a 0x3a409d47b989e2 0x137c2d284e48f77 0x17e430b81c489bf))) (q (q (w 0x1402272c00b0bee 0x44409d47bd8b66 0x1f062a285d68f7f 0x59a3e1c5ad0bc5) (w 0x1f160b681750622 0x17643e3c59905e5 0x1f2e15b82f28f93 0x47423147cd823a)) (q (w 0x124c23047cf8892 0x13b23e8c449023a 0x19e432547d38982 0x1f5e2f884b68fab) (w 0x17523ecc1f30a05 0x165c2ea47db8b7a 0x1f7e224845a8fbb 0x8e23f0c5bd0bad)))) (q (q (q (w 0x6d40e381cf0f16 0x1f961a885d88fc7 0xa7411c47e78b7a 0x1fae15b82d88fd3) (w 0xe1a3f6c2a90735 0x196c32747ef868a 0x1fc611283ef0c62 0xb823f9c1f105fd)) (q (w 0x181431947f5838e 0x16742694633844a 0x1fe62a285da8fef 0x8e23fdc2c305c9) (w 0x7cc28247fd8492 0x20060f583008fff 0x1c92401c3710471 0x69c3a84805834e))) (q (q (w 0x6d40db8216900f 0x202e2da82fe9013 0x892406c59f08b5 0x15142be46318c62) (w 0x114c0ae848a901f 0x2046154839888a7 0x6dc0dc82ff0dc5 0x494090801e9027)) (q (w 0xbc240ac7790e96 0x3d40aa481786a2 0xfbc3ea866c9033 0x17f240dc5550fab) (w 0x2c317881d8cea 0x138412a853e903f 0x95410d482189b6 0x193212ac53f049e))))) (q (q (q (q (w 0x20761f7800b103a 0x1342411c2b705a9 0xd441c348258b2a 0x20a62ce82f0904f) (w 0x28a415c2b705e1 0x1814301482d84ee 0x18162cd84ce8c07 0x171c417c2c90b6d)) (q (w 0xb2411c45c7889e 0x20ce1a8882a9063 0xbc241ac59b08b5 0xe5241bc2b706c6) (w 0xec43a9483986ce 0xf661d483d89077 0x20f63a0852d0e91 0x162c210853b0805))) (q (q (w 0x162241fc3a90b22 0x1504420c591049e 0x171411c48438b12 0x211e29885d0908b) (w 0x4fa424c5750ba1 0x17f4005484b8202 0x101c2a045fd8bfe 0x1cb22ffc58b0b22)) (q (w 0x14ac2c6484d8762 0x21461d88740909f 0x6dc0fb883105f9 0x215616182e290a7) (w 0x1faa42bc1ef0471 0xa9c05c485981d2 0x207e40f822490b7 0x89242ec1d510a9)))) (q (q (q (w 0x1654267462f8c5e 0x21860c6814090bf 0x8e2326c64d07dd 0xcd411c48638662) (w 0x1d643628865867a 0x21a61d883e490cf 0x1372435c1090275 0xcc041486d8a7a)) (q (w 0x21c612882e490df 0x1eea439c0e905b1 0x3a436047bb8212 0x21de2cc87e490eb) (w 0x116a43cc06f0d01 0x42417b487b875e 0x21fe2cc85d890fb 0x17de2fc85f70015))) (q (q (w 0x21f22fcc0dd05c9 0xc7c1c8487d86c6 0x1792441c2811103 0xd14175488586da) (w 0x21162948844910f 0x22260d681b110e5 0x1c3a445c10905e9 0xd3c17b488d83e6)) (q (w 0x22461a282f6911f 0x11e2449c2b705e9 0x2d244ac101091a 0x14b438b4897811a) (w 0x223644687389133 0x52a44dc59905ad 0xd3c415489d8202 0x228603183e8913f)))))) (q (q (q (q (q (w 0xc6618d83190b6d 0x228e298832d0ba1 0xcfa452c277015d 0xdc42f548a78622) (w 0x6dc11885c503f6 0x218e19b88629153 0x1eca455c2510681 0x102c26e48ad8652)) (q (w 0x108425a48af89c2 0x124c1ab85d89163 0x1644203858a9167 0x6c00b8130916b) (w 0xe5414b8862916f 0xa8c1b448b98732 0x138a45dc3950736 0x15142ea48bd8b66))) (q (q (w 0x89c1158376917f 0x230e26285029183 0xac2462c5670471 0xe641ca82730496) (w 0xe640d08342918f 0x113c24c84769193 0x4ac228847a9197 0xe6c12482e0919b)) (q (w 0x23460d08174919f 0xdb4469c49f0bcd 0x11fc254847a91ab 0xccc19d823891af) (w 0xe6c126817491b3 0x10d4341424d8342 0x237641d845a91b7 0xbfa46fc1a10735)))) (q (q (q (w 0xb82470c05f00c2 0x10a42b748e3837a 0x15442a987f091cb 0x23a6262850091cf) (w 0x54a475c27503fd 0x238447548ed80aa 0x4a423d82ff05fa 0xe6c1b588d891d7)) (q (w 0x236441c48ef8732 0x23bc15282990472 0x23ce094881291e3 0x127425d48eb91d6) (w 0x10f425e48f58872 0x23e624c84b691ef 0x12f247dc52d0ba1 0x14b426b48fd885e))) (q (q (w 0xbfa480c3b111ff 0x53a481c47b09f6 0x22aa482c1530062 0x22ae17382e5061e) (w 0x8e2483c26d0731 0xe6c1b3836b054a 0xd9c11c4909872a 0x24361b682fa9217)) (q (w 0x243e018803305c1 0x2352471c0dd11c5 0x1740fd48d58be2 0x54a488c27505f2) (w 0xf1c23149138902 0x1ff613787fc922b 0x138248bc0570a05 0xde41c84919806a))))) (q (q (q (q (w 0x247624987ac9237 0x247e2d285b305c5 0xb9a490c43507d5 0x17922d2c5a50b66) (w 0x248e1b4839904e6 0x11f2301c6030015 0x14242814925893e 0x93c2714927898a)) (q (w 0xc7c1a283949253 0x24b614c88629257 0x241e1b5890705f5 0x404094891d0f01) (w 0x24c60fc82fe925f 0xe6c1cc836b10c5 0x24d618783769267 0xb9a401c3731005))) (q (q (w 0xbea49bc5b903b2 0x9d417f493984f2 0x203a49dc2c305d6 0x1304277493d886a) (w 0xbac49d8934927f 0x21c643882e69283 0x4ca4a1c49f08f1 0x15ea4a2c00f001a)) (q (w 0xf1c3aa49478a8a 0x252e13683009293 0xbaa4a6c4350afd 0x110c05c494f9006) (w 0x254e26084f092a3 0x25041724955878e 0xdb417549418586 0x256642285e492af)))) (q (q (q (w 0x256e00a800d01f9 0x12da479c2ed11e5 0x8c41a1495d891a 0x16bc2f24343844e) (w 0x258626284fe92bf 0x252e1b5894b0731 0x22ca4b1c24f09b9 0xd5c1c348b38b7a)) (q (w 0x179c2b1884492cb 0x1da420149678bd2 0x14a42d585c30a0e 0xd142f349698bc6) (w 0x25ae2cc85bb05e6 0x2426499892d1211 0x24b616182c70265 0x772499c4930f51))) (q (q (w 0x1eba4b6c03704a6 0x16441647af8072 0x20b60db891080b3 0x7f2488c1b512d9) (w 0x14a42e441fd836e 0x15b6292856c8b93 0xeea1edc3a907b5 0xe9c1de43bb874e)) (q (w 0x7ee0db81fa877b 0x7fa100c1b70401 0x14942b741ff836e 0x14fe291853e8adf) (w 0x7722a0c5230a81 0x6d40ed41dd836a 0x77e0da81de83b7 0x23923fec1b50ff9))))))) (q (q (q (q (q (q (w 0x3dc3da48e58a4a 0x14d628d85348f6b 0x7a20f3c1af03cd 0x6c416041e9835e) (w 0xf461d083d08583 0x155a0e1c1ad0385 0x14742ac45578a3a 0x155628e85548ab3)) (q (w 0x712261c51f0985 0x1c2440a41c5835a 0x219e3738866902b 0x20fa447c11d111d) (w 0x148c12a483f845a 0x239e28e88e684ab 0x1392475c2ed11d5 0x180400544e5835a))) (q (q (w 0x2e2fd800a8c03 0x8922fdc62b0449 0x18ec16042258c5a 0xb0631e82c08c57) (w 0xfba316c64907dd 0x193c1f7463b8c96 0xfbe32883ee8c7b 0x130a324c6610985)) (q (w 0x197c261464b8cc6 0x188633b86208987 0x18b22fdc6770bf5 0x19dc261462d8cee) (w 0x186633c86188987 0x892005c6790015 0x19e431d42258cf2 0x184633a86108c77)))) (q (q (q (w 0x189230dc6750c35 0x19d432246258cea 0x18ae33a862a8c8b 0x184a324c6750c91) (w 0x196c30a46138cb6 0x193e32d86568c2b 0x18f2300c65b0c01 0x190430f463d8cb6)) (q (w 0x18a632086288c3f 0x7a320c771003d 0xeac00f43f987f2 0xe9e1d3801e8757) (w 0x7a328c6eb003d 0xe7400f46578ede 0xea61d4801e873b 0x7a1d6c3ad003d))) (q (q (w 0xffc00f43f387e6 0x196e389801e87ff 0x7a32fc765003d 0x1de400f46618e9e) (w 0x19d63ba801e8cc7 0x7a33bc761003d 0x1da400f46798e7a 0x1aae355801e8dd7)) (q (w 0x7a389c729003d 0x1b2400f468b8d16 0x7600e8402803f 0x100a364c6ef0805) (w 0x6420140138026 0x100e38086c88033 0x1942320c7010c81 0x1bfc32b46518356))))) (q (q (q (q (w 0xe76376839c8caf 0x192a1d6c1bb0759 0x6cc261464b8366 0x19260d986488987) (w 0x197a32dc6db0cb5 0x1b9c330465f8dee 0x198e38486628cc3 0x19da33ac7050ce9)) (q (w 0x1b8c33c46778de6 0x1b2637d86ea8cf3 0x1c4a355c69f0d55 0x19fc34546eb8dbe) (w 0x7e35e801e8cff 0x932345c8530601 0x1fdc16a424d8676 0xaec15c881e8ddf))) (q (q (w 0xd3c08e82f28e27 0xb1429c83408e53 0x169417082e709ba 0x1cf628781cf0b72) (w 0x1d3e29b843d0b11 0xb5a3b0c26f0565 0xb1c1734765856e 0x200c17e4769839e)) (q (w 0x1dc61ab83848edf 0xa2c3bac52d1299 0x1fde1e3872e8ef3 0x119422683c90bf9) (w 0x124431e444d88c2 0x1cd42a2872e90a7 0x25be1d8878e92db 0x25c61ab834f0e95)))) (q (q (q (w 0xe1a4b9c2b70e51 0x7c41d549758516 0x10e425949779016 0x1ff24bdc4a112f3) (w 0x86410b82fb06e2 0x7cc2ad850d0f7a 0x156c28687bc86e3 0x494090865a92fb)) (q (w 0x49409086ea92ff 0x260e0f985009303 0xa8c48549858ab6 0x242e1cd8395052e) (w 0xb8a4c3c42f0171 0x24440ba49898076 0x112c40e491185c2 0x263640682d69317))) (q (q (w 0xa8e15182970471 0x1f224c7c1050bf9 0x207a4c8c3630212 0x14742bd481f857a) (w 0xafc17949938a36 0x116a4cbc105132b 0x40c09d499981ba 0x167c179499b81c2)) (q (w 0x267e2a2893e933b 0x11ec24681010f91 0x7433047c988ee 0x2e24d0c0130032) (w 0x166417849a38112 0x269e1d883ea934b 0x17624d4c52b0af1 0x4344c749ab86ba)))))) (q (q (q (q (q (w 0x26b60968662931f 0x133a4d7c10905e5 0xe943b189b18a5a 0x14842e849b3873e) (w 0x16f447d49b58a36 0xcbe31f832e936f 0x175a31fc2bd0b41 0x26944dcc26304ca)) (q (w 0x18d24d2c26304c2 0x18b432949bb8bf6 0xe4c19b89668ca7 0xbda4dec5ef06da) (w 0x13c24dfc26304c2 0x98449f49c1809a 0x107c27649c384ca 0x12c4e049c58836))) (q (q (w 0x271e084813e9383 0x16424e4c5fd0c71 0x130426749cb8ab6 0x148428e85d4939b) (w 0xd2c2e085d8939f 0x270626089c093a3 0x274e299823f0ba1 0x16824eac34b0709)) (q (w 0x172e2e589d78992 0xe9a42fc85f0ba1 0x173c26b49d9807e 0xc8c1a4838493b7) (w 0x14cc41289d293bb 0x7400c865e904b 0x12343d449d38026 0x27660da89d893bf)))) (q (q (q (w 0x135a4d0c7591341 0x19bc2aa49e1837a 0x278e1a983868cdf 0x279628d851f099d) (w 0x14d24f3c5c10bad 0x1552334c63d0cd2 0x20b423f49e98ce6 0xc8c4ea49eb8bd6)) (q (w 0x157c0fb850093ab 0x26f4152896693db 0x19da4dec5ef06da 0x1e0400e80130032) (w 0x27c62d585ea93df 0xbca04ec60d0139 0xda44b3460d90ee 0xda44ac48778bde))) (q (q (w 0x25662f782a50532 0x15524f9c3b507cd 0x157c28249f58ce2 0x27e621485ea93ef) (w 0x27ee15282990471 0x27f629485e30f3d 0x27fe0dc81b505c5 0xb9a4fec52513f9)) (q (w 0xefc23f4a018b5e 0x16c42814a038202 0xce41704a0588fe 0x2826156839a940f) (w 0x183214dc29b0169 0x9e40fd460d86a2 0xb92505c50309fe 0x9f42b649899312))))) (q (q (q (q (w 0x283e22883aa941b 0x278a421c5611085 0x270c1c349e38506 0x284e30d81c29423) (w 0xa3a50ac34f05e5 0x78c17849bb9376 0x10542764a17869a 0x1ec3304a198832)) (q (w 0xefc1f24a1b80ea 0xe841cf83e4943b 0x28861438388943f 0x11da511c1eb05f5) (w 0x9140e14a258946 0x26162868984944f 0xf6a514c3290ba1 0x13de27b8a2b8852))) (q (q (w 0x17c213847507b1 0x28be07b82e4945b 0x17c41b48337119d 0x28c6296885e919f) (w 0x2562519c7d10e19 0xec41f349598ab6 0x127402b83da946b 0x245a51bc47908f6)) (q (w 0xca4518491780aa 0x28ee09484789473 0x11ea51ec07902a9 0x236251fc1291016) (w 0x196a491c33b1246 0xf0c2764a4180f2 0x4743d64a438a8e 0x291e2dc82e4948b)))) (q (q (q (w 0x29260a7805302a9 0x1372525c3bf09fd 0x196a526c53903aa 0x52a527c0ef01ea) (w 0x24e2528c0f500f2 0x3cc32d493984fa 0x159c4af890c94a7 0x1740ff4a5583ee)) (q (w 0x296630d864c94af 0x24e44224a5b8386 0x297640185e90bce 0x1ff252fc06f1241) (w 0x42c48e4a6186ce 0x29865308854923b 0x24da531c33d10b9 0x181422d4a6581f6))) (q (q (w 0x299e26084d08c0b 0x207a529c0fb14a5 0xbdc179899703c6 0x6bc0d882f0903f) (w 0x29ae088846294d3 0x67c09f806f0d11 0x18540ac4a6d831a 0x29414381870c62)) (q (w 0x4fc344874d070e 0x1ba40c6819f0342 0xe845354a6f8d8e 0xd143f04a718746) (w 0x116a53ac54314e7 0x29de1cf83a301d2 0xe6c1ca83150ff9 0x6843f6871094f3)))))))) (q (q (q (q (q (q (q (w 0x1dcc36383390be6 0x1dda53dca770e4e 0x29f625b85f10b7a 0xe1a53fc07d1031) (w 0x21242eb4a81869e 0x2a0e0cd86c69093 0xe941d18a7d0b41 0x1d7c1d087ce94fb)) (q (w 0x29f4543c481150b 0x1cec24281a7056e 0x2a262178a1e94fb 0x2a2e0d384850972) (w 0x168415a87b50d8d 0x16e42de83a50746 0x17cc3bb87731366 0x29f43938a8b0be2))) (q (q (w 0x14fc45e82e894fb 0x24401b80390b72 0x6841ce81751366 0x374363815d0672) (w 0xe8c53d857108b6 0x1c9a048c3f5073e 0x29f4354809114ee 0x1ddc084896a8123)) (q (w 0xe7c267415d8b7a 0x110c25c48bd874a 0x22f629688bc92d7 0x66c5438a890969) (w 0x894052809c94fb 0x26fc09f81870656 0xfb41c3838513ba 0xd3c003876b0dd2)))) (q (q (q (w 0x1b1a04ec1090322 0x272052c48514fa 0x55e354809d82ae 0x2443a6873b014a) (w 0x2960e782e08123 0x18fa0c3c55b0bc5 0xc261d283a30612 0x123424f87a90eed)) (q (w 0x22c624e88b094fb 0x4c049c0930f89 0x2a2e3b6839d02c2 0x250c23b80d11162) (w 0x29f423c4a8d893e 0x1f244588a8b01a2 0xd3c2408a8d0eee 0x66c0b047c99506))) (q (q (w 0x64c4ba87729163 0x22425a86890872 0x2a2c1a787c5093a 0x11441d588b102c2) (w 0x266424086ed0f92 0x118a3e4c39f0746 0x1c4253ec3a30742 0x1f245424a8b80fa)) (q (w 0x1f2639d80910e9a 0x17a2546c2030a01 0xe72547c5610942 0xf9a548c01d0026) (w 0x16e43b44a9380c6 0xc4419c8164952b 0x2a5e545815482cb 0x52a54cc5bd0b41))))) (q (q (q (q (w 0x118c0d381011526 0xe7c1d183a10ebe 0xe8c22d80dd0902 0x2a2c1ce4a93873e) (w 0x2a4c0a7815501a2 0xe8c4cc87c9034e 0x29e417047c9873e 0xc4419c816294f3)) (q (w 0x1c42188c76d14f2 0x73c3884a8b814a 0x17cc45e87729527 0xc440d086c6917b) (w 0x2445498763117a 0x7844a987668623 0xaa410d82110a1a 0xf9c3b9871100c6))) (q (q (w 0x1d8c1cf83a11366 0x1d9c0b28a8a8ecf 0xb9a048c0910622 0x1d9c2dc809101ae) (w 0xe7c1d189990622 0x4241a282f28123 0x59630d81c481af 0x1ddc2f8849f02b9)) (q (w 0xe941d185a10b7a 0x1c9c15b8a710ebe 0x1cec3e486a90122 0x2440ab874c8123) (w 0x26ba048c73b0f92 0x150c276415d856e 0xc6c18a85e68623 0x1d9e0cd814e8637)))) (q (q (q (w 0x1f2624f89730ebd 0x12d245ec3450731 0xd8c0ae4a71885e 0x2a4e0d084b89517) (w 0x2a6e23b805f08f1 0x13821eac3d508f9 0x66c25b4a9d8776 0x2a86037813e953f)) (q (w 0x179a551c42f07c9 0x22fa506c5e3141a 0x37416b4aa58b7a 0xe8c4cc814c954f) (w 0xadc2d04aa9873e 0x2ab61d283a31557 0x2a6a557c0770e21 0x120454d4ab18b5a))) (q (q (w 0x55c2428487150a 0x49c53e875e82af 0x2abc55444858202 0x1aa400a88b1090a) (w 0x22c40a54487813a 0x1f7c06e8485002a 0x121c240875f073e 0x2440ab809d0d52)) (q (w 0x2743548aaf0e76 0x1f7a00ac73b0122 0x276240875f073e 0xe541cc829111b1) (w 0x17c4363824d06d2 0x27406e87d10eee 0x1db437684810ebe 0x54a04ec711034e)))))) (q (q (q (q (q (w 0x69c557809d090a 0x55e24687aa813b 0xd8c126c5450fc1 0x37419c80a4890b) (w 0x29dc22d89b30e4e 0xe7c1d1871114f6 0x1d3404e86c70d52 0x5639d8091002a)) (q (w 0x2460d0833902dd 0xe1204ec10914d9 0x22c61a784878322 0x274536c16f063e) (w 0xe8c4cc873b002a 0x1b1a04ec6c7073e 0x29dc06e87270122 0x2461cf83a308b6))) (q (q (w 0x27604e874d002a 0x1cec04e8a870d51 0x1cf407c83ba813b 0x73c26e84e10816) (w 0x1c440d3819b0b72 0x5cc18f83848e7b 0x67c3a687af069e 0x4ec06e86c70342)) (q (w 0x1cec0c680150212 0x73c26e853909c2 0x16e439e86a90e22 0x1d343f3877682e7) (w 0x12f424685f30bda 0x5cc544873d896a 0xb9a0b9c09d0e76 0xe8c38881cf1332)))) (q (q (q (w 0x5cc2d985b9073e 0xd3c1848a6e82e7 0x1a2408488b113c6 0x2443a686c7033e) (w 0x1cec00a80090ed6 0x143c3884309831a 0x114406d417382e6 0x29be09180f1058e)) (q (w 0x1aa253ec49f0965 0x193c21b806f1506 0x1cf40e183ed0c3a 0x287c1f38245085e) (w 0x5cc3b184d3099e 0xe941cf80030742 0x15c4167809d0e76 0x1db400c8a908007))) (q (q (w 0xfb6137858e82e7 0x14fa1eac12707a9 0x29b43634a8584b6 0x5418480910e9a) (w 0x131427040918e76 0x1a240d281548613 0x287c1f3843500c6 0x1dcc04e839f0742)) (q (w 0xe04886a90006 0x2461cf83a107cd 0xe7c1d189990005 0xe7c1d189988007) (w 0x29b621e873c943f 0x95c2218a970131 0x5b4536873d02de 0x29dc35486c70336))))) (q (q (q (q (w 0xc50f8727002a 0x1d7a04cc73b013a 0x108c22f81730932 0x12dc25e848d0812) (w 0x5ca12bc3a30742 0x117c3af8499093a 0xe8454484b5091a 0xd441c141738746)) (q (w 0x1f2414587770847 0x102404784b50d12 0x5b40b7831f02e6 0x29dc35486c70336) (w 0xc50f8727002a 0x2643b9873b013a 0x1ddc2f882568133 0x540b68aad0b7a))) (q (q (w 0x2740018a1f0e4e 0x68404c874d0e76 0xe04c874d0d8e 0x5624d85c30915) (w 0x2661d283a31531 0x211a04ec36305e5 0xd4417941738656 0x102621a857c84af)) (q (w 0x96429f46898516 0x1cf62278a9a8e77 0x2e23e4c32905a9 0x26ea220c441011e) (w 0x137a374c76b0dd2 0x15842c84847837a 0x287e1ed84769377 0x29b60cc80f702dd)))) (q (q (q (w 0x11e250ac1011429 0xca41c24a87889e 0x2a460f982169513 0x40409484630ebd) (w 0x2a5e00183a30742 0x12e254cc3450705 0x9a42ab4aa9885e 0x2ab61b683008aaf)) (q (w 0x52a557c5b505f9 0x2a0c54b80631332 0x2461cf83a30122 0x28fa4ccc1f305fd) (w 0xe0a541c05500ae 0xb9a54bc3450502 0x2ad61618ab38b72 0x16e40e780f105cd))) (q (q (w 0x2ae624f85e2956f 0x189a55dc25303b5 0x73c55a464f8c9e 0xfc421c8842957b) (w 0xf5c50748438bda 0x5b255fc47d08f2 0x9cc2b74ac1811e 0x73c16282e29587)) (q (w 0x1fa614887e8958b 0x1412563c44908c5 0xd843f84ac98ab6 0xfc0ed4acb86b6) (w 0x13c413481e683b7 0x13143ec4acd89da 0x38c0758602959f 0x6400e86aa95a3))))))) (q (q (q (q (q (q (w 0x2072569c6b50026 0x207616a82d70056 0x2b5601d80310421 0x2892389c71305ad) (w 0x120423e4a25889e 0x138a56cc12915af 0x142c5674adb8a7a 0x5960b2862e959f)) (q (w 0x2b7613f842d0ad9 0x248c483c5af120d 0xdb42f8839511b2 0xbd402784629247) (w 0x6c43e4411f823e 0x3bc3284adf835a 0x1b72570c14f120a 0x1da43284adf95be))) (q (q (w 0x15523b4c07700fa 0xdbc2304ae38cda 0x2452572c49306ae 0x3e449b4ae78892) (w 0x494090865115d3 0x92c1084aeb8586 0x2bbe1b58a2295db 0x11ea578c3b109a5)) (q (w 0x15142774af38252 0x142c28787030df2 0x1be60d981af0db2 0x1be4381caf10de9) (w 0x1fca37cc1b3035a 0x127c56c4af5825a 0x2be60f8865095ef 0x2af455b82ff01f2)))) (q (q (q (w 0x6b438182c315d6 0x6b457847038366 0xd1417e4aeb8366 0x2bee09d83850202) (w 0xb8c06e831f0322 0x1bd42dc81cf157a 0xb0c381869d15d6 0xe4a57ec6d90e07)) (q (w 0x7ac10388630be2 0x1b941b6890d0db2 0x6ac37c870715fa 0x194237cc2c30dfa) (w 0x1aea57ec0f101f2 0x3ec35d4aff81e6 0x7c457f8b018ca2 0x85a57fc2c305fe))) (q (q (w 0x1c1a581c1cd0062 0x298440186e515ca 0x86416f82dd038e 0x4b402986f1042e) (w 0x6ac17c8b030ca2 0x32408086f90dfa 0xbec02e8b0085bb 0xb0c57f80c905ba)) (q (w 0xb7e0858ae485bb 0xc740f880d10261 0x34457c465185f6 0xd9c18e82eb05f6) (w 0x168c0e681c70472 0x6ac43182e505c2 0x1b9416e82c30dfa 0x1c0c3728aef0e06))))) (q (q (q (q (w 0x123423042dd8586 0x7dc47446f98bd6 0xb7616e86d88e07 0x23a622181a5016d) (w 0x54a3eec7dd08c1 0x6bc17a4ae59506 0xb7437081090362 0x2bfe1a78a6895f3)) (q (w 0xeea580c36314d1 0x123445f4b038816 0x2c1e0d38398960b 0x6cc0d884490b41) (w 0xb7457f86e08367 0x1da657e876885bb 0xbd24fbc1ef13ed 0xcc45624aff823a))) (q (q (w 0xce435d4ac58b72 0x1b940f68afd014a 0x1dc3b44afd85ba 0x2bf410847698b72) (w 0x2b143f481cf0ed2 0x1bf40d582dd0dca 0x29407b86ba8ed3 0xb74372876910c6)) (q (w 0x1a7216ec6fd0356 0xb7636c82dd15f2 0xb7616e8aeb0de9 0x1bd6280842907b1) (w 0x1da609280770295 0x2b7a575c5430af1 0x1bd43ec4adf85ba 0x6c40d78afe95f3)))) (q (q (q (w 0x2bfe16482fa95fb 0x6cc2de89230e0d 0x2b7c37286bb0332 0x2bf437086fd0356) (w 0x2bf6444869c8367 0x6ce16e86dd0366 0x55241cc8390fd1 0xbd43704b0980fa)) (q (w 0x6c40d781010252 0xeea0d7c1b30de2 0x110c25d4b0b807e 0x236441c4b0d834a) (w 0x1bf40d5894b11de 0x29a449582d48357 0x6b40d881ab0dc2 0x66436c82dd0dba))) (q (q (w 0x2b7c37286bb035e 0x6ae16e86dd15fa 0x1b720d6cadf0dc9 0x1a720d7c2dd1112) (w 0x6cc37881af0902 0x2a0c57086ba8363 0x4a40d881a702a6 0x1a720d8c1b30de2)) (q (w 0x1b820d7c1b1035e 0x6be0d681af1602 0x1c1c0d585f10359 0x24435441ab835e) (w 0x6b61d2864a8123 0x130a0d7c3a50c91 0x103c54241b1874a 0xb7653b80908367)))))) (q (q (q (q (q (w 0x298a261c5ed12f5 0xce453646498b72 0x1a760cf8ac08c97 0x27da354c51b07dd) (w 0x64c4f146bb8a1a 0x1b7653d80908db3 0x248a370c3fd1085 0x8f441246e58332)) (q (w 0x1bf61638ab68de3 0xb62383c37314a9 0x17b44b548258382 0x210e24184b69073) (w 0x6ac14786e91391 0x98c41484ee8dd3 0xf1c276482984ca 0x248e3c589d29113))) (q (q (w 0x24ae24f84811619 0x85a4a5c04703cd 0x198a4b5c07703e2 0x11fa4bdc1270246) (w 0x9a42ac49c9889e 0x17dc30780ec93a7 0x3e451e460f8356 0x48c078814e93c7)) (q (w 0x28f62b3850493ef 0x231252ac7750f35 0x19fa462c5070a4a 0x1a5400c8013003a) (w 0x29a624f847e94c7 0x15f2536c43d0971 0x243253bc26104d2 0x6545104a7b83e6)))) (q (q (q (w 0x174030847c9443 0x14c02b847c950b 0x134429787f0956f 0x124c3ee4ac18356) (w 0x1f1c2eb4adf8216 0x1ec615c87b095c3 0x2bf621f843b0025 0x42c580c191027d)) (q (w 0x239e0d588e6961b 0x2a2fbc1ab0bed 0x6ac4c5400b8356 0x180e0d586029317) (w 0x18022fec1ab0bf9 0x6ac31846018356 0x18ce0d586328c63 0x17ea317c1ab0c5d))) (q (q (w 0x6ac11245fb8356 0x11360d5844c844b 0x263a3f8c1ab0fe1 0x6ac40f498f8356) (w 0x2b2e0d58aca903f 0x2072389c1ab0e25 0x6ac568481d8356 0x5960d5816495a3)) (q (w 0x1a120d5c357090d 0x15443ca4b0f80fe 0x189c0f44b118a96 0x18043184b138c02) (w 0x2c5e30b81c4962b 0x118258cc2870fe1 0xd5c3d44b1b8236 0x2c7e3de82fe963b))))) (q (q (q (q (w 0x13140f9850b0a01 0x2c8e56883ee9643 0x2c960cb807f02a5 0x2c9e317862503cd) (w 0x237a594c60307dd 0xd8441548df91b2 0x4ac23c4b2b83c6 0xcc1094b2d88a2)) (q (w 0x120425e4b2f8432 0x9640ba4b31834e 0x6dc42b4b3384b6 0x49c55b814c90af) (w 0x16d409482fc966b 0xb5c01584e4966f 0x156c22244e585aa 0x137a59cc42107b6))) (q (q (w 0x9a441541d783ae 0xc9456587f10fc2 0x105c2bc4b3b865a 0x135a59ec54b0baa) (w 0x2cfe1d8845b05a6 0x2d0624783c108bd 0x43c012823d0e25 0x43e09d814105b6)) (q (w 0x140a5a1c1bf05a9 0x183a5a2c1f507ae 0x9942aa4b47817a 0x1dbc0f588309693) (w 0x200c2f548318602 0x2d3608882f29697 0x42c2304b4f856e 0x7cc2834b518926)))) (q (q (q (w 0xaa452a8a6296a7 0x7ec2834a55854e 0x2d5e154871c96ab 0x2c2c26e4b598f36) (w 0x149c29183f709b6 0x2d6e02b83d89617 0x1d1a5aec4df0f15 0x140459081e11056)) (q (w 0x15fc296878b0a16 0xa041a285270a4a 0xff41538a63086a 0xaa43cd83f70802) (w 0x2d86499879e96bf 0x1c725b1c5090a01 0x2d343a34b5f96be 0x2d961718855056a))) (q (q (w 0x149c292820b1519 0x140403084fe951b 0x2da6293852516cf 0x14940fc88e10a0d) (w 0x29ac5694b6b8a4e 0x17c3c081530892 0xfdc1df83d700ae 0x1c725b6c40107fa)) (q (w 0x2db42838b6f840e 0x1d1c5b485270a4a 0x3dc3694b6d96d6 0x17c241814b16e3) (w 0x2dbc28383d700ae 0x149c2928b6916da 0x2aa41f24b698e66 0x16dc2dc89230762))))))))) (q (q (q (q (q (q (q (q (w 0x14a41ec846b08ce 0x149c20083fd07ee 0x23f41f24aa9877e 0x10042dc89230762) (w 0x23f61df83fd07ee 0xb942db80cf0c81 0x2db629385291312 0x23f4283820703f5)) (q (w 0xbb429382330a4a 0x2dcc47e84fe96e7 0xe3c1c685270a4a 0x29525b9cb5f0e66) (w 0x10041fe83f70502 0x1494554850694ab 0x29540fd4aa98a4e 0x8cc1768b731552))) (q (q (w 0x2da45b685b91246 0x1ccc1c5838d071e 0xff41fb840116be 0x2aa40f9871c96e7) (w 0x27bc47e84769553 0x2aa43d4848d0926 0x2dcc3a3836d0f3e 0xfdc5b48b6d0b4e)) (q (w 0xe341a2840107fa 0x2d7c399838b071e 0x8cc2e9837891fb 0x7d438e4aa9846e) (w 0x149c29283d70a0e 0x2da4522878096d3 0x1d1c55489fd091a 0xe3c5af87330586)))) (q (q (q (w 0x11bc5aa4aa991fa 0xb840a58155151a 0x149c119852501f2 0x35c5694b55921e) (w 0x10041fe83f716aa 0xe2c1618747056a 0x23f41638aa90c82 0x2d561c68b5f0e66)) (q (w 0x2a340fd83d90a0d 0x2d3435a80f905c2 0x2aa43208b550f02 0xad416382c30e8e) (w 0x14945af873311fa 0xd1429383fd0466 0x73438e48fd8716 0xbfa554c0f905c2))) (q (q (w 0x1f8c38e4b4d8252 0x2d7e2468a4496ab 0x16f42d084c116a9 0x27f25aac2370466) (w 0xb842248b5516be 0x1fec3a382e5056a 0x1e0447e879316e2 0x27f61c5838f0902)) (q (w 0x77457382091139 0x27f42dc8b7105c2 0x2aa411684810f02 0xe2c1c688fd0f26) (w 0x55410481dc913b 0x2aa41168b7105c2 0x7761c6838b113a 0x53c17280d30c81))))) (q (q (q (q (w 0x7742dc8b711492 0xe341c5889d1552 0x4943e5874681a7 0x1c7403b81530202) (w 0x34c399838d068a 0x227607786d283bb 0xadc1798101029e 0xdb449e879e93fb)) (q (w 0x298c3cd89fd0e8e 0xfdc14082a70552 0xe341a2840107fa 0x34c39988fd0f26) (w 0x552069c1dd0c82 0x1c720eec1530192 0x49432040d381a6 0x29fc369493d8242))) (q (q (w 0x34e1c680d30e3a 0xe361b687cf0e8d 0xf1c1c6880f0f3d 0x298c21a84810f02) (w 0x34c5ac871d054e 0x10041fe83f70502 0x4ea069c8fd0f26 0x298c170818f01ba)) (q (w 0x1ccc38e82a70416 0x4241c5834502ba 0x34c569836d0e8e 0xe361fb83fd0802) (w 0xd143e7c24d16b1 0xe343cf88fd0f26 0x1f8c29884d0871b 0x1ac10b881f037a)))) (q (q (q (w 0x1e6c0c7813f00c6 0x79415382a914c6 0x1ccc2ce871d03c2 0x4240ae89af05ee) (w 0x8dc119836d0e8e 0x2b4c1a2876d0a32 0xfdc1fe840101a6 0x1ae1c688fd0f26)) (q (w 0xd1403587cf0f3d 0x175a035c8fd0f26 0x3a409e40d391ce 0x1f3e17d8746871b) (w 0x7740a981270c81 0x149429485e4901f 0x23f629887f0903f 0x27f617d8a5705f9))) (q (q (w 0xb0c1758a5705f5 0x1ac2f8881e94af 0x298c140840880d7 0xfdc20083fd054e) (w 0x1c74154879b0a8a 0x4ea035c06b0f3e 0x2aa60c78409830a 0x6a409f806f14c5)) (q (w 0x10041fe83f7031a 0x2d5601e83ba95cf 0xfdc2dc82e109c6 0x248a5acc5270a46) (w 0x295638e850b14aa 0x2d7e17a859f14d5 0x2da62918a8d09bd 0x76e26e81db09b5)))))) (q (q (q (q (q (w 0xebc21a8a4b07c9 0x1e4c293852516d2 0xff41538a6300d6 0x298a525c3f70802) (w 0x248c14082a70eea 0x10045ab879b1496 0x2b1a525c3fd07ee 0x292c38e4a638202)) (q (w 0xff41fb840114aa 0xf62035c06b0f26 0x3e43204401824a 0x1744764a4b81e2) (w 0x2956094815291db 0x148c1d783b116b9 0x6444b24b57837a 0xa0424f879f16bb))) (q (q (w 0x13725b4c06b0eb2 0x8dc119878b0fc6 0x260a3f1c5270a46 0xbc24c1c5270a4a) (w 0x3cc3204b7390fe 0xc7c17086d301f6 0x14a42f583450706 0x1ac3ac82810a4a)) (q (w 0x2dd638e820303ea 0x2dcc1c3817f05ed 0x7845ba879f06a2 0x2dd603587590502) (w 0x2676088899d14d5 0x149c2928b750a01 0x2dde194838296eb 0x2de603587590502)))) (q (q (q (w 0xd141a885eb0f3d 0x1cca5bdc5250a52 0x1d645bd8b7516f2 0x26743c04b7580d6) (w 0x3dc1d486b507ae 0xefc38087a701e6 0xca439982e10da6 0x149c2928a8d0a0e)) (q (w 0x2dd41c1831f040e 0x1d645bd82810e3a 0xca43994a8d80d6 0x2de60c8838696eb) (w 0xa040948b5d0d69 0x11e25bec06b0eb2 0x1fbc2f54b7f9016 0x2df435a879f0322))) (q (q (w 0xa0429285290252 0x2a343a3806b0eb2 0x2e06194898c96fb 0x1ad45c1c0e90762) (w 0x2dfc16184810e66 0x1ac3ac8b7d1332 0x1494590878b03e6 0x2df638e8a8d0e8e)) (q (w 0xb0c1a28b770e65 0x17c5b58b858602 0x7cc2838b7d07b2 0xff42928a8d0e8e) (w 0x1ac3ac82810a4e 0x2e144cc4a8d8e3a 0x1c7403587590502 0x2dac394874696d7))))) (q (q (q (q (w 0x1ac3ac845f0b3e 0x2a3451683bf091a 0x2dae1eb878100c2 0x2b0431182430449) (w 0x152c2a6859503d2 0x27442ed87e50096 0xd445b9860d0846 0x139c140876d0a32)) (q (w 0x142c3c58a8d091a 0x1ac3ac850d0f36 0x127c3cf460d8e3a 0x2a323f2ca8d0c1a) (w 0xd445b949d1893e 0x1ac3ac89d10f3e 0x14040f08a8d091a 0x1f963f285250a4e))) (q (q (w 0x7cc4c18b851205 0x11ac23887e50e8e 0xff45168b6b07b2 0x1c7403587590502) (w 0x14945a947e5951a 0x18343cf49038a4e 0x14941168505118a 0x1d1c29382370e02)) (q (w 0x13fa306c71d1206 0x149c292860d040e 0x1fc2306c7e50e3a 0x16541238a19142e) (w 0x251c2be89e70b32 0x1db428c85450f82 0xd4430687930502 0x4ea3e0c06b0eb2)))) (q (q (q (w 0x28bc36947e58202 0x17e409d49d1863e 0xdfc4e886b50222 0x17e60358759063e) (w 0xb5415a82b70f9d 0x2241dd47cf837a 0x37436981750f5e 0x137c1d7833f0fbe)) (q (w 0xe241a2818d0f9e 0x8dc11683290706 0xb3c140852307ee 0x17d2517c06b0eb2) (w 0x12f41558a8d893e 0x12043d780ad096a 0x37436986b502ea 0xebc19f898d01d2))) (q (q (w 0xd140c687cf09be 0x8dc11683830712 0x1ac3ac82810a46 0x28bc3c08329059e) (w 0x1d62056c06b0eb2 0x17aa3e7c06b0652 0x28be2928529093e 0xd1451783570f3d)) (q (w 0x1d6414087cf0706 0xd5c3ac47cf80d6 0x5f42304ac180d6 0xca447d83890b2e) (w 0x17b42f5879b091a 0xd14560879f0bca 0x1d6414085250a52 0x1d641408b7700d6))))))) (q (q (q (q (q (q (w 0x1e2c3e7878100d6 0x73432040ad815a 0xfbc08a86028f9f 0xbc20c86f91636) (w 0x299c2bf857b0b2e 0x1e6c29689b111f6 0x17942f5848d0bda 0x1db428c85250a52)) (q (w 0x1e4c26087810502 0x1d641408a990c1a 0x2a5c3ac4a6780d6 0xb0c17d4a9780d6) (w 0x2a5c21187471533 0x1d641408a670f3e 0x299e056873300d6 0x1f8e3c585b90fc5))) (q (q (w 0x1ac54bc8b30eb1 0xdd408e86f89583 0x8cc29285290e8e 0x2c6e3cf806b046e) (w 0xd1449e8b790d69 0x2c6c17d82ff0f4e 0x16a422486d31582 0x1ccc03587590502)) (q (w 0x40448a4ac1863e 0x1e4c16182ff0892 0x267258dc7810c1a 0x27442fc86b5078e) (w 0x1ca22fcc60d0f26 0x2c6c3a385f9056a 0x1d643c08a671582 0x2b439987e300d6)))) (q (q (q (w 0x90c12384d08bf3 0x1e7c1ba8a2e933b 0x1ac17682370466 0xaac0c9869493a3) (w 0xe1c4e887c10f36 0x1ac3ac8281069e 0x2bd43e7821693a3 0x27441c147cf8586)) (q (w 0x1ac3ac8281069e 0xbfc09587ce93a3 0x1ccc4e887470586 0x1ad23e7c5f9015a) (w 0xbfc08081291602 0x65434a4a678586 0x3dc32086b500ea 0x243c17086d301e6))) (q (q (w 0xd3c1c18387063e 0x18c1048a670e8e 0x2b439985f90f9e 0x2b603587590502) (w 0x17e6035834f0eb1 0x1f3e03b89f70c81 0x17e43a381290601 0x1d641408383068a)) (q (w 0x14a455c45f980d6 0xddc17d4a678a4a 0xb9c07b83409573 0x2c6e11b822d05c6) (w 0x1fc25b5c5a905f5 0x1c725b9c3230656 0xca41c440ad815a 0x2e161fb83ba96fb))))) (q (q (q (q (w 0xf4240892d0295 0x2c6c5c2800d13c6 0x148c2dc84e3034a 0x22c43a3492d8a4e) (w 0xf45ac8abd063e 0x16e4271806b0eb2 0x1ad41dd85270a46 0xfdc2dc84e3125a)) (q (w 0x24b603585270a46 0x2c6e03581910eb1 0xbea531ca630295 0x1d9416b8747056a) (w 0x1e041e38a6301ba 0xd1458d86b50bf2 0xca41c48383031a 0x82c288892d0e66))) (q (q (w 0x161c15982af041e 0x1d641408233045a 0x2b4306879300d6 0x14a41a285e4841f) (w 0x42c3d642b38a4a 0x1ad45608b648b0f 0x1ccc36982e101ee 0xa041c1831f0652)) (q (w 0x82c03587590566 0x299c3c080ad0e3a 0xa041c340ad841e 0x1a54155871c8417) (w 0xe1c3e081930f36 0x1e7c1a882810846 0x83e0358759015a 0x2dd22fcc50f0e39)))) (q (q (q (w 0x2ae403587590586 0x8dc11983570706 0x1e7c03587590502 0x2b61078747015a) (w 0x83e02a820503fd 0x1f0654282f90401 0x148c103820309b9 0x2c72496c0ad0a4e)) (q (w 0x27440fe4ab9891a 0x8cc30680ad0e8e 0x19ce319867283fb 0x137a4e8c06107b5) (w 0x1c74560c2070406 0x148c1fb800d0776 0x6340ba4b1b815a 0xf419483890da6))) (q (q (w 0x1ebc399833f0776 0x81c15587e31582 0x8b43c58b1b03fe 0x148c1fb82370466) (w 0x1d6430680ad0502 0x212c23e41ff80d6 0x1d645b4819500de 0xddc557433f80d6)) (q (w 0xcfc35a812908f6 0x1ac11b82ab0d2a 0x1e040fe871d0466 0xff44e881ff12aa) (w 0x2b40f0860d0f26 0x17d425941fd8ba6 0x165421788bf091a 0x1e6c2a284ef0afa)))))) (q (q (q (q (q (w 0x2b40f0828103fa 0x1ac2e9860d0f26 0xbf449786b483fb 0xe0c4c6834501d2) (w 0xebc41987470652 0x24b456087330b52 0xa04291878b0fc6 0x81c035875903c2)) (q (w 0xa045be41ff815a 0x1e0219fc06b0eb2 0x212e24087af878e 0x1d1c06e87e505d5) (w 0xd141a8873305c2 0xe241c3833f063e 0x1ad40ca82030502 0x1a540fe89531096))) (q (q (w 0x24fc2a2879b0556 0x1d6405681e103fe 0x1c74306879300d6 0x55425385ea83fb) (w 0x3740c683450566 0xca422d83890706 0xa0429285290892 0x8cc107806b0eb2)) (q (w 0xebc30681fd0f3e 0x148c056871d1582 0xe0c1a28a2e83ff 0x1ccc0ff83290f02) (w 0xa0438e82070fc6 0x1e7c056806b0eb2 0x8020ffc78b03fa 0x1e0424f8a8515b2)))) (q (q (q (w 0x254c1df884b078e 0x2b40f0823303fe 0x7f43cf860d0f26 0x81e094892483ff) (w 0x120c517834516f1 0x1ad40fe879f0502 0x83e035875903fe 0x127c51787c11249)) (q (w 0x254c4e883c70f02 0x2b40f083fd0466 0x7f43cf860d0f26 0x2d5c4c641fd841e) (w 0x1ccc074832905b6 0x7fc35a8b0b0b72 0x7f43c5806b0eb2 0xb52035c0ad16de))) (q (q (w 0x15243f840ad837a 0x7fe2de85d083fb 0x203a107c6010c4d 0x27dc4f1864100e6) (w 0x23241c940738346 0x68e0358237045a 0x2632159c3b1099d 0x2a0c320433f81d2)) (q (w 0xf6a306c153120a 0xec422d405b80b6 0x149429488848f83 0x299c3d783e88fc7) (w 0x1ebe217869500de 0x1e023f2c06d131d 0x17e43c5480f88fa 0x10bc2c583eb0762))))) (q (q (q (q (w 0x163c221869500de 0x1e6c03585230a4a 0x41409d45f98d6a 0x1e6c2f98758910b) (w 0x4f406385a09193 0xed42fe80df0576 0x289c26740c787d6 0x23242fc43b589a6)) (q (w 0xefc1e3880e8bf3 0x4243a3480f87d2 0x40440787931306 0x1a540378195027e) (w 0x10bc25584ad0886 0x1ac29185250b1a 0x4fc4e080c68957 0x89431b828f00de))) (q (q (w 0x27541c489b90c5e 0x14cc260876d0a32 0x31e2de83290ba2 0x203e07483b11319) (w 0x6aa464c9c10c01 0x1bc458a492d8652 0x1f841c389970aa6 0x27543b6851906a2)) (q (w 0xf0c2998a5a9307 0xec41f284cf09a6 0x1db428c89a700da 0x18740e1498f8982) (w 0x134c3008533134f 0x27041d880e7099e 0x1db409f8141017a 0x2b324f1c78b0982)))) (q (q (q (w 0xf844c184370c9e 0x2864036806f00d2 0x6443c589e30982 0x1e4c3c5892d131e) (w 0x1e7c255850d0a1e 0x1992255c79b0bda 0x194c21b464f8bf6 0x1ad4255871c8ca7)) (q (w 0x110c34a44ab8bf2 0x31c4c74665832a 0x10bc22187af0f3e 0x1e2c28687930cca) (w 0x162c2c7871d0a1e 0x1e6c291852500d6 0x31e35a85f90956 0x1b4034800b0c6d))) (q (q (w 0xd2c4f3400b851e 0x1db428c87f08957 0x16fc19285d08bf3 0x1ebe11f87f08ccb) (w 0xf624c1c5870d69 0x7cc481830100be 0x17c43f1498f87fa 0xe440808ae68fc7)) (q (w 0xc7c1ab87590602 0x7cc590878b11f6 0x1ac29288bf0f26 0x16f4063871d0d6a) (w 0x1e041a28a2f0f3e 0x26641ed48bf9306 0x169c0958a6913c7 0x1e9c57a8b6d0c82)))))))) (q (q (q (q (q (q (q (w 0xca439986d30586 0x1d640c88385063e 0x14a43d4879f11aa 0x1e0438e86b507fa) (w 0x2b2a45fc8bf1306 0x1db428c85d10a62 0xd1403588810b7a 0x1eac3a34881818e)) (q (w 0xd14517879f117e 0x26c2513c9830f02 0xe0a542c4c10762 0x2b061958aaf8512) (w 0x299c51785f106e9 0x8dc11987a90f3e 0x289c45f89830f02 0x260e249879e917f))) (q (q (w 0x1902513c1910d69 0x1fc2573cb2d1536 0x11c5af4b0b850a 0x1e4a58dc1110092) (w 0xd145b04b579206 0x2d661cd83910be2 0x289c3ac86d30672 0x2d7e0c6878100d6)) (q (w 0x135a5b0c04f0c05 0xfbc22c861f0386 0x14642de848f02e6 0x1ad407388bf0eda) (w 0x2c2a5b2c0c70a5a 0x12444ee83871582 0x2d943cf85eb068a 0x1db428c85250a52)))) (q (q (q (w 0x2af43c588bf091a 0x31c399871d01ba 0xce40d08b5896cb 0x1ccc0358b650eb2) (w 0x2c6c5944b598da6 0x444535813f0836 0x3840738b590e8e 0x112445f876d0a32)) (q (w 0x42c09d4b598d6a 0x1e045af8b5916cb 0x188a5acc7330d6a 0x1f8c4c14b5f844a) (w 0x1d643c088bf1307 0x228c5654b69944e 0x1db428c85bd091e 0x1ad45a780c7117e))) (q (q (w 0x1e7c2f885e8891f 0x1d1c5a78345091e 0x1494513875916d2 0x1ad43c088bf091a) (w 0x3a40874acb96b2 0x14641948389050a 0x31c35a87810eda 0x1d62087cacb16b2)) (q (w 0x1e0445f810f1306 0xca40568210821f 0x18c2f485f10eb2 0x4fc1a2879f03c2) (w 0x4445a7848f05ea 0x2b2c0878747056e 0x1ac292878116b2 0x22fc246871d0d6a))))) (q (q (q (q (w 0x169c2378ae6815b 0x2db43d389031332 0x1b4c2a283390f26 0x2bd43cf81810fc2) (w 0x31c29482c311aa 0x43e38e88bf091a 0x246c247c3390da5 0x174c03582370466)) (q (w 0x246e20d83e49207 0x240a4c1c181117d 0x289c3ac810f031a 0x17c4533410f815a) (w 0x289c3ac810f0f3e 0x7cc3c9410f815a 0xddc1ab82fb049a 0x1c7411b82330586))) (q (q (w 0x289e1bd85d3018e 0x1db428c8b0b070d 0x175c2a580c702e6 0x27545138747069e) (w 0x1e4a513c5bd018e 0xd14095824d1332 0x6843d383910c82 0xb0c57a848f0da6)) (q (w 0x2b2e38e80c700d6 0x240e48181a10da5 0x240a48dc4171235 0x2b451387591596) (w 0x14b42bc4903821e 0x1e2c20b841f144f 0x2db432e85b9092e 0x277418f82850c66)))) (q (q (q (w 0x2bd41c283871582 0x22fc38e85190586 0xd14087845d018e 0x299c2f88759145e) (w 0xdd4481879f015a 0x1e7c5338a2f0be2 0x2b411b82331206 0x1e4c4e28a58821f)) (q (w 0xb6c590859d038a 0xcfc1d9874705ae 0x23ec3c587b301d2 0x1464292832902e6) (w 0x22fc38e86b50eda 0x31c2de810f0e66 0xcb419285f88cbb 0x1e4c590878b11f6))) (q (q (w 0x175c126854d0a96 0x1ccc38e85251306 0x17e606385bd021e 0x31c44085cf1679) (w 0x2d7c0f448818b7a 0xbcc025854d117f 0x220441585d7049a 0x14643d9832d064a)) (q (w 0xadc06385bd0d6a 0x1d642fc88818e8e 0x43c399818d0cba 0xc7c15a82d68bf3) (w 0x240e035839105fa 0x8443c581bd1201 0x9343c981f31642 0x1ac2928903068a)))))) (q (q (q (q (q (w 0x18c09d81010e3a 0x6842fc80e90282 0x31c369865d0eb2 0x220408787330d6a) (w 0x1b4c32e87590342 0x121a063c10f0e66 0x17c41a287590652 0x31c3cf8a67145e)) (q (w 0x1ad4056810f0e66 0xf1c2a284f2815b 0x2af43c540c78f26 0x7840f889531496) (w 0x1f443a3410f815a 0x54c48287ce890f 0x2a5c3c084810e3a 0x2c2438e45f9815a))) (q (q (w 0x49c0918a4b0c82 0x2a5c3c084810bf2 0x66c36945f9815a 0x17e605685f90cbb) (w 0x1e2a35ac3451265 0x24f43cd88fb15d2 0xe4417585f3063e 0x16f403586b50732)) (q (w 0x1f3e16180ad034e 0x120409489f70c19 0x2b40d387cf0f02 0x1f3e5b880ac8c1b) (w 0x121a440c5330fe1 0x1902480c5f90c1a 0x2b40a98905156e 0x17cc22284b49207)))) (q (q (q (w 0x1cc0ab83790732 0x1d1c48087810902 0x8cc2fc81a70c1a 0x1ac1fe83f7046e) (w 0x2b2039c5d3015a 0x240a1fbc641113a 0x1b4c0cd8ab9165a 0x2a5c3c084810252)) (q (w 0x2b422fcc759015a 0x175c20f86a90096 0x20cc3f3876505e6 0x17e43a382b706a2) (w 0x1d642de83290ba2 0x17e603987330eda 0x78438e898f018d 0x1e6c22e892f0602))) (q (q (w 0x1cc35a81a30be6 0x23b41fb40c7815a 0x2b41808905029e 0x53c54183f68347) (w 0x12040948153120a 0x2b40d380c70f02 0x2721fbc487018f 0x3bc481409d8202)) (q (w 0x55c04e86d3029e 0xadc1fb87810902 0x17e40d380c70e8e 0x1ce05680730e66) (w 0x2b41df884b16ad 0x26640878792813b 0xb0c17f871d013a 0x1e4c17c88c4818f))))) (q (q (q (q (w 0x49448a86f907b2 0x14a411680c70202 0xff411b87010a4a 0x112422e879f0a4e) (w 0x17b42c740c7815a 0x1de41f5879b085e 0x190437e878b0762 0x1dc03f807d0d2a)) (q (w 0x1ac291852500c6 0x12a42f1410f815a 0xfde29285290962 0x2dec46281e105ed) (w 0x212c3d68793091a 0x52c5318101077e 0x1f3c1fb871d021e 0x1c0411680c70e8e))) (q (q (w 0x1e7c0568527046e 0x197405640c78eb2 0x1c740878154845b 0x2b406387cf045a) (w 0x31e3ac80730f3e 0x1ac2f8848f0735 0x1e7c06380ad034e 0x5fc1c240c780e6)) (q (w 0x274563845f030a 0x1d1a04ec4490e3a 0xca404e810f92e6 0x27606387330eb2) (w 0x207c0c2c3450f99 0x2743f185f10e8e 0x31c39980730f3e 0xfde221858e813b)))) (q (q (q (w 0x1a541fec1930709 0x24f40d18b25068a 0x2b4194819b14fe 0x1ccc3ac871d0da6) (w 0x8f4538857e8347 0x16fc47d4487848a 0x146424384e50c5e 0x12c2fe82d50eda)) (q (w 0xe0c41582f304c2 0xb54015822d0eda 0x8b61948765056e 0x1ccc3ac81a3021d) (w 0xe6204ec09d018e 0x1f8c2f88747030a 0x31c399809d034e 0x1cc3cf80ad00d6))) (q (q (w 0x169c0cd88aa80d7 0x238423c89031496 0x81c1618129165a 0x28bc24f80ad0902) (w 0x8cc1ba8a670be2 0x299c2f88a2f046e 0x6944ba8694813b 0x4a45968903031a)) (q (w 0x1e6c0568481093e 0xd142f887590bda 0x8b2063ca67145e 0x31c3a3876501c6) (w 0x127c04e87330652 0x1e6c3ac8a2f068a 0x120453385f10bda 0x1e7c0358781015a))))))) (q (q (q (q (q (q (w 0x9ac277406b80e6 0x91c2bf407384ce 0x2b607585fc813b 0x31e20f84170af9) (w 0x43e07d80f30cbd 0x2d920c2c19512e9 0x10743ed41a38322 0x8b629985d0840f)) (q (w 0x2ca2119c5f10971 0x16fc2e842378792 0x123e2bc8798890f 0x4f2254c3510bad) (w 0x112422d846307be 0x8da28cc10b07bf 0x384073871b0e22 0x1eb422484630836))) (q (q (w 0xb6a291c5190216 0x180416045258b9e 0x8b6195822c8583 0x121a293c33d1221) (w 0xf0459444878646 0x140a2fcc3b30a53 0x6dc11c460d83f2 0xbf417f836706d6)) (q (w 0x10bc1f5464180d6 0xbfa34ac4b90cbb 0x194c1f546a98586 0x15e237cc3c10da7) (w 0x26aa380c415083a 0x156c4b0471d8b82 0x18f40d647338a12 0x1d1e2d083c1078e)))) (q (q (q (w 0x1b9c40147598b9a 0xc0c3b6c06b06da 0xd241a9862e8f03 0x5f40bb830c8f17) (w 0x17e61e485f88f27 0x118a01bc0371575 0x6dc17d479b8236 0x156c2f2479f8372)) (q (w 0x13142ad8b628f9f 0x207e1b685e68fc7 0x244568849107dd 0x1e6e1e4879a9067) (w 0xe52425c1171329 0x227603581a7119e 0x8e21b4c06b06d1 0x1ac345423980d6))) (q (q (w 0x17fe03585fe8d17 0x2082432c06b10c9 0x1ac431482180d6 0x22ae03588d890c7) (w 0x242246cc06b11dd 0x1ac3fe48ef80d6 0x200e03588028ffb 0x22e2480c06b129d)) (q (w 0x1ac3b748b980d6 0xdc603583708edf 0x242a009c06b0025 0x1ac45d490380d6) (w 0xa8e03582a29177 0x7200cc06b0031 0x1ac43b401d80d6 0x233e03588ce90ef))))) (q (q (q (q (w 0x2562484c06b13f5 0x1ac478490b80d6 0x24be0358a5c91e3 0x2982499c06b14f1) (w 0x1ac372493d80d6 0x1fa603587e88dcb 0x237a4a7c06b15f9 0x1ac5a548df80d6)) (q (w 0x215e035885692b3 0xb82035c06b1061 0x9cc431483190c6 0x17c40d3889d0732) (w 0x18fe2df863e913b 0x23ba44ec89d0bd1 0x22840a548ef8be6 0x260e14083909143))) (q (q (w 0x1ed24c7c0130dd5 0xd3431847b58b72 0x271648686789357 0x2562197c5fb065d) (w 0x17b442149599272 0x1fc2421c6b90d6e 0x148c35049fb86b2 0xcdc2d188548a47)) (q (w 0xb0c497881f038e 0xce40d087ec945f 0x255c45b8a2e9497 0x233c2f8889c945f) (w 0xadc08f489d8db6 0xda2467cad1023f 0xe641cd8a59866e 0x218c1b4839494bb)))) (q (q (q (w 0x297652e8291053a 0x1e3c05283390dad 0x644c74a6181ba 0xa741b4498f803a) (w 0x1372531c3950736 0x299e28781cb0a72 0x6e40da8ab30ded 0x29fe29c84de94f3)) (q (w 0x2712541c50f0396 0x6e40088017036e 0x24543aa49c58036 0x2a5e3a9870f0a16) (w 0x2ace009801d0cb5 0x2ade1b487e90731 0xe6c1ca83670fd1 0x2b2e3b685e69577))) (q (q (w 0x1942573c0e90d49 0x194603582390592 0x102467c449119d 0x1242314afd8112) (w 0x166416a4b0b8c06 0x42c5858b0c964b 0x118a585c44901c2 0x474447884b16c2)) (q (w 0x12445a5c3ef069e 0xc26285830896af 0xb54272823d0705 0xc84193863096b3) (w 0x2d8658583ee96bf 0x2d8e0dc81b505cd 0x1cd25b2c4c109a5 0x1a6a5b4c6b701d2)))))) (q (q (q (q (q (w 0x16cc2814b6d90ea 0x11245354b6f85f6 0x68c0738b6094d7 0x2dc6248800316c3) (w 0x1ce42f881a114b9 0x148c35286e316e2 0x39c58d860296e3 0x4743df813f1336)) (q (w 0x17f407383de8f7f 0x60442582f7009e 0xf7e08e8a6b0f7e 0xa0c14383230fe1) (w 0x19ec1a78387070a 0x6340d0819f0d4e 0x17c453142838006 0xa1e34f86a70672))) (q (q (w 0xe0c3dfc5cf0af5 0x212e3f889bf04d2 0x1ca44478ac1057a 0xa0c4218287069e) (w 0x11745b8811d07be 0xfbc3268523091a 0x1a6a141c0030922 0xfbc14186c307be)) (q (w 0xa0e00184910c9a 0x24ca143c89d0e1d 0x3dc32583390be2 0x118c08088a0913b) (w 0x1b6419586309143 0x2c6e0c98853070a 0xb843a0883d13c1 0x9ec2f549e1814a)))) (q (q (q (w 0x159c46280b70b56 0xcf443288570526 0x1a140a489e1066a 0x10bc21a83dd096a) (w 0xefc0cd80f70dc6 0x21444f041498e92 0x289c3a049e1814a 0x97c51e85590a16)) (q (w 0xcd419e886510ae 0x1b8c3a4814913c2 0x5263a183bf01ee 0x17a40b7831506e9) (w 0x17b435d855b10ca 0x24541df87430292 0x1b8c224810108c6 0x66c44e870d01ee))) (q (q (w 0x10bc2f684b88293 0x21443bc83eb0e92 0x1a1433c86fd0e82 0x18c03e807f00ee) (w 0x227439c81490296 0x1c3436180f70336 0x1c7c560884a8293 0xaf458d86811072)) (q (w 0x12341a7888f0e52 0x66c143811d0922 0xa1e24686bf01ee 0xd3c58d83230709) (w 0x66c0d286c50cfa 0x23fa2acc18d034e 0xb843a986bb837a 0x12fc4d8484b814a))))) (q (q (q (q (w 0x215c51e88c5152e 0x212c19a833d10ce 0x118c1df86e701ee 0x16e40e783089097) (w 0x27861d7883b0613 0x1d6c48a87551096 0x1982513c4490bda 0x251405d896900ba)) (q (w 0x183c53684390ab6 0x18c011875b0296 0x278422d86951096 0xefc1e483c70eaa) (w 0xc224845d1142 0x289c25c842f026a 0x1be205dc89d01ee 0x26fc01183830f7e))) (q (q (w 0xecc4e981e90fbe 0x13c3268625078e 0xf2615e8b1b158e 0xd3c447872916ae) (w 0x47422480bb0c1f 0x19c40a48559050e 0xa0c246849110a6 0x17c452e40bb8006)) (q (w 0x1a5430786c48d2b 0xa1c2ac80bb0d7a 0x214c3388149023a 0xa0c001848d0892) (w 0x39c58540bb8922 0x192429341498346 0x2a140fb87188507 0x1c7c38b891110ca)))) (w 0x25fc17d85ed14ca 0xa0c4808803125e 0x148c35f80f70336 0x143c2c30db6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(5,2271793298505211346584496205070345),(9,119860593524869),(10,140202431103130),(12,119860593524871),(14,119860593524883),(15,85771705958532),(27,98967322140813),(44,13825794191),(45,126457663250575),(53,77076031587433920668647574),(57,56631426015279),(72,548888),(73,65894021054729772913016965),(76,8523374642),(78,508950742452011053),(82,1031427680908943508),(86,14647012061239258005510),(93,631404432838625272342401179700),(99,62128782958640),(105,38387896242225511091617836),(107,105007051849753),(135,8412530535465772695652),(143,391858251249393671),(164,1842020080780058649),(171,14966317111),(174,34088551882777),(178,32040223829836485148057604),(185,67077793128493),(194,508942496181723153),(195,9445881521099398504670),(209,47833118089236),(213,69823350931481),(214,222108194734179),(215,218259904036963),(216,213861857525859),(217,16108069005),(225,1315079681447600132),(226,1315106069726666756),(233,99517413433477),(235,8707908163811694452869),(237,604186074354943536044875022504),(238,972865490711109768),(239,1026919682631049348),(243,1324087980348203014),(244,1324114368627269638),(253,819750800968704134),(254,279808000481163905360227418156),(255,8523710524),(256,1035927981531652230),(259,69825297244231),(261,97311141642272),(263,1328598175166021636),(274,1769972931565568044),(278,67076987822125),(281,1148539964730384544),(283,32039744304576306618712068),(284,102266259734690),(294,69826572509246),(298,8855504636049311998088),(299,571992890495352854),(321,55315034747939072851026068),(323,9408839377326609596503),(333,72845455265533976401526924),(337,869296994543485073),(345,7248584802),(352,163425616602537183589726994436),(366,548917),(367,69824827367449),(368,103366241058964),(373,104465887043734),(388,1040457421158785193),(392,131398552535110),(396,1099002567986733211),(397,1153061707239088283),(407,32038895677780574549164076),(415,37387422310425),(417,103915929854108),(436,1148524020670759074),(439,69825297276990),(440,9408924972107942928520),(454,29138736037896),(462,80273342496835),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(474,10773353456489376153604),(477,13691822212),(478,15302434948),(484,273885225330175357786995390845713965154226369875591173),(488,12027736550504854511622),(490,8191327264457945718919),(492,117661570228358),(493,126457663250566),(495,123627312198280156283330585),(502,77380144857966262831538351),(503,224307486244930),(505,923326993851793540),(507,9445818464107209556113),(508,932334193106534532),(510,35738289143825),(511,986377388634980484),(512,7896134314484615553175),(513,119860593524899),(516,427876601364160532),(529,571992890830938160),(544,72845344589573134576918664),(550,14647138180723541983236),(553,1126021967331434643),(578,69826572509239),(579,7248289851),(583,1080924390957080656),(596,572024230267854903),(597,69826370871355),(609,140203907547343),(623,1062977070777794724),(626,247607957346947703477347958790),(635,131407277514886),(652,5838675988),(657,11275534423),(658,59926940778516),(660,32039744273048357226725380),(666,1639371844329701420),(671,131957301805228),(672,130307430383788),(682,13503521126143398363182),(683,13503584177088541343783),(694,1080995317645164718),(695,1144046262788145326),(707,6308945945),(722,124806717800596),(739,9003029041897000100023),(740,139654822838458),(741,490947890223923237),(763,1751936540138848260),(764,3911101595831300014098),(765,1751958533056086060),(766,1787965337157812228),(767,77380144857964065150337196),(768,1823994134176776196),(769,1842008532686258180),(770,59380406452244),(774,8560329705973257527431),(776,3252501),(777,3318037),(778,3318043),(780,3219749),(781,3252517),(783,3350821),(784,3186983),(786,3252519),(788,3350823),(789,14646976032994075500562),(790,213862125781058),(791,1783483730447679532),(792,1819512527466643500),(793,1842030525603495980),(797,216061149036610),(798,222658218803266),(799,53881573171255),(800,869295345343234198),(802,3252551),(804,1031424932129906845),(805,869294244422172825),(806,217710416478274),(807,1643872141999194156),(808,347129556975131640576322072719664191127704),(809,4132548098606896791568),(811,80273342496875),(813,92368775725188),(814,14026309640),(815,1026900988382969956),(816,864771401797632064),(817,1143994578694602878),(818,7248240693),(820,33853944816854226891718700),(823,14610325770565971460142),(825,1652879341253935148),(826,1080944183911415920),(827,963850593599782998),(828,819735405523927094),(831,657604719426961424),(836,62129789476881),(837,1040435979809554582),(842,9408708771837098868896),(846,923324245609709713),(852,100617462005910),(853,684627416702812184),(858,12818833495),(861,90717293420612),(868,1035908187637710950),(873,33853834010271402076274696),(876,4362461201),(878,12952928323),(880,1148550411701747919),(882,9408708772936140693657),(884,2271773491464582780496249394085892),(885,810728206269186100),(887,454900949786730532),(888,6778396717),(890,70126220951341722831732870),(894,1031423831812808851),(896,62129655373895),(897,8781695141208258961583),(899,9445881510650816422063),(905,2150098844208105591415719610859524),(910,8523595835),(916,47833118335026),(921,1148550411634647238),(925,131957301805245),(926,999919528296767623),(931,302089409809593247742749589554),(935,9445818464106941554893),(940,262473514684093787039980822578),(944,8855301951524280041616),(946,32989040254996),(947,972863841443692692),(948,6752269527285920596103),(950,1148522920622260288),(951,9408663734191759048854),(952,69823350931488),(954,62129185357841),(956,62129185497105),(960,77075773310498890396647488),(965,1783483730917580844),(969,4501275802401721557015),(973,5839142919),(975,12752183459),(977,35738154885152),(978,56631157776466),(979,846776247090651269),(980,8523595838),(981,8523595831),(982,6308945942),(983,32039412209134286223581230),(984,32989308690457),(985,32989040255001),(986,8449478080004806123673),(987,9408812373322977894598),(988,463909248217432086),(989,30240126795801),(990,1071984270166614182),(992,6778667028),(993,1153061708313116883),(994,8043501078399339872396),(995,67624126308374),(996,35737685082148),(997,34088551882774),(998,47832917008437),(999,9445881521099398504638),(1000,8523538487),(1001,60480052568134),(1002,201767497875522),(1003,1148539965267255456),(1004,8560329705973257527465),(1005,8523726942),(1006,572017632124526614),(1007,5839028244),(1008,8523726910),(1009,1148550411634647206),(1010,14647012062339038109705),(1011,69825297129527),(1012,869296994543542434),(1013,30240126828564),(1014,9445818439364976648352),(1015,105007722922016),(1016,3911061060685136248876),(1017,824256599686299783),(1018,846776247359185044),(1019,1035926876180766772),(1020,572019281996005438),(1021,1098981675453816980),(1022,105015844151461),(1023,8781695141206178586793),(1024,855784546259771542),(1025,1148522920622260386),(1026,810736453880905780),(1027,963858841211682880),(1028,127554691555464),(1029,116010759012502),(1030,4563820564),(1031,55529364168729),(1032,9445818439365110866080),(1033,10939973686),(1034,9371635123209427206198),(1035,571992890495352870),(1036,7969714102104837128325),(1037,33854018603831621241552942),(1038,262466864817223566395237875718),(1039,9445881521098123124919),(1040,73753330478608783041462468),(1041,32989040255012),(1042,454892702778163205),(1043,571992890495336480),(1044,463901001477644326),(1045,34088551882790),(1046,105014636109975),(1047,9224471039422762541239),(1048,7121258459652959781012),(1049,32040039493003984194674694),(1050,6644334612),(1051,69822679785510),(1052,1148550411030102161),(1053,125357211033664),(1054,1080989267109191734),(1055,633898146676441616215547707565),(1056,9445818464106941382829),(1057,67103278915734978603909144),(1058,1148555905367113890),(1059,1062977070777794597),(1060,4686022496003333521457),(1062,125356405727284),(1063,8892402627796626964589),(1064,125356539945014),(1066,1098981675453816996),(1067,1040433780048076967),(1068,30240126828569),(1069,62871263824369476659413128),(1070,9003042535651304448173),(1071,59380406452284),(1072,88512363921416),(1073,869298644079460514),(1074,851279847053607069),(1075,864795044452089920),(1076,6778650694),(1077,30238717452308),(1078,73753035317191154129543332),(1079,756695457309204614),(1080,1098977826827509908),(1081,29140413874201),(1082,98966515687445),(1083,9408924967160811716770),(1084,92368640614409),(1085,13221117972),(1086,69822679662617),(1087,69825297104947),(1088,32947139749148719183249454),(1089,869299192425062449),(1090,247715573369307155),(1091,100617461874751),(1092,60480052543575),(1093,30239925518361),(1094,1040437078246555702),(1095,47833118335014),(1096,105007051751446),(1097,30240126844950),(1098,972895731105652759),(1099,62870636653085369849487502),(1100,125355600781421),(1101,67623992074260),(1103,35737819324454),(1105,67077793030189),(1106,53199193175658590463164552),(1107,864795044384964763),(1108,77077802650513628523192454),(1109,869298643609600157),(1110,35737819324441),(1111,9003056068993060806820),(1112,35738154885145),(1113,8523538497),(1114,9445818464106941358256),(1115,117658684162199),(1116,77378373754332164943773841),(1117,77380661164111952100982929),(1118,1153027619291398207),(1119,32040297616812779986280454),(1120,139650863194285),(1121,1044962122512515238),(1122,631419243840446821342454792354),(1123,633897844481704544924962390160),(1124,122407539720160235898421252),(1125,120411020517574),(1126,972895730301067411),(1127,15089828501749569593365),(1128,869298092712820876),(1129,1153061709118365886),(1130,1148555358362935479),(1131,968389381894447254),(1132,77378373722804218773110941),(1133,810727105347854388),(1134,1026926273660190740),(1135,9445602257236074447005),(1136,109413689344135),(1137,103366240018453),(1138,1144046262788087982),(1139,4685972950910142726188),(1140,8892123361184792559752),(1141,569517707998579924663146971289),(1142,972869339471618183),(1143,8892199938873548357792),(1144,77380144655275139454468253),(1145,118209782243481),(1146,9445818452011172618400),(1147,1153054010255188128),(1148,1153041915627364512),(1149,67077793423420),(1150,34156176271745788752117806),(1151,62129185521700),(1152,9408663735841026490518),(1153,77378373745326065200660625),(1154,972865490711134341),(1155,9445863475360914858144),(1156,1085473625552068770),(1157,9408924972108614082722),(1158,1148524020133937318),(1159,103366240837765),(1161,968361891083763848),(1162,56630687973398),(1163,1044962122310688903),(1164,73753035317191151377784965),(1165,6375989316),(1166,8523538457),(1167,124807187701924),(1168,62126970511368),(1169,1026940575633997924),(1170,1148536666665304214),(1171,1085494519158849702),(1172,73752924623199418436657316),(1173,9445881516149850710161),(1174,69823350874137),(1175,77380661294713593589498018),(1176,1040432131183132807),(1177,77378373745324965554774164),(1178,1144019871287713966),(1179,1031423832416747653),(1180,131403921899695),(1181,100617462079638),(1182,73751596299995726747181233),(1183,60480052568102),(1184,76775792421428668772040852),(1185,1148536666665402518),(1187,572019282331623472),(1188,1035933473250533440),(1189,1324087980348203017),(1190,62129655119889),(1191,119860794368133),(1192,8892123365033083240584),(1193,56631627399206),(1194,56631627538470),(1195,1148524020133961878),(1196,631424986090448479849102540962),(1197,85772108734599),(1198,140751985180767),(1199,1153061708312854707),(1200,1071984270167023814),(1201,73753035317191152250495140),(1202,69823350833184),(1203,77380661380303427791585442),(1205,8560113501852780404871),(1206,8855473082259450224692),(1207,139653278580805),(1208,139650191073343),(1209,47833118335029),(1210,508942496181780497),(1211,63777589254200074196631684),(1212,1153054010657931471),(1213,9371914347487110922366),(1214,9408924972107674493094),(1216,6752319063033396625460),(1217,869299194304921649),(1218,9408924972110828724393),(1219,6493974569610130817105),(1220,1098981675319574661),(1221,3911083585280879411204),(1222,37387422310420),(1223,981897982156111924),(1224,69825297047577),(1225,7584178224),(1226,34088551628819),(1227,34088551653395),(1228,1040432131183288470),(1229,2147688467),(1230,55531914371117),(1231,572019281996062758),(1232,981897982156210240),(1233,62870636594536924620849285),(1234,69822679752751),(1235,1819482839713095684),(1236,130299712094288),(1237,122105418783589787358388268),(1238,76774722469722402436710526),(1239,34088551858201),(1240,62129185767492),(1241,15301746755),(1242,876604),(1243,69826572492860),(1244,69827176046639),(1245,77380661380308926557970608),(1246,77077913330981370322133154),(1247,30239858483222),(1248,56631627014151),(1249,56631627227183),(1250,140200685887542),(1251,30238717452296),(1252,999919528229519510),(1253,77380661380308928101482672),(1254,59380540940356),(1255,8523702366),(1256,126457663250599),(1258,69823350923296),(1259,4501496501875354517541),(1260,108312969494662),(1261,55529901105188),(1262,4362559520),(1263,14966317118),(1264,8523260552699412258880),(1265,62267022338551338585211014),(1266,7181475908),(1267,69826370846779),(1268,15053047628335000698926),(1269,5172633490890096238072543470485671),(1270,8892375605650314944687),(1271,981902380337037398),(1272,1148548762098712766),(1273,55530034888709),(1274,14905473675745324285998),(1275,7969961813278951940243),(1276,9408965499558397796542),(1277,32039412209135385533857836),(1278,8486358058452854882472),(1279,134153036538019),(1280,1130537659036631188),(1281,999917328869679127),(1282,70126220933327874010955926),(1283,869294244891959444),(1284,9445818439364976574609),(1285,70126220951332925597876358),(1286,77380661420845722727334094),(1287,968389929234120836),(1288,3800484178484821090336),(1289,1787957642321502212),(1290,83017490423858),(1291,463906499438460975),(1292,56631426162767),(1293,7084310912915574169664),(1294,13355319364),(1295,69521425955105635693084806),(1296,292766964148019217),(1297,855784546461147305),(1298,1148538315999994054),(1300,67077457584181),(1301,131407076188294),(1302,14966907031),(1303,5192928275058142236841507311394968),(1304,62129185521724),(1305,100066833457239),(1306,6778568712),(1307,8486475169637499846793),(1308,508962287794004021),(1309,8191327264458147291289),(1311,7969961822626344386713),(1312,6198795139783477764230),(1313,62129319985231),(1314,6308945975),(1315,1031427680909017236),(1316,972865490711117959),(1317,9445818439364506886301),(1318,73753367372096930460377261),(1319,756691059329900678),(1320,5903665252851260727429),(1321,815243902068105350),(1322,7969961814378463568008),(1323,8486358058453056209064),(1324,9408708777335999340706),(1325,32039412209129337481633796),(1327,62126970576913),(1328,76773910803985854223908885),(1329,77380661164111952570761376),(1330,1031423832416821381),(1331,9003096601389706879145),(1332,1148536116573946006),(1333,47833453879321),(1334,1153054010657841312),(1335,968373436022988947),(1336,122060287508561),(1337,12818833518),(1338,16040583295),(1339,62127776063527),(1340,99516742271076),(1341,9408879915220948369577),(1342,1153061706836664528),(1343,8892375604548789969060),(1344,35737819283488),(1345,1085493417432424617),(1346,7584145509),(1347,999919528296767638),(1348,35738289086496),(1349,69822679785497),(1350,1157557060596588736),(1351,1153061708514320574),(1352,8560329682331811217544),(1353,1153043564357755037),(1354,1031423831812767891),(1356,104465887043750),(1357,999917878962176135),(1358,73753035317191154062360708),(1359,1153043564894331033),(1360,17593863946257),(1361,14026326084),(1362,69826572509278),(1363,81917643235378),(1364,427876600894357521),(1365,549493036112338997),(1366,1148524020133838998),(1367,508942496182009901),(1368,1130525566757953671),(1369,981897982156013702),(1370,1031424932129833108),(1371,633902376256396109910159671456),(1372,14966317121),(1373,77378373745326065670439072),(1374,1031424932129874068),(1375,69823657410009289765077124),(1376,62126769553453),(1377,1144046262788145329),(1378,1031430430090764457),(1380,9408924972660920205478),(1381,77380661420835823968157760),(1382,10847149439983603335174),(1383,1040457421293019305),(1384,1842008535035191302),(1385,981897982155882520),(1386,792726454291046533),(1387,999917328065044630),(1388,999917328065290393),(1389,73752924623204367514050724),(1390,131957436235919),(1391,69826371051545),(1392,572017629976780822),(1393,14462751817976295047214),(1394,65289927183388373549236359),(1395,819738698689454101),(1396,1031423832416788613),(1397,131399223705680),(1398,6973648475517619568776),(1399,869295345343258793),(1400,6778798116),(1401,7969961829224420925593),(1402,968374537145360519),(1403,1148536115768516761),(1404,574474002033391384641664237702),(1405,55314923581026488618786836),(1406,59243416400319521383055493),(1407,104466155495590),(1408,35735805804552),(1409,15906414724),(1410,1004372544080191591),(1411,1153027620231053465),(1412,7969754636150751002757),(1414,47833118089224),(1415,6715376035289136283664),(1416,1080990362929848399),(1417,30830043577577798159613956),(1418,262463237744553761983627837444),(1419,1747451633954234372),(1420,262466864817246087142086918161),(1422,8523595841),(1423,8781695141205171814550),(1424,1071983720276615337),(1425,3911061060684800499718),(1426,67623992074276),(1427,32038674285319895036256262),(1428,3911061060682451566596),(1429,572013781216305199),(1430,999917878961954963),(1431,1044931881915957381),(1432,1153039716067057817),(1433,1067448230181314708),(1434,67103352950413652806238343),(1435,968389931113570457),(1436,77077839485464328715501702),(1437,38387305833825161634570293),(1438,572024230469533775),(1439,486444290596642869),(1440,69824827506767),(1441,454896551270432813),(1442,8560329705974398263431),(1443,19949194593124084025966596),(1444,13503521126143398363185),(1445,262469585490694581610711801860),(1446,968374537145335961),(1447,391847256133115929),(1448,69824827506713),(1449,8781690634857772146857),(1450,13691822229),(1452,2028404388097684947838993942331398),(1453,117661570228361),(1454,69823350833177),(1455,14905446628856040955950),(1456,3911101599679389376537),(1457,134152566628500),(1458,56631627382820),(1459,1071984270166999175),(1460,1080962876816883733),(1461,134702926586022),(1462,98966516727829),(1463,8560329690579557867686),(1465,3911061060685606133806),(1467,35738289086512),(1468,35738289045529),(1470,35737685065760),(1471,8191327264456335212694),(1472,37387757854740),(1473,55529699713049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720329,get4 s2720329 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720329 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c40189590ca1 0xb0c3fd82e10b46 0x15664018a228a4f 0x1b9c161833d10ce) (w 0xa843ba875a8c1f 0x192410887530502 0xbec029876d038e 0x3cc33081f105fe)) (q (w 0x1a1c30787a70a4e 0x1946161845d0dce 0x149c19e855910c9 0x22dc17f45278586) (w 0x19441434559836e 0x6840cf80bb091a 0x71c10582108ca3 0x14c17d83451006))) (q (q (w 0xb0c2ac813103e2 0x1aac0f882ff0417 0x3cc07d86510346 0x1234143852701ba) (w 0x117405d82c30ab2 0x17c45174527831a 0xfbc0a486c48ca3 0x19820a4c6c70d36)) (q (w 0x200c06882fb03e2 0x5bc17082531202 0x94e3d382c302ea 0xbec3b686491075) (w 0x3cc22d866103e2 0x183c3d3825301ba 0x149c16185590892 0x124414386510292)))) (q (q (q (w 0x94e22e848d0176 0xdcc40188650fe9 0x2194068816e8c1f 0xbec0f881eb0262) (w 0xb0c2ac860f05d6 0x5be0c9867a8263 0x71c108829f0416 0xbfc17d80531006)) (q (w 0x3ec0d186ab03e2 0x94c09880dd01e6 0x156432881490a4e 0xa1c161845d0922) (w 0x1b22098c48d0176 0x118c43287a7078e 0x40409081eb03e6 0xb0c30782eb05f6))) (q (q (w 0x261433a414981ee 0x217c48a852d0df6 0xbfc1d8831f0202 0x6dc0dd8a7905c2) (w 0x52400d8011036a 0x112407b819b0ed2 0x2bb417041498586 0x51c40181c70417)) (q (w 0x51e16182ff05f6 0x7840f989550d9d 0x2af4366814704a7 0x1fcc00f41478d7a) (w 0x51c07880f90286 0x1f410541438586 0x484401801f038e 0x1af416182ff05f6))))) (q (q (q (q (w 0x2af43b486cd04a6 0x7c09287f2828f 0x50c0a380f101f2 0x123414381310292) (w 0xfba05dc0bb0586 0x29ac20d864d07be 0x2ec39386a30263 0xccc19d8ab68287)) (q (w 0x1ca20a3c5f114c6 0x19c41a7888f0792 0x118c20d863d1696 0x1c9c105c11d0892) (w 0x1b7c38581470e4a 0x2ec0a186c10336 0x180c032813e8287 0x68c1f780e701c2))) (q (q (w 0x1a0c39284910216 0x1c9c0c6819f0342 0x1c942488b6080cb 0x1c9c3518065028e) (w 0x2ec36086df0e16 0x135c19581c280cb 0x2b3c396852d10be 0x118c01083bf0fee)) (q (w 0x94e38581011302 0x18c03f88db07d5 0x94e38582530296 0xfac3fb806306e1) (w 0x17b425c842f07ca 0x94e38582530e6a 0x118c1df8acf0fed 0xecc3cd8603022a)))) (q (q (q (w 0x12342248253109a 0x1b94392819b0e16 0x1c8c36f86c100ca 0x193430d83ef0286) (w 0x842129c0bb0e4e 0x16cc42681cb1252 0xc0417f88030b52 0x1bac1d781f100ee)) (q (w 0x3bc07a845b1302 0x94a143c6df01ba 0x1b0403282870922 0x50c391870b0892) (w 0xcb44fd40658176 0x233c3e6876506be 0x1e6c2fe40bb87de 0xb5c16d82bb005e))) (q (q (w 0xa8411c414388b6 0x1e7c0a34253852a 0x6840a3433386da 0x1a7c34d86a70793) (w 0x1466074851887bf 0xd4c58c452780ca 0x27741c283890cf6 0x1566048818d033e)) (q (w 0xefc1e78acf0d61 0x28e408d86af08c6 0x148c22484591066 0x156442181430d4a) (w 0x112422e864d0652 0x1a6c0488491091a 0x194291852707be 0x1b0c0a387388287)))))) (q (q (q (q (q (w 0x1c3a0a3c6e30e1a 0xf3e36d86bf0dca 0x51e361819b028d 0x69c293c19b0d89) (w 0x11243cd8ad08ab3 0x1d52328c1350122 0x20ec1e386e5959e 0xecc2fe46f9877e)) (q (w 0x1be423181150236 0x112419986510fbe 0x51c1e781350122 0xa74422411b8ab2) (w 0x2aec40f83990686 0x1af436285f106da 0xb3c32683ef0236 0x124409a809100ca))) (q (q (w 0x15640a383cf091a 0x1e6c419411b8286 0x180a1a1c1350892 0xb6c15d802f0f36) (w 0xfbc1a1845b05ae 0x24422483290922 0x1940a1811b026a 0xc24880ba8237)) (q (w 0x19408d80bb85da 0x298435d82e080cb 0x1b5c19c80dd08b2 0x16e40e788548237) (w 0x46c4b7845a8287 0x1c2447787a10892 0x1b5c19c81430342 0x194390874b0e6e)))) (q (q (q (w 0x84413788648237 0x205403e81cd0f4e 0x1c240f9899905f6 0x2b321a1c74b0586) (w 0xd0c3cb83c70982 0x3dc55e878f0f36 0x19345b086250d72 0x1cdc08d875d0922)) (q (w 0x1b5c3bb87210892 0x146408dc0650e96 0xefc56787968687 0x17f408a8463122a) (w 0x1e6c3bb83b312de 0x20cc22d45198892 0x124432685190f36 0x1ddc39084490686))) (q (q (w 0x46e08d80650e96 0x25bc0de88ff0f41 0x29417085f30f1e 0x3dc32583391266) (w 0x2ec39b43438336 0x1b5c390875d0686 0x1ddc08d81310d72 0x82c08d40bb80ca)) (q (w 0x19605d80650eee 0x7a035c80300d5 0x2ee009801d0032 0x1a9208dc07f0299) (w 0x4043d641318216 0x117c4f089488417 0x3cc07d86aa8687 0x1a6c30784918d36))))) (q (q (q (q (w 0xbac17f81f10216 0x204c29181310586 0x4c603287ad0202 0x19409885870d45) (w 0x1642098c065148a 0x14342ad8ac9040a 0x66c3a1842f0296 0xefc36183c707d6)) (q (w 0xf1c36742058bda 0x52616181491332 0x1d240a58435161d 0x1b0c10283eb0336) (w 0x66c14142058292 0x1c3435f89010507 0x11645a38023040a 0x13409a809101ba))) (q (q (w 0xa0a102c1011026 0x1c3435f890101ee 0x142c27f42839026 0x1d0c2d288650ace) (w 0x1b0c1e381cf014a 0x204c1df814910a2 0xb0c3f941498506 0x3e4361801f0a33)) (q (w 0xa0c0a480f701e2 0x404224820508b6 0xa043f74149823a 0x11240a4845e840b) (w 0xb2c37541498f5a 0x52c3fb807d1332 0x112439182870ed2 0x1b0408e819b0e16)))) (q (q (q (w 0x1eb4080845f0292 0x4c603281310892 0x17342d084cb0eb1 0x1fac16b845b08be) (w 0x116c15d85f88293 0x2d0a141c44905ae 0x42c1ef4287864e 0xf7e29180650f5a)) (q (w 0x2f4291c0eb0a51 0x13416e83290506 0x1943d6844908be 0x8da1efc13107be) (w 0x117c09a80910782 0x3ac07180650892 0x266211bc3df0262 0x1be422f45298596))) (q (q (w 0xf3c199844908b6 0xe622c3c559028e 0x16962f8836d053a 0x1ac2d285870d89) (w 0x51c1e7820b1026 0x8dc1ef80650ab2 0x51c15b8148828f 0x24409880650892)) (q (w 0x51e11b83df026a 0x5260cd81a50cf9 0xca414180e30a45 0x82e02681350122) (w 0x117a11bc0191565 0xf7c0a387ad0416 0x4c603284490262 0x1e5a0a3c3670471))))))) (q (q (q (q (q (q (w 0x82e16189990f4a 0x404105811d0e95 0x19422487370f5a 0x217a08ec1310e42) (w 0x1e84296820b967e 0x25bc2d987d90a1a 0x1e5c56789990f1e 0x1c8422483bf078e)) (q (w 0xa0e224874b08be 0x47c3bb80eb1651 0xa0c22f83c1022e 0x4743d681010892) (w 0x116a08fc13100ca 0x45c22f811f0bf2 0x4043bb84490506 0x4c4032811d0f5a))) (q (q (w 0x45e161899880cb 0x4761a68285070d 0x47e4cc85b30fb1 0xadc098c32905ad) (w 0xf0613381e88507 0x28ca1e7c49300c9 0x1eb41a2810105d6 0x1942de83cf0bb2)) (q (w 0x7cc17d43df8e16 0x42c17586a48a47 0x1eb408087a9068a 0x161e1e78a4500ca) (w 0x117c1cf81150bf1 0x11243d6845b0892 0x161c48e86a2822b 0x17cc525458780ca)))) (q (q (q (w 0x51e1b581468b4b 0x161a325c0dd0229 0x8241c84651834e 0x24844fa420985c2) (w 0x11641e386bb8c7a 0x9ac10483390cfa 0x1f6c031807f083a 0xd14080814b08be)) (q (w 0x11243d481150f5a 0x194409a809100ca 0x192c1ef8587079e 0x149c2c34209879e) (w 0x10d42aa45278412 0x9ac33883eb0d0e 0x18f4031807f078e 0x52c22f8b410fb6))) (q (q (w 0x4543d6810108b2 0x4d404884490f52 0xf7c2c38065079e 0x116a293c2090a4e) (w 0x149c06e84490686 0x8261e783df0412 0x1f6c13584590d75 0x4d404887a9022a)) (q (w 0xf1c0328b410b0e 0x1a0c1e7844908be 0x4040a5806300fe 0x161c1e788050f5a) (w 0xf3c325820907be 0x8261d98b28822b 0x45603288b30229 0xd0e07080e70c05))))) (q (q (q (q (w 0x85a1e3c54d0bad 0x1d1a0fac1f50a16 0xf7e1d084490b7a 0x149e56788e51641) (w 0x15562eb8b490705 0x23c22c3c4390971 0x26e41c1464b8be6 0x17e415d83de8ca3)) (q (w 0x15ea1efc3b1073e 0x2c8c22d45f98a9a 0x1343ed841d07be 0x1eb422482dd08be) (w 0x1961e7811500ca 0x71208ac50d023d 0x260c4c9411f8486 0x7cc2778790879f))) (q (q (w 0xf7e28f851d03c2 0x116c3c480dd148d 0xc243c4445f93ca 0x147444487910762) (w 0xebc032871b0a3e 0x146c2e8831f08be 0x14842d082b50e62 0x117e032851f0892)) (q (w 0x175c3cc8345079d 0x24340d0879d0c96 0x1b4418f83290eae 0x148437f851b0ba2) (w 0x1d1438d83df0a3a 0x14842d082b5056e 0x194224845f0a3e 0x236414888aa80cb)))) (q (q (q (w 0x1bd428143cf9576 0x1126472850087bf 0x10222fc8e10a05 0x200a020c4df0366) (w 0x19c617d82110496 0xcba107c20f1295 0x2bbc43146bb848e 0x3409280fc8deb)) (q (w 0x1ad417d40fd8192 0x1bd616186f48df3 0x14023a3cb5b0431 0x18a41f747598abe) (w 0x1db60ce83908ed3 0xb820fac91703e9 0x17e23cdc0f710ca 0xd0c1f747a59372))) (q (q (w 0x137401e8b028f5b 0x16642eb47bf89c2 0x1f7e13485d68f9b 0x1fbe2bf84190af5) (w 0xf3a3f9c3bb1041 0x10bc50e47f58342 0x4fc0378682902b 0x194240fc18d033e)) (q (w 0x64409d465186aa 0x17e614285f89067 0xf62421c0690279 0x258c10a484b8aca) (w 0x18740e248538396 0x223e017898c9113 0x80244ec8e10751 0x152c3f848a184da)))))) (q (q (q (q (q (w 0x233e2858a90916f 0x236e21782810af9 0x14d2265c4cb08b5 0xe3c57f464f8c9e) (w 0x17f43c5438f8fd2 0x24462148b5a91e3 0x24760da81b70425 0x712490c1e51629)) (q (w 0x24a616b82d9064e 0x24ce14f82930471 0x26aa304c6190c11 0x108425c4945868e) (w 0x16742764949884e 0x256606482fe92ab 0x140a104c39f0411 0x1fa410c439f80ba))) (q (q (w 0x159c28048099012 0x25a6139870292c7 0x2472224c4490a05 0x47c3d9491d8552) (w 0x15a43a3411f90b2 0x149c59081f312d2 0x215c4b147478fb2 0x57c24548598472)) (q (w 0x239a4b1c5a70b46 0xd2e2ec85d50696 0x2e40588271055d 0x25a615c87f08bab) (w 0x1c0a4b7c28516bd 0x151c0fe497f8ace 0x260e25189c883fb 0x24aa4c2c2c315d1)))) (q (q (q (w 0x684199492b8bda 0x262e1d1898a8667 0x192a1c5c38b1279 0x146c47e464b8342) (w 0x7f628e81fc927b 0x2572414c1e31051 0x82422d495d831a 0x26ae03781409333)) (q (w 0x16bc18149c9832a 0x278620283ba93a7 0x21624fac3510e19 0x14024fdc253107e) (w 0x6dc0dd87090ab6 0x16cc16488589447 0x7cc40182fb144f 0x28ce13e8526945f))) (q (q (w 0x87610e832109c9 0xbfa2afc55f0b21 0x8e251ec1b9036e 0x25bc1c34a4583ee) (w 0x9bc11c496f870a 0x292e0f98af8948f 0x1f661d683a90fb1 0xb5a519ca331641)) (q (w 0x8f41c44a5d8572 0x19ba530c32705b6 0x11943ee844d083a 0xb7e16f8724889b) (w 0x1f74230826b06dd 0x654550436f889a 0x1186144878a889b 0x1a02337c4530039))))) (q (q (q (q (w 0x48429447dd8516 0x1d8646087608a53 0xde2460c63313d1 0x61a4f4c2270456) (w 0x2cc3404a638936 0x29ae20183aa8167 0x2452548c0dd0279 0x18c2394c7290b3e)) (q (w 0x7e417d491586b6 0x27fe4ff86de952f 0xe241c282891289 0x273e4e7879c9543) (w 0x842448c1e11121 0x2ade33f8ab3854e 0x17f2372c6e50e71 0xd1c45f4abb808e))) (q (q (w 0x2b1e3e582f5069a 0x123e28d851d091d 0x136a042c08502e9 0x9c26b4ae99352) (w 0x101426d4aed804a 0x69425a4aef880e 0x27ce03689f295f3 0xf9a10ec2b90439)) (q (w 0x4443944aff80da 0x1ca60f98a988223 0x18d2139c2730429 0x1c82581c28f0bf6) (w 0xd6c2ec49f593ea 0x10a42b64b0b8b82 0x11fc13c84fd161f 0x179c2f485ad13a6)))) (q (q (q (w 0xa4c452821093a7 0x4404481cd0f36 0x8e2452c07f032e 0x17144f684ff107e) (w 0x242c2f285ab0b86 0x20fe1b685ef0ab6 0x6a41cb831f1369 0xdb421a86930be2)) (q (w 0x1e644c9848f0502 0x2792349c7450f3a 0x67c25c49e58762 0x1c1c431839293db) (w 0xdb434985ef1216 0x1d143ce87910dfe 0x73433882e08e0f 0x1c6c485c2c303e6))) (q (q (w 0x2c6609f80dd00c6 0x2c6e3c881170e35 0x1bfc349850d107d 0x1a4e3c887450f3a) (w 0x1a4c591ca290ead 0x1a4e290851b0e36 0x195c0c88b190275 0x4a4095812d0d66)) (q (w 0x1c1c58d87570202 0x1d1437f86930e62 0x1a4e3c8879d0efe 0x1c1e28f851d09d9) (w 0x2c6624f8477077e 0x11cc5bf81e109e9 0x127c28f851d077e 0x3a402482c089eb)))))))) (q (q (q (q (q (q (q (w 0x16844cd813b027e 0x4b432b80210e0e 0x64427a89250202 0x16b422388d50eae) (w 0x88c2908b2d1632 0x127c3a2876b0a3e 0xb06234880a8447 0x4ec09f80e7041d)) (q (w 0x266c160847f0202 0xefc1e581e10322 0x147411084ed09de 0x83e3a2876b0a3e) (w 0x89c4fe83c90da1 0x23542f885af125e 0x88c107875706da 0x139c3a286ff093e))) (q (q (w 0x1acc3bf879d0d26 0x2bdc27a8942841f 0x1a4c10781290902 0x83e3bf87450f3a) (w 0x11e2111cb230e61 0xbf42da848d0902 0xb062e989cf0252 0x148416083450bad)) (q (w 0x1e22160c7450a3a 0x114451b446993ca 0x1a4e2ae896089eb 0x11da383c5f31525) (w 0x604204476b8b4e 0x1acc497c0e90813 0xb063bf820f0582 0x4b432b8a6508d1)))) (q (q (q (w 0x1cc416188870256 0x1f843ed86d10582 0x83c3a2877f0a3a 0x80e1018392841f) (w 0x28a2160c44708fd 0x24459448878a56 0x27960948302939f 0x140427f806103f5)) (q (w 0x2c6654d83da93fb 0xfa258dc0e90281 0x1cb2501c13f1406 0x1a1a591c84d0c0a) (w 0xc0a59fc191031e 0x21e40a04b4180c2 0x2d1e1d889cc9687 0x19f25a5c18f0275))) (q (q (w 0x29125abc13b031e 0x29162628507036e 0x1bca5adc365078d 0x16c42834b6191e6) (w 0x16c423b4b7188ee 0x108400c83da96eb 0x2e161b182f696f7 0x2e1e2b283d309fd)) (q (w 0x2e26298852d09c9 0x2e2e09f80230275 0x9bc16487e906ed 0x852137c30105fe) (w 0x2e360e884e1006a 0x1f8e39980610fc5 0x4fc023804909e1 0x4ac06d44f19382))))) (q (q (q (q (w 0xe1a5c7c4510596 0x11c58a49bf937e 0xbdc5c5813f057a 0x26fe4cb89bf05e6) (w 0x11da5c5c5b508ed 0x12d25c8c3a90756 0x24ac221866313be 0x1943a84b938902)) (q (w 0x1a2c13e8b1e972b 0x8425cbc22703ee 0xd412a4b998392 0x166444384de84ab) (w 0xca416d82d7037a 0x25ac03e87d8910f 0x25ae29481f3042e 0x2e6e0dd81b70a0d))) (q (q (w 0x12ea5cec0650de5 0xd3c33c44bb8902 0x6c5cfc34513ca 0x6dc00b80110372) (w 0x14fc26f86f69743 0x10bc21f89e110d2 0x127c24081a5096a 0x23941df81b50452)) (q (w 0x1a2433f8503045e 0x6ec28085430e0a 0x5c008801b036e 0x150c5d087e11446) (w 0x1bec0db81bb0a02 0x6dc00b83de91cb 0x1bec33088e50376 0xf7e00d80170022)))) (q (q (q (w 0x2e7a472c50b0cb5 0x2e7433081b70372 0x2e7e00d80170022 0x2e8643488e50ded) (w 0x12dc25a85850be9 0x123435e84810336 0x2e822c2c5d30f52 0x16145ce4ba1885e)) (q (w 0x12d22c2cb9f07be 0x127c240819b1742 0xefc00b80110036 0x4400d801f1736) (w 0x2e742c28663002e 0x6c00b80110df6 0x10fc25a458587be 0x100c344867f0292))) (q (q (w 0x1594512849f0e0a 0x5c008801b0ab6 0x19e25cdc4810a86 0x1f841a2835113ca) (w 0x5c00881b90036 0x2e6c33149e5836e 0x5c008801b13ca 0xd4457049e58a86)) (q (w 0x444f286609737 0x161400b84f70036 0xf7e5ce86fb07be 0x13de50c83c307c9) (w 0x2d8c36f45858fe2 0x1b7c07b801e93cb 0x286600d80170022 0xe145cfc1930cfd)))))) (q (q (q (q (q (w 0x18f40cd89451726 0xec433a853309ee 0xc7c1a08a85168e 0x8d40da822905c2) (w 0xf7c26086ff0dda 0x5c008801b0cc2 0x28644f285b90cbe 0x4400d86770cf2)) (q (w 0x1a7c36f8065002e 0x19433b869f11e6 0xd0600b801b0022 0xa3a1efc41b0fe1) (w 0x27960c986398c72 0xbcc36d81010235 0x19fc240876501ba 0xd3c1c2818d0326))) (q (q (w 0x19e415b86610cee 0x4434f806516c2 0x46e1a0801b002e 0x46a056c0e30159) (w 0x6c33083410652 0x13ca08dc0170022 0x12da1a0c1e50796 0x12042f88a19893e)) (q (w 0x46c34f8b61834e 0x2e8603286771727 0x12da5d1c42107b5 0x19d424081a70be6) (w 0xd8c3d5824d091a 0x19433b88f30cf2 0x5c008869f0236 0x16e44ff4ba58036)))) (q (q (q (w 0x2e945c98662974f 0x6c00880650cee 0x120450c4b93802e 0x6c0088ba09433) (w 0x12543ed4ba1802e 0x17c424f84ba974b 0x6ec0da88ae8977 0x2ea608489be915f)) (q (w 0x2eae26e88af0a7d 0x2eaa575caeb0a0d 0x8a60dd81b50452 0xb5a5d5c12f08fd) (w 0x7a5d6c5990b9a 0x2ebe00b801b0022 0x2ec629683b110bd 0x19e408083450605))) (q (q (w 0x644458813b070a 0x2ed6218898a9767 0x440db81b91765 0xe225d9c0170036) (w 0x29e25dbc28b032a 0x29e65d88bb301ba 0xce45d88ba70ded 0x2ebc1678a790dce)) (q (w 0xc7c1678ba694f3 0x2bb458a4ba794f2 0x50408e810d020a 0x64437f86ed0276) (w 0x2bb6296832b0646 0x6ec0db85170a01 0x204c08088328377 0x198417080dd15da))))) (q (q (q (q (w 0x4432f831f036a 0x6ea576c0170036 0x1bec031818f156e 0x151409e813b0a86) (w 0x1c241a281010bae 0x15c44868b6b147a 0x440db81b50372 0x2aca0ddc0170036)) (q (w 0x196c559c1b7036a 0x4ec031818f0cfe 0x4433c8109027a 0x17340dd801b002e) (w 0x6d44ff82e101ba 0x6ee576831f059e 0xd8c38485f111a5 0x6ea2e6c9af068a))) (q (q (w 0x281a0ddca79174e 0x6d434f811b01ee 0x108a0ddcbaf0376 0x108e2de83511092) (w 0x23fa424c94907b1 0x2ec42cd87c105a6 0x234e1d882d39362 0x6c00881bb0dd6)) (q (w 0x120434f4949802e 0x1af40d084b70b9a 0x142c15b82290b46 0x196c2f8849f138a) (w 0x1bac2b889490dee 0x4403286770376 0x11fa114c0170036 0xd142d685e9161e)))) (q (q (q (w 0x8bc09789af0b9a 0x2e4c09a85f1093e 0x5c008801b0d92 0x1bac2b882b705da) (w 0x4403286770376 0x8a44e280170036 0x3a41948bb28453 0x1bac11486610236)) (q (w 0x5c00d80110376 0x44c59d881c8453 0xd8c24a87cb0232 0xadc37f86ed0f56) (w 0x1a7c47986790e12 0x19433b81bb0dd6 0x5c00d80110452 0x8a43848a8b0b9b))) (q (q (w 0x6c00881bb0dd6 0x63c4d546bd802e 0x6ec37580e911e7 0x5c00d80110b9a) (w 0x18c55986da9293 0x19fc4098101027a 0x1bac07486bd1292 0x6c00885cd0376)) (q (w 0x102455245cd802e 0x24b43304409849a 0x6ec37582290e12 0x6c00885cd0236) (w 0x64435541bb802e 0xeac1d484770902 0x1f9c33c42298376 0x12042e6c47b0252))))))) (q (q (q (q (q (q (w 0x127c331819115a6 0xea41ff8229091a 0x6ec1d583f307f2 0x2a8419589448453) (w 0x197c54286c88d7b 0x1af433c8abd0e52 0x1bac06e8657068a 0x1a4300865b01d2)) (q (w 0x4ec07080e7027e 0x8a41d58a690202 0x127c5c884810d56 0x1af61ce81bb0752) (w 0xa2414283230c5d 0x17f435e8387070a 0x384073813f00d2 0x40424086ab0276))) (q (q (w 0x195c24f8a691722 0x6ec1d583a9073a 0xa245d446bd8452 0xe7432b8351070e) (w 0x1c2635e86630452 0x176c364854316a5 0x6ec1d483ad0ff2 0x1a459448138cb6)) (q (w 0x4ec09f80e101ce 0x123423f8101092a 0xeac1d4839d0cae 0x1af433182290376) (w 0x8a41ab88128453 0x1c2433c86bd0cc6 0x8a42408ad28453 0x6ec1ff83f907e6)))) (q (q (q (w 0xeac1d485cc8e13 0x8a456986bd0cc6 0x6ec1ff83f907e6 0x2e422e6c48d0e12) (w 0x2b4c2e686bd8902 0xffc1fc83f30452 0xd8c33c42298376 0x11ea384c1290b9b)) (q (w 0x1c240dd83ab0752 0x39c30047098902 0x9e42b7481381c2 0x196a13cc50309fe) (w 0x27162e6894983e6 0x18c09f81810fb5 0x196c40082110202 0x150c38486ab068a))) (q (q (w 0x239416781df1586 0x141c2b7822704f2 0x174c1d683a9138a 0x17342b881bb07f2) (w 0x1bac39485cc9003 0x239428b83451002 0xea41d6857104f2 0x9e62e981bb07f2)) (q (w 0x1fa4271873b0721 0x2a144918ac5039e 0x1f6c2468b910962 0xd141d383ad0ae2) (w 0x196c13c86c90a8a 0xffc1fc82291342 0x197a400c1bb07e6 0x2004472c5b9150a))))) (q (q (q (q (w 0x1b22400c2790d92 0x2152472c27911ca 0xb0c37a82fb0406 0x196c40088e50b9a) (w 0xffc1fc82291342 0x80e1a281bb07e6 0x1aac2e6c92f0fb5 0x9e436485450e12)) (q (w 0x1732101c2030dd6 0x252409742798a8a 0x1b2428386bd08fe 0x12342eb824d0a86) (w 0xea41d685bd0f52 0x80e10181bb0756 0x80c2e6c49f0cc5 0x2ec199865a8d7b))) (q (q (w 0x8a44d08481025e 0x11fc1f983ff07f2 0xeac1d486bd08ee 0x2ee10186630376) (w 0x2ec101c06513dd 0x6ec1ff83f307f2 0x82e1d8820a8d7b 0x141c27f81f30a2d)) (q (w 0x200624c8a9a8e13 0x170c2e289fb09fd 0x61c2ad850d0b56 0x7c410848e58bda) (w 0x31c2a587da9293 0xb5c07581c4818f 0x19da4e2c2b905aa 0x14624fdc0f101f2)))) (q (q (q (w 0x49433b4519824a 0x1f433b49ff8242 0x1cc5084a0780ee 0xf4c3494a118982) (w 0xa5e14b88aa8d27 0x8e253cc59911f5 0x26b2550c6410592 0xe7c50549ad8256)) (q (w 0x91c1208388873f 0x1a4086813e9417 0x202416485229567 0xadc3e4480983e6) (w 0x5b445381748f93 0x229e24c8a8682db 0xea255bc2a90425 0x272a01dc03b019a))) (q (q (w 0x10ec4c74ac58bda 0xfd40494ad3887e 0x9fe13f80a28127 0x1caa1bcc30f06f1) (w 0x231c2f24aed80ca 0x2c3e2188578918f 0x12dc594c19b0d81 0x28260ce8a0896a7)) (q (w 0x2e9e21c843d131d 0x1fc25d4c3cb07cd 0x102c12a4baf86ba 0x9560e884dd09c2) (w 0xe5a5d9c06d07d5 0xa5c4814bb99156 0xb3406d429791b2 0x289439e83da81b7)))))) (q (q (q (q (q (w 0x9fe216827e859b 0x10b603680690bf9 0x1f8246cc48115d9 0x1f0c3db4bbb86c6) (w 0x4ea210c4250842 0x21d60c6810910ea 0x166c23b83bf09d9 0x13c5934bbd888e)) (q (w 0x2f061a78722977f 0xf42349c5090d25 0x2f0e1f283eb0092 0x2d124d1c07b1345) (w 0x11ea5a2c4c50a16 0x4ac17f4bc587ae 0x17cc1fb4bc78596 0x90c26b42ad855a))) (q (q (w 0x216e0d4885a87ef 0x1c8a5e4c1f30429 0x170c5064bcb8212 0x2f3e216813e979b) (w 0x12d25e8c23f137d 0x10b43264bd3833e 0x11ae23585ea97ab 0x66c00780f50125)) (q (w 0x270c2788b1497af 0x10341dd49c38982 0x14b4591440d8072 0x14b43024b158e5a) (w 0x220c0ff46058762 0x92c5234883928e 0x28b41814a47861e 0x14340f987bd0a0a)))) (q (q (q (w 0x2f6643c813c9647 0x27e61ec842713f1 0x23c6081810711e1 0x2f6e08181070bf9) (w 0x2f761a983490bf5 0x1c0c13ec27d0605 0xc3c3fd4bdf83ee 0x2f8406a82ea97c3)) (q (w 0xbaa06ac5b9019e 0xc4c18b87fb0192 0xb0c26280d50b6e 0x96442a40d58b72) (w 0x7dc11c81d509ba 0x35400d85b9098a 0xc4c16189588627 0x137412c82e892b3))) (q (q (w 0x8e25f0c5b903aa 0x14044ac8be11272 0x131400d80d50626 0x1efc49b40d58586) (w 0x1f82189c5b903b2 0x7e422f495986ae 0x196a22fc2c3098a 0xc4c06a845f0fb2)) (q (w 0x293206ac2c3098a 0x1af433a43138b72 0x18361eb860c88bf 0x440da88af1539) (w 0x3562dc84c501aa 0x172233ac1bb0e09 0xfd418b853d1006 0x1424285871e862f))))) (q (q (q (q (w 0x2f1c05d4a4d81aa 0x35427d8a988177 0x119c23884b29533 0xc5c40185b70bea) (w 0xb0c262853d080e 0x35428486750b72 0xee427143179532 0xc5c05d85b903b2)) (q (w 0xf5c06a84fb098a 0x25412e40bb949a 0x227443181d50a7a 0xdac0a3838b178e) (w 0x2a6405d85b90586 0x35427d85090cea 0xf439d84e2812b 0x22740ec89371312))) (q (q (w 0x16e416184c5178e 0x35427d85090cea 0x218425c403d812a 0x1c5204ac42f07c6) (w 0x35428580bb80ca 0x7dc13e403d807a 0x19d41618239148a 0x7de01e80d50a12)) (q (w 0x218c13ec9391489 0xb0c3fd88710662 0x35428486750b72 0x142c3874317807a) (w 0x75456d438b81aa 0x218c42e44078b72 0x24c2233c5b9028e 0x24e42334471824a)))) (q (q (q (w 0x142433a82c3152e 0x13140fc850701aa 0x24ec23344fb807a 0x354284867505d6) (w 0x218c19b827c8a7b 0x32422f89890662 0xb0c18b84fb0a7a 0x35428486750b72)) (q (w 0x4b449840c9807a 0x122453485c884fb 0x11445c785b70632 0x2614238845e862f) (w 0xc6606a85090586 0xcc619a833d03ed 0xb0c262812b062d 0x250218bc03d0b72))) (q (q (w 0x11c616188710ede 0x13e40fc849f1151 0xb0c0fb88030606 0x35428486750a16) (w 0x142c19886be83ef 0x29d4181433181aa 0x7dc0fc87210a0e 0xba40ec81d508be)) (q (w 0x16e416184c50662 0x1c5418b803d0a12 0x75606a80650a16 0x10b41c484610709) (w 0xba409f899b063e 0x4b422f81d90322 0xc6435081d50202 0x83c3888715062e))))))))) (q (q (q (q (q (q (q (q (w 0x16e416182ed00ca 0x3542858a4d0a12 0xc5e078831883ab 0x16dc203844710f5) (w 0x7dc2b285df046e 0xd143f087211306 0x7e428383030a86 0x19438a86bf14a6)) (q (w 0xf42dc82c3098a 0x75406e80d50a16 0x40441986a0807b 0x75406e8317007a) (w 0xe2a01ec0d50a16 0x3ec22f40c98192 0xf406440d581e6 0x3262fc87f0807b))) (q (q (w 0x9942ba841f1035 0x26d41c185d90bae 0x75619485bd1452 0x1aea0fbc2c90ff9) (w 0x1f542aa41f9860a 0x1f843d4841f0b7a 0xefc1ee8aea862f 0x13442cd84bf08c6)) (q (w 0x2394387431989ae 0x1b6a198c6e70eb6 0x1bec1c5ca230a1a 0x1c142e9838a880f) (w 0xf0c440438b8376 0x18c37b8a35168e 0xaa455b82110a1e 0xbdc15e81e30db6)))) (q (q (q (w 0x6d41c586fb135e 0x6ec38286ff036e 0xc1a28ba10212 0xe2e1b4836d0dc6) (w 0x6ec38285d3080d 0x254c2ab87d2880f 0x10b421b83ea88c3 0xd0c4e487c10896)) (q (w 0x195433684610796 0x13dc32683ef0c76 0x27b2230c3b10982 0x19fc00f84638886) (w 0x4400d849f1392 0x12260dd8705002e 0x65424f88390cfd 0xba418f8385031a))) (q (q (w 0x37407486df0b72 0x440dc801b0912 0x1bdc38281b5002e 0x1bfc0dd840708c2) (w 0x20e20dcc5d30dda 0x118624f8407833e 0x1c141a285ed0371 0x46c3738b9d0376)) (q (w 0xbcc1e082f48373 0x204c22587c08377 0x1b430b861d0bee 0x278c46643c180d2) (w 0x175a244caf50256 0x404534873702fa 0x165c2238141027a 0x8ca27ccaed08b6))))) (q (q (q (q (w 0x13e42a28737093e 0x13e63518aed0352 0x13e439281910281 0xf8421783bf0d46) (w 0x1eb421a868307ba 0xf2c35187270e62 0xc442f544f98786 0x19ca188c5bb0b2a)) (q (w 0x174227dcb49134a 0x90619583830482 0x19d229eca230ce9 0x4a44ff4555923a) (w 0xee0da803a8aaf 0x200225dc1a70975 0x129421045b7889e 0x119e1b584668843))) (q (q (w 0x2b92049c00f0125 0x146c0fc45c9824a 0x177e28e88c083f3 0x11c2336c0111215) (w 0x28f4137447196c6 0x2c413880a284df 0x9440ba42718172 0x5b201bc03702da)) (q (w 0x88a128c1b31666 0x9b44fe42238a36 0x298a2c6c58d0a02 0x26fa339c5ed0b86) (w 0x1afa35dc1910656 0x200c4b346ed8336 0x1bfe1958a208def 0x1402382c54315bd)))) (q (q (q (w 0x1eb62d5884504da 0x14023eac5f11525 0x117a3fdc5e91122 0xf438548018026) (w 0x91441148338e1a 0x19e242ec32d03fe 0x21861d483ab15e6 0x21c621e84391245)) (q (w 0x50409f810d0685 0x180c1a1888490f7 0x21ee43d806d00d2 0x220604b853b0821) (w 0x1352442c23d09a1 0xc1417944d58a5a 0x3e41704307860e 0x22a604681709123))) (q (q (w 0xa6a460c49f1535 0x127425a429b8886 0x2ac450f490b8876 0x81a48ec5ad07e2) (w 0x105c3ed42078836 0x299c11c44198832 0xff619483fc9263 0x24c62d982c91261)) (q (w 0xabe1158231055d 0x24e6133826b09e5 0x2ea24a0c2b71429 0x13dc326898b085a) (w 0x2c643b549538896 0x265c18585a09313 0x17ec2fb82bd0182 0xac12283b50c2e)))))) (q (q (q (q (q (w 0x3062608b65139a 0xac2185ca331011 0xe5412588c7120e 0x272a158c36d0732) (w 0x3c444e48098bde 0x2802463c2c301f2 0x11444a149078b46 0x15024d2c4810246)) (q (w 0x7fa12dc25b081e 0x232a207c533133a 0x1f5a4cec98f07b6 0x178a3ebc725100a) (w 0x169c4c449cb8b46 0x10ec2db899c9313 0x18c24cecad3087e 0x109c24449e39026))) (q (q (w 0x2bd437588cd165a 0x122612a86ea884f 0x7cc28687050f79 0x1c2c39a81f30df2) (w 0xc2c48b8a4a8df3 0xe42185c4c50a16 0x6843fa838f0d6a 0x1cb447d831f0d82)) (q (w 0x16f422e86df0616 0xb7c0f985710e6e 0xb7e38587370df2 0x2cf432682431425) (w 0x14b447d88ff01ce 0x1c9c39885bd0c0a 0x2f1c244430b8762 0x142c5198b4516d6)))) (q (q (q (w 0x7cc185872d098a 0x1cdc16f872b0e6a 0x10bc42784ce871f 0x12265ae83e50502) (w 0x2c7c597846f084d 0x213424487250552 0x1ffc3de84bf077e 0x131c28681f30a02)) (q (w 0x4b41eb8114884f 0xaa45e38b2f0dd6 0x256208ac50d03e6 0x1c9421384898a86) (w 0x29cc1814427822a 0x1be62d489308d6b 0x109c39684891641 0x1cac1c781150e4a))) (q (q (w 0x456385873705be 0xb7e1e9849d15b1 0x1bac03e8ad502a1 0x4a451f826f07ae) (w 0x236438581f30a52 0x45657681150d46 0x9be28581cb12d5 0xe3e38485e108fd)) (q (w 0x7243758aed07ae 0x109e36f826f022a 0x1a0c03f89330421 0x9bc39684270ef2) (w 0x202c18086df00d6 0xb2c2d98aad0e4a 0xbfc4be87350592 0x2e62213c1f3022a))))) (q (q (q (q (w 0xe3c1eb86eb00f6 0xa04145868315da 0x202c36f806b070e 0xc041a282cb0b66) (w 0x109c35181910e6a 0xbfc4be8aad0e4a 0x1baa1c7c1f3022a 0x142c12a81cb03ea)) (q (w 0x16cc165897d071e 0x1b7c17f806b0b52 0x75a035c1f3022a 0xa7c1278081006a) (w 0x72c1378213119e 0x2b3c285805f145e 0x113439241d783e6 0x21341f541f5853a))) (q (q (w 0x1ac0eb8735086a 0x84c28681150dbe 0x1ec351868303ea 0x4040f9806300fa) (w 0x1dd434141f580d6 0x84439a8281053e 0x75c39681f306e2 0x95636f811500d6)) (q (w 0xb2c4868b010e49 0x260437586a304df 0x954031805303ea 0x454035810103e6) (w 0x14c13786ea83eb 0x2604351810100c6 0x1cac296831884ab 0x2f1c096822884df)))) (q (q (q (w 0x9ba114c10104de 0x29ec16586eb025a 0xdc439a82290e4a 0x7d40de81c904aa) (w 0x75c396810103e6 0x72636f811500d6 0x23142b38a2d0bd5 0x16bc2d982c90472)) (q (w 0x1b7c0e488030a46 0x1ae03581f3022a 0x1b41e0859b0769 0x20ba08ac1410f82) (w 0x18b20e4c239108a 0x17aa0ebc5790862 0x1c2a0fac47f09fa 0x13c4593406b80d6))) (q (q (w 0x299c39684c1127e 0x1c2c2a185a30b56 0xd141a985e90bce 0x1bdc11d82ed0e62) (w 0x1ac39781910dbe 0xedc2e789cc8453 0x103412e42559386 0x1c2c29c8a830396)) (q (w 0xa0418f82550e5a 0x266c1148387070a 0x1cc4351819113ba 0x8ec035872f0e4e) (w 0x8a636f85ed0dee 0x12044538ba70965 0x8a62f682290252 0x1c2c4bb8b291209))))))) (q (q (q (q (q (q (w 0x120423c8b2d0dbe 0x15443f842558252 0x1f844ee89b904df 0x25940d5823f0b7a) (w 0xd5c12a86a30322 0x1c9c39882290e6e 0x1cda114c06b0e5e 0x8a6114849f1572)) (q (w 0x50409f81070685 0x266c1f7864d085a 0x8a61148aec84ab 0x66c24081291209) (w 0x2bdc51d85b5113a 0xc6636f8481134a 0xdc639387310c99 0xdc421883c307d1))) (q (q (w 0x50409f80e717b6 0x79a1b8c1910e4e 0x10c41e184f314ee 0x1804313864d0a8e) (w 0xdc40368069085a 0xc6435181911336 0xbb43938731093e 0x1cd43608aed0e5e)) (q (w 0x25620f3c06b0452 0x8a40f3873712da 0x99427941e780d6 0x24e41c3822984c2) (w 0xc66085846484cb 0x241437580cf146d 0x20142e4814f02a6 0x1a0a067c4810252)))) (q (q (q (w 0x6840d48b6d1356 0x1fd43604371831a 0x1c942f986df0e16 0x1fdc18c438f83ce) (w 0xc66246849f0e56 0x1ac57681e7019d 0x79c1b88724819f 0x17a21b8c0cf0d46)) (q (w 0x1cdc1b685f10632 0x79c392854312da 0x33c351806b071e 0xf2414b82b08633) (w 0x74428a42978be2 0x2eba158c4db09c6 0x220c2988427892a 0x2a9412683451272))) (q (q (w 0x1b7c36082970e6e 0x79c39287270e62 0x1ac397838f0e6a 0x60412a446586e2) (w 0x17c439b8aa5049a 0x1a8c39387310732 0x15f414083c306e2 0x79c392846509f2)) (q (w 0x1cd418c872f019e 0x1cda035c06b071e 0x1ac1a2836d0fc2 0x1ae18c81e70e4a) (w 0xb02067c34d0bf5 0x60643487c1077e 0x17b40328a190e55 0x1fc212acb2903cf))))) (q (q (q (q (w 0x9040c986d913aa 0x1f843d4841f0b7a 0x12d4221868306a2 0x1c8c39387311572) (w 0x2ca412a873700d6 0x2f0212ac8d90e4a 0x101c34142c180d6 0x213406086c11392)) (q (w 0x1cc4263893f03c6 0x127c12a86a30e4e 0x1ac39183410e4a 0x42435d40c18e5e) (w 0x259c1a283199162 0x1c8c39387310dbe 0x17b412a86a300d6 0x8021b8c725093e))) (q (q (w 0x72c109821b00aa 0x1cb21c7c2a10a1e 0x1ac1b8838f0182 0x3062b185430e16) (w 0x1cac39181110e5d 0x1c94060811180d6 0x1a8a060c2550d46 0x44639282550222)) (q (w 0x143c2958b470e59 0x94c5d385910b1e 0x127c2f185c50b86 0x1b7c2f680c10222) (w 0x1fc2060c72f0e16 0x2acc4f14111890e 0x9040ca89c913aa 0x2c0a129c3510b7a)))) (q (q (q (w 0x94c0c8882713aa 0x16f43f082410aa6 0x1cbc2b887270e62 0x1c8c12a86a306a2) (w 0x30439b806b0e4a 0x167c08689988183 0x209c40b82f7026e 0x265c2ef84fb04d2)) (q (w 0x206a09bc41f06a2 0x1ea420f8137043e 0xd442de87e10482 0x15c439187270e62) (w 0x954351806b0e4a 0x2de209bc0c109ce 0x2e9c16085910502 0x1cdc2f686730ab6))) (q (q (w 0x1c2c060850d026e 0x30639282550d46 0x113c037818f1405 0x10bc2218ba70d06) (w 0x21d425c4137893e 0x127c09b87d504a7 0x17cc39b80650e56 0x4de03587230182)) (q (w 0x3042f9870704a5 0x1c8c0ab806b0e46 0x21ea129c13700d6 0x1c9c39883ef031e) (w 0xfa4103806b0e46 0x10bc221868300de 0x210a09bc13704a6 0x1eac3914253821a)))))) (q (q (q (q (q (w 0x236425b848d00d6 0x20140f387370be6 0x4dc35180c106f6 0x1bc0c7813e8183) (w 0x25d20f3c683026f 0x1b0212ac34f0326 0x2b044df42c1903e 0x15ea1b8c34f0322)) (q (w 0x1c921c7c5d1047e 0x72c2f3836906e2 0x1b7c26d84df0b46 0x1ac39187270e62) (w 0x2bb424f80c10e6a 0x4bc4c143698e6e 0xf944c7800f077e 0xda41d784050776))) (q (q (w 0x2e1c2a185790a56 0x13145a2850b0ff6 0x1cdc24f870b026a 0x30403587230e6a) (w 0x70a007c42f15da 0xfac2bf823f0782 0x14b45d888ff01ce 0x3c3968b15109a)) (q (w 0x30439a842f0e4e 0x127c46c8b52801f 0x1a8a1b4c73715da 0xdc2007c369001e) (w 0x1ac39187270e62 0x17c439280c10e6a 0xfa21ccc737001e 0x1bac1df80211576)))) (q (q (q (w 0x2b4c317873d1196 0x1a0c53b82bf057a 0x95417b82f31582 0xe6435189a5069e) (w 0x3c2f884ad0e4a 0x1ac39187270e62 0x1cd439b8aed093e 0x2bb2007c42f0182)) (q (w 0x9543414399933a 0x127c46c87d70732 0x1c8c007873715da 0x1196060873500d6) (w 0x1a8c007839903cd 0x4dc35141e788ca 0x10ec5e6439988ca 0x12b41cc868315a6))) (q (q (w 0x127c060800f03ce 0x2f32007c73715da 0xb0425c41e787f6 0x127c1b486a3001e) (w 0x2be2160c73715da 0x1cdc576849f11b2 0xda41b886a286d3 0x1cc416085f10e4a)) (q (w 0x1cdc03587230e4e 0xb0600780c10e6a 0x1c8c3ea82550e49 0x1cdc576849f00d6) (w 0x1a0c00780c10e6a 0x2f2a007c6c10582 0x54a160c00f00d6 0x12d421783e900c6))))) (q (q (q (q (w 0x23640cd8925077e 0x40424f82c10d46 0x1b0439b8aed001e 0x142c185872c801f) (w 0xb0600780c10e6a 0xc2c16089610e59 0x150c06087350e16 0x4045c242c1801e)) (q (w 0x23645b8847d03c2 0xc2e007806b0e46 0x150c18582c10d45 0x3c035872302ae) (w 0x2eec00742c195da 0xb0603587230582 0x1c8c160896d1775 0xb0600780c100d6))) (q (q (w 0x53407681011329 0x1ac39180630046 0x1b04351819b11b2 0x11641f3430b81ba) (w 0xb041df830b06d3 0x8fc31f87f08617 0x15340ff857f08aa 0x1144c543718a96)) (q (w 0x24f415e863f05e6 0xfa41f283b306e2 0xc2c30281af14e2 0x153435188d90336) (w 0x1ea4246806b0e46 0x152c32686110d82 0x1c9c39880c10e6a 0x11616083bf001e)))) (q (q (q (w 0xc2e1f384590279 0x1144cb842d0212 0xefc39387310c9a 0x1c8c2a584e70582) (w 0x30439a800f00d6 0x3c035872306c6 0x1ac5dd8722808b 0x175a022c045001e)) (q (w 0x1c8c276859506c6 0x1cbc16083bf00d6 0x304022800f12da 0x116215805a801f) (w 0x1fb202dc0f70d95 0x1b2a035c37b100e 0x1ae2f9806b0672 0x27544b289b90fe1))) (q (q (w 0x12542de824102fe 0x1fc2060c3570f52 0xbcc17b82bd04d2 0x16f412087e10182) (w 0x3061ab87a9092a 0x3a160c4a10b0d 0x42409b437190c6 0x126c25089ee8733)) (q (w 0x131428483128857 0x11962e185e68627 0x170415e835b0619 0x12862d384708913) (w 0x2edc055831f0109 0x654037814101ba 0xf1c33440858516 0x1ea42eb841f0fe2)))))))) (q (q (q (q (q (q (q (w 0x1fc4142866889c7 0x91c014808689f3 0xb2c09583028053 0x21e2858b450fb2) (w 0xa3227dcbc508bd 0x128c0f344fd8c6a 0x80613a82008a47 0x1f2c17a82671241)) (q (w 0x128c5434529856e 0xe2c422831c8b0f 0x4ac22f45c18472 0x127c37b45e1825a) (w 0x18d6487800e8c4f 0x211a31fc0650f09 0x1b2a341c52b075e 0x1943be46a380ca))) (q (q (w 0x1b064de800e8d77 0x16442c785370a25 0x1b7e33287f08a27 0x7fc375c24505b5) (w 0xd943f84705865a 0xc843d8470986ba 0x76e29f81da8e17 0x28a21dcc3b90025)) (q (w 0x10fc25e47238b32 0x1c9e0c986848e4b 0xb5a395c32b0c65 0x68414b47238e46) (w 0x13ee2f084fa8e5b 0x292409080790d79 0x1412397c14f02aa 0x1d622aec55d07a6)))) (q (q (q (w 0x228c36f473183de 0x8e413985008dbf 0x49c22f427390ae 0x1cde03185d48e6b) (w 0x2afa39ac735157d 0x22e239ac7350246 0x29aa3bac8bb14b2 0x6440047798026)) (q (w 0x67c39247d7803a 0x1f6621f8bd28e4b 0xe7e5ba839f08f9 0x15e23f6c1091601) (w 0xc7c47147f5885e 0xec45d8860511fe 0x1de600c87788fef 0x78445f825f0891))) (q (q (w 0x13543c147fb89ce 0xc9445f44d58ef6 0x20160c6886a9003 0x201e42f845905ad) (w 0x221a40fc1fd0af5 0x29e44034827875e 0xd1c067482f8a5a 0x210e0c8870e819f)) (q (w 0x3a423c499046d 0x1dd4007484d8672 0x213e2e78b468eeb 0x21e41f54857901e) (w 0x21d60d086be90c7 0x47a43dc8f7046d 0x3a441c6010c3a 0xce618f83390f66))))) (q (q (q (q (w 0x22e603680e50279 0x15c439086db052d 0x8cc39042978342 0x127c05d42338342) (w 0x8ce39082331177 0x237a45dc8bb0e41 0x178c0af85670546 0x113c2e1848b0a46)) (q (w 0x1a0421f843b046e 0x12043508109026e 0x1c5445d85f10db6 0x22ec25b872100ca) (w 0x15c439085f10466 0x1afc14b870d0342 0x26f458d800e8467 0x1bc0c783990e1a))) (q (q (w 0x19438a849f0db6 0xa5e119871f0e42 0xa5c34081a91071 0x1c840328715093e) (w 0x289214bc2330e3e 0x8dc339873d1746 0x69c25d88f5087a 0x127c14b86a10902)) (q (w 0x1c842f880650e2a 0x21ca119c2330e3e 0x3a42ce859b0996 0x5043f2813a852f) (w 0x135c51c81c28547 0x12ee20f87f08917 0x1d943d48269064a 0x3c3f0885d1056)))) (q (q (q (w 0x1c6c38886bf01ee 0x17f2265c36301ba 0x125422d864d004e 0x265c3d480470b3e) (w 0x42409e887d05e6 0x1c6c38884cb0d42 0x3a013c36301ba 0x1c3c06e80f70506)) (q (w 0x1afc265c0270466 0xc661a783188e7b 0x1cf4350819110d5 0x37401382330e1e) (w 0x1bb637684b6804f 0x55452481231481 0x14cc442473d829e 0x158c1f685e48fcb))) (q (q (w 0x20e611d896687db 0x3a07bc0f7001d 0x128c16642eb85d6 0xb1c00742cd87f6) (w 0x29844b482d6858f 0x22161c2838904c6 0xe24514823d1649 0x3a45dc3271416)) (q (w 0x71c007433d867a 0xb8e171800e838f 0x3a173c2e7001d 0xb9400741d383a6) (w 0xcde19b800e85cb 0x3a174c2e9001d 0x1e9c00742e185c2 0x3fe16780fe8f4f)))))) (q (q (q (q (q (w 0x3a07dc0fb001d 0x3c400740f381e6 0x3e607c800e81e3 0x3a2dcc5b9001d) (w 0xb0c00741cd839a 0xb16162800e8587 0x3a19ac335001d 0x76400741cf839e)) (q (w 0x77e16781de83b3 0x3a42ac855001d 0x2194007486790ce 0x23164ab800e90cb) (w 0x3a466c901001d 0x24dc00748cf9276 0x238e48f800e91b3 0x3a47bca95001d))) (q (q (w 0x29400746498c92 0x23ee537800e814b 0x3a480ca65001d 0x2ad4007490f957a) (w 0x1bf637e800e923f 0x3a490c9f7001d 0x2614007492594ae 0x1aa6354800e9263)) (q (w 0x3a087c10f001d 0x1ed400746f58dea 0x24de1678b6c8f6b 0x3a248c491001d) (w 0xc240074117822e 0x20c6418800e8613 0x3a49dc2cf16d1 0x1a5400741438286)))) (q (q (q (w 0x23be477800e8d2b 0x3a307c60f001d 0x1e6c00745a58b4a 0x1ca6394800e8f37) (w 0x3a452c8a5001d 0xb3c0b6466d8cda 0x146628c800e82db 0xda233c467001d)) (q (w 0xb3c1114037859e 0x11c6238800e8447 0x3a06ac0d5001d 0xb3c128403d807a) (w 0x241e483800e84a3 0x3a448c891001d 0x16c00748c7918e 0x24fe4fd800e80b7))) (q (q (w 0x3a035c06b001d 0xb3c0ed44a18942 0xb3e189800e83b7 0x2092007c7f7001d) (w 0x21ca189c3b7101a 0x52a1dbc45b0b3e 0x120416647f78aae 0x209603f885a901b)) (q (w 0x1a8a42dc63d1111 0x1e9436f48898342 0x16f42968957967a 0x1e0c32586a292b3) (w 0x1d7c379877f12b2 0x125438449618c7e 0x25a642686a28e13 0x16c007877b014a))))) (q (q (q (q (w 0x2a92035c06b0f06 0x185c0d8862d1236 0x115c22c81c50b42 0x1dfc3b2882301d6) (w 0x21742de82b70ebe 0x152c5d2496b8e7e 0x25ac3af877f1676 0x1ac36583c90c7e)) (q (w 0x1dfc4ac86f30e7e 0x1b2c1e4863f0ebe 0x20724b5c6f300d6 0xc7c0898119083e) (w 0xe6c3e585d70f52 0x17cc40882a9068a 0x18fc2de896b0f06 0x1ac15b86cb0792))) (q (q (w 0x22243af86f30efe 0x2a2c356406b8e7e 0x2d2a1e4c73f00d6 0xe5c153868d0212) (w 0xf2431f85f101ae 0xadc3d980e9063e 0x1ac356873f1112 0x23dc22c84d481af)) (q (w 0x11c33b80d5027a 0x174412181e90086 0x18ec49e87f10c46 0x16943d38783049a) (w 0x167415e86a30672 0xbcc17b8269083e 0x1d7c3bf85d70f52 0x16f403586ad0e7e)))) (q (q (q (w 0x222406b86950c7e 0x18fc39f83630de6 0x1bcc44480d70d2a 0x1cfc03586ad0212) (w 0x223c16d406b8e2a 0x5fc3d440d781d6 0xf2619987148487 0x1c520bec17d0485)) (q (w 0x13143a34243879e 0x10243be43cf8a16 0x15c40358715079e 0x174c07486050ef6) (w 0x10241e4863e8813 0x1b7a1e4c06b0d46 0x50a204c5bd167a 0x1c54007877b12d2))) (q (q (w 0x109c3f044d580d6 0x26e420485750fb6 0x16f4451875f0efe 0xe440b587f6884f) (w 0x2094153807f1346 0xd1421784350d1a 0x109c2a2824d0afa 0x25843bd83cf0efa)) (q (w 0x1a8c35683330c7e 0x222438a84d50792 0x1a8a199c57100d6 0xccc3c185f30486) (w 0x1ae379888900d6 0x14dc2c9840509bd 0xc144dc87ae8487 0x1f840ff8b3d0af6))))))) (q (q (q (q (w 0x27ac28243338b7a 0x15943ff85ab0b62 0xf261e984a5170e 0xf3e3578a310d6d) (w 0x1016162833505d1 0x67c1368277016d 0xc8c395442790ca 0x126e24d8406894b)) (q (w 0x34a26ac52d0665 0x128c2f140d38b7a 0x23c36244a38b86 0x20ec4d84505967e) (w 0x110c2fa45758ea6 0x4bc0e58bc88d2b 0x258c33788591266 0x142c4d088210b86))) (q (q (w 0x1d4c1d7843f098a 0x21a41f286870d8a 0x4f4217806300de 0x1c3c0c688e5096a) (w 0x3a409a86e70276 0x11e40808477077e 0x1bc34a86868e57 0x63425a84b7027a)) (q (w 0x404074872b0276 0x1be435a469588f2 0x2c8439884750a86 0x1d7437384c5124e) (w 0x223439c850d093e 0x2a2c591873888eb 0x1d413f80a304f6 0xaac3628441016a)))) (w 0x10f40c68b3f0a0a 0x4f7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(5,2271793298505211346584496205070345),(7,7584129076),(9,119860593524869),(10,140202431103130),(12,119860593524871),(14,119860593524883),(15,85771705958532),(19,11275509815),(20,1207024627612819469),(27,58034638190692876778897461),(29,896314743211597958),(30,127008962437172),(32,594281345004011761899538546821),(34,15436669071),(44,13825794191),(45,963854442896736308),(50,87),(53,14362878038),(57,56631426015279),(66,48362825571175054507712529),(67,4685803659968301963383698298781828),(72,548888),(73,923325895078477957),(74,9445732809391418318868),(76,8523374642),(78,508950742452011053),(82,1031427680103465012),(86,1787965339506745350),(89,62870636630557474967060496),(93,1753256),(96,572015431222042679),(99,69826572312624),(100,2576145826757548830439101438574636),(103,14352044306644888641580),(105,4685936901771890212908),(106,1080950232232017972),(107,4026966021),(109,7748474768760792842387),(120,84122639949876),(121,86321663205428),(123,86321931657268),(124,84122639835188),(125,86321663090740),(126,824244503850426503),(127,684629066775560245),(135,8412422444675662381108),(136,32644908190655673323077676),(138,30527885999729576016814100),(139,1040432130579152948),(141,12886237208),(142,508942495712141344),(143,10773348929249241931780),(152,35737685082132),(155,1677901841),(161,1031427681043161140),(163,869299743725289634),(164,10805780496),(171,14966317111),(174,34088551882777),(178,32040223829836485148057604),(182,58034785742125818446970933),(183,684626312559861784),(185,67077793128493),(190,8523096087),(192,8191322725117076307988),(194,508942496181723153),(195,9445881521099398504670),(209,47833118089236),(213,69823350931481),(214,222108194734179),(215,218259904036963),(216,213861857525859),(217,16108069005),(220,140200619008163),(221,10847144912743133528070),(225,1315079681447600132),(226,1315106069726666756),(227,95119098552372),(228,631423172849414610433667858594),(230,92919806599220),(231,125905424130100),(233,95118292983860),(234,4685932398172464201781),(235,14352075856584312176706),(236,125905155432500),(237,4949502224636011730335009516879925),(238,972865490711109768),(239,1026915284114505781),(243,9445881515601102094555),(244,1324114368627269638),(250,5172633488774476053746941877870742),(251,860288146155643045),(252,4021678473083544305710),(253,819750800968704134),(254,4169464116846275280940),(255,8523710524),(256,1035932929870848134),(257,119861130412236),(258,105015239254048),(259,8523472967),(260,477424446085414918),(261,59380406566965),(263,7181353014),(270,30225580753349873957486598),(273,105561304424501),(274,1769972931565568044),(276,56629546852399),(278,67076987822125),(281,12953387134),(283,119860593524904),(284,102266259734690),(288,67074571878445),(289,77380144830940816575168676),(294,69826572509246),(296,72544293798347788732497973),(297,30238247649287),(298,62126769496081),(299,571992890495352854),(301,15906668685),(306,463909248888594464),(311,314470321581154546459796160556),(312,62871743399174749788635270),(313,4706091024656509155776789665300616),(316,4685981958109196099609),(317,2687554254386384102191627193211253617838006297),(318,1040449723704950919),(319,16040190086),(321,35737819324436),(323,454899300049502253),(331,55531981414425),(333,8892118861433455886476),(337,14647012062339507888148),(342,1085498367919267985),(343,1080969476235993256),(344,604187283428341608515708158085),(345,7248584802),(352,1153061708514320544),(353,12282388532),(354,12550823988),(355,12013690932),(358,1148544363515281623),(359,1085494519158644788),(361,62129185521717),(366,548917),(367,1040449725315604633),(368,103365100077108),(369,1098981675118133300),(370,1098981675118002228),(371,1098976176620339252),(372,9002857882567748780084),(373,104465886789684),(387,33539064520726),(388,1040457421158686772),(389,38484584873992),(392,9408839381171007447110),(393,55528894136325),(395,314470623812604946517932359740),(396,477417848747515929),(397,1153061707239088283),(407,32038895677780574549164076),(408,9408879931164470411328),(409,4685981961960507129922),(410,103916399468596),(411,106115557072948),(412,869298642467872793),(414,103915459944500),(415,37387422310425),(416,60480052191239),(417,1842008533156143110),(421,38387896242240904522899500),(436,4697792520),(439,314470623664994976676175855620),(440,869298643609600052),(444,1144019321397625006),(453,140200686117036),(454,29138736037896),(455,549501284329029677),(460,3691192337),(462,80273342496835),(463,574474001885826456845374898344),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(474,10773353456489376153604),(475,306273914135453716),(476,1031444175261311109),(477,13691822212),(478,15302434948),(480,1319610220586147849),(483,572024230469156911),(484,9408884439713444389047),(487,8855464059663072854040),(488,12027736550504854511622),(490,8191327264457945718919),(492,117661570228358),(493,126457663250566),(495,32040039420953539264233516),(502,77380661420846272885686447),(503,224307486244930),(505,923326993851793540),(507,486444289657118765),(508,932334193106534532),(510,35738289086481),(511,986377388634980484),(512,7896134314484615553175),(513,119860593524899),(514,9002853371271070253108),(515,1148550411030077585),(516,38387564223372172957491246),(518,1613965),(519,69825767161901),(524,8523489359),(528,9445881502405955821775),(529,572019279445590071),(531,515040184249637175666559483956),(533,1148540514888941654),(534,1787965337627672585),(548,76775645027646455489609894),(550,35735805804561),(553,1126021967331434643),(559,131951194325124),(560,1148550410560315537),(561,1153054010657448081),(562,1153061707239350462),(563,8449478085502699847732),(564,1867883),(565,77078245444445487419154622),(568,9002875899714097807412),(570,4888632711997433807032170010116150),(578,69826572509239),(579,7248289851),(580,571990141984759834),(581,722991139082017814686659346436),(583,16107003984),(584,684629065969598488),(589,1148550410828750993),(592,7785390790849267400756),(593,1153061708313092311),(594,1842030526073380910),(596,572024230267854903),(597,69826370871355),(605,33551602631927838399643692),(609,140203907547343),(613,756691059329900599),(618,4685981961960372871234),(623,1062977070777794724),(625,2576168109980487521266898517311532),(626,247607957346947703477347958790),(632,3800484196624749502471),(634,8486475169633473290377),(635,56631426146372),(636,2211045120312384056543070489288748),(637,594281042293027106009832898692),(638,14314961658515886014480),(649,633898146676432603519137480872),(652,824251650810110004),(657,9445881515601102069975),(658,59926940778516),(659,76775645023141753464930473),(660,17614360195764928077464281604348329988),(666,1639371844329701420),(670,127558852305022),(671,131957301805228),(672,130307430383788),(682,127556302217379),(683,824242854582845526),(684,10805780544),(686,8892375605649576943782),(687,77380144830941916288123055),(694,1080995317645164718),(695,1144046262788145326),(698,1026926275740844096),(706,262474421784223814489372737580),(707,1148538315999994006),(710,4888650045273936100151234779332776),(722,1085473624411054132),(731,120411020517511),(732,16443547700),(736,631407757643117854173751951514),(739,9003029041897000100023),(740,7969961814378463568007),(741,490947890223923237),(742,8228216211067687174270),(746,4868293345967529398097962876371080),(751,33854018585804027250196524),(752,1080982120351064196),(763,1751936540138848260),(764,572019282331312175),(765,1751958533056086060),(766,1787965337157812228),(767,77380144857964065150337196),(768,1823994134176776196),(769,1842008532686258180),(770,7584129044),(772,2400521),(774,8560329705974398378119),(775,631407152995700067127346233396),(776,3252501),(777,3318037),(778,3318043),(780,3219749),(781,3252517),(783,3350821),(784,3186983),(786,3252519),(787,77380661380299579031126178),(788,3350823),(789,14646976032994075500562),(790,213862125781058),(791,1783483730447679532),(792,1819512527466643500),(793,1842030525603495980),(794,103363288014900),(796,14610325736477352624144),(797,216061149036610),(798,222658218803266),(799,17047404670),(800,869295345343234198),(802,3252551),(804,1031424931592904756),(805,1085473625350619293),(806,217710416478274),(807,33853944816854225549377580),(808,572024227247915055),(809,4132548098606896791568),(811,80273342496875),(813,92368775725188),(814,14026309640),(815,1026900988382969956),(816,864771401797632064),(817,1143994578694602878),(818,7248240693),(820,33853944816854226891718700),(822,631419242253896205721102491700),(823,9224371949235441213587),(824,5172482445580949881309593787973768),(825,140203907670235),(826,1966243),(827,963850593599782998),(828,819735405523927094),(831,657604719426961424),(833,1044961014946766885),(836,62129789476881),(837,1040435979809554582),(841,1085494519158989007),(842,314457797493363023737491196094889545080857),(846,923324245609709713),(849,1753244),(852,100616455241780),(853,684627416702812184),(861,15436791910),(862,80273342496881),(864,77077913330981370321977396),(868,1035908187637710950),(873,33853834010271402076274696),(876,4362461201),(878,12952928323),(879,302091525725011044716719284270),(880,1148550411701747919),(882,69218308948374753267679286),(884,2271773491464582780496249394085892),(885,490925348289355796),(886,1153043564894421145),(887,454900949786730532),(888,6778396717),(890,7121294493398116614196),(891,77380661380303427321823394),(894,1031417233669251124),(895,35737148006417),(896,62129655373895),(897,8781695141208258961583),(898,69822545502228),(899,1085489569947197597),(900,4685950428513959403564),(901,35738087759897),(905,2150098844208105591415719610859524),(910,8523595835),(913,486424497910882324),(914,1153040265621250193),(915,819734301381148705),(916,1040435979809529908),(918,9408920447617594572957),(919,65288746488181016082129009),(921,1148550411634647238),(922,594281042514392541241344729220),(923,4868293345967529398097962876370953),(925,131957301805245),(926,65289927115834379138662545),(935,9445818464106941554893),(940,8892375605650314879142),(944,9372026958920956649616),(946,32989040254996),(947,972863841443692692),(948,162185079275586),(949,1103503968993730758),(950,7121298999746992775313),(951,9408663734191759048854),(952,69823350931488),(954,77380661164097658315481140),(956,981900731069595794),(960,77075773310498890396647488),(965,1783483730917580844),(969,4501275802401721557015),(973,6420205617060791918644),(975,12752183459),(977,35738154885152),(978,572024230469533743),(979,846769649215381556),(980,8523595838),(981,8523595831),(982,631425288912419899384035377314),(983,32039412209134286223581230),(984,32989308690457),(985,32989040255001),(986,8449478078354129362996),(987,9408812373322977894598),(988,463909248217432086),(989,30240126795801),(990,1071984270166614182),(991,9003056068993060470933),(992,6778667028),(993,1153061708313116883),(994,8043501078399339872396),(995,67624126308374),(996,35737819324452),(997,34088551882774),(998,69826370846771),(999,9445881521099398504638),(1000,8523538487),(1001,60480052568134),(1002,1148539964730384541),(1003,131956026753228),(1004,999917878290653329),(1005,8523726942),(1006,756683909819277361),(1007,572024227046481959),(1008,8523726910),(1009,1148550411634647175),(1010,55531914272813),(1011,69825297129527),(1012,869296994543542434),(1013,30240126828564),(1014,35737819095048),(1015,62129655373872),(1016,3911061060685136248876),(1017,73753330478608783041462404),(1018,114906549305452),(1020,572019281996005438),(1021,42207857218949957398502548658251423750),(1022,105015844151461),(1024,262474118187642284387105824774),(1025,1148522920622260386),(1026,88514377228308),(1027,486444289120182322),(1028,77077913376038258994585776),(1029,116010759012502),(1030,1148544363515273369),(1031,55529364168729),(1033,1823994134646661126),(1034,14027382852),(1035,571992890495352870),(1036,7969714102104837128325),(1037,33854018603831621241552942),(1038,262466864817223566395237875718),(1039,34156139364740244844183596),(1040,73753330478608783041462468),(1041,32989040255012),(1043,8560320612453413462036),(1044,56628540219439),(1045,34088551882790),(1046,105014636109975),(1047,62129185456181),(1048,7121226928957875716148),(1049,1040457419278696500),(1050,6644334612),(1051,69822679785510),(1052,77380661380303427791503405),(1053,125357211033664),(1054,1080989267109191734),(1055,77077913376038257987870882),(1056,9445818464106941382829),(1057,105564390826009),(1058,1148555905367113890),(1059,1004420928229703848),(1060,1153039165706993798),(1061,9408915964910768808070),(1062,106115556941876),(1063,6913040445),(1064,125356539945014),(1065,604184865318429917036764512392),(1066,1098981675453677620),(1067,56631627259929),(1069,32040223919919472811745284),(1070,69822679785517),(1071,59380406452284),(1072,534855082711522775972787028022),(1073,756683907604709401),(1074,851275997957562420),(1075,864795043981426740),(1076,6778650694),(1077,30238717452308),(1078,73753035317191154129543332),(1079,756695457309204614),(1080,1085492869153300580),(1081,29140413874201),(1082,12953387169),(1083,9408924967160811716770),(1084,92368640614409),(1085,77380144767883275033444512),(1086,69822679662617),(1087,69825297104947),(1088,8892267504963593543837),(1089,247607957162480248994612166660),(1090,262466864817246088241866866708),(1091,8560320682272401825812),(1093,30239925518361),(1094,1040437078246555702),(1096,846766900167876660),(1097,30240126844950),(1098,972895731105652759),(1099,62870636653085369849487502),(1100,125355600781421),(1101,67623992074260),(1102,7342628397935618048132),(1103,35737819324454),(1104,1035927981732978822),(1105,67077793030189),(1106,6235706646177697013812),(1107,120411020517526),(1108,6936754982421794078865),(1109,869298643609600157),(1110,35737819324441),(1111,1099005867796832419),(1112,35738154885145),(1113,8523538497),(1114,9445818464106941358256),(1115,314470926228545305310361141292),(1116,29138736037893),(1117,35737685041184),(1118,1153027619291398207),(1119,32040297616812779986280454),(1120,1148536666665402503),(1121,1044962122512515238),(1122,1148524020133707828),(1123,7342628389138921070644),(1124,122407539720160235898421252),(1125,120411020517574),(1126,9408663730892552978484),(1127,100617059221556),(1128,869298092712820876),(1129,7584129077),(1130,1148555358362935479),(1131,968389381894447254),(1132,1031422181135917108),(1133,114910844297326),(1134,1026926273660190740),(1135,9445602257236074447005),(1136,109413689344135),(1137,124807187562548),(1139,4685972950910142726188),(1140,8892123361184792559752),(1141,569517707998579924663146971289),(1142,972869339471618183),(1143,8892199938872273272884),(1144,262463238002884740209696759812),(1145,1677885457),(1146,9445818452011172618400),(1148,1153041915627364512),(1149,968358592548855860),(1150,34156176271745788752117806),(1151,62129185521700),(1152,1031422181739896884),(1153,77378373745326065200660625),(1154,972865490711134341),(1155,137999716352052),(1156,1085473625552068770),(1157,972895730904858769),(1158,1148524020133937318),(1159,1031424931324395572),(1160,131406002446473),(1161,968361891083763848),(1162,122106193731488467680346156),(1163,1044962122310688903),(1164,73753035317191151377784965),(1165,6375989316),(1166,9261301474976778084557),(1167,1031424930988851252),(1168,7969961801733610037300),(1169,1026940575633997924),(1170,8486358058452586397748),(1172,88255274473445787856699396),(1173,1148550410560282769),(1174,69823350874137),(1175,52231030611993),(1176,1031424930250530868),(1177,837766848812695697),(1178,1144019871287713966),(1179,85772107948053),(1180,56629546967087),(1181,1080947480969256981),(1182,4169455095903125192750),(1183,7895895596213285339188),(1184,83017490423861),(1185,1148536666665402518),(1186,14905446628856175190060),(1187,572019282331623472),(1188,6752301057431852613767),(1189,1324087980348203017),(1190,62129655119889),(1191,119860794368133),(1192,8892123365033083240584),(1193,262474421784291369583831621636),(1194,60480052314163),(1195,38387896287284600062361653),(1196,4685981959761013784629),(1197,85772108734599),(1198,140751984648225),(1199,1153061708312854707),(1202,69823350833184),(1203,77380661380303427791585442),(1207,122105677222655503794348064),(1208,139650191073343),(1209,47833118335029),(1212,1153054010657931471),(1213,9371914347487110922366),(1215,9408884439714383716527),(1217,1148538315932745878),(1219,6493974569610130817105),(1220,9039940546092263465166),(1221,477427195468365828),(1222,37387422310420),(1224,69825297047577),(1225,7584178224),(1227,34088551653395),(1229,2147688467),(1231,572019281996062758),(1232,981897982156210240),(1234,140202162200723),(1235,1819482839713095684),(1236,130299712094288),(1237,17593863929873),(1238,9371914363979785339006),(1239,34088551858201),(1241,15301746755),(1242,876604),(1243,69826572492860),(1244,69827176046639),(1245,77380661380308926557970608),(1248,56631627014151),(1250,10773348931998423883820),(1251,30238717452296),(1252,35735805788177),(1253,1153061708783010014),(1254,59380540940356),(1255,3911061037592707383300),(1256,126457663250599),(1257,633902377990552206066352316566),(1258,69823350923296),(1259,4501496501875354517541),(1260,108312969494662),(1261,55529901105188),(1262,4362559520),(1263,14966317118),(1264,14027366532),(1266,119687788505281716136804385),(1267,69826370846779),(1268,139650796011693),(1270,1153043564357460113),(1272,1148548762098712766),(1273,55530035027973),(1274,1144014372185055295),(1276,9408965495159814340742),(1281,67103316034363518663991304),(1282,70126220933327874010955926),(1283,7895967656007152246870),(1284,9445818439364976550033),(1286,77380661420845722727334094),(1287,968389929234120836),(1288,463926291318824992),(1291,463906499438460975),(1293,7084310912915574169664),(1294,13355319364),(1298,1148538315999994054),(1299,631419546256301607894142754978),(1300,67077457584181),(1301,131407076188294),(1305,76775645023141754001875113),(1306,6778568712),(1309,8191327264458147291289),(1310,12282257558),(1311,7969961822626344386713),(1313,62129319985231),(1315,105016045478050),(1316,972865490711117959),(1319,756691059329900678),(1320,5903665252851260727429),(1322,7969961814378463568008),(1325,32039412209129337481633796),(1326,32989308690452),(1327,62126970576913),(1328,292763115857379348),(1332,1148536116573946006),(1334,1153054010657841312),(1336,122060287508561),(1338,16040583295),(1339,62127776063527),(1342,1153061706836664528),(1343,8892375604548789969060),(1344,35737819283488),(1346,7584145509),(1348,35738289086496),(1349,69822679785497),(1350,1157557060596588736),(1351,1153061708514320574),(1352,81915294171144),(1359,1153043564894331033),(1360,7121267466852751392918),(1361,14026326084),(1362,69826572509278),(1363,81917643235378),(1364,427876600894357521),(1365,549493036112338997),(1367,508942496182009901),(1368,1130525566757953671),(1369,30238717452295),(1376,62126769553453),(1377,1144046262788145329),(1378,9408924972660920287408),(1379,2150187977402165231818591191613446),(1380,9408924972660920205478),(1381,77380661420835823968157760),(1382,10847149439983603335174),(1383,1040457421293019305),(1384,1842008535035191302),(1387,999917328065044630),(1388,999917328065290393),(1390,131957436235919),(1392,572017629976780822),(1393,14462751817976295047214),(1395,819738698689454101),(1396,604184865318429929677389676624),(1399,9003056068993060839629),(1400,6778798116),(1402,968374537145360519),(1403,1148536115768516761),(1404,999917878491947153),(1405,55314923581026488618786836),(1406,59243416400319521383055493),(1407,38487470579717),(1409,33853833920188962826453008),(1410,1004372544080191591),(1411,1153027620231053465),(1412,7969754636150751002757),(1413,69825297080375),(1414,47833118089224),(1415,62129789829199),(1416,1080990362929848399),(1417,30830043577577798159613956),(1419,1747451633954234372),(1421,29139205824520),(1422,8523595841),(1424,1071983720276615337),(1429,572013781216305199),(1430,999917878961954963),(1432,1153039716067057817),(1434,67103352950413652806238343),(1435,968389931113570457),(1436,77077839485464328715501702),(1438,572024230469533775),(1439,105562780213273),(1440,7342659925882862485639),(1441,756683904383131668),(1442,1040457422433755271),(1443,7248601189),(1446,968374537145335961),(1447,391847256133115929),(1448,69824827506713),(1450,13691822229),(1451,702640708384899092),(1452,2028404388097684947838993942331398),(1453,69827176570927),(1454,69823350833177),(1455,14905446628856040955950),(1456,140202162528409),(1458,56631627382820),(1459,1071984270166999175),(1463,8560329690579557867686),(1465,3911061060685606133806),(1467,35738289086512),(1469,1035947775090065607),(1470,35737685065760),(1471,8191327264456335212694),(1472,37387757854740),(1473,55529699713049),(1475,9408884439714182652111),(1476,279807394542320903619929587718),(1477,999917878962077875),(1478,604184865318429918686031954053),(1480,67103352950414751847989380),(1481,10939588632),(1482,14362869824),(1483,1044962119425319062),(1484,6494033129601170997381),(1485,572017630178107414),(1487,5387097861545668386849),(1489,126457864577158),(1493,549710364954037452123342520454),(1494,8254824468),(1496,7584129084),(1497,43985028718597),(1498,4169441587854028357636),(1499,508942496047505425),(1500,633883637795466583818462560413),(1501,8523726903),(1502,8191327264451435749459),(1503,32039153918684608174850087),(1505,12027736550504988786756),(1507,118209782268051),(1511,14647012049694654382098),(1512,17613609744134922034277388468646780950),(1514,3911061060682921426953),(1515,112710479192197),(1516,756683903913345044),(1517,1787965337627713540),(1518,1751958533525987372),(1519,70126220964835477874401430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720329 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110640785cf099d 0x11d43a982971076 0x12644d0827b0f76 0x9ee24f875d093a) (w 0xd141b187290e71 0x1d7413d89df08eb 0x2c843a9427b893e 0xd8c23a873912b2)) (q (w 0x1d343ed87a90a86 0x1d7413d875b0eae 0x9ee387848d093e 0x2f7c03181010719) (w 0x2e340e885a904e6 0x2b0c04382270462 0xf45908a330a4e 0x21e0f984c50a16))) (q (q (w 0x8c641d82d30ea5 0x1c3c0438753001e 0x21e3ad85d30dce 0x174c2fa89ed0d89) (w 0x20ec52f86870876 0x21c3ad827b007a 0x1c3c372823084e7 0x139c04383d304e6)) (q (w 0x2e62043c75b05da 0x12b40af8acb1266 0x232c22785c3002a 0x1b140448271129e) (w 0x286c09686e7031a 0x3a433642738256 0x286c139813b01ba 0x40413d81370d0e)))) (q (q (q (w 0x12fc2ba42738256 0x1b9413985650a0e 0x1d6c273870f111a 0x21c3ae82ed0bc2) (w 0x1a5406e866c84e7 0x1a4218898b11ba 0x1d5c3a98a3510d2 0xf2169c02104f6)) (q (w 0x1a1c50d82d30d2a 0x4043ad827b026e 0x1d742f0812b025a 0x11bc1e983bf010e) (w 0x9ce387827308e6 0xea40e5891910a5 0x13142d482cb144e 0x112c2188bd485a7))) (q (q (w 0x116c1f383e508e7 0x2544d484de88eb 0x17740e58475075e 0x150c16983030f02) (w 0x1d5c3a686e71642 0x2561df811701d2 0x23740c084731469 0xefc1eb80950ea6)) (q (w 0x9ec3ab874d140a 0x1d4a04ac11701d2 0x3a404a850b0c0a 0x9cc387888d022e) (w 0x1d6c17680870eba 0x27cc5da8868810f 0x2563ab875311ba 0x10c44c5820915fd))))) (q (q (q (q (w 0x220c18441818896 0x6041f283af0766 0x6ea0c0c4c70896 0x185c31085f7020a) (w 0xecc18482b7023e 0x1c3c0c0845b075e 0x94c27387570e9a 0x2561298095098e)) (q (w 0x20ec0c0c3090e1d 0x1932129c0e9075e 0x17f412983e50862 0x38407387570e9a) (w 0x1ce41df875b012a 0x1d4c1d7818084a7 0x94c0348a3507ce 0xefc39c809501d2))) (q (q (w 0x4a425040958eb6 0x196424b41819476 0xb0c47542538c76 0x11ec253847e84e7) (w 0x5dc0bc82f284f7 0x5e61d889da82ef 0x2c5a169c5351451 0x9ac41540cf819e)) (q (w 0x29438a426b84d2 0x552052c31f00b6 0x16c0a5430981ee 0xbac39f405b831a) (w 0x16c1c28345069e 0x16e37e8a07014a 0x4ce49f891f0265 0x1cfc140834f0705)))) (q (q (q (w 0x4cc02e81250422 0x73c37e8a0700b6 0x1d4202dc715014a 0x4ce02d80a580d6) (w 0x1792225c05f1681 0x1cec17044739006 0xbaa24bc4d908f7 0x17b454744a18bc2)) (q (w 0x1260248602894f 0x10e426cc7070d7d 0x211a282c0bb093a 0x2cc425b88f5087a) (w 0x149e2f981a70902 0x16841a180c517b1 0x13a44c583ef0412 0xfac1f483b30796))) (q (q (w 0x1c6c217844310f2 0x3a45a140c58e22 0x1c343408925031e 0x144c1b182ad0532) (w 0x136424c82370a6e 0x149c3508505018a 0x1f6c1a285430aa2 0x2ec2f985bd0f52)) (q (w 0x1c3c552871f09ce 0x10d450142ad963a 0x1afc0cf868110f2 0x145457784b9031a) (w 0x16b448e84810d42 0x127c38f8a0d0b56 0x2f6c31744e987e2 0x1bfc36c844d01ce)))))) (q (q (q (q (q (w 0x101c3408b4313ba 0x144e0c687110e36 0x12e424086a10d7e 0x1c3c274843d0966) (w 0x8da259c4e7093e 0x13a6240880d0986 0x10bc11b844f1405 0x21e425c82c1032a)) (q (w 0x1afc20385130d02 0x1c3c27384e90d42 0x21434044e9893e 0x10bc210843b095e) (w 0x1bfc478844c8843 0x2d0c34080e7030a 0x108425c818d033e 0x108624f87110e36))) (q (q (w 0x1a84257c481153d 0x8dc35f849f0842 0x12cc274871f0a46 0x8da210c70f09ce) (w 0x12040d282cd1216 0x23045d184768967 0x12d428a8aef0b62 0x13a624f84810336)) (q (w 0x10d44a680290155 0xa63408b4310f2 0x1bfc5db8bdd0c16 0x1a043ee8195030a) (w 0x1a84387871b0fb2 0x21621a80848157 0x5043f883e104c9 0xcac191817501ba)))) (q (q (q (w 0x15dc0884185863e 0x6141c482850512 0x1c4438d88430862 0x1c3c0428681011e) (w 0x8cc2f6871f0d7e 0x1cda0c2c2ad0e42 0x210c0b381410456 0x5c40ba80dd01e6)) (q (w 0x59e387831f0652 0x18c2f585ad1405 0xd1405a80b915ba 0x210c1c483850502) (w 0x1a04047818502ce 0x2ac25884ad010a 0x1c3c1fa84e90d42 0x17b438f86bf093e))) (q (q (w 0xab439082330842 0xd144f8408589ce 0x924127838309ba 0x2e42ea8add0502) (w 0x125a055c70f0162 0xc427084df04a2 0x20e041886f006a 0x15c3f985b104f5)) (q (w 0x36041800d00a6 0x1784029c3190e19 0x59e388871b0107 0x150c15787fd08d5) (w 0xefc02284ed016e 0x20c13d404589ce 0x16ac2d884bf008a 0x2240d9882109be))))) (q (q (q (q (w 0x145400680ab081a 0x127c388871b096a 0x2edc340819f026a 0x17b438f86bf0e1e) (w 0x8da041c4e70842 0x2ae256843b059a 0x1c3c5db86810106 0x108427385ed0e3e)) (q (w 0x1140b3827a8107 0x137c2d585b1097e 0x103404481b31042 0x1454055819f0e1e) (w 0x137a022c5ed09ce 0x5d4124824f16aa 0x3402280b90baa 0x67c05584b50a2a))) (q (q (w 0x10842f686bf093e 0x20c18f813509ce 0x182c2a485fa801b 0x1f7438d80290d12) (w 0xc8c0068681032a 0x1c7c38780830656 0xac2006c4210bda 0x196c2d887c50072)) (q (w 0x2dec1ea87b7149e 0x15fc295880d088a 0x12cc25a87dd085e 0x1a8424089a50336) (w 0x1c7c35f8085001a 0x1c3c27384210bda 0xab4390849f0466 0x1dac5bd84b4801b)))) (q (q (q (w 0x127c240819b101a 0xe607489c88053 0x120401483f11311 0x139c35f80390d42) (w 0x209c19f4029893e 0x12ca022c32901d2 0x11435084810fb2 0x1a0435f84070a2a)) (q (w 0x127c00685b90052 0x1c84119870f09ce 0x14a006c0bb055a 0x8cc38787110e36) (w 0xe12014c6a10ba6 0x71430b884317ba 0x3a45d682db02e6 0xa401e832901ae))) (q (q (w 0x1c6c2e982330e1e 0xa638f86a1098e 0x10242e787b10fe1 0x1f6c382854d0a96) (w 0x1c4438d803d01d2 0x15fa029c7190d42 0x23f40ff40838f5e 0x14c4c8870c810b)) (q (w 0x1c7c35080290e42 0x5d2029c00d0e32 0x1622055c08901f6 0xd5c2a1870f0be6) (w 0x14dc21e87a90fb6 0x126424f82370e42 0x20ca0b3c0650e2a 0x21e44c8818f1636))))))) (q (q (q (q (q (q (w 0x17cc25c84430d02 0x1c5434981670466 0x14c28486a100ca 0x27d20b3c00d0e32) (w 0x174c02287a9007a 0x17b43a78236830b 0x1a4c284855b0ce6 0x59a0d9c0650e2a)) (q (w 0x1c840c2870f10ea 0x1a8402985090366 0x1c3a029c00d0e32 0x19438a8527163a) (w 0x6cc390416780a6 0x59e006871902ce 0x132c3e581d915f9 0xf941d7834f0d7e))) (q (q (w 0x28942c383bf0202 0x1cd425a8079129e 0x1b6c3f38721093e 0x59c0d280bb0902) (w 0x616029800d0e32 0x8dc3928a8d0fb1 0x242c09488a70d7e 0x12d2124c1a50902)) (q (w 0x614390842f093e 0x694124870d0fce 0x59c05d80530902 0x64c1c4418586f6) (w 0x954386803d0652 0x1c7c0c286810fba 0x616006871902ce 0xbf448280cd09f5)))) (q (q (q (w 0x1c3459b8129029e 0x69c3d483450f56 0x12040c2870f0466 0x1c640b380bb00a6) (w 0x105c1f7400d801a 0x11fc0218a0e80a7 0x139c22e83bf07a2 0x12045eb87348087)) (q (w 0x1c8401486bf0a7e 0x336006848d0db6 0x120415a88d90e69 0x1a84178882b004e) (w 0x89c066887d06c6 0x123436d870d03f6 0x1022013c1e1001a 0x2c3a066c3330a9a))) (q (q (w 0xf40668253083e 0x1c4438d871f004e 0x14045b3845d001a 0x8e2013c52b098a) (w 0x59e26287030b8e 0x12541b1881b0fc1 0x59c38681fb04be 0x14e429b8721046e)) (q (w 0x1c6c01385710366 0x139c00687110db6 0x140427f83d316ce 0x18c0594027898a) (w 0x1c7c1f283e7086a 0x7ec2c6826d04ee 0x13fc1df850116ce 0x1a8407483b68167))))) (q (q (q (q (w 0x2cc01e8b2d0902 0x6f401f89d913c2 0x136c26e83af081a 0x2d9c006848d004e) (w 0x120451d4027898a 0x2ce0748524807f 0x334059868308e9 0x1c6c38f80290e42)) (q (w 0x33635080e90e22 0x334022864b0e1d 0x123436d803f0d42 0x131427f83bf001a) (w 0x9c2dc86bf0b4e 0x17ac41b8720819b 0x33438681fb04ea 0x78401385a30b72))) (q (q (w 0x342468b670a02 0xd8c3864027898a 0x33601385430fc2 0xfc0b3c92f0d41) (w 0x3424687e1019a 0x16e42d380270a86 0x3d439e8444830b 0x66c39a84b517ae)) (q (w 0x156c5c380290902 0x1b6c35f81850e42 0x9c262800d091a 0x94401b84dc830b) (w 0x12040cd873501ea 0x1c84119855b0052 0x1314006848d0db6 0xde35f8185004e)))) (q (q (q (w 0x160c2b7822703b5 0x12d425b842515de 0x1f840b384810336 0x123435f80370ba6) (w 0x9c2a184c5001a 0xf40664037830a 0xebc55140cd806e 0x7640d284e1096a)) (q (w 0xe7c39a8681077e 0x1c3c38f84810d12 0x1c84119855b0052 0x61401b803d019a) (w 0x123436d80270a86 0x12d2013c4c5001a 0x69439a88cb129e 0x123436d80290902))) (q (q (w 0xde0138509001a 0x8cc38782550e3d 0xf5c527873c819b 0xa401b8481034a) (w 0x1f2a014c0270a12 0xa43404037869e 0x9c28486bf019a 0x1c82066c70d0e42)) (q (w 0x1de2014c6bf0052 0xb7c39a858717ae 0x4a424089a5007e 0xa434080390d42) (w 0x1c3c066803d0d7e 0x123436d87210466 0xa60138509001a 0x187401cc3251389)))))) (q (q (q (q (q (w 0x2d6c36f863d127a 0x1c6c2de88a3092a 0x142438f84c70e22 0xa4013800d007a) (w 0x1afc0d08a70819b 0x1c6c49e81ff0106 0x784283846f0e22 0xbdc5ad8543057a)) (q (w 0xd8c3e38ae105e6 0x1314006848d092a 0xa401385090e3e 0x20e08080cd0e1a) (w 0x324023857307d1 0x141c1df8173117e 0x150c20f82bd03c2 0x1f1c17982f7078e))) (q (q (w 0x20c38789f51736 0x34388871b0202 0x142438f84c509ce 0x1c3401485d3004e) (w 0x3043874083819a 0x1c3401487110e36 0x10c18540c1819a 0x10b40ce80ab0212)) (q (w 0x18ec32686810c86 0xcbc298823f129a 0xdec38886db0e36 0xaf415f85bd078e) (w 0x12343da86a1109a 0x21415a80c10106 0x107c066870d057a 0x16f41e3800d0fc2)))) (q (q (q (w 0x9c284871f0052 0x10e35f871b0e22 0xbcc025876903d1 0xadc021408385e2) (w 0x1f841e3841f0106 0x34388871b0b7a 0x9c284871f09ce 0xd8c066870d0052)) (q (w 0x9e066870d0052 0x2be2014c6431785 0x1c4449e40438902 0x1514388871b0666) (w 0x3424a80270e32 0x232c2db83da8107 0x1c642a289e6810b 0x93438c40c186ba))) (q (q (w 0x9c060808306ca 0x154c1b287e08107 0x32601387190183 0x17f41e5805307d1) (w 0x39c4ea862f0c66 0x27240ca86ff01c2 0x1afc231868110f2 0x1234388871b0e1e)) (q (w 0x2aa2029c6a10e3e 0x31410487e101c2 0xfa41f5841b0796 0x10bc221868110f2) (w 0x1c6c350805309b2 0x1c7c064800d091a 0x16f401387190106 0x14c24086ec80a7))))) (q (q (q (q (w 0xfa2029c00d091a 0x105c25484f31296 0x188c3f888e70836 0x16f4191832b044a) (w 0x16f41ab8240818b 0x193c20f84aa819b 0x7fc06680e18cd2 0x14c2f9870f018a)) (q (w 0x1c6c041871f0192 0x1c6400684c70e22 0x12541f74053804e 0x1c7c28a8ae88107) (w 0x8cc39084210bda 0x13b425f841700a6 0x246c1d7841b083e 0x3160138719001a))) (q (q (w 0x116406281310b71 0x1c64276891b0b3a 0x14c119870f004e 0x9e006841b083e) (w 0x34388871b04a5 0x2ec013805308ba 0x20ac02587ca801b 0x165c5828bbc804f)) (q (w 0x2cf43f8404b8a8a 0x14e0b984870bf2 0x32629680c58b7a 0xa5c0e1802b0f81) (w 0x4c626784d70b36 0xf0427f83bf1469 0x4c62678131097e 0x322014c63b0051)))) (q (q (q (w 0x3438b87110e36 0x6f442682e082cf 0x166c3e088d301ba 0x1c5c1d884cf09ae) (w 0x14b40b3870f001a 0xc4a0b3c00d0e2e 0x3444c418581d6 0x344698716832b)) (q (w 0x10bc50e839e8367 0x66c24084b50302 0x185c2a181d683b3 0x1a840b9848b0262) (w 0x1c4438d849f03b2 0x1c3c39085710a2e 0x2d1c38c81670466 0x1f0401580dd0b2a))) (q (q (w 0x65426b84cf0b36 0x6cc00687170762 0x59e0de8b648263 0x21ea0b9c24707ed) (w 0x204c4d3419591ea 0x27244e081b381ce 0x4e436941d9889a 0x2d944e081b3022a)) (q (w 0x254a08ac4c109ee 0x4e622d813d004a 0x45409c80e714b5 0x4c4388871b03b2) (w 0x2d9412284c109ee 0x3438b83b1139a 0x6144a9845a822b 0x1c4438d811501d2)))))))) (q (q (q (q (q (q (q (w 0x3438b84c10762 0x4e622b85ca822b 0x7665c081b385a2 0x9cc38681930f45) (w 0x116c21b85cf088e 0xed4012802b07d6 0xfbc31d861f0caa 0x454350848103b2)) (q (w 0x13044e68b6509ee 0xec4388871b09ce 0x456098800d0e2e 0x940edc3d11469) (w 0x187c32183b50002 0x166c57883ef0c76 0xfac20a8a3483f7 0x66c2408308848f))) (q (q (w 0x940e183c10d42 0x9140fd824700c6 0x1c6c2cd8af1099e 0x1c5c1d8845d0e22) (w 0x172a0fdc115001a 0xf0430980ed017e 0x1c4426783b50c3a 0x1c5c3e0802b0762)) (q (w 0xc7c17040bf801a 0xec405f84c910be 0x7ec3e080dd037a 0x8b205fc00d0e2e) (w 0x187c1da81c30b2a 0xac05f824707de 0x1f041d887110e36 0x2fe006871703f6)))) (q (q (q (w 0x14026844d01d9 0x194c308864507a2 0x2a41c4404d8c9a 0x41e840a9814e) (w 0x10dc0548a35009a 0x18ec32286551786 0x20b453440018c9a 0x156c3e185e90a0e)) (q (w 0x81c390849f0bda 0x1184390404d877e 0xf9421984190d02 0x12fc0bc8001009a) (w 0x7ec3e080bf09a6 0xec422e87110e36 0x4c438f800d0e2e 0x2632000c1150e32))) (q (q (w 0x217c377804d8366 0x3438b83b10652 0x23e40ca40018002 0x684098871f0be6) (w 0xbac14b84408153 0x1ea41a283630e1a 0xec4536848d08da 0x1c7c2f9800d0e2e)) (q (w 0x1a8411981a10262 0x438780a90902 0x118c2178862817f 0x141411b84990e0e) (w 0x17cc00687170762 0x120435081310e3e 0x2fc000870f0152 0x10a000c6bf0176))))) (q (q (q (q (w 0x27a41c9400d887e 0x2a614880008087 0x1aba05dc1cd05c1 0x4dc33e40bf8762) (w 0x13c51a40ed8212 0x2f45634115808e 0x2d62002c2b7000a 0x2f61768003056e)) (q (w 0x4c61b087df1055 0x656161860f05f5 0x20d9c8b30d4d 0x6cc35c41fb921e) (w 0x8ce0e580008367 0x162c11bc50f0001 0x242429c87e10a86 0x51c1b686b90be6))) (q (q (w 0x9261a283670d3e 0xae45e184550b41 0x1fc42b981ad0c8a 0x175c36f863d0c9a) (w 0x1ea424a824d078e 0x24403282490d6e 0x131c2de823b0d66 0x51c1b686b908ce)) (q (w 0x1a6a0d6c3450d3e 0x2562124c69f0c96 0x20c2129c6b30122 0x1a7c0e38af50922) (w 0x1adc12980010586 0x1abc03286ad0492 0xdac0a386b9035a 0xa3a0d6c69f06da)))) (q (q (q (w 0x12944ea83830326 0x18ec1f787f10c6e 0x1f842a88553081e 0x1acc04886b10982) (w 0x2f0a129c6a7068a 0x191436c83b10ca6 0x1f8420f864d1036 0x19412984e70f52)) (q (w 0x1a9c1a286b30122 0x75401e4253835a 0x442132c09109ce 0x175c2a885530cd2) (w 0x1acc04881118482 0x1abc13286b10b7a 0x6b4353834504a6 0x99606486ae84a7))) (q (q (w 0x15140ea86b1007a 0x1acc04882530fc2 0x94e0d686a7068a 0x352136c329105d) (w 0x43078117025a 0x1a6c2b8869f04da 0x1a9c12986b90d5e 0x45e03286ad035a)) (q (w 0xfa421788970d35 0x85413f83bf00c6 0x2c8456781cb168a 0xa0400081f30a16) (w 0x6340c9867b16ee 0xca403286ad070a 0x1a9c1a28117007a 0x94c35c8803035a)))))) (q (q (q (q (q (w 0xa145df41178d3e 0x7f42bd84ef09da 0x1abc260852d090e 0x1a9c17686b30122) (w 0xa1421887f084e7 0x2440fe857b0af2 0x50c00042758d66 0xa3e24382748287)) (q (w 0xecc2ce81c505a9 0x97418f833d1486 0x18bc0e5808d0c36 0xa1427c80010cf6) (w 0x1acc2be82810516 0x8ec0fe852b098e 0x2ddc32442918122 0x45c35882730d4e))) (q (q (w 0x1ae434f88030476 0xab61a281ad04a6 0xabe191845914b9 0x23412e833d0522) (w 0x15dc000867b0396 0x14ac15682810516 0x1ac413986a7051e 0x1a7c401823b022e)) (q (w 0x72e0d682530d72 0x7141e6895505a9 0xa2e30d80eb015a 0xf941e583c3139d) (w 0xca406b898d01c6 0xab632482918d66 0xab42bb85cf0705 0x45c35882730d4e)))) (q (q (q (w 0x1ae434f88030476 0x72c1a281ad04a6 0x45c35886a7051e 0x1ae434f88030476) (w 0x45e34d81ad04a6 0x2e402882c10145 0x110c2f6808d112e 0x6340c982810cf6)) (q (w 0x28e34d83850706 0x124457a80650d59 0xb0c34d869f0c1e 0xd1405183290002) (w 0x200c1b981ad0d4e 0x1adc12986b90d3e 0x7cc00041cb822e 0xf94011804883e7))) (q (q (w 0x33c353402387d6 0xc7c19d80d71046 0x752024c23b0d66 0x4342fb425386a2) (w 0x11c0dd4105820a 0x18840828893071a 0x2452023c11f0c2e 0x140a082c36110ba)) (q (w 0x1cfa086c5011096 0x127c198411f80ca 0x12d41d788148377 0x11e15b804684e7) (w 0xa3e24081a71611 0x2156c07f0001 0x26c0c442b19642 0x14340004189892a))))) (q (q (q (q (w 0xb360e68000857f 0x210dc21b0001 0xa3c00040bb8176 0x7a147c06b01f2) (w 0x2484000845f0b4a 0x2168c481034e 0xa3c16842df838e 0x1dc000428f80d6)) (q (w 0x2168c15300ef 0x5842e041cf839e 0x59e1d8816682c3 0xc2e36187ab0dad) (w 0xa662f982990735 0x49c0d3848105a1 0x1bea147c06b051e 0xb1c17342d19726))) (q (q (w 0x4a446742c781e2 0xcc62da82e28627 0x218ec2c50639 0x7bc00042118422) (w 0x2ee07c80ba83df 0xb962d185af05c9 0xe2a147c065051d 0xcc22f436785be)) (q (w 0x21b5ca4902aa 0x1bd400043738fd2 0xede21e8b30873f 0x2c4a10bc2170001) (w 0x81445a43c384c2 0x4a446642058bca 0xa96152825c878f 0x12a41e6c41f0bbd)))) (q (q (q (w 0x21921e8c59910fe 0xb0c3cf82fb03d6 0xcf4046817487ab 0x1aac068831c87d3) (w 0xfa43d382e50472 0x65417583d503d6 0x65634d84910c1e 0x200c14f81c71291)) (q (w 0x6540f8807505f6 0xb0c0c9867b0002 0x6561bd811b031a 0x19436581291225) (w 0x63411381c70f36 0x229435141c780fe 0xaac02c88e885cb 0xb9403f845f07f2))) (q (q (w 0xf1c46682fb0242 0x46c16181c71006 0x71e0ca851906f6 0x4a417c83d50d45) (w 0x1f4448814b0ce2 0x63416180f9039a 0xbac30786a2839b 0x484078814f0902)) (q (w 0x14640c681cd173e 0x6541bd811b038e 0x1a6a0cac1910002 0x3c400f41c78322) (w 0x120435141cd81f2 0x7c03c867c85cb 0x29240aa81210326 0xbfa1eac18d029e))))))) (q (q (q (q (q (q (w 0xf540e680fd11da 0x3f60c682c305ca 0x64c0e6c0650d19 0x53c240807f05cb) (w 0x40c680fd01ee 0x4a4032805a80ff 0xf56032855680b7 0x4a41ea807905c9)) (q (w 0xfec138407980fe 0x1e0c04487c50886 0x1dec0c980c9039a 0xf5431f88b3041e) (w 0x4d4048819505da 0x16c09081250252 0x3dc0c680790296 0x2bd4000405b81fa))) (q (q (w 0x9dc14d86b680f3 0x18d418f88651762 0x110c213407f8112 0x24406486b70156) (w 0xdec08d807f0d66 0x4b435588d90d5e 0x72c17582fb0256 0x19ec35c818d0586)) (q (w 0x6540d986ad0326 0x1fe0c8805b06f6 0x1ab403f80790921 0xdec16181910366) (w 0x1e203fc05b032a 0x7c400040798586 0x16c03f81c68157 0x1e7c0dc837680b7)))) (q (q (q (w 0x1274201407f845e 0x22bc1dd40fd8932 0x23443304195874e 0x2634022831f003e) (w 0x16e420680e901fe 0x6561d78135032a 0x17cc0d389e10979 0x65434f811b0902)) (q (w 0x117c11b83a708be 0x6ce2f68a7c832b 0x20cac1950779 0x8dc22f41b9842a) (w 0x7c60328676838f 0x14342aa4195832a 0x4d400082d10236 0x85624f842a8237))) (q (q (w 0x2942111c5210445 0x17b41604197832e 0x9c651e8aa0845f 0x1cd213bc5ed0c4d) (w 0x146c327429b8cea 0x60614781808583 0x1fa168c1911501 0x147440d407f846a)) (q (w 0xb961948722846b 0x13c21d3c5bd0ca1 0xa7400043e98982 0xa7e14f8000853b) (w 0x2150c2a10001 0xaa400042a7854e 0xfc628580008553 0x2155c2ab0001))))) (q (q (q (q (w 0xa4c0004295852a 0x1f603e80008527 0x203dc07b0001 0x7ac000407580ea) (w 0x7b60f6800083d7 0x20e8c1d10001 0x84c000420d841a 0x610c80008427)) (q (w 0x6aa10cc51b09c5 0x4240c88b5d17a2 0x2f441c243f786a2 0x73c2704403870e) (w 0x120409744098b72 0x9dc10a8a6908ee 0x2eec33c412f88ba 0x13fc33181f30a86))) (q (q (w 0xeb436487330a06 0x10560e383a908be 0x198422f864b003d 0xd8c1ab8679082f) (w 0x1aac02284168837 0x71c20483a915b2 0x2b5a20bc3ad032a 0x5743e586ab0202)) (q (w 0x1ea424684170cf2 0x71c20483a90836 0x220bc3ad032a 0x40c216441b8552) (w 0x4bc1198a7e8843 0x117c0ca84170cc6 0x71c1f983ab0752 0x71e0f98502825f)))) (q (q (q (w 0x102220bc95f05f5 0x55c2e64409846e 0x80c24088611722 0x46c1f983ff07f2) (w 0x118c040411b88be 0xaa40dc85f301fa 0x6dc07488870cc2 0x6d426f801f0a6e)) (q (w 0x117c11b8195025e 0x13fa07ec11b0d56 0x117c2ad853d0752 0xcfa097c663075a) (w 0xacc05984cd0b9e 0x46c3558157852e 0x4ba07ec0fd0cbe 0x7fa097c45f057e))) (q (q (w 0x3f40f841b58a56 0x46c4e386aa81fb 0x17641a282ea836f 0x123424f86630b7a) (w 0x28f41d5429781fa 0x6dc33c829708fe 0xa5c51e83a8852f 0x6dc33c813f0202)) (q (w 0x2c0a0dbc11b0d56 0x8b45ae82979372 0x1af432b85bd13aa 0x102432f811b0d56) (w 0x3f422f8195075a 0x18c4409813a8567 0x9dc534823b0202 0x28444ee83ab0752)))))) (q (q (q (q (q (w 0x198c09786c900fe 0x1a432b839d0566 0x3f4204865f00de 0x6dc22f8195075a) (w 0x656330811b0d56 0x19840ca83190cf1 0x46c3558657073a 0x17cc0d484b8832b)) (q (w 0x1bc33f8443032a 0x117c08d86ab036e 0x19840d488ee832b 0x19e41a283570f3e) (w 0x127c33187ab0f52 0x1bc33f8195091a 0x3f408d86ab08be 0x21345044195836e))) (q (q (w 0x117c0c7801f0cfe 0x65407e811b0d56 0xf4200fc45f0be6 0xbcc17b82bd04d2) (w 0x7c0c88660836f 0x7e0ca811b0d56 0x8b40db411b83e2 0x6562de83510952)) (q (w 0xaac0dbc19f12a1 0xb62159c08903e3 0xe76072813d004a 0xaac0f982bf0371) (w 0xa8411981b88753 0xeb65e3801e8757 0x1f41d640338066 0xa7c03d80b8875b)))) (q (q (q (w 0x2ac08d408b8116 0xa8414a823887a3 0xfe60f9890c87e7 0x51c1ec805f0d15) (w 0x8dc2c943d9838e 0x10f429b82a90be6 0x10262a38b0e87ff 0x14605c80510169)) (q (w 0xe4a05ac1ff0f09 0x46a05cc3910962 0x4960ee8153024a 0x7120eec3251039) (w 0xe411244278056 0x74410940398c32 0x1f2c08089048857 0x10d61ab81d48867))) (q (q (w 0x10de055812d0601 0x54a193c327155d 0xaec16c4441855a 0x56c06d42bb81be) (w 0x56e1b684a081b7 0xb661b187cd135d 0xfca025c04b0b41 0x11165a680010592)) (q (w 0xeb222ac0f911b1 0x228410b43ad83e6 0x7dc00044578436 0x8e20fbc30105fe) (w 0x200c164830103d6 0x102432642c98ede 0x7cc15f800088c3 0xbc01687ea8003))))) (q (q (q (q (w 0x119e1928a5c805b 0x1f410682c70235 0xfc4461420d80ee 0x7dc10b446b83e6) (w 0xd542a987e083ef 0x1f6c03983de86ab 0x130447385d70fa6 0x6fc26843df8b7a)) (q (w 0xaa41c941bf8a66 0xdb421b446d86da 0x8e416f821a88eb 0x105a02ac1ed00aa) (w 0xb820f6c56303d6 0x1d621b3c39306ce 0x10420f7c2bf03de 0xebc1d8892310e2))) (q (q (w 0x105e21e89a08823 0x8dc29c82a10b25 0x6cc261841688ff 0x29a220bc481101a) (w 0x46c44e85a7025a 0x1b1443381d310aa 0x4b611382c30dce 0x219c09680f305c1)) (q (w 0x1eb2096c2270d8a 0x122e2ad8ac51082 0x1dd2018c0310101 0x8cc43640818352) (w 0x17143eb85670472 0x179c23285e90b46 0xe4a232c4c50cea 0x159c11c8371053a)))) (q (q (q (w 0xdc62f385e90b8a 0x3f224bc1a70735 0x1266009801d0032 0x12763a188570e81) (w 0x128636788570d99 0x1aba254c1a114d9 0xefc02b87d30756 0x260c59c85810a86)) (q (w 0x127c24d87070946 0x263418f82a480af 0x14e426f83af081a 0x2b9c24e82370466) (w 0x179c2e18498854b 0x2ee21d5c49f094e 0x15410944998342 0x64009811a80ab))) (q (q (w 0x22d421c8013803a 0x19cc15f82a91012 0x14ec2c740198ab6 0x5c07e401d887a) (w 0x4a24dc01b0022 0x69c47a88f9076e 0x126426281ee876f 0x1f407e44ab8552)) (q (w 0x12c616580fd80ee 0x12ce09080f108e1 0x11c435480f907a1 0x1d410843d18966) (w 0x18044b740ab8156 0x1674494447191e2 0x18bc521828b0c36 0x86a145c1fd0fe2))))))))) (q (q (q (q (q (q (q (q (w 0x46c03e80bb0496 0x1e6c288816311f6 0xf4411582df0b72 0x4a41e3831300f2) (w 0x14440dc41638cea 0x1164011422b898e 0x8fc04e402381c6 0xd3c0848402813b)) (q (w 0x11da125c2ed0006 0x17a42d68ab11456 0x186c33343c78bce 0x1f408d43d1838a) (w 0xa5402a821b0807 0x8dc07b879b080a 0x1560e785b9058e 0x14a214ac7e50711))) (q (q (w 0xd1c4a280cf1192 0x1f2419488bb070a 0xd3c0f280bc868f 0x277414540bd913e) (w 0x2445be88bb050a 0xca406b813508ef 0x242c3eb44b38e92 0x66c24087d9096f)) (q (w 0x295439384b2897b 0x120424f819b097a 0x131c4d280fd101a 0x63420988848967) (w 0x5440a989d101ba 0x2bdc094803f1016 0xca409a80910d86 0x269407e8481093e)))) (q (q (q (w 0x1d244178740897f 0x66c52a87430966 0x3f42408329097e 0x25040a644b3934a) (w 0x2441a3818d097f 0xa0c07180dd026a 0x12f412a86908987 0x12cc26187950d9e)) (q (w 0x2694240880d01fa 0x12ce19480d7093e 0xca441780d708ed 0x3bc055867688ef) (w 0x65c0a58233053e 0x79a055c2ad0592 0x5b404584ad042a 0x5145eb80890f8a))) (q (q (w 0x734055812107aa 0x66c03286750326 0x3d409240898d46 0x64c0e682ad0e5e) (w 0x66c03287830112 0x38c05e40898d46 0x11dc044811f0506 0x1e0c35d882f0ef6)) (q (w 0x19419482230966 0x156452a4089826a 0x104c4e740ab8902 0x2f5c44987d703ca) (w 0x2cd40a6801f0202 0x35c3b280dd01c6 0x48607e8481026a 0x7140fe81d70c2d))))) (q (q (q (q (w 0x116c3f585cf005a 0x250c0a6844701ba 0x2a1424081350122 0xc9419689a501fa) (w 0x2b40e287ea805b 0x842fd862f0c2e 0x1f2c00f826703ca 0xb408081271126)) (q (w 0x1564090832d064a 0x3f405587390d8a 0x127c4d2880d150a 0x1d5c5ca87550eb6) (w 0xb609a80910112 0x40422d844714d1 0x1674039828a8113 0x119c17282d70a62))) (q (q (w 0xf2c4e740ab8652 0x228c29883110812 0xca41a4828a8243 0x16741e58b88824b) (w 0x87c039893904ea 0x2ac0718121024a 0xa42039c32905ba 0xa2c24382af0aee)) (q (w 0x1cc5bb8327050a 0xb7435b86a5022e 0xb4a039c32901ae 0x187c316866b1486) (w 0x9142ce81c50c2e 0xb945d682d705b6 0x35c16e807301d2 0x215c1e740738652)))) (q (q (q (w 0xca403984c70762 0xa142a7857c80e7 0x185c31685fb0862 0xb9416d8245038a) (w 0x1ac45d880e90e16 0x45e19482dd0f2a 0x38c49d8a850179 0x127c19480730506)) (q (w 0xc9c142828a80e7 0x3a438580ab16ee 0x1cc3c186ad150a 0x88c19480d7022e) (w 0x1ce01682dd00ca 0x16744518a4310b5 0x35c16b82db0b32 0x173c20440ab85ba))) (q (q (w 0xf7441a84ee822f 0x207c2bc82610452 0x45c2e787f103fa 0x2a1423380ab065a) (w 0x1d543ad86a701d2 0xb416e80730eae 0x1ce0c8824a805b 0x2cd40aa807d003d)) (q (w 0x48624080f70336 0x52433e800d096d 0x484406848104aa 0x1b0c36a849f134a) (w 0x269440681630242 0x7ea006c49f005a 0x2ba092c0790922 0x3540b5809f00ea)))))) (q (q (q (q (q (w 0x1420a2c67510ca 0x113c00a84ad02d2 0x2843eb41498a46 0x23e02880b7011e) (w 0x23c21f843b0fad 0xfec0a48084811f 0x6341408075011e 0x9541c283830cf6)) (q (w 0x28606a86b7069e 0x2dc046809f0471 0x148c04284ad00a2 0x19d403a808f07f6) (w 0xf6c3378baa80a3 0xfec1fa85c3089e 0x36413d84b8810b 0x1a7421f801f01a2))) (q (q (w 0x24e00983db0126 0x16fc15e879305e5 0x21404984130fe2 0x634140882900a2) (w 0x2b041c283830cf6 0x24424f834f04aa 0x1a9435886b70d66 0x16e40e780a1080a)) (q (w 0x2a1435781250d4a 0x27e34d86b70d62 0xcac19185cf04e9 0x27e35b86b1013e) (w 0x4ec144806d11e1 0x6441c283890282 0x35403c80030143 0x2f3c31740d181ba)))) (q (q (q (w 0x39c1a9828911e2 0x2841c2838913ba 0x2864da81911336 0x26cc05040d98006) (w 0x26d406880d903f6 0x13043f2858481a3 0x7ec1a4878d0762 0xe2406a838504c6)) (q (w 0x1e543a4807900b6 0x3464da80d10ee6 0x23c2e2815f0639 0x1d40cf814500a2) (w 0x1094058408f81aa 0x17ac0b48add0ada 0x219411c8845063a 0x1d4047829f0526))) (q (q (w 0x35424f8675033e 0x1fc4218857c811f 0xbb400189b503fa 0x27c03980d08163) (w 0x28436a40d1936a 0x34604f80d10d8e 0x50409f81071025 0x2b3206cc99b085a)) (q (w 0xe8400380e7874a 0x1e1a003c62501b2 0x3663a18143001e 0xd4c3c580070c61) (w 0x1c31741258322 0x4941c382850c62 0xcac18f80d90322 0x1e032820f0646))))) (q (q (q (q (w 0x3543c6816705c1 0x1d2436a80790286 0x1e18f80070f2a 0x123c3c883e109d9) (w 0xc643f6851d0a3e 0xa8a06cc2ed0006 0x264c4a2862f1026 0xd341bf837d1566)) (q (w 0x5020a2c2ed0006 0x18c43178813085a 0xbb4001811d1566 0x52e2e7881e8293) (w 0x5241c082ed0006 0xcac1918145132e 0x34406c8006828b 0x1e016800d013e))) (q (q (w 0x4cc356875f0141 0x1943c18a850ef6 0x5140a1811e801b 0x4cc356800d063e) (w 0x1aec3bf8a850ef6 0xb403280070f06 0x269409086c4800f 0x7ea006c49f0d4e)) (q (w 0x2c204fc07901aa 0x24a050c5fb09fa 0x1442f580850ad6 0x8e42e882930b76) (w 0x1014050823b0a62 0xd7c343819f011e 0x1d5c33a839906b2 0x16e40e78135093e)))) (q (q (q (w 0x1d4c362809f0e72 0x343ad8755150a 0x14c40504051868a 0x1f1c15e81e30ba2) (w 0xe6408489af05ee 0x1b1404f873900a2 0x1d5c0068a850ea6 0xcc2006c7550eb6)) (q (w 0x1d4c46081cf0b72 0x120405d800f003e 0xc7c3ad86a7134a 0x16bc2f54051801a) (w 0x23c2bd82e90a86 0xcbc0fc86c5047e 0x1d5c1cc835f0d0e 0x1ce42dc81cf093e))) (q (q (w 0x1d5454287530286 0xd14028831f0eb6 0x116a042c00d060a 0x374548809d07c6) (w 0x167c0f182e9065e 0x26bc18382f7056a 0x1ce4042831f0212 0x1d4c0e785b90286)) (q (w 0x3418f8051150a 0x1d5c5ca87550eb6 0x12ba003c02d000e 0x221a006c49f0bda) (w 0xcfc24e83af046e 0x1b0c00686a515ce 0xf6a016c329000e 0x2b644bc85b511c2))))))) (q (q (q (q (q (q (w 0x2d9201fc481007e 0x104451486af009a 0x14ec04b85bb08fe 0xeac2f383f5087a) (w 0x17b40e5869b094e 0x126c13b849f0652 0x2eb41e882d2809b 0x35c074880f05b6)) (q (w 0x13435840518652 0x9dc11d803f00a2 0x126c00385ed0ae2 0xd141fe403f893e) (w 0x24ac00683c70cfa 0x3624f85ed0902 0x8f405683fd0c71 0xd14026c383004e))) (q (q (w 0xd1c0c68a6d0756 0x38c00686b1142e 0xadc45687651046 0xb74111803f005a) (w 0x1c2f6857101ae 0x132006c49f0652 0x285c1a787c90652 0xca42b882b70eca)) (q (w 0x80a016c0650ebe 0x17b425385e70b86 0xab404681f0807f 0xfc1a283fd039a) (w 0x126c2f68a6d0dee 0xef4440403f8336 0x2f5c1ea82c908fe 0x17b401f8215087a)))) (q (q (q (w 0xb9201fc6a30936 0x1ab407480510dd6 0x1aec016811f007e 0x1c2b88329001a) (w 0xd24092400d80ca 0x4c21e81b2805b 0x17b4240880d12f2 0xb201fc49f000e)) (q (w 0x6441c283451072 0x83c24f85ed009b 0x216371805180ca 0x4c29d809704b9) (w 0x259c2f382df0b86 0x23e24f85ed094e 0x542b1831b06e9 0x127c2f6844f0946))) (q (q (w 0x4c21c89ba802b 0x17b411b81cf0486 0x130450885848127 0x54049874110a2) (w 0xb41c38281011e 0xc032820f0322 0xcac361831f0dc6 0x1d0c35280850646)) (q (w 0x21601f800d000e 0x72c2f38491120d 0xcf4047409780f2 0x404534409d868a) (w 0x3742b0813b07b6 0x215417085a71396 0x17b404b8051063e 0xb7c02d8079093e))))) (q (q (q (q (w 0x274367405184ee 0x7a04bc2a1070a 0x1b3c17081d301e6 0xb7c0288097063e) (w 0x1e402d807f04ee 0xfc0068007010a 0x15042b0858e80a3 0x19ec04980130886)) (q (w 0x64c140801514da 0xd141c28383031a 0xbb424f85ed12ce 0x89c1a780a280ff) (w 0x5bc1c3407f80fe 0x1aba042c2810556 0x540494097909e 0xbb41a78085011e))) (q (q (w 0x1fc18f869b012e 0x14400680070d62 0x22c40284015807e 0x1a4374403f802a) (w 0xe64168822100da 0xbb400183190fda 0x1fe2b88345132e 0x1fc4b382a1011d)) (q (w 0xc6203fc49f0bda 0xbb4001807f0da2 0x216117801280ff 0xc7c195832300fd) (w 0x340038015007e 0x5c00f401580a2 0x1ca00fc01b0022 0x7c00a403f8f22)))) (q (q (q (w 0xfb4012865c802b 0x186c3cd8907076a 0x1a8c32681bd01ee 0x2d1c5b284f70a56) (w 0x4cc3bd83b10982 0x1d7c3bf86f30bda 0x1bfc0e6405180ca 0xe1410a802d0e4a)) (q (w 0x1dfc37985ed009a 0x213c3bd402d80ca 0x1a8a026c31f0286 0x47c02d804d005a) (w 0x1cc03280510d5a 0x1dfc02884830d5a 0x19400680150d76 0x105c003400d800e))) (q (q (w 0x4b200ac00d172a 0x2cfc4d5402d85be 0x3a436284630d0e 0x1b9c2f68277005a) (w 0x101c362402d893e 0xb439c83990d0e 0x2e5424f80150d4e 0xe52003c007001a)) (q (w 0x1ee2006c29d0716 0x561e5811903ca 0x38c0568b8908c1 0x1fc2016c2b70eca) (w 0xa740b0404d822e 0x1444170821b01aa 0x4ac166863503d6 0x23140ad890d0286)))))) (q (q (q (q (q (w 0x11d433a82c3073e 0x11b40f688aa80a3 0x17bc352869b06da 0x1a94396869a80ff) (w 0x1f540fe87f4811f 0x1b0c055832d0b9e 0x119c42b82dd0e92 0x240c5ab409381d2)) (q (w 0x2ac09d831f031a 0x1cb44e986d50202 0x17c442b809306da 0x1174107801f093e) (w 0x1cb4367409381d2 0x7c04780930e86 0x341cd408f96c2 0x362f881a1109a))) (q (q (w 0x34361852300a1 0xdca028c5f1011e 0x23e2f383970b8a 0xd1441581e30099) (w 0xc7c1968325011e 0xbb40018015005a 0x68435b86b30d62 0x572016c5f10d36)) (q (w 0x2014047804d868a 0x23e3d980e9063e 0x1a6a016c5f1005a 0x2d84028802d001a) (w 0x3b4003849f003e 0x144016800d0102 0x17c45b0801f093e 0xffc250402d800e)))) (q (q (q (w 0xa941b683ab0932 0x89c15485f100fe 0xb400f849f10ee 0x212028c00716c2) (w 0x20ac08081e100ae 0x12a424c83450f96 0x17c4358869b0342 0x127c43b82270552)) (q (w 0x1440478b61003e 0xb400f849f0be2 0xc41084051800e 0xe4c1b3895b0402) (w 0x3419b82df0102 0xaa42f8828f0d82 0xb443b8051000e 0x7e003849f003e))) (q (q (w 0x1aa016c1991031 0x7c003803180ca 0x6341a78a88800f 0x14603986b6803f) (w 0xc2202bc7ef0fe1 0x5c08d407f8336 0x842008c01b0022 0x115a00bc2f9148e)) (q (w 0x1db200dc21700c2 0xcb40b24061854e 0x2063b287eb08ce 0x29dc038843103b5) (w 0x17dc58986470c0e 0x4543e581130c06 0x61444f834f04aa 0x140c1eb827e810b))))) (q (q (q (q (w 0x1ca02cc0590a02 0xeb40fb409388d2 0x131430681f30252 0xfc4022409787e2) (w 0x245c02f81f6813b 0x13141f888c3021a 0xee4270405f83e6 0x27e4a185870b4e)) (q (w 0x3f4361819b1031 0x120424f829b134a 0x27c0808037000e 0x127c240829b03a2) (w 0x1c26283f1170e 0x28601384e4806f 0x5b40ba823b0092 0x6f412884df081a))) (q (q (w 0x1f2419480dd01c6 0xadc34d801f0506 0xfc426380030d4a 0x1d0200fc037000e) (w 0x9b4366403784da 0x66c07a84be8093 0xa6c07e80370092 0x28e24f89a50902)) (q (w 0x28c35280850d5d 0x216001806509ce 0x1f24194813910bd 0x1e3415b83b10506) (w 0x1c00f80850e92 0x2744568036803f 0xdc4568748806f 0x10200fc007003e)))) (q (q (q (w 0x78407a850304e6 0x40444986c50ab2 0xa6c07e81d1013e 0x2e1c24f89a50902) (w 0xe7201bc4c507e2 0x21cc023802f0112 0xdc353809501d2 0xadc00184e7098e)) (q (w 0x7c3ad82310e72 0x33c050401f800e 0x137c206816d0476 0x2a9c071819b04a2) (w 0xa0c35681bd01ae 0xfc402287c90652 0x1dfc0018007098e 0x2e5435182b700ca))) (q (q (w 0x1dea017c01f023e 0x1e0c017803784da 0x7e032801f172a 0x11e420a84ad0115) (w 0x16a42da82cb0392 0x127c0f984e70606 0x13141f8860d12fe 0x12d446d81b8805f)) (q (w 0x178423781d100f6 0x1a2433d819f005e 0x1adc0e5869b08ca 0xf244618097093e) (w 0x7cc1f885010a86 0x1a4238402f898a 0x266c0a0813b14c2 0xba020c0e90322)))))))) (q (q (q (q (q (w 0x7c0038011013a 0x4a407e8152805f 0x1abc0cd89a50902 0x126194882f0092) (w 0x216240812916fd 0x127c04280490d6d 0x35c020404983e6 0xbb410780418652)) (q (w 0xbc02482dd00ca 0x1e32044c01f000e 0xbc02480891706 0x1a9a017c007003e) (w 0x2140178049810e 0x1c00f81f3093e 0xdc02f8006805f 0x7c0178b950f06))) (q (q (w 0x10f4009401f80ca 0x61c2d5848b170e 0xbe33985ed093e 0x11cc10a82a10039) (w 0x7cc28085ab0bc6 0x762f682bf0ab6 0x17b43f188490e65 0x1dec09c8806806f)) (q (w 0xa0c356819b006e 0x1b2c19487c9115a 0xadc008802f00ca 0xbc032801d0e7e) (w 0x44003801f057e 0x7c15f802f172a 0x235200fc0070022 0x3fa01bc3f90b5e)))) (q (q (q (w 0x5d403d85c308a6 0x10fc04680af0fae 0x216479868480bf 0xa7419d805900be) (w 0x2e1c23287d50716 0x18143a084c507e2 0x2b9c35286c30342 0x127c2f880190e92)) (q (w 0x7c0188b61006e 0x234c357405f800e 0xfc404780878d6e 0x17c400c849f00be) (w 0x7c0188b610022 0x20042724089800e 0x8ec217811314ee 0x1f5441580270f96))) (q (q (w 0x2e1c23283450716 0x1acc04388d3098a 0xc15b86b70d36 0x6424f8b61006e) (w 0x17c04784e70be2 0xc400885f1093e 0x7e0448007003e 0x13843df840b08f5)) (q (w 0xfc40e785b909ba 0xb141734037898a 0x16e40f787bf0472 0x4426282cf039e) (w 0xb14171405f857e 0x70c30480708113 0xf1420e852f0d12 0x10c401288690e02))))) (q (q (q (q (w 0xfe2038c3b1048e 0x7c01b408b8586 0x2694090408f800e 0x91c3164095893e) (w 0xac0e186170782 0xcac0bc8605013f 0x1b0c04a86a510be 0x1ce4428883d0e82)) (q (w 0x19410780030e92 0x28e00786d48143 0x4bc40181d30d9a 0x7cc5e3807905f6) (w 0x23c2e980a10586 0x23e0088007003e 0xbd41a2810103e9 0x16bc2da81e105e2))) (q (q (w 0xd417481b9056a 0x14fc12782590776 0x137427087bf0816 0x13141f881cf0b72) (w 0x1e8c3a940a1800e 0x55418f818d0146 0xa6c07c807d0176 0x25624f8481012a)) (q (w 0xcac038802b14b5 0xec45d8860511fe 0xbb400180930d5e 0xae234805108d2) (w 0x181447f8173013d 0x1d4c41d86a71762 0xbb4001802b0376 0x23c050809508d2)))) (q (w 0xae00f8007093e 0x1c01e800f0ef5 0x1ab201ec065003e 0x1d7c00f81330632) (w 0x1e0c01e811f0efe 0x3d80ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1085494516071661704),(1,1491011),(2,262474118335225248024327528467),(3,2089190),(5,2271793298505211346584496205070345),(6,140200685838388),(7,7584129076),(8,163),(9,14631420108),(10,6912663559),(11,57733181580107307937882248),(12,1153061708514517185),(13,8560325187529149284488),(14,9408924972107942871126),(15,2089013),(17,1842016232489263125),(19,34088551882759),(20,32040297742932263532265538),(21,140203840430272),(22,7969862720892540354693),(23,9408924972660920344738),(24,1753281),(25,7932924201697455186054),(27,131956899356724),(28,14499618278475347378220),(29,896314743211597958),(30,1148549861744492609),(31,1035883993750757401),(32,4169441578507106164761),(33,77380624270623806024188077),(34,1044961011993845785),(35,30831298046255601398521860),(36,72544072541019289578307648),(37,534855081420111061080647417906),(38,105007051874329),(41,38387896287284600062361665),(42,8892362056913650917428),(43,279807093786632550205809344556),(44,8560329705974398566543),(45,100609676443681),(47,132506655170612),(48,869299194304897169),(50,87),(53,14362878038),(57,58278478798873),(58,9731907719),(59,10268778631),(60,118209782014004),(61,9731907717),(62,10268778629),(63,972863841443577908),(64,32040223816329534690721796),(65,1837538474069844034),(66,819734300642713620),(67,1080989265095467032),(68,1098981675722113076),(69,1148544911525994548),(72,548888),(75,1040457422433869977),(76,8523374642),(78,1040457412366475289),(82,14362001472),(84,12953460911),(86,1787965339506745350),(89,59926940778521),(90,1144031960344739900),(92,977387234763702448),(93,103364361756724),(94,31133529496658407978344466),(95,125354526679064),(96,8523669551),(98,4685981960860860956737),(99,69826572312624),(100,4685981959761013784641),(102,8523358253),(105,4685936901771890212908),(107,4026966021),(109,7748474770410060284051),(112,21103766332864117257644799769989988396),(115,10847149424590239219718),(120,84122639949876),(121,86321663205428),(123,86321931657268),(125,86321663090740),(126,84122438541365),(130,14905541226988338339893),(135,8412422444675662381108),(136,2576168110887181899507361246617662),(141,9798992004),(142,508942495712141344),(143,14362787894),(152,572024226576769071),(153,1031441972680376372),(155,1677901841),(161,125906699345972),(163,869299743725289634),(165,34155954730663572756889644),(171,6778429465),(174,34088551882777),(187,30239925477403),(190,8523096087),(192,67103352950426297189957684),(196,4685828813179796537361),(202,38387527302859678928003094),(209,47833118089236),(213,69823350931481),(214,869299743725125656),(215,218259904036963),(216,213861857525859),(218,15905841212),(219,8892123363383815798920),(223,55531914305581),(226,1315106069726666756),(227,1044962122311188663),(229,105015642619928),(231,15369281588),(232,15369281669),(234,4685932398172464201781),(236,4021845109018804527141),(238,262466864817219062795610505222),(239,1026915284114505781),(244,1324114368627269638),(245,12282355879),(247,132506655146159),(249,15503646887),(251,1044935730005196936),(253,125906363514932),(255,8523710524),(258,5192928283521619301012814726438944),(259,8523472967),(260,477424446085414918),(261,59380406566965),(262,1099006412451815476),(263,7181353014),(264,96768164659336),(265,127555161342116),(267,127554490237064),(268,314473646237825440333670334508),(269,127555161325704),(270,30225580753349873957486598),(273,12885778485),(274,1769972931565568044),(277,72544035471876461765394533),(278,67076987822125),(281,15369347237),(282,4132570628149905735726),(283,16175145189),(284,102266259734690),(288,67074571878445),(292,1085473625350537240),(294,69826572509246),(297,4685932398172464144437),(299,571992890495352854),(301,15906668685),(306,564546601781260721021304447000),(309,61026586763311),(310,62129185497141),(311,314470321581154546459796160556),(312,869295345074798742),(316,4685981958109196099609),(318,1040449723704950919),(321,35737819324436),(323,454899300049502253),(327,12953264180),(330,3726683691390966538272),(331,314473646348532921974772826128),(332,1085473625686270112),(333,72544072572557683256926340),(334,12953460909),(339,12953460881),(340,16174817457),(341,16174686353),(344,130857387729079),(345,1085453831590969477),(349,29139474259987),(351,16175145191),(352,4132561619849797025836),(353,12282388532),(354,12550823988),(355,1098968479300739124),(358,11074052148),(359,1085494519158644788),(364,69826370789401),(366,548917),(367,11611185204),(368,103365100077108),(369,1098981675118133300),(371,1098976176620339252),(373,104465886789684),(389,139650191818846),(393,968374536943902772),(395,314470623812604946517932359740),(396,477417848747515929),(403,508942496181952557),(409,4685981961960507129922),(410,103916399468596),(411,106115557072948),(412,869298642467872793),(416,60480052191239),(417,1842008533156143110),(421,38387896242240904522899500),(426,69825901109295),(435,77380661164111953040408628),(436,4697792520),(437,72543518913499502723891346),(439,314470623664994976676175855620),(440,633902377658510800644952309812),(444,1144019321397625006),(453,140200686117036),(454,29138736037896),(455,549501284329029677),(460,3691192337),(463,869298644213579828),(467,69823350931503),(468,8892371075658247446664),(470,8523364136589280223366),(474,10773353456489376153604),(475,9445818452011172503705),(481,30830043591088597041725444),(486,33854018585813373099032620),(490,100615582834820),(492,4706091024657542326580500145471650),(495,38387305946434394107887660),(500,463926289104052231),(503,224307486244930),(504,15638257893),(505,132503634845858),(507,4685950412570973626393),(510,35738289086481),(512,7896134314484615553175),(513,84122438541446),(514,9002853371271070253108),(519,69825767161901),(524,8523489359),(525,1085495066498482312),(528,1787965337627713545),(529,572019279445590071),(531,1315106069726666773),(533,1044961019443855493),(534,1787965337627672585),(537,65287897906417427162783797),(538,572013232198787125),(539,118210252169351),(544,972865490711134353),(546,596757224566015142690764824712),(548,76775645027646455489609894),(549,896320791733747847),(550,35735805804561),(554,1031422181471461428),(555,8560325178182092259462),(559,131951194325124),(560,14610330272516600029250),(563,3959857172),(565,127008962560183),(578,69826572509239),(580,571990141984759834),(581,633902378396466153429482995874),(584,684629065969598488),(587,1153027620096835737),(588,77378373754329416970027165),(594,1842030526073380910),(597,633898146418173674640232431773),(600,824257148368265269),(605,33551602631927838399643692),(618,4685981961960372871234),(623,1062977070777794724),(634,8486475169633473290377),(683,824242854582845526),(684,10805780544),(686,8892375605649576943782),(687,77380144830941916288123055),(732,16443547700),(740,7969961814378463568007),(766,1787965337157812228),(767,77380144857964065150337196),(768,1823994134176776196),(774,8560329705974398378119),(778,3318043),(781,3252517),(786,3252519),(788,3350823),(789,14646976032994075500562),(791,1783483730447679532),(792,1819512527466643500),(793,1842030525603495980),(799,17047404670),(800,869295345343234198),(805,1085473625350619293),(806,217710416478274),(809,4132548098606896791568),(818,7248240693),(825,140203907670235),(849,1753244),(876,4362461201),(878,12952928323),(880,1148550411701747919),(884,2271773491464582780496249394085892),(888,6778396717),(898,69822545502228),(900,4685950428513959403564),(905,2150098844208105591415719610859524),(910,8523595835),(944,9372026958920956649616),(946,32989040254996),(947,972863841443692692),(952,69823350931488),(978,572024230469533743),(980,8523595838),(981,8523595831),(990,1071984270166614182),(991,9003056068993060470933),(997,34088551882774),(999,9445881521099398504638),(1000,8523538487),(1005,8523726942),(1008,8523726910),(1013,30240126828564),(1016,3911061060685136248876),(1020,572019281996005438),(1021,42207857218949957398502548658251423750),(1026,88514377228308),(1035,571992890495352870),(1036,7969714102104837128325),(1038,262466864817223566395237875718),(1041,32989040255012),(1045,34088551882790),(1053,125357211033664),(1054,1080989267109191734),(1055,77077913376038257987870882),(1062,106115556941876),(1067,56631627259929),(1070,69822679785517),(1077,30238717452308),(1086,69822679662617),(1093,30239925518361),(1094,1040437078246555702),(1098,972895731105652759),(1101,67623992074260),(1103,35737819324454),(1105,67077793030189),(1108,6936754982421794078865),(1109,869298643609600157),(1113,8523538497),(1114,9445818464106941358256),(1115,314470926228545305310361141292),(1116,29138736037893),(1117,35737685041184),(1118,1153027619291398207),(1119,32040297616812779986280454),(1123,7342628389138921070644),(1129,7584129077),(1131,968389381894447254),(1135,9445602257236074447005),(1137,124807187562548),(1139,4685972950910142726188),(1142,972869339471618183),(1144,262463238002884740209696759812),(1149,968358592548855860),(1152,1031422181739896884),(1160,131406002446473),(1168,7969961801733610037300),(1174,69823350874137),(1176,1031424930250530868),(1178,1144019871287713966),(1179,85772107948053),(1182,4169455095903125192750),(1187,572019282331623472),(1195,38387896287284600062361653),(1196,4685981959761013784629),(1198,140751984648225),(1202,69823350833184),(1208,139650191073343),(1209,47833118335029),(1213,9371914347487110922366),(1219,6493974569610130817105),(1224,69825297047577),(1227,34088551653395),(1229,2147688467),(1231,572019281996062758),(1237,17593863929873),(1238,9371914363979785339006),(1239,34088551858201),(1241,15301746755),(1243,69826572492860),(1244,69827176046639),(1255,3911061037592707383300),(1258,69823350923296),(1259,4501496501875354517541),(1262,4362559520),(1266,119687788505281716136804385),(1276,9408965495159814340742),(1284,9445818439364976550033),(1288,463926291318824992),(1291,463906499438460975),(1300,67077457584181),(1306,6778568712),(1311,7969961822626344386713),(1316,972865490711117959),(1322,7969961814378463568008),(1328,292763115857379348),(1338,16040583295),(1348,35738289086496),(1349,69822679785497),(1362,69826572509278),(1365,549493036112338997),(1377,1144046262788145329),(1380,9408924972660920205478),(1384,1842008535035191302),(1388,999917328065290393),(1392,572017629976780822),(1393,14462751817976295047214),(1400,6778798116),(1405,55314923581026488618786836),(1411,1153027620231053465),(1413,69825297080375),(1414,47833118089224),(1416,1080990362929848399),(1417,30830043577577798159613956),(1429,572013781216305199),(1434,67103352950413652806238343),(1438,572024230469533775),(1446,968374537145335961),(1447,391847256133115929),(1448,69824827506713),(1452,2028404388097684947838993942331398),(1453,69827176570927),(1454,69823350833177),(1455,14905446628856040955950),(1463,8560329690579557867686),(1465,3911061060685606133806),(1467,35738289086512),(1470,35737685065760),(1477,999917878962077875),(1482,14362869824),(1483,1044962119425319062),(1485,572017630178107414),(1497,43985028718597),(1507,118209782268051),(1517,1787965337627713540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720329 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xf43bd801f001d 0x1940158b950f06 0x6340b886a28057 0xc3c2f68b95040a) (w 0xfcc3e7825b062a 0x10f445a848b0b12 0xbc02f86e10026 0x156c15f86730bda)) (q (w 0x7c00380110056 0x1adc00786ae8027 0x3740c686c310d6 0xa7419b83670736) (w 0x127c1b880370716 0x17c400680310032 0x7c009828f0116 0x261a006c0070022))) (q (q (w 0x4e2bd85790502 0x1efa00fc0490e71 0xa3c352402b91c6 0x4a4175402f8e72) (w 0x12616085d0807b 0x117a005c06f0015 0x1c4a028c07500f6 0x40c036860116be)) (q (w 0x298409d8141020e 0x23c4005813e80e3 0x1c445d80e501be 0xca45be838504c6) (w 0x30c0ac400b8322 0x11145e380fc80e3 0x1b5a03ac2bf03e6 0x9ac2ed407b801a)))) (q (q (q (w 0x1c40c5408b86c2 0x23e08985fc80e3 0x110203ac01100e9 0x32c0ba4093834a) (w 0xcec0ce88a8812b 0x46c561842a813f 0x18345e3850107a6 0x28626281f3038e)) (q (w 0x282051c3b31765 0x153445b40a187e2 0x2be008864a8157 0x2c624085f3076d) (w 0x30e192832d0c5d 0x22aa065c0110471 0x4446f40cf8022 0x356008814681a3))) (q (q (w 0x231a06cc011107d 0x4402a40e58022 0x3b600883d880ab 0x126207ac0110955) (w 0x4400b40f98022 0x3fe00883f2802f 0x72086c011073d 0xec10840118022)) (q (w 0x3f43b083d702a2 0x53c07780fc803b 0x464047403b82a6 0x2d6408c82f2811f) (w 0x89c2b480ec81df 0xfc40f984490a02 0xafc5b740ed898a 0x157c07c411583e6))))) (q (q (q (q (w 0x16ac4fc40f98be6 0x2b2428087bd0896 0x46614e80ca822f 0x7cc17f84b103ed) (w 0x2840764121857e 0x3b613c824c8143 0x18ba00fc01f0ea9 0x119c0a0813b0842)) (q (w 0x228c5ad80e9024b 0x1d2a096c2dd0b7a 0x11c022801f0142 0x5043c7806d07e2) (w 0x4b43cb80e911a6 0x31c3f8401f85ba 0x119c01c8637051a 0x16f445180e911a6))) (q (q (w 0x7c16e818f16b6 0x7e00f81910b7a 0x1d2c02381091171 0xfc4022875d0142) (w 0x7c3cb88d30f1e 0x2743bd401f85ba 0x1df403588d30ea2 0x5ec186401f803e)) (q (w 0xc9415c871d06ba 0x2a2c3ce40458b7a 0x7e00f8047841e 0x71404680b30025) (w 0x49412f854904e2 0x180430e810100c6 0x1b409d810300d2 0x1182035c8d30282)))) (q (q (q (w 0x6a436b806b0a62 0x1a640368bdb0e96 0x26ac0a0813b10d6 0x3a43bb80410eba) (w 0x8ac040404181da 0x6f41af81e100c6 0x57444588b9027a 0x139c15b81090fd6)) (q (w 0x7140a580d680d7 0x18dc14680570166 0x119c31782250c36 0x25404f405791a6) (w 0x974295801300a2 0x18406a808d0466 0xa9c12f8549019e 0xcb444d88a28027))) (q (q (w 0x234c3c7801300ae 0x1b5c153806b0e96 0x6440c7875d0d32 0x1ddc0748041031a) (w 0x34023801f01da 0x7e05481188027 0x1e32009c0650025 0x343a480a102ae)) (q (w 0x343d087951516 0x104496875a8083 0x106009800d0f42 0x4f2023c00b0eb5) (w 0x862028c14102fa 0x16f402481ff06ca 0x15e1a280d28093 0x215c024831f00c2)))))) (q (q (q (q (q (w 0x14403786970daa 0x1e843b984670e0a 0x1dcc02380e9001a 0x4e02080130f32) (w 0x174c35280a1010d 0x11e00686b88083 0x125408981dd117d 0x1eac179882b004e)) (q (w 0x228c15b813106c6 0x3435c85bd0082 0x1ac435986b70122 0x5fc04540418026) (w 0x5dc1c24049823a 0x12445f83210912 0xd4412b8327004e 0x1ae2024c2b7102e))) (q (q (w 0x186048800d086a 0x10600980410d4e 0x16f412688a30e11 0x1ae43598091154a) (w 0x10400986b7001a 0x20c05587da8027 0x1d2a020c4670c66 0x16cc13e406b801a)) (q (w 0x106c10980330c1a 0xce0f982bf0552 0xdba040c00d0f2d 0x29d407c40879172) (w 0x212045c5f30b22 0x3a4361808b0886 0x1ce2042c2bf0552 0x2a2c3a18085086a)))) (q (q (q (w 0x1b3a042c0130006 0x77a04ac0af0066 0x2dc0468059098a 0x67c15981b70752) (w 0x1bc34384430556 0xbb4446855d00c6 0x5f40a04059857e 0x3a43628059071a)) (q (w 0x4c05280950eaa 0x21a02cc92d010a 0x1ea2031c10b0926 0x18a042c7e1079a) (w 0x15c402c8b510746 0x343ae40598026 0x364019878480c7 0x1341cb4087857e))) (q (q (w 0x17cc0d08339009b 0xaa4043806b0dae 0x204009800d00c6 0x1e74005408780b2) (w 0x15c4005c00d0eee 0x21e02c8013010e 0x6843a588bd169d 0x1b5c15485f3015e)) (q (w 0x21c02c800d0eba 0xd4c37440598026 0xe141c488bb01be 0x22e4226806913ba) (w 0x42c58681910346 0x4c2b880590652 0x15c1c84059810e 0x1c142338713063e))))) (q (q (q (q (w 0x15e028806d00d2 0x1c1402b818d0249 0x39a02bc2a90182 0x1a431280570742) (w 0x1c1406080510c5e 0x3a4545820f08ce 0x71202bc0590026 0x186c21682bb07be)) (q (w 0x304028862f00da 0x1d343ab84670e0a 0x15e02c805701d2 0x201418f85f30099) (w 0x13603182a90eca 0x13403580af0dad 0x15c074800d00c6 0x15e496804d8026))) (q (q (w 0x2a02cc00d0f39 0x4c2b8804d00ae 0xd14042400b80ca 0x1a6c09881a1072e) (w 0x15c42f984670b7a 0x1a943b2831f0552 0x1a9c019800d0d72 0x4c00586b10d5a)) (q (w 0x1a9c01986a510ba 0x3435c86b10026 0x10d2026c00b0d5a 0x18402640578122) (w 0x3d405f404d8016 0x9c033834507d6 0x18600985f30016 0x2c4c30081051055)))) (q (q (q (w 0x10bc221867b00c2 0x24dc07180eb0116 0x1acc04885bd0262 0x1a94154804d057e) (w 0x1a9c019800d0d72 0x4c00586b10d5a 0x24400686b9086a 0x1363e880338016)) (q (w 0xbec08a89110f79 0x1a940f981ad0002 0x13435382a9057e 0x4c00586b108ba) (w 0x17bc00c40018066 0x4c00586b10d4e 0x6400086b88033 0xcc45980018016))) (q (q (w 0xcc4b980008033 0x7cc0e581168003 0x1a92026c55b057e 0x6435c804d0002) (w 0x4c358803308ba 0x9bc3f040018016 0xc7c0d08397068a 0x24423387650d36)) (q (w 0x3435c8b2b0d66 0x6600985f30016 0x2b41a0855107dd 0x1acc048862f0c66) (w 0x2c00686b91656 0x12240c182f28067 0xcc1ad8b0b064a 0xaa400686b90032))))))) (q (q (q (q (q (q (w 0xadc009800b0d4e 0x92400940198002 0x6400586a70d4a 0xec40ec8af08033) (w 0x28a41a580e10982 0x15c400c83550b7a 0x435980910026 0x66005800d0d72)) (q (w 0xce09582cb0c81 0x137a026c4c1037d 0x74410d8035036a 0x46c02686af046e) (w 0x1a940d684370066 0x1a9c154832d10ba 0x3435c80010026 0x6411d800b0d5a))) (q (q (w 0x3435c8019019a 0x1d92000c0650016 0xb52005c823084e 0x343c7401393ae) (w 0xd600687a08033 0x10a43c184010241 0x4158846b012e 0x4d40488252809b)) (q (w 0x25c40ea40618002 0x2c1c1bc849680cf 0x2b8a034c2a90be6 0x1eac3f08039092a) (w 0x217409883630073 0x1a42de80610eae 0x186000800d03de 0x1a6071897101dd)))) (q (q (q (w 0x49c07e802d0235 0xc5a016c03b0246 0x244008878506ae 0x1df43bf8001026a) (w 0x1e12008c3290f06 0x1cfc129806d801a 0x409a80910022 0x2440334011814a)) (q (w 0x403a800d026a 0x9c1e1838280cf 0x140e08971113e 0x24419482831046) (w 0xa1c0068001026a 0x16400c806b056e 0x16000807500ce 0x1f2a033c0b10001))) (q (q (w 0x12041b187ab112a 0x173c00940858002 0xadc04284470416 0x16f403387530e72) (w 0x18a009c00100ea 0x16002801300ce 0x4e000813500ad 0xeb452a4057806a)) (q (w 0x10cc14d40758b92 0x1d241b187ab091a 0x15c3ad81a700ea 0x42408005006a) (w 0x4c04040058022 0x15c058875480af 0x400280878f2a 0x10641f240058022))))) (q (q (q (q (w 0x28a4052408b840e 0x2062046c5bd0a5a 0x401d855700fa 0x1b4046877a8077) (w 0x74180408d800a 0x2f1c0498b4d147e 0x120400681f30252 0x69c03a401d8002)) (q (w 0x760008481003a 0x2cf433287a50fe1 0x4d4048820f107a 0x228c2b8801d0002) (w 0x8404740758b7a 0xd8c14d80c30f96 0xc2c366848d136e 0x3409a80910da2))) (q (q (w 0x15c400e80010902 0x256204ac5bd0262 0x4d404887530eae 0x2540cd802d0002) (w 0x4c000848100ea 0x255a03ac005011a 0x16f43c881350122 0x1d43c380010a5a)) (q (w 0x234c00c4075800a 0x1ce2002c00500ea 0x1314263875b00c2 0x16f409880388033) (w 0x1e643a4836310ba 0x134009801900ce 0x660088005098e 0xe600880870001)))) (q (q (q (w 0x1d7419480690505 0x1ac01a82b700ce 0x3401c804d0032 0x409a80910022) (w 0x2e5a008c005098e 0x11ac22485690802 0xfc400081f30562 0x1dfc0244019898a)) (q (w 0x1df42e980190e7e 0x1b400280110ae2 0xb43614019814a 0x42408739034e) (w 0x185c061800a8073 0x111c55581b1035e 0x4c442e8757010a 0xb4000400b8b7a))) (q (q (w 0x38c07589ce805b 0xd8c0208495004e 0x69c01686d10616 0x16f442e81310016) (w 0x120400681350122 0x15c400e80390002 0x4400284c70026 0xb4367400b8032)) (q (w 0x2c02b8755034e 0x2e00080190902 0x1f2c3fd81130439 0x25c444f8327004e) (w 0x16400081350122 0x15c400e806b001a 0x69c016807a8027 0xfc4262801300c6)))))) (q (q (q (q (q (w 0x64240800b0102 0x1426380010022 0xb2005c065000b 0x9a411a40118332) (w 0x66006863e8027 0x18ca005c4e70015 0x1dc404180450482 0x409a809106ae)) (q (w 0x1dfc00ec3290b7a 0x1c3c28329074e 0xf9a016c00b00ca 0x8c1e58653014e) (w 0x1c141f78ad108b2 0x2a941a585511176 0x4d4048802d0fb6 0x16f43be877f0002))) (q (q (w 0x19400580070f0a 0x1ea2003c065014a 0x141aa8357003a 0x1fc200ec00708ba) (w 0x1254089881d064a 0xd8c3d582f3004e 0x88c00081350122 0x1ce4595885d056e)) (q (w 0x88c22e8005003a 0x23c4f2401d800e 0x2a245bb826d0de2 0x2441a780bd05e6) (w 0x285c1948001026a 0xa0c07580e3056e 0x1400e806b00c6 0x200ec00708ba)))) (q (q (q (w 0x1ec008c0070022 0x207419280d28047 0x9c24a851d0226 0xd8c3d587e105e6) (w 0xadc00081350122 0x1c22e800510ba 0x142408022800b 0x1600e80070002)) (q (w 0x1424080110d85 0x160038001003a 0x1422e819b0075 0xdda008c0070002) (w 0x2f1c06d82fd03d6 0x4200ec2cb08a2 0x4600380010902 0x24c1ab83fd0cf9))) (q (q (w 0x400280070252 0x2c27a80fc8047 0x1c00080050252 0x4401186c48017) (w 0x8e00380010902 0x46011801100f5 0x40d3800b14a9 0x12040088005000e)) (q (w 0xb62000c001000e 0x4cc35640058a8a 0x1f422b40078002 0xa3c3a8400b8236) (w 0x1ca008c0010d5a 0xac17040238f3a 0x8dc0e785b9109a 0xcd404440278002))))) (q (q (q (q (w 0x4171402b8002 0xe600082e6805b 0xb8201dc001066d 0x407840418002) (w 0x12600085b8808b 0xb12026c0010585 0x431540578002 0x19e00088fa80c3)) (q (w 0x2482034c0011201 0x449840738002 0x216000810e80eb 0xed2043c0010921) (w 0x407240898002 0x24e00082ce811b 0x3da04ac00101e5 0x442640978002))) (q (q (w 0x3e000800e813b 0x101204fc00101f5 0x40c040a18002 0x2a600081ce814f) (w 0xb32055c001051d 0x402d40ad8002 0x2c600082de80b7 0xb1a059c0010625)) (q (w 0x402a40b78002 0x2f6000820c80ab 0x7ea05fc0010285 0x405d40c18002) (w 0x1fe000807e8177 0x43203cc00100f1 0x422a40c38002 0xde0008036818f)))) (q (q (q (w 0x17a017c001005d 0x401e405f8002 0x1efc2d888d68003 0x17400d848111da) (w 0x2dc0058077042e 0xe435180a90092 0x1dc10d80ff00ae 0x12402a80b70016)) (q (w 0x6e11b80a909ce 0x185404d80710311 0x129431887f10106 0xcac19186d90326) (w 0x1acc26381108073 0xd4400686b90b7a 0x6c00686b90006 0x1a9c013869a807b))) (q (q (w 0x7fa00dc01b007a 0x9041f784a501c2 0x1ea43f085531622 0x131c01a85bd06a2) (w 0x1d6c3cc84e70006 0x6e00d86b70156 0x6c02a805f0d9d 0xf402f86b0807b)) (q (w 0xdc3ca403d8036 0xc6200dc01b007a 0x14741fb403d8006 0x15e1a880030fc2) (w 0xd445cd824111cd 0x15c00d405d8b7a 0x17c02c831880bf 0x46a02fc01b0006)))))))) (q (q (q (q (q (q (w 0x194c1f24071813e 0x21f400a820909d6 0x154428e89970732 0x6c00183630fc2) (w 0x107c009887c802b 0xd8c2de85d90fc2 0x4e00d8003002a 0x4c031802700f5)) (q (w 0x4c01a401580be 0x1543614013802a 0x5600986a50e92 0x9043f089dd11cd) (w 0xc2de83570322 0x2840654015802a 0x131404981ef0f7e 0x8dc36180150e86))) (q (q (w 0x4c3a480490152 0x1ce401386c2802b 0x1ac0098749002a 0x31c08d40138026) (w 0xefc23e8b8b024e 0x175c246859509da 0x93200ac5450ff2 0x25c020401b86a2)) (q (w 0x6c21186cf063e 0x52013c0a90026 0x2dc013875506c6 0x2a402480ab0902) (w 0x121435840158026 0x15c401b8013002a 0x1400940158026 0xfc00a4005802a)))) (q (q (q (w 0x2740164027800a 0xd8c4d786cf056a 0x12400280270eaa 0xe3a002c0150152) (w 0x1200ac7f1127a 0x160098571006e 0x1dfc05283f7000d 0x16002800300ca)) (q (w 0x1fc52480bd0015 0xdc03d80970336 0x12435c8481016e 0x1e1405480130ae2) (w 0x8c005c005001a 0xe42011c005001a 0xad44d78345003e 0xce40d0802b005a))) (q (q (w 0x1d7403d80a90092 0x14006800b0046 0x125400a400580ca 0x9345528b5b06ba) (w 0x143a280030b7a 0xdc3a180130a8a 0x1ac00280130ae2 0x13457d4005800a)) (q (w 0x30406e80bf063e 0x46a005c00500b6 0x2a40248075016e 0x30403c8087000a) (w 0x1940034013800a 0x1a404a811a800f 0x1b1400280c1009a 0x1405f80790186))))) (q (q (q (q (w 0x2e0058012802b 0xc7c00381ab0031 0x160058005017e 0xc45ca4007802a) (w 0x262002c007000a 0xa5a003c00900c2 0x25941c289dd0072 0xaf402e40098b7a)) (q (w 0x240bf8257032a 0xd442de87ab045a 0xc5405880ca8017 0x46c02280670082) (w 0x46a009c9350176 0x1e405880ad0066 0x6604a8070802b 0xaf42ce840f0fe1))) (q (q (w 0x9a44c88495135e 0x21f41b1810915c2 0x40598012803f 0x1cc52484028027) (w 0x1b340cd809700fe 0x1dec35780050902 0x1d8c18c4023800a 0x9e00280230f12)) (q (w 0x1a3c36683391411 0x9c3a985f30732 0x8e00280230f1a 0x1d8c1ab82410011) (w 0x1d0402d85bd0f12 0x1b32004c0050046 0x1e340048753015e 0x19400280230e82)))) (q (q (q (w 0x2cd403984028013 0x120404b819b00fe 0x2e00580088047 0xd44013c7e10a3a) (w 0x234053402b8122 0x123401186c315b2 0xac24083570f52 0xb63bf800a8057)) (q (w 0x1f843d489b90975 0x8b44ea835712ca 0x1dfc018c0090b7a 0xac016811f00b6) (w 0x244005402b8122 0xc2005c02b0d66 0x24400586a500b6 0x1d9a005c02b0d66))) (q (q (w 0x8c362402b812e 0x2ac1b187a9091a 0x1b12016c00b0022 0xb439c81290056) (w 0x2c00880ab0902 0x28d40128af08023 0xbc417984eb011e 0x103c1ef864d057a)) (q (w 0x1ea424a87e10982 0xec021402586c6 0xafc01286b0805b 0x2443f085430bfe) (w 0xaa401683630d66 0x142e985f305da 0x2c35386b70012 0x92401740258022)))))) (q (q (q (q (q (w 0x4435b86a7004a 0xc013400b8016 0x18ba008c35105da 0x277401889b9000e) (w 0x16f4116819116ba 0x2c008820f0012 0xb6428e801e800f 0x24008c2ed0006)) (q (w 0x1304044401f8016 0x142012c0a30052 0x4dc03781070686 0xfbc30d80250ca6) (w 0x20ec012c08b0c9a 0x1d34004800b041e 0x1e002801f000e 0x68404e829901a1))) (q (q (w 0x92013c2a90be6 0x2c00f820f0762 0x1e00386dd0012 0x4a004c01d0235) (w 0x1a005c0ab00f2 0x25741c2400780ca 0xa6c36740138f52 0x1c2b880230176)) (q (w 0x1ea4246831f0902 0xd44003801b0026 0x1c2b885f50902 0x2dca00dc5d306f6) (w 0x2d400ec54d0a96 0x1dec3bf852d0fc2 0x1c04883510036 0x31200dc0050ba6)))) (q (q (q (w 0x1c2b8820f107a 0x32200fc0050122 0x7c00d86af0d66 0x6e0028091000e) (w 0xd14009801d0fc1 0x600384810002 0x14b405a801d0665 0x24400385d30ef6)) (q (w 0x1400d82ed041e 0x4c00082648027 0x6c176820f0bea 0xdec00385710ba6) (w 0x602b80050122 0x15c4107883d00a5 0x142de8003000e 0x129404140018002))) (q (q (w 0xd5c3b88b5b0f52 0x1400385bd1366 0x4176820f00b6 0x4e4cf80068003) (w 0x15143a9875709a9 0x1d0200dc005000e 0x1c2a286af05b2 0x4001801b0156)) (q (w 0xbbc025401d800a 0xc7c14087450172 0x26dc00989470666 0x6c00e852d0982) (w 0x42a2824d068a 0x4e00180070b7a 0x25c039836b0081 0x15c435384810ab2))))) (q (q (q (q (w 0xc7c00886c5000e 0x1d4c39c852d03fe 0x4600280070002 0x7a4028804f06d1) (w 0x265c3268629085a 0x26445ad84950106 0x1c2de836310fa 0x1405586af0f12)) (q (w 0x4400980030e82 0x3c0034003800a 0x1b32001c003000f 0x30c00a8041010a) (w 0x43a9800500f2 0xe00380050006 0x600180010149 0x2001c0ad002d))) (q (q (w 0x1e023800180ca 0x1fc015807d12f5 0x34036848100f6 0x1ac01e8001000e) (w 0x46032800100b2 0x1c006800b00d9 0x1e00880650002 0x1e400c89ad0011)) (q (w 0xc7c14a40098002 0x2b42fe80410c5e 0x266c4ee80090042 0xfa4508807b0032) (w 0x1304032878500f2 0x343ce87770f1e 0x4402d837b000e 0x202003c0050002)))) (q (q (w 0xc05d40098002 0xbec0e583d500fa 0x13400481f305fe 0x37418f80408007) (w 0x26b409d8385015a 0x4080805b0f0a 0xbfc17d834500ca 0xc004804d03e6)) (q (w 0xe0068011000e 0xc3ae80270dad 0x3c3d040038002 0x14000878f0006) (w 0x1a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h60 h62 h64 h79 h92 h106 h112 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720329 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z988,(R u101 Z1901 101),Z3325⟩,⟨(R Z189 u100 100),Z1182,(R u112 Z2256 112),(R Z3900 u20 20)⟩,⟨Z512,(R (R Z1392 u92 92) u123 123),(R Z2642 u123 123),Z4008⟩,⟨(R u15 Z734 15),Z1620,Z2891,Z4128⟩⟩,⟨⟨Z35,(R u21 Z1052 21),(R u101 Z1985 101),Z3498⟩,⟨Z333,Z1221,(R u112 Z2416 112),(R Z3922 u20 20)⟩,⟨Z541,Z1501,(R u37 (R u21 Z2720 21) 37),(R Z4033 u20 20)⟩,⟨(R u112 Z819 112),(R u37 (R u1 Z1672 1) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4164⟩⟩,⟨⟨Z87,(R u21 Z1080 21),Z2053,Z3613⟩,⟨(R u1 Z415 1),Z1256,(R u57 Z2490 57),(R Z3944 u14 14)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1550 u126 126),(R Z2804 u126 126),Z4057⟩,⟨Z903,(R u36 Z1770 36),(R u57 Z3118 57),Z903⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3769⟩,⟨(R u42 Z463 42),(R Z1335 u92 92),Z2591,Z3985⟩,⟨(R (R Z666 u69 69) u79 79),Z1571,Z2840,Z4084⟩,⟨Z936,(R u36 Z1825 36),Z3257,Z936⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1027,(R u101 Z1935 101),Z3352⟩,⟨Z284,Z1197,(R u101 Z2322 101),Z3904⟩,⟨(R u15 Z518 15),(R u21 Z1456 21),Z2674,Z4016⟩,⟨(R (R u15 Z748 15) u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2906,Z4142⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1061 85),(R u101 Z1996 101),Z3506⟩,⟨Z372,Z1226,(R u112 Z2468 112),Z3926⟩,⟨Z548,(R u62 Z1513 62),(R u101 (R u85 Z2746 85) 101),Z4037⟩,⟨(R u112 Z823 112),(R u101 (R u65 Z1698 65) 101),(R u121 Z2934 121),(R u112 Z823 112)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1103 85),(R u57 (R u42 Z2067 42) 57),Z3661⟩,⟨(R u65 Z434 65),(R u121 Z1274 121),Z2548,(R Z3948 u14 14)⟩,⟨Z600,(R u15 Z1556 15),Z2813,Z4061⟩,⟨Z921,(R u36 Z1774 36),(R Z3155 u126 126),Z921⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1142 21),Z2200,Z3816⟩,⟨(R u42 Z475 42),Z1339,Z2606,Z3989⟩,⟨Z702,Z1583,Z2851,Z4090⟩,⟨(R Z959 u20 20),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z3262 u123 123),(R Z959 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1036 u92 92),(R Z1957 u110 110),Z3415⟩,⟨Z290,Z1213,(R u15 Z2400 15),Z3911⟩,⟨Z522,(R u85 Z1481 85),(R (R Z2694 u100 100) u124 124),(R Z4020 u20 20)⟩,⟨(R u15 Z783 15),(R Z1653 u92 92),Z2910,Z4148⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1066 85),(R u36 Z2017 36),Z3524⟩,⟨Z401,Z1231,(R u112 Z2480 112),Z3933⟩,⟨(R Z560 u79 79),Z1527,(R u62 Z2768 62),Z4044⟩,⟨(R u21 (R u1 Z847 1) 21),(R u42 (R u36 Z1726 36) 42),(R u121 Z2942 121),(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1107 85),(R u121 Z2106 121),Z3670⟩,⟨(R u65 Z443 65),Z1296,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3955 u14 14)⟩,⟨(R Z615 u92 92),Z1560,Z2823,Z4069⟩,⟨Z925,Z1791,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z925⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1158 85),Z2207,Z3824⟩,⟨Z488,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3997⟩,⟨(R Z721 u110 110),Z1592,Z2859,Z4094⟩,⟨Z970,(R u101 Z1889 101),(R u112 Z3300 112),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1040 u92 92),(R u37 Z1961 37),Z3489⟩,⟨(R Z296 u69 69),Z1217,(R u112 Z2409 112),Z3917⟩,⟨(R u15 Z529 15),(R u85 Z1490 85),Z2700,(R Z4027 u20 20)⟩,⟨Z815,(R Z1657 u92 92),(R u57 Z2925 57),Z4154⟩⟩,⟨⟨(R u65 Z68 65),(R u85 (R Z1075 u69 69) 85),(R u112 Z2045 112),Z3547⟩,⟨Z405,(R u57 Z1242 57),(R u112 (R Z2485 u110 110) 112),Z3939⟩,⟨Z570,Z1538,Z2792,Z4050⟩,⟨(R u85 (R u65 Z873 65) 85),Z1757,(R u121 Z2981 121),(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1111 85),(R u46 (R u42 Z2135 42) 46),Z3752⟩,⟨(R u65 Z450 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2574,(R Z3981 u20 20)⟩,⟨(R (R (R Z643 u5 5) u14 14) u45 45),(R u15 Z1565 15),Z2832,Z4074⟩,⟨Z929,(R Z1813 u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z929⟩⟩,⟨⟨Z178,(R u85 Z1168 85),(R Z2219 u123 123),Z3868⟩,⟨Z499,Z1384,Z2627,Z4003⟩,⟨(R u15 Z727 15),(R Z1605 u79 79),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4102⟩,⟨Z982,(R u101 Z1894 101),Z3318,Z982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1016,(R u101 (R Z1904 u69 69) 101),Z3327⟩,⟨(R Z191 u100 100),Z1190,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3901⟩,⟨(R u15 Z513 15),(R Z1393 u123 123),(R Z2644 u123 123),Z4009⟩,⟨(R u15 Z737 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2893,Z4129⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1057 21),(R u101 Z1986 101),Z3500⟩,⟨(R (R Z352 u69 69) u79 79),Z1222,Z2420,Z3923⟩,⟨Z542,(R u62 Z1504 62),(R u101 (R u85 Z2736 85) 101),Z4034⟩,⟨Z820,(R u37 (R u1 Z1677 1) 37),(R u121 Z2931 121),Z820⟩⟩,⟨⟨Z88,(R u21 Z1081 21),(R u112 Z2057 112),Z3644⟩,⟨(R u1 Z417 1),(R u121 Z1265 121),Z2511,(R Z3945 u14 14)⟩,⟨Z592,(R Z1551 u126 126),Z2806,Z4058⟩,⟨(R Z904 u20 20),(R u36 Z1771 36),(R u121 Z3143 121),(R Z904 u20 20)⟩⟩,⟨⟨Z141,(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3773⟩,⟨(R u42 Z469 42),(R Z1336 u92 92),Z2592,Z3986⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1572 15),Z2841,Z4087⟩,⟨Z954,(R u36 Z1831 36),(R Z3258 u123 123),Z954⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1028,(R u101 Z1937 101),Z3372⟩,⟨Z285,Z1202,(R Z2325 u110 110),Z3905⟩,⟨(R u15 Z519 15),(R u21 Z1462 21),Z2677,(R Z4017 u20 20)⟩,⟨(R (R u15 Z749 15) u143 143),Z1634,Z2907,Z4143⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1062 85),(R u101 Z1997 101),Z3517⟩,⟨(R Z379 u136 136),Z1227,(R u112 Z2469 112),Z3927⟩,⟨Z554,(R u62 Z1515 62),Z2753,Z4040⟩,⟨Z830,(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z830⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1104 85),(R u57 (R u42 Z2074 42) 57),Z3663⟩,⟨(R u65 Z437 65),(R u121 Z1277 121),Z2551,(R Z3951 u14 14)⟩,⟨(R Z612 u92 92),Z1557,Z2814,Z4064⟩,⟨Z922,(R u36 Z1775 36),(R u62 (R u46 Z3166 46) 62),Z922⟩⟩,⟨⟨Z152,(R u21 Z1144 21),Z2201,Z3817⟩,⟨(R u42 Z479 42),(R Z1340 u92 92),Z2613,Z3990⟩,⟨Z714,Z1584,Z2852,Z4091⟩,⟨Z967,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z3263 u123 123),Z967⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1037 u92 92),Z1958,Z3418⟩,⟨Z291,Z1214,(R u15 Z2401 15),Z3912⟩,⟨(R u15 Z524 15),(R u85 Z1482 85),(R (R Z2697 u100 100) u124 124),(R Z4021 u20 20)⟩,⟨(R u15 Z785 15),(R Z1654 u92 92),Z2911,Z4149⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1068 85),(R u36 Z2018 36),Z3525⟩,⟨Z402,Z1232,(R u112 (R Z2482 u110 110) 112),Z3934⟩,⟨(R Z564 u79 79),Z1529,(R u62 Z2771 62),Z4045⟩,⟨(R u21 (R u1 Z849 1) 21),(R u42 (R u36 Z1727 36) 42),(R u121 Z2943 121),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1108 85),(R u121 Z2109 121),Z3689⟩,⟨(R u65 Z446 65),Z1305,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3956 u14 14)⟩,⟨(R Z616 u92 92),(R u15 Z1561 15),Z2824,Z4071⟩,⟨Z926,Z1808,Z3211,Z926⟩⟩,⟨⟨Z172,(R u85 Z1159 85),Z2211,Z3825⟩,⟨Z491,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3998⟩,⟨(R Z722 u110 110),Z1597,Z2862,Z4095⟩,⟨Z971,(R u101 Z1890 101),(R u112 Z3310 112),Z971⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1041 u92 92),(R u37 Z1969 37),Z3491⟩,⟨(R u15 Z309 15),Z1218,(R u112 Z2411 112),(R Z3918 u14 14)⟩,⟨(R u15 Z530 15),(R u85 Z1493 85),(R u37 (R u21 Z2710 21) 37),(R Z4028 u20 20)⟩,⟨(R u112 Z816 112),(R Z1658 u92 92),(R u57 Z2926 57),Z4155⟩⟩,⟨⟨(R u65 Z69 65),Z1076,(R u112 Z2046 112),Z3557⟩,⟨Z406,(R u57 Z1245 57),(R u112 Z2486 112),(R Z3941 u14 14)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1540,Z2795,Z4051⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1760 u100 100) u106 106),Z3105,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3756⟩,⟨Z455,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2588,(R Z3982 u20 20)⟩,⟨Z650,Z1566,Z2837,Z4075⟩,⟨Z930,(R Z1814 u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191),Z930⟩⟩,⟨⟨Z179,(R u85 Z1169 85),(R Z2220 u123 123),Z3895⟩,⟨Z502,(R (R Z1389 u92 92) u123 123),Z2630,Z4004⟩,⟨(R u15 Z728 15),Z1606,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4125⟩,⟨Z983,(R u101 Z1895 101),Z3319,Z983⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1021,(R u101 Z1932 101),Z3328⟩,⟨Z247,Z1191,(R u101 Z2317 101),Z3902⟩,⟨Z515,(R u21 Z1449 21),(R Z2645 u123 123),Z4010⟩,⟨(R u15 Z743 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2902,Z4132⟩⟩,⟨⟨(R u1 Z38 1),(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),Z3501⟩,⟨Z359,Z1223,Z2425,Z3924⟩,⟨Z546,(R u62 Z1507 62),(R u101 (R u85 Z2742 85) 101),Z4035⟩,⟨(R u112 Z821 112),(R u37 (R u1 Z1678 1) 37),(R u121 Z2932 121),(R u112 Z821 112)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1083 21),(R Z2060 u100 100),Z3645⟩,⟨(R u1 Z420 1),(R u121 Z1268 121),(R u121 Z2516 121),(R Z3946 u14 14)⟩,⟨Z595,Z1553,Z2811,Z4059⟩,⟨(R Z906 u20 20),(R u36 Z1772 36),(R u121 Z3144 121),(R Z906 u20 20)⟩⟩,⟨⟨Z146,(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3810⟩,⟨Z473,(R Z1337 u92 92),Z2593,Z3987⟩,⟨(R Z669 u69 69),(R u15 Z1573 15),Z2849,Z4088⟩,⟨Z956,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z3259 u123 123),Z956⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1031,(R u101 Z1938 101),Z3384⟩,⟨Z287,(R Z1203 u20 20),Z2382,Z3908⟩,⟨Z520,(R Z1470 u157 157),Z2680,(R Z4018 u20 20)⟩,⟨Z777,Z1640,Z2908,Z4144⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1064 85),(R u101 Z2000 101),Z3519⟩,⟨Z395,Z1228,(R u112 Z2478 112),Z3930⟩,⟨Z558,(R u62 Z1518 62),(R u62 Z2764 62),Z4042⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1105 85),(R u57 Z2080 57),Z3665⟩,⟨(R u65 Z440 65),(R u121 Z1280 121),Z2560,(R Z3953 u14 14)⟩,⟨Z613,Z1558,Z2815,Z4065⟩,⟨Z923,Z1784,(R u62 (R u46 Z3168 46) 62),Z923⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1156 85),Z2203,Z3820⟩,⟨(R Z480 u14 14),Z1341,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3991⟩,⟨(R Z719 u110 110),Z1586,Z2855,Z4092⟩,⟨Z968,(R u37 Z1878 37),(R u112 Z3298 112),Z968⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1038,(R u37 Z1959 37),Z3447⟩,⟨Z292,Z1215,(R u15 Z2402 15),Z3913⟩,⟨(R u15 Z525 15),(R u85 Z1487 85),(R (R Z2698 u100 100) u124 124),(R Z4024 u20 20)⟩,⟨Z794,(R Z1655 u92 92),(R u57 Z2923 57),Z4150⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1069 85),(R u36 Z2030 36),Z3545⟩,⟨Z403,Z1235,(R u112 (R Z2483 u110 110) 112),Z3935⟩,⟨Z565,Z1532,(R Z2776 u38 38),Z4046⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1728 36),(R u121 Z2944 121),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1109 85),(R u46 (R u42 Z2122 42) 46),Z3690⟩,⟨(R u65 Z447 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2566 u58 58) u178 178),(R Z3957 u14 14)⟩,⟨(R Z617 u92 92),Z1562,Z2829,Z4072⟩,⟨Z927,Z1809,(R (R (R Z3232 u59 59) u64 64) u191 191),Z927⟩⟩,⟨⟨Z173,(R u85 Z1166 85),Z2214,Z3854⟩,⟨Z496,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2620 u59 59) u179 179),Z4001⟩,⟨(R Z723 u110 110),(R Z1600 u79 79),Z2863,Z4096⟩,⟨Z972,(R u101 Z1891 101),(R (R Z3312 u124 124) u126 126),Z972⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1046 21),(R u37 Z1970 37),Z3495⟩,⟨(R Z323 u5 5),Z1219,(R u112 Z2413 112),Z3920⟩,⟨(R u15 Z531 15),Z1496,(R u37 (R u21 Z2716 21) 37),(R Z4029 u20 20)⟩,⟨Z817,Z1659,(R u57 Z2927 57),Z4160⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1077 21),(R u112 Z2051 112),Z3560⟩,⟨(R u1 Z408 1),(R u57 Z1248 57),(R u112 (R Z2487 u110 110) 112),(R Z3942 u14 14)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1543,Z2798,Z4052⟩,⟨Z883,(R (R Z1762 u100 100) u106 106),(R u62 (R u57 Z3106 57) 62),Z883⟩⟩,⟨⟨(R u65 Z128 65),Z1128,Z2170,Z3757⟩,⟨Z459,Z1331,Z2589,Z3983⟩,⟨Z651,(R u15 Z1569 15),Z2838,Z4078⟩,⟨Z932,(R u36 Z1819 36),Z3246,Z932⟩⟩,⟨⟨Z181,(R u85 Z1170 85),(R Z2221 u123 123),(R Z3896 u14 14)⟩,⟨(R Z507 u106 106),(R (R Z1390 u92 92) u123 123),Z2639,Z4006⟩,⟨(R u15 Z730 15),Z1608,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4126⟩,⟨Z984,(R u101 Z1896 101),Z3321,Z984⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1022,(R u101 Z1934 101),Z3351⟩,⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z1196,(R u101 Z2320 101),Z3903⟩,⟨(R u15 Z517 15),(R u21 Z1452 21),(R Z2646 u123 123),Z4015⟩,⟨(R (R u15 Z745 15) u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2903,Z4141⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1060 85),(R u101 Z1995 101),Z3505⟩,⟨Z371,Z1225,(R u112 Z2467 112),Z3925⟩,⟨Z547,Z1511,(R u101 (R u85 Z2745 85) 101),Z4036⟩,⟨(R u112 Z822 112),(R u101 (R u65 Z1692 65) 101),(R u121 Z2933 121),(R u112 Z822 112)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1085 21),Z2064,Z3651⟩,⟨(R u1 Z421 1),(R u121 Z1271 121),Z2541,(R Z3947 u14 14)⟩,⟨Z596,Z1554,Z2812,Z4060⟩,⟨Z920,(R u36 Z1773 36),(R u121 Z3150 121),Z920⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1140 21),Z2198,Z3813⟩,⟨(R u42 Z474 42),(R Z1338 u92 92),Z2594,Z3988⟩,⟨(R (R Z670 u69 69) u79 79),Z1580,Z2850,Z4089⟩,⟨(R Z957 u20 20),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z3260 u123 123),(R Z957 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1034,(R u101 Z1941 101),Z3412⟩,⟨Z288,(R Z1205 u20 20),Z2399,Z3910⟩,⟨Z521,(R u85 Z1475 85),Z2686,(R Z4019 u20 20)⟩,⟨(R u15 Z782 15),Z1641,Z2909,Z4147⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1065 85),Z2011,Z3521⟩,⟨Z400,Z1230,(R u112 Z2479 112),Z3932⟩,⟨(R Z559 u79 79),(R Z1521 u14 14),Z2766,Z4043⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R u121 Z2941 121),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1106 85),(R u121 Z2102 121),Z3668⟩,⟨(R u65 Z441 65),Z1288,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3954 u14 14)⟩,⟨(R Z614 u92 92),(R u15 Z1559 15),Z2816,Z4066⟩,⟨Z924,Z1785,(R u62 (R u46 Z3178 46) 62),Z924⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1157 85),Z2205,Z3821⟩,⟨Z486,Z1352,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3992⟩,⟨(R Z720 u110 110),Z1588,Z2856,Z4093⟩,⟨Z969,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3299,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1039 u92 92),(R u37 Z1960 37),Z3488⟩,⟨Z293,Z1216,(R (R Z2403 u45 45) u48 48),Z3914⟩,⟨Z528,(R u85 Z1488 85),(R (R Z2699 u100 100) u124 124),(R Z4026 u20 20)⟩,⟨Z814,Z1656,(R u57 Z2924 57),Z4153⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1073 85),(R (R Z2035 u38 38) u48 48),Z3546⟩,⟨Z404,(R u57 Z1239 57),(R u112 (R Z2484 u110 110) 112),Z3936⟩,⟨Z566,Z1537,Z2791,Z4049⟩,⟨(R u85 (R u65 Z868 65) 85),(R u42 Z1732 42),(R (R u121 Z2945 121) u123 123),(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1110 85),(R u46 (R u42 Z2124 42) 46),Z3694⟩,⟨(R u65 Z449 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3960 u14 14)⟩,⟨Z618,(R u15 Z1563 15),Z2830,Z4073⟩,⟨Z928,Z1811,(R (R (R Z3233 u59 59) u64 64) u191 191),Z928⟩⟩,⟨⟨Z175,(R u85 Z1167 85),(R Z2217 u123 123),Z3866⟩,⟨Z497,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2626,Z4002⟩,⟨(R u15 Z725 15),(R Z1603 u79 79),Z2875,Z4101⟩,⟨Z980,(R u101 Z1892 101),Z3317,Z980⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1050 21),(R u37 Z1972 37),Z3496⟩,⟨Z332,Z1220,(R u112 Z2414 112),Z3921⟩,⟨Z532,Z1500,(R u37 (R u21 Z2719 21) 37),(R Z4030 u20 20)⟩,⟨(R u112 Z818 112),(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),Z4161⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1078 21),(R u112 Z2052 112),Z3598⟩,⟨(R u1 Z414 1),(R u57 Z1251 57),Z2488,(R (R Z3943 u14 14) u20 20)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1548 u126 126),(R Z2803 u126 126),Z4055⟩,⟨Z901,Z1765,(R u62 (R u57 Z3112 57) 62),Z901⟩⟩,⟨⟨(R u65 Z129 65),Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3765⟩,⟨Z462,Z1334,Z2590,Z3984⟩,⟨Z654,(R u15 Z1570 15),Z2839,Z4083⟩,⟨Z934,(R u36 Z1822 36),Z3252,Z934⟩⟩,⟨⟨Z184,(R u85 Z1171 85),(R Z2222 u123 123),Z3899⟩,⟨(R Z509 u106 106),(R (R Z1391 u92 92) u123 123),(R Z2641 u123 123),Z4007⟩,⟨(R u15 Z731 15),Z1609,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4127⟩,⟨Z985,(R u101 Z1898 101),Z3322,Z985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
