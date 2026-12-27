import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597547) (lf 57349) (lf 57349)) (lf 16711688373) (lf 68725987057749) (lf 3522833)) (node (lf 7674638256168252850316) (lf 17114325179) (lf 8634112179769926238370) (lf 3408201)) (node (lf 1368227) (lf 12175328519692063703106) (lf 110016824868412175078228012) (lf 3506545)) (node (lf 4228259887) (lf 1080987069898670284) (lf 2056371) (lf 15033720928))) (node (node (node (lf 4630585349) (lf 16644735060) (lf 4630585349) (lf 4630585349)) (lf 9224227824150620029082) (lf 123709890977949) (lf 3326245)) (node (lf 810733704834072708) (lf 565315) (lf 13208364209916567371814) (lf 3424597)) (node (lf 6912598055) (lf 7315628109) (lf 62129856897071) (lf 3359103)) (node (lf 62126769446959) (lf 14698569875) (lf 8523849851) (lf 14362673238))) (node (node (node (lf 11208351879) (lf 131956428636256) (lf 11208351879) (lf 11208351879)) (lf 68723570745373) (lf 15101288663) (lf 3326257)) (node (lf 12550643867) (lf 97926681115943859833552900) (lf 7584161893) (lf 3408225)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 8855513644349823500462) (lf 123154966773776)) (node (lf 132503030833297) (lf 990909030104334484) (lf 1711436586065559612) (lf 125356405981236))) (node (node (node (lf 95118293082253) (lf 139653412798566) (lf 95118293082253) (lf 95118293082253)) (lf 7084401006900703232156) (lf 1144037465285902542) (lf 3350935)) (node (lf 1564823) (lf 127007486173319) (lf 876643) (lf 3457383)) (node (lf 3288702989) (lf 62128917192783) (lf 1085498367919390896) (lf 10469859356)) (node (lf 1387141674136125476) (lf 136354476007638) (lf 3187075) (lf 15772155968)))) (node (node (node (node (lf 1204357) (lf 2031811) (lf 1204357) (lf 1204357)) (lf 16644571316) (lf 68725987057693) (lf 3473689)) (node (lf 10134659219) (lf 1441187619047702576) (lf 13134550210374361710628) (lf 3539273)) (node (lf 55528894341157) (lf 1695939) (lf 139104396091597) (lf 3506547)) (node (lf 7449468967) (lf 5839167571) (lf 1126035161941164210) (lf 1925283))) (node (node (node (lf 11074183301) (lf 125358687682646) (lf 11074183301) (lf 11074183301)) (lf 68723839311931) (lf 123709890928845) (lf 3326247)) (node (lf 188423) (lf 1614019) (lf 128108608413863) (lf 3359063)) (node (lf 127005338443943) (lf 14832771277) (lf 69826438291503) (lf 3473791)) (node (lf 11216124826914795126800) (lf 186922681647172) (lf 8523833403) (lf 1376363))) (node (node (node (lf 13356032135) (lf 126459138850916) (lf 13356032135) (lf 13356032135)) (lf 139101174472891) (lf 17114603735) (lf 3473717)) (node (lf 1279055281468424204) (lf 954875284410613892) (lf 128108608659625) (lf 3514795)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 62129856946225) (lf 139647641436176)) (node (lf 132504104607889) (lf 188022327492630) (lf 139105000063164) (lf 131953475846196))) (node (node (node (lf 918828892453707908) (lf 2031851) (lf 918828892453707908) (lf 918828892453707908)) (lf 69823350956091) (lf 23623114844) (lf 3473729)) (node (lf 15100813469) (lf 5436399685) (lf 1925347) (lf 3178861)) (node (lf 7315365933) (lf 62128917192781) (lf 1007699) (lf 139648446742556)) (node (lf 1387141674136125476) (lf 1810651) (lf 3260675) (lf 139650862661696)))) (node (node (node (node (lf 1335431) (lf 17047249022) (lf 1335431) (lf 1335431)) (lf 4228341787) (lf 68725718491165) (lf 3277083)) (node (lf 7748434236364146507923) (lf 175926223011888) (lf 1062977070778040516) (lf 3260747)) (node (lf 125905692598437) (lf 1679437) (lf 130307497500845) (lf 3219847)) (node (lf 12819243183) (lf 5839151123) (lf 17114783975) (lf 16912769148))) (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 35738221977629) (lf 123709890863261) (lf 3260715)) (node (lf 14429642899) (lf 1613893) (lf 8781695141208057757862) (lf 3490135)) (node (lf 11342766245) (lf 15906480325) (lf 140203907735783) (lf 10939924496)) (node (lf 106114751783057) (lf 119311307530389) (lf 17114816731) (lf 16912810108))) (node (node (node (lf 73735) (lf 16644866148) (lf 73735) (lf 73735)) (lf 139101174472885) (lf 2089185) (lf 3408183)) (node (lf 103914386186381) (lf 5839118407) (lf 136905372803301) (lf 3391845)) (node (lf 1433763) (lf 1695943) (lf 13577312605488510992464) (lf 105563585773596)) (node (lf 483379) (lf 14564384967) (lf 2089087) (lf 12885450816))) (node (node (node (lf 11745239183) (lf 17047576702) (lf 11745239183) (lf 11745239183)) (lf 8523341883) (lf 15101305049) (lf 3178821)) (node (lf 106113677893777) (lf 7046995977) (lf 62129722662989) (lf 3211631)) (node (lf 15906250925) (lf 62128917192721) (lf 679987) (lf 12080930868)) (node (lf 12685058197) (lf 1810525) (lf 3416479) (lf 14362894422)))) (node (node (node (node (lf 873787397950718084) (lf 126458065109076) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685107355) (lf 105181121517887267174711324) (lf 3522845)) (node (lf 99516339626117) (lf 12953559217) (lf 1062977070777794724) (lf 3359055)) (node (lf 125906229436549) (lf 5436448781) (lf 9298226494919463764140) (lf 3441021)) (node (lf 16040452239) (lf 14698586323) (lf 16712130777) (lf 12886278208))) (node (node (node (lf 2617434119) (lf 125359358771296) (lf 2617434119) (lf 2617434119)) (lf 68723839311901) (lf 139103053717661) (lf 3506479)) (node (lf 18790662152) (lf 5704818693) (lf 1908841) (lf 3293533)) (node (lf 11342749833) (lf 8707854109071898083468) (lf 132507191861423) (lf 9664225296)) (node (lf 97318390276241) (lf 121510330671253) (lf 2072701) (lf 13087703092))) (node (node (node (lf 92918464454789) (lf 15772467302) (lf 92918464454789) (lf 92918464454789)) (lf 103915996946589) (lf 17114521807) (lf 3522871)) (node (lf 8117414157133615939724) (lf 6912794631) (lf 1080992019110461608) (lf 3539301)) (node (lf 1053944579064430754) (lf 16040714383) (lf 13577312604388730732592) (lf 117658213859356)) (node (lf 12550824083) (lf 136904298930391) (lf 210015244632126) (lf 123158187999296))) (node (node (node (lf 44533509398537) (lf 16913465468) (lf 44533509398537) (lf 44533509398537)) (lf 140200686117051) (lf 1859683) (lf 3227975)) (node (lf 319523) (lf 1477237857751449608) (lf 68726792429645) (lf 3408241)) (node (lf 15906218125) (lf 132506252353741) (lf 2023635) (lf 1597603)) (node (lf 170428463464470) (lf 68725718605909) (lf 3383707) (lf 15302418532))))) (node (node (node (node (node (lf 155655) (lf 16107044931) (lf 155655) (lf 155655)) (lf 16711590057) (lf 53332555767837) (lf 3375385)) (node (lf 7674638256168252850312) (lf 17114325167) (lf 1876069) (lf 3424585)) (node (lf 1466531) (lf 1695949) (lf 139104396091621) (lf 3539313)) (node (lf 7449485359) (lf 1008921229322190992) (lf 1859795) (lf 15302156388))) (node (node (node (lf 4630814725) (lf 138552693194836) (lf 4630814725) (lf 4630814725)) (lf 1548349) (lf 139103053766869) (lf 3211559)) (node (lf 1237015) (lf 581699) (lf 13208337187768711561254) (lf 3473749)) (node (lf 6912532487) (lf 7315496973) (lf 69826572574799) (lf 3383707)) (node (lf 62126769446957) (lf 1744981) (lf 8389615707) (lf 15033761888))) (node (node (node (lf 13355835527) (lf 16644833376) (lf 13355835527) (lf 13355835527)) (lf 95509714830349899919622172) (lf 17114603739) (lf 3375413)) (node (lf 14698127515) (lf 125908377247941) (lf 1621357445551800420) (lf 3440993)) (node (lf 385069) (lf 5302181903) (lf 9372026984762365821102) (lf 125353990062096)) (node (lf 106114751733905) (lf 990910679573102740) (lf 14020088513050138345532) (lf 126455917625396))) (node (node (node (lf 112710479126669) (lf 16107044971) (lf 112710479126669) (lf 112710479126669)) (lf 9298023808194401697964) (lf 1843297) (lf 3375425)) (node (lf 855771900466610318) (lf 127008023044231) (lf 1007723) (lf 3506535)) (node (lf 7315267629) (lf 53331750412305) (lf 1085498367650955440) (lf 131951865233436)) (node (lf 1387141674136125476) (lf 6241869907) (lf 3195139) (lf 131954281152576)))) (node (node (node (node (lf 1335429) (lf 16912449603) (lf 1335429) (lf 1335429)) (lf 1531963) (lf 68725718556749) (lf 3490073)) (node (lf 12013707411) (lf 1441187619047702576) (lf 13134568226422339960868) (lf 3162443)) (node (lf 55528894275589) (lf 1794255) (lf 139104396091565) (lf 3252619)) (node (lf 4228243471) (lf 6107603027) (lf 17114800375) (lf 16107462768))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 33539064504349) (lf 139103322218709) (lf 3162411)) (node (lf 5838659591) (lf 1630403) (lf 131407143526567) (lf 3408215)) (node (lf 127004935774343) (lf 15906513101) (lf 69826438094895) (lf 3506559)) (node (lf 106114751783081) (lf 1531274456545771588) (lf 17114833147) (lf 1925288))) (node (node (node (lf 7305658333200028598407) (lf 15301697636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 103916399665309) (lf 1843415) (lf 3506485)) (node (lf 1279072873654468620) (lf 1026932878448541828) (lf 136905372803303) (lf 3539297)) (node (lf 1433773) (lf 1712335) (lf 62129856913457) (lf 10940022812)) (node (lf 434227) (lf 1540278906820018198) (lf 139104999932092) (lf 16644472884))) (node (node (node (lf 1171471) (lf 16912449643) (lf 1171471) (lf 1171471)) (lf 4362592303) (lf 193520556802128) (lf 3506497)) (node (lf 12953329809) (lf 4765294601) (lf 2056427) (lf 3244397)) (node (lf 7315234829) (lf 7584096337) (lf 1007667) (lf 1376291)) (node (lf 169328817643556) (lf 16846135515) (lf 3293443) (lf 14227767363)))) (node (node (node (node (lf 1597575) (lf 117661971955796) (lf 1597575) (lf 1597575)) (lf 8254873627) (lf 105180088500219139439820828) (lf 3375389)) (node (lf 99516339626131) (lf 12953575613) (lf 1062977070778040484) (lf 3293515)) (node (lf 125906229469349) (lf 5436448837) (lf 139104127393965) (lf 3375485)) (node (lf 16040468655) (lf 6107586579) (lf 17114783959) (lf 17046683683))) (node (node (node (lf 1543577607) (lf 16644751446) (lf 1543577607) (lf 1543577607)) (lf 68723839311925) (lf 139103322218653) (lf 3309867)) (node (lf 14429642887) (lf 5704884293) (lf 9076843046387410583718) (lf 3539287)) (node (lf 11879653543) (lf 13758931085) (lf 132507192058063) (lf 11275468816)) (node (lf 132504104607919) (lf 117112149942421) (lf 17114816699) (lf 17047027838))) (node (node (node (lf 73733) (lf 138553766936676) (lf 73733) (lf 73733)) (lf 106115557073053) (lf 17114554583) (lf 3424567)) (node (lf 103914654638229) (lf 6912860231) (lf 132506789388457) (lf 3424613)) (node (lf 1532079) (lf 16040714439) (lf 13577312605488510992432) (lf 10469531676)) (node (lf 417811) (lf 9076770979996205891734) (lf 210015244730478) (lf 13087801408))) (node (node (node (lf 13892722831) (lf 16644964464) (lf 13892722831) (lf 13892722831)) (lf 8523341871) (lf 15101272273) (lf 3293509)) (node (lf 123705863938193) (lf 1477237857751449668) (lf 62129722662957) (lf 3285391)) (node (lf 12684992677) (lf 132506252353743) (lf 1666398938913718322) (lf 12885426211)) (node (lf 12148056213) (lf 53332555817045) (lf 3449251) (lf 15033172035)))) (node (node (node (node (lf 1089541) (lf 14227955796) (lf 1089541) (lf 1089541)) (lf 12819325107) (lf 105181121531399715324264476) (lf 3178789)) (node (lf 117108525670533) (lf 12953559201) (lf 1892455) (lf 3277139)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 1957999) (lf 3473789)) (node (lf 8781505959783715618958) (lf 14295916691) (lf 16712016089) (lf 1376323))) (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 33538661785629) (lf 139103053652125) (lf 3178801)) (node (lf 2293768) (lf 6778560517) (lf 62129454243941) (lf 3342685)) (node (lf 15637749925) (lf 1695823) (lf 140203773452495) (lf 13087408144)) (node (lf 132503030833321) (lf 990910679573217476) (lf 68726792364093) (lf 116560312827956))) (node (node (node (lf 92368171745412) (lf 131956831289446) (lf 92368171745412) (lf 92368171745412)) (lf 139100905971885) (lf 1761487) (lf 3244349)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 1925227) (lf 3359079)) (node (lf 1417261) (lf 1712209) (lf 132507192107185) (lf 123155772080156)) (node (lf 837768498751226002) (lf 136904298930389) (lf 1720444884832075838) (lf 125357211287616))) (node (node (node (lf 10035389090457605750792) (lf 17047683198) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12953575599) (lf 6913040483) (lf 3293511)) (node (lf 417827) (lf 1477237857751433224) (lf 68726792429613) (lf 3441009)) (node (lf 8707709976289488437388) (lf 123709085556881) (lf 2023603) (lf 14228414548)) (node (lf 170427658059798) (lf 51133398294557) (lf 3178765) (lf 15435874371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107724912) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16711688361) (lf 68725987057741) (lf 3408153)) (node (lf 7674638256168252833928) (lf 1581121) (lf 13134568226422340206660) (lf 3457353)) (node (lf 1859747) (lf 1679555) (lf 132507057823949) (lf 3359091)) (node (lf 4228243495) (lf 1080978823360118928) (lf 1859763) (lf 15436374118))) (node (node (node (lf 13221568645) (lf 139652204838996) (lf 13221568645) (lf 13221568645)) (lf 35738222026805) (lf 121510733455517) (lf 3227943)) (node (lf 188435) (lf 680003) (lf 13208364209916567142438) (lf 3490133)) (node (lf 10847144907794593103878) (lf 100344827939109294114897932) (lf 69826572574767) (lf 3408255)) (node (lf 62126769446929) (lf 1531274456545771588) (lf 8389615675) (lf 15302197348))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 95509714816837451367415836) (lf 1843419) (lf 3391797)) (node (lf 12550627475) (lf 117111747289221) (lf 132506789404901) (lf 3473761)) (node (lf 483373) (lf 7449731087) (lf 9372022478413690945710) (lf 131951059927056)) (node (lf 132504104607913) (lf 1761367) (lf 1711436585126035516) (lf 12080472116))) (node (node (node (lf 112711552868493) (lf 16108052592) (lf 112711552868493) (lf 112711552868493)) (lf 1564735) (lf 193520556802128) (lf 3408193)) (node (lf 10805813393) (lf 963883583311200390) (lf 1941739) (lf 3539303)) (node (lf 4094009381) (lf 6510223437) (lf 1085497268139327664) (lf 16644276252)) (node (lf 169328817643570) (lf 6241869851) (lf 3227907) (lf 16644571200)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 4228358203) (lf 51132995575837) (lf 3522841)) (node (lf 12013723795) (lf 175926223028284) (lf 130307766132933) (lf 3195211)) (node (lf 10773132750418740527108) (lf 1794243) (lf 139104127590605) (lf 3449251)) (node (lf 7449600047) (lf 5704933395) (lf 16712130791) (lf 2031651))) (node (node (node (lf 13221798021) (lf 14362173526) (lf 13221798021) (lf 13221798021)) (lf 68723570860085) (lf 123709890928797) (lf 3195179)) (node (lf 712727) (lf 1728707) (lf 9076870068535266394310) (lf 3424599)) (node (lf 127005338427527) (lf 14027432077) (lf 110621361578709332567638062) (lf 3539327)) (node (lf 97318524493969) (lf 186923151433796) (lf 16980599003) (lf 16107503728))) (node (node (node (lf 1122313) (lf 15772450916) (lf 1122313) (lf 1122313)) (lf 139100906021045) (lf 17114603727) (lf 3522869)) (node (lf 1279072875734867994) (lf 1026937276495052932) (lf 132506789404841) (lf 3228003)) (node (lf 1417379) (lf 16040730831) (lf 62129856716849) (lf 11275567132)) (node (lf 3959857203) (lf 188022327394326) (lf 1139548160517701820) (lf 138550545711156))) (node (node (node (lf 9731956871) (lf 16913358972) (lf 9731956871) (lf 9731956871)) (lf 8523358271) (lf 23623114832) (lf 3522881)) (node (lf 15100813457) (lf 5436399625) (lf 1941613) (lf 3309933)) (node (lf 11879686309) (lf 6510223377) (lf 811091) (lf 1376419)) (node (lf 12148170901) (lf 1794259) (lf 3326211) (lf 14228676692)))) (node (node (node (node (lf 1335443) (lf 123159530176596) (lf 1335443) (lf 1335443)) (lf 12819341499) (lf 105181121531399715726983196) (lf 3440925)) (node (lf 117108525670547) (lf 12953575601) (lf 1044961022799544484) (lf 3342667)) (node (lf 125905424130181) (lf 6241787981) (lf 8855504637150434525356) (lf 3391869)) (node (lf 12819226791) (lf 102157552558725185994768402) (lf 16577781975) (lf 17046986878))) (node (node (node (lf 2617319431) (lf 138552827412566) (lf 2617319431) (lf 2617319431)) (lf 35738221912093) (lf 139103053717709) (lf 3326251)) (node (lf 2293782) (lf 6778626117) (lf 9076870068535266164902) (lf 3178845)) (node (lf 11342766217) (lf 15906611405) (lf 132507192058031) (lf 98965710602256)) (node (lf 132503030849681) (lf 121510599237829) (lf 16846119099) (lf 105565196386356))) (node (node (node (lf 139273) (lf 139653278580836) (lf 139273) (lf 139273)) (lf 139101174472877) (lf 1794263) (lf 3473719)) (node (lf 8117288054694580748428) (lf 6912925767) (lf 136904835899561) (lf 3457381)) (node (lf 1532067) (lf 13893165199) (lf 13577312605488510795824) (lf 13087506460)) (node (lf 12550840499) (lf 123709622509781) (lf 1720444884832075838) (lf 116561118134336))) (node (node (node (lf 11745222791) (lf 138554572243056) (lf 11745222791) (lf 11745222791)) (lf 11732696719620923932718) (lf 15101206689) (lf 3342661)) (node (lf 123708011454621) (lf 1477224662940811272) (lf 68727060930637) (lf 3342703)) (node (lf 15906218149) (lf 123709085573265) (lf 2056439) (lf 12886237248)) (node (lf 846776247694688404) (lf 68725987057755) (lf 3514795) (lf 15033983072)))) (node (node (node (node (lf 872488965) (lf 15772319828) (lf 872488965) (lf 872488965)) (lf 12550824091) (lf 123709890978005) (lf 3227941)) (node (lf 117110136348821) (lf 869299194305052832) (lf 61029808136231) (lf 3375445)) (node (lf 8412490009117514285188) (lf 7315497029) (lf 69826572574823) (lf 3506557)) (node (lf 1450033) (lf 14698602707) (lf 136905708339416) (lf 1597608))) (node (node (node (lf 11208302727) (lf 15033262176) (lf 11208302727) (lf 11208302727)) (lf 68723570810925) (lf 8265136760400524181660) (lf 3211569)) (node (lf 1270064576834265106) (lf 55531042086981) (lf 7047274597) (lf 3318163)) (node (lf 15637815465) (lf 5436465223) (lf 140203773452463) (lf 116557896908816)) (node (lf 106114751766673) (lf 990910679573217428) (lf 1711436586065690716) (lf 117659824472116))) (node (node (node (lf 9887797121270329483268) (lf 16644882534) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 139100905971869) (lf 2089175) (lf 3277117)) (node (lf 8117414157133615890572) (lf 98531217821735768159698950) (lf 893035) (lf 3408231)) (node (lf 3288703013) (lf 6510223439) (lf 1085498367919587536) (lf 125354795368476)) (node (lf 1482805) (lf 123159866687700) (lf 1148555360443678910) (lf 126456722931776))) (node (node (node (lf 6493974569610265067656) (lf 139654889193596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 140200686117039) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 811043) (lf 745549) (lf 110016382146554406048989228) (lf 3457393)) (node (lf 1433647) (lf 132505178579089) (lf 2056419) (lf 14362001443)) (node (lf 170428463366166) (lf 68725718605853) (lf 3244301) (lf 15436636262))))) (node (node (node (node (node (lf 1106053) (lf 2031683) (lf 1106053) (lf 1106053)) (lf 12886376616) (lf 53332555702301) (lf 3424537)) (node (lf 1812127763) (lf 35738356260913) (lf 13134568226422340206628) (lf 3490121)) (node (lf 1351717) (lf 1794253) (lf 132507057823917) (lf 3391859)) (node (lf 3154436111) (lf 1728595) (lf 1728691) (lf 1335403))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 35738222026781) (lf 139103053766813) (lf 3309863)) (node (lf 5838659603) (lf 811075) (lf 131407277777095) (lf 3539285)) (node (lf 96218610196615) (lf 14027432133) (lf 69826438291535) (lf 3441023)) (node (lf 11215908654132681342992) (lf 186923151433810) (lf 8523833435) (lf 15436415078))) (node (node (node (lf 13355901063) (lf 139653010145376) (lf 13355901063) (lf 13355901063)) (lf 106115557187741) (lf 15101255887) (lf 3424565)) (node (lf 1286173) (lf 125908377182341) (lf 136904835916005) (lf 3490145)) (node (lf 483375) (lf 12322920481182758518798) (lf 1974385) (lf 16644177936)) (node (lf 132503030800529) (lf 188022327492678) (lf 139105000063196) (lf 15772057652))) (node (node (node (lf 112711552966797) (lf 2031723) (lf 112711552966797) (lf 112711552966797)) (lf 4362592315) (lf 193520556802128) (lf 3440961)) (node (lf 12953329821) (lf 1035941177349128326) (lf 1958123) (lf 3309929)) (node (lf 7315234853) (lf 7583965261) (lf 1007715) (lf 138548935098396)) (node (lf 169328347856932) (lf 8255135771) (lf 3252619) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 17046683715) (lf 1204359) (lf 1204359)) (lf 4094124083) (lf 68725718556701) (lf 3244315)) (node (lf 12013756563) (lf 175926223028272) (lf 130307497435301) (lf 3244363)) (node (lf 10773348923200854310916) (lf 1053962173398220994) (lf 139104127590573) (lf 3187075)) (node (lf 91277957943850287122137102) (lf 6107619411) (lf 16712130775) (lf 2031779))) (node (node (node (lf 7231862348606289805445) (lf 15772336214) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35738221977645) (lf 139103322218701) (lf 3244331)) (node (lf 5838659603) (lf 1859779) (lf 9076870068535266394278) (lf 3473751)) (node (lf 783718705347707014) (lf 14832738501) (lf 110621361574202983892762670) (lf 85771570872336)) (node (lf 132503030849705) (lf 119311307530437) (lf 16980598971) (lf 2031784))) (node (node (node (lf 1140924423) (lf 131956697071716) (lf 1140924423) (lf 1140924423)) (lf 139100906021021) (lf 1843407) (lf 3359031)) (node (lf 1279072875734867980) (lf 1630279) (lf 136904835915945) (lf 3375461)) (node (lf 1532077) (lf 14027448463) (lf 62129722695729) (lf 98966515908636)) (node (lf 3557187603) (lf 119311441748167) (lf 139104060407996) (lf 139650057355316))) (node (node (node (lf 113809185431687) (lf 17046683755) (lf 113809185431687) (lf 113809185431687)) (lf 69823350956079) (lf 193520556802128) (lf 3547567)) (node (lf 15101075617) (lf 5436383241) (lf 68727060930661) (lf 3342701)) (node (lf 12685025453) (lf 7583965201) (lf 811059) (lf 12080021539)) (node (lf 12685058213) (lf 2056411) (lf 3350935) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 125358553464916) (lf 1597587) (lf 1597587)) (lf 12685107379) (lf 105181121531399715726917660) (lf 3490077)) (node (lf 117110136283283) (lf 12953575585) (lf 1062975421309026468) (lf 3391821)) (node (lf 125906229502117) (lf 7315529805) (lf 9298240007368015970476) (lf 3416479)) (node (lf 16040452263) (lf 14430150867) (lf 16712130793) (lf 12080971828))) (node (node (node (lf 4764803079) (lf 139652339056726) (lf 4764803079) (lf 4764803079)) (lf 68723839311917) (lf 121510330736797) (lf 3457327)) (node (lf 18790662152) (lf 6778691653) (lf 9076870067985174806694) (lf 3277149)) (node (lf 11879653541) (lf 15906480269) (lf 140203907735727) (lf 105562780467216)) (node (lf 106114751766697) (lf 119311307415701) (lf 9372081034554964132026) (lf 12080144436))) (node (node (node (lf 92918464454791) (lf 15435915366) (lf 92918464454791) (lf 92918464454791)) (lf 139101174472861) (lf 2089179) (lf 3506487)) (node (lf 8117414157133615939732) (lf 5839052807) (lf 136905372803241) (lf 3506533)) (node (lf 1925307) (lf 1958095) (lf 13577312605488242360368) (lf 116558702215196)) (node (lf 12148170899) (lf 136903762043093) (lf 210015244730430) (lf 117660629778496))) (node (node (node (lf 44531361882121) (lf 139654083887216) (lf 44531361882121) (lf 44531361882121)) (lf 12953575611) (lf 1013430876934635680) (lf 3211591)) (node (lf 303139) (lf 1477237857080344584) (lf 68727060930605) (lf 3375473)) (node (lf 15906349229) (lf 132505178595473) (lf 2023651) (lf 1335363)) (node (lf 170428463464486) (lf 53332555816989) (lf 3547567) (lf 15301640259)))) (node (node (node (node (lf 2483101701) (lf 131955623329876) (lf 2483101701) (lf 2483101701)) (lf 16845856923) (lf 139103322218715) (lf 3309861)) (node (lf 117110136283269) (lf 1597507) (lf 13208364209916567371846) (lf 3391829)) (node (lf 1368103) (lf 5167947789) (lf 62129856897103) (lf 3539325)) (node (lf 35737416622097) (lf 14430134419) (lf 2056315) (lf 14228455508))) (node (node (node (lf 13355786375) (lf 15772418144) (lf 13355786375) (lf 13355786375)) (lf 68723570810909) (lf 9298167940976811278492) (lf 3244337)) (node (lf 10537361555) (lf 55531042021381) (lf 7584161895) (lf 3375457)) (node (lf 15637749897) (lf 7449747535) (lf 131407143362735) (lf 117657408552976)) (node (lf 132504104607917) (lf 972894631594852500) (lf 1711436586065690684) (lf 123157382692916))) (node (node (node (lf 86321394720901) (lf 138553901154406) (lf 86321394720901) (lf 86321394720901)) (lf 139100905906333) (lf 2089167) (lf 3277119)) (node (lf 1319067) (lf 127008023109831) (lf 909419) (lf 3424615)) (node (lf 4094042157) (lf 7583965263) (lf 1085498367919587504) (lf 126454307012636)) (node (lf 33538661834789) (lf 136354006221012) (lf 3162371) (lf 12885778496))) (node (node (lf 7674638247921714299016) (lf 17114341567) (lf 15504023779) (lf 3375433)) (node (lf 1351843) (lf 745551) (lf 110016824881924623630434348) (lf 3482023)) (node (lf 3288719399) (lf 132506252353681) (lf 2056403) (lf 14362632278)) (node (lf 12953493673) (lf 53332555767885) (lf 3293453) (lf 1925187))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf1a43fc2d5078d 0x1c34361488185b6 0x16842eb48838c0e 0x221e1c483c8910b) (w 0x22262de85690749 0x9e613c827d02b1 0x1b4213ec5690bad 0x223637c888b8e2e)) (q (w 0x223e2fc86a90799 0x224e05c88918c06 0x1aa244ac1cb03c9 0x1c8c32748978e46) (w 0x7e444dc6031133 0x1c5244ec1cb016a 0x2286360889f8e2e 0x229623488a38b7a))) (q (q (w 0x177c2f0861b021d 0x2b405a48a7800a 0x22ae28e85d49153 0xef4281802b0595) (w 0xe642d685c70776 0x22be44b8602915b 0x175c458c56b03f1 0x17d439386571167)) (q (w 0x22d635686b10be6 0xef245bc5710791 0x7e245cc5c70afe 0x16ac2e348bb8396) (w 0x22fe1c483a6917b 0x1c4c460c7230e41 0x231645a83c89187 0x16f4463c89f0df1)))) (q (q (q (w 0x8c40f248c98aa2 0x1f02466c5711197 0x233e3e487cd0a06 0x207c4118503102d) (w 0x234e2ba85c691a3 0x235613b827b02b1 0x172a46bc47b093d 0x1c8c34e48d98b56)) (q (w 0x3bc3f248db8d52 0x1c3430a48dd9086 0x78406788df8c8e 0x17e4382857291c3) (w 0x238e38b86648e0b 0x1afa128c25111b1 0x239e39088e58e46 0x236c1d448e988da))) (q (q (w 0x23b6386864691d7 0x11b2477c6bf08d9 0x1aba478c5f50d8e 0x190a479c6e10dfe) (w 0x15b424448f59132 0x23e638b869e91ef 0x13543ed48fb8d82 0x124247ec7990fca)) (q (w 0x239435448ff8a06 0x2406360846e91cb 0x190a481c69f0be2 0x1b2436349058bf2) (w 0x1912484c66b120f 0xa26144890b91c6 0x84e1f382130179 0x1a821f3c5a10ba5))))) (q (q (q (q (w 0xeac30a890d8e1a 0x192c0f3490f819e 0x174a488c6a50bea 0x24561e389138ad2) (w 0xa4248bc5a10ba9 0x16ac2e449198cca 0x247613685d69237 0x1c8c331491f8b42)) (q (w 0x248e331828e9243 0x11aa492c7210bf2 0x226433143e587ca 0x6de0db815888d7) (w 0x61e0c5818703ed 0x7820c5c1cb03cd 0x163c41b41e18396 0x1c8c37b49278b16))) (q (q (w 0x24ae28185ce9253 0x185a496c46b051d 0x1af434946178bea 0x24be0a483010c66) (w 0xd0e1a183451229 0xd160a485ef0c69 0x122231ac3970779 0x9742e549158ade)) (q (w 0x24ce28e85d89263 0x191249ac4390779 0x202400c49378e2e 0x14242e748098f1e) (w 0x1b2432549398876 0xea249ec6a51277 0x1bfc35149119222 0x12241d4893f8daa)))) (q (q (q (w 0x248649087209283 0xeb2492c9250bb1 0x1b2435249439206 0x251e27685ce928b) (w 0x175a36dc7230db5 0x15c41d449498b4e 0x18ce31981489297 0x1c824a6c42b11b1)) (q (w 0x9f41e449299252 0x254620480ce929f 0x7ea235c46b0519 0x1c624a9c5f90c9e) (w 0x255e0f2895591da 0x2566204823f0b82 0x17024adc70d0e31 0x242c0f2495d92aa))) (q (q (w 0x258613681f692bf 0x11ae136846b03ed 0xa34471c8e30e29 0x16d62da858892c7) (w 0x1ab24b2c57103c9 0x259e39386ad8e1a 0x1c343414969878e 0xbe44b6c6c312d7)) (q (w 0x194a4b8c46d12df 0x7dc329c7270e1a 0x1c2c2f249738bae 0x25de002862f12eb) (w 0x124424a81750a2d 0x93412d815892f3 0x144ba868e92f7 0x22842e049758602)))))) (q (q (q (q (q (w 0x121a4bfc46f12fb 0x1c5c34049818ace 0x9b414749838d3e 0x261e2868492930b) (w 0x7da4c4c56f03ed 0x97c0ac498b8396 0x239c2eb498d849e 0x17b62f785ec931f)) (q (w 0xe942f7c56d0909 0x1a7e2f8869f0da2 0x1b46395890708c9 0x195c358c6c90d61) (w 0x17e435f84689323 0x262a354c3c70d52 0x16b42c4499384da 0x265e20183a6932b))) (q (q (w 0x17024ccc3dd0b39 0xdac236499b8b42 0x267e450846e933b 0x11a44d0c9090519) (w 0x269615b87da9347 0xd444d3c2ab05c9 0x26ae10287a09353 0x17024d6c2230539)) (q (w 0x242c146496392c6 0x8cc4d7c1e51217 0xdac23749b18396 0x17c44dac6c11367) (w 0x11a24dcc715136f 0xf442ce497d92fa 0x26f61eb859c9377 0xaac4dd835105c9)))) (q (q (q (w 0x1244d442e58092 0x163425482e49377 0x12a62d9815885cb 0x7ea4dfc8e30b7d) (w 0x1b2434349c19322 0x15262a485be8d0f 0x17e44e1c6030169 0x193e0fd85f98c9e)) (q (w 0x2ec306c5f70c19 0x271e1b8846c938b 0xe924e4c2b70759 0x243438c49cb856e) (w 0xac42de83ad139b 0x273e249849509da 0x1c642f986a11391 0x17042b483a68d43))) (q (q (w 0x17d438c86a513a3 0x2254323864b0be6 0x1f6a2fac2330be7 0x17940024647840a) (w 0x88c44a45e58bce 0x1a9646d83c68bcf 0x157c2b1832b0a31 0x274e1ce85b491b7)) (q (w 0x2d24eac2b70f81 0x17dc32c49d78146 0x5624ecc1f70cb3 0x30406c49db8252) (w 0x17de2fb864c93bb 0x1e92326c9770291 0x1e5a4bbc7db040a 0x25b423749df840a))))) (q (q (q (q (w 0x278e1b582f293c3 0xe9a317c62f0291 0x12124f2c5bd139a 0x80c3cc49e78ace) (w 0x1a3e347830093d3 0x27ae12c824b02b1 0x1702471c8e30b89 0x1bfc37e49ed8ad2)) (q (w 0xbca4f7c6c50dfb 0x27ce23789f192da 0x27d615b84c105e5 0x27de3e782030f65) (w 0x27e63e682030f61 0x1f3a4fdc04d0175 0x100c4a149fd8406 0x28061b5894293ff))) (q (q (w 0x280e32287170c09 0x79a502c88b0d01 0x3940424a079296 0x282e34382f29413) (w 0x24b6136892d12c1 0x1824342c6ff0d09 0x23e04781da941b 0x2472507ca0d0175)) (q (w 0x199c1474a118ad6 0x285606082209427 0x11ba50bc0550e65 0x286e05d8a199106) (w 0x175a50ec50f0925 0x23e43024a1f8ad6 0x17842ef80049443 0x178610287b08bbf)))) (q (q (q (w 0x22bc1e54a238fce 0x289e0568a259152 0x12a2514c9c10795 0x288405a44a989d6) (w 0x3ec0f34a2b874e 0x26ac3eb4a2d81ee 0x181e3868606945f 0x28ce05a8a318cce)) (q (w 0xbbc2374a35851e 0x177251bc0bb075a 0x1afc4ce4a398b56 0x28f602980ba9477) (w 0x124097c101025d 0x29061eb87a0947f 0x12522a6c54d08d9 0x15c41e54a43858e))) (q (q (w 0xa4451880b8948b 0x16841368962948f 0x292e07380dc9493 0x1702526c0bf01ad) (w 0x191438a81e50ad6 0x24ec0f245f18be2 0x191238ac0b50c16 0x72c11f81e5136e)) (q (w 0x2396472846c8c8b 0x283405c493b879a 0x283616383c2936f 0x24ea484c90908dd) (w 0xdac4724a4f86d6 0x1f4196838091cb 0x30c06b4a518106 0x242e48581e281af))))))) (q (q (q (q (q (q (w 0x1622529c4ef0b79 0x16fa10fc21f043a 0x11ba52ac4f7047a 0x1b1e364836d0d8e) (w 0x79210cc21904c5 0x16342ce426391ea 0x2966198849294af 0x28cc1484a5b892a)) (q (w 0x297e11c829094bb 0x1b3a530c2030f45 0x15bc2434a638e46 0x158c195855e94cb) (w 0x29a616f83dc94cf 0x29ae1e5856d093d 0x20a536c36f05f1 0x14742e94a6f80e2))) (q (q (w 0x29ce20783a694e3 0x155a531ca630e41 0x1c343934a759252 0x131c23f84b294ef) (w 0x18406e4a798b1a 0x29f629e815894f7 0x5624adc95b0da5 0xbe253fc24704a6)) (q (w 0xd4c2a14a81936e 0x2a1650282f69507 0x2a1e2938529125d 0x154a544c70d0df5) (w 0x159c24f4a8b911a 0xeac4e685c2951b 0x1b4e38686d2951f 0x1c82548c93f0909)))) (q (q (q (w 0x29dc36f4721920a 0x1b8637f86e0920b 0x16fa53bc43108ed 0xbbc2454a9389de) (w 0x1b5637f86d48917 0x1722341ca890d05 0x147440c4a898a06 0xb544184a95903e)) (q (w 0x2a6601f84b2952f 0x2a6e2de88c70ab1 0xbea54ec57d0bb9 0xcac23b4a9f86de) (w 0x17b62f680049543 0x2a6a551c591095d 0x146c2ee4a9b8b42 0x155c34182f8954b))) (q (q (w 0x1282553c36f0a3a 0x19bc3364aa988f6 0x2aae1b785588cdb 0x2ab616a847b0945) (w 0x1732557c59f0b91 0x1772558c4ed0b3e 0x10403e4ab38952 0x24142ec4041807a)) (q (w 0x1b7e38686de956b 0x562386c42b0779 0x12b255bc2550492 0x5c42494ab988fe) (w 0x2af624685c69577 0x171c55fc57d092d 0x2b0e15b88529583 0x16da0edc10303b5))))) (q (q (q (q (w 0x139c2a245b789d6 0x150627385408a8b 0x1202173c2ab05cd 0xaa41644481855e) (w 0xb2e15482ca8593 0x150a166c2a90599 0x139428a454389ce 0x145e27285168a2b)) (q (w 0x47228cc4e50a31 0x3fc08d411d81fe 0x26f62c789bc8237 0x2a0a047c21d011d) (w 0x1374280421d89ce 0x13fe26e84fe8a03 0x49227ec4dd09f9 0xa941ca412581f2))) (q (q (w 0xb0615082c0872b 0x43216ec2a305b9 0x137c296410d81ee 0x14be26f852e8a5b) (w 0x43a23ec4e108f9 0x12f4556410f81ee 0x22b618688ac9507 0x2a9a543c4df150d)) (q (w 0x3dc4534aa7897e 0x17ae2f58004914f 0x122f1c5e30009 0x18ac0a440058bd2) (w 0x18ae31681488bd3 0x63a0a4c6310291 0x18e40c7462d8c6e 0x18c63458300831f)))) (q (q (q (w 0xc0231bc68d0601 0x1a4c18046398d22 0xc0634a83008d17 0xd1a192c6970649) (w 0x1a6c1ca43478d32 0x11f6366847c872b 0x15ca346c7070ae5 0x1c8c1a345738e12)) (q (w 0xc9638b8324868f 0x18b2346c7170d19 0x1b24305462d8dfe 0x186633786188c17) (w 0x17a2300c66f0c01 0x1c3c31845e98e1e 0x178e38885e28c63 0x18da315c7110c55))) (q (q (w 0x1c2c30e46378e22 0x189638586248c3b 0x11f2337c70b0cf1 0x1bcc002447d8e16) (w 0x5263798148800b 0x17fa31cc6f30c71 0x1af433945ff8d7a 0x19e635e867a8ce7)) (q (w 0x17aa33dc6bd0d71 0x1af434545eb8d7a 0x188633086208d17 0x1902314c6610c51) (w 0xc2400c46418cc2 0xab615680188613 0x62154c2a90031 0xa7c00c46619002)))))) (q (q (q (q (q (w 0xaae1558018853f 0x62157c2af0031 0xc3400c4305860a 0x1a463ce8018861b) (w 0x62349c7f90031 0x1f4c00c46958fda 0x1a6640680188d2f 0x6234dc8110031)) (q (w 0x1fc400c46b9900a 0x1b263fe80188d7b 0x62366c7f50031 0x1cec00c46f38f72) (w 0x663aa80188dff 0xc3a00bc017061d 0x3418747078ef2 0x4e009830e801b))) (q (q (w 0x1202187c7890e0d 0x40c0474481820a 0x19863c38660811f 0xaba14fc777053d) (w 0x3f423e42af820a 0x11f63b6869081fb 0x1a52348c7830d25 0x1dd434b46938ef6)) (q (w 0x1a5e3c886988d2b 0x1ae234cc7950d35 0x1dfc35e469b8f16 0x1af63c286c88d73) (w 0x1bca364c7810d99 0x1cc437f46cd8ee2 0x663a580188de7 0x193237fc3071159)))) (q (q (q (w 0x2022326c1cf039a 0x21a40068013002e 0x1c2632c81f88e0f 0x6ec130470b8e5a) (w 0x173c2e385650b5e 0x172a387c4d30a06 0x1c5e28a871182ee 0xef41e183310afe)) (q (w 0x2aaa391c42b1172 0x1f0a398c1a509de 0xb5c2f2473b85aa 0x1d2e1e483cd0722) (w 0x1d563e4851d0f85 0x1d3a3bcc2b710a9 0x171a3c3c2330472 0xeec19887178e2e))) (q (q (w 0xe341c589748f13 0x1ee61b582fa8f3b 0x2ec3e9ca210759 0xbea3f8c4030fdb) (w 0x252c0f247f593c2 0x5623fcc93711f2 0x17920dec1bd0362 0xda418047fd814a)) (q (w 0x75450a480186c2 0xe7c0588090900b 0x24604980bf03ae 0x24e34586ed0a01) (w 0x2524406c8e708d1 0x74c0fc481187e6 0xe924bac0a5115b 0xfcc23449e187e6))))) (q (q (q (q (w 0x230413e83a6942b 0x11a436086bf11f2 0x2aae229870684fb 0x172a556c57103f1) (w 0x52432e4ac58b5e 0xfdc2344ac7848a 0x2b2e19980689593 0x2b3639b80e50ea1)) (q (w 0x10e4567c09d0779 0xcd619a85ca95a3 0xef2569c68305f5 0x11543834ad5813e) (w 0x147424f4ad788b6 0x5c34a4ad988f6 0x174a56dc00d0026 0x2ac629185511562))) (q (q (w 0x1a6256ec56b03ed 0x2b7e438800d0026 0xa72570c4ed0aa1 0xda42374ae384fe) (w 0x1ff605487fc95cb 0x1afc32c88c11165 0x100423748b38d96 0x2ba62d08a9295cf)) (q (w 0x83413a81490cbd 0xccc01382ca84eb 0x197e04e80dd0782 0x1702575c4e30b79) (w 0x2cc4044aed8b4a 0x60c2ea4aef8162 0xa841d24af18302 0x39c5714af3854a)))) (q (q (q (w 0x18c437484fe95c7 0x2bde0b18af589ba 0x6040bf8add15e1 0x1906320830095bb) (w 0x2be60c0817f03f9 0x1712575c4dd15d5 0x8a45764afb82be 0x2bf622e87e895db)) (q (w 0xe9c1d682bd0f39 0x117443e4af395e6 0x2c06298856295ff 0x1a3a581c47b0909) (w 0x16042e54b0586ba 0xe5c1e0458183ea 0x2c26111828c960f 0x2c2e236833f0ba5))) (q (q (w 0x2c3627d815f0b7d 0x16fa587c2690519 0xb41544b1193ce 0x2c561b682fa9627) (w 0x260627d89811619 0x3400b80130d21 0x2bee0b18afa961b 0xf0258bc60b0169)) (q (w 0x2c4a58cc397013a 0x1f8456d4b1381fe 0xc4c18b869e95b7 0x137427084848627) (w 0x2c6e2d485d489c3 0x2c7603983770101 0x2c7e34586ed09f9 0x2c86030850b02f5)))))))) (q (q (q (q (q (q (q (w 0x19be16e866f0d1d 0x1ae2587c229161d 0x20bc00b800d0026 0x11b44b682fa9647) (w 0x2c9611c876492db 0x1b2a4b7c96f08dd 0xe92593c46d138a 0x199c1464b298716)) (q (w 0x28c405d4b2b8c0e 0x2cb62d785cc9463 0x22644608a1103f1 0x182434282fa9423) (w 0x6cc13c8ab2965f 0xaec17b4ab3837e 0x2cce46085d69663 0x2cd60e480eb0539))) (q (q (w 0x12cc256819702b1 0x172c285857d0b5e 0xcbc1654b378b9e 0x25c59cc3bd077e) (w 0x16bc2e44b3b8012 0x20364068884967b 0xb2a59fc5350969 0xefc1978b41801a)) (q (w 0x19643724b43877a 0x102411c8962968b 0x26fe4df828c92c7 0x27825a3c40304f9) (w 0x5c56f49e18716 0x11744124adf90e2 0xe5c1eb83bc9693 0x2d3639685d89697)))) (q (q (q (w 0x24e25a7c45d101d 0x116c56d4b5184ba 0xfc434f4b5388aa 0x16ac48d85cb09da) (w 0x2d5e200846896ab 0x5625acc40908d1 0x1a7a0dfc1bf0366 0x6234fc40109de)) (q (w 0x7e25adc09d013e 0xaaa5aec6631132 0x238c1484b5f812e 0x2d6a471c23709ee) (w 0x9b45084b5b812e 0x12b40cb812e9423 0x181c5094b618966 0x120627484809427))) (q (q (w 0x248e1368a111245 0x23ee23488fb074d 0x246a5b1c8c10ba9 0x239c2e94335866a) (w 0x18c06e4b6588d2 0x142421a88bc96cf 0x2dae038808096d3 0xa0c2ee4b6d836a)) (q (w 0x1b403e4b6f8a6e 0x2dce2c5859c96e3 0x2c525bac34d0a85 0xd742364b1580aa) (w 0x2de602880b896ef 0x2dee15a84f90909 0xbca5bec3310595 0xb725bfc2a30542))))) (q (q (q (q (w 0xbd25c0c2f300a2 0x2e0417d42f5859e 0x13e415e88889703 0x7da5c1c89f11f2) (w 0x7ea5c2c26b0242 0x18bc2f587fd0246 0xcf424f4b878c66 0x2e2e2368b89867e)) (q (w 0x432296c6f10a59 0xafc1d646f182ce 0x2e3e17284ae971b 0x2e4e2c58b91895a) (w 0x11b25cac2330b7d 0x16844644b9786da 0x10ac1e148c98a3a 0x2e6e28185c69733))) (q (q (w 0x1cc25cec48d0e2d 0x2c42569c36f15a6 0x15b45474b9f89de 0x25141d54a8f8ace) (w 0x170c24285690dae 0x14c455943ab951e 0xb5455345c38b22 0xf601e8a98951f)) (q (w 0x2a6635f88970791 0xf22553c233173d 0x2a642344ab38ad2 0x2e7e03880e29533) (w 0x1a2a5d0c897110d 0xd441734ba38a3e 0xe7c5d3c3d3174b 0xb4c24f4ba98b1e)))) (q (q (q (w 0x27bc2374bab8a3e 0x15a454c4bad8aae 0x267c2e24baf92fa 0x2ec612b874c933f) (w 0x124a5d9c50f0b99 0x124a5dac507022e 0x11fc2484bb788fe 0xe5c1e94bb9898e)) (q (w 0x2ef616a83cc9777 0x2e424c7c98f08d1 0x2efe2c684c708fe 0x2bd25e0c5230ba5) (w 0x2ac2f64bc382ce 0x1a3c180874b014e 0xb441a18346978b 0xd0e46088970a46))) (q (q (w 0xf341a3c8f3093d 0x43430e868e978f 0x23ce47984a29793 0xeea5e5c9290aa1) (w 0x1545474bcd8562 0x18d61ea8634951f 0x29aa54fc055153d 0x180a535c8970db6)) (q (w 0x19fc17c4ba19742 0x173a5e8ca6b179f 0x17bc1d44bd38856 0x11ec25d848697ab) (w 0x2f661c78a9897af 0x22842e24bdb87ea 0x2f7620284f51366 0x8dc57dcafb0521)))))) (q (q (q (q (q (w 0x2f8605683ca97bf 0x192a5f1c47f0b11 0x8c438a4b17962e 0xeec01583bc97cb) (w 0x1f4e3e980b497cf 0x18344544be98806 0xa8c1528a2697d7 0x2fb620183ac944f)) (q (w 0x2efa5f7c26d1169 0xa8c5f04bf18a36 0x24f40f24bf3854a 0x2fde2ca83d297eb) (w 0x173a5fcc1750235 0x95c2e54bfb84ae 0x2ffe24783c097fb 0x1722600c4390b99))) (q (q (w 0x300e28785ab04aa 0x1c12384c7090d65 0x172c15382a50b3e 0x1a742fb88950446) (w 0xa8415283a90d4e 0x16ac5b74c058396 0x301e2fb86d896df 0xf4a457c8af0169)) (q (w 0x23e45f64c0986a2 0x302e136828d0cca 0xefa386c3db0e19 0xa32606c3bd065e) (w 0x303e1198b5d96ba 0xbda608c1bb14cd 0x1a1c5bf4c138d0a 0x127a60ac49f0dc6)))) (q (q (q (w 0x132c2ce4c17920a 0x131c52b4c198b1a 0x3076336828e9837 0xf0a60fc44b0fdd) (w 0x17dc0f34c218852 0xa8415189e29847 0xa8415283a8984b 0x30a61198894984f)) (q (w 0x1672615c58f0b39 0x30be2c78c2d87b2 0xf4a618c5030925 0x22342a84045808a) (w 0x144408d4c33890a 0x30de0f78492986b 0x2e642bc848d0b39 0x15405c4b999172))) (q (q (w 0x30ee11f81e49873 0xef2550caa10b9d 0x140c59e4c3d8736 0x15860c88560967b) (w 0x125261fc1790a2d 0x2fd41d44c4188fe 0x171a621c2a1054a 0xcac1dd8c458afe)) (q (w 0x2b43844c47864e 0x9b460f81cb17e6 0x1edc3e88451101e 0x201c3cd8203040a) (w 0x203e13681f88e13 0x31260568c1f8396 0x312e0d2836f0aad 0x3052626c1770a2d))))) (q (q (q (q (w 0x147415382a3097e 0x1c2461287f2982b 0x2d3a612c6850972 0x2dfc33f86db15b2) (w 0x1fcc1b584b90546 0x1fec26a87f70e12 0x1fba3fbc79b099e 0x133c3fd87f710fe)) (q (w 0xa9461286af0f36 0xdac056893a8fef 0x1c243f982a316ff 0xfc4602880a8547) (w 0x72c62189430466 0x80c10287b70fa2 0x26f43f5836b0f36 0xa843fb82a30fde))) (q (q (w 0x1552151c7090fe6 0x19645a647098dfa 0x2d3647485d88fef 0xdf4602c0630109) (w 0x289c4de87ee984b 0xa8c401879b09ae 0x309c4e286a69887 0x2d3a627cc430fd6)) (q (w 0x81408f87d112c2 0x72c0c581070282 0x1ce40e382030f6e 0x17dc627804d00aa) (w 0x1fac61386a70cb2 0x1fbc3cd84d71886 0xa8e1518803144e 0x1ce62b2834d0abd)))) (q (q (q (w 0x201a513c5390abd 0x16ac5cd42a38546 0x309e21583ba969f 0xa32062c0c50441) (w 0x22dc0fd42218466 0x3400b86929887 0x2012627c81d0026 0x12a44f588058502)) (q (w 0x31460e081b502b2 0x314e218806301a9 0x157a0dbc1ab036d 0x173c4c68535035e) (w 0x315e2c884ac98ab 0x12bc2588595134d 0x14c42c884b498b3 0x9c4139892e98b7))) (q (q (w 0x317e1ed859c98bb 0x5cc630c02d0235 0x171c2be84930922 0x2d92631c5031256) (w 0x2eaa632c4010b42 0x26345964bab897e 0x22dc0fc4b2d82b2 0x319e44b8899015a)) (q (w 0x171c0bb821502b1 0x7b40ed4c698b96 0x19340f24c6b8116 0x31b6136894e8c9b) (w 0x25f2637c2030ed5 0x2d2638c4090472 0xdac4b74b2b9656 0x31ce15b848892df))))))) (q (q (q (q (q (q (w 0x7ea489c9130791 0x27041e44c75815a 0x45e08b8a1c9383 0x14c463bc5911471) (w 0x2ad655a84a098f3 0x31d263dc6530ba9 0x1e3207dc0fb01f2 0x4a459f4c6f98de)) (q (w 0x12c41a48c58967f 0x31d61a989a698b3 0x14c45c94c7d895e 0x62c47a80fa98ff) (w 0x3de637876f01ee 0x3ee19b81790a29 0x17e247ac3ff15c9 0xd2c23b4ae5815a))) (q (q (w 0x320e1ad846c9903 0x1e4a63fc4cb18fd 0x190c44c899308ba 0x31bc3b780f9145a) (w 0x26f207bc0f70efa 0x8143b940f989ae 0x17ca07bc76b01ee 0x3dc3c6476b8802)) (q (w 0x15941a6854481ef 0xb4164476f8abe 0x1df62178aa08ee7 0x16223c6c2571271) (w 0x87c04780c30b6e 0x3f615380fc811f 0x2e4210fc337187d 0xca462342a78b1a)))) (q (q (q (w 0x28b62c68be28f27 0x2cfa550c0f318a5 0x108c37f4b3f899a 0x2b6625d8ad88dff) (w 0x2e0a398c4c10e61 0x3c5d44b838816 0xcd62d583349723 0x2602049c4dd0125)) (q (w 0x68c471498182ba 0x2b4e2608ad291c7 0x12d25d4c4cd18a9 0x2cea258c4b10aee) (w 0xc5418944b58736 0x2cee2688c628627 0xc021a1c35f0685 0x2ffa61fc3f307fe))) (q (q (w 0x172c2e785810afe 0x2ffe04e825d0872 0x15fc1e0802d16f9 0x97449885810b9e) (w 0x79a623c439013a 0x109c4984c538216 0xcc42e749318b5a 0x226444b8c4298ab)) (q (w 0x318e19787729887 0xb541c880a70795 0x79c603848898df 0x2e865d080b4980f) (w 0x7de106820f03ed 0x6044c4c9890941 0x13bc4cf4c858306 0xb5424f4c8786d6))))) (q (q (q (q (w 0x2c32644c47b093f 0x96c2e74b0d909a 0x29c1e4425b8a16 0x323616a83ca9917) (w 0xad4278c4f10909 0x2d140fd4c8f8ada 0x27c5af4c919506 0x2bc0e981fa96bf)) (q (w 0x12dc2738a7c83a7 0xf8c2324a7d8b22 0x5fc0c485569927 0x2f062b48bc0992b) (w 0x24a64bc3d5184d 0x24e2a8855702c6 0x176264cc8e914e1 0xdd40064a7594ea))) (q (q (w 0x160c1e04c9b86f6 0x11b418a8468993b 0x2a1e07b8a86862b 0x122efc0f70bbd) (w 0x3dc2f1400581ee 0x1e7607b879c8bc7 0x17922f6c0f70bd9 0x3dc2f545e581ee)) (q (w 0x18ce07b86328bd7 0x18ba1a2c0f70689 0x3dc2f4462f81ee 0x18ae07b862a8bd3) (w 0x1d2a0a4c0f70291 0x3dc579474b81ee 0x24be07b892e95e7 0x9d2563c0f7158d)))) (q (q (q (w 0x3dc3fe427581ee 0x2e1e07b8b868ffb 0x31725e2c0f71789 0x3dc3264c5d81ee) (w 0x19361ad856481ef 0x49264fc35d125d 0x1ada650c5eb0c4e 0xdac4394ca38c72)) (q (w 0x1cb4336828c994b 0x32a61b58556994f 0x32ae2c5858d10c1 0x1b225d0c0ad1741) (w 0x20fc00b800d0026 0x32be2f68300995b 0x262a658c0f10539 0x484294827318f6))) (q (q (w 0x32ce281856498f7 0x36e06d80df01b9 0x10f206fc32f18a9 0x31562e485cf0b5a) (w 0x32d60bc817701b9 0x12c44edc10113b5 0x2a165428484996f 0x104e31886b50825)) (q (w 0x18c60a5815304c1 0x165409582e30965 0x32be1598cae8d6b 0x7e265cc09f0781) (w 0x12ba65dc1cb015a 0x1242564cbd898a 0x16844554cbf895e 0x139427585c89983)))))) (q (q (q (q (q (w 0x331615883ac9987 0x24ba663c1db0b11 0x162c2ee4cc989ee 0x21a2666c8711997) (w 0xbca667c7ab040a 0x16442ee4cd185aa 0x335605683cc99a7 0x124a015c02b0591)) (q (w 0x31842484cd7820e 0x3f43464c618926 0x336e09e87aa99b3 0xf32491c0ad1245) (w 0xb3c4fa4cdd97de 0x338609984ae99bf 0x269a556caad17c1 0x133c6704ce387b2))) (q (q (w 0x13a427388690b1a 0xe5c64b4ce18f56 0x10ac1cb8be6992f 0x339e135892e99cb) (w 0x20bc674c0ad1139 0x80c13287c708ba 0x33ae2c584e71472 0x33b64368b571039)) (q (w 0x33b44de8cbb105d 0x198c3358899120e 0x1f1c13282330516 0x139c27582030bba) (w 0x333c3f0858b033a 0x33ae4348ceb10da 0x33ac676c451107d 0x894117834499d7)))) (q (q (q (w 0x33c66298b8699df 0x2940908899126e 0x198c3328225045e 0xa3c4d7889d125a) (w 0x21640ce87ff09b6 0x72c66787e119c2 0x80c24987c7109a 0x9b427484e5026e)) (q (w 0x21a467588710fc2 0x10042fa44db999e 0x136e26d87aa8beb 0x1ffe2d183f90b79) (w 0x136a42cc8971919 0x12402244db99b6 0x1bd61a286f4808b 0x1f82496c521125d))) (q (q (w 0x994149883f1346 0x162c2ee859d08e2 0xfc4661822309ce 0x333e27584e50b8e) (w 0x219266dc2050f55 0x139c26d855f1366 0x30bc41744db89ca 0x241c26d883f1152)) (q (w 0xa34333866b0c0e 0x171c1f88cc30446 0x1f8413684eb09ca 0x21b4667887119b6) (w 0x9941368ccc89b7 0x72c4d784e709d6 0x1f8410187c70466 0x1eac26d883f99b6))))) (q (q (q (q (w 0x159c36d849e89b7 0x12fc2368c990d7e 0x1762666c51d06d6 0x9b45f788b70e16) (w 0x68c4974ccf815a 0x33ae2fb8c2899c3 0x33ce1368cc10e5a 0x337445b849d12e5)) (q (w 0x2b41368ccf17de 0xfc463583bc893b 0x15a41c388a50b12 0x55e274815709d6) (w 0x2b40ab88e50791 0x55e2fa881d09de 0x1eaa274c5a10939 0x207626d886509ae))) (q (q (w 0x1b7c43f856d093d 0x21961f387270d5a 0x2a4c2a982871155 0x1b8444f86f70e52) (w 0x147427786dd0db6 0x281417948e58b42 0x168c4974973890a 0x31ae1748550940b)) (q (w 0xa4267aca6b0c05 0x22dc3854a319462 0x2b448f870b916a 0x27344e54cf784da) (w 0x25a453849cb8b7a 0x15b436f849e92d3 0x147453889690e4e 0x9944d1496985aa)))) (q (q (q (w 0x1f8427385970bba 0x21c448d822319b6 0x13ac27285c707e2 0x13964388ced09b6) (w 0x21340ab845d105d 0x166c10184d50f8e 0x207426d859710e2 0x13944368cdb0fc2)) (q (w 0x55e4388ced0f56 0x9b426dc1cb135d 0x55c10187c709cb 0x330c1118cdb0fc2) (w 0x20fc43641578f56 0x10c173415782ae 0x55e0ab87aa89cf 0x1ff2275c2b70751))) (q (q (w 0x1ff431747ab80a6 0x1f8611181e48f8f 0x121240ec0a50169 0x174a378c4890de2) (w 0xadc3fc482f8a4e 0x13ee27d8bc8907f 0x213615b83f91651 0x21b616a838f078d)) (q (w 0x11ba438c5e90dd1 0x27361b282fb0636 0x14c02885e30c79 0xfd44004b298352) (w 0x17b25e4c46908da 0x16fa053c0a70156 0x29c2661c5a5045a 0x68c1454cdb8b42))))))))) (q (q (q (q (q (q (q (q (w 0x58c2a84ced846e 0xffc2374cf98aae 0x494315862299f7 0x9bc134863299fb) (w 0x147454688aa99ff 0x283604d8a0c9a03 0x2bd2681c3f10b8d 0x159c2504d05942a)) (q (w 0x6140c684a09a0f 0x5a60b485588943 0x265a47bc2b711ed 0x17dc47c88cb0ae2) (w 0x55e0ab88689a13 0x105e31c86b7082d 0x18e62e6859f0ba5 0x218a35bc5a50b7d))) (q (q (w 0x9b42ea48698aa2 0xf2c17580b69a17 0x1562175c3890752 0xb5c2f64d0d834a) (w 0x52432e4d0f8602 0x4240f541498486 0xd042a84243845e 0x1b4025433d867a)) (q (w 0x14c423f8c568097 0x14c465e4341898a 0x32232ec59108fe 0x15f424840c980ba) (w 0x32f6262849098af 0x46a057c0af1159 0x11fc65e48ad8a1e 0x1f0c46787c9197b)))) (q (q (q (w 0x55c13c4d118f82 0x5660ab815884f3 0x236a46ac15711a9 0x55c4c648db82ae) (w 0x27ae0ab89ea931b 0x29fa4bcc15712f1 0x55c55b4a7f82ae 0x25ee0ab897a956f)) (q (w 0x6f2006c1570019 0x55c00941bd82ae 0x5e0ab80168027 0x2d0a59bc157166d) (w 0x55c5a04b4382ae 0x6fe0ab81be9683 0x31a22e1c1570b85 0x55c0db4c6982ae))) (q (q (w 0x2ea60ab8ba8836f 0x2cb2628c15718a1 0x55c64d4b2d82ae 0x32de0ab8cb69937) (w 0x1b320abc15713b5 0x9ac31949db801a 0x345600b86969a27 0x3400b80130d79)) (q (w 0x3ac073872e9a2f 0x4c4ed472f959a 0x13c17c49db802e 0x3400b847c809f) (w 0x34661418158959b 0x171268dc05f005d 0x15ac0f14d1d8466 0x31062648c409a3f))))) (q (q (q (q (w 0x345600680131a29 0x3486112822f0c65 0x1262691c2390e99 0x11ec2444d258a06) (w 0x34a60898c409a4f 0x562695c07100f9 0x2b6a696c1af0376 0x146c46b4d2f884e)) (q (w 0x115c22f8ada9a63 0x5c00980189a67 0x5cc2e74d35801a 0x34de14189ea82e7) (w 0x34e622b845f1959 0x34ee117810903c5 0x229a566c0131599 0x1da269ec023045e))) (q (q (w 0x6140924d3f8806 0x2be0e980af1a83 0x32ba0e9c8f909d5 0x1752657c2a10572) (w 0x59c0f14d438a4a 0x351e29285529a8b 0x2e6c269850318ad 0x35260b2810e98af)) (q (w 0x12ca6a5c1bf0539 0x35362678c7d98fa 0x2b4a6a7c21d095d 0x1f0a569c2b700aa) (w 0x2fc653885d317e2 0x2a4a6a8c1111439 0x1543a348c7918e 0x355629a84ae9aa7)))) (q (q (q (w 0x355e1ba837b0e0d 0x20160ac84a91009 0xe241d48a211151 0x23ce4798be09443) (w 0x221a6acc44f0e0d 0x1ac4175488797de 0xd0c1688bce85d7 0x2a3628e8a8c979f)) (q (w 0x356e28184d30925 0x294a6aec50f02b1 0x14f45c949e793ce 0x27ac4024d5f899e) (w 0x35863368702900b 0x358e2ea851b095d 0xea26b2c89717c1 0xe2415b82d50d4a))) (q (q (w 0x351e5788d468d4b 0x1bb62f586ed09fd 0x24ea554cb451551 0x28aa16dc36105b6) (w 0x2b44434d678802 0x332627a8cc8910f 0xe926b4c03d1a99 0x35841474a919522)) (q (w 0x2ee428d8ae09ad7 0x6242ea4d6d977e 0x35c664a8ca09adf 0x359e05683891acd) (w 0x2e26b9c45110f5 0x284e02a81a51426 0x1c1a6bac1a1051d 0x32826bbc45708be)))))) (q (q (q (q (q (w 0x2cbc05c4035806a 0x35e61648978965f 0x9b46bdc4510f9d 0x35fe34282f89afb) (w 0x3606221844d0e0d 0x2352548c2b71521 0x14dc46d4d838a16 0x35526c2ca7f04a6)) (q (w 0x15f42d7815902ae 0xe244758c8c9b0f 0x77410448eb856e 0x12c26c5c2851b13) (w 0xb5456c4d8d8a36 0x44455d81409b1f 0x364645b81e49577 0x232a6c9c26719cd))) (q (q (w 0x19645c24d95927a 0x147416a8bd09b2f 0x3666291892e97a3 0x366e20583f9125d) (w 0x32ec0fd818504e9 0x21c643884fc9b3b 0xb5443f8567068d 0x694518434792d2)) (q (w 0xde423b4a3180aa 0x29cc11f8bf49b3f 0x2fd6501889494e7 0x216a061c0c301a9) (w 0x35326d0c4d7099e 0x24144994d4d8b1a 0x36361678d8c920b 0x105a6d1c1a5051d)))) (q (q (q (w 0x36961d483a70566 0x34f60f28d3d03cd 0x344a6d3c34d0e0d 0xa0c51c4d1384ce) (w 0x289a6d4c5910a7a 0x36ae127898d1a5a 0x36ac59e8d2d0e71 0x22a239cc4d30a06)) (q (w 0x36ae0e588cb1406 0x5224d6c2651359 0xbe20a4c20d02ca 0x263459b4dad86da) (w 0xd9c20b4b3f967e 0xd1e28e8346882f 0x11b26d7c98d0b95 0x34ba4f7c55113de))) (q (q (w 0x356c3c54d2f8876 0x300c13c4d5b81fe 0x16ac1ab85dc9807 0x31d663a8b609b63) (w 0x276a6d9c8d50539 0x11443d14db587d2 0x36e628582789b6f 0x172a6ddc4bf0fb9)) (q (w 0x280c05b4dbd8b5a 0x31e46dc891a9b7f 0x124445684949237 0x21442608872915b) (w 0x31de29e8c769b73 0x12ca6e0c53d095d 0x9e463b4d4f9a9e 0x352a63bcab704aa))))) (q (q (q (q (w 0x352444a4d4b91aa 0x280c0f54d498316 0x2cf659e81be9b87 0xd6c6e2c1c70ac9) (w 0x5640ab8dc09b8f 0x14242b24dc18b22 0x372e28581589b93 0x287a0dac1b514dd)) (q (w 0x1c08d4a1f9242 0x31840b6849294df 0x373e08f8d8c9b9b 0x1dca140c2811a31) (w 0x15f4248849301be 0x1dce26885031512 0x28e25dbc4c5176d 0x2a2c5eb45418a82))) (q (q (w 0x34662928d989517 0x171a6aec5af1ab9 0x172a6ccc50d0876 0x88c6d883351b6a) (w 0x16ac147829104ca 0x115c68b4db58b16 0x374e19587169ba3 0x26342e58d5d0b9d)) (q (w 0x15066d885409abb 0x171a6eac21504c1 0xb244564dd39ba6 0x143c0b98a1c915b) (w 0x375e0d08d2082e7 0x24b26ecc4331ab9 0x287c4d7492d8a3e 0xa2614481e4943f)))) (q (q (q (w 0x2b2a6edc1cb04da 0xf546724acb804e 0x323e2608c8e99cb 0x1e726adc1051ab5) (w 0x12ec47242a5854a 0x23962dc8d108f3b 0x24b2664c4dd1991 0x484642492d89be)) (q (w 0x25a625f8968990b 0xd1a057c003015d 0xd7c5e74347897e 0x2a2e25d8a8a979f) (w 0x311a59fc4cd167d 0x12f46444bff97fe 0x322612b8d84988f 0x344663c826518cd))) (q (q (w 0x2ad4396856f13b1 0x372a4ecc51d1266 0x2ad62e585cf0b5e 0xb2424c4d85931a) (w 0x37762678a569b97 0x37126efc0550175 0x11146ac4dc586fe 0x37862be85cc9ab3)) (q (w 0x180a251cb450945 0x1bd42974b4592a6 0x1bd650f828c8a5f 0x28a250fc5a7125d) (w 0x23ce05688f30ade 0xdc61b889091b45 0x11fc263853b1725 0x2e4e29289249213))))))) (q (q (q (q (q (q (w 0x198a6d1c6fd0ca9 0x2e126f1c28f18ce 0x1fde13685290fee 0x37960d181a10689) (w 0x5626f3c5091751 0x2a8a562c97b158a 0x40408287950a62 0x5c00682ae9547)) (q (w 0x15f42e54de98026 0x37b611281e49bd7 0x18ca58bcb1703cd 0x8941178cff1726) (w 0x224644880b49727 0x90c0f5810b01ed 0x2e4e6eb8b9281ef 0x2b326f7c4ed1179))) (q (q (w 0x11dc6408793088a 0x108c21a8acc9be3 0x2541cd89349be7 0x37d644180b4926b) (w 0x23625fdc43917f5 0xa41e14df798ee 0x16ac38888bc8053 0xa346eb828e8e23)) (q (w 0x3726fcccff1baf 0x313a6fdc05f0136 0x20a20fc41f085e 0x1c1a6fec0730696) (w 0x5626ffc423086a 0x6b45b541918322 0x1822700c98d00c6 0x1541b78d7f9afe)))) (q (q (q (w 0x133c62f4e039bbe 0x34d2703c58d1c0b 0x382621c8423086a 0x290a705c1a319fd) (w 0x1d5a706c47f022a 0x3da707c42b0866 0x8d43194e119a42 0x382c1484e13844e)) (q (w 0x8ec3194e0b851a 0xaec48a4e158456 0x1a3a48ac10b18a6 0xf243a5838f191e) (w 0x385e19382ca991f 0x37e470581431a41 0x37e61c88ca08287 0x33546218dcf1225))) (q (q (w 0x293604a8a4c9b9f 0x310c1e482731bf1 0x2b4151889718ce 0x33546c689129bf3) (w 0x307c08f87e5099e 0x226444b88c103f6 0x72c05688a90c06 0x381e7038d729b1b)) (q (w 0x381c705c4511049 0x1f8419a4e079742 0x211c6d88457195a 0x7ac0ae82909c33) (w 0x43a54e1b845e 0xa8c3178625024a 0x26744314e1d815a 0x386c70e886f18f2))))) (q (q (q (q (w 0x72c05681fb0936 0x32ec135826704ca 0x9940e5858d1c32 0x19ac36582091976) (w 0x183449b8899112e 0x22a430286030c16 0x1f8a70ccd8d1c0e 0x32ec1328c79133a)) (q (w 0x180c30688990d96 0x38643ec87e9016a 0x36360568d8d1c0e 0x373e44b88c11b9d) (w 0x1cb42eb4e07815a 0x314c6fc4e198cb2 0x3354264803b10a2 0x24dc44b8e071886))) (q (q (w 0x126c45486050c06 0x32ea70fc1cb015a 0x36c413280b51136 0x21ec2c88df71bfe) (w 0x8143c788211c3e 0x36365d080ad1b1a 0x2cac0e8815f1c39 0x2be444b81f903fa)) (q (w 0x2b405a86031132 0x31e44ce87c89c3b 0x1f3c6da8e1d04ca 0x1834703866b0d96) (w 0x1efc05a86030c16 0x133c1028c5f0f6a 0x1f2c3dd87c50b1a 0x2e84056849b1b1a)))) (q (q (q (w 0x1eba6c6c20718f3 0x3bc6f84db598f2 0x2e843cf83db0856 0x37c663c8db51b1a) (w 0xec3d289151bf1 0x310c66a84b9098e 0x24dc44588971c0e 0x126c45486050c06)) (q (w 0x220c4d94e1d815a 0x246c3d68e1f816a 0x1ecc6fb8c7707e2 0x2b43b687a31c3a) (w 0x37c46da8d8d18f2 0x376a48dcc790f2e 0x36ba63cc22f0346 0x167c6b14d8d8872))) (q (q (w 0xaa26b1c5750afa 0xb0c1878013002e 0xab41e04daf858e 0x4c0068b41002e) (w 0xad46874b41861e 0x224a687c2fb05f2 0x1b2a6dac05105ae 0x2ac6da46018c02)) (q (w 0x31b60568c6c8157 0x310c6fc803b19a9 0x1c8a621c0ad112e 0x253a6dac3db1836) (w 0x307c5f7894f8ca6 0x8143cf4ddb84da 0x36d26fcc7d51be3 0x36326dac3db1832)))))) (q (q (q (q (q (w 0x1eca6c6c5ab1b52 0x35343b64e1d840a 0x13e1b7804e9c43 0x322a711c38f0791) (w 0x2b245824c8b8722 0x352a582c31508da 0x172c2e785af0a16 0x38961658c269a97)) (q (w 0x1df47078c81189d 0xeea3bec2230462 0x2d2707c4230732 0x2b438a4e2797ea) (w 0x225c6c84e298396 0x2d43028603126e 0x10e40738d4a9b23 0x38ae1cc85889a97))) (q (q (w 0x38b60818105061e 0x4c15680a10781 0x36bc1878017001a 0x22c0ed4e2f8a1a) (w 0xeea718c5890782 0x38ce2e38be716fa 0x2ea6bfcd7f0175 0x10e45fe4dc39b86)) (q (w 0x15e42cc8e3297fb 0x72c5f24e358aea 0x315c2d68dae97cb 0x16b45cd4e379736) (w 0x2ee429983b51b5e 0x38e660c8503177e 0x28a40fd856d0945 0x38ee05688908947)))) (q (q (q (w 0x34444e14e3d85aa 0x1e12688c0ad0f4e 0x344271fc10518fe 0x15c42514d119c7a) (w 0x34443d944a391e6 0x3400b80a091e7 0x320437f83791682 0x10ac12b829b08ee)) (q (w 0x39062bf83ba9a23 0x352a55acab71569 0x10d46564d4b84ae 0x289c0ac4e438846) (w 0x15f42d78d511a5a 0x3892513c4d30a06 0x128a712c42b17ce 0x22405044a3815a))) (q (q (w 0x98e1318cba8113 0x24ac59d857d186d 0x24ae26885031736 0x142459dc57f1c49) (w 0x10ac6888bd30b96 0x344614d8476986f 0x37a722c5cb1ba6 0x38941dd87931a22)) (q (w 0x10ac61b8e450afe 0x34462bf8c26986f 0x38965e985cb16fa 0x10ac722c1f1013e) (w 0x374c3c98b3a9c8f 0x15d462f4e498856 0x10ac2688b9b1c97 0x10ac5cc870c9c9b))))) (q (q (q (q (w 0x2af4707470d87b6 0x12346884abd8b5a 0x12362158bd30b96 0x36bc7178c45184d) (w 0xc3c1564b998856 0x15fc6cc8013188b 0x2e646138935141a 0x392a506c42b1b5e)) (q (w 0xf6c21585cb091a 0x1eb425f87a6891b 0x34466dd87e29733 0x11ba6ddc45f1ba1) (w 0x383e1b28dd1880e 0xd1e4b48569068d 0x344a4b4ce410b95 0x38be148828d0346))) (q (q (w 0x10621b4c3691ba1 0x8bc3154ca39946 0x390670a81e49ba3 0x384c725c26b1ae9) (w 0x39463458e4f9c5e 0x215a647c2d1191d 0x21a2729c4df188e 0x14b2434c4dd09be)) (q (w 0x311c54186370312 0x384c717452d9ca6 0xbcc01082c09507 0x348471742c185f2) (w 0xda47284e538d16 0x320e641856286d3 0xcae19583270921 0x381c4e143818702)))) (q (q (q (w 0x17ac7094e55815a 0x15407687329caf 0x396e07787989cb3 0x37b2598c0531661) (w 0xb5466a4ded839a 0x28f42f14e5d912e 0x111468b45e38c46 0x323e64783cc9cbf)) (q (w 0x173251eca3d0bd5 0x64c0a04e618662 0x1f741a387e28327 0x39961a387b29cc7) (w 0x18ea733ce3d0f4d 0x167231dc1a90bd2 0x2b466e4e699c6a 0x39463358e5099bb))) (q (q (w 0x2b424e8bef1565 0x399c2658e54893b 0x37ca479c8f30f5e 0x36a45624ab388be) (w 0x1db43d98ab30e22 0x31b2559ce671236 0x11b435f88971182 0x23cc55987ad06d6)) (q (w 0x9b43d948f38f46 0x246c10087989567 0x23ce73387af11e6 0xf6c6da8e471235) (w 0x1c8a479c8f31cce 0x23cc3d74ac59c8e 0x16a413885d691e7 0x130415b869e8baf)))))))) (q (q (q (q (q (q (q (w 0x218c1b588688d3f 0x24fe49f8b0290d3 0x2ae2270c2b709c1 0xdac64c4ab98a66) (w 0x36d64b283a698db 0x13f2191c32300b9 0x1024643431d863a 0x311c084892c9c8f)) (q (w 0x1abc44586e117ae 0x15a42d183cb0d56 0xb5427785bf0d6e 0x311e38986cf16f6) (w 0x28fe2578a3f0959 0xbae305894505d5 0x2a0272acd610aa9 0x4142c44e67815a))) (q (q (w 0x9542e74e6b8206 0x1ef2736c50b04ab 0x2c0a737c7bb1742 0x2e843d04e71856e) (w 0xea427685ee9ce7 0x17be47c888b0b9e 0x313a739ce730f3d 0x325a73acb231742)) (q (w 0x4c00b830f0552 0x325e1bd8c9b189e 0xeb264dc5230bb1 0x1b2c30680bb0042) (w 0x334273bc6c111f2 0x8fc7144cd1897e 0x39ee30380b49cf3 0x1afc05c807908d9)))) (q (q (q (w 0xa3c0568c670c06 0x18ba73ec0ad1466 0x5025efcbdf15da 0x9608a8495004a) (w 0x163423f84c70959 0x16bc12480c49cff 0xd04024865c818b 0x361e2668d868093)) (q (w 0xc025afcb5f0779 0x841524e8187ea 0x2ec1d683a70066 0x27431a4e83816a) (w 0x3a16102847c8c6b 0x14061a286ef0a01 0x198a743c4cf0f3d 0x131c24a4b339666))) (q (q (w 0x16942d18cc89d13 0x293e16a8a4e9d17 0x311e25e847b188d 0x98a746c2d51125) (w 0x233464642638396 0x18143018937112e 0x4142594c8d816a 0x114c4ed4e8f8202)) (q (w 0x133c3cb4e9188b2 0x12545fc84909d27 0x133c23e4bf989a2 0x3a5e26a847c9d2b) (w 0x281274cc58b0a81 0x140c5db46b78d6e 0x4040088c7c940b 0x16c47164c7d820a))))) (q (q (q (q (w 0x2e2416982f29c5b 0x114c22c830e9713 0x2a262d58a889d37 0x41407f8503092d) (w 0x48c16c84a49d3b 0x3a861c683a69d3f 0x296e08280ff14b5 0x145a6b5cd6b1951)) (q (w 0x2022751c49314b6 0x3a9600880150016 0x2d43d5c7ab0175 0x5474a84ae9d4f) (w 0x41408080110016 0x2c00a8e949d53 0xf3c7354eab8022 0x3a3c3ca85ab16e6))) (q (q (w 0x146c75585d918fa 0xcd21e7c58d1d52 0x21fc35c8e9b1612 0x162c2d58e6b070e) (w 0xf3c35e89330f2a 0x1afc33688971182 0x2c00a846d0d96 0xf3e3c7836b0022)) (q (w 0x5443fc20308f9 0x1dc4584c0110016 0x1e3c365866d0442 0xf3e4ce83cf0f22) (w 0x31f6136845d0f29 0x353423e4e9b879e 0x2c00a87851d36 0x3a9408281010022)))) (q (q (q (w 0x2dfe16a8b7e8f0b 0x31f435c47858f0a 0x4400a800b0f0a 0xb441e643cf879e) (w 0x31f6102876c8f0b 0xf3e3c783cf0eea 0x41407f814d1d45 0x100434f89009d37)) (q (w 0x18ac31e81a69d47 0x3a5e74b8e9a9d4b 0xefa74dc36b1d45 0x2d6c0fa4ea38142) (w 0xc1c7164b5b8ee2 0x9c458d4e2d8616 0x3aae1398cc89d53 0x222615984f51111))) (q (q (w 0x24dc4458a6518a5 0x2dcc10e4a658216 0x4042a384af0966 0xf642c68151020a) (w 0x5474a83cf0f02 0x41471080110016 0x154a082c0110202 0x12ec28e85a1118e)) (q (w 0x33cc35e415189de 0x5463e8695020a 0x39c2463c0110016 0x8cc44a86490daa) (w 0x4400580150d7a 0x2b44478c469c43 0x39ac1cb877f05aa 0x388434982330eee)))))) (q (q (q (q (q (w 0x41435e84bb09de 0x1a5446387950b16 0x54008800b18fa 0x167c4ab8a928eef) (w 0x1a5411981cb0eee 0x44005801518fa 0x543c88b090d9a 0x2d6a3bbc0110016)) (q (w 0x40c11182330472 0x1e0a463c0ff0022 0x542a387771d2e 0x12323bbc0110016) (w 0xf6c562870d03e2 0x1e541a3877e92af 0x1af426a8b73137a 0x440058015020a))) (q (q (w 0x4161e7878107b6 0x28423b80d31c49 0x2b1621587231c92 0x255c5628105040d) (w 0x31f400580150a8e 0xf3c3c083db0eee 0x2e8422586b8820b 0xf3c3c081050ef6)) (q (w 0x41600a800b0022 0x18d21e7c1a10f8d 0x4144044635885a 0x41600a800b0022) (w 0x12123bbc3d51589 0x8dc68947c7928e 0x72c60749579c5e 0xba617484849613)))) (q (q (q (w 0x146c35e84cf0959 0xaac15785d91266 0x28c73d4b5b820a 0xf644ce8cac981f) (w 0x241c2c78c0f07a6 0x11f45ad87270e56 0xaac186858f04da 0x41415683050612)) (q (w 0x2d6e404845d0d32 0x24ba444c40b1111 0x65c2a14c0f9756 0x2b6a0cbc4b3095a) (w 0xc243838b5b1d0a 0x2d6e0828305061a 0x294a63ec3d50775 0x10b41dd4e218ad2))) (q (q (w 0x8f40848d1e9c4b 0x13544bc4d1f94aa 0x2d6c5d08b229cd7 0x41418683050612) (w 0x2f5c0ef85be9d0b 0x1b74445889f0d1a 0x11ec27785a11b1e 0x1bf46358aa683bf)) (q (w 0x194432a888b113e 0x146c05681fb1452 0x133c08f84ad0396 0x2d6c59182ab1a9a) (w 0x21fc366830d0612 0x39ac34884ef0982 0x41415483050b72 0x81434a8547055e))))) (q (q (q (q (w 0x2b442c8c469453 0xa7c2c58a290d7a 0xc341848b5b1646 0xc142dc8e6b0d22) (w 0x151c15781050552 0x1b3410286950466 0x1634514485990fe 0x216434c81df0d7a)) (q (w 0x151c2dc8e6b0d22 0x2d6c59182a9055e 0x41418683050612 0x38c20efc87f0d9a) (w 0x1a6474c85ab02a6 0x32ec624843904ca 0x1acc64686591a6a 0x81434a8be1015a))) (q (q (w 0xab415482af0a8e 0x246c35e82d50d9a 0x3a1434981df0d2e 0xc245ad8b2310fe) (w 0x1b36082830d060a 0x216665683db184d 0x1b342c58699199a 0x77c34b891b0d7a)) (q (w 0x2d6c59182ad0552 0x41418683050612 0x77e742869310fe 0x1b361ed8e251d45) (w 0x32b45ad8b7f1645 0x21fc74286930d9a 0xc1418482a9055a 0x1542514c105061a)))) (q (q (q (w 0x2b41b581fb1b46 0x12b428d86cd195a 0x16346a684cf023e 0x13042778a290d7a) (w 0x151c34b8e6b0d22 0xab415582a9055e 0xc141848b5b1646 0x1a4c43f8105061a)) (q (w 0x77e0ef85711d0a 0x77c48d8b7f0d79 0xc245ad8b2310fe 0x2164082830d060a) (w 0xc24154830d03be 0x1a4c08282ad060a 0x127a0efc47d1d0a 0x351c49746cd8a3a))) (q (q (w 0x28a621683c090b3 0xf2a0efc1df1011 0x16c47154aa78ad2 0x15a42b38a9096b7) (w 0x15f41978e609523 0xcf401b866e97af 0xfcc1b589f50f72 0x232a01bc2b707fe)) (q (w 0x19be47c89371296 0xbdc18982d90549 0x1c8a189c2b705f6 0x1672391c3db0e1a) (w 0x15e42bf8331173a 0x22e61de83c31172 0x23e444588f70749 0xb546b286ce91ef))))))) (q (q (q (q (q (q (w 0x29451e8a829297 0x27f64fe887a93eb 0x2a0e1b2840508dd 0x1eca55cc2df1571) (w 0xb401449fd93fa 0x2141a7807c8053 0x2b46df81e0869f 0x2e7630280b483c3)) (q (w 0x72c58bc0ad162d 0x26f458b883697c3 0x2c5e083813b0396 0x2e2613c35d1275) (w 0x1440918b45968a 0x31ae10287e8988f 0x21ec4fe8b170f65 0x116c6d749fd904a))) (q (q (w 0xfa41a88dae962f 0xd462ca839707a6 0x165469ac3570959 0x14401c80b89b1f) (w 0x10dc212800c8073 0x38ae16583ba9b47 0x367a730c07f0e91 0x13dc2e24e6b8852)) (q (w 0x86406e42418482 0x2e44562421981aa 0x81c4de84d7099e 0x82661b8ce50412) (w 0xea4111856d0f8d 0x1f1e47c888b0ff2 0x3a2220bc35f082d 0x10941de4ac588fe)))) (q (q (q (w 0xe6c04b83bc9d0b 0x1b2c68486c09d13 0x57c0ae81ea9a13 0x32ac5c78e7e9d2b) (w 0x8e42724b8f88fe 0x2b2c19b84989d2f 0xb0c610406980d2 0x308626a87969597)) (q (w 0x3a8e1bd837513b5 0x2d72548ca911395 0x1eea756c9bf0ad6 0x148c6cd4eaf9742) (w 0x3ac674987c29b37 0x22423cec79d15b1 0x3ace24d80ad0e76 0x1f34759891b0f85))) (q (q (w 0x3ad661089bc9d67 0x86c60480b103b5 0x10d4211858913b6 0x81c2678e330902) (w 0x1f344de85ab0b16 0x86e75a839707ae 0xcd4211845913b5 0x86c13c82930e22)) (q (w 0x38ca10dc7cd0ee2 0x36c422989db086a 0xf5c1cb8eb50436 0x86e3e685ab0b16) (w 0x86e10d8eb30f79 0x86e10d845d1cdd 0x1ed2719c9070dad 0x246c3e18205093a))))) (q (q (q (q (w 0x86c3e787cd0f2e 0x3ad626b8c2a9d67 0x1f3a75bc3f11c3d 0x1d541b5821b169a) (w 0x1f2424d821b0f9e 0x3acc3de83d71d6a 0x1f3c10287b504da 0x9b43e747558436)) (q (w 0x2d3275cc21b1d6b 0x3af61b58ebb8a3a 0x3ae610d87cf1d72 0x158c533837713b5) (w 0x18c1be8b6c9d7f 0x2db6072853913b6 0x3afc5b6845b0a89 0x12f43fa4b6d838e))) (q (q (w 0x1dcc75fc7c113aa 0x1dc46c2898d07e2 0x3afa760c7cd0f76 0xfc421d89db0e72) (w 0x18346ef4ebf8ee2 0x15417d86891d87 0x315c4ea4ec586da 0xc9c4ed4ec78562)) (q (w 0x233c39c8c570aca 0x3b1c76284bd0f82 0xdb476081af1d7e 0x11545b6873500aa) (w 0x1d543dd849b0ee2 0x3ae43e484d70436 0x1ce675987bd0f9a 0x24fa58ecb1d0a89)))) (q (q (q (w 0x1f042768bed097a 0x10f438785651d8e 0x1eec231830306ee 0x372221ec1c70e9e) (w 0x10f44ed470f86fa 0x272221ec1c70e1e 0x233c4ea84bd127e 0x1f243e684ed0a06)) (q (w 0x157c3188544919f 0x1c3c21e830b18aa 0xc2e24d8463038e 0x10f61b68a191bbd) (w 0x100c467830b0e6a 0x1f2426b87390e9e 0x86c3e682851d72 0x1ed2185c7550f76))) (q (q (w 0x2d8a185c30b040a 0x26cc15386bf0a36 0x17241f8857d0b3e 0x340c23745458b9e) (w 0x19ac46089071ac6 0x93c14681570cc6 0xdac2a2822304be 0x337c3e04545899e)) (q (w 0x1eec1b58bbf0962 0x2c6c67085548e73 0x326c47a87390a36 0x23044b586fd120e) (w 0x198c33386690cd6 0x93c146815702fa 0x1dc41118177131a 0x20441b587c50f6e)))))) (q (q (q (q (q (w 0x9b42a284ed0f76 0x3acc3de84cf137a 0xc2c3e182050f6a 0x5de3e6821b0f9e) (w 0x1f046b184c11795 0x276c21d850d0b96 0x1ce6276851b0a7e 0xa9c28a843b1bd5)) (q (w 0xc0c28a4755977e 0x1ce410e854314f2 0x1f2410d87cf0f9a 0x9c03f87348e73) (w 0xfc462083710592 0xc0c1ac85cb0a2a 0x55c0cb8b750b5e 0x4a409a81330262))) (q (q (w 0x1d5439c84ab05ca 0x151422a836b0b1e 0x1ef426789bd04da 0x1f0c10287b51d66) (w 0x1f3410d87cf0616 0x276a09ac7c902ee 0x151409a851308b6 0x1ed413687c908aa)) (q (w 0xc2c3e187cd040a 0x86c3e78eb30f7a 0x326c0548cae826b 0x23044ba80b517da) (w 0x1afc32c860d11f2 0x100c4d986cb0d82 0x9b440881350e9e 0x133c3e289bd0f76)))) (q (q (q (w 0x8143da821b0f9e 0x3acc3de830b0f86 0xbc46b641358f92 0x116c38789da82ef) (w 0x3b1c17a8b3e86b3 0x1541b6846f07e2 0xbd636586890ee2 0xbd21acc1c706b1)) (q (w 0x11541ac87351d86 0x239217ac7c30f9a 0x100c5f689c90562 0x23e4360846886b3) (w 0x1d3c201835906e3 0x151c4de87bb05ea 0xc2c3e184cf026a 0x3acc3de858f0f9a))) (q (q (w 0x28600380a0826b 0x2fea17ac0891671 0x10e41dd8be716fa 0x2b82185c3d7072e) (w 0x1b7c4c443598e02 0x4d43cb44ab8cb2 0x1ddc04a8088826b 0xf6467282090e46)) (q (w 0x4d422587be8413 0x15161a387c88a2b 0x10ac71a8c5f09ae 0x1e5c28a87bd1cde) (w 0x1f3410d87cf0906 0x151228ac1350f7e 0x1f3c3de8e6f1c9a 0x4d43df87cd0436))))) (q (q (q (q (w 0x167210dc5150f82 0x163c1ec85459842 0x1efc28a87c10436 0x3cc23b421b826a) (w 0xf647498a568a2b 0x86c3e1891b0f7a 0x4d63e681350f7e 0x86e23b84411d45)) (q (w 0x1084223843113b5 0x389210dc0f30436 0x297c581874f0562 0x1be41cb866d1116) (w 0x1cc40d287bb0e06 0x108609a84ef15a6 0x1e1c0a884490f9d 0x2dec35b8a9282a3))) (q (q (w 0x1b6c445889f1756 0x11ec27786630cca 0x10c46be828c8863 0x1e1c0a881a30342) (w 0x1f0c21087350436 0x1f143db8797099e 0x5463e087b5026a 0x1e1c20786a10755)) (q (w 0x2b4c39a821b0e9e 0x5444de87bb13aa 0x1ed409a87c109de 0x30ba0a8c58f0a8a) (w 0x1f24103821b89ae 0x54625c89df02a2 0xbda210c4d70f2d 0xf6c737443185b2)))) (q (q (q (w 0xba446b454587b2 0x1c4c38c86db0da6 0x23045f842e988f6 0x3a6c23287c10d7e) (w 0xdac09a85a10802 0x13bc25d8b028d13 0x1ade4ef87ca8d43 0x1cc62c58a9d054d)) (q (w 0x1c9a34fc69f1369 0x12ae2ea872d0956 0x2212344c6890f75 0x1ce6056870b8e16) (w 0x12ba3a7c51b07cd 0x131c23f8e7f1376 0x2adc59e47558b1a 0xfbc2c441b38366))) (q (q (w 0x2342c4408b8116 0xef41df83eb06a2 0x11fc2ca83970116 0x2362ca8ab88117) (w 0xd466d785051979 0x17921dfcdf508dd 0x269a1f5c05300a2 0x1b2a1f7c3410092)) (q (w 0x2204497477197d6 0x164c6018db08eef 0x22064588d0a8f0f 0x32c2458c45d0f9d) (w 0x131404648cf8392 0x235e1ae8464811b 0x239623f84c90d69 0x25c247ac2e317ed)))))))))) (q (q (q (q (q (q (q (w 0x26f249fc3d3059e 0x10844de415182a2 0x4d42d08c6c8843 0x1efc21087c91d62) (w 0x24720a8c9bd02a2 0x2cc47a44219182 0x28600780a091eb 0x30a0a8c1510f95)) (q (w 0x1b404040c3884a 0x6f453f89dc8103 0xf5c3e541b18362 0xb1c583415182a2) (w 0x2cc45bb84fa837b 0x1a143658b030912 0x1814304860d1116 0x22c227dc47b097a))) (q (q (w 0x25944cb415182a2 0x23e436585f712cb 0x130462549718d82 0x11fc2648d509313) (w 0x9c19982c8936b 0xadc2778bd49377 0xf9a4eec88b11f2 0x6424efc6431182)) (q (w 0x14b20b7c21502de 0x15b460341918936 0x106c17e8414842b 0xe861d085b4882b) (w 0x3fc0828a050f15 0x125452182a881ff 0x77e0ef869a8837 0x1e2a08cc41b0232)))) (q (q (q (w 0xe744ca441b820a 0x132426387ae873b 0xbe04c802e8a5b 0x26629d8b5b0025) (w 0x20ca2dacdaf0921 0x2b1234dc8211742 0x11fc6d785b5186a 0xccc5dc478b898e)) (q (w 0x144c12a4995866e 0xc0c183846084ab 0x32f46318a0488c3 0x131c5c74a198a06) (w 0x11b41fa8c9e953b 0x24ba55bc31508d2 0x35040fd4ab99506 0xe342754ad383f2))) (q (q (w 0x144029861b0bbe 0xa2c0b185be8c37 0x10a4383428b846e 0x4146ad4ae1883a) (w 0x2c6e71f841a820b 0x106a551caa30835 0x10ac20f4b3d9d3a 0x2cfe2158e42883f)) (q (w 0x34e2264c4c91c19 0x5ac1914b5b88a2 0xc8e24d8a9c82d7 0x3892062c2770189) (w 0x4145134a9d87b6 0x289e2118abc820b 0x140255ec375192d 0x15d46c3450189ba))))) (q (q (q (q (w 0x2db616f8d8e96c7 0x309a366c4bf0d99 0xadc47b42d185a2 0x6c607881b091ef) (w 0x2f423a5cbf30e95 0x12f41744b75897e 0x2cde7478b3685d3 0x34f25c7c0a9188d)) (q (w 0x2bac5ef4bd18542 0x2f565f98c8e95d7 0x86610f8cb50431 0x205a5efc00d03bd) (w 0x2ea5f8c8291742 0xd9467d4bf387d6 0x3086753868e97ef 0x17b2613c3ff07e6))) (q (q (w 0x2ec0298051103a 0x31060568a98986b 0x7e2623c5a114a5 0x342a106c20f041a) (w 0x30f2107c26d194e 0x13446174c3d812a 0x11dc2208abc98af 0x154255ec0f30866)) (q (w 0xfac3174c638a02 0x10cc6408e5e991f 0x2e8440c885d07b6 0xf6c3c984751056) (w 0x20ac5d0881910ba 0x123406f82ca88eb 0x11dc04d80d312d2 0x21741ed843308ea)))) (q (q (q (w 0x11d64158ba11032 0x151c4798da118bd 0xef4391870d0af2 0x206442e83db08ea) (w 0x112c219882b1742 0xadc3e3860488eb 0x312422588348e1b 0x195c358894e992f)) (q (w 0x325c4a7c0ad04da 0xfac21847cd8f9a 0xe345c4868f054a 0x26dc54f44318716) (w 0x8143f349b780aa 0x327e136889c992f 0x2202653c1070315 0x1b9437086590e52))) (q (q (w 0xa94275488184da 0x32d60d289849963 0x112c41a82030f99 0x1f363d882050fce) (w 0x1f363e6845110f9 0x160c2bc84c716c1 0xc0c0038d78997b 0x338623f819716c2)) (q (w 0x1cc24d3c9a716c1 0xe3465747318a62 0x33961d683a70716 0xa9258cc4391631) (w 0xadc1d684eb0642 0x105e1c5841699f7 0x5e60bc83370a31 0x54620081510f75)))))) (q (q (q (q (q (w 0x74611481d116b9 0x146605681a11469 0x2f22519c0ad1465 0x74467683451bea) (w 0x1adc3da8519015a 0x28cc3e287b7026a 0x7e401d8a449a07 0x180c44c889703fa)) (q (w 0x1cea522c0ad1152 0x18bc31281250936 0xa3c2b881a10796 0x19ac0fe81f919da) (w 0x180c3058899112e 0x1adc3da81d10f8a 0x225c55641fd826a 0x7f405a4aad9132))) (q (q (w 0x3ad20fec0ad148a 0x291635b87b516e6 0x1e746bd4d3989aa 0x4d435b87b50e76) (w 0x7f42a28d390f82 0x29140fe479d8f86 0x1e5c2a2879d099e 0x151667b87ce83fb)) (q (w 0x4d41ed879d96e6 0x1f2426b86b70f6a 0x33dc09a41fd83fa 0x7f60fe8eae948b) (w 0x1e5a53bc0e914ed 0x112c3de41fd83fa 0x1b1c33541fd83fa 0x6740e3828f0e6a)))) (q (q (q (w 0x1adc3da81fd0f7e 0x34e63068c348d8f 0x7f43df81510269 0x230448f88b082a3) (w 0x1ed409a84690d7e 0x7f43df81510d6e 0x2a1c1c588fa9163 0x25f46328229046e)) (q (w 0x2e24189491f8b42 0x34f60568e7a8627 0x255c4d984050d15 0x34f46a0c6670d86) (w 0x340c05682d117b6 0x1ed409a87b70f8a 0x340e0fe87bf0d6e 0x1f244588d3d8f7a))) (q (q (w 0x1ed43ce81349aa3 0x135c45887bd0d6e 0x391a3cec7971aa2 0x24241f748b18472) (w 0x31fc68187c89aa3 0x4d43de85450f7a 0xa9a2a2c6b70f6a 0x1afc26588c10e9e)) (q (w 0x1efc3448b570f92 0x1a2609a87bb03fa 0x1f3a3a7c6c117ed 0x1e742a283d70d12) (w 0x1ff4725862e8d13 0x19b44718e771c3e 0x1b0444f8aed0d96 0x31fc3e488e39366))))) (q (q (q (q (w 0xf5c0a887bb0d12 0x4d43db87c50a8a 0x1ed40fe87bf0f3a 0x1a7c3dd45458d6e) (w 0x1e7409a83d702a2 0x34f4344c1fd0f7e 0x15162a2847f0f82 0x319c0ce86bf1905)) (q (w 0x14c439882651bc6 0x4d43de8cf70f9e 0x1adc3da81fd0f7e 0x1e5a34fc7c90996) (w 0x3a441328a670d8e 0x54426585310e62 0x7f44c787be8d8f 0x1f3c09a85a102a2))) (q (q (w 0x1adc3da826d0d8e 0x1f2434f86c70f9e 0x2e0c3a745458a8a 0x1adc52287b48d3f) (w 0x1eec34f891e8d8f 0x1b1c3de83d702a2 0x1efc3ce81350f6e 0x1f0435b87b503fa)) (q (w 0x1cd2363c5450f86 0x13b458a8ae71b8e 0x23e44e586850d82 0x168c426838b0d46) (w 0x166c09a81fd0f7e 0xb4c4f947358f3a 0x1cd43cb474f86ba 0xbb44a14735897a)))) (q (q (q (w 0x13ec61a47978fda 0x1d3c39a83010f2e 0x1eec3e489d50d3e 0x1f141eb81510d12) (w 0x7f43df879d0f6e 0x1f0c3e084bd026a 0x26cc0c844fb8a8a 0x1a1436d86c50d13)) (q (w 0xe444a5469f8cfe 0xbdc59883eb0de2 0x1edc3e2868f0d3e 0x1efc25e874f08f6) (w 0x13e44b9439183fa 0xe3c354469f86ca 0xc0431083908de3 0x1edc3e2874f0d3e))) (q (q (w 0x4d437884bd08f6 0xb421c8c1fd0f7e 0x1afc3444621815a 0x1a2635788970dc2) (w 0x1a2463783eb1d19 0x1884180868f014e 0x1bc41c882b50576 0x7f43df87b70f8a)) (q (w 0x1a2605585ec8723 0x29c34488af18dd 0x1edc3e284050602 0x7f43df839107ea) (w 0x1b6c0c840a7826a 0xaec542867f09de 0x1edc05380531662 0x10141fa84bd08f6))))))) (q (q (w 0x7f43df81350722 0x13ec3de873b0c42 0x1f0c3e081fd0f7e 0x1efa053c6c70a8a) (w 0x24ea0c8c1fd16fe 0x141424c81370c9a 0x117c22b8daf13b6 0x81c26881fd0f7e)) (w 0x2b40c887c90d6e 0x323 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,70126147164344535259332741),(20,990910679572848773),(21,116561924366485),(23,59244043621148172366184581),(26,30830043577577798159638532),(27,33618195134648902717280185206584251149664301785154),(28,18790801415),(30,9076843046387410083975),(32,6494006103054195196039),(34,9076770979996205637767),(36,1148550411634647175),(37,7305658333200229924999),(39,12101573076290661130247),(52,70126146921143557438939268),(64,7674638256168252833927),(68,810733704968315012),(69,69823915677937673894011027),(70,1085494519158989007),(71,628949711360424914528448520347),(72,118209647976595),(73,500916249433740747871160036878566971506754),(76,5172623587672345500868573914349703),(80,98966516703367),(83,136904499953716),(85,712711),(87,1396277519539953683),(97,8080633258976881049740),(98,1139516821147631763),(100,5760867886269935744369493029289988),(107,8117553784115428565140),(109,990895282651824268),(111,139101979844796),(123,6247244631740855199448113017634822),(124,1121528812796551337),(125,131957302001805),(126,218259904036963),(127,139103724937379),(130,9335183037310023884969),(134,1315079681447600132),(135,1315106069726666756),(139,9335097462319832539309),(140,4868352778273971378819967776604294),(141,810742502202318980),(142,1026915284316102788),(146,1324114368627269638),(151,95668787273862),(154,136901278269492),(161,122113314269304002955452469),(164,307041168638461097597651427356),(168,1121514516795596852),(171,1040433780048076967),(172,102266259734690),(180,111225344837124888237309997),(181,1207024624592855044),(183,105016045478050),(185,9335097462319832858797),(187,7464543298107294409687736791900169),(188,138554371768461),(195,170427658133519),(197,20669964324),(199,129359121261711106125381646),(200,5172631012289602374100932977279028),(201,72241877799447149084442760),(203,628947897750361596845895565510),(216,66498041319243261519470732),(217,9335137994714264248482),(218,8892267488468502978696),(219,869296994543542434),(222,8449599695888791535749),(223,1085473625552068770),(232,562985691710447638),(233,229254953082962),(237,102266662445202),(239,131951194325124),(240,391846156487131144),(251,170428396429350),(254,136904298627124),(260,626472924366137529570195841204),(262,170428396429334),(263,572024230267854908),(265,155039394127890),(266,31435797926119403896061988),(268,5111761502976050173715964948095124),(269,1121528813467656361),(270,1144046262788087982),(271,138554573168781),(272,1441220604597878837),(288,14020088508101261893661),(289,1387164214929825837),(296,1148557007965921461),(298,1139531665762689197),(301,1139543211641315501),(305,47832917049397),(314,38085074315869460290191404),(316,1148524020670759074),(318,572010485164711998),(320,140200551743650),(324,2398355985748044693552),(325,114859759342613973703311405),(335,80273342496835),(337,67),(338,32039670540121858879045636),(339,1121527164670107874),(340,887298196832829572),(341,896305396087570564),(342,950348591616016516),(343,124804368744580),(352,812186592599971418776158175302),(356,116561924366468),(357,125358017388676),(358,125358554259588),(360,53332153065494),(365,4169428084752130891798),(366,12027736550504854511622),(370,136904701436071),(371,126457663250566),(372,14056914439506230026321),(373,235851083325462),(378,564565947767651425617968291972),(384,15053020595190753755202),(386,923326993851793540),(388,932334193106534532),(389,76473745596112929493098653),(390,986377388634980484),(391,119860593524899),(393,38094378702795274068066930002361793037100629688324),(394,23623114829),(398,13429734148748914237484),(401,1121527164602982526),(402,126034501605920164077404172),(405,1044961022799651021),(410,140204712763580),(414,13577312604388730724423),(416,1148550411634647238),(417,1860056472676393039),(418,1842030525603495980),(419,69826572509271),(423,7637744768020833730696),(424,72846304058987637320040653),(428,15791480342336852787280),(436,58492522465415955934092620724578033693),(440,22884917340),(448,72544109497576526230200526),(458,14757800630218742456338),(462,9335160511064878801074),(464,9076816018189959184531),(469,7707625167042290613445145177653308),(479,53332488618006),(487,2292174748450641620131001009364996),(498,1585320401255923739),(499,210015244755054),(501,218257487446025),(503,9408924972111030304974),(521,2150173130585465956269840052797468),(522,12839492374438441811996),(523,20605326109423714648415534166019948572),(525,1966243),(527,1139534415615606868),(528,227057674960961),(536,3992279858616762383393142519677769382013452292),(542,6510313489),(560,139653010866381),(565,571992890830897190),(570,1139537164662710374),(574,92368775725188),(576,15436906723),(581,107598382910851809831845897),(582,9335174023513430991036),(590,69825901289537),(591,13208364209916567371863),(592,13208337187768711503919),(593,468430991934406694),(596,1148555905367113890),(597,38387896273771601955635238),(600,1071984270166769830),(602,1026939476591943827),(612,1040457422299537541),(621,35738289143861),(624,1603340298196131925),(626,69823350931509),(627,126457663250575),(628,572025879065714753),(629,186923755413586),(632,107598567378292548068548676),(638,13429734148748914294828),(639,13429788193594314162220),(640,37480722248663321169739820),(650,8302025743848535466129),(651,1135039063399170220),(652,508954591011258415),(662,15638257893),(663,311994441502579288907440308268),(672,77078356160951372085706926),(673,1144046262788145326),(674,136904701280308),(676,114852565098909483380736049),(678,1585329198691262513),(688,8892402629995650343087),(697,1927607717301207090),(704,9335043396581295685780),(730,71335183677961896652873934),(731,1144052860663316666),(737,9408924972108614082722),(747,25636626491),(751,1751936540138848260),(752,138555176788092),(753,1328715826131517446),(754,1787965337157812228),(755,20671078453),(756,1751958533056086060),(757,1823994134176776196),(758,1842008532686258180),(759,1032518465439511900904701468740),(760,1878069770264739893),(761,563000536660934709),(762,563003285440045109),(763,3547445),(764,2547734),(767,3318029),(768,2892049),(771,3449113),(773,3514649),(774,3547417),(779,3514653),(780,3547421),(781,12545105580344356651017),(782,3252517),(786,3252519),(788,3350823),(789,1769972931565568044),(790,128452426897000134244352014),(791,1783483730447679532),(792,864795044384989340),(793,1819512527466643500),(794,1013428127954018461),(795,14499618272979467206722),(796,115461750888668854173556846),(797,33853833920188962826453008),(800,11252991316006586122306),(802,4612194978517769166877),(803,1121521662883037248),(807,3355754518),(809,3137847),(812,3547447),(814,1148550411634647206),(815,564567156693471044646867304605),(816,80273342496875),(822,3547457),(823,15384967400829850394653),(825,3318085),(828,3318087),(829,3318109),(833,3023177),(834,3481929),(835,3514697),(837,14942340130748496445506),(838,1878068121400131634),(839,14610298737421724516418),(840,1026900988382969956),(841,954843394345042004),(842,864771401797632064),(843,1134987379439861884),(844,1143994578694602878),(845,16644751572),(848,13134644792563942072388),(850,56631627538517),(852,436899747228958790),(854,3449175),(856,3514711),(858,8560329705974398263431),(859,12953485364),(860,963850593599782998),(862,1035908187637710950),(868,1008886589873487968),(870,13208440776058034995287),(872,210562987032656),(873,3449189),(874,3481957),(877,3383655),(879,3449191),(880,3481959),(886,2515296122367639844610651296153604),(889,657604719426961424),(890,571992890965196853),(894,3481969),(895,1139543211574493397),(898,1860053722890649650),(899,136354073264332),(900,15680241429891399680048),(901,572025877991768086),(902,84936373871278095961071669),(903,9335137996364336988305),(904,140204712886445),(906,32988906012694),(907,9335178533160573698252),(912,3137845),(913,9335174029560744943764),(919,88514981232656),(920,9408961006405808873662),(924,69827377684542),(925,1035926876180766772),(933,1788117074393088004),(935,3837386691425694507076),(938,1121527164602982614),(949,563003285440004149),(951,76775681939149551442460846),(952,2891863),(953,9335174030110769184956),(955,465523892308099012833568045482388725547052),(956,1144039658134085701),(958,42041399448665933051253385621437653045),(962,188022327468054),(963,77078356084376432981581986),(964,5132068672287809267906468764098770),(965,41376907172466382389112919395623305348),(966,1139543210634780829),(969,1139529467276435661),(974,136903694647348),(981,218271849136151),(988,12101573076292473487368),(995,1032518465439133596885661024309),(998,138555177050236),(1001,50583239688214),(1008,169337474687026),(1014,50583239688200),(1016,436895897662758920),(1018,3837359667078345818120),(1019,572013781887369263),(1020,1878047778421571637),(1022,218257487486980),(1023,1711436585126027349),(1024,123314603042287727034376258),(1026,9408654724793481052317),(1028,136349240836228),(1030,572025878663102526),(1031,1396185707835703318),(1032,572010485097603134),(1038,2293779),(1047,1720444884832018511),(1055,1878056575655444533),(1068,285879952189649323800356369704677015495351146732011564),(1074,4686036005155767115863),(1076,1657456611449176161),(1078,188023401308247),(1080,277331515939669825596911108140),(1087,1121495822816559236),(1088,1616862092596879382),(1089,2892057),(1090,210015244755006),(1091,69824827531329),(1092,14021056788619625930829),(1093,3416421),(1094,3023205),(1095,227054990180374),(1096,5839044630),(1097,47833453608968),(1098,20670021685),(1099,3383639),(1100,3383607),(1101,2547993),(1102,4161183766),(1103,3416445),(1104,3121505),(1105,1589839396126687324),(1106,563017030879158364),(1107,30225580658762184805892100),(1108,2293847),(1109,14093884496544566927422),(1110,5132024103121443089840328007811204),(1112,4612194980717128065053),(1113,194072325636118),(1114,188574767497238),(1115,188022327238678),(1116,76473745650158874002104468),(1117,170428463489046),(1118,140204713017564),(1119,186923151450197),(1120,3383679),(1121,3137917),(1122,572004986935296022),(1123,959356339216719933),(1124,314474553079800153585719410768),(1125,1387144422915194909),(1126,1387154319325175837),(1127,8892199942722308776081),(1128,8744711522236567945300),(1129,139104798736604),(1130,106115691282594),(1131,193520556802127),(1132,140204712886460),(1133,76171219038349435975631020),(1134,136350247157824),(1135,2531613),(1136,27807507699143586621923340),(1137,309519165886895825372486058049),(1138,1040457422433755271),(1139,3137889),(1140,25703489616),(1141,463926292795531286),(1142,3449141),(1143,27649646672),(1144,28790497360),(1145,1139536064345866327),(1146,1040450275608510599),(1147,15385052987366524493860),(1148,3416405),(1149,53332488659026),(1150,128105990357056),(1151,9335137996365948010692),(1152,228704928890960),(1153,187473242849360),(1154,1616862092798517310),(1155,3514721),(1156,1148554809681158351),(1157,2398355985748044693540),(1158,3449173),(1159,27808430166961558508511244),(1160,3136315825087020679204),(1161,14094852773213029195798),(1162,13135468946347813937157),(1163,1720444885033402430),(1164,228702781145136),(1165,139103724535895),(1166,210015244730433),(1167,2576175535807002426714926659158081),(1168,3137857),(1169,69824827367472),(1170,572017630178164784),(1171,136905774579798),(1172,3137905),(1173,9335174030110769250472),(1174,279808000370424893023302664236),(1175,262470492037476332793191841836),(1176,139102919237789),(1177,1720444884228038718),(1178,1139529467276009619),(1179,3416373),(1180,1139543210634739869),(1182,2793781),(1183,4990007617582793320964181610594312),(1184,31435797993682746101760036),(1185,436899747094724676),(1186,3514709),(1187,139102986403949),(1188,210015244476478),(1190,1148557008301629628),(1191,170982581657665),(1192,10478313637150787346444),(1193,227052506890262),(1194,3121461),(1195,122113314260296803700711487),(1196,4612235510911798231069),(1197,3121509),(1198,1391681012522254396),(1199,176475643224114),(1200,1396185707835703334),(1201,4612235510912603635741),(1202,102770058298488782059905053),(1203,3137879),(1204,9335043411976606220476),(1205,3449161),(1206,468427692929744904),(1207,4169432588352093732872),(1208,13023838211936069525533),(1210,20804255763),(1211,136904499298368),(1212,76171182117838041390874820),(1213,1139514621721690274),(1214,563017030140919868),(1215,4612235510914415722556),(1216,114861087508177387602190381),(1217,2793801),(1218,175930383802416),(1219,9335097462319832735908),(1220,13577312605488040910865),(1221,170428463489062),(1222,1139514621251829917),(1223,572024229395660862),(1224,2810167),(1225,1396185707835727910),(1226,1121523316177870989),(1227,1531277205324840989),(1228,9187586561774072807636),(1229,1711437685778513980),(1230,23623245921),(1231,4612172460519632535612),(1232,194068164886588),(1233,436899745752399932),(1234,1026926273861558336),(1235,609136625549358436973670629510),(1236,14362927238),(1237,136903560536150),(1238,869291495843684413),(1239,292768064666509362),(1240,68723839320117),(1241,193521630584924),(1242,1139537714687090857),(1243,508963937061093393),(1244,209464549187676),(1245,14228693133),(1246,136904768676053),(1247,4612235516959917588540),(1248,391858250913726486),(1249,3375126),(1250,3547144),(1251,193521630584849),(1252,186923755470933),(1254,12987985065750416695304),(1255,574473397570256365456716431445),(1256,14021056788618216644668),(1257,9076816018191838306482),(1259,2293911),(1260,4685981958661636341798),(1262,15385147569556574478421),(1263,169883070341230),(1264,1531277205727518788),(1265,12101573076292473503812),(1266,4612235516961729716306),(1267,7708197100478707265419444872773700),(1268,136902084042816),(1269,851279847053607069),(1270,1711436584052219964),(1271,4169459615997977436240),(1272,1589827848435712068),(1274,53174799185892145231849694438059335686),(1275,139654687866932),(1276,138555176222772),(1277,2293897),(1278,139649050722388),(1279,436895898468384797),(1280,508960090381525060),(1281,2531609),(1282,1139543212379906212),(1283,12545173125541533229092),(1284,7674638254518985392264),(1285,1932101420115869764),(1286,626466879183592093268825456820),(1287,2695176),(1288,227057674493974),(1289,508942496181698577),(1290,193520556793941),(1291,11275468809),(1292,9335137995816192155860),(1293,53332488617992),(1294,9335097462319832473764),(1295,2576170584952838601561957374214188),(1296,5839167556),(1297,138555176222784),(1298,47834259308566),(1299,9335101965918990434517),(1300,8301994215351803682964),(1301,50583239802902),(1302,9224493560170953719986),(1303,136903559659584),(1304,62126769537041),(1305,2629719),(1306,35738289045526),(1307,12988039205702968508501),(1308,1148557009711120574),(1309,27649777761),(1310,1824111785142272006),(1311,74357719601440902301991080),(1312,1121515618522431574),(1313,8560320698775009263749),(1315,292766964349321224),(1316,572025878327337020),(1317,8117436690524915531916),(1318,8117526762517664342163),(1319,508963389251969046),(1320,594278926303732231058777817224),(1321,14020088513050473963612),(1322,14020088513050473570349),(1323,136904768807128),(1324,8560320698774472663204),(1325,127558718431395),(1326,35738154827798),(1327,1441220604597764125),(1328,136904231526496),(1329,3137893),(1330,15385071003414905135109),(1331,1085498367650930864),(1332,8523404687681584226503),(1333,124825649627337670324174870),(1334,12101573076290661130248),(1335,810742502202318983),(1336,1720444884832100455),(1337,4612068869479248314397),(1338,38387564232378273640202288),(1339,1013428677374484637),(1340,1121523316177813670),(1341,66497856833787026402869393),(1342,631419243840446821342454792354),(1343,869298643609600157),(1344,468418346409443336),(1345,193522435891277),(1347,314470321470415540720478142508),(1348,1148557009375502524),(1349,34156213174254881670037540),(1350,108203546882508916916019270),(1351,4685981958110806671377),(1352,37782916828106975731163218),(1353,14020088513050473963580),(1354,8855473099851636269140),(1355,1080981565830127687),(1356,436899747228958742),(1357,314474553079800153584981114928),(1358,9187491975735597891741),(1359,1477242807164370961),(1360,8301958157414907936913),(1361,127558852305022),(1362,1148555360443285615),(1363,1540298698364862486),(1364,11474370266987869544486),(1365,1148554258851414220),(1366,1860034479557951510),(1367,139104060145787),(1368,63478101351928034480901814417279811663),(1369,139649251549247),(1370,9335137989766461898914),(1371,871547570499917299768749309996),(1372,58488567378209362966962027421277470764),(1373,70126147164342885991891080),(1374,76472860098354192147685460),(1375,1130533264211607716),(1376,9335115476717939490980),(1377,1135032458745126981),(1378,1121523316177797284),(1379,307041168527758110209454997532),(1380,193520556793885),(1381,8449622214436684669076),(1382,119860593524904),(1383,8117540287063797440669),(1384,9335025395928627847325),(1385,11438305440068817567750),(1386,8117540287063797440645),(1387,16644759756),(1388,13208440776058035019846),(1389,981897982156210240),(1390,1720545490481061935),(1391,1144034165945630846),(1392,1117016417478811854),(1393,1148524020469465245),(1394,2547799),(1395,1585335794821406800),(1396,14020097521898996146236),(1397,119697677108564913964982318),(1399,136353871487108),(1400,1720444884831576111),(1401,841831266974935055394060419076),(1402,307042983687519092713074475052),(1403,307042983687519092713074475057),(1404,170427591024662),(1405,114859759342597481028878381),(1406,118210385920064),(1407,138552894537852),(1408,9408924972660920287408),(1409,13134568226422474448964),(1410,14611406631727425667101),(1411,990910129817288852),(1412,562985691710398486),(1413,14094897809210108289103),(1414,1026940575633997924),(1415,1441221708136063035),(1416,940942028867007175288410374204),(1417,108312969494662),(1418,1477237858892283921),(1419,1031444175865422021),(1420,9335020892328060952733),(1421,140204443983974),(1422,5152328798668263857952305454391436),(1423,2271899778577775274351287710793772),(1424,626470504595802700874704461969),(1425,981902380337037398),(1426,1116978477883990077),(1427,6510215176),(1428,277318517883936931955645480969),(1429,35738289143830),(1430,76473265944715673285705885),(1431,468418346275225608),(1433,176480140083262),(1434,1085473625820594321),(1435,626472017708684324443113701564),(1436,8412688192243149996164),(1437,76473819383094722090934476),(1438,139103590449315),(1439,1139532216055480416),(1440,68916889267328125742186644),(1441,68916815471344631917691028),(1442,27490341011464),(1443,572010484694761501),(1444,118211728097364),(1445,1121517267924459668),(1446,572017632325795902),(1447,1148557009375502556),(1448,1139543210634682525),(1449,118211191767104),(1450,1032519071119906817084119228484),(1452,193522435891229),(1453,17114431584),(1454,292768064666484758),(1455,544758907139085351666620579974),(1456,74357498236005667501834374),(1457,76473819441644812828483746),(1458,572024230268117084),(1459,66498484090639526938181777),(1460,1148557009375371469),(1461,7674638264415596716172),(1462,1044962122311327951),(1463,1148557009711145135),(1464,6493974569610130817159),(1465,140204444549336),(1466,38387564200843730399445000),(1467,23623114831),(1468,18790662151),(1469,13134644787616005505101),(1470,130307430326404),(1471,62129319977047),(1472,812187197062890234389511913540),(1474,1396172513696170031),(1475,51509735027119074660946957828498800644),(1476,108210962388052657274740804),(1477,108211847831768195333365839),(1478,1531279404817883141),(1479,6912622599),(1480,9187514495383337353363),(1481,122106193763037305243148341),(1482,14020088513050138124341),(1483,23623114769),(1484,131956831748201),(1485,1139548160853319900),(1486,3407894),(1487,7010550965915685666961),(1488,712789),(1489,1002765588071216758497387053122),(1490,15436669062),(1491,74357424381469331744276614),(1492,626470506366937855769185632413),(1493,1612350795918622799),(1494,34156213156237184021954608),(1495,4612122918174616682518),(1496,1139516821281767452),(1497,9335178527112722612397),(1498,8892375604550803300525),(1499,1085497268072390820),(1500,1121526065091354820),(1501,9076770979996407218326),(1502,188023401275414),(1503,136905171460325),(1504,1720444884227874895),(1505,307042983687519092713074475045),(1506,846783026726225685025485504516),(1507,33249297426094277419122710),(1508,123323420671532150286983234),(1509,14130714927699797540944),(1510,990910679573217349),(1511,4685981958660562739208),(1512,762601289891228060355339108358),(1513,1139540463198052540),(1514,881516675298209404272649617412),(1515,1139535514053419196),(1516,436899747497435158),(1517,563003285842878486),(1518,563012082338471996),(1519,8855419053362740609158),(1520,5838905380),(1521,9224480049372071608498),(1522,35737684910102),(1523,990910679573217413),(1524,436895897662758934),(1525,3547223),(1526,1531277205324726301),(1527,188574767521814),(1528,125358688600164),(1529,218271849136146),(1530,18858082357),(1531,193520556744781),(1532,616566985794377865346520776836),(1533,1139540462392582301),(1534,1139548158973976733),(1535,139102516584605),(1536,9335178530960543547549),(1537,9408979014204631015586),(1538,62871706577752443885592712),(1539,31435797993673398306619428),(1540,9076770979996205965462),(1541,38386973823958132034338845),(1542,972894631594926228),(1543,487303126926414804873430394193598350737452),(1544,8892402627796425613481),(1545,1914087020935282696),(1546,572019281995890755),(1547,14130701413602044952646),(1548,136905372786904),(1549,136904701681880),(1550,238048629997616),(1551,1396185707835727894),(1552,10330654112321108541506),(1553,238047824592932),(1554,72845344589573134576918664),(1555,84628718519667965504897090),(1556,169333179818037),(1557,136904768684247),(1558,1121531562716569815),(1559,136904768757975),(1560,9335137996365948010660),(1561,279807698323500494243930701892),(1562,27449819202),(1563,76472970819351584565633204),(1564,18790662161),(1565,1387177408264028189),(1566,990910679572783251),(1567,123314344747336099095494722),(1568,53332488675410),(1569,1860056471938195460),(1570,65894242622850078675615876),(1571,14020097521898996146268),(1572,1396185709312221237),(1573,13577312605488242237457),(1574,1135039063399170237),(1575,981901280825409620),(1576,77077913146324988097437841),(1577,1387164214124494853),(1578,76473265962750964663812252),(1579,1121528813736173783),(1580,71939646596776409890603142),(1581,9408924972660920205478),(1582,314468809833471633322033012780),(1583,1121531562716569813),(1584,71335183677961894102401192),(1585,500916249433740747871159991840370332123180),(1586,572025879535558741),(1587,27716673598),(1588,9335178522162974015650),(1589,1144051205892194368),(1590,572024230469492833),(1591,188023401275411),(1592,563017030140698653),(1593,13134550210374361849892),(1594,609138741206458775317888958598),(1595,9408979015304142626978),(1596,572019279445532717),(1597,572024229797994543),(1598,8302025743299115630788),(1599,1148554810352263394),(1600,1013430876934627488),(1602,13209264929842041069615),(1603,4612194980717128286268),(1604,5172611206156221633643797888123037),(1605,22951944211),(1606,3800421128089433776150),(1607,32038969451239472898392073),(1608,3800484190578643615766),(1609,1585320401255948368),(1610,13577312602188096593959),(1611,1135044006637436992),(1612,4686022496006085288016),(1613,1720444884227842110),(1614,1022438075987951764),(1615,69823350874134),(1616,30830043577577798159613956),(1617,2515281262251981731506388558430236),(1618,136355548766289),(1619,20670881845),(1620,13577312605488242499632),(1621,136905774579814),(1622,1008926177124515936),(1623,32039855016569794759639046),(1624,841831266974903526348243910660),(1625,9335137996365947863216),(1626,1441221707330756625),(1627,71939646596761015184359593),(1628,8117526774614708363397),(1629,170430141284405),(1630,75264155698213046371811462),(1631,9076870068535266394247),(1632,14093884498193834369086),(1633,1711436585125765173),(1634,186930197921877),(1635,75566940541927565508903058),(1636,309519165997544756919495245870),(1637,1148555360645005502),(1638,572019281996030039),(1639,69826371051585),(1640,12101573075742046683204),(1641,1148555359906750654),(1642,22951944262),(1643,1062977070778040357),(1644,126045163959114853190877234),(1645,1720444885033427047),(1646,69824827408449),(1647,12101960390808498249808),(1648,42208100642530242623556389495541121192),(1649,9187491977934352736390),(1650,12544263402266236141574),(1651,2150158270771006118245676999983148),(1652,5838979125),(1653,238052656554037),(1654,11806479219254303899693),(1655,15089914069593136472110),(1656,3457034751262653465548171999537449819902935058),(1657,4686036006804967137333),(1658,84931097580054907558871062),(1659,69827377684545),(1660,13577312605488242360365),(1661,841832173853807739499683299332),(1662,32040297616812779986280454),(1663,14905541226988472623148),(1664,945894393560867997995703517246),(1666,58488547110658666822460959487943000108),(1667,13208422760010325221414),(1668,13023838211936405069853),(1669,1720444884832075841),(1670,111225344855152482161532945),(1671,3657466509564609364549745593785629328673931268),(1672,1080990367291875392),(1673,1819512527936544812),(1674,1135026966690889852),(1675,1035947774888738918),(1676,2576145827664243249198766473297964),(1677,59243416400319521383055493),(1678,14020088505352482988085),(1679,114859316620751259287593005),(1680,14905446628856040955950),(1681,756690507694350397),(1682,9335137996365947764900),(1683,13134550211474074664996),(1684,1040457421158785193),(1685,6494042131851214160008),(1686,1085469776657326242),(1687,9335047910077265846336),(1688,13208945174268498190406),(1689,140201424322624),(1690,9076843046387410657478),(1691,9408699769036695945373),(1692,29061488706),(1693,11363649248705133297709),(1695,9371648620262064889941),(1696,69787005359715028778042311022960189503),(1697,14093884496544566591535),(1698,11363685274753373192237),(1699,945897415875457571913424764975),(1700,1387269220639088644),(1701,9335137985918171103389),(1702,75264155684703894810968198),(1703,628947897750361596845895303334),(1704,9408961006405741748438),(1705,16644177929),(1706,74357830281905344559308966),(1707,1117016417277452433),(1708,16644841676),(1710,9335083946569658286237),(1711,9408961000907847622825),(1712,3023169),(1713,115461677083684206663426110),(1714,227054990278726),(1715,68725987008597),(1716,5050929127934815293999836757803145),(1717,34156213156237182209867824),(1719,14093884496541143916583),(1720,61146779975913701523868611845883478020),(1721,16644841598),(1722,1441214007528112175),(1723,17114792140),(1727,57179973926920),(1728,140204377383116),(1729,9335137999112310874274),(1730,9335137989765186732189),(1732,16644571189),(1733,16643530805),(1734,9408979015305484583069),(1736,47832782774294),(1737,262470492037476332793661743148),(1738,1535763210618421277),(1739,1950115267862741039),(1740,1139548160047816861),(1741,172884213875458018691234231915361341915180),(1742,51510140682745135012031167555195731990),(1743,8892344074404938490016),(1745,995412629462950021),(1746,56494705102122083274512523221138948124),(1747,1117024113858846924),(1748,140204712976559),(1749,47833118318621),(1750,12101532540045724098568),(1751,1031444175731146949),(1752,1148557009710866622),(1753,7121289985950399873184),(1754,12545173129390964834357),(1755,17114136672),(1756,136355549839465),(1757,140203169251430),(1758,139102986657980),(1759,20736819208),(1760,631419546256495266526410383522),(1761,32988905897992),(1762,8892393620598513016977),(1765,71335183677954199131553924),(1766,71335183677961894102442152),(1767,15238055566999756136470),(1768,118780872779648457616302126),(1769,9335178533160573698257),(1770,7084410015749225414812),(1771,122113314206249757130080309),(1772,9335083949318437355677),(1773,572004985794371606),(1774,136904701575337),(1775,2293777),(1776,1139540463332327612),(1778,15089945617330784911409),(1779,626470506182420867189851832477),(1780,124809201172684),(1781,139103456428220),(1782,169329153237045),(1783,140204712886381),(1784,136903426318420),(1785,1139532216055480488),(1786,2891798),(1787,9408979015305954599074),(1788,136903425425472),(1789,66498779238544706290983045),(1790,932341890627543176),(1791,1139547059999383758),(1792,5131964674744637221160028231409809),(1793,62129386864657),(1794,9187586561224384094377),(1795,1860114204956024919),(1796,1139532216055480348),(1797,123709286236244),(1799,193520556679197),(1800,8194856082979735404887902930714630),(1801,14905446628856040898589),(1802,14905446626656480772125),(1803,125358352932996),(1804,170982581944382),(1805,1441321209911746605),(1806,139654688415870),(1807,62128917282838),(1808,14020088508101866258515),(1809,188022595969046),(1811,4026966038),(1812,5838962741),(1813,68916889258320926755881092),(1814,1148553159608279203),(1815,14906410425567597305916),(1816,5071211535724672348083226269925556),(1817,2924897),(1819,76473450452714098546819241),(1820,9335174030110903541973),(1821,712774),(1822,843863),(1824,122112871452837652644347933),(1826,626466576952146196810786316437),(1828,76473413554725100480798929),(1831,14906410425567597305885),(1832,8681151116851648422435048407965725),(1833,53171412006152339592386521244270764078),(1834,11843318662559812943920),(1835,2150098845719558013830938960642052),(1836,123706333732873),(1837,123706333732928),(1838,27716804695),(1840,628936410593486642433630388240),(1841,8855473088856519794752),(1842,1144006671912984663),(1843,468422195371622408),(1844,76473745614134475298111701),(1845,8892344072205713907872),(1846,1139543211641413805),(1848,13134568226422474448981),(1849,14363033768),(1850,981902380739707084),(1851,194069977014277),(1852,68725315641373),(1853,3448854),(1854,436896996973330449),(1856,1010196854899879905402200621122),(1857,102769025321356900939972684),(1858,8080646798916378140820),(1859,1121524415823773780),(1860,990910679572979859),(1861,37783470270965980770877486),(1862,56630687481864),(1866,169328347848749),(1867,572025876515299357),(1868,77078356174462170967818414),(1869,563012082607071317),(1871,1612349146718330887),(1872,186923151433747),(1874,32038895664264827462058000),(1876,210015244632123),(1877,2576175538829759688598220408610874),(1878,4612172442925433061398),(1883,121503618965526),(1885,4685981958111478022206),(1886,572019281996030014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf740c884e90f9d 0x1e7409a83c50e76 0x1f0c35b87b503fa 0x263a053c0a70a8a) (w 0x1f3c0c8c5a104da 0x1adc3da81fd0f7e 0x4d405387bd02a2 0x29c22e87bc826b)) (q (w 0x13f43ff40a7826a 0x122a09ac6ef0602 0x13cc148855902ca 0xe1c1e341518346) (w 0x7f6204846e82cb 0x12921c8c5110b69 0x16f21e3c17f0306 0xc5e2028465062e))) (q (q (w 0xbea245cb77184d 0x2a45bc44a580a6 0x43630d810c89d3 0x15442ab81631d49) (w 0x29e05387ca82c7 0x29a1aac35509cd 0x8c414441ff83fe 0x113459142898396)) (q (w 0x13145da44e78886 0x6c469544fb88fe 0x22dc5ae44fd94fe 0x109406b454597de) (w 0x3445cf8a7e81af 0x26844d940d181ca 0x188613d8a7e8c37 0x29c2326c4591555)))) (q (q (q (w 0x2e345794689951a 0x1ade20083a68d3f 0x1b1e04d809503bd 0x235413d85070edd) (w 0x156c6e646ef852a 0xc8e29883228ab7 0x1bc661d8a030175 0x1cd63cf89bd0f41)) (q (w 0x263a39dc88315cd 0x18b23b7ca990ad2 0x61c2948121190a 0x2b74316479784e6) (w 0x61c29481210c5b 0x330c497479d84e6 0x1ede0078ce28f6b 0x2b1424982c30a2d))) (q (q (w 0x1eee08d84c708fe 0x2e6a3dec1db0739 0x1efe4da8b631432 0xa423e0ca191255) (w 0x260c1d647c39caa 0xc9c2b285428f8b 0xb40a582c90606 0xb62488dcd18c2)) (q (w 0x281a1d0c3a1002d 0x1c0c37c85f711f2 0x16c41c88ada8f93 0x15ac5ca43918952) (w 0x16c63e688448953 0x1f2e27784c11521 0x1ee23e7c233190d 0x14c15d8a650d02))))) (q (q (q (q (w 0x18344eb47b98982 0x21361bd84768fff 0x17ba457c4330b9d 0x2ec3f6860507e2) (w 0x22de20087ca8bdf 0x79249dc2370689 0x2e843ac44a98952 0x103c3f6494b8eae)) (q (w 0xa446618de492e7 0x241c332871f1792 0x8cc32589370bee 0x272e21c8b4a9307) (w 0x2ba2458c8b10e99 0xdac3d9846d1142 0x14c42be8cd293ab 0x4cc53349d798fe))) (q (q (w 0x15459341338962 0x109c21d8c4e93b7 0x28666d18be693e7 0xb7e29982df0961) (w 0x1ef2522cba1106d 0xf6452b47bd8012 0x1ecc2678a4514cb 0x21f42fa8c6a950b)) (q (w 0x2a3654288470f66 0x1c0430689070915 0x323a245c2a30e06 0x2d405d826b014a) (w 0x8bc336860d051e 0x15543e18703044a 0x39822aac36b0546 0x87430581991bbe)))) (q (q (q (w 0xb2453c864b064e 0x4dc09881390316 0x124c4dd8107022a 0x133c1d1847f1772) (w 0x122c2ab41378f66 0x21543bc84c11286 0xdac437851b026e 0x4de54288470a8e)) (q (w 0x1734111883f1231 0x1de42be894307e2 0x4dc5df82a710aa 0x2a14423836b099e) (w 0x1ecc54682050fd2 0x250c2458558826f 0x2efc42a87790982 0x4dc27685550a36))) (q (q (w 0x211c1b582050fd2 0x4de3d9886f150a 0x122c36b8687006d 0x11e42608943090a) (w 0x2efc15388550ef2 0xf1443782a30936 0xdac3d984cf148a 0x250c2458550806f)) (q (w 0x4e61b582b70982 0x261c17280250591 0xcec0838197158a 0x19ac3258e530316) (w 0x16341ff83f311e2 0x1ecc26783a30546 0x4dc0d0819d0a8e 0x11fc2fa887d06d6)))))) (q (q (q (q (q (w 0xdc28d813910aa 0x329c562402590de 0x250c36582b10bee 0x215401289b30333) (w 0x21bc01b851b0272 0x2ee43bc402586d6 0x13459740378562 0x4a462987fd0282)) (q (w 0x8942a185010c5e 0x62c0f2833b020e 0x23c4335864b1ca6 0x151c0e5886f0546) (w 0x250c1f983ff0bea 0x1a0466f413986d6 0x93c12f883f196e 0x21542be85cd0446))) (q (q (w 0x1da409c8bbf054e 0xdc4a189ff07e2 0x21f401284ed0a9e 0x6743d984cf0bea) (w 0xdac09b81a30342 0x945328846804b 0x31ac3d984cf148a 0x116c56f40258f66)) (q (w 0x4a46aa403788aa 0xda09ccdeb026f 0x88c11887691272 0xcec22a8ade806f) (w 0x1d2461f81c70e1e 0x25146ef8c351392 0x225441f864b0c0a 0x21f43df8855006e)))) (q (q (q (w 0x21bc3ca82a30bea 0x1fa42678a450746 0x1ecc0128877040a 0xdc10d8846806f) (w 0x29143d9802510ee 0xde2198514804b 0x29a012c02513ed 0x25c0fa421d8406)) (q (w 0x344c6ba41d783ae 0xb962f58e2f1a42 0xedc245cddd0f65 0x29721dbc025104a) (w 0x14560568233033a 0x8cc32889371129 0x1b2c18a892e8a9f 0x291c0f0860d02ba))) (q (q (w 0x47c0a0804d0172 0x99c28a854f03f6 0x8cc5ed8b5d04d6 0x29c48d81cb10fa) (w 0x133c05682d10406 0x27f443782a30f66 0xedc5a588370fd2 0x5764238025104a)) (q (w 0x20942c68e050f65 0x57670e815d004a 0x13bc445889f13cd 0x155626787b2876f) (w 0x20940ae83b50915 0xf5c1dd415d804a 0x804053448b872e 0x4243658ab69233))))) (q (q (q (q (w 0x13405c81e10c1a 0x9ac133811f0282 0x8cc28a8cbb03f6 0x246c0e5887d0a9e) (w 0xa8c3d98203014e 0x574562885510de 0x317c42380ad13fa 0x20dc70e87e90b1a)) (q (w 0x9441284cb137a 0x32ec69d8d9283c3 0xb445ed8983080a 0x21f427787cf0a9e) (w 0x246c42380ad0396 0x133c1018c5f014e 0x21bc151858d0f66 0x5745628855104a))) (q (q (w 0x38743f4802513fa 0x26f20aec1e110ee 0x20940ae88370aaa 0x322c6874025804a) (w 0x180c30488970d0a 0xa8c1688bdb0172 0x299c699415d815a 0x3620f0c531038e)) (q (w 0xec40608589042e 0x10dc0ba821902b2 0x16d45628d29132a 0x357c1c88daf15b6) (w 0x163423f83231212 0x115c267849b1636 0x1e145e240d9804a 0x78626781e082eb)))) (q (q (q (w 0x189c05a889b15a5 0xb440e582a30d16 0x240210cc051015a 0x86420282b5076e) (w 0x13bc26087b902ba 0x2b45ed836b0936 0x1d4439780d882bb 0x1f6c3b8846f0812)) (q (w 0x77448d87e702ba 0x118c1e283dd0fbe 0x1cdc0f087e306d6 0x11b206cc21d004a) (w 0xdb4306815d8d96 0x2b406c81e19872 0x3642678b7281b3 0xec44840d9804a))) (q (q (w 0x21ac315862315a6 0x7ec0ee891b0936 0x32ec133826b0396 0x2b405a86031132) (w 0x24dc3358e1b1852 0x2b405a86050c16 0x9ac28c40d981b2 0x8661518bc9068a)) (q (w 0x182c44f866b15f5 0x742191c2370c0a 0x36410e41d184ce 0xd60c2803481b3) (w 0x1ed206cc20501b1 0x8bc68c439194aa 0x17643298c1e8763 0xede13683d30146))))))) (q (q (q (q (q (q (w 0x159c37b88c11a15 0x28b228acc330aa2 0x12ba28cc5af03b2 0x64e0ab81590326) (w 0x1e922a7c4c113b9 0x391410345559836 0x306421587231836 0x150c51f462787b6)) (q (w 0x1cbe465875c8ca7 0x1e162158e4908ed 0x1b4c242856d0f95 0xc1c3c546d38e32) (w 0xe64742478b8132 0x1f2e52c8ac48f6b 0x1e7a096c12d14f9 0x23cc3d04983856e))) (q (q (w 0x26ee21c8758930f 0x31122a6c8b30a99 0x337455149dd801a 0xb3c15586950d72) (w 0x1dbe136876e8557 0x26a24f3cd230f61 0x3a2443f8ad5072e 0x1ec422f89d490ff)) (q (w 0x22e43d187a50f5a 0xb1411184cb001a 0x32f41e181f516c2 0xa42c385830732) (w 0x80c2c68ad5013e 0x132c5b048b990fe 0x21fc45c82af03be 0x21fe74482030b1a)))) (q (q (q (w 0x1e8455980ad1189 0x80c1c383970f32 0x118245cc0250402 0x54c2a184b7008a) (w 0xc0c18380df0b6e 0x7b40f882cb0b12 0x1c45c8b390776 0x163426384cb10fe)) (q (w 0x1e9445887ac808b 0x1e8c0f6c7990f62 0x274165833508c3 0x80c59c83bb03e2) (w 0x131c265887f000e 0x4b225bc0450402 0x444f582590496 0xf0c165833301b6))) (q (q (w 0x7b206dc007013a 0x298406d812d930e 0x80402284b7072e 0x131c265887f0406) (w 0x171c1008460808b 0xeec04e82cb0662 0x1142be85831672 0x1c10184cb098e)) (q (w 0x339c73e404590fe 0x1ccc0e882d117b6 0xa8c3d487990f62 0x5b40ad807f015a) (w 0x2b1206dc1f5023a 0x295a08ec3c303e6 0x36bc08e4045808a 0x36c69b85dc823b))))) (q (q (q (q (w 0x132c253812d1172 0x1e8410088f314ae 0xecc19383330f46 0x1c00882030b1a) (w 0x15fc171803f0086 0x47400983110b0e 0x21fc02282e10732 0x80409687a28087)) (q (w 0x47417182030996 0x21fc02282e10732 0x295c02183c3013a 0x132c100812c8087) (w 0xb8c10187a314ae 0xef404e887f008a 0x29da021cc1b0086 0x2741e182cb064e))) (q (q (w 0x11600380431836 0x1e9444f8a930f59 0x168411c828d0cca 0x189c2d8802504da) (w 0x1e643a68c1908c6 0x80c1008c1b008a 0x198a022c0a70086 0x88c136828d1422)) (q (w 0x9410187a1015a 0x161c1cb81f50f32 0x77c56a809f0052 0x80460c8e89008a) (w 0x10a014c0a70406 0xa6053802908a2 0x2f7a021c9e70f31 0x12d422780458026)))) (q (q (q (w 0x10a420e8c191836 0x1e8422d8044813f 0x11844798423086a 0x80c100809f096a) (w 0x29c0148c191836 0x12d422f804481b7 0x109421b8c191836 0x4b6056876e823b)) (q (w 0x26cc0b6c8a1188d 0x4b43f187e70fb6 0x9422d87a10f46 0x306c25a8045023a) (w 0x10e421284371832 0xfc404f820101b6 0xa605382030052 0x1e943d88e9b0f59))) (q (q (w 0x80c3d1809f8f3e 0x251c28a40db898e 0xbea08ec25d0972 0x2264342897507d6) (w 0x309c34786030c12 0xdac3a6811d0a46 0xadc20183ff07e6 0x1e7c3d287ad1566)) (q (w 0xfc43d187a90f32 0x131c25c82030546 0x43206dc0db0ba2 0x222c47b86fd02a2) (w 0x39dc3fa866d11f2 0xdac36586c10d8a 0x1e7c3d689831366 0x36c15187a30f32)))))) (q (q (q (q (q (w 0x131c3d284b90052 0xcd206dc0a70406 0x114c3a68acd04ba 0x27c1b589ff08b2) (w 0x1e8c3cf87ad1306 0xa43d280db004a 0x39cc26380a70406 0x27e01480a70406)) (q (w 0x2132022c0170089 0x111c02240db81e6 0x311a06dc0db0882 0xbca086c4ef0da6) (w 0x1be4340835f067a 0x54621980da823b 0x1e8204fc44b013d 0x1e944c1809f1442))) (q (q (w 0x80c01484c70f3e 0x10044714029814e 0x7b62918b4c813f 0xa452b41f38d1e) (w 0xa660c80a70402 0x966263847f0f95 0x80e05382031ce5 0x29c10183d914c1)) (q (w 0x275c01242038052 0x1f5a170c26504da 0x2982179c7d907b2 0xa4053820307b6) (w 0xadc260810c8407 0x148c741410d8802 0x227c444840118ca 0x1b2c360860d11f2)))) (q (q (q (w 0x270a19ec36b15ce 0x37d423643b3815a 0x1eb420ec36b015a 0x381c01244618406) (w 0x166c1d984610e62 0x350467644618052 0x19ac30382a30432 0x1ea430686cb0c16)) (q (w 0x7445ed82d1016a 0x8742304219815a 0x129e520802888c3 0x1e7c13684011019) (w 0x246410187990f62 0x258225bc461094e 0x23e444c83a50ae2 0x2b1a1d2c6050c06))) (q (q (w 0xa340b08add03ee 0x196419288c1130a 0x1b2c36086bf0cda 0x30d41808bf706ca) (w 0x15f42e484ed074a 0x2cdc256811f07e2 0xcec534853305be 0x2b343d488111306)) (q (w 0x24c413687a50e6a 0x27a43e0825d16a2 0x129c1ee84b70b72 0x29c151858d0996) (w 0x31c10184630052 0x2b1a192c91908c2 0x6840d1854b1d52 0x19b44b589851702))))) (q (q (q (q (w 0xc0436586c30566 0x30d44d9861b0cfa 0xdac40882a3184e 0x4921d2c26d1936) (w 0x18a410681f70152 0x6840d18301125e 0x1b2c4c2828d17ee 0xe94305860d0cd6)) (q (w 0xa8c44c88c11936 0xdac477826d1022 0x126c3d4879f0f5a 0x2ffc3cc83a58406) (w 0x246406380a70b72 0xf5c19e879e894f 0x1e843d487b10f5a 0x80c0148325094e))) (q (q (w 0xa8c04f432588c2 0x24c419a8acc813f 0x27c3d8845904ba 0x1ea43d683d70f3e) (w 0x80c01480a70f42 0xc940128461067b 0x944eb89190f32 0x92192c21d064a)) (q (w 0x1e7c19e809f074a 0xf143cc87a90f5a 0x80c231802907ba 0xcf648c821d018e) (w 0x1e643d682190f61 0xcf41eb8bff0f42 0x8741018029014e 0x319c4e142199232)))) (q (q (q (w 0x11743d0433d815a 0xc94132833d074b 0x4c4ee433d843a 0x263a1d0c3a108c3) (w 0x1e841eb879f0802 0x87413280290b42 0x80c19e8025064a 0x116c56644a793f2)) (q (w 0x2ffc49883dd096f 0xa405384a716a2 0x87410c820308c6 0xf745ff87b08433) (w 0x9410c83c50e72 0xc94132821d067a 0x80c2318029014e 0xa8c1b487ac8433))) (q (q (w 0x182c33587a90f32 0x319a192c60d0d96 0xfac05c832505c2 0xa8c24d8899015e) (w 0x24643cc80ad0406 0xecc31282190e9a 0x2be3d482a30d1e 0x383a170c3f717b1)) (q (w 0xb4417080af0ee2 0x80c10c80ad0e9a 0x168410740af8f42 0x146c3d88043004a) (w 0x11fc5df87c118fe 0xdc44e443258f32 0x246419287a5067b 0x80c10c874d0806)))))))) (q (q (q (q (q (q (q (w 0xa405783d70f3e 0x1e941588176864b 0x1bf405d89c9075a 0x1b04362860d11f2) (w 0x1eb41b589b30d96 0x1d341018403064a 0x2bc1eb879f0432 0x28f2014c21d0052)) (q (w 0xa8c73d8e130152 0x5de201833c815f 0x1752101c5231991 0x1c7439585bd1d56) (w 0x251475485a10546 0x9210cc69d1182 0x82c75481590a7a 0xcd402243258a36))) (q (q (w 0x172c1f4804486d3 0x11a21b8c5ab066a 0x26344a584031a12 0xa429e853b06e2) (w 0xdc2253c49b1636 0x9944d7822308be 0x16343eb84a71472 0xa40ee891b0396)) (q (w 0x1ef445644a78a8e 0x8bc56e8cfc8a2b 0x25841468225130a 0x28ba29dc1cb04da) (w 0xa40ee891b183e 0x77448d89aa8a97 0x8c426d45838052 0x42c1118dc289b7)))) (q (q (q (w 0x4dc6508deb00a6 0x132c1038d8502fa 0x774151858d0936 0x1bf46b846278052) (w 0xa3448586690216 0x5fc0c48d6a8c53 0x8bc1128cfd0313 0x20c41b584c10c52)) (q (w 0x136c3ac84390c4e 0x160c3eb826d12c2 0xf742a580a50152 0x72c151849b08c6) (w 0x246c414882d0efe 0x1c5a2a5c02903ba 0x1cfc2e58dd31c02 0x19943928cb51ac6))) (q (q (w 0x252c21980e90f8e 0x1dfc41884c109b6 0x20a440982b71ce6 0x189e13681dd1236) (w 0x5fc30285e30249 0xa2615182890cde 0x14242f1c4451645 0x252c2198ba9089e)) (q (w 0x2a408f86270512 0x9b460f896112ea 0xadc267820505e6 0x209c1ed88131ce6) (w 0x1dfc0e5849b0a96 0xa40ee891b1052 0x20c409b8d848a97 0x37ac4a587c70982))))) (q (q (q (q (w 0x88c17988cd07e2 0x133c10284eb075a 0x204c73982b7107e 0x1dfc2c6882707b6) (w 0xa40ee891b1052 0x81a09bc8f9126e 0x16342658d850272 0x2e0209cc02903ba)) (q (w 0x326c33c8ca30636 0xdac26081431366 0x88c21c81391062 0x136c14689490eb2) (w 0xa8c24d87d704da 0x246c416877f0b72 0xf741d1802903ba 0x1cb409b89ab08c6))) (q (q (w 0x196434289070cc6 0x194432a86571132 0x77448d88290a96 0x117c59141378052) (w 0x20c22a5c423086a 0x152c63487311c5e 0x199451e87a1099e 0x36a432589370c16)) (q (w 0x8c405280a903ca 0x72c151875917ca 0x942d5882d0efe 0x246c2c187d7026e) (w 0x1dfc6c6802903ba 0x9401481dd1236 0x11441ee454b826e 0x4de09b80250a96)))) (q (q (q (w 0x139e45e850d09cd 0x65c10b87b703b5 0xfb45cd85cb145a 0x1d541ab8e750b5a) (w 0xf7427384c708fe 0xa40ee891b026e 0x1c946b143ed8b1a 0x88c3eb87f904da)) (q (w 0x171c10281310562 0x9646308bb90b9e 0x139c01283ed0a1a 0x204c263847f02e6) (w 0xf7401481dd1236 0xfb61ee8471026e 0x29e40988a6f025d 0x143c238c3530a7e))) (q (q (w 0x10d45dc8ac51646 0xfb45df83b50846 0x4dc01481dd1236 0xa40ee8470876b) (w 0x1c26489a688e3 0x85c04c44c988fe 0x150c45e83710a1a 0x11fc0b9858d02b2)) (q (w 0x16b45f14099898e 0x143459144e78732 0x54c0ed84e70b6a 0x4c46a6800f0132) (w 0x5cc23884c90236 0x77448d877f0b1a 0x2efc263847f0052 0xed41f681371c72)))))) (q (q (q (q (q (w 0xaa409587a08133 0x14fc53c81590a32 0x246c5df877f06a6 0x2874521802903ba) (w 0x2b141d7847f098e 0x46e1f681370132 0xa40ee891b0f41 0x85c1b885428263)) (q (w 0x35a40c9417382a6 0x139c098817302ae 0x96450e811b1646 0xfb45df8e390132) (w 0x1dfc09b847f098e 0xa40ee891b0b1a 0x46e1e881968133 0x4c6213843b0089))) (q (q (w 0x1f0209bc1dd040d 0x3fc04c83d70f7e 0x26d46e0811a82af 0x3fc263847f0b1a) (w 0x1120b9c09902ae 0x22f432941938a2a 0x2ee4630832f0296 0x16340b981930a1a)) (q (w 0x2641eb802903ba 0x5ce0ab84c708fe 0x14342a184530089 0x7742c68c61147e) (w 0x53c263847f0052 0x114c08d419382a6 0x55c263847f0b1a 0xe7c28c411b8132)))) (q (q (q (w 0x9645dc81150552 0x239408d80450a1a 0x3fc04c81730326 0x29a469a40ff82ae) (w 0x163423f84c701fe 0x3fe04c83d707b2 0x264c08dc8f10cad 0x89467e415786d6)) (q (w 0x198c69d8039051a 0x195c44c89370c16 0x8946e840398ca2 0x2a409286290c46) (w 0x62401c8c1f12ea 0x8143ea826d02ae 0xa40e582a30936 0x205c260836b1036))) (q (q (w 0xf641eb881501fe 0xf5c40f879f0132 0x116c4f940398132 0x136c11187570272) (w 0x9b43bd81cb08d6 0x246c39a82050faa 0xf5c01c84cb03ba 0x313a092c0290132)) (q (w 0x27cc5d4850908aa 0x1f5413684db0eae 0xf5c3bd81dd040e 0x49408f82df0052) (w 0x37c404c80390996 0x2cd201cc09907ae 0x1c3c1118c551b06 0x285c2fb81c9112a))))) (q (q (q (q (w 0x27243b687f10d4e 0x1e9420180c7056e 0x4e650b87ec824b 0x1d3422a878d096d) (w 0x2641eb83d9024a 0x132c014803901fe 0xf6410287a3040a 0x10ec6f341258132)) (q (w 0x115422d8cad02af 0xa244b041738f02 0x227432880a50152 0x9b40b9875b0cde) (w 0x5ce0e5849b0fb2 0x77410382b702ee 0x2641ec8039024a 0x55c5a941778052))) (q (q (w 0x81c04c87750ea2 0x2d8a0c4c02903ba 0x142c2848a69061e 0x172c2e78b370b5a) (w 0xcf44d783f10446 0x6220c9c1cb04da 0xadc0b9819302ee 0x2641eb83d90b1a)) (q (w 0x49410384cb0072 0x2c320b9c02903ba 0x1d7422a815708b6 0x1e0c3ed826d09b6) (w 0x774092820702e6 0x49601480ff0132 0x55e05d8a0318a5 0x29405485e507d6)))) (q (q (q (w 0x72c151889d03e6 0xcf41f983ff06d6 0x55e029815682e7 0x13cc08487c90aa1) (w 0x5de347862f0a46 0x182c028865715a5 0x18943fe80b5165e 0x9c4139815702ee)) (q (w 0xcf41ff83f302e6 0x13041b581cb0546 0xe340e9865082e7 0x18943fe85e515a6) (w 0x85448841778546 0x26940b987e28313 0x2d320c9c7df0fb6 0x18bc0cbc35d0a56))) (q (q (w 0x223427041d38d1e 0x74c43184c110d2 0xcf40ab83ff0ffa 0x894408889d0546) (w 0x72c13689af045e 0xa261f58b26842b 0x29413682a303a6 0xacc4a142df86d6)) (q (w 0x213c1b582df07fe 0x89411782151096 0x9b44d7889d1022 0x6220c9c1930396) (w 0x260c0b942df8216 0x8143d487ad0f4a 0xe409281738326 0xa404c83d701fe))))))) (q (q (q (q (q (q (w 0x17ac5c941938936 0x26bc44e80a50152 0xcbe13681cb0546 0x14432b860b016d) (w 0xa8c3fe8177183e 0x42c19741778396 0xadc26081cb0312 0x21043d182050fb2)) (q (w 0x4940c98839107a 0x2641ec80290072 0x1174012403981fe 0xe604c803901ff) (w 0x77452b84cf040d 0x26ba04cc0390052 0x10d40224125844a 0x241c4ce41938846))) (q (q (w 0x173c11181e50c96 0xe5c5f3848b16fa 0x116c0c981cb0906 0xcbe01480391832) (w 0x1a141978b150e89 0xa640f280850c92 0x173c19982230536 0x385c5be805b0596)) (q (w 0x64c2458be70562 0x30640e588f508b6 0x12e410280290906 0x16e1cb803914ae) (w 0x1e8214cc1931bed 0x77448d820500b6 0x9b426d405b8052 0x37c402d8098865f)))) (q (q (q (w 0x3a1c52b405b8132 0x30dc3d1439f8072 0xe401481dd040a 0x16c1cf80990906) (w 0xe4102855480b7 0x9b426d8028873f 0x16c1cf8098875f 0xe7e01c8c1a80b7)) (q (w 0xed646086650a75 0xe7c414821500b5 0x306401481dd1236 0x1f5c25380250072) (w 0x77448d88310b06 0xe8c01c8c190052 0x126c0b943ed80b6 0xe8c01c8c190052))) (q (q (w 0x16e012839f00b6 0x2642298c7706d1 0x106c1f6805b08b2 0x1e8a01cc0391832) (w 0x8142c1805b8896 0x204a01cc0990072 0x115465640998bea 0xda6204875882e7)) (q (w 0x14308821312b1 0x33405280a9003a 0x185c05d80b512a2 0x8fc204864b0c16) (w 0xa40e582a31876 0x25144838a36873f 0xe42f043ed8c16 0xfb432588cb0fce))))) (q (q (q (q (w 0x72c1cf88230806 0x16c21f6c0290072 0x72c01c83ed0de2 0x32844c5446b8052) (w 0x183c05e81470422 0xa8c05487fd019a 0x185c3218899047e 0x51e0e58c3b0c96)) (q (w 0x51c0fd80351175 0xeb41c5838d0042 0xa8c24d840f14e6 0x192c4a286431132) (w 0xd601481cb1876 0x1f5474b8b730049 0xf643cf84cf040a 0x11ac01a88151026))) (q (q (w 0xa401c83ed0b62 0x2dcc26787a0806b 0x8462918c5c828f 0x20c45748c1b1051) (w 0x30ec2fb871f0896 0x3064014823f0396 0xe340a38024871b 0xfc424541478896)) (q (w 0x13042e28b110562 0x192436a823f09de 0x16c461d85f70e3e 0xe3601481cb0072) (w 0x131c27684550b69 0xe3441c85bf08fe 0x16842fb871f047e 0x30ec22e802508b6)))) (q (q (q (w 0xa40e580390b62 0xe3460c8840871b 0x16c401a8147104e 0xf5c41341478072) (w 0xd601a814707b6 0xd401c839f1069 0xe41cf8afe828f 0xe341d78a22871b)) (q (w 0xd40a38039073e 0xf5c22d8a18806b 0x23d434b4147872e 0xf5c01c8b39012a) (w 0xf5c60d8147072e 0x89411781d2871b 0xcf44d7881107fe 0x1ec20bbc26d02ee))) (q (q (w 0x5da19ec0391bba 0x5de0e581570546 0x214c0bb803915fd 0x126c014803910d6) (w 0x1ec410280390fce 0x5de1c680391046 0x81422e83d119c1 0x151c26380390b1a)) (q (w 0xcf60bb838d067a 0x2354283802d176d 0x29fc2ad80e7053a 0x21d463f8535040a) (w 0x1e4401481dd067a 0x131c23f8039071a 0xed219ec177177e 0xe3632189371132)))))) (q (q (q (q (q (w 0x41c12c84551a29 0x2274054838d0316 0x31fc299802504da 0xa401c886b0936) (w 0x2d321c6cbbf08fe 0xe7e1b5802504da 0x21d41cf85d115fd 0x1f9c1c68bbf0a36)) (q (w 0x1d9c0bb8039067a 0x37d457341778072 0xdac0cc8ae6867b 0x79a0ccc0290802) (w 0x16844e7810713be 0x6643f18c7f004a 0x11fc2638bbf0a36 0xa42fa84010396))) (q (q (w 0x146c1f380248333 0x22ea153c2a718fe 0xe2c3478c5d0ffa 0x235c2de857309f2) (w 0x1b0432c82a30b42 0x314c4a2871d11f2 0x17dc0c581090396 0xe3620089c90d4e)) (q (w 0x1f7c153847915fa 0x17d44e4869d1182 0xe7e26780290802 0xe7c3f18e21116d) (w 0x1e644e489450e3a 0x10042fa81990fb6 0x1a520ccc1770052 0xe5c59c809511ea)))) (q (q (q (w 0x2b6a1cfc3d7028e 0x1a540458c3d086e 0x131c5b6820711ca 0xf5c0a3839f08fe) (w 0xa40ee87d50ea2 0x131c4de408b8332 0x26bc13680fe8333 0x5dc0e5808b0466)) (q (w 0x1d32045c029006a 0x2ce447a81df012a 0x1d3207fc39707ae 0x81460c80ff028e) (w 0x1eb207fc19907ae 0x1e943cf8e9b1832 0x51e10280ff02ee 0x1e920cccc93125d))) (q (q (w 0xe7e3cf87ad021a 0xe344608479054d 0x10044e487a90d3a 0xe7c3cf87a50052) (w 0x5dc01282050b36 0x51e22e814701fe 0xa40ee802d0925 0x1c7a016c4c708fe)) (q (w 0x273c2de81071846 0x9401685a109da 0x2efc263847f0396 0x117410284010052) (w 0x37c40a380ff02ee 0xb601a808b01fe 0x2c22045c20500b5 0x9b44d840ff84da))))) (q (q (q (q (w 0x5de2288024828f 0x8cc48e87211129 0x1f6401285a10052 0x112c22e80390b62) (w 0x26ac016c02d0116 0x20d40a381768117 0x22c3eb80290072 0x9b44df408b805a)) (q (w 0x248411041778b42 0xa9e2d0826d1a16 0x182c07289fb0109 0x6740d2864b0e7e) (w 0x13b408387c303c6 0x2c8c2da8259132a 0xd43ac81cb08ae 0xe042fa88130466))) (q (q (w 0xdac23f84c71212 0xa9c0128d511062 0xe441a8bbf0a36 0xb404588270052) (w 0x78e01687a0806b 0xd412cc2050fad 0x37a201ac1e3005a 0x117c14082071822)) (q (w 0x14c4398845704fe 0x1dfc01481dd18fe 0x28ba0f1c4cb005a 0x78c01282a7828e) (w 0xb401c88350052 0x94153802883c7 0xa9e0168039106a 0xe062df89551129)))) (q (q (q (w 0x9cc2928bcb1a85 0x180c01d8952873f 0x2a402880b91502 0x72c08d81fa8077) (w 0x78c418836b0052 0x46e016808b104e 0x15442ac81830c65 0x227c37e8d1f1986)) (q (w 0x13bc3288655126e 0x255c68f8274875f 0x19b42fb889f112a 0x63423686cb0d82) (w 0x255c517418d86d6 0x6342a887030cda 0x2942f583af1316 0x1ee441682a30236))) (q (q (w 0x20d415385d109de 0x20a4260803b0072 0x78c418836b006a 0x72c016808b104e) (w 0x33ac12c411b8052 0x20d401487030f42 0x33f20c6c039005a 0x72c260803b1d2a)) (q (w 0x9d6116889484b3 0x260467e425984b2 0x17dc36a871f1986 0xec27782590c92) (w 0x156464a81cb0982 0x20b424d811b031a 0x20d427784c106d6 0x20c401a88290072))))))))) (q (q (q (q (q (q (q (q (w 0x22c413802903c6 0x8143ef402d805a 0x1ea41c080290466 0x33f201ac02909c6) (w 0x180c44c81fb030a 0x72c001889d016a 0x222c44b8bd48007 0x55c05686050c06)) (q (w 0x2b401a80b50396 0xee2778029005a 0x22e263858d18bd 0x29e46a783530f15) (w 0x1eec0a781db0296 0xa40ee8039000e 0xf142638c75001e 0x1e2c6847f005a))) (q (q (w 0x133c06c8e0711dd 0x47c327400f805a 0x1e943cf8bbf000e 0x72c1b58d67001e) (w 0xec2a380ad0052 0x2e843cf4007805a 0x1e943d1808b001f 0x8f4315408b805a)) (q (w 0x24dc4608895064a 0x188c05a86050c06 0xc401e8ad31576 0x47c0c28d4d095e) (w 0x163424d8cbb03f6 0x2b41e280290396 0x17e423f84cf005a 0xb42a3841b015a)))) (q (q (q (w 0x46e01d80070116 0xa201ac4dd0069 0x53e01680ad1c4e 0x46c0a782330c8d) (w 0xa4003808b006a 0x36fc61d40078076 0xee11f8380806b 0x325a045c4430089)) (q (w 0x46e3d880d91bb6 0x16c401680ad0052 0x16c2003c039000e 0x2b401c80290236) (w 0x133c3d6411b805a 0x1eb20a7c0070996 0x2b4a0c6c7e3040a 0x14c028874b1322))) (q (q (w 0x35142df41e3815a 0x78c05b4259847a 0x18bc30180ad0936 0x190c12c862b0c46) (w 0x72c2d08e070e26 0x78e39c827104e6 0x78a153ccf70fbe 0x53c15382050f52)) (q (w 0x9408d802d0052 0x174406c87ac804b 0x78e003802d004a 0x78c398827f040d) (w 0x174401481dd01b2 0x3660a7802d004a 0x14c406c813316b5 0x195c35883cd059e))))) (q (q (q (q (w 0xa44eb82651976 0x940a7802d015a 0xe0c0bc80408267 0x299c2af84730696) (w 0x4bc2e182970ac6 0x316c0ca8133040e 0x195c35883cd059e 0x14c44eb82651976)) (q (w 0xa40ee8d511832 0x2c6c05683c50072 0x53c016849b004a 0x8cc10287e2804b) (w 0xbac3d6864b112a 0x944208c5f103e 0x2b42c6814f01b2 0xa408d8007005a))) (q (q (w 0x336c4618ae8800f 0xa62168c3c804b 0xb605880b30d29 0x68c27981091515) (w 0x10655489928073 0x112c06cc3470f41 0x1eb42288e648237 0x1ccc50b8dac825f)) (q (w 0x1cb43728d008267 0x5e616a8890829f 0x1e8405680070f4e 0x18ba0f1c45d032b) (w 0x1b6c38287970b52 0x1a7435187fd0cb2 0x13ac084810b0d4e 0x11ec25e89831282)))) (q (q (q (w 0x1e7c0e587a90f36 0x1a1418984ea840f 0x180c30488f90db6 0xa5e25e847b0c0a) (w 0xbec16983650549 0xffc27f42a785ee 0x222c4e48e710802 0x1bac153868111f2)) (q (w 0x2dc10380a90ffa 0x4243d4879b052e 0x11ec0e58c070216 0x81e25e879f1306) (w 0x13b42dd85cf0f61 0xeb4738822307e2 0x12f447c888b107e 0xdb4204897e852f))) (q (q (w 0x72412387330e9a 0x88c2d0876d037e 0x2562123c1e30f66 0x168410080a70396) (w 0x1d343d181e30f66 0x28f43cb8e14854f 0x29c05281cb112a 0x18342fb86db0402)) (q (w 0x1a9c34e86a30cb2 0x1fc44e48be900a2 0x1e6c3cf89830806 0x12f40f187b30f52) (w 0x2e9a17bc0070f4e 0x37cc0508be705ea 0xe5c2c780071686 0x116c47987a107ae)))))) (q (q (q (q (q (w 0xc2c1eb82010dfe 0x120c3d888f30f42 0x2cd459088d485eb 0x62450b81070392) (w 0x80405381cb040e 0x12f40f187b30eda 0x1e7c4c180070f4e 0xbdc3a682570a8e)) (q (w 0x81e3d887a305ea 0xca41a683e91599 0x140c0d985650abe 0x81c3d284d11256) (w 0x2ea0d9c76d0f62 0x1ccc50b836d0e76 0x17cc11186ef119e 0x1db42008201014e))) (q (q (w 0xa9c3d181e3000e 0x2cd2103c4d10366 0x29c39981cb0fc2 0x18342fb82011872) (w 0x335405686b30dde 0x1344103873505aa 0x1c3d3876d0f4a 0x146c432420783c6)) (q (w 0x1c3d388db0e6a 0x1c409942f58b72 0x47c357819b0d0a 0x2b46488cd50a36) (w 0x4ce25e82d510ca 0xfc417bcbe708f9 0x24fc4bf80b30162 0xe5c3998a1706da)))) (q (q (q (w 0x2c450c847c8617 0x1c4071845b0166 0x1e841cb808f0616 0xbd42cd85970266) (w 0x91c149825314fe 0x16842dc876d0446 0x120c24087a7097a 0x72c1d18007040e)) (q (w 0x1e8c10080a701ce 0x6cc15381e30f66 0x1b2c12c8198811f 0xb4c49b889f0d1a) (w 0x2a04302860d056a 0xdb461c8b2f0416 0xa743998a17037e 0x1e6c05180e1119e))) (q (q (w 0x12f423d876d0f52 0x1e9c63d81cb040e 0x29c07385a1000e 0x78c3d987a30402) (w 0x38604781b3054e 0x1ac03d8601172d 0x1ccc50b80e306da 0x6fc0e482950182)) (q (w 0x1ae073876d033a 0x11545c885b7198d 0x1e842c7839707ae 0xa7413282770e72) (w 0x39c04780e100d6 0x78c3d985b90402 0x12040d982a70f46 0x1ae00382070906))))) (q (q (q (q (w 0x1e7c100838d014d 0x6cc103847b00d6 0x1c3d387a90f46 0x39ca035c1e30f66) (w 0x1ee03583a30896 0x1114735844f1599 0x1e7c1ed82851cb6 0xeea035c06b00f6)) (q (w 0x46c3d9407b9b5e 0x1eb400387a708a2 0x336a060c06b011f 0x1e7c20080e18da2) (w 0x33341b587a107ae 0x3043d180070f4e 0x1e9a071c06b0f5a 0x1ac3d6800714e2))) (q (q (w 0x15a448183a68237 0xf5c3cf836b0236 0x3043d18ccd0f42 0x1ac3d680070f4e) (w 0x4ce69c87028237 0x13b44178551187e 0x95c2e585cf0b3e 0x46c1f884030e9a)) (q (w 0x1ec428e87a90f36 0x1e7c1b584bf01c6 0x1e8c66687a107ae 0x1eb400387a70182) (w 0x2ec42e7411b80d6 0x11bc0ccc3f10806 0x1bf4483855109da 0x1e7c08d87290e56)))) (q (q (q (w 0x12fc1b587a107ae 0x1c3d3851d199a 0x1ac3d680c10f46 0x27ba071c0e30f62) (w 0x36c428d81931bde 0x16ac4798c030bba 0x38c3d9858b0eda 0xf5c3d080071732)) (q (w 0x1eb406087a306d6 0x13d4160411b80d6 0x14840d341b389de 0x19c40d985510ab2) (w 0x31bc1f585df0c7e 0x225c4b586fd0482 0x1540298051113e 0x1b0435f86c30d8a))) (q (q (w 0xdac204846f12de 0x1ab466a41a785aa 0x1e7c1eb87a105aa 0x29a0d9c0070f4e) (w 0x332c2cf82010722 0x11941fa840504fe 0x154428d85210a3e 0xdac07187b30f52)) (q (w 0x1e7c5cc811b0f62 0x1ac3d680c10f46 0x1c643cd80070f4e 0x6fe0d986fb0d86) (w 0x166c22f857d0b69 0x1ecc13f84571996 0x13bc3d284ed01c6 0x1e7c08d87b1037e))))))) (q (q (q (q (q (q (w 0x2f1a0f1c06b0f5a 0x94c63080ad08f2 0x1ecc57182010b36 0x69c3a682d501c6) (w 0xa143d383d70f42 0x13bc3d284ed0f36 0x146c654819d037e 0x1e8c08d87b103c6)) (q (w 0x2e640d986fb0182 0x1ac3d680070f3e 0x11743d9411b9742 0x38e08d87a101c6) (w 0x17dc2f5861f1a91 0xcf43658e77014a 0xdac5738e9b171e 0x25fa08dc4010396))) (q (q (w 0x46c05341a786d6 0x1c3d3879b0402 0x1ac3d680c10f46 0x6ce4dc85bc8237) (w 0x2b340dfc4370915 0x13bc3d284591b5e 0x1e7c3d684530366 0x2f2466488a28367)) (q (w 0x1e8405682db17b6 0x1ea43cd83450366 0x6ce00387a70f5a 0x6040f1c6591315) (w 0xdac4d98bad0d96 0x1eb40d985210242 0x1e9c2c5859d0972 0x1d34116823d000e)))) (q (q (q (w 0x31043d041b3847e 0x6cc2b4820788ba 0x29c03580c10f46 0x46e08d80e30402) (w 0x15a406082070f45 0x3043d1811b034e 0x27ba08dc06b0f5a 0x16ec11e822d125a)) (q (w 0xfd400387a70f36 0x192a0d3c36b080a 0xdac0d3889511e2 0x3043d1811b0972) (w 0x162c2ce806b0f5a 0x46e0718201014e 0x1c3d38ccd0f41 0x3043d1806b0f5a))) (q (q (w 0x1c63687a6834f 0x46c3d187b30b42 0x46e03587ad0182 0x6ce15f810b180d) (w 0x1674035800709b1 0x122a103c0e30b1e 0x116c120c1931b5e 0x91e2c7859d144e)) (q (w 0x94e1b586c308c9 0x3a7c2b68bab19c9 0x94c48686df074e 0x12e43d4850d0332) (w 0x91c3cf858f0b3a 0x1ecc00387a70a3a 0x1e8c10387ad08ba 0x1ec4071806b0182))))) (q (q (q (q (w 0x38e22a84b70236 0x66646c82231c51 0x38c3d08201014e 0x1eca103c11b0f62) (w 0x1e9c0c98207199a 0x1e8c03587ad000e 0x38c73987a10182 0x2d92035c11b0f62)) (q (w 0x38c0d340c18ad2 0x36c41328ce8834f 0x1ac0d387b30b16 0x80405380e30f42) (w 0x3012035c11b0f62 0x1eba071c0f10392 0x14c05b411b80d6 0xb140618b40834f))) (q (q (w 0x368c02f8b07037a 0x1c3d740c381ca 0x18d405341bd8f4e 0x80604e80a68393) (w 0x111c566842f1b3d 0x14dc2b085dc840f 0x11740a387b2848f 0x94e03587990f62)) (q (w 0x9de3cf8401123d 0x1e6400387a70f36 0x2acc4c7427f80d6 0x303404e874d0812) (w 0x1684188827f072e 0x1e64053845d0f66 0xf5c13b409d80d6 0x11743d98253013a)))) (q (q (q (w 0x1c3d387b10f36 0x276188806b0f32 0x224c0268c511411 0x1db4056849d0f66) (w 0x1e6405380070f4e 0x1ccc031874d00d6 0xb541b58b970f5a 0x2d64236874d06b6)) (q (w 0x37d43d080070f4e 0x1ec404e87a1015a 0x9de5f9868e84a7 0x15c40e681810eed) (w 0x386c1fa82210522 0x17c444b866b03ca 0x1814301860b126e 0x1ea43cd88a90466))) (q (q (w 0x1e6418880070f4e 0x1e843d8825300d6 0x115425b409d813a 0x250a04ec09d0303) (w 0xdac4f8422186ca 0x65604e819484a7 0x198a13fc2331c51 0x2742149c28d155a)) (q (w 0x33a14ac6a70e3e 0xa5620782950c32 0x29a0edc1dd03b5 0x25c05341f583ea) (w 0x7c60f880a6812f 0x29a130c1dd04c1 0x92c05341d583aa 0x93612680a68497)))))) (q (q (q (q (q (w 0x29a089c113014d 0x97405341ef83de 0xa9e4f580a684bb 0x29a162c97b014d) (w 0x24405342db95a2 0xbd632f80a68123 0x29a185cb51014d 0x9440534313896a)) (q (w 0xc962c080a684a3 0x29a12dc25b014d 0x2ffc053433d9262 0xd4e65c80a6869b) (w 0x29a1c1c1dd0c61 0x45c053438d900a 0xebe0ee891a822f 0x37521dac1dd1c61))) (q (q (w 0x77450643d183ba 0xfb65af80a687d3 0x222217c1dd17f1 0x774104408983ba) (w 0xbe01780a68413 0x28208cc119014d 0x2c6405340a183ba 0x75e0eb80a683bb)) (q (w 0x29a232c4fb014d 0x7c50340a7959e 0x1c40c446b8042 0x351c1c844719042) (w 0x129e2d0895888fb 0x17aa257ce77170d 0xdac5a644b5814a 0x2e1a263c26d096f)))) (q (q (q (w 0x194439289751d52 0x6cc41384330f8e 0x1fbc4168215056e 0x104090847b0396) (w 0x10613684db0eb2 0x1cfc0d2836f14e9 0x209c1ed8e49006e 0x1d640208813098e)) (q (w 0x151c241803909b6 0x20d4136851d097e 0x88c272403799e6 0x1f5c6798835091a) (w 0x3692020c8291066 0x192c36d89451756 0x172c11188950c86 0x167c2b385690b4e))) (q (q (w 0xea420b82fa842b 0x2f445c3801f075a 0x25ac4ba818b1bda 0x48c32c85f711f2) (w 0x12ac39687250e4e 0x35740be82151156 0x136c63c87590866 0xdc41480411026)) (q (w 0x72c3f7877f105a 0x20d4136851d097e 0x20cc41387d719e6 0xdac1368eba8083) (w 0x11c45d0882a842b 0x16cc0ea858885f7 0xa9c53d838c882f 0x75412581f4854f))))) (q (q (q (q (w 0xf541cb807a8497 0x131e114893a871b 0xeae581895b0755 0x31c2264c0ad1c3d) (w 0x227c25444cb8ad2 0x25141d644a9926e 0x136e1698ce4899f 0x139e49b88f91b69)) (q (w 0xa3460f820d158d 0x836136866d0cb2 0x9b45ae856b041d 0x8c44dd883489d7) (w 0x22bc41a44f38466 0x88c11882330eb2 0x12ac3708d0689f3 0x9b44c9851d0caa))) (q (q (w 0x171c22f81308957 0x349a098c4ed0b56 0x5bc2af44fb8daa 0x115c591416f9472) (w 0x14564d5883289ff 0x17c228cc4f30fad 0x16d2290c23f0812 0x10fe21f8de90a06)) (q (w 0x1182299c23f1b85 0x1772230c39b0732 0x2304489427984f2 0x6543d74537912e) (w 0x14fe21b8b668a77 0x2cc0588df305ed 0xf5c1cb83d308b6 0x1fa058c7af0b1e)))) (q (q (q (w 0x312c6548733033a 0x147456c86db0dee 0x1e9c25e806b0f32 0x73c37642f7800e) (w 0x7941218915090a 0x167c21086430d9e 0x173c2e3822303e2 0x1e9425e847b05ee)) (q (w 0xccc6d783270662 0xeec018803f0562 0x37cc1738311181a 0x116c0c087a30f66) (w 0x1e6c225845d08aa 0xe5c03587990f4e 0xd5416785b907ae 0x2c63d780070162))) (q (q (w 0x16a0c0c4590481 0x2c63d780b1013a 0x73e2ce84d111e5 0x2b40978a4f0f45) (w 0x1ebc00387a70a8e 0x1572097c0b10f42 0x24ac6f9834b06ae 0x4bc3d684d10a06)) (q (w 0x2c43d088f30f5e 0x1e6467b87b2825f 0x2c43d087af00d6 0x1e8c228812f0f62) (w 0x2c63d7812f032a 0x176206cc3d901b1 0x4be2e8851d1566 0x36c3a680af0519)))))))) (q (q (q (q (q (w 0x1c9c2a387a901b2 0x1ccc32c89750c1a 0x2acc4ec8121196a 0x19b43d087af0ba2) (w 0x46c3cc812f0e5a 0x2be058879f1742 0x2acc0578ebd0f45 0x2e6408d87990ba2)) (q (w 0x1e8a057c49b0a8e 0x39ca04ecc57013a 0x2743d740d98162 0x27605787ad01b2) (w 0x15ac11181e504b9 0x1eba06cc5d30c72 0x2bc3d6809d1256 0x114c2868acc813b))) (q (q (w 0x65473988bd08b2 0x2743d980b10f5e 0x6f404e87b31b6e 0x2be1af8550813b) (w 0x124c1588107140d 0x325468340db8922 0x2bc40bf8d068237 0x2c462b8e7283e3)) (q (w 0x1284607408f811e 0x23e04787ae8483 0x23c3d185b90a75 0x1e7c5d083a48487) (w 0x4bc3cc42e78162 0x1ebc003806b0f4e 0x4da097c6bf1182 0xa3217bc7af00d6)))) (q (q (q (w 0x4bc4d9432784da 0x1ecc04e83f10f5a 0x27604787a305ce 0xac4605825d0e99) (w 0x1dcc11181ef0932 0x1e6404e850309a2 0x1ecc17b87af00d6 0x1e8c12187b105ce)) (q (w 0x23e058879f011e 0x27630688f91d05 0x23645aa83f11201 0x26cc1f885ce83df) (w 0x147461984ed025e 0x65412e81ef0f66 0x11ec260898306d6 0x23c00387a50f4e))) (q (q (w 0x4be058879f0f5e 0x4bc0f7cc2d0f45 0x151c00384d90b1e 0x1ac09b87af011e) (w 0x2fdc218412f8f5e 0x90e5fb8c20826f 0x25144838b8913c2 0x1b3c36b860d0db6)) (q (w 0x1e6c3d484890db2 0x11ec058879f1306 0x1e9c04787a5097a 0x90a173c7af000e) (w 0x1b6436b860d120e 0x2bd41f882208487 0x39c427681670b9e 0xcec55988110486))))) (q (q (q (w 0xc2c12e833d159a 0x1e7c4c1879b0f52 0x4bc3d685b90162 0x12f403587990a76) (w 0x1c3d3808f0f4a 0x88622e87b30f5e 0x2e2c50a8bf715e9 0x1e6c14b86c10dba)) (q (w 0x12f423d80b10f3e 0x1e9c2dc808f0f4a 0x4dc1d44243800e 0x1b5c36d8945120e) (w 0x4241218e710d9e 0x1ea417382210216 0x2c43cf89830f36 0x12f423d812f0a76))) (q (q (w 0x1c3d3808f0f4a 0xa5c110410b8f5e 0x42c340888b1a4e 0x1ebc00387a7097a) (w 0x1e9405889830f3e 0x1104103410b811e 0x1e9425e81bc825f 0x42c02d4137811e)) (w 0x42e2dd83ac80b7 0x1ebc00386a50f4d 0x16c3d080b10f3e 0x2dc08f0f4a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,32040297616816628276838419),(2,1805979735667294212),(3,2040039),(6,119860593524869),(7,14228455511),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,4686036006804967432252),(20,1013428677709635731),(21,116561924366485),(22,968379483135443008),(23,59243416400315122732539956),(26,4611924736697375571976),(27,5050849868033644279171949779230773),(28,34156213151735781605679149),(29,563017030878797853),(30,9076843046387410083975),(32,529896369939466217968622026805),(33,1135012670489198653),(34,131956026753228),(36,1148550411634647175),(37,7305658333200229924999),(39,12101573076290661130247),(45,1376413),(52,70126146921143557438939268),(53,16711688360),(61,69219120722233432773116110),(64,7674638256168252833927),(68,702644564997996597),(69,1148549861475991756),(70,1085494519158989007),(71,1876136),(72,118208037281844),(73,500916249433740747871160036878566971506754),(75,117107988783156),(76,64685353331873199203819573),(78,130881605035273225669034060),(79,4612194983465907298369),(80,85771907293237),(83,8117540287063797243956),(85,712711),(87,13577312605488510992463),(88,1745064),(96,572017632325894227),(97,64987622045089563243847813),(98,1139516821147631763),(100,5760867886269935744369493029289988),(104,477902286114187410320435323021),(107,8080633274370245238932),(108,945879286637256328235292024942),(109,841892322710077077191563845685),(111,139101979844796),(112,38388006967746292936835152),(113,72845455400660107969831048),(123,6247244631740855199448113017634822),(124,1121528812796551337),(125,131957302001805),(126,218259904036963),(127,572025876515299350),(130,9335183037310023884969),(133,12544348980005004935229),(134,4686036006804833181781),(135,1315106069726666756),(137,125905424130100),(139,9335097462319832473652),(140,4868352778273971378809521342300212),(141,7464813136390581461053062255345711),(142,15348200035464847679556),(146,292768064599400498),(150,572010485164728385),(151,76473450434697501147988128),(152,1148557009307803757),(153,27450548290),(154,555403963680349886941672969790262272868396),(155,1376361),(156,756683908410155076),(161,122113314269304002955452469),(163,69827377504309),(164,307041168638461097597651427356),(167,130568674500338612504674366),(168,76473413541209353728794769),(171,55528894382085),(172,102266259734690),(174,28991823952),(177,61146779990770191806619569453269368848),(178,188030649032774),(180,111225344837124888237309997),(181,1207024624592855044),(182,13023973341918680359004),(183,5172640920948884669455339540160674),(185,1008924527857074272),(186,846783026726225683925302427652),(187,572025879401078844),(188,6912925718),(192,631425893781194104020492017877),(195,170427658133519),(196,31435797935126603150802980),(197,20669964324),(198,136905304703040),(199,129359121261711106125381646),(200,572025878663102529),(201,1139542661952872654),(202,138555176583265),(203,572010484292108335),(204,1148557007965052981),(211,18790662149),(216,66498041319243261519470732),(217,31435797993682744155455493),(218,8892267488468502978696),(219,869296994543542434),(223,9187446939738988642461),(228,1013428127953821748),(231,626472924587557000301929365591),(232,68723839295510),(233,65799361919845607571264806948335730732),(234,12550823988),(235,959370085729984564),(237,102266595065909),(238,9335020892328060756020),(239,131951194325124),(240,6509740049),(241,238048428597286),(246,4685981954811802279998),(247,9187586561773468450912),(248,945894393560854487196821233711),(249,65799361937179488462671738836804452414),(250,846774597487591476),(251,170428396429350),(254,1585335794821365789),(255,12953395252),(256,117108525670452),(257,2576175538829833561149505236582446),(260,626472924366137529570195841077),(262,8782597832631763190715382524772374),(263,572024230267854908),(264,2576145827664243249198766473338924),(265,155039394127890),(266,572019281996030017),(268,844313494799597097622094692430),(269,1121528813467656361),(270,16711491636),(271,138554573168781),(288,3991987215781210376314564201951288103161774124),(291,77078245480487479987011759),(293,842263300809064500),(294,139100906020916),(296,1148557007965921332),(297,13023910279977951084612),(298,1139531665762689197),(300,114859316620756203868667949),(301,1139543211641249844),(302,139100905775156),(304,7084401006900166230069),(305,47832917049397),(314,169333179768885),(315,84628718488134521172017170),(316,77078245480485827833594018),(318,572010485164711998),(319,68725315739701),(320,140200551743650),(324,1787982383749283858),(325,114859759342613973703311405),(329,3210048756537667059734),(330,562996686692261900),(332,631425893449112169500175245474),(335,80273342496835),(337,67),(338,32039670540121858879045636),(339,5172559195142712144406017662394420),(340,887298196832829572),(341,574474001590601977824483000452),(342,950348591616016516),(343,124804368744580),(352,812186592599971418776158175302),(354,1139514621251829812),(356,116561924366468),(357,125358017388676),(358,125358554259588),(360,53332153065494),(365,9335025395928627650612),(366,12027736550504854511622),(367,31435797935126603150802949),(368,436899197472710678),(370,53171412006145085557749892663562256388),(372,14056914439506230026321),(373,235851083325462),(377,9187455935386055524416),(378,564567156693471044645457993780),(381,126458200227942),(384,15053020595190753755202),(386,923326993851793540),(388,932334193106534532),(390,986377388634980484),(391,119860593524899),(393,1026939476591665204),(394,23623114829),(395,14021110831815758454861),(398,13429734148748914237484),(401,1265580220942393389),(402,9335043396580154703924),(403,175930383802428),(405,1044961022799651021),(407,69823350874141),(410,140204712763580),(416,1148550411634647238),(417,1860056472676393039),(418,1842030525603495980),(419,69826572509271),(422,139102516387892),(423,7637744768020833730696),(424,72846304058987637320040653),(425,8117526774614707970100),(428,15791480342336852787280),(436,7895909093815544946774),(440,1148557009308205244),(448,563017030878855221),(449,864795044049289269),(454,69219305198682468769243342),(456,4237311749177297981555786200275051154778791982),(458,14757800630218742456338),(462,9335160511064878801074),(463,38387896287284599928258607),(464,609134811680946110720869097650),(469,2535568626940816239306472935686204),(471,139103723774005),(472,172882219992887137873398128228162129575989),(473,3375191),(474,5071211535724672348083226269925429),(475,4990007617582793537149608980389941),(479,53332488618006),(483,13208337187766832341039),(487,2292174748450641620131001009364996),(488,7084410015748688412725),(498,1585320401255923739),(499,210015244755054),(500,626466879183592093268825456693),(501,218257487446025),(502,544758907139085351665345282100),(503,9408924972111030304974),(521,2150173130585465956269840052797468),(522,12839492374438441811996),(523,9408947487359112798260),(525,1966243),(526,7584096343),(527,1139534415615606868),(535,616566985794377865345715175477),(542,6510313489),(543,40047699459092883851810911001029214364),(560,117112150016204),(562,1085494519158644788),(565,12545173125540526235653),(568,14227914836),(570,1139537164662710374),(574,2341937569817591202135650259245628383423595000802405007413),(576,15436906723),(581,1121517267924459716),(582,9335174023513430991036),(590,69825901289537),(591,13208364209916567371863),(593,468430991934406694),(594,1477237857751433221),(595,4686035998005518549021),(596,15385147566805177827381),(597,38387564205356125113458726),(599,3936503495289997208321719635072996764312502290),(600,1071984270166769830),(602,1823994134512320516),(603,572019282465792062),(611,15089999660526313381934),(612,62128917282903),(613,563003285305827357),(615,235851418869828),(621,102762605840908451133841414),(624,1603340298196131925),(626,69823350931509),(627,1878051627853119541),(628,2293767),(629,572017630178148374),(632,107598567378292548068548676),(633,66801047699485813583093813),(636,71334925355913894225748021),(637,15680200893645992788004),(638,4462608014786254092587878518456456),(639,1148535566549745750),(640,37480722248663321169739820),(650,14362878038),(651,1135039063399170220),(652,66801047699544089108652085),(656,1878069770600226845),(662,15638257893),(663,311994441502579288907440308268),(665,562979092895604744),(667,1860056472475066390),(671,64382863906313925882445969),(672,77078356160951372085706926),(674,4685864843628096487446),(676,114852565098909483380736049),(678,38387564236878023768809494),(679,1878069771674361941),(728,138555176222816),(730,71335183677961896652873934),(737,9408924972108614082722),(747,25636626491),(751,1751936540138848260),(753,1013427577728630870),(754,1787965337157812228),(755,20671078453),(756,1751958533056086060),(757,1823994134176776196),(758,1842008532686258180),(759,76471494534826902380118024),(760,1878069770264739893),(762,563003285440045109),(763,3547445),(767,3318029),(771,3449113),(773,3514649),(774,3547417),(780,3547421),(781,4169401060404111065148),(782,3252517),(784,869299744127860893),(789,1769972931565568044),(790,8620969961438410949266135018946574),(791,1783483730447679532),(793,1819512527466643500),(795,14499618272979467206722),(797,33853833920188962826453008),(800,11252991316006586122306),(802,4612194978517769166877),(806,140204377301196),(812,3547447),(814,1148550411634647206),(816,80273342496875),(822,3547457),(825,3318085),(829,3318109),(833,3023177),(834,3481929),(835,3514697),(836,115465624213973144286584902),(837,14942340130748496445506),(838,1878068121400131634),(839,14610298737421724516418),(840,1026900988382969956),(841,954843394345042004),(842,864771401797632064),(843,1134987379439861884),(844,1143994578694602878),(845,16644751572),(847,102762605831901251879157766),(848,13134644792563942072388),(852,436899747228958790),(856,3514711),(858,8560329705974398263431),(859,1531292599292960850),(860,963850593599782998),(862,1035908187637710950),(867,1080981019094589574),(868,1008886589873487968),(870,13208440776058034995287),(874,3481957),(877,3383655),(879,3449191),(880,3481959),(889,657604719426961424),(890,571992890965196853),(894,3481969),(895,1139543211574493397),(898,1860053722890649650),(899,136354073264332),(900,15680241429891399680048),(901,572025877991768086),(902,84936373871278095961071669),(903,9335137996364336988305),(904,140204712886445),(906,32988906012694),(907,9335178533160573698252),(913,9335174029560744943764),(919,93095700528240579821609010),(924,69827377684542),(933,1788117074393088004),(935,3837386691425694507076),(949,563003285440004149),(953,9335174030110769184956),(956,1144039658134085701),(958,42041399448665933051253385621437653045),(962,76473413554725100480798880),(963,77078356084376432981581986),(964,5132068672287809267906468764098770),(966,1139543210634780829),(969,1139529467276435661),(971,1052357243690982083009507115055),(974,128462463042712374295805999),(981,218271849136151),(986,986407079945412756),(994,180875837481028),(995,1032518465439133596885661024309),(998,138555177050236),(999,37783101282034714921148469),(1001,50583239688214),(1008,169337474687026),(1014,50583239688200),(1016,436895897662758920),(1019,572013781887369263),(1020,1878047778421571637),(1022,218257487486980),(1023,3547287),(1024,123314603042287727034376258),(1028,136349240836228),(1031,1396185707835703318),(1032,572010485097603134),(1038,2293779),(1047,1720444884832018511),(1055,1878056575655444533),(1068,285879952189649323800356369704677015495351146732011564),(1076,1657456611449176161),(1078,188023401308247),(1080,277331515939669825596911108140),(1088,1616862092596879382),(1089,2892057),(1090,210015244755006),(1091,69824827531329),(1093,3416421),(1095,227054990180374),(1096,5839044630),(1097,47833453608968),(1098,20670021685),(1099,3383639),(1100,3383607),(1101,2547993),(1102,4161183766),(1103,3416445),(1106,563017030879158364),(1107,30225580658762184805892100),(1108,2293847),(1113,194072325636118),(1114,188574767497238),(1117,170428463489046),(1118,140204713017564),(1119,186923151450197),(1120,3383679),(1123,959356339216719933),(1124,314474553079800153585719410768),(1128,8744711522236567945300),(1129,139104798736604),(1130,106115691282594),(1131,193520556802127),(1132,140204712886460),(1134,136350247157824),(1135,2531613),(1136,27807507699143586621923340),(1139,3137889),(1140,25703489616),(1141,463926292795531286),(1142,3449141),(1145,1139536064345866327),(1148,3416405),(1149,53332488659026),(1150,128105990357056),(1151,9335137996365948010692),(1154,1616862092798517310),(1155,3514721),(1158,3449173),(1159,27808430166961558508511244),(1163,1720444885033402430),(1169,69824827367472),(1170,572017630178164784),(1171,136905774579798),(1172,3137905),(1173,9335174030110769250472),(1174,279808000370424893023302664236),(1175,262470492037476332793191841836),(1177,1720444884228038718),(1178,1139529467276009619),(1179,3416373),(1180,1139543210634739869),(1182,2793781),(1185,436899747094724676),(1186,3514709),(1188,210015244476478),(1189,117661972529180),(1190,1148557008301629628),(1191,170982581657665),(1198,1391681012522254396),(1199,176475643224114),(1201,4612235510912603635741),(1202,102770058298488782059905053),(1203,3137879),(1204,9335043411976606220476),(1205,3449161),(1206,468427692929744904),(1208,13023838211936069525533),(1209,562996687229132808),(1210,20804255763),(1211,136904499298368),(1212,76171182117838041390874820),(1214,563017030140919868),(1215,4612235510914415722556),(1217,116559507660869),(1218,175930383802416),(1220,13577312605488040910865),(1221,170428463489062),(1222,1139514621251829917),(1225,1396185707835727910),(1227,1531277205324840989),(1228,9187586561774072807636),(1229,1711437685778513980),(1230,23623245921),(1231,4612172460519632535612),(1232,194068164886588),(1233,436899745752399932),(1234,1026926273861558336),(1238,869291495843684413),(1239,292768064666509362),(1241,193521630584924),(1243,508963937061093393),(1246,136904768676053),(1247,4612235516959917588540),(1248,391858250913726486),(1250,3547144),(1251,193521630584849),(1252,186923755470933),(1253,9335174015816043831444),(1254,12987985065750416695304),(1257,9076816018191838306482),(1261,6510215185),(1265,12101573076292473503812),(1266,4612235516961729716306),(1270,1711436584052219964),(1271,4169459615997977436240),(1274,53174799185892145231849694438059335686),(1279,436895898468384797),(1280,508960090381525060),(1282,1139543212379906212),(1285,1932101420115869764),(1287,2695176),(1288,227057674493974),(1289,508942496181698577),(1290,193520556793941),(1293,53332488617992),(1295,2576170584952838601561957374214188),(1297,138555176222784),(1298,47834259308566),(1300,8301994215351803682964),(1301,50583239802902),(1303,136903559659584),(1304,62126769537041),(1305,2629719),(1306,35738289045526),(1307,12988039205702968508501),(1308,1148557009711120574),(1309,27649777761),(1310,1824111785142272006),(1313,8560320698775009263749),(1314,139652339056725),(1316,572025878327337020),(1317,8117436690524915531916),(1318,8117526762517664342163),(1319,508963389251969046),(1320,594278926303732231058777817224),(1321,14020088513050473963612),(1322,14020088513050473570349),(1325,127558718431395),(1327,1441220604597764125),(1329,3137893),(1331,1085498367650930864),(1333,124825649627337670324174870),(1334,12101573076290661130248),(1336,1720444884832100455),(1339,1013428677374484637),(1343,869298643609600157),(1345,193522435891277),(1347,314470321470415540720478142508),(1348,1148557009375502524),(1351,4685981958110806671377),(1354,8855473099851636269140),(1355,1080981565830127687),(1357,314474553079800153584981114928),(1358,9187491975735597891741),(1359,1477242807164370961),(1360,8301958157414907936913),(1362,1148555360443285615),(1363,1540298698364862486),(1366,1860034479557951510),(1367,139104060145787),(1368,63478101351928034480901814417279811663),(1370,9335137989766461898914),(1371,871547570499917299768749309996),(1372,58488567378209362966962027421277470764),(1374,76472860098354192147685460),(1375,1130533264211607716),(1376,9335115476717939490980),(1377,1135032458745126981),(1379,307041168527758110209454997532),(1380,193520556793885),(1381,8449622214436684669076),(1387,16644759756),(1388,13208440776058035019846),(1390,1720545490481061935),(1392,1117016417478811854),(1393,1148524020469465245),(1394,2547799),(1396,14020097521898996146236),(1397,119697677108564913964982318),(1399,136353871487108),(1402,307042983687519092713074475052),(1403,307042983687519092713074475057),(1404,170427591024662),(1406,118210385920064),(1407,138552894537852),(1408,9408924972660920287408),(1409,13134568226422474448964),(1410,14611406631727425667101),(1413,14094897809210108289103),(1415,1441221708136063035),(1417,108312969494662),(1418,1477237858892283921),(1419,1031444175865422021),(1422,5152328798668263857952305454391436),(1423,2271899778577775274351287710793772),(1425,981902380337037398),(1426,1116978477883990077),(1427,6510215176),(1428,277318517883936931955645480969),(1429,35738289143830),(1430,76473265944715673285705885),(1431,468418346275225608),(1433,176480140083262),(1434,1085473625820594321),(1437,76473819383094722090934476),(1438,139103590449315),(1439,1139532216055480416),(1442,27490341011464),(1443,572010484694761501),(1444,118211728097364),(1445,1121517267924459668),(1446,572017632325795902),(1447,1148557009375502556),(1449,118211191767104),(1454,292768064666484758),(1457,76473819441644812828483746),(1460,1148557009375371469),(1461,7674638264415596716172),(1463,1148557009711145135),(1464,6493974569610130817159),(1465,140204444549336),(1466,38387564200843730399445000),(1467,23623114831),(1469,13134644787616005505101),(1470,130307430326404),(1471,62129319977047),(1474,1396172513696170031),(1475,51509735027119074660946957828498800644),(1476,108210962388052657274740804),(1478,1531279404817883141),(1479,6912622599),(1482,14020088513050138124341),(1483,23623114769),(1485,1139548160853319900),(1486,3407894),(1488,712789),(1489,1002765588071216758497387053122),(1490,15436669062),(1493,1612350795918622799),(1494,34156213156237184021954608),(1495,4612122918174616682518),(1497,9335178527112722612397),(1501,9076770979996407218326),(1502,188023401275414),(1504,1720444884227874895),(1505,307042983687519092713074475045),(1509,14130714927699797540944),(1510,990910679573217349),(1511,4685981958660562739208),(1513,1139540463198052540),(1515,1139535514053419196),(1517,563003285842878486),(1518,563012082338471996),(1520,5838905380),(1522,35737684910102),(1523,990910679573217413),(1525,3547223),(1526,1531277205324726301),(1528,125358688600164),(1529,218271849136146),(1530,18858082357),(1531,193520556744781),(1533,1139540462392582301),(1534,1139548158973976733),(1536,9335178530960543547549),(1539,31435797993673398306619428),(1540,9076770979996205965462),(1545,1914087020935282696),(1546,572019281995890755),(1547,14130701413602044952646),(1550,238048629997616),(1552,10330654112321108541506),(1554,72845344589573134576918664),(1556,169333179818037),(1557,136904768684247),(1559,136904768757975),(1560,9335137996365948010660),(1562,27449819202),(1565,1387177408264028189),(1567,123314344747336099095494722),(1569,1860056471938195460),(1571,14020097521898996146268),(1572,1396185709312221237),(1574,1135039063399170237),(1577,1387164214124494853),(1578,76473265962750964663812252),(1579,1121528813736173783),(1580,71939646596776409890603142),(1582,314468809833471633322033012780),(1583,1121531562716569813),(1585,500916249433740747871159991840370332123180),(1588,9335178522162974015650),(1591,188023401275411),(1593,13134550210374361849892),(1596,572019279445532717),(1597,572024229797994543),(1598,8302025743299115630788),(1600,1013430876934627488),(1602,13209264929842041069615),(1604,5172611206156221633643797888123037),(1605,22951944211),(1606,3800421128089433776150),(1610,13577312602188096593959),(1612,4686022496006085288016),(1614,1022438075987951764),(1615,69823350874134),(1616,30830043577577798159613956),(1617,2515281262251981731506388558430236),(1618,136355548766289),(1621,136905774579814),(1623,32039855016569794759639046),(1624,841831266974903526348243910660),(1625,9335137996365947863216),(1626,1441221707330756625),(1629,170430141284405),(1631,9076870068535266394247),(1632,14093884498193834369086),(1633,1711436585125765173),(1634,186930197921877),(1636,309519165997544756919495245870),(1638,572019281996030039),(1639,69826371051585),(1640,12101573075742046683204),(1643,1062977070778040357),(1644,126045163959114853190877234),(1645,1720444885033427047),(1650,12544263402266236141574),(1652,5838979125),(1653,238052656554037),(1655,15089914069593136472110),(1656,3457034751262653465548171999537449819902935058),(1657,4686036006804967137333),(1658,84931097580054907558871062),(1659,69827377684545),(1660,13577312605488242360365),(1661,841832173853807739499683299332),(1662,32040297616812779986280454),(1663,14905541226988472623148),(1666,58488547110658666822460959487943000108),(1669,1720444884832075841),(1670,111225344855152482161532945),(1672,1080990367291875392),(1673,1819512527936544812),(1675,1035947774888738918),(1677,59243416400319521383055493),(1678,14020088505352482988085),(1680,14905446628856040955950),(1682,9335137996365947764900),(1683,13134550211474074664996),(1686,1085469776657326242),(1687,9335047910077265846336),(1688,13208945174268498190406),(1692,29061488706),(1693,11363649248705133297709),(1695,9371648620262064889941),(1699,945897415875457571913424764975),(1700,1387269220639088644),(1701,9335137985918171103389),(1705,16644177929),(1706,74357830281905344559308966),(1707,1117016417277452433),(1708,16644841676),(1710,9335083946569658286237),(1712,3023169),(1714,227054990278726),(1715,68725987008597),(1717,34156213156237182209867824),(1719,14093884496541143916583),(1721,16644841598),(1723,17114792140),(1727,57179973926920),(1728,140204377383116),(1730,9335137989765186732189),(1732,16644571189),(1733,16643530805),(1736,47832782774294),(1738,1535763210618421277),(1739,1950115267862741039),(1740,1139548160047816861),(1741,172884213875458018691234231915361341915180),(1742,51510140682745135012031167555195731990),(1747,1117024113858846924),(1749,47833118318621),(1751,1031444175731146949),(1752,1148557009710866622),(1753,7121289985950399873184),(1756,136355549839465),(1757,140203169251430),(1758,139102986657980),(1762,8892393620598513016977),(1765,71335183677954199131553924),(1767,15238055566999756136470),(1771,122113314206249757130080309),(1772,9335083949318437355677),(1775,2293777),(1776,1139540463332327612),(1778,15089945617330784911409),(1782,169329153237045),(1788,136903425425472),(1789,66498779238544706290983045),(1790,932341890627543176),(1791,1139547059999383758),(1793,62129386864657),(1795,1860114204956024919),(1796,1139532216055480348),(1797,123709286236244),(1799,193520556679197),(1800,8194856082979735404887902930714630),(1801,14905446628856040898589),(1802,14905446626656480772125),(1804,170982581944382),(1805,1441321209911746605),(1809,188022595969046),(1811,4026966038),(1812,5838962741),(1813,68916889258320926755881092),(1814,1148553159608279203),(1815,14906410425567597305916),(1817,2924897),(1819,76473450452714098546819241),(1821,712774),(1822,843863),(1824,122112871452837652644347933),(1831,14906410425567597305885),(1832,8681151116851648422435048407965725),(1835,2150098845719558013830938960642052),(1836,123706333732873),(1838,27716804695),(1841,8855473088856519794752),(1843,468422195371622408),(1844,76473745614134475298111701),(1846,1139543211641413805),(1848,13134568226422474448981),(1850,981902380739707084),(1851,194069977014277),(1852,68725315641373),(1853,3448854),(1856,1010196854899879905402200621122),(1857,102769025321356900939972684),(1861,37783470270965980770877486),(1862,56630687481864),(1867,572025876515299357),(1868,77078356174462170967818414),(1872,186923151433747),(1874,32038895664264827462058000),(1876,210015244632123),(1878,4612172442925433061398),(1883,121503618965526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2802007c0b1001d 0x260c26c81ef0806 0x1e7c04787a50f5a 0x163c02d874d0162) (w 0x6f6003800f0f42 0x14c3fe85fd02d5 0x25cc3e9829500aa 0x1e6c3d880430756)) (q (w 0x1e9c02d874d0f3e 0x2c44c1806b000e 0x10e09b808f0f4a 0x10c09780ed0271) (w 0x1e9405889830f3e 0x3c3d083d9011e 0x2bdc1484043837a 0x1a143358e711712))) (q (q (w 0x1824305888b0db6 0x2ec11186050c06 0x1e6c72c847b0bde 0x260c2a3806b0f32) (w 0xfec09b808f0f4a 0x103c3d8812f081a 0x1d34058879f0086 0x1e841ec81bd00b6)) (q (w 0x3e00387a7001e 0x31cc0b38ac915e9 0xd9436a86c11ce2 0x27244a186a311f2) (w 0x65420185b90e9e 0x260c09b800f0f46 0x1d34058879f0f36 0x1c3d3847b00b6)))) (q (q (q (w 0x6f42a3808f0f4a 0x10e0d5800f8f5e 0x16e21580ef1901 0x16c1ed83031ab1) (w 0x1ae5de883280b7 0x1a6c047c205001d 0x16e223805b0163 0x345a097c9b70e8d)) (q (w 0x2ea09bc707000e 0x2da46c041399aa6 0x794447864282cf 0x237446a829d0446) (w 0x8143c7885d05aa 0x72c1428463015a 0x107c736800f038a 0x14541d7805b1742))) (q (q (w 0x656220870682d7 0x5aa0d5cbf51bbd 0x86c007416b8896 0x7be270884a837b) (w 0x23cc0db88dd1b65 0x16bc4b483db1066 0x2f4c2e580df0a1a 0x5ac20d828508c6)) (q (w 0x21720dbc42b04aa 0x8864398207868e 0xfa43c24243875e 0xa6c12183db04ab) (w 0x6dc183816b00b6 0xf6c14d82548487 0x9541218d7284ab 0x16c0b58307036e))))) (q (q (q (q (w 0xd1c43d41b78a2a 0x21744398d810487 0x5ac0db8515075e 0x3bc3c241b7811e) (w 0x6dc1ea844107d2 0x2c202dc16b00b6 0x3a02dc05b0896 0x16e02d80b183fe)) (q (w 0xeca077c50d0089 0x382a0b5c0ad155a 0x2e8416a816b04da 0x6de228883682d7) (w 0x2be472b41ff84da 0x202451a8b2b0062 0x8c15881d706a6 0x15bc2438485020e))) (q (q (w 0x15fc151897503f2 0xd343b288670b96 0x7e65f586d88047 0x36e442e825b16c5) (w 0x2b940fc8023097a 0x1f94428887b04da 0x20cc2e580ad0f1e 0x10ac5e9894d09da)) (q (w 0x87434d821d00b6 0x9b410e8d728047 0x8c1118a33051a 0x8c10e87e48047) (w 0x874419402380b6 0x38f43ee40238046 0x1f943eb800703f3 0x11d46d5875e84ab)))) (q (q (q (w 0x53a12dc0071c7a 0x35cc1368c490cb2 0x1ac41e6429790e6 0x59c43d8c490cae) (w 0x2b425e82d5052e 0x96c42883af10ba 0x20c401b81b682cf 0x20ac73484d7006f)) (q (w 0x20a4419800707b6 0x954011842b02ce 0xdc17d416780b6 0xbec0b5869b000e) (w 0x178a01bc69b000e 0x1cfc696870f089e 0x25d45c38ddf0416 0x1f1c3288605170a))) (q (q (w 0x6cc3bf882d0546 0xadc0c4810908f6 0x1d6212dc4bd0396 0xfc421983ad1b2a) (w 0x204c15b81ff04b6 0xbec01b84d702d6 0x59c5f8869b000e 0x8c0e5805b04aa)) (q (w 0x172c06f8b3a8047 0x3a01bc42b12d2 0xe0c2e540df8046 0x1a8a0b3c5ab0a82) (w 0x272415b84bd09f6 0x12e435a800e82d7 0x23046b7898a83ff 0x9cc12dc89904ab)))))) (q (q (q (q (q (w 0x16402b8808852f 0x67403e829b801e 0x30e04d80c280fb 0x3a173c111001d) (w 0x12f473842f789a6 0xcf652288248617 0x17221a9c5711455 0x140c26884930afa)) (q (w 0xd5e26880de86ab 0x182c6ef8dc50e7d 0x87427c88950c96 0x1f5c00780230a06) (w 0x2c12011c05b06ae 0x2ec05a80530ffa 0x3a1abc60b120e 0x41471b4383843a))) (q (q (w 0xc9c41b41059736 0xe9649b866508be 0x2c8c0e584f303ca 0x3c10e8423086a) (w 0x16645cd8e688753 0x3c1d484d70aea 0x14e41a585628757 0x6bc1da834b88c2)) (q (w 0x135c003848102a6 0xeac5be8509043a 0xece1d485c7001e 0x16241d283990741) (w 0x1dfc0ac821703ca 0x1c24083ab0396 0x14242e5800f043a 0x85e1d485c70a16)))) (q (q (q (w 0x240ed834b0b11 0x85c0a981af0766 0x1c24085c70a12 0xea410e84d70756) (w 0x25241ca4009801e 0x198c00288c10e0a 0x9b45ae828d014a 0x242cf85ab106e)) (q (w 0x1fbc414847b02ae 0x1c4158b8f0746 0x26007821d0396 0x5f431787fd1139) (w 0x1d6441b8d8504da 0x8c4112822f11b2 0x20a400481570446 0xea410e81cb020a))) (q (q (w 0x3c3bf87ef105a 0x172c2ba89988013 0x2400784d70046 0x23043ce8cf0820b) (w 0x1a7435186590bee 0x1a7c0edc1cb0d4e 0x9b444e80a9014a 0x2c8c19d845f106e)) (q (w 0x8bc3ac843b084e 0x1fbc4168231044a 0x2440980071056 0x874111810507e2) (w 0x1dcc4144217801e 0x85e0048223042e 0x2dca1a5c26d04f9 0xfc41a5883707ba))))) (q (q (q (q (w 0x8c413800f09ae 0x13fa1cac0091026 0x22f444a8509074a 0x100c1a58837043a) (w 0x209c0048813001e 0x261ca82170046 0x361441b892716dd 0xe5400487590efe)) (q (w 0x243ac825d09ca 0x28bc10b8395020a 0x8e06088fa8013 0xdc40228d9904c1) (w 0x36c422b814b02a6 0x162c2d580071d32 0x98409889ee8183 0x209c1b58a2f050a))) (q (q (w 0x20c441584bf08a2 0x177428d81530296 0xdc40038e990b56 0x4162c58db10012) (w 0x133c325413184ca 0x13e424c88950562 0x135428781111026 0xa0400780df0856)) (q (w 0x1dfc1418c6907e2 0x12ba088c5ab020a 0x19644098975170a 0x186c36582250a32) (w 0xfc408888271366 0xa04634815b0396 0x20b414281050506 0x1c415877f0fde)))) (q (q (q (w 0x4c42d580091062 0x416007821d145e 0x20aa088cbcb0ba9 0x244188007042a) (w 0x4c65178105106e 0x4c4413805b0081 0x244188105106e 0x261c180071056)) (q (w 0x3a020c36f1a19 0x13540074105899a 0x4ae095800e8263 0x3a089c113001d) (w 0x1e242e341298252 0x56e29086c082a7 0xfbc2e183490ac5 0x85e26283410a62))) (q (q (w 0x33020b9c45b02e5 0x23046618a550482 0x1be437b889f0db6 0x23242a8840507ea) (w 0xdac2d084ef08f6 0x22ea120c4bf0a3a 0x12fc42e43499c32 0x114c22c80448697)) (q (w 0xe5655f85cc86e3 0x3a1d0c4d311fd 0x81440443a58282 0x77a1d5c00f0753) (w 0x1e3c166800f01f2 0x3a07cc2a90d72 0xece61582cd89ae 0x5040e380550de5))))))) (q (q (q (q (q (q (w 0x135c0808b13009a 0xaa43c7800f03be 0x3e40568e8c8203 0xaa43c780070d7a) (w 0x117c6d740f98202 0x13b40bb879508ae 0x8143ba88c70926 0x134461886970552)) (q (w 0x77c1578b1301f2 0x134452d82c9001e 0x202407c82a903be 0x40667d830a81f3) (w 0x76c0e983ff1391 0x227411280a50ffa 0x55c13684e51022 0x72c0c481090eea))) (q (q (w 0x9820a0c4bd056e 0x142419a85c70876 0x1e542d58459061e 0x87436486930282) (w 0x86c35e89bd073a 0x1e3c003858f09ae 0xa7c157866103be 0x1a440aa8103029a)) (q (w 0x3c34b80f9167a 0x38b422f830e8207 0x1a620a0c58b16d2 0x1c35e8141093a) (w 0x1ae45d0878f0ef6 0x1a5c0ef87750206 0x10fa081c00f0752 0x874479892b09a2)))) (q (q (q (w 0xc34383834d07b6 0x77c08183050612 0x162c34c41418d2e 0x2cfc10e812d039e) (w 0x77c0a083bb07e2 0xeac34a82ad01f2 0xc3418286970e0e 0xed2096c1030612)) (q (w 0x16ac2c588d9049e 0x2f9434c80191c12 0x4dc09680ad093a 0xab407c82af0e0e) (w 0x40c182830d0612 0x661d586950d2e 0x2024096c2cd1379 0x660ef80190d72))) (q (q (w 0x1f1a0a0c2b70f8d 0x2d43e9860507e2 0x1fdc690414d856e 0x17ac22e869909ca) (w 0x55c5c7814d014a 0xa7c33084bd0396 0x1a5c1868e75026e 0x1a4c0818309060a)) (q (w 0xe8421740198032 0x5360478694826f 0x1c1c09b86910032 0xc3407c82af03be) (w 0x40c18483050d2e 0x76406240198706 0x3e62258172818b 0x38a081c30306a1))))) (q (q (q (q (w 0x137c29740e386fa 0x55626e8870826f 0x2c7a08cc41b0231 0x9b42a2417389ba) (w 0x34631080d082ef 0x80a0e7c18303e1 0x8cc25441d38a4a 0x76e07584fc83b3)) (q (w 0x3a0f8c0e5054d 0x6ec00741b98372 0x70e0e1800e8377 0x3a0e2c1c5001d) (w 0x6bc00741c7838e 0x6b60d6800e835f 0x3a09ec13d001d 0x15c007405980b2))) (q (q (w 0x4fe09f800e80af 0x3a09dc13b001d 0x4540074127824e 0xe0528002801f) (w 0x125200cc0191011 0x80e17b81158226 0xadc185810b107d 0x532085c88b11f2)) (q (w 0x1b220a6c0190bea 0x77c166814d185e 0x8cc524414d9012 0x5340968692840b) (w 0x1a520a6c80903be 0x1ae400c827f0756 0x664048383029a 0x79a0a6c39b1451)))) (q (q (q (w 0x40210dc0b7003e 0x8cc713410185a6 0x93e75085ea843b 0x184405e82ef07c9) (w 0x160438033000a 0x514233836300b9 0x265c18f82a5000a 0x17ec325894517da)) (q (w 0x2ec01985df112a 0x21c4b884e70c0a 0x33c46f8894800b 0x15c44874005800a) (w 0x7c010801d11c2 0x24344768964803b 0x7400280cd0c2a 0x1627386050176))) (q (q (w 0x76139825b0c25 0x8ec48689c9114d 0x3a0c29585da8067 0x2172066cbed063e) (w 0x47c09083a5020a 0x1a9c32c898b038a 0x41c0198727019a 0x385413980bb009a)) (q (w 0xce11887e50bd6 0x192c46089450199 0xc7c0f940cf8c86 0xcc439880113fe) (w 0x9cc06781e70bda 0xce2f285eb1c2a 0x196447c872d0199 0x23c3ee40cd8ca2)))))) (q (q (q (q (q (w 0x204401940cf800e 0x3344c58121019e 0x18bc13981cb0462 0x952019c22b0476) (w 0x3a0c353869d0cb2 0x32c05e82ff05fa 0x9cc307801d0066 0x76115823b0c5e)) (q (w 0x17f402e807708cd 0xcc18c846e8067 0x23e430c86c10196 0x15a410983a70d4e) (w 0x183c11d80bb003a 0x262c2b48d6e803b 0x23e444c88c1132e 0x9cc00e86050c06))) (q (q (w 0x29405487fd0c5e 0x215a00ec23b0456 0x2e32019c867000e 0x1760e58c53127a) (w 0x2c2a00ec01d0009 0x31742b488c10d96 0xaf4301860d0476 0x2d438a889d1456)) (q (w 0x72c02e801d0fa6 0x6ec0d7815880ef 0x1cac3718688817b 0x3364af8e2e8197) (w 0x126208fc4470329 0x31f20a2c5050586 0x7142b24195872e 0x6545f088328377)))) (q (q (q (w 0x125408981070852 0xf6c16184b908fe 0x1d1c0e385648427 0x7ac325860b1bbe) (w 0x8ee1bc87e50466 0x15f42e388790376 0x141408381130b6a 0xd2c4398379028a)) (q (w 0xc1c18184b90426 0x15920ddc3db0852 0x9e2109c1c505ee 0x1b3424f887b0a36) (w 0x17dc0c542558f1e 0x15dc41982550dca 0x29b212dc4790afa 0x96a130c7471aa6))) (q (q (w 0xc0c2da849905ce 0x65442e81bb060e 0x84c43984290586 0x9e61ed8337065a) (w 0x1943b28d530a65 0x171c43c825b00ce 0xb0c0ca81bb0afa 0xcb410988730852)) (q (w 0x125a033c3db066e 0xb0c42e80670276 0x19e13c83db066e 0x1d1c6a9836f1ccd) (w 0x336c6b9406580ca 0x2b0437088790e52 0x15dc23c806504aa 0x19c0838497157e))))) (q (q (q (q (w 0xcdc196821310e6 0x20cc42e82d50376 0xf6c21482c3032a 0x21cc228824280cb) (w 0x20cc1bd83390a0a 0xf6c21482c3032a 0x21b40e7839080cf 0x21ec2d08a8f179e)) (q (w 0x13b4286887908a2 0x4ee40388670622 0x73e42e80ad16e9 0x217409d84730671) (w 0x227c46086db112e 0xb5413086810cfe 0x4ee6a9874710ba 0x84e1bc85050425))) (q (q (w 0x10a419c80650161 0x4ec05840658586 0xc1c0328d57065a 0xb0c0ca88330376) (w 0xf6c10988730852 0x11440e7887a80cb 0x19c3a38d5306de 0x21cc032850d043e)) (q (w 0xb0c0ca88330426 0x1961ed885d0852 0x21e2033c1b10101 0x41c08985c70476) (w 0xbdc2da84990afa 0xb0c18383030a0a 0x4ee03283db0852 0x225c5358aa70a91)))) (q (q (q (w 0x2d43028603113e 0xb545198291015a 0x1d1c03187650472 0x217416a81bb1c06) (w 0x4ec43987e51066 0x19421482c3032a 0x90a0d8c3db10f2 0x11cc19c81b1117a)) (q (w 0x20cc42e813b10e6 0xf6c21482c3032a 0x73e72e87128363 0xb02109c2670fc9) (w 0xd7c33985510d06 0x84c4978633125a 0x297c14681a30342 0x8e440388670906))) (q (q (w 0x84e43c87e50eca 0x9dc057c51f015d 0x181c11dc6fd18de 0x198c3338669112e) (w 0xb5440388670426 0x8e40e785c507fa 0x73e43c87e50eca 0x1d4449807f1aa5)) (q (w 0x4f401780ad055a 0x5340ac8115027e 0x8041258c9d0782 0x20cc3c78b950226) (w 0xbe2d183db032a 0xe3c0178d650e25 0xf6c0ca883305aa 0x183444b823a805f)))))))) (q (q (q (q (q (q (q (w 0x1d638f87130e36 0x1a3c33a835f0581 0x14c02883eb0bda 0x88c10080dc80ff) (w 0x104c09ec5c51a3a 0x3cc03f82f906be 0x219c1d1846304c2 0x4f203fc0c7100e)) (q (w 0x2bc3a3841301e6 0x219c1d184630082 0x1fa020c0c7100e 0x1bec44b896b18de) (w 0xbc03a80410dee 0x219c24183a3039e 0x65441982d5100e 0xbe1ed88790fca))) (q (q (w 0xba020c1ad16d5 0x13b4286821f0a22 0x6ec18884730362 0xf6c09d887310ba) (w 0xbe03284290586 0x45424a810717c1 0xb0c0ca88330a5a 0xbc23f83db0852)) (q (w 0x14b466b81e8805f 0x16fc42884ed08fe 0x3f2032c5a115d2 0xe1c16587050906) (w 0xef43178333004e 0x9e111822d01ba 0x1d623f852d0925 0x290a03fcba51775)))) (q (q (q (w 0x3e296847f001e 0x2622057c8c11265 0x241456c40dd9ac2 0x4ee2c78bbb059e) (w 0x272c49a809b0031 0x11e02383b68137 0x2114111810706a9 0x72c61481e503ce)) (q (w 0x4fe1908154827b 0x245a0a6c05716e1 0x91a0cac26f0a52 0xcd42e382c50652) (w 0x2f0a0d8c5ab0a12 0x11ec1858d271712 0x4140948d548377 0x114c07788bc839f))) (q (q (w 0xed2077c7870326 0x22f42e583310492 0x7a62d582510e2e 0x62109c4590531) (w 0x360068013002e 0x3392009c05b0fa9 0x44c24c40178246 0x1134045421f85ee)) (q (w 0x299c1b9800c8117 0x110c08281c51602 0x1134006423b8a62 0x1840dc817a8487) (w 0xb9c249417b85ce 0x379418041b98a1e 0x9266778300848f 0x1120b4c15f02d1))))) (q (q (q (q (w 0x204041806300de 0xdec1ba804480df 0x15b45d5404580de 0x2065d58cc880df) (w 0x94622a85090019 0x5ea039c0730019 0xaf4278417b8a1e 0x96e662849884ab)) (q (w 0x23e444f89ed0d6d 0x114c006426f8802 0x12a0d8c4590362 0xb8c09580570166) (w 0x13e16b804e8097 0xa0c03881ad0335 0x313213bc53d0252 0x24b463142798662))) (q (q (w 0xa6628688bc8507 0x274a14fc41702b1 0x5542de41d583aa 0x6c62c981b082ab) (w 0xa9e151881d0bd5 0x77a154c0551651 0x320efc05700b2 0x18c0a642ad8846)) (q (w 0x30e061800d0032 0xabe08982f70749 0x5400580110031 0x2d2008c2130017) (w 0xcec006401593ea 0x1194094829e8427 0xa7e005865d08fe 0x44077848103d1)))) (q (q (q (w 0xe5c2c98b69086a 0x34fc41240118016 0x3094039808283d3 0xddc006407381ca) (w 0x1ce0e38c2500e6 0x20e27184df1a15 0x79a15ecde11861 0x4920a4c1e50292)) (q (w 0x148c25b4125839a 0x2ec17683c6839b 0x1c9c497860d0dbe 0x24942ec835d0e5a) (w 0x1bd41178a87169a 0xd8412342c1824a 0x1bd41d88b4d124a 0xfac6bf42c9824a))) (q (q (w 0x91c052862f05a6 0x24b46b5889d0342 0x8bc46c886f10c2 0xdac4d781250446) (w 0x344a171c0070396 0x18342fb82a71c36 0x1b2c02880530cda 0xdac173c46d164e)) (q (w 0x117443742e385c6 0xa9c6eb42e385c6 0x144029866d0c1a 0xdac2368b270d96) (w 0xffc15182e310ce 0x219c17383f107e6 0xffc1f983f105c6 0x35aa153c36b0546)))))) (q (q (q (q (q (w 0x91e123892f0a4a 0xb8e43489290105 0x7340928c79048d 0xa9c171826d0546) (w 0x2e120e6c3ff07e6 0xb02123cc351136 0xa9e13683ff07e6 0x1c42d845d10ee)) (q (w 0xa8c0e6886310e6 0x2d423587fc839b 0x18342fb88f90176 0x18bc2ab87030df2) (w 0x99c135822f050e 0x7c0c48500850f 0x33e42a880bb0042 0x2a437e860b0bd6))) (q (q (w 0x334324864b014a 0x72c14388950e2a 0x36200fc26704d6 0x1afc27685f71182) (w 0xd8423689ef0d96 0xfcc16440218a3a 0x18ea06cc26d07fe 0x2d343fb892506c6)) (q (w 0x94445e428784da 0x84c497425188b2 0x84e111822f1272 0xb2633685f71c35) (w 0x134039c0e500e5 0x20c53181ee85c7 0x1dcc2e585ad0426 0xe8c4d781250446)))) (q (q (q (w 0x7be0058d8502fa 0x88c109cdbd0425 0x36140be812509ca 0x84a173c00b04da) (w 0x36140be8223044a 0x9b40f742138016 0xb8c3a441ef8396 0x11543058ddf0176)) (q (w 0x84e10981e50c96 0x9440e581ef10de 0xd7414441ef8546 0xa26117892f0c5e) (w 0xfac30482dd1825 0x1a3c6578c350cee 0xffc1f98c3f0c6e 0xfcc1538289032e))) (q (q (w 0x4940e589af07fe 0x9b444e80a9014a 0xa2615f82de832f 0x2494396817f03c5) (w 0x78e136852b0bb2 0x201c43383c5032d 0xfcc1ff81cd03de 0x117443d42a787e2)) (q (w 0x7340f782a7057f 0x7361f883f307fe 0x377c05d82e30e8d 0x41c17b8d2483df) (w 0x1fe40f588510562 0x24ba0f5c937107e 0x19ac3658e1b16ee 0x1814305860d126e))))) (q (q (q (q (w 0x219c134845503de 0x7ac33241ef900e 0x6a460e41eb851a 0x2c9c23680550d96) (w 0x24bc315835d0c7a 0x7bc09281eb045e 0x7ae40388670a8e 0x7be1ae85271699)) (q (w 0x94443781cb0425 0x1b540dd42138546 0x1fe432486810dba 0x21720ddc2b703ca) (w 0x12f44c6816f0a6a 0x214438385091272 0x164c5a7845908aa 0x2cb20b7c00b0972))) (q (q (w 0x167c4288bb30a06 0x5f44c68c7b097a 0x55c26142698016 0x30fc34585ed0dce) (w 0x29405481e304d2 0x21ec136889d03d6 0xffc1f981cb02de 0x7342a3880710ce)) (q (w 0x33bc272416f87e2 0x201c43381ed187e 0xafc136887306d6 0x2c6ae41eb82de) (w 0x9a40be81ea84d3 0x5bc0e683f11b72 0x12f43b9884a82df 0xb9c27280330446)))) (q (q (q (w 0xcac00640338746 0x15942af857d0a72 0xa8c019821283d7 0x84e22e88768067) (w 0x84c22e84bf10c1 0x91c4974213800e 0x2a1c1438247987e 0xffc1f9886310b6)) (q (w 0x215c06c4287800e 0x8941438007097e 0x72c10984e5045e 0x7340b780330546) (w 0xce1f883f307fe 0x27320b7cb690c99 0x2e144ba8d3b0552 0x17dc3438907051e))) (q (q (w 0x1b6436b866d0cb2 0x26820e6c1cb1606 0x78c35d846d19de 0x9b4651841906ba) (w 0x8bc112863a83c7 0x241c146828f172e 0x2524396872b0cda 0x354c1b68b268427)) (q (w 0x12f40e642878e8e 0x3429c855f11a2 0xc4418d832108aa 0x206c136821303c6) (w 0xa8c1288471104a 0x36144de817d035e 0x16e41f88547059a 0x2c6c58033018e))))))) (q (q (q (q (q (q (w 0x207c10a8470839b 0x78e01981cd1692 0x16ac1b88d9902a5 0xf5c1cb8877054f) (w 0x25242948c1685bb 0xb3c13682c10426 0x2cc42783d308f6 0x163c1eb83110586)) (q (w 0x216c4318803072e 0x115458b42c1800e 0xb7416082cb0587 0x122c1eb839717ce) (w 0xb3c4b589e28583 0x2cc23683d30d86 0x122c158858f06d6 0x11b2059c3d7072e))) (q (q (w 0x2eea129c36b04a6 0x11b416786cb0ffe 0xb02165c36b04a6 0x78c1eb809b0166) (w 0x2ce1f88d8b039a 0x26f423884bf103d 0x362c0e680b30972 0xd5c33540338066)) (q (w 0x201c43380b3864e 0x1d940b7887b0462 0x17fc04380c8839b 0xb240a180b5147a) (w 0x14c336860d0c32 0x11b459386cb00a2 0x21e1b582311462 0x21cc15f880710ce)))) (q (q (q (w 0x101c4108765039a 0x32601987650806 0x88c25e87730eb9 0x11740f484e5032e) (w 0xf1420187610ebe 0x2cc4124197800e 0x1d5c40d823104a2 0x65e1f882a3032e)) (q (w 0xdc40b3851307a1 0x163c00388bd11b2 0x1d8406c876282cf 0x59c0f484030ea6) (w 0x3661f88285032e 0x1fac40f8407010d 0x7a406c87571036 0xa141f8819702ce))) (q (q (w 0x59a043c0c90066 0x28403f40d984a2 0xf5c5a58be70112 0x163c043807f872e) (w 0xfc401980c9000e 0x139416588768067 0x163c22e89bd0972 0x8cc24582b107ae)) (q (w 0x12fc165408787e2 0xac4043885f10ea 0x1c1f8848b07ae 0xdac0ae40878b1e) (w 0x100440f808999d6 0x2860198d8b010e 0x72c38a84b50199 0x35ac1e7889c8193))))) (q (q (q (q (w 0x324112892d003e 0x2b0c0ab81890212 0xdac435880b10a6 0x3260e58b8f097e) (w 0x26bc0668ba3003d 0x3360e584bf06d6 0x18bc38183eb1389 0x22740d080a50506)) (q (w 0x894496801f1ad6 0x32424180cd045e 0x12fc1b5886b1016 0xfcc43a800710be) (w 0x21c050882307fe 0x2d2200fc0331b16 0x362c00f8401025a 0xc440064087828e))) (q (q (w 0x84c651845b08aa 0xcbc13687f703de 0x21ac40583a30396 0x91a050c00710be) (w 0x13940f78125045e 0xfcc1ff81cb04da 0x202c2a380a11046 0x2bfc003885f10d6)) (q (w 0xcc6c5801f010e 0x2340818706803f 0xf5c1cb82a68067 0x163c003807e810f) (w 0x28623a883a80ff 0xb344de8c2f1029 0x33610488388193 0xe467f80470275)))) (q (q (q (w 0x211c41e88410a3a 0x21c1618209019a 0x122c1eb8b4b0d8e 0x1c050858f072e) (w 0x2a5406e8cb48073 0x11244124047903e 0x4c440b8047010f 0xf6455e859d0e7a)) (q (w 0x163c0038039102a 0x16e420a867b0192 0xe6063801f07e2 0x29da023c2c31071) (w 0x111c220800d06f2 0x326096881507b2 0x11744238025008d 0x8cc003883b1082))) (q (q (w 0x96245844b0b62 0x207c40a8cf3010d 0x16c4064802508e2 0x9600f83f10072) (w 0x1c3c11181ab0e81 0x12f438640399272 0x140c3a088391bbe 0x14e42b1855f06ee)) (q (w 0x6bc22a8039001a 0x1c0508d85059a 0x378201cc1bd0016 0x23e444a80db0446) (w 0x143439687250bee 0x2ba023c0f91266 0x9b4023408784da 0x2841f880391082)))))) (q (q (q (q (q (w 0x11e41c8131000e 0x17aa057c25f02f5 0x1cb4708865912ea 0x1fdc49981230c86) (w 0x9b425580870366 0x32625d847b0396 0x222c36f810115b1 0x48c392872711f2)) (q (w 0x9b425581b31266 0x12ec23d883d0396 0xe442080070142 0x211a01cc3f1008e) (w 0x9401c804788ba 0x16c2012c44b003e 0x7c0128047028e 0xcbc3ab40258896))) (q (q (w 0x16c406c807f104a 0x3a5c4124039850a 0xe440a87570892 0x1394423403980fe) (w 0x103c11885b101b2 0x11e14283f10eb6 0x103411881cb0375 0x216c3b1884f07f6)) (q (w 0x3243ae407f8546 0xcbc151875f0ec2 0x2e24347407f80fe 0x1c5434086dd0ffa) (w 0x72c23d81410366 0x1de41fd840d0462 0x1da4430886f10aa 0x12e409882a300fe)))) (q (q (q (w 0x1c2d8859d0766 0x11c22483d90b1e 0x33cc3b1407f87e2 0x103c3af8769037a) (w 0xe4023844900fe 0x94003801f07e2 0x11402f8018803f 0x960ef80f3069e)) (q (w 0x9404280630019 0x960ef80f31aae 0x362a01cc0570031 0xdb44ed401f803e) (w 0x1f6420087e6808b 0x1f6c25e81ba808f 0x1594111857d0656 0x2d4c28489390b8e))) (q (q (w 0x361416681af0396 0xfcc1ff84030ea2 0x1f643ea87d10fba 0x151c2dc800707e2) (w 0xf5c00f808f0016 0x11c3ea407f8766 0xf5c03f808f008f 0x7aa03fc01f0766)) (q (w 0x1812042cb9b0a06 0x32a064c0bb0216 0xb45dd82cf1416 0x12ec3ec82b106d6) (w 0x1f8c3ee82c30fb6 0x2f9c245858f000e 0x23c1eb83f1072e 0x24a016c07f003e))))) (q (q (q (q (w 0xfc40108c3f0266 0x14741ff83f30b72 0x1f7c24184bf06d6 0x1c3ee87e30fa2) (w 0x863ec84030ea2 0x14c36088f91961 0x25b423682d305b2 0x1f7c25f836b04a6)) (q (w 0x1f6c00387dd07fe 0x1f643f18021134a 0x1fc016808f0faa 0x14740884021803e) (w 0x222c35088fc805b 0x26f41588a710e4a 0x1f7402385a10916 0x7c1f887e70fc6))) (q (q (w 0x1fc010808f000e 0x9cc2fb81488043 0x72c2368b4d0d96 0x9d411e892e808f) (w 0x23c57e407f912a 0x1f62010c021003e 0x9ec14e4093811e 0x357402180cb81ce)) (q (w 0x10e00587e504ae 0xa1a066c00b1a95 0x1b1c64c885d0096 0x1f941f8836b1496) (w 0x3ec439859f003e 0x3345fe8bfb04ae 0x7c3f283f10086 0x30e6fe80c28087)))) (q (q (q (w 0x30a021c0431085 0x293422a81c303be 0x212061c0e704ae 0x7145cd82f70b5a) (w 0x58a066c00b156a 0x7cc34782730a46 0x15430680b50ffa 0x2c9c2eb86cb00a6)) (q (w 0x56202ac36b08da 0x294400c8071018a 0x70c02580c59bfa 0x2c9c0268d5301d6) (w 0xd2c007847f0372 0x1c0439580550972 0x201c43387e506ae 0x2c421887306d6))) (q (q (w 0x10c3b283f7080e 0x7c3f280cd1086 0x32540c7405587e2 0x31742928add030e) (w 0x1cac3808657125e 0x424111822b1562 0x1cac32581e703ca 0x36e41b583570e02)) (q (w 0x21cc428880710ce 0xfdc20383f10396 0x210c02a80430eca 0x24dc72040558042) (w 0x2ec19d86050d16 0x16b42848d530e0e 0x219c2e585cf166a 0x235455a817d100e))))))))) (q (q (q (q (q (q (q (q (w 0x2b5a066c00b1cda 0x13407581b506fa 0x182c6ef80bb0e8e 0x33411181e50c96) (w 0xfc40e5800b156a 0x7c1fb84070fca 0x15402187651086 0x4438b40438042)) (q (w 0x16ac0b7801181de 0x1f941f8804310f6 0x10e0058021003e 0x148c3658d39187d) (w 0x219c00f804708da 0xdac20185b9100e 0x210c021882110e6 0x32c55a40558042))) (q (q (w 0x1540e2800b04ae 0x2084201876507e2 0x843f288430086 0x7e01082bf003e) (w 0x29541f382111109 0x1b0435f889f1182 0xfd44ce80438b42 0x21cc4338807080a)) (q (w 0x84421801f10f2 0x227411e8c5c80ab 0x55c3fe80cb9c4e 0x23a441740cd8396) (w 0x1eac06540d986ba 0x1a3c03f864b0c16 0x1fe2d08c7b01b2 0x2172019c4550065)))) (q (q (q (w 0x201c433803300fe 0x32e066868e8067 0x18bc1f587fd0171 0xa5c12c85d70006) (w 0x18342fb889f1182 0x11b436586c10d7e 0x55c03f80cb06ba 0x76a03fc1cb0b42)) (q (w 0x39c6fd805f00b2 0x34406a405f8016 0x39c04a80bf149a 0x1fc42840cd8016) (w 0x208440388670066 0xfd420288791086 0xce42188790802 0x39c1be806300cd))) (q (q (w 0xcc02a40638016 0x8415f8021003e 0x1340718d52803f 0x1104223838c8043) (w 0x7e225801e8067 0x129202ac61d1a91 0x14946cd40678572 0x1b2c306813880ff)) (q (w 0x7c07580d19366 0x183400e80b481ab 0x21ca06dc6cb1cee 0x6e406240d581aa) (w 0x70c296847f001e 0x325431640c58016 0x38542928273030e 0x12c0628db903ca))))) (q (q (q (q (w 0x13402980a50bd6 0x2ec05a84e90e8e 0x1cac325860d1bbe 0x1b2c36286570e02) (w 0x20841b589b306ae 0x72c4038867003e 0x1d9415f80d510e6 0xe2c51540c59086)) (q (w 0x7602e8077003a 0x31402ec0db1365 0x201c433801f057e 0x1de421876510e6) (w 0x1dc062c64510f1 0x1d944218873003e 0x3aa46ef816280ef 0x1cac3718c850c1a))) (q (q (w 0x2eb436586570e02 0x14741b589b306ae 0x3564038867003e 0x35443d85ab0021) (w 0x21cc14288210696 0x172008c00b10ba 0x1764038867003e 0x210c4398011057e)) (q (w 0x24ba008c0770eca 0x1bf45d5892d0236 0x168c2d284f70db6 0x267c35f86c50ace) (w 0xdac4d98bdd12fe 0x7c1a5880710ce 0x21e4439823f10ba 0x1d9442180770022)))) (q (q (q (w 0x1de22d81928023 0x208415f805d10e5 0x443b2884300ee 0x210c00f8765018a) (w 0x30c068401190e6 0x210c21c8873003e 0x148c159809c80bb 0x11c4a186cb0d82)) (q (w 0x2084439836b1366 0x4406385b900ba 0x7c4338843050a 0x32940704011857e) (w 0x11e42e8873003e 0xa5c0018bf30c5d 0x1afc116823d0c1a 0xdac4d9897f0d96))) (q (q (w 0x33400c40038b42 0xa02ec05f15de 0x11c24d880710ce 0x21cc0088879003e) (w 0x173a001c2bf1086 0x2b5c6ff85090fc2 0x219c1ab864b08b6 0x463b281cb100e)) (q (w 0x21441ad82f71965 0x201c06d801d08de 0x1fc200ec01f10ce 0x2082023c2b900a6) (w 0x1d940e28011003a 0x129c15f4011857e 0x72c3b2801110f2 0x2b5a008c0031086)))))) (q (q (q (q (q (w 0x7600880030f1a 0x286a03bc95d1129 0x2763a38d5306da 0x18e21b806300b9) (w 0x30e00f809d15ae 0x176006842500b9 0x1fb4064831d1149 0x1ba42a38ad70042)) (q (w 0x8f406188210bd2 0x1dc116885d18f6 0x21ec433801f0b42 0x210c001801108ba) (w 0x552061c01d10f2 0x180c15b889f052e 0x8405d87ed0c0a 0x151c4108ad70622))) (q (q (w 0x168403b823d045a 0x21e4008845d10f6 0x76001801f003a 0x12c00e806300b9) (w 0x4400f809d08b6 0xe06188430006 0x46116823d0c5d 0x31ec5c785e512fa)) (q (w 0xb9200ec5a10396 0x2ec27480a500a6 0x19b41b583bf0592 0x12e4d986cb0c1a) (w 0x922001c0031b11 0x11bc46b817f06ca 0x264c4a4828d130a 0x2264460866b0d96)))) (q (q (q (w 0x9b4301860b0c1a 0x17613689a280a7 0x1627380051739 0x18e43d85a100ed) (w 0x21ea001c44b0005 0xae402a409d8892 0x23e414b83ad0022 0x1dc3028603126e)) (q (w 0x1f1403340558b42 0xae412740678572 0xa5c4a28633075a 0x562061c6430c96) (w 0x2c4c640c58016 0x3360058a7e8193 0x170a068c00b0589 0x2c64440d58016))) (q (q (w 0x3760058dd881b7 0xa02070c00b07d9 0x2c0f840e38016 0x3be005821681d7) (w 0x6c205ec00b0179 0x10ac019400b8016 0x11540c9807a8067 0x64a03dc3971812)) (q (w 0x2c0a07cc15308b2 0x1b5436083651a0a 0x1a8c47c89430e9e 0x272415b84bd0212) (w 0x239c46b40fb82d6 0x7bc00b4101905e 0x8a00bc26d1326 0x1fa43ee87e30a3a))))) (q (q (q (q (w 0xf1404782f30faa 0x3a0a011c3d7000e 0x230404183a71782 0x1b0435f860d11f2) (w 0x250c23782b30d96 0x85440f408386d6 0xc1eb80071032 0x196447c80168207)) (q (w 0x5e23786cb0d82 0x14c61a88110601 0xd941ae810b84da 0x200c4318111802e) (w 0x7c081808310b6 0x2e1a041c003000e 0x19642fb89751bda 0x136c0a741038396))) (q (q (w 0x48c09081030d4e 0x1fcc13684ab18f2 0x12fc1eb8815107a 0x46e1ec80071076) (w 0x72c63c879d143d 0x17dc4608ded1a16 0x1a9c34e86a30cb2 0x19c1d6836706be)) (q (w 0x20f43f9811b0572 0x1c41d851d097e 0x21041ec83d7102a 0xc1ec801f0106) (w 0xe9c0378e8280cf 0x183447c86db0566 0x1b2c36086bf1286 0x21dc41289b306d6)))) (q (q (q (w 0x19c430884710de 0xf5c003801f0046 0x30a011c00307b2 0x42033cd4909d2) (w 0x16840338c7b0c3a 0x12c3ea4067845a 0x1be40d87eb011e 0x15c430f810f03cd)) (q (w 0x1bf41d3824f02d2 0xbc42fb88f909ce 0x1b2c36086c500a2 0x286c15082b70572) (w 0x20e1b589431366 0xa011c45d0045 0x1fec025410f811e 0x1f74003885710b6))) (q (q (w 0x2f344f1404b800e 0x2eec60482cf0326 0xefc36180a312d6 0x46e1cb836b1366) (w 0x21bc3ef826d0059 0x46a016c4dd09c6 0x7c03784bf0b1e 0xc011804b0006)) (q (w 0x7c041810f003e 0x1ec0518c9e80df 0x10e4160407b8b1e 0x2ca041c0030136) (w 0x12f404187630462 0x200c001807b109e 0x44440f407b90c6 0x200c43187e300f6))))))) (q (q (q (q (q (q (w 0x43c025806f10ee 0x1be00f80030046 0x1f6a03dc1310b39 0x305410a87e70482) (w 0xb61b584bf005a 0x21f442a87cf0fd1 0x8143f1402d805a 0xb443b88750107)) (q (w 0x7c025806f00f6 0x43c01180030b1e 0x16ac1cb80f8805b 0xb622e802c8097) (w 0x1be25f84c11091 0x2b6204dc58f00f5 0x4ec16780a31102 0xe5c2c7826d076e))) (q (q (w 0x20ec3ec88470a3a 0x1c04d82091072 0x4c410440a3811e 0x210207cc58f0b3a) (w 0x12a051c0f90146 0x12e05184530302 0x11d4430832f0ebd 0x23c00387dd1076)) (q (w 0x13b455787048147 0x95418582a50446 0x1b5427488951756 0x1a8c30685f70db6) (w 0xeb414486a70d3a 0x1f7c3ed89a508f6 0x72c003806f0faa 0x1cbc0a8874281f3)))) (q (q (q (w 0x272440a410f9072 0x1d5c079877c8237 0x7944e482310e7a 0x32d4087811b0882) (w 0x21c33186430d3a 0x112c42340878396 0x28c04780f9010e 0xb400f804b0136)) (q (w 0x2102025c0030046 0x117402540878896 0x3472025c02d010e 0x1c7c5c28bab1d16) (w 0x17dc2b386510dba 0x72c61480770be2 0xba446440878466 0x1f7428e84ef188e))) (q (q (w 0x28e03787db0fd2 0x28c102808710c1 0x26c00382a3011e 0x23c041409b8b62) (w 0x20e2d8809b10ee 0x7c41d80870fb1 0x11241518003000e 0x20c2d88003011e)) (q (w 0x7c011802d0096 0x112442040878006 0xc00f8083010e 0x8e025802d0046) (w 0xb6430814710bd 0x12e43e85f51049 0x3394042833b1a5d 0x11542748945035e))))) (q (q (q (q (w 0x1d44302864b0192 0x88c00284e703ca 0xecc1eb87d50ee6 0x23c3ef87d1059a) (w 0x13b46e540058396 0x1c7409a85bd0622 0x33940c58945020e 0x13a41a2801b0186)) (q (w 0x154116823d00ce 0x1f4424187d50ed6 0x16840808c7b0fbe 0xb0c0df8b5280ab) (w 0x1f9c253875100aa 0xb342a381cb000a 0x1fa4003808f0fba 0x315c04787d9011e))) (q (q (w 0x31541bb8d2e800b 0x173c0e3870f0aca 0xc2c111873709da 0x1a1436a8895162a) (w 0x272435386a30bee 0xf5c25e87d5134a 0xb3404783b30fb6 0x140678a2308c6)) (q (w 0x32c1c9868c80ab 0xefc05a83650c0a 0x72c0ab801d0ffa 0x44080847b0546) (w 0x1fa42d08c7b00ee 0x33c00f808f0fbe 0x1402a89770006 0x160018023003e)))) (q (q (q (w 0xf1404782f30765 0x11740018023000a 0x217c1118772800b 0x1c430820509ca) (w 0x15602e8824803b 0x18143608945146d 0x15444a84e70c96 0x21f4435811080ab)) (q (w 0x8cc02ec2a31046 0x7402a82230ee6 0x149c685401d825a 0x13a41d38ce50ad2) (w 0x192c460860b128a 0x20ec41e813d0c86 0x211c40a800718ae 0x7662b812d003a))) (q (q (w 0x19e136827d1031 0x10f405d82e30e79 0x8c4029875708aa 0x5c1b2810a80a7) (w 0x19c02a81ef00a6 0x3ec425401784da 0x1c00b88571036 0x4b415185b90a8e)) (q (w 0x365c3174017803a 0x27243e987fd0d4e 0x1de4117822502ae 0x209442a80550396) (w 0xa8c00b886110de 0x5e00e812d000e 0x1c102805d0059 0x5e09680170096)))))) (q (q (q (q (q (w 0x1b6c3cb81090205 0x1a8c1448c070cb2 0x72c13686a70d3a 0x46c23d84bd056e) (w 0x20ec3f9883d102a 0xecc1ec8839108e 0x5c096801d000e 0x140118003003e)) (q (w 0x190c032400388ba 0x66c28d85370e26 0x88c066812900e2 0x39c3a381c3053a) (w 0x1c2c0218265138e 0x219c40381cb015a 0xc4198ccd10ba 0x1014204876510e6))) (q (q (w 0x21741d7887907ea 0x20cc43d8873199a 0x81c41940058006 0x317200ec003002f) (w 0x98c32184f70686 0xff42088c3b0076 0x7e11f81cb0b42 0xe02011c02f1ab1)) (q (w 0x1c2c132829d0446 0xb627780ad0b42 0xc41980ad025d 0x9640278cfc8087) (w 0x9c438986430cfe 0xf8c3858c431382 0xc6c15d839f0826 0x16843a3804306de)))) (q (q (q (w 0x20cc00f80ad0396 0x126c40388670006 0x354c5e784ef003a 0x20ca021c0031066) (w 0x21cc02d8879005a 0x36e402181c30006 0xf7c1d1802310a2 0x14421805b10f2)) (q (w 0xb6001887310f6 0x354c6e78603016d 0x1114012404b815a 0xa4296804b0386) (w 0x21e400f8765003a 0x21cc43d884300b6 0x201c43380031066 0x96403f83e6803b))) (q (q (w 0xbac38e872b0c96 0x744108ce904e2 0x16844398867100e 0x21ec421805b10f2) (w 0xc41980ad0396 0x25405f8aa0803b 0x38aa012c0250e0e 0x113c01283070732)) (q (w 0xe8c02181c300be 0x21e400f876507e2 0x20cc439884300b6 0x214440388670006) (w 0x1c7423e401f9b72 0xbac08e86f90e4a 0xadc20583f90a9e 0x36e4277801f1042))))) (q (q (q (q (w 0x2374016801d10a2 0x20cc4338807015a 0x21e42d088730006 0x1f94002884300b6) (w 0xd1c419400590f6 0x21e41d78016803b 0x5e43d80031066 0x7e38f86591891)) (q (w 0xc4198cf710f5 0x164398005002e 0x21ec43c83af040d 0x5e001883310e6) (w 0x21ec419852d1c0d 0x140318016804b 0x1d2c4b383e68053 0x9cc0d385230022))) (q (q (w 0x941a4860318ba 0x20cc4338807015a 0x217443d85a110e6 0x5c428823d0006) (w 0x1bf442c40258052 0x1c4c38d88c10686 0x9426084ef14a6 0x144198867100e)) (q (w 0xc43d85a110e6 0x5c014823d045a 0x33f401886c6804b 0xa5c0fd8023004e) (w 0x14b44bc81cb015a 0x16e4001883310ce 0x8f4116887b0b42 0x8fc3b2842d01ea)))) (q (q (q (w 0x1c4c188885d08fe 0x26cc421871f0cb2 0x13d42de871d120e 0x14439887b0b42) (w 0x2a7c7524023802e 0x36e415a8a9b1a8e 0x25ac37e802310a2 0x1c4c38c871b1182)) (q (w 0x9427a83670b7a 0x1684439800510ce 0x8f411687e510f6 0x862011c0170052) (w 0x279434e81d30686 0x8c4108389117e 0x20cc4038029045a 0x168443980050006))) (q (q (w 0x388a011c87b002e 0x20cc3898897015a 0x336400840258006 0xd2471182730d56) (w 0xe3c2d081cb015a 0x219c0128c470b82 0x5c2d08873000a 0xc419802310f6)) (q (w 0x8c001801c8047 0x266a00ec87310f6 0x5c1198005003e 0xc419801d10f6) (w 0x20cc1f88198800b 0x16c42184c90006 0x14439883310f2 0x20ca00bc0030fca)))))))) (q (q (q (q (q (w 0x367200ec0031c52 0x5d200fc0ad0396 0x24dc30586b10436 0x7c011c6510cae) (w 0x2b40e58405004b 0x72c0124027847a 0xc440454025815a 0x8f40138843004a)) (q (w 0x20cc4338807003a 0x5c00180050ba2 0x6742608552804b 0x4414e813701fa) (w 0x2254111822d0b76 0x32ec52a8265030a 0x17dc44f868d0dfa 0x1acc35586af0cb2))) (q (q (w 0x72c05689c10792 0x21cc001883310ce 0x210c3b280f50ba2 0xfd41fe85a307c6) (w 0x5c3f2802505fe 0xbc5654011800a 0x1b2c32c801e804b 0x1144002401f847a)) (q (w 0x7c4d980279086 0x142e8887310ce 0x7400188330022 0x179c14e4005802e) (w 0x9943b281c301e2 0x1a1465d8c3b04c2 0x1acc35786590bee 0xb5400b87e500d6)))) (q (q (q (w 0xc41980ad0396 0x164398005097e 0x141d7821d10f1 0x160018833015a) (w 0x2b4008ca4f10b9 0x1443980031066 0x22444194005804e 0x20cc42e82d50006)) (q (w 0x26b444a40178006 0x18143018937155a 0x846ac401d816e 0x27041c78022803f) (w 0x13a412c8cfd03f6 0x180c32186bf062e 0x126c0828dcf0e26 0x9c413985a10396))) (q (q (w 0x41406d40218e72 0x21ec07780d515c6 0x201c73c87650042 0xebc43c800510ce) (w 0x1f9400b80031066 0x13b41bf85648043 0x1401a803b1aa6 0x96467e40238396)) (q (w 0x24dc44f829704ea 0x2dc16b86050c06 0x1d9400f801d168a 0xc41988670046) (w 0x140e285a10396 0xebc43c849b020a 0x21ec00180051066 0x210c46e80050476))))) (q (q (q (q (w 0x2b43f280170042 0x369a002c0031066 0x1bfc2af85650f26 0x760568c8c802f) (w 0x7e02680731aa5 0x12010c29b00e5 0x3dc09f40059b16 0x17c40ec866b1c36)) (q (w 0x2ec302860b126e 0x132c35440238466 0x23c00240278812 0x22a40568cf48053) (w 0x398c3f4402d8a3a 0x216c54b8e3a805f 0x140048007083a 0x323404940318006))) (q (q (w 0x1d6c003883b015a 0xc0048031006b 0x56c0fe4031800a 0xc418883506d6) (w 0x10e73c885e8077 0x39e40568c8d0fcd 0x140038043011e 0x1d7a018c0310076)) (q (w 0xc3ac800716fe 0xc60188763000a 0x140018035104d 0xc51740318062) (w 0xb43f44035800a 0x37c16a807b0b16 0x1c0478d110fba 0x2e8400983db0006)))) (w 0xc423185b1006a 0x13800a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1761333),(2,2031669),(3,2040039),(4,139104932773974),(5,1148557009375387700),(6,14631420108),(7,127008962683013),(8,9150620950603150057494),(9,8855139785099759321141),(10,6491064353746599759747277153083398),(11,626472622171612146705698037936),(12,9798992004),(14,463918594737479709),(15,1117025213370048521),(16,9150670547927438606481),(17,20771459326478157504071694569795813382),(18,1031448024021835924),(19,4612122915424696803357),(20,1581109),(21,116561924366485),(23,9372026979811743948864),(24,131956428996661),(25,1139536614907371733),(26,5771886645),(27,9335079445721628975292),(28,80274080735364),(30,9076843046387410083975),(32,936844940499099788),(34,794641),(35,53332018438149),(36,1148550411634647175),(43,9731907719),(44,9731907717),(45,16980385985),(52,70126146921143557438939268),(55,126459138941033),(57,1085487367500996744),(58,129757876101284),(61,136905708314840),(62,74959304431815865608011825),(64,59485488392382837678799481556271841326),(68,563012082338373685),(70,1085494519158989007),(71,2040001),(72,118208037281844),(73,136904230830144),(75,117107988783156),(76,64685353331873199203819573),(78,136354543100030),(79,4612194983465907298369),(80,1139537160098857056),(83,8117540287063797243956),(85,712711),(87,1139536611417235601),(88,1581108),(89,38387305919393554823086109),(94,16174760113),(96,631425893781194104018746982453),(98,12483674284),(103,16710942784),(104,139100905914420),(107,8080633274370245238932),(108,572024229798355023),(110,1139536614907035805),(111,139103523578070),(112,66498890031626629841731636),(113,17114325164),(117,77077138351537698848776244),(127,572025876515299350),(134,4686036006804833181781),(137,15369281588),(138,1044961022799544372),(139,9335097462319832473652),(140,594281345004146896826260308020),(143,136354543100108),(147,11745419399),(148,15503581351),(149,15503515783),(152,16712016101),(156,18792513680),(161,122113314269304002955452469),(162,8892375604549931081892),(163,69827377504309),(166,792721505079361671),(178,188030649032774),(180,13577312602188096708653),(182,13023973341918680359004),(185,277331515718263861816842534956),(187,572004985794428950),(188,6912925718),(198,136905304703040),(200,572025878663102529),(202,14093884498193162969135),(214,11879702673),(215,16174686383),(219,123709420453974),(228,1013428127953821748),(231,1108018014988288175),(232,68723839295510),(234,9076816018191838306356),(235,959370085729984564),(238,9335020892328060756020),(239,131951194415241),(240,6509740049),(246,4685981954811802279998),(250,846774597487591476),(251,170428396429350),(252,126456722808896),(255,1040455773166035049),(256,117108525670452),(257,1085493419445878836),(262,8782597832631763190715382524772374),(263,572024230267854908),(271,1085497267937902644),(272,1117024664419295319),(289,140202833821900),(293,842263300809064500),(294,139100906020916),(301,102767402575407289396330581),(302,139100905775156),(308,1139536614571491485),(311,1878069770600489020),(315,140203236122769),(316,1135039063399112893),(319,68725315739701),(325,114859759342613973703311405),(329,3210048756537667059734),(330,562996686692261900),(332,1148557008570122445),(335,77078097884011394145861684),(337,67),(340,33852358140129020014116873),(341,574474001590601977824483000452),(342,1139532216055480524),(343,8892362064610836152372),(350,626470506366942364320038092964),(351,16644759678),(353,125908511531205),(358,16712081641),(360,53332153065494),(365,9335025395928627650612),(368,436899197472710678),(378,564567156693471044645457993780),(379,16175145189),(381,126458200227942),(393,1026939476591665204),(394,23623114829),(401,1265580220942393389),(402,9335043396580154703924),(414,139652339761278),(416,1148550411634647238),(419,69826572509271),(421,136354877808745),(422,139102516387892),(425,50583239548950),(427,1932102520768315421),(428,15791480342336852787280),(436,7895909093815544946774),(449,2039860),(458,76473265985273360310304932),(463,38387896287284599928258607),(466,1044931881714614408),(479,53332488618006),(501,218257487446025),(542,6510313489),(562,1085494519158644788),(568,14227914836),(582,9335174023513430991036),(590,69825901289537),(593,468430991934406694),(600,1071984270166769830),(611,15089999660526313381934),(628,2293767),(629,572017630178148374),(651,1135039063399170220),(662,15638257893),(671,64382863906313925882445969),(678,38387564236878023768809494),(728,138555176222816),(747,25636626491),(757,1823994134176776196),(763,3547445),(771,3449113),(773,3514649),(774,3547417),(791,1783483730447679532),(800,11252991316006586122306),(806,140204377301196),(812,3547447),(822,3547457),(837,14942340130748496445506),(845,16644751572),(867,1080981019094589574),(877,3383655),(880,3481959),(894,3481969),(900,15680241429891399680048),(904,140204712886445),(913,9335174029560744943764),(962,76473413554725100480798880),(986,986407079945412756),(998,138555177050236),(1022,218257487486980),(1028,136349240836228),(1031,1396185707835703318),(1089,2892057),(1090,210015244755006),(1091,69824827531329),(1095,227054990180374),(1098,20670021685),(1099,3383639),(1103,3416445),(1108,2293847),(1113,194072325636118),(1114,188574767497238),(1118,140204713017564),(1120,3383679),(1129,139104798736604),(1132,140204712886460),(1139,3137889),(1141,463926292795531286),(1148,3416405),(1155,3514721),(1169,69824827367472),(1171,136905774579798),(1175,262470492037476332793191841836),(1178,1139529467276009619),(1179,3416373),(1188,210015244476478),(1189,117661972529180),(1191,170982581657665),(1201,4612235510912603635741),(1205,3449161),(1210,20804255763),(1218,175930383802416),(1239,292768064666509362),(1241,193521630584924),(1247,4612235516959917588540),(1271,4169459615997977436240),(1282,1139543212379906212),(1287,2695176),(1288,227057674493974),(1289,508942496181698577),(1290,193520556793941),(1293,53332488617992),(1298,47834259308566),(1306,35738289045526),(1308,1148557009711120574),(1309,27649777761),(1310,1824111785142272006),(1319,508963389251969046),(1320,594278926303732231058777817224),(1327,1441220604597764125),(1345,193522435891277),(1348,1148557009375502524),(1358,9187491975735597891741),(1362,1148555360443285615),(1366,1860034479557951510),(1371,871547570499917299768749309996),(1372,58488567378209362966962027421277470764),(1379,307041168527758110209454997532),(1380,193520556793885),(1390,1720545490481061935),(1392,1117016417478811854),(1397,119697677108564913964982318),(1415,1441221708136063035),(1418,1477237858892283921),(1422,5152328798668263857952305454391436),(1426,1116978477883990077),(1431,468418346275225608),(1433,176480140083262),(1443,572010484694761501),(1460,1148557009375371469),(1465,140204444549336),(1467,23623114831),(1469,13134644787616005505101),(1471,62129319977047),(1479,6912622599),(1483,23623114769),(1485,1139548160853319900),(1486,3407894),(1488,712789),(1495,4612122918174616682518),(1502,188023401275414),(1515,1139535514053419196),(1517,563003285842878486),(1531,193520556744781),(1536,9335178530960543547549),(1552,10330654112321108541506),(1556,169333179818037),(1560,9335137996365948010660),(1572,1396185709312221237),(1580,71939646596776409890603142),(1583,1121531562716569813),(1600,1013430876934627488),(1605,22951944211),(1612,4686022496006085288016),(1616,30830043577577798159613956),(1621,136905774579814),(1631,9076870068535266394247),(1639,69826371051585),(1640,12101573075742046683204),(1657,4686036006804967137333),(1659,69827377684545),(1672,1080990367291875392),(1673,1819512527936544812),(1677,59243416400319521383055493),(1688,13208945174268498190406),(1705,16644177929),(1715,68725987008597),(1721,16644841598),(1723,17114792140),(1728,140204377383116),(1736,47832782774294),(1740,1139548160047816861),(1751,1031444175731146949),(1756,136355549839465),(1757,140203169251430),(1775,2293777),(1788,136903425425472),(1795,1860114204956024919),(1799,193520556679197),(1801,14905446628856040898589),(1809,188022595969046),(1811,4026966038),(1812,5838962741),(1815,14906410425567597305916),(1817,2924897),(1831,14906410425567597305885),(1832,8681151116851648422435048407965725),(1851,194069977014277),(1853,3448854),(1856,1010196854899879905402200621122),(1878,4612172442925433061398),(1883,121503618965526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x16c4009805b0fc5 0x4e0188463000a 0x225c0568bbd0fb9 0x23c11f88950c86) (w 0xd40028013000e 0xb667981b68027 0xc004882b0b62 0x38a42318005000e)) (q (w 0xee00982310062 0xec42d801d1061 0x4c00280070006 0x4c45b987688027) (w 0x1d7c3ac80df068e 0x1d8c4a583db000e 0x1400184630b62 0x1da200ec0130062))) (q (q (w 0x1c3af8cf308a2 0x7400280290ea2 0x4e00987630062 0xba004c0091069) (w 0x760048007011e 0x1bdc2a880e31549 0xb541b5858b111e 0x1c4427680ad0b56)) (q (w 0x1f9c6888439117a 0x33c00e808f0fb2 0x140048013000e 0x245d08df90006) (w 0x140c68003000a 0x50c6458a3c803b 0x1afc336860d112e 0xdac055846d0d96)))) (q (q (q (w 0x27bc060806e805f 0xa341328a390a36 0x13b423686cb0cda 0x218446c88bd0446) (w 0xa141b5802f1956 0x10e400388570ff6 0xbe003883b10be 0x6b41d24031868e)) (q (w 0xba01dc13104d2 0xc004801d16fe 0x12e00280438026 0x1b8451c8d311071) (w 0xf3435780e30182 0x12fc2c58711015a 0xc4025884705aa 0x7401782850872))) (q (q (w 0xc00280090026 0xbc02185b0805f 0x293c17d402f800a 0xc0028009000e) (w 0x2e840178815015a 0xbe00180050012 0x21dc46c82231b21 0x1c42d849d015a)) (q (w 0x2e8440f843910ea 0x2400e88750026 0x76002802f0006 0xbe01b80d30f09) (w 0xe1424781df0075 0x320423b8d99153a 0x49c2ba857911a6 0x123406e807b01a6))))) (q (q (q (q (w 0xf6c49a8433005e 0x1f3400987230d8e 0x90a017c01d000a 0x37c19e84430532) (w 0x284219881f068e 0x1f34009800708c6 0x245d0802f003a 0x33a009c003000a)) (q (w 0x24c002803516fe 0x224009401d800a 0x9fc009402f803a 0xbc0018827003a) (w 0x4c13f818c803b 0x740018831000a 0xd1c22887e8803b 0x7400280cf011e))) (q (q (w 0xb4415402f806a 0x7400280070006 0x4c017827f0026 0xbe05680fe805b) (w 0x634017845110ed 0x7401680031062 0x209a009c013000a 0x51c01a401d8132)) (q (w 0xb600280030012 0x1cfc575807306d1 0x8c6ef804d07d6 0x182c332871f08ae) (w 0x24dc2fb826704d6 0x30a44d780a50c96 0x20b43f785471c4e 0x8cc0e58b8f0026)))) (q (q (q (w 0x14003882b0012 0x249c62f88270006 0xb3401a802d106e 0x1400188130026) (w 0xd4228801c8047 0x20dc01180090746 0x76002802d0006 0x74003802903f1)) (q (w 0x16401c4023800a 0x744a78c488053 0x2da46dd402d8046 0xc42f82fb10c2) (w 0x5e40098005000e 0x30c2001c01d015a 0xa002cb9b0afa 0x9fc00e4003805a))) (q (q (w 0x157a001c0030046 0x7042838061163a 0xa8c1ab40078296 0x2b245bb868a8027) (w 0x10d4156401d9c1e 0xb62028e808047 0xbe06b853f0019 0xc6001825d1801)) (q (w 0x36bc062800303a9 0x119404681cf0406 0xd6001859508fe 0x3c14f839b0555) (w 0x1241a0859105ee 0xf41d240378006 0xc05840398256 0x17341dc81f48077)))))) (q (q (q (q (q (w 0x15c157403d8006 0x10e00181af024e 0x97416d858703e9 0x8a024c0030402) (w 0xc1c1402388b6 0x2ca027c8790097 0xf43b280538446 0x30c42be85850062)) (q (w 0x21cc28182f7043e 0xa8c08988670fca 0x21cc005887b0006 0xe52018c0030096) (w 0xb0c011835706b2 0xd2c28e805306d6 0xd343b2886710ba 0xa8c02587e50062))) (q (q (w 0x8e001804f0226 0x11fc29682c30229 0xafc00180230063 0x8e00180b10096) (w 0x12c01180331085 0x381c51d4023809e 0x2174502852d10e6 0xce0018113093a)) (q (w 0xc08982f70009 0xf62158221000b 0x3b412e844f005d 0x44c192404f8006) (w 0x3162029c0030856 0x6b4020851b029a 0x88c06884eb0252 0x44c027806900a6)))) (q (q (q (w 0x11fc2968117001e 0x1f2020c00301da 0x28d4034880900da 0x44c0208201012e) (w 0x11fc2968117001e 0x9b4509874701da 0xc215800510e6 0xcc421803d015a)) (q (w 0x1643c80231066 0x2a2400b824d0179 0x5e001850305ee 0xefc30584071ca1) (w 0xb4417080ad1152 0x21cc1b58033815a 0xf840248765002e 0x20cc403886708c6))) (q (q (w 0x21ec08988790046 0x5e00187e5000a 0x210c21582991b01 0x21e4002887b002e) (w 0x16025803b0fca 0x14b403a82790929 0xc08980050b72 0xb1c02c8d1a802f)) (q (w 0x1c06280430032 0x804048824b01ca 0x4e400182f70226 0x1e3b280350ba2) (w 0x2524587828b1571 0x230433586cb032a 0x180c305860d113e 0x219c15180070c0a))))) (q (q (q (q (w 0x21742d080d904da 0x9b44b18005006a 0x1e42180050b42 0x1c011c0b10fc9) (w 0x51432640078006 0x21cc001811305ee 0x1e439800710f6 0xdac2d08c9910b9)) (q (w 0x210c00380050062 0x47a003c2bf0006 0x44c43982f7028a 0xc60018833000e) (w 0x32fc2568ae101c1 0x11fc2968595088e 0x83c28d851d10ba 0x8e41ea83970b42))) (q (q (w 0xc0e48765000a 0xc44198007013a 0xc8a003c0030046 0xe1c49780a707e2) (w 0x1b2c1e5826b1506 0x180c3068897155a 0x8043da801f0172 0xf8443382a30eca)) (q (w 0xb445ed81d1078a 0xc60018843015a 0x1b2c2e28a8302e5 0x18143068323113e) (w 0xc420482391152 0x21cc01b885d05aa 0xa141e282a30906 0xb445ed8cf710f6)))) (q (q (q (w 0x210c00380ad000a 0x5c401c8808806b 0x454198851703ae 0x1d40078591002e) (w 0x151c008847f0a5a 0x16e467b887b006a 0x1c0568113000a 0xc01180031086)) (q (w 0x88c06b801e8023 0x198c301828d0172 0x2b41368aad01d2 0xd66b980030402) (w 0xde1368d8110f5 0x2b401a8b250525 0x1c00282d5006b 0xbdc0898145006e))) (q (q (w 0x12ca01cc0030022 0x80409581f50af6 0x8e40eb87651012 0xd475682cf0446) (w 0x3c2768003015a 0xe442e847f00ea 0x1417b8145006e 0xc00880070226)) (q (w 0x8040128d76801f 0xd1c43d80110eca 0x21740078873000e 0x2042df40118006) (w 0x15a42b6838f0db6 0xa8c4548a250c06 0x8e416a80ad03a2 0x4840088b9d113e))))))) (q (q (q (q (q (q (w 0xd2c42e82d50946 0x2b4002800f10e6 0x146c3844011800e 0x12c4304836f034a) (w 0x77c01f80b90e8e 0x46409583a5009a 0xcc428b81d702e2 0x1d400b811509da)) (q (w 0x16e4008847f0a5a 0x1c0568113000a 0x8c001800f10e6 0xaa002c04b0006) (w 0x32003c1f517ae 0x9742e7850d08b6 0x3082007c00308aa 0x97415e4011942a))) (q (q (w 0xfc420088790a06 0xbdc08980051042 0x64401140178006 0x960018873002e) (w 0xae439801708d1 0x23e412d85051aed 0xbdc089802b0d82 0x144108873002e)) (q (w 0x5e001802510f6 0x30c410f8585000d 0x5c43c850304ba 0x21cc002811305ee) (w 0xd4c40740078006 0x261456e862f0ffa 0x195c3958235044e 0x11c1ab80b30cd6)))) (q (q (q (w 0x14410840310ce 0x21e40058832802f 0xc00288211742 0x58405282a88017) (w 0x297c05a80bb04d6 0xa543328605051a 0x21ec005823904de 0x21cc0028821002e)) (q (w 0x5e01d87e48017 0xa8c00387650016 0x10040078878800f 0x1f94443883307e2) (w 0x20cc15f80051042 0x2e00288211742 0x314038845b14a1 0x914147820b033a))) (q (q (w 0x196c71781691a26 0x1ff42f580af01ca 0x1d1c02682f1014a 0x286c05a84e9075a) (w 0x118c2a38867087a 0x20cc063887906d6 0x144108e771742 0x23e4365860d0cda)) (q (w 0x26cc36286fd0d82 0x1c151800b0006 0x19b4727400b8fca 0x14405286cb0bd6) (w 0x11c50d83bf1366 0x1f9400587650806 0x219c00288210546 0xc058800706d6))))) (q (q (q (q (w 0x219c04f80228017 0x2c00180051042 0x42003c04b000e 0x19ac303890717ee) (w 0x2e84004400b8cce 0x3e00182008013 0x242008c00304b9 0xc17a40238006)) (q (w 0xae0018312804b 0xd3201ac003158d 0xc0ee40378006 0xe00180ea8073) (w 0x1c01ec04b1085 0x2434d40078896 0x1c002869a8013 0x114442140058096))) (q (q (w 0x2e5a01fc87b000f 0x39401740418d96 0x2adc0cf874708b6 0x88c442872b120e) (w 0x26141468b0f02be 0x258c3b2800f10ce 0x9b459985a104da 0x283c58a402f8b42)) (q (w 0x7c15880e50e8e 0x10e422a8039004a 0x7e0028879072e 0x28f405c80010ff9) (w 0x2b7470982a90c5e 0x57c32c860d12ea 0x9b41468227130a 0x2b7400986568003)))) (q (q (q (w 0x1b2c021c01d1c26 0x9b414689850002 0x126009872a808f 0x219c00f8765008e) (w 0xa34111802f10e6 0x2f5c0ff401f84da 0x116c00d800d0032 0x25d40fb80a91942)) (q (w 0xd40208659041a 0x940728747033e 0x8c21c84550072 0x21e44338397018e) (w 0x12f442e822302be 0x66002826d10a2 0x10a000c0490001 0x1d9400086cb0e5a))) (q (q (w 0x2614146801f0032 0x6017826d10ce 0x940728b970e8d 0x4c3b284390022) (w 0x21e4000866b120e 0xa8c1cb8867005e 0x1f944198821000a 0x220c00e40019086)) (q (w 0x19aa008ce4f002a 0x2a473d40138026 0x68400e80110d86 0x4600989851c9e) (w 0x8dc016816d156d 0x26fc1cf84c70452 0xdc43c85a109de 0xdac0f680110eca)))))) (q (q (q (q (q (w 0x219c428826d1b72 0x1400082a30a8e 0x63f288431042 0x2e2008c02900e5) (w 0x180c236828f00f2 0x9b450888b30cc6 0x11401087468027 0x56439802308aa)) (q (w 0xd423688e70bad 0xa3c14681a30342 0x4341b581ed0016 0x219c15180c7002a) (w 0x14421826d10a2 0x2c5a387648017 0x1f94000884304da 0x2a0a000c03b1066))) (q (q (w 0x2005cb7b1c66 0xcfc32040018096 0x11b40d483151c46 0x57c0c188b3116a) (w 0x333c13681770026 0xa8c43387e51246 0xec0258001015a 0x248c2a68cce8027)) (q (w 0x9b40098001015a 0xf401d804b0fca 0x20ca009c44b0003 0x37a009c0130096) (w 0x33dc43c4015800a 0x400983c5002a 0x6025803b0fca 0xf02009c00510a1)))) (q (q (q (w 0x11bc15883f102ca 0x225c4b5890719a2 0xdac33186670cd6 0x3200ac29105aa) (w 0x365b4845f08ae 0x443d845d1065 0x3452788728033 0x2b434d80df1086)) (q (w 0x21ec43c8019078a 0x9a00dc001000a 0x68c00a401d85aa 0xc44978873046e) (w 0x118c5ed800b05a2 0xb54251812108f6 0x6c43381d1097a 0x208400780c70546))) (q (q (w 0x64056801311d6 0x1e000887b000e 0x7442180011ae5 0x6c00c80070eca) (w 0xe13b8002800f 0x115c00881e10e8d 0xac43d80ad0eca 0x118c00c83c507c2)) (q (w 0x2eba005c001000a 0x21e400582390812 0x64056887b001a 0x354c597400b8002) (w 0x21ec1e180030562 0x217475b8001001e 0xdac6dc80ad000e 0xf141f0800b10e6))))) (q (q (w 0xe00284630032 0xdac00180330ec9 0x219c151800b10e6 0x359c00440038032) (w 0x640018471078a 0x12c000803f000e 0x4b002e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h111 h122 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4093,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1433 92),Z2341,Z3399⟩,⟨Z403,(R u79 Z1595 79),Z2537,Z3653⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),Z2778,Z3831⟩,⟨(R u21 Z1131 21),(R Z2058 u100 100),(R u121 Z2941 121),Z4000⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4121 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1496,Z2359,Z3496⟩,⟨(R Z506 u76 76),(R u37 (R u1 Z1666 1) 37),(R Z2616 u59 59),Z3710⟩,⟨(R u27 Z954 27),(R u37 Z1913 37),Z2813,Z3880⟩,⟨Z1191,(R u121 Z2109 121),(R u57 Z3106 57),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4137,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1520,(R u111 Z2409 111),Z3551⟩,⟨(R u79 Z647 79),Z1737,(R u36 Z2659 36),Z3759⟩,⟨Z1038,(R u37 Z1970 37),Z2855,Z3909⟩,⟨Z1224,(R Z2168 u122 122),(R (R Z3181 u58 58) u64 64),Z4042⟩⟩,⟨⟨⟨Z287,Z4153,Z287,Z287⟩,Z1547,(R u111 Z2429 111),Z3613⟩,⟨(R u111 (R u79 Z769 79) 111),Z1810,(R u37 (R u21 Z2719 21) 37),Z3789⟩,⟨(R u21 Z1079 21),Z2019,(R Z2909 u128 128),Z3955⟩,⟨(R (R Z1309 u10 10) u28 28),(R (R Z2274 u76 76) u100 100),Z3318,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2345,Z3436⟩,⟨(R u65 Z434 65),(R (R Z1627 u16 16) u28 28),(R Z2565 u58 58),Z3660⟩,⟨Z901,(R u101 Z1894 101),Z2793,Z3840⟩,⟨(R u21 Z1142 21),(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122),Z4008⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4125,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1504,Z2366,Z3506⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 (R u65 Z1692 65) 101),Z2630,Z3716⟩,⟨Z969,(R u101 Z1933 101),Z2824,Z3884⟩,⟨(R Z1205 u20 20),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3118 57),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1530,(R u111 Z2414 111),Z3568⟩,⟨(R (R Z692 u10 10) u16 16),(R Z1760 u100 100),Z2677,Z3763⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z2863,Z3917⟩,⟨Z1228,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3206 u122 122) u128 128),Z4046⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4157 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1557,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3617⟩,⟨(R u79 Z807 79),(R u36 Z1819 36),(R u101 (R u85 Z2745 85) 101),Z3810⟩,⟨(R u21 Z1085 21),Z2025,(R u57 Z2924 57),Z3960⟩,⟨(R (R Z1313 u10 10) u58 58),(R u111 (R u101 Z2304 101) 111),Z3323,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1461 21),Z2349,Z3446⟩,⟨Z455,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2588 u122 122),Z3666⟩,⟨Z922,Z1905,Z2798,Z3868⟩,⟨(R u85 Z1157 85),(R u57 Z2080 57),(R u121 Z3036 121),Z4014⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,Z1512,Z2370,Z3522⟩,⟨(R u79 Z551 79),Z1712,Z2643,Z3722⟩,⟨(R u92 Z1017 92),(R u101 Z1937 101),Z2837,Z3899⟩,⟨Z1216,Z2147,(R u121 Z3143 121),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z4145 u60 60),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1539,(R u111 (R u79 Z2418 79) 111),Z3574⟩,⟨Z705,(R u36 Z1770 36),Z2684,Z3776⟩,⟨(R u85 Z1065 85),(R u111 (R u101 Z1995 101) 111),(R Z2880 u64 64),Z3946⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u111 Z2201 111),Z3211,Z4065⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4161,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u27 Z1566 27),(R u111 Z2462 111),Z3632⟩,⟨Z817,(R u36 Z1834 36),Z2765,Z3820⟩,⟨(R u85 Z1106 85),Z2031,(R u57 Z2928 57),Z3984⟩,⟨(R u92 Z1326 92),Z2329,Z3331,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4117,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1481 85),Z2354,Z3458⟩,⟨Z502,(R u92 Z1643 92),(R Z2593 u122 122),Z3680⟩,⟨Z929,(R u37 Z1909 37),Z2804,Z3876⟩,⟨(R u85 Z1171 85),(R u121 Z2096 121),(R u92 Z3088 92),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4133,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1516,Z2374,Z3542⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u36 Z1727 36),Z2647,Z3747⟩,⟨(R u92 Z1029 92),Z1957,Z2842,Z3904⟩,⟨Z1220,Z2161,Z3158,Z4037⟩⟩,⟨⟨⟨Z179,Z4149,Z179,Z179⟩,Z1543,(R u111 Z2425 111),Z3579⟩,⟨Z721,(R u36 Z1775 36),(R Z2696 u100 100),Z3783⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R Z2885 u64 64),Z3951⟩,⟨(R u121 Z1280 121),Z2255,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4070⟩⟩,⟨⟨⟨Z372,(R Z4165 u60 60),Z372,Z372⟩,Z1583,Z2488,Z3645⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1843 36) u44 44),Z2770,Z3827⟩,⟨(R u85 Z1112 85),Z2051,(R u121 Z2937 121),Z3992⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2335,Z3341,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4095,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1435 92),Z2342,Z3432⟩,⟨Z404,(R u79 Z1599 79),Z2541,Z3654⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),Z2790,Z3832⟩,⟨(R u21 Z1133 21),(R Z2059 u100 100),(R u121 Z2942 121),Z4002⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1500,Z2361,Z3500⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),(R Z2618 u59 59),Z3712⟩,⟨(R u27 Z956 27),(R u37 Z1915 37),Z2814,Z3881⟩,⟨Z1197,Z2117,(R u57 Z3111 57),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4138 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1524,(R u111 Z2411 111),Z3563⟩,⟨(R u79 Z648 79),Z1755,(R (R Z2669 u20 20) u60 60),Z3760⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z2856,Z3910⟩,⟨Z1225,(R Z2169 u122 122),(R Z3183 u58 58),Z4043⟩⟩,⟨⟨⟨Z288,Z4154,Z288,Z288⟩,Z1548,Z2435,Z3614⟩,⟨(R u79 Z771 79),Z1811,(R u37 (R u21 Z2720 21) 37),Z3791⟩,⟨(R u21 Z1080 21),Z2020,(R Z2910 u128 128),Z3957⟩,⟨(R (R Z1310 u28 28) u58 58),(R u37 Z2281 37),Z3319,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1447,Z2346,Z3437⟩,⟨(R u65 Z440 65),(R (R Z1628 u28 28) u64 64),(R Z2567 u58 58),Z3661⟩,⟨Z903,(R u101 Z1895 101),Z2794,Z3854⟩,⟨(R u21 Z1143 21),(R u57 Z2070 57),(R u121 Z3026 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1506,Z2367,Z3517⟩,⟨(R u12 Z521 12),(R u101 (R u65 Z1698 65) 101),Z2633,Z3718⟩,⟨Z972,(R u101 Z1934 101),Z2826,Z3885⟩,⟨Z1213,(R (R Z2142 u10 10) u58 58),(R u121 Z3132 121),(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,Z1532,(R u111 (R u79 Z2415 79) 111),Z3569⟩,⟨(R (R Z693 u10 10) u16 16),(R Z1761 u100 100),Z2678,Z3764⟩,⟨(R u85 Z1060 85),(R u111 (R u101 Z1986 101) 111),Z2866,Z3942⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2194 u44 44) u59 59),(R (R Z3207 u122 122) u128 128),(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z300,Z4158,Z300,Z300⟩,(R u27 Z1558 27),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3618⟩,⟨(R u79 Z811 79),(R u36 Z1822 36),(R u101 (R u85 Z2746 85) 101),Z3813⟩,⟨(R u21 Z1086 21),(R u36 Z2028 36),(R u57 Z2925 57),(R Z3981 u20 20)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),(R u101 Z2310 101),Z3325,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1467 21),Z2351,Z3451⟩,⟨Z491,(R u92 Z1633 92),(R Z2589 u122 122),Z3668⟩,⟨Z924,(R u37 Z1906 37),Z2799,Z3873⟩,⟨(R u85 Z1159 85),(R u57 Z2083 57),(R u121 Z3037 121),Z4015⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4130 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1513,Z2371,Z3524⟩,⟨(R u79 Z556 79),(R u36 Z1723 36),Z2644,Z3724⟩,⟨(R u92 Z1020 92),(R u101 Z1938 101),Z2838,(R Z3900 u20 20)⟩,⟨Z1217,Z2152,(R u121 Z3144 121),(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4146,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1540,(R u111 Z2420 111),Z3575⟩,⟨Z709,(R u36 Z1771 36),Z2686,Z3778⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R Z2881 u64 64),Z3947⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2220,(R (R (R Z3232 u47 47) u59 59) u64 64),Z4066⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4162 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u27 Z1571 27),(R u111 Z2466 111),Z3639⟩,⟨Z818,(R (R u36 Z1839 36) u44 44),Z2766,Z3823⟩,⟨(R u85 Z1107 85),Z2045,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3987⟩,⟨(R u92 Z1328 92),Z2330,Z3333,Z4085⟩⟩⟩,⟨⟨⟨⟨Z35,Z4118,Z35,Z35⟩,(R u85 Z1484 85),Z2355,Z3488⟩,⟨Z503,(R u92 Z1644 92),Z2594,Z3703⟩,⟨Z930,(R u37 Z1910 37),Z2806,Z3877⟩,⟨Z1180,(R u121 Z2100 121),(R u92 Z3098 92),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1517,Z2375,Z3545⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u36 Z1728 36),Z2648,Z3749⟩,⟨(R u92 Z1030 92),Z1958,Z2849,Z3905⟩,⟨Z1221,(R Z2164 u122 122),Z3178,Z4039⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4150,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1544,(R u111 (R u79 Z2426 79) 111),Z3601⟩,⟨Z722,Z1782,Z2700,Z3784⟩,⟨Z1076,Z2011,Z2889,Z3952⟩,⟨(R Z1282 u91 91),Z2261,(R (R Z3237 u47 47) u59 59),Z4071⟩⟩,⟨⟨⟨(R Z378 u16 16),(R Z4166 u60 60),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u79 Z1587 79),(R u57 Z2490 57),Z3649⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u36 Z1844 36) u44 44),Z2771,Z3828⟩,⟨Z1128,Z2052,(R u121 Z2938 121),Z3996⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2336,Z3372,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4096,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1438 92),Z2343,Z3433⟩,⟨Z405,Z1606,(R Z2562 u58 58),Z3656⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),Z2791,Z3833⟩,⟨(R u21 Z1140 21),(R Z2060 u100 100),(R u121 Z2943 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1501,Z2362,Z3501⟩,⟨(R u27 (R u12 Z515 12) 27),(R u37 (R u1 Z1677 1) 37),(R Z2619 u59 59),Z3713⟩,⟨(R Z959 u20 20),Z1931,Z2815,Z3882⟩,⟨Z1202,(R (R Z2138 u44 44) u58 58),(R u57 Z3112 57),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1525,(R u111 (R u79 Z2412 79) 111),Z3564⟩,⟨(R u79 Z656 79),Z1756,Z2674,Z3761⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),Z2858,Z3914⟩,⟨Z1226,Z2170,(R (R Z3184 u58 58) u64 64),Z4044⟩⟩,⟨⟨⟨Z289,Z4155,Z289,Z289⟩,Z1553,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3615⟩,⟨(R u79 Z805 79),(R Z1813 u100 100),(R u101 (R u85 Z2736 85) 101),Z3792⟩,⟨(R u21 Z1081 21),(R u36 Z2022 36),(R Z2911 u128 128),(R Z3958 u60 60)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),(R u37 Z2285 37),Z3321,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1449 21),Z2347,Z3439⟩,⟨(R u65 Z446 65),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2579,Z3663⟩,⟨(R Z904 u20 20),(R u101 Z1898 101),Z2796,Z3861⟩,⟨(R u21 Z1144 21),(R u57 Z2074 57),(R u121 Z3027 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4127,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1507,Z2368,Z3519⟩,⟨(R u27 (R u12 Z522 12) 27),(R u101 (R u65 Z1703 65) 101),Z2641,Z3719⟩,⟨Z981,(R u101 Z1935 101),Z2830,Z3886⟩,⟨Z1214,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3137 121),(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z141,Z4143,Z141,Z141⟩,Z1533,(R u111 Z2416 111),Z3570⟩,⟨(R (R Z694 u10 10) u16 16),(R Z1762 u100 100),Z2680,Z3769⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),Z2869,(R Z3943 u20 20)⟩,⟨(R u57 Z1242 57),(R (R (R Z2195 u44 44) u47 47) u59 59),(R Z3209 u122 122),Z4048⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4159,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u27 Z1560 27),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3619⟩,⟨(R u79 Z812 79),(R u36 Z1825 36),Z2753,Z3816⟩,⟨(R u85 Z1103 85),(R u36 Z2029 36),(R u57 Z2926 57),(R Z3982 u20 20)⟩,⟨(R u92 Z1317 92),(R u111 (R u101 Z2313 101) 111),Z3327,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4115,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1475 85),Z2352,Z3454⟩,⟨Z492,(R u92 Z1637 92),(R Z2591 u122 122),Z3670⟩,⟨Z925,(R u37 Z1907 37),Z2802,Z3874⟩,⟨(R u85 Z1166 85),Z2086,(R u121 Z3039 121),Z4016⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1514,Z2372,Z3525⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u36 Z1724 36),Z2645,Z3742⟩,⟨(R u92 Z1023 92),(R u101 Z1939 101),Z2839,Z3901⟩,⟨Z1218,Z2154,(R u121 Z3150 121),Z4035⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4147,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1541,(R u111 (R u79 Z2421 79) 111),Z3577⟩,⟨Z719,(R u36 Z1773 36),Z2688,Z3780⟩,⟨(R u85 Z1069 85),(R u101 Z1997 101),(R Z2883 u64 64),Z3948⟩,⟨(R u121 Z1268 121),Z2250,(R (R Z3233 u59 59) u64 64),Z4068⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4163,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1577 u15 15),(R u111 Z2470 111),Z3641⟩,⟨Z819,(R (R u36 Z1840 36) u44 44),Z2767,Z3825⟩,⟨(R u85 Z1109 85),Z2046,(R u121 Z2935 121),Z3988⟩,⟨(R Z1339 u122 122),Z2332,Z3337,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4119,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1490 85),Z2356,Z3491⟩,⟨Z504,(R Z1656 u128 128),Z2613,Z3707⟩,⟨Z932,(R u37 Z1911 37),Z2811,Z3878⟩,⟨Z1182,(R u121 Z2102 121),(R (R Z3099 u122 122) u128 128),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1518,Z2377,Z3546⟩,⟨(R (R Z644 u5 5) u15 15),Z1729,(R u36 Z2650 36),Z3756⟩,⟨(R u92 Z1033 92),(R u37 Z1959 37),Z2850,Z3907⟩,⟨Z1222,(R Z2166 u122 122),(R (R Z3179 u58 58) u64 64),Z4040⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4151 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1545,(R u111 (R u79 Z2427 79) 111),Z3602⟩,⟨Z723,Z1791,(R u37 (R u21 Z2710 21) 37),Z3786⟩,⟨(R u21 Z1077 21),(R u36 Z2016 36),(R Z2906 u128 128),Z3953⟩,⟨Z1288,(R (R Z2271 u76 76) u100 100),(R Z3259 u128 128),Z4072⟩⟩,⟨⟨⟨Z400,Z4167,Z400,Z400⟩,Z1588,Z2511,Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),Z2776,Z3829⟩,⟨Z1129,Z2053,(R u121 Z2939 121),Z3997⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2339,Z3375,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4097 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2344,Z3434⟩,⟨(R u1 Z417 1),Z1608,(R Z2563 u58 58),Z3658⟩,⟨Z883,(R u101 Z1891 101),Z2792,Z3835⟩,⟨(R u21 Z1141 21),Z2064,(R u121 Z2944 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1503,Z2365,Z3505⟩,⟨(R u12 Z516 12),(R u37 (R u1 Z1678 1) 37),Z2626,Z3715⟩,⟨Z968,(R u101 Z1932 101),Z2823,Z3883⟩,⟨(R Z1203 u20 20),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3117 57),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1529,(R u111 Z2413 111),Z3566⟩,⟨Z671,Z1758,Z2675,Z3762⟩,⟨(R u21 Z1050 21),(R Z1983 u47 47),Z2859,(R Z3915 u60 60)⟩,⟨Z1227,(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R Z3205 u122 122) u128 128),Z4045⟩⟩,⟨⟨⟨Z293,(R Z4156 u60 60),Z293,Z293⟩,(R u27 Z1554 27),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3616⟩,⟨(R u79 Z806 79),(R Z1814 u100 100),(R u101 (R u85 Z2742 85) 101),Z3799⟩,⟨(R u21 Z1083 21),(R u36 Z2023 36),(R u57 Z2923 57),Z3959⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R u37 Z2296 37),Z3322,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1452 21),Z2348,Z3445⟩,⟨(R u65 Z449 65),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2586,Z3665⟩,⟨(R Z906 u20 20),(R u101 (R Z1904 u69 69) 101),Z2797,Z3866⟩,⟨Z1154,(R u57 Z2076 57),(R u121 Z3028 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,Z1511,Z2369,Z3521⟩,⟨(R u27 Z528 27),(R u101 (R u65 Z1704 65) 101),Z2642,Z3721⟩,⟨(R Z983 u91 91),(R u101 Z1936 101),Z2832,Z3896⟩,⟨Z1215,Z2145,(R u121 Z3138 121),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4144,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1536,(R u111 (R u79 Z2417 79) 111),Z3572⟩,⟨(R (R Z697 u10 10) u16 16),Z1765,Z2682,Z3775⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),Z2872,Z3944⟩,⟨(R u57 Z1245 57),Z2198,(R (R Z3210 u122 122) u128 128),Z4049⟩⟩,⟨⟨⟨Z333,Z4160,Z333,Z333⟩,Z1562,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3620⟩,⟨(R u79 Z813 79),(R u36 Z1831 36),Z2764,Z3817⟩,⟨(R u85 Z1104 85),(R u36 Z2030 36),(R u57 Z2927 57),Z3983⟩,⟨(R u92 Z1325 92),(R u111 (R u101 Z2316 101) 111),Z3328,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1478 85),Z2353,Z3456⟩,⟨Z495,(R u92 Z1638 92),(R Z2592 u122 122),Z3672⟩,⟨Z927,(R u37 Z1908 37),Z2803,Z3875⟩,⟨(R u85 Z1168 85),(R u121 Z2093 121),(R u92 Z3087 92),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1515,Z2373,Z3540⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u36 Z1726 36),Z2646,Z3746⟩,⟨(R u92 Z1026 92),(R u101 Z1941 101),Z2841,Z3903⟩,⟨Z1219,Z2158,Z3155,Z4036⟩⟩,⟨⟨⟨Z173,Z4148,Z173,Z173⟩,Z1542,(R u111 (R u79 Z2424 79) 111),Z3578⟩,⟨Z720,(R u36 Z1774 36),Z2691,Z3782⟩,⟨(R u85 Z1073 85),(R u111 (R u101 Z1998 101) 111),(R Z2884 u64 64),Z3950⟩,⟨(R u121 Z1271 121),Z2252,(R (R (R Z3234 u47 47) u59 59) u64 64),Z4069⟩⟩,⟨⟨⟨Z366,Z4164,Z366,Z366⟩,(R u79 Z1582 79),(R Z2487 u128 128),Z3644⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1842 36) u44 44),Z2768,Z3826⟩,⟨(R u85 Z1111 85),Z2047,(R u121 Z2936 121),Z3991⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2333,Z3339,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1493 85),Z2358,Z3495⟩,⟨Z505,Z1659,(R Z2615 u59 59),Z3708⟩,⟨Z936,(R u37 Z1912 37),Z2812,Z3879⟩,⟨Z1190,(R u121 Z2106 121),Z3105,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1519,Z2379,Z3547⟩,⟨(R u79 Z645 79),Z1732,(R u36 Z2653 36),Z3758⟩,⟨(R u92 Z1035 92),(R u37 Z1961 37),Z2851,Z3908⟩,⟨Z1223,(R Z2167 u122 122),(R (R Z3180 u58 58) u64 64),Z4041⟩⟩,⟨⟨⟨Z284,Z4152,Z284,Z284⟩,Z1546,(R u111 (R u79 Z2428 79) 111),Z3610⟩,⟨(R u111 (R u79 Z754 79) 111),Z1808,(R u37 (R u21 Z2716 21) 37),Z3787⟩,⟨(R u21 Z1078 21),(R u36 Z2017 36),(R Z2907 u128 128),Z3954⟩,⟨Z1293,(R (R Z2273 u76 76) u100 100),Z3317,Z4073⟩⟩,⟨⟨Z402,(R u79 Z1589 79),(R u121 Z2516 121),Z3652⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),Z2777,Z3830⟩,⟨(R u21 Z1130 21),Z2057,(R u121 Z2940 121),Z3998⟩,⟨(R u92 Z1431 92),Z2340,Z3378,Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
