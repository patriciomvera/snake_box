import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2678316 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685058221) (lf 2056419) (lf 57349)) (node (lf 46732801122323) (lf 15906513101) (lf 141304157438144) (lf 46732801122323)) (node (lf 12953329817) (lf 1108007568553951430) (lf 3318163) (lf 12953329817)) (node (lf 11745419407) (lf 8302034753247350751392) (lf 11745419407) (lf 11745419407))) (node (node (lf 13221798021) (lf 35738356260897) (lf 16443416757) (lf 13221798021)) (node (lf 14295408773) (lf 16040730831) (lf 3277079) (lf 14295408773)) (node (lf 125906229436549) (lf 6376087635) (lf 98966247473176) (lf 125906229436549)) (node (lf 12550840499) (lf 130307497435301) (lf 12550840499) (lf 12550840499))) (node (node (lf 9731907719) (lf 1459221259950268420) (lf 1007707) (lf 9731907719)) (node (lf 118757524668552) (lf 6107619411) (lf 3326251) (lf 118757524668552)) (node (lf 11141415048) (lf 139103053766869) (lf 116561118134336) (lf 11141415048)) (node (lf 1098981675319459988) (lf 9076870067985174806694) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 6493974569610265067656) (lf 14564253833) (lf 9335178535360133824700) (lf 6493974569610265067656)) (node (lf 122056529363086) (lf 9003002018649834406036) (lf 3211591) (lf 122056529363086)) (node (lf 12684992677) (lf 6510338127) (lf 1753174) (lf 12684992677)) (node (lf 35738221977645) (lf 1007715) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 9798992004) (lf 1564735) (lf 1859763) (lf 9798992004)) (node (lf 46732801122309) (lf 15906480269) (lf 3195139) (lf 46732801122309)) (node (lf 1351717) (lf 16711885015) (lf 3285391) (lf 1351717)) (node (lf 1450033) (lf 6913040483) (lf 1450033) (lf 1450033))) (node (node (lf 4764803079) (lf 35738289045536) (lf 16577781975) (lf 4764803079)) (node (lf 47830433718279) (lf 1712209) (lf 3178789) (lf 47830433718279)) (node (lf 1433767) (lf 53332555817045) (lf 123155503644696) (lf 1433767)) (node (lf 1482805) (lf 1099004218327990436) (lf 1482805) (lf 1482805))) (node (node (lf 10268778629) (lf 14295801989) (lf 2072701) (lf 10268778629)) (node (lf 1269907) (lf 14295916691) (lf 3309875) (lf 1269907)) (node (lf 1433773) (lf 15101305045) (lf 126456722931776) (lf 1433773)) (node (lf 16510337202) (lf 68726792429613) (lf 16510337202) (lf 16510337202))) (node (node (lf 1204243) (lf 118761216065672) (lf 8255168575) (lf 1204243)) (node (lf 35736342700049) (lf 1761367) (lf 3162443) (lf 35736342700049)) (node (lf 15906218125) (lf 123710025195735) (lf 136354475212896) (lf 15906218125)) (node (lf 11658900734477227950124) (lf 811059) (lf 11658900734477227950124) (lf 11658900734477227950124)))) (node (node (node (lf 2483200005) (lf 12953575611) (lf 16712114405) (lf 2483200005)) (node (lf 14295408787) (lf 7449747535) (lf 3293443) (lf 14295408787)) (node (lf 1315079681447600132) (lf 16711950553) (lf 3219847) (lf 1315079681447600132)) (node (lf 11879686289) (lf 1876069) (lf 11879686289) (lf 11879686289))) (node (node (lf 11208302727) (lf 1153027620231151776) (lf 140754200477940) (lf 11208302727)) (node (lf 18143619768341) (lf 15101206735) (lf 3211559) (lf 18143619768341)) (node (lf 15503515783) (lf 68725987057749) (lf 136349643374616) (lf 15503515783)) (node (lf 32988906012708) (lf 61029808365639) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 1253513) (lf 56630687883271) (lf 68727664902204) (lf 1253513)) (node (lf 10403094669) (lf 51132995510293) (lf 3244351) (lf 10403094669)) (node (lf 7315267629) (lf 139103053717709) (lf 117661971955796) (lf 7315267629)) (node (lf 4228358203) (lf 139104127590605) (lf 4228358203) (lf 4228358203))) (node (node (lf 5570224147) (lf 14631420108) (lf 8188051518) (lf 5570224147)) (node (lf 1319065) (lf 51682885648454) (lf 3293515) (lf 1319065)) (node (lf 7449485359) (lf 15101321423) (lf 138553766936676) (lf 7449485359)) (node (lf 12685107381) (lf 2056437) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 13221568645) (lf 12953575599) (lf 16980549845) (lf 13221568645)) (node (lf 99516071190661) (lf 7449862223) (lf 3178761) (lf 99516071190661)) (node (lf 12148056197) (lf 9150593986187843240088) (lf 123154966773776) (lf 12148056197)) (node (lf 3557187603) (lf 486445941139456068) (lf 3557187603) (lf 3557187603))) (node (node (lf 891803995215036551) (lf 55531042086981) (lf 2056315) (lf 891803995215036551)) (node (lf 17593863929864) (lf 15101206673) (lf 3162411) (lf 17593863929864)) (node (lf 11879637157) (lf 12839492374438441861196) (lf 123157382692916) (lf 11879637157)) (node (lf 846776247694688404) (lf 468430992672604198) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 11745239183) (lf 15503909063) (lf 9445872513900345131228) (lf 11745239183)) (node (lf 990895282450497676) (lf 414377900465750036) (lf 3178821) (lf 990895282450497676)) (node (lf 3984766962290204639244) (lf 53332690034775) (lf 136353669906516) (lf 3984766962290204639244)) (node (lf 9224227824150620029082) (lf 7449927759) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 945853788618653843) (lf 7315529805) (lf 141304224555201) (lf 945853788618653843)) (node (lf 12953329817) (lf 999917878962176198) (lf 3178845) (lf 12953329817)) (node (lf 11879702695) (lf 53332622934096) (lf 2064508) (lf 11879702695)) (node (lf 139101174472885) (lf 2056439) (lf 139101174472885) (lf 139101174472885))))) (node (node (node (node (lf 155653) (lf 139100905971885) (lf 2056403) (lf 155653)) (node (lf 29138736029701) (lf 14832738501) (lf 141303889002688) (lf 29138736029701)) (node (lf 15100813465) (lf 14564384981) (lf 3309923) (lf 15100813465)) (node (lf 16040583343) (lf 9445746397716005191840) (lf 16040583343) (lf 16040583343))) (node (node (lf 1105927) (lf 35738356162593) (lf 16712130791) (lf 1105927)) (node (lf 14295670933) (lf 14027448463) (lf 3293463) (lf 14295670933)) (node (lf 1026919682631049348) (lf 14832853147) (lf 105563317338136) (lf 1026919682631049348)) (node (lf 12148170899) (lf 1099008066820260036) (lf 12148170899) (lf 12148170899))) (node (node (lf 10268778631) (lf 14295867589) (lf 1007675) (lf 10268778631)) (node (lf 118757994471560) (lf 5839151123) (lf 3162419) (lf 118757994471560)) (node (lf 11812520072) (lf 16980353243) (lf 117660629778496) (lf 11812520072)) (node (lf 16577454247) (lf 66527500755045) (lf 16577454247) (lf 16577454247))) (node (node (lf 7674566190327676371080) (lf 118761216065732) (lf 9445872510601273245884) (lf 7674566190327676371080)) (node (lf 122058542678170) (lf 9002984002601856041108) (lf 3227975) (lf 122058542678170)) (node (lf 11611185293) (lf 6376087639) (lf 125359358771296) (lf 11611185293)) (node (lf 68723839311925) (lf 1007699) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 2483101701) (lf 4362592315) (lf 1728691) (lf 2483101701)) (node (lf 10268876947) (lf 1695823) (lf 3227907) (lf 10268876947)) (node (lf 29140078338053) (lf 15101272277) (lf 3309935) (lf 29140078338053)) (node (lf 12953460911) (lf 194620404039779) (lf 12953460911) (lf 12953460911))) (node (node (lf 2617434119) (lf 35738154827808) (lf 2023655) (lf 2617434119)) (node (lf 1252013892092182534) (lf 53331750412305) (lf 3227941) (lf 1252013892092182534)) (node (lf 11745419399) (lf 68725987057755) (lf 125354526933016) (lf 11745419399)) (node (lf 33538661834789) (lf 1099008066820014244) (lf 33538661834789) (lf 33538661834789))) (node (node (lf 10268778629) (lf 1026937276964839556) (lf 68727732019293) (lf 10268778629)) (node (lf 1532059) (lf 14698602707) (lf 3326259) (lf 1532059)) (node (lf 12483674284) (lf 139103322218701) (lf 1572928) (lf 12483674284)) (node (lf 16510238886) (lf 1639378441399468108) (lf 16510238886) (lf 16510238886))) (node (node (lf 1543675923) (lf 118761216049288) (lf 7449862207) (lf 1543675923)) (node (lf 53328528744465) (lf 52232641470535) (lf 3195211) (lf 53328528744465)) (node (lf 1433647) (lf 15101321435) (lf 138553498501216) (lf 1433647)) (node (lf 106115557187765) (lf 679987) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 4630683653) (lf 12953575611) (lf 16712114389) (lf 4630683653)) (node (lf 10268876933) (lf 6375989319) (lf 3318163) (lf 10268876933)) (node (lf 1315106069726666756) (lf 15101272217) (lf 83572547584016) (lf 1315106069726666756)) (node (lf 12953460881) (lf 59930162520133) (lf 12953460881) (lf 12953460881))) (node (node (lf 13355786375) (lf 1153027620231053472) (lf 136905708437720) (lf 13355786375)) (node (lf 17593863946260) (lf 123709085573265) (lf 3227943) (lf 17593863946260)) (node (lf 11745419399) (lf 68725987057741) (lf 138548666662936) (lf 11745419399)) (node (lf 32988906012692) (lf 61029808136231) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 11611021453) (lf 1468220762757849094) (lf 68727664771132) (lf 11611021453)) (node (lf 846764701211852940) (lf 50583239802948) (lf 3309887) (lf 846764701211852940)) (node (lf 4094009381) (lf 14832804045) (lf 123159530176596) (lf 4094009381)) (node (lf 4094124083) (lf 139104127590573) (lf 4094124083) (lf 4094124083))) (node (node (lf 3025491222364862709779) (lf 1679437) (lf 7382745150) (lf 3025491222364862709779)) (node (lf 1319057) (lf 51682885648406) (lf 3342667) (lf 1319057)) (node (lf 4228243495) (lf 14967070935) (lf 1884262) (lf 4228243495)) (node (lf 139100906021045) (lf 2007267) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 13221601413) (lf 1564859) (lf 16980549813) (lf 13221601413)) (node (lf 117108257235077) (lf 7449731087) (lf 3293449) (lf 117108257235077)) (node (lf 15369412773) (lf 6376104027) (lf 125353990062096) (lf 15369412773)) (node (lf 3959840787) (lf 486445941139456036) (lf 3959840787) (lf 3959840787))) (node (node (lf 1122313) (lf 46734412128261) (lf 1024123) (lf 1122313)) (node (lf 87971199090824) (lf 1728595) (lf 3195179) (lf 87971199090824)) (node (lf 11879637129) (lf 12839492372788973043788) (lf 1474612) (lf 11879637129)) (node (lf 1098981675319574692) (lf 1108016365720846502) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 13892722831) (lf 14430036103) (lf 9445872513900345131196) (lf 13892722831)) (node (lf 990895282853150860) (lf 50583239688212) (lf 3227973) (lf 990895282853150860)) (node (lf 11879686309) (lf 6510338139) (lf 123159664394326) (lf 11879686309)) (node (lf 1548349) (lf 7449927727) (lf 1548349) (lf 1548349))) (node (node (lf 1220629) (lf 6241755205) (lf 141303956119745) (lf 1220629)) (node (lf 15100813465) (lf 1108007568621101266) (lf 3277149) (lf 15100813465)) (node (lf 12819243183) (lf 53332622934048) (lf 138555109113976) (lf 12819243183)) (node (lf 12953559213) (lf 2023651) (lf 12953559213) (lf 12953559213))))) (node (node (node (node (lf 155655) (lf 16980091061) (lf 2056371) (lf 155655)) (node (lf 46730922074117) (lf 15906480325) (lf 3162371) (lf 46730922074117)) (node (lf 15100813457) (lf 15101272279) (lf 3178861) (lf 15100813457)) (node (lf 16040452239) (lf 9445746397716005126304) (lf 16040452239) (lf 16040452239))) (node (node (lf 1543577607) (lf 35738289143856) (lf 16712130775) (lf 1543577607)) (node (lf 117110136283269) (lf 16040714439) (lf 3326231) (lf 117110136283269)) (node (lf 1368103) (lf 9224371956933029675162) (lf 116558433779736) (lf 1368103)) (node (lf 1532083) (lf 1099008066820260004) (lf 1532083) (lf 1532083))) (node (node (lf 10268778631) (lf 15369609413) (lf 16980599003) (lf 10268778631)) (node (lf 972865490711117960) (lf 14430150867) (lf 3195187) (lf 972865490711117960)) (node (lf 11812503688) (lf 123709890928845) (lf 123158187999296) (lf 11812503688)) (node (lf 12752142502) (lf 1941613) (lf 12752142502) (lf 12752142502))) (node (node (lf 7674638256168252850312) (lf 114362498449544) (lf 8255299679) (lf 7674638256168252850312)) (node (lf 122058542678158) (lf 9003002017000365523092) (lf 3293511) (lf 122058542678158)) (node (lf 15906218149) (lf 6376054863) (lf 126458870415456) (lf 15906218149)) (node (lf 68723839311917) (lf 1007667) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 4630585349) (lf 4362592303) (lf 9224480056518695862450) (lf 4630585349)) (node (lf 99516071190675) (lf 5436465223) (lf 3252619) (lf 99516071190675)) (node (lf 55528894341157) (lf 16711885013) (lf 3252619) (lf 55528894341157)) (node (lf 11879702673) (lf 15504023779) (lf 11879702673) (lf 11879702673))) (node (node (lf 4764917767) (lf 141300197744817) (lf 2023639) (lf 4764917767)) (node (lf 1252047976952643590) (lf 53331750395921) (lf 3309861) (lf 1252047976952643590)) (node (lf 1368199) (lf 68725718605909) (lf 126454038577176) (lf 1368199)) (node (lf 29140480991253) (lf 1892455) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 1122437) (lf 1630279) (lf 68727732019261) (lf 1122437)) (node (lf 1794203) (lf 14430134419) (lf 3309885) (lf 1794203)) (node (lf 1417261) (lf 15101305037) (lf 136352327729216) (lf 1417261)) (node (lf 16510337190) (lf 1639370194458083372) (lf 16510337190) (lf 16510337190))) (node (node (lf 3422724115) (lf 745551) (lf 8188182622) (lf 3422724115)) (node (lf 53330676293657) (lf 47834326425623) (lf 3244363) (lf 53330676293657)) (node (lf 3288719399) (lf 123710025162959) (lf 126459138850916) (lf 3288719399)) (node (lf 12953559227) (lf 67076786634802) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 4630814725) (lf 12953575599) (lf 16712114357) (lf 4630814725)) (node (lf 12147957909) (lf 7449731143) (lf 3326211) (lf 12147957909)) (node (lf 12148121765) (lf 136904298930329) (lf 116557896908816) (lf 12148121765)) (node (lf 1466419) (lf 57731139018789) (lf 1466419) (lf 1466419))) (node (node (lf 11208351879) (lf 1153027620096835744) (lf 140754200477912) (lf 11208351879)) (node (lf 13745371906056) (lf 15101206733) (lf 3309863) (lf 13745371906056)) (node (lf 15503581351) (lf 68725718556749) (lf 105565196386356) (lf 15503581351)) (node (lf 29140413874196) (lf 495453140528414790) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 918828891648401540) (lf 1468229558850871302) (lf 141304224653501) (lf 918828891648401540)) (node (lf 990895282853200020) (lf 50583239802900) (lf 3326271) (lf 990895282853200020)) (node (lf 7315234853) (lf 16980353237) (lf 126458065109076) (lf 7315234853)) (node (lf 4228341811) (lf 130307430383788) (lf 4228341811) (lf 4228341811))) (node (node (lf 10403094675) (lf 5436448837) (lf 141304224751841) (lf 10403094675)) (node (lf 1581217) (lf 47834259308566) (lf 3178833) (lf 1581217)) (node (lf 7449468967) (lf 14967038159) (lf 138553901154406) (lf 7449468967)) (node (lf 16980091067) (lf 2007251) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 11074183301) (lf 1564847) (lf 16443547861) (lf 11074183301)) (node (lf 117110136316053) (lf 4058707078566841466894) (lf 3326217) (lf 117110136316053)) (node (lf 15369281669) (lf 6241869907) (lf 1179664) (lf 15369281669)) (node (lf 1378133375302656018) (lf 468429893160960036) (lf 1378133375302656018) (lf 1378133375302656018))) (node (node (lf 13745036271621) (lf 55531042021381) (lf 8389615707) (lf 13745036271621)) (node (lf 972865490711117960) (lf 5839167571) (lf 3244331) (lf 972865490711117960)) (node (lf 11812520100) (lf 123709890978005) (lf 136351522422836) (lf 11812520100)) (node (lf 1098981675319574676) (lf 1108012517094375590) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 11745222791) (lf 15503777927) (lf 9445872513900345000124) (lf 11745222791)) (node (lf 14966841499) (lf 9003002018649834406084) (lf 3293509) (lf 14966841499)) (node (lf 12685025453) (lf 53332690001999) (lf 125358687682646) (lf 12685025453)) (node (lf 35738222026805) (lf 1648378493358686254) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 29138736029715) (lf 7315497029) (lf 141304157634784) (lf 29138736029715)) (node (lf 15100813457) (lf 1108004270019068102) (lf 3342685) (lf 15100813457)) (node (lf 16040468655) (lf 53332622835744) (lf 16040468655) (lf 16040468655)) (node (lf 139101174472877) (lf 2023635) (lf 139101174472877) (lf 139101174472877))))) (node (node (node (node (lf 141838207991812) (lf 16980091053) (lf 1859795) (lf 141838207991812)) (node (lf 46732801155093) (lf 14832738445) (lf 3187075) (lf 46732801155093)) (node (lf 15101075617) (lf 136904298930391) (lf 3342701) (lf 15101075617)) (node (lf 8781505959783715618958) (lf 9445746396616225063072) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 2617319431) (lf 35738289143840) (lf 2040055) (lf 2617319431)) (node (lf 47830433718291) (lf 16040845519) (lf 3293467) (lf 47830433718291)) (node (lf 161631296610310) (lf 1810525) (lf 117657945423896) (lf 161631296610310)) (node (lf 1466515) (lf 1062975421309026468) (lf 1466515) (lf 1466515))) (node (node (lf 1122439) (lf 15369674949) (lf 16980598971) (lf 1122439)) (node (lf 155037179789339) (lf 14698586323) (lf 3227955) (lf 155037179789339)) (node (lf 163831125229612) (lf 139103322218709) (lf 125357211287616) (lf 163831125229612)) (node (lf 135252682358950) (lf 68726792429645) (lf 135252682358950) (lf 135252682358950))) (node (node (lf 7674638256168252833928) (lf 118760544960648) (lf 8255299647) (lf 7674638256168252833928)) (node (lf 1318945) (lf 9003002018649834291348) (lf 3342663) (lf 1318945)) (node (lf 15906349229) (lf 12913153249393756520526) (lf 1835104) (lf 15906349229)) (node (lf 68723570810925) (lf 811091) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 4630618117) (lf 1432179870104240174) (lf 16980582645) (lf 4630618117)) (node (lf 12147925139) (lf 6376005711) (lf 3260675) (lf 12147925139)) (node (lf 55528894275589) (lf 14564368537) (lf 3187075) (lf 55528894275589)) (node (lf 12953460909) (lf 15436906723) (lf 12953460909) (lf 12953460909))) (node (node (lf 4765048839) (lf 869299194305052832) (lf 2039929) (lf 4765048839)) (node (lf 1253401) (lf 1513254010252525584) (lf 3326245) (lf 1253401)) (node (lf 1892519) (lf 53332555767885) (lf 1245208) (lf 1892519)) (node (lf 33538661720085) (lf 61029942616135) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 1187977) (lf 56630687948871) (lf 68727664902236) (lf 1187977)) (node (lf 10805797013) (lf 1744981) (lf 3211583) (lf 10805797013)) (node (lf 3288703013) (lf 16980386013) (lf 138551351017536) (lf 3288703013)) (node (lf 135252682358950) (lf 1639378441399271468) (lf 135252682358950) (lf 135252682358950))) (node (node (lf 3422740499) (lf 181425459019852) (lf 8188182590) (lf 3422740499)) (node (lf 53330676293649) (lf 52232641372183) (lf 3260747) (lf 53330676293649)) (node (lf 4228259887) (lf 15101321431) (lf 1867876) (lf 4228259887)) (node (lf 139101174472891) (lf 2023669) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 11074084997) (lf 1581247) (lf 16980549861) (lf 11074084997)) (node (lf 14295441557) (lf 5302181903) (lf 3350935) (lf 14295441557)) (node (lf 15369347237) (lf 16711884953) (lf 117657408552976) (lf 15369347237)) (node (lf 3959857203) (lf 59930162274341) (lf 3959857203) (lf 3959857203))) (node (node (lf 13356032135) (lf 1613893) (lf 140754200461528) (lf 13356032135)) (node (lf 17593863946248) (lf 123709085556881) (lf 3326247) (lf 17593863946248)) (node (lf 15503515783) (lf 12839366271999406669900) (lf 116560312827956) (lf 15503515783)) (node (lf 32988905898004) (lf 495453140528414758) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 9731956871) (lf 14430101703) (lf 139104127525053) (lf 9731956871)) (node (lf 990895282853200012) (lf 46734747664404) (lf 3350935) (lf 990895282853200012)) (node (lf 7315365933) (lf 1826911) (lf 1736788) (lf 7315365933)) (node (lf 12819341499) (lf 1957999) (lf 12819341499) (lf 12819341499))) (node (node (lf 14161191059) (lf 6241787981) (lf 141304224751809) (lf 14161191059)) (node (lf 1843361) (lf 51682885550102) (lf 3293521) (lf 1843361)) (node (lf 7449600047) (lf 1843297) (lf 2031736) (lf 7449600047)) (node (lf 12953559221) (lf 2007219) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 13221666949) (lf 1581121) (lf 16443547829) (lf 13221666949)) (node (lf 12147925125) (lf 14027448519) (lf 3227927) (lf 12147925125)) (node (lf 99517413499013) (lf 8255152219) (lf 136349106503696) (lf 99517413499013)) (node (lf 1482931) (lf 130307497681061) (lf 1482931) (lf 1482931))) (node (node (lf 1188959098322862084) (lf 1459212463857246212) (lf 8389615675) (lf 1188959098322862084)) (node (lf 118757994471572) (lf 5704933395) (lf 3309867) (lf 118757994471572)) (node (lf 96768164659336) (lf 15101305051) (lf 138550545711156) (lf 96768164659336)) (node (lf 1098977826827436180) (lf 1108016365720617126) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 927837190414786694) (lf 14564253893) (lf 9445872513899808129212) (lf 927837190414786694)) (node (lf 104464343318670) (lf 8117540287063797563540) (lf 3342661) (lf 104464343318670)) (node (lf 15906250925) (lf 6510338135) (lf 126458199326806) (lf 15906250925)) (node (lf 68723839311931) (lf 16040706222) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 46730922074131) (lf 7315628109) (lf 141304157634752) (lf 46730922074131)) (node (lf 15101075617) (lf 1108007568621101254) (lf 3244383) (lf 15101075617)) (node (lf 12819226791) (lf 53332488618016) (lf 12819226791) (lf 12819226791)) (node (lf 16980123837) (lf 2023603) (lf 16980123837) (lf 16980123837))))))
set_option maxRecDepth 65536 in
private def p2678316 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7322bec35508c1 0x7020e2c1c507fe 0x8040dcc1b907ee 0x72208fc09f023e) (w 0x4640dc41c1833e 0x10ec23841cd813e 0x160615e82f28aff 0x160e22783e305a5)) (q (w 0x117a2c2c3e308e1 0x6ca22fc46307e2 0xfcc1d54463810e 0x4ec11743a7874e) (w 0xffc20483ba8277 0xdc41b582708757 0x16261f582f28b0f 0xb7e17383f505bd))) (q (q (w 0x1164173c40305c1 0xaf416a458b8832 0x32404780d28b1b 0xbe41fe82fe8b1f) (w 0xbfe1b6825705f3 0x30a1b6c3ef0379 0x8640a5459181f6 0xe241da42138426)) (q (w 0x14f418685368433 0xc5c18985688b27 0x14c418885288b2b 0xfbc21a45958b2a) (w 0xc3c2a04435886e 0x165e21d846c886f 0x11b22ccc36f05f5 0xb722cdc2f107c6)))) (q (q (q (w 0xaf416b459d8486 0x168621d846e8b3f 0x7622d1c1150295 0xf0c2b145a5888e) (w 0x16a607880c28b4f 0x52a2d5c0f10175 0x90c16f45ad831e 0x16c621384328b5f)) (q (w 0x1562249c4930945 0x14da251c40f0832 0x13c22d9c41b0832 0x51c13784bf0a02) (w 0x16de09681ca8b6b 0x166a2dcc1a30379 0x130214bc2970536 0x71214dc147092e))) (q (q (w 0x16ee10b84c1825a 0x16f6102841b08b9 0x127a2dfc4470295 0x1064170449f8a1a) (w 0x125c25245c186aa 0x170e0ad814a894b 0x17160d380c900f1 0x10ac1df45c78122)) (q (w 0x172610281bc877f 0x7222e5c1290389 0x110423845cd842e 0xff420581ca8b9f) (w 0x174e1f582d68ba3 0xbca25fc4bf028d 0x106c2e445d58b0a 0x16ba2ebc19f0b93))))) (q (q (q (q (w 0x24c06245d986a6 0x177612383a88bb7 0x12f42efc50d0915 0x80c0a545e1800e) (w 0x177c27641f383e6 0x13b22efc26f000e 0xd7c17845e38a1a 0x3341a183248bcb)) (q (w 0xf461e883a28687 0x7d60fa82070295 0xe6224ac4970929 0x52a24bc2d307ce) (w 0x6fc0de821b02c2 0x16e22f3c19f0382 0x23c2eb45b9811e 0x17ae0d2814a8bd3))) (q (q (w 0x113a2f6c09f0bad 0x10ec22945ef8876 0x17ce076837a8be3 0x122e246848b000d) (w 0x114a246c0cb01c5 0x9f422745f583c6 0x17e62f581c88bef 0x67c0dd45fb826a)) (q (w 0x17862f081468bfb 0x21c2ffc3e50365 0x51a2fac5f503c6 0x13b413744bd897a) (w 0x8040f8814a89db 0x7600e81bc83e3 0x6d2300c1610379 0x32c0ec4603810e)))) (q (q (q (w 0xe961e983a48c0b 0x11c2303c23705ad 0x1214003460987ca 0x85c1174485890e) (w 0x182e043858c890f 0x10ca306c40f0861 0x20c05c430d861a 0x184606480d48c1f)) (q (w 0x184e0d983e508a5 0x108e20984230619 0x10ca2e3c2c90b8d 0xc5c21a4615862e) (w 0x17e0c0805e8c2f 0xe02062c0510189 0x104c186461986de 0x10140ad81ba861b))) (q (q (w 0x17f2209c15f08b6 0x7ec0a5401d803a 0xe241db41ed83da 0x187618884328c37) (w 0xf7a01bc0370395 0xf6c2da461f854a 0xad41c3462187b2 0xb62311c34b070f)) (q (w 0x12c2ed42d98472 0xf0612683c08bb7 0x71a02cc059030d 0x5ec2e14135826a) (w 0xce01983bc830f 0x72a24ac495000d 0x4dc0e545c38062 0x107c09081be826f)))))) (q (q (q (q (q (w 0x7040bf81ca8243 0x18040df417f833e 0x7140c080e48c03 0x5e40e24625843a) (w 0x18a61c483b88c4f 0x1822f3c17f0bcd 0x1032315c031006a 0xd1c170407780ee)) (q (w 0x7f40f7814a881b 0x85431382328c5b 0x18be10b81c48c4f 0x136a318c3110869) (w 0x136e120826f0bc6 0xbfa01ac03500bd 0x10542fe405f860a 0x178e21381c085ff))) (q (q (w 0x17721b6c3ff06d9 0x105c1d245dd883a 0x104e1018412874b 0xb622fdc42b0bf5) (w 0xd9414b42d9866a 0x12462488006852f 0x1a244c489000d 0x12e40a34007891e)) (q (w 0x51e25d8146891f 0x67225cc4c70339 0x13240ce44bb898a 0x130e261819c898b) (w 0x9ba0cec4cb0339 0x13ac13744c789d2 0x132e277826e8993 0x9ba274c4f104dd)))) (q (q (q (w 0x140c1c5426f89e6 0x123e287848e8717 0x131a261c50f0985 0x144424444c78a1e) (w 0x51e28881468913 0x132225dc5110975 0x143425544c98a22 0x12ce28684b28957)) (q (w 0x12e2271c50d09c5 0x142400344b98a1a 0x132e28484ca800f 0x129a24dc5010935) (w 0x140426e44a78a02 0x139628084e489bb 0x1242275c50109ed 0x140427444918a02))) (q (q (w 0x135626b84d489d3 0x12da257c4d7095d 0x135c24e44b789ae 0x67626b819c893b) (w 0x712209c41b0825 0x92400444d78bf6 0xd1c17082df0592 0x65c2f044ef8832)) (q (w 0x10ac1de44f18332 0x117227bc12f09e7 0x100c0b3c3d502ce 0x106417082df050a) (w 0x9f42da45018b16 0x140e1cd839d02a2 0x15ca284c119037d 0x4b4004450d8786))))) (q (q (q (q (w 0x1162288c5d10a1f 0x4bc1dd416782ce 0x85610a82328b17 0x16fa2e8c5d30365) (w 0x16fe22f845d02be 0xd0a2e7c35b0b9d 0xd0e22283730596 0x3240d182cd00f1)) (q (w 0x1c25042cd811e 0x67c2e645d3815a 0xca41ad837a8b9b 0x18ce1c983ec8bf7) (w 0x167231ac44708b9 0x14c030435186a2 0xcc41bf406180ae 0x18de21f84528b3b))) (q (q (w 0x5be0b7817108dd 0x5442638505079d 0xabc26384f48c73 0x18ee0a883ce89eb) (w 0xbea31ec19f0379 0x16231fc2c50606 0x12e425e4059843a 0x77c31b44b983aa)) (q (w 0x190601683b88c6f 0x190e0b8816d0c35 0xed2322c3890735 0x18f214cc2930532) (w 0x190231ec41b03f2 0x9d411f402b8056 0x106c0fc85fc8c83 0x13ec03f833a8c8f)))) (q (q (q (w 0x192627684cb0916 0x141a31cc27f0c71 0x18ee31d864b8536 0x1936105844308e1) (w 0xaa327c27f0731 0x76c11346518712 0x11b2329c45d0412 0xd861b0837d0522)) (q (w 0x2232ac20b044d 0x82423840218042 0x9d413c84968caf 0x125e0f285e084eb) (w 0x8a232ac1df0ca9 0x111c2304659841a 0x1976198837a8cb7 0xef2156c2ad06fd))) (q (q (w 0x9c232fc301080e 0x64131425784ae 0x87409a401984d2 0x28c0f881bc826b) (w 0xa8615083de8cc3 0x94a14cc29906f9 0x8e42c14663805e 0xec09f43c7878e)) (q (w 0xa4414683b48b07 0x4a40e342998532 0x199e0aa81108ccb 0xb6e11e808505b5) (w 0x2aa334c1e308a1 0xb7a003c0070942 0x10ac09b44a1868e 0x19ae1e283a6826f))))))) (q (q (q (q (q (q (w 0x712019c0310065 0x11400441338266 0x121426c8240808b 0x19be1e984608cdb) (w 0x71a0fdc1fb045d 0x21c16a46718756 0xa5e14b829c8ce7 0xb7214ec3090865)) (q (w 0x48233ac30b048e 0xc8416a4121813e 0x10ec1f6431b8636 0xb7400f82e08643) (w 0x6160c280e4803f 0x19de050824905bd 0x30233cc2b90701 0x46c0dc467b80a2))) (q (q (w 0x15f620c857c8cfb 0x103233fc4ab0225 0x3e4118440d8832 0xc1e18385988d03) (w 0xa0e170828305c5 0xf7a2ccc28507a9 0x3dc1c142a7854e 0xd4620c83508d07)) (q (w 0x8ba342c2c50606 0xad41c046878426 0x1a2e1b883808d13 0xbea192c33f0649) (w 0x4bc0a042cb8596 0x1a36028826a867f 0x1872347c12f0395 0x107c0df46918822)))) (q (q (q (w 0x1440614693833e 0x1a5e08d86928d2b 0x98c00c82850495 0x22c04980088033) (w 0x5f60be83de8497 0x68608d81a10375 0x71a131c18b0b59 0xaf417a45ad8856)) (q (w 0xee40ba81268d33 0xe3427b4175876a 0x52c0fa865a8d37 0x20404484948cb7) (w 0x7cc337814a8d3b 0x9c2337c21d0436 0x6ca15ac2b1056a 0x79c22944f189e2))) (q (q (w 0x66400a80068d3f 0x1a8616881b3036e 0x95233fc67f0979 0x82411346a3851a) (w 0x108405285088d4b 0x4d62158134814b 0x4f2284c3f500f1 0x8740e246a782f6)) (q (w 0xf5422d46a98252 0xcc42c6434b8696 0x1aae02885aa88b7 0x682343c0f90d0d) (w 0xc320d0c41f03d6 0x91c17241eb884e 0xcc416a46ad883a 0xa240b483d48d5f))))) (q (q (q (q (w 0x31618980c48513 0x10c2358c0510175 0x109c30a4431884e 0x1ace20182e48c2b) (w 0xcea35ac44107d9 0xd7c2f946b784ee 0xa341f185e48d73 0x69430246bb86c2)) (q (w 0x1af603d80be8c0b 0x1942314c3c30c51 0x107433a46518786 0xc1e2128306883b) (w 0x13ba33ac42d0b6d 0xf0c32244ef8616 0xf1e19a83c68c8b 0x9d2330c4210cc1))) (q (q (w 0x11c004427584ee 0x1b0608a86468d7f 0x1b0e194832f04dd 0x6d2144c28901b5) (w 0x4b40a046c5821e 0x93c2ef46c78086 0x177e2c082f1014e 0x17de19a85f705a5)) (q (w 0xb4c2298013092d 0x5541e7449785aa 0x11821e7c39d0732 0xd8c23646c9869e) (w 0x3f407046cb8882 0x1b36273825481c3 0x1b3e1b183650b69 0xb92231c19708c5)))) (q (q (q (w 0xdea368c3f3080e 0x17c213bc37d04ee 0x4b40a146d383c6 0x132c27d46d58086) (w 0x49a35bc6b70daf 0x162a25ac491096a 0x4a40e5458b871a 0x196c1fc84050db3)) (q (w 0x4a40a5465b88c2 0x101422381cb0db7 0x121424c46dd87f2 0x12cc0934499807e) (w 0xd7c1bd46df897a 0xd64194837a8dc3 0xd741ac84ec8dc7 0x72409485ea86b3))) (q (q (w 0x1a3a372c427038a 0xc3c16f468f8856 0x162a16fc2490136 0x138c12a46e78856) (w 0x21c05a46e989da 0x1bb603d86ac8dd7 0x1b32377c47b0c61 0x24c05d46cd892a)) (q (w 0x14418985908de3 0x14404a80ba8b23 0x54c0ab839a8de7 0x1bde06e80d48deb) (w 0x8a237cc3310be9 0x62411446fb81da 0xfbc1ff81ba8dfb 0x1bfe21d84508377)))))) (q (q (q (q (q (w 0x1882380c23d0bbd 0x4240db47038656 0x1c1e10b82328e0b 0x8fa362c0830d89) (w 0x8fe30181b50106 0xe2432882ef02e9 0x186618286188e13 0x125233cc30b0cf1)) (q (w 0x167a385c0a70152 0x13ec19c470d846e 0x13ee13d84cb8996 0x1c3e106820b097d) (w 0x9ba2fbc2bd0bed 0xf841db4711852a 0x12602486f08e27 0xeda156c3330559))) (q (q (w 0x3020b9c17302ee 0x94417a409b8136 0x892060c70b092a 0x1bc626281d503a6) (w 0x4441f6844d0c89 0x12b426686f103d2 0x8ac24881d10dea 0xe2405886510452)) (q (w 0x8e432782d283d3 0x133614a8596889b 0xce2327c0e9007d 0xbc4385831b09fa) (w 0xb5416b827b05ea 0x1a8c17846f1857a 0xcb421e84528e2b 0xa3419484ec887b)))) (q (q (q (w 0xdf4178827706f6 0x9d41bf4717857a 0x1c5c1ae83590d86 0x3b4054870b0916) (w 0xd660ea84c484eb 0x15d42a7842b0b99 0x13e414984c686bb 0x9ec18d83390de2)) (q (w 0xdfe15e82d505ae 0x114227cc70b0d85 0x7e4243443f887e 0x1bc631e85708b9b) (w 0x19b238bc27b0cd9 0x3426d4719801a 0x1c6e17a80b50526 0x1c6a38ec00d0171))) (q (q (w 0xb5c13d85810636 0xe1238fc2bd05aa 0x9ba1c2c2b908fe 0x83a266c32d099a) (w 0x165c2bf81d102ee 0x124426247218be2 0x10ec2fb826e8e47 0x6da392c36306ca)) (q (w 0x1c42393c1e1021a 0x1c3c2388473063e 0x8f4393870b0922 0x2a4053827b010e) (w 0x2cc014864e8e23 0x127438582f5016a 0xe24190837e893b 0xa424a82550332))))) (q (q (q (q (w 0x1c2c27182f5016a 0x9ec1b2826f09da 0xb5c11e831b05aa 0x83a18dc2bd010e) (w 0xc860bb826f09aa 0x1b2c12a83b107d9 0x175a18fc26d063e 0x11e411a437f812a)) (q (w 0x120c2de464f83f2 0xcc42998377064e 0x129400180aa8b7b 0x11b414a86c309b6) (w 0xb413d85bd0872 0xa5437444a58652 0x10e432b81c88e53 0x84c0e4472b87f2))) (q (q (w 0x110414a84ca8e5b 0x1482397c47108e6 0xa5427447318c7a 0xf94304846d06b2) (w 0x110c0e8847086b3 0x110e146837c83a3 0x13b619a832d09d9 0x1c5e16a871705ad)) (q (w 0x15ac2a286470a71 0x90426e84ac8e67 0x1cde03580068e6b 0x6762f7819d0c65) (w 0x9ba225c44b0c65 0xb4c03f82390182 0x8e615e82db05aa 0xbd216dc0f50a95)))) (q (q (q (w 0x21c29d4633849a 0x1cee03d86aa8e73 0x1236117848d04c5 0x84c39ec263045d) (w 0x1a1c08b81448e7f 0x684223834a8d0f 0x62c20982630b7e 0x68620d81f90c9e)) (q (w 0x8c4108c21104c5 0x98c10a434b846a 0x7be1a581ef0c5a 0x44a10ac07b0bad) (w 0xa417a4413872e 0x1fc38580b7092a 0x3122dfc2bd01da 0x78425f462d81f6))) (q (q (w 0x4ac0a0464f83ba 0x1d0e39c852e8e83 0x16fa3a2c1e10b69 0x25406245bf810a) (w 0x107c08d85fc8e8f 0xdb408a872c8e93 0x86c0a5474b8372 0xe240ba474d843a)) (q (w 0x1d1e08187468e9f 0x7ba2d4c0510b51 0x9ec16b4751820e 0x32c39e47538996) (w 0x1c2c38e82d68e7b 0x7ea2dfc2bd0b7e 0x22439b41fb831e 0x1bce07886f28eab)))))))) (q (q (q (q (q (q (q (w 0xe23abc1150bf9 0x1d5202ec12b00ba 0x117a095c2f1005a 0x1a5c2b1416182c2) (w 0x27c00447598a72 0x5438b475b811e 0x159434d85628ebb 0x1d8612586b08ebf)) (q (w 0x5422883970e2d 0x6dc16b83e50332 0x6c23b1c2bd0366 0x1d520d8c1e1021a) (w 0x4ec1334755810e 0x1b0a09dc62f01ea 0x16fe076837b0b7e 0x13da3b2c19f0d1d))) (q (q (w 0x14ca3b3c68f0812 0x9ba398c5230e62 0x17ec13b870b051a 0xd7c058808506fa) (w 0x17941af85810a5e 0x18f41ae4769857a 0x19f4378823d0bbe 0x153a31ec2bd03ee)) (q (w 0x1cc431e867d8bae 0x4241e2839a8c7b 0x191c360865b0712 0x14cc296852b0836) (w 0x191e0fb87490eca 0xaf41ae87010ae1 0xf54140801886bb 0xd7420d86c108c2)))) (q (q (q (w 0x67c3a4872b0c8e 0x99a00cc2cf03ee 0x153c2f6808f0d7e 0xc6431e82370032) (w 0xb3c21782e906ee 0x16042f2802d049a 0xb5c13d845b06be 0x1da416a8329064e)) (q (w 0x85c09d4019857a 0x6429a853f03fe 0x10bc17483770632 0x116c2f2824d059e) (w 0xaf43b482d7046e 0x67c0fb874a8033 0x1522140c07b0277 0x1fc04280c10eca))) (q (q (w 0xaf414085230e4a 0xc6639e80d4859f 0x7dc0658263090d 0xb5419381f701aa) (w 0x221aec0f5057a 0x23c04f83d58b76 0x1cfa1aec2cf06ba 0x5fc0a5445b8196)) (q (w 0xdb406a81150196 0x66c060463d8372 0x112c1e486cf0a92 0x7c4228816b026a) (w 0x151c11e863d03b6 0xc9c21d82bd0d2e 0x4540dd416b833e 0x86c0f8814b0337))))) (q (q (q (q (w 0x4b40e581c5043a 0x18f6047809f0012 0x148c07b819f02d6 0xb54392835d0a8a) (w 0x6415e82cf05ae 0x3520b5c43b0bee 0x4a431742cf88b6 0x191e24681ed06bb)) (q (w 0x14e429a80ff042e 0x5ae1ab801902d6 0x8bc143819300a9 0x116c10982cf01a6) (w 0x3d40dc81150232 0x34e23c81a080ab 0x84c31781d90db5 0x98c03a85a48343))) (q (q (w 0x17340fc81190012 0x1ccc2dd8217033e 0x34c2bc42878ad6 0x34e09d80f5050e) (w 0x7ca09dc01902d6 0x1d407142878d52 0x4543a684c10012 0x8140cf85fd003a)) (q (w 0x153c20d85d701ee 0xd5c00c813b0a8a 0x11e43a8413b82d6 0x14d429fc53f059f) (w 0x5ac00c813b0a72 0xfb41d8838a8277 0x74421f81d50896 0xc820b5c43b08da)))) (q (q (q (w 0xaf4178846d052a 0x11b414a84e902d6 0xcd419682d705e2 0xaf421d857f0b1a) (w 0x75400c80d283ab 0xdb2069c13b0502 0x7140e0812903e2 0x1ec33e857f0412)) (q (w 0x1d40ec814a8503 0x13040e280090252 0x7408a874d0dba 0x175c20d819f0bfa) (w 0xc863a685ca80eb 0x7542a7828700e9 0x1d609d80d30502 0xbc426884cd0e41))) (q (q (w 0x2a438585f70916 0x14fc15e843b0b02 0x148429a807f010a 0x34c0ea853e81a7) (w 0x4ec03a85390a6a 0x84411a40198032 0x1bcc00c40758d02 0xfbc33240198a76)) (q (w 0x47c0df81f10e9a 0x34e0cf8119039a 0xaf4168823d0939 0x2141e481108233) (w 0x46416b8399073a 0x1d942b282390712 0x6415e8725095e 0xd7c3ac836506c6)))))) (q (q (q (q (q (w 0x14a41af85d70ad6 0x21424a411186be 0x46438d413b80fe 0x1c941b1858d0233) (w 0x75621d85f7057a 0xb4426d86370339 0xd8c0ea807f010a 0x17dc15e872506ca)) (q (w 0x13120cec43b0032 0x17bc1c983ed00da 0x4c16884db0c6e 0x22036c4e90876) (w 0x4433340d381a6 0x14b41c4839d0732 0x18940f840118a56 0x34c06480f701aa))) (q (q (w 0xc9c008813b0046 0xd5c15e806d05a6 0x17dc088836506c6 0x6439284af0876) (w 0x16da008c7650d2e 0x1a40f880d306da 0x3dc12884950c4a 0x67c295852d047a)) (q (w 0xb5c0ce87650d2e 0x1c9408883570022 0x14ca034c2bd05ea 0x15d2036c19f0b92) (w 0x6763b280d38bae 0x30603f82bd0182 0x672108c5d70ae1 0x304137844d0712)))) (q (q (q (w 0xaf40368211010a 0x30634b836506c6 0x163413d811904dd 0xaf41b2836305ae) (w 0x64034806d0182 0x6e406585a280d3 0x3dc31281f101aa 0xd5c008858d064e)) (q (w 0x74c25d40118222 0x11ac23283ed044e 0x1c2410c83890962 0xaf4058821101a6) (w 0x1632060c0a705de 0x4403680c10ea6 0xaf403486970eca 0xd941b1835f0032))) (q (q (w 0x72c0f8819a8023 0x4b407b86250e9a 0x14a43ad819f0982 0xaf40ea82d680d3) (w 0x158c1c2851a8183 0x19ac22840cb847a 0x32c08d874903b6 0x3405c80e701d2)) (q (w 0x10ec03480c10e16 0xd5c10f842f0892 0x9bc11b832706be 0xd941b1858d04f6) (w 0x132c15e807b05ae 0xd8c2c6827b06be 0xaf403d82d706ca 0x1aac008c0190022))))) (q (q (q (q (w 0x3063a681c480d3 0x15b42ba81f30e91 0x35608a874c8197 0x46008809500d1) (w 0x83424f84ed092d 0x193421d857f0156 0x160415e82f1005a 0x9bc042870a80d3)) (q (w 0x10ec2fb8069065a 0xaf416b806b05a6 0xbc42cb82950b02 0x18e41cc4069857a) (w 0x93c0f48389063e 0x34c391821109ce 0x1b43b280850276 0xbc4016864d0d2e))) (q (q (w 0xb5c035807b05a6 0x1a43798581057a 0x125a034c0190022 0xd62036c06b05a2) (w 0x1ba41d883ed00de 0xa54036858d065a 0x15fc2cb85f7041a 0xbc4016864d0876)) (q (w 0x1b600c8581057a 0x93c1c486b50471 0xaf434b819d0422 0xb4403d802d0e6e) (w 0x160415e82f10026 0x193403580130e46 0x160415e82f1005a 0x44034806d0032)))) (q (q (q (w 0x107c33785ca8027 0x1d942b685750196 0x14ac102874880d7 0x562037c23d0a66) (w 0x130c25c85050796 0x110436583b107da 0x132c10682210446 0x93c03780b90e5e)) (q (w 0x8f400a800f00d6 0xc9c32682bd001a 0x3e0cf872b04f6 0x139c27e831f0671) (w 0xb432684950e46 0xbc2035c2bd05e2 0x1ac37982bd001e 0x1b4009858d04f6))) (q (q (w 0x1a400c80110b02 0x3c053852e801f 0x3e00886f30b02 0xaf438b8275000d) (w 0x129407680b8800f 0x87c217800d047a 0x67c39585bc80d7 0x1a036c42f043e)) (q (w 0x3c03680a700d6 0x1bcc03480130b1a 0x160415e82f1005a 0x1e29d80190022) (w 0x10ac34d861f0b15 0x16fc0768442801f 0x16aa008c2bd05e2 0xaf402882d700f6))))))) (q (q (q (q (q (q (w 0x66043852e8027 0x4c15e82d7000e 0x85c0f6848c8027 0x1ae0f6873c80d3) (w 0x1d8a036c16f0449 0x8c2dd854503c6 0x3c4358807b0496 0x1be1af8591000e)) (q (w 0xd7c1b2836309f5 0x2ac39d858c8157 0x104a037c01300de 0x11440db8155002a) (w 0x1a429140cb83c6 0x5d42b940698c4a 0x8fc0ca83e90d1e 0x1c7c000801505de))) (q (q (w 0xd5c034831b0482 0x131c26c84b706be 0x32c1b183650bee 0x10ec39284af05a2) (w 0x3dc003801300de 0x85c07a864680d3 0xb4406580690a8a 0x1c21d835f06ae)) (q (w 0x1a60098725095e 0x1bc03486730a5d 0x4a034c2bd000e 0x1632034c0690156) (w 0x1bc00380690032 0x187c10e81848033 0x13b2034c4f70776 0xb4c04080890916)))) (q (q (q (w 0x32c107406f85ae 0x13a425584cf02d6 0xb4419684ed0992 0x1bc0bb843b0bee) (w 0xbc40168597052a 0x2242f0406f857a 0xb5434f81d10102 0xb40bb806f0be2)) (q (w 0x15fc2c082f10b2e 0x6400382bd0876 0x5411081b680df 0x29c38c87170172) (w 0x9ec16882bd0e22 0x1cbc2978081805a 0xbc4003837704f6 0x2ae00c8581057a))) (q (q (w 0x2ac2a582cf0af1 0x2ae2c8801300de 0x11ca065c37d0ac9 0x1a82069c70f0c42) (w 0x9ec27480d303c2 0x3c4260876081a7 0x446194872f0412 0x34e016824f01a5)) (q (w 0x714110812f0195 0x11cc1f282090366 0x1ba4146829508da 0xb44326811101a6) (w 0x2be01680af04f6 0x1b54065c21b030d 0xf52088c4c10d8e 0x40435880930116))))) (q (q (q (q (w 0x160417880af0a96 0x1bc00c8007057a 0x1cba057c0ab0026 0x20613d85290102) (w 0xdf423982210d41 0x34c374828d052a 0x193404083290022 0xaf4178802d04f6)) (q (w 0x5cc10740118b02 0x180c1f481970c12 0x135429785df002a 0x1d9c2b9824f0d86) (w 0x9342b38329005a 0x442c082bd05e2 0x9ec05780ab00de 0x4600380190026))) (q (q (w 0x19cc00c812b0b01 0x1c00882bd05aa 0x6cc0a98112800f 0x1c1c0c581ec8023) (w 0x1d3433240138696 0x10540de860103e2 0x70200cc19f084e 0x6e408a836d0e9a)) (q (w 0x1a42037c62503e2 0x187c1dd4081884e 0x40c18a80be8157 0x1be07b806e815f) (w 0x5fc0e081f10ded 0x180419081f0817f 0xd3405f83ef06da 0x1bc1b8836b04e2)))) (q (q (q (w 0x71a037c19f01ee 0x60c30f40bf843a 0x1a3c1d581c501a7 0x4a08cc12f0ece) (w 0xcc4370401381ea 0x14c4037856901da 0x1c2eb857b0d56 0x1d340f8875680df)) (q (w 0x18f4037412b843a 0x4ac2f1406f833e 0x84a037c06f082a 0x72c0e281bb022a) (w 0x1540478009025a 0x1c2a681f7039a 0x143c0e54055833e 0x109c00c808f013e))) (q (q (w 0x156037819f00aa 0x7141d580d309ed 0x1be21381cb0812 0xe9202ac0550a75) (w 0xadc13840d3822e 0x14240de41178566 0x4ae0d1808f0192 0x52a020c04100c1)) (q (w 0x7c40dc406187a6 0x11c3a0413b812a 0x1060c8804082a7 0xcbc2ef823d05ad) (w 0x3b415e86e306be 0x5ae23a863082b3 0x60e23a834f0d05 0x15da036c20d00d9)))))) (q (q (q (q (q (w 0x17fc3344185800e 0x10c061418b83c6 0x176c057808b0012 0x6da021c31501e2) (w 0x1540f185d1072e 0x6a43a1843b08a2 0x10e021805503c6 0x2aa057c24d05e1)) (q (w 0x1ba055c4f7026a 0x10c2bc406f825e 0x1d0a021c56f030a 0x11fa061c07b0c5a) (w 0x542e8419b843e 0x68e3a686e4833b 0x10e0cd80810085 0x2061f783fb0751))) (q (q (w 0x16a20cdc0ef055d 0xcc436941bb862e 0x74e10f8480839b 0x1d340a686210c35) (w 0x65c0e581c9024a 0x15941c483ed032a 0x536213806f0876 0x56201bc0370011)) (q (w 0x15404380b30152 0x74a0acc37b01da 0xdc401a40438086 0x8bc07180df0326) (w 0x18bc2e581ed00d6 0x153401ac107042e 0x11ec2a5406b800e 0x68a035c04300d6)))) (q (q (q (w 0x38e07a821703f6 0x1c03585690a8a 0x1ec16a406b8086 0xcc408082bd0d62) (w 0x153403585310af6 0x19ca083c0070086 0x41c15e857b0662 0x41e003805500d6)) (q (w 0x148a0e9c64b0799 0x6ee02181070376 0x153c198860b00a9 0x38c02181bb00d6) (w 0x1c541bc4043820e 0x41e1e2866880d7 0x3e09780bf001d 0x2fe0c280430c61))) (q (q (w 0x16520ddc4110861 0x1540038435039a 0x148a0e6c1850086 0x10c0c281cd0c2e) (w 0x17d4196814c839b 0x1be404382bd05b2 0x1be42b1818500aa 0x10c0c281bb00aa)) (q (w 0x5343578544829b 0x15415e81cd010e 0x185c2994055817e 0x53602a81850086) (w 0x566076835f02b1 0x153c0a680bf0ad6 0x32c0a140bf80aa 0x13dc0e38261067e))))) (q (q (q (q (w 0xfdc05f8575025e 0x109c21a843107e6 0x2fe0c280550086 0x15405f81bb0ae1) (w 0x4a02ac1850086 0x22021c0550086 0x1ac4024808b0222 0x1004069404981e2)) (q (w 0x15620b84610cb6 0x6d438b801505ad 0x130411686d4817f 0x44619784da8197) (w 0x2fc16b82d50006 0x6d40f08112829b 0x408841138366 0xb5c27d82d48223))) (q (q (w 0x736248870e8377 0x2ca007c42b001d 0x8f427c41d5810e 0x7a615e82d705aa) (w 0x1d20c9c193090d 0x6da03ac10103fe 0x7ba0fbc5d10eba 0x11d42b341ef81ea)) (q (w 0xd7c0fdc1850086 0x103c30a852e8423 0x89602181850447 0xf4c02a832706f5) (w 0x15cc10381590ade 0x10c0c2806f0346 0x8940fd80ed0422 0x10c23b854a80ab)))) (q (q (q (w 0x10c202ac18500aa 0xffc03c4159881e 0x6140ac804280f3 0x18742b3404380aa) (w 0x6da02ac40f084e 0x11dc306415983b6 0x7ee1ca82d6830b 0x61621381850a95)) (q (w 0xb54035869d09cd 0x1d4297406b857a 0x404065876080eb 0x1d603a81190a5a) (w 0x682065c1850aed 0x63c22381a508b6 0x14407c868704c6 0x1c1e1852f0ade))) (q (q (w 0x1d60ff80750196 0x4bc36082130b59 0x66438b40f9833e 0xca4394846c8203) (w 0xb541f285e50476 0xaf42cf80bf0e2e 0x167c38e866c830b 0x85c09781c48343)) (q (w 0x896003850d0423 0x11b41d781850ebd 0x29c12680bf07ca 0xaf42c082f10152) (w 0xd7c2b34185800e 0x89439c853b030a 0x7bc23c80cb00ea 0x1c07c850c80eb))))))))) (q (q (q (q (q (q (q (q (w 0x15ba065c0750196 0x7e403a80cb0e92 0x9141e8407580ea 0x1d603a854a8197) (w 0x34e20080d30db9 0x188207cc6050295 0x616238846d0416 0x1820f7c74d09ad)) (q (w 0x1d3407c4061888e 0xb5a07cc46107a6 0x4460a682d50222 0x5361c186230b0d) (w 0x7d422e806108bd 0xf4c0b083a480c3 0x2920b0c38d03de 0x54431d40a5833e))) (q (q (w 0x7e6214865e83df 0x1caa030c41700c1 0x3d418c4225880a 0x3e620b80f881eb) (w 0xb941d081650b31 0x6f420284610816 0x28c0dc841b06aa 0xa438c4205840a)) (q (w 0x1060798040845b 0x362079c1f501f1 0x2406481a700ee 0x4f40a2812d009a) (w 0x11840af816502d2 0xe441c78225040e 0x3ca03bc11906be 0x52403b856f01a6)))) (q (q (q (w 0xc9c213840f0346 0x1de03a835f0be6 0x3261b183650375 0x10c202ac07700a9) (w 0x154111407788ea 0x10ac03440558aee 0x8242394069825e 0xefc20483d7039e)) (q (w 0xfe420281ce81b3 0x3e631984f681e7 0x9a41df82a307bd 0x974098803900ba) (w 0x1d5411085fe8073 0xa541be846d08e6 0xbcc2f2802d051a 0x1ba202ec2bd06be))) (q (q (w 0xb4035832f0652 0x179402e82bd05e6 0x442035c2bd06be 0x1b2c23683e50eaa) (w 0x1742c0802d075e 0x1c15e835f0bca 0x2be05783bc80bb 0x722088c2b10d15)) (q (w 0x2208cc3fb0812 0x169c2b2413184ba 0x93406c83bc828b 0x3661af842b0bca) (w 0x14b20a4c3af05e1 0x7a20afc52b0786 0x17941be822d051a 0xdec053832f0172))))) (q (q (q (q (w 0xaf4076859f0166 0x18d40a5416986be 0x14ea0ddc41b03e6 0x5a40f4c087042a) (w 0x15ba0b4c52f00ea 0xfcc22e42078a1a 0xd8c30442158802 0x73c27e82090672)) (q (w 0x1b32111c1950e16 0xbcc34c802906ca 0x180c0cc8223016a 0x11242b78395047a) (w 0x4bc2158169075a 0xb5c16a827b040e 0x15415e80070a5e 0x88e3b2853a82d3))) (q (q (w 0x154003820702d2 0x5a40f4852e82d3 0x50c0ad80c082d3 0x81c0978051067e) (w 0x30602a800702d2 0x3041c8805d00d5 0x1ae10486fc80bb 0x15403a805d0a75)) (q (w 0x32430440558ace 0x2fc0d081f70442 0x112438f80a9014e 0x9ec1bb80c10722) (w 0x1d42cf82bd05aa 0x1d62c8852e80bb 0x30c29d805500ba 0x1a9c0e3405580aa)))) (q (q (q (w 0x115422b81bb0252 0x67c08d83a70102 0x181c02ec7490406 0x20602a80c1057a) (w 0x154040807b0d2d 0x6640da40558182 0x6dc08784f08103 0xc7417840bf8e4e)) (q (w 0x30627284e90d46 0x30418e80a905e5 0xb242e040c189d2 0x10bc24140c38122) (w 0x50e35d837c8193 0x56e28e80f70cf1 0x3920b4c13503e9 0x156202dc37100b6))) (q (q (w 0x1a3a072c05500de 0x154251845d080a 0x3941aa84230906 0x65435281ce8343) (w 0x5f409f41bb8366 0x7a60bd814a82fb 0x3b4097842b0375 0x6840ed84230a9a)) (q (w 0xc342b441a181ca 0x39621580e50342 0x39429e85930b61 0x9c2072c0550946) (w 0x686201844506a2 0x117410a84050155 0x2435f80388377 0x68436482890142)))))) (q (q (q (q (q (w 0xd1c07b85c70222 0x7c09841a18616 0x102420581a709ee 0x7c00781a0803f) (w 0x1dc2ac83470616 0xeea098c0550946 0x7c0b441a18542 0x156409883470616)) (q (w 0x7e02a84a300ee 0x1aca098c74d01e5 0xa2406d84610036 0x6e1a380f70142) (w 0x7e108801f01c9 0x6cc1b0820d0e89 0xfac1f182c10b0a 0xd7c06c864d04ee))) (q (q (w 0x36e2a9854101da 0x160a072c0550a6e 0x85611580b90312 0x4bc21583550375) (w 0x5a2072c12f01ca 0x3940ed81b3032a 0x1c1410a40e58a76 0x7c06480e482d3)) (q (w 0x8241eb8670803f 0x3641f1858508da 0x162064c42b06be 0x36c2d940d9831a) (w 0x4bc02a801f0832 0x3742008068803f 0x58c0b280d708c2 0x8a40c4813f0246)))) (q (q (q (w 0x73c00782090036 0x3e07b812f0856 0x13dc08482a502f9 0x65420483ab036a) (w 0x3c2ab4069825e 0x76c01d8069069e 0x4bc02a80b902d2 0x19c20081a0801f)) (q (w 0x4fc0b2816308c2 0x13c0c8812f0856 0x73c09a851d0e9a 0x13e1a7812f0856) (w 0xcc026c04d0011 0x10ac20481a700d2 0x4d40fa804e8067 0x3c07380e90066))) (q (q (w 0x3e00f854b0a76 0x3c1f983f70155 0x2fa007c12f0856 0x88405f401f8c9e) (w 0xcc0e5404f841a 0x14e2019c12f0856 0xb3c09780330192 0x341ce400f801e)) (q (w 0xe602380388067 0x13bc05080c30011 0x154292830b0072 0x4bc0644067801e) (w 0x2ae0cb81b280d3 0x3c03380690a51 0xf5c1e082f0801f 0x22033c4730b0a))))) (q (q (q (q (w 0x24430840d78122 0x6dc0a7822a81b7 0xd5428040dd83c2 0x13dc12f82e481cb) (w 0x3e2091c4010806 0xb94368870b0576 0x59c139824304de 0xd5420c80e50246)) (q (w 0xd8c1b2835502c2 0x396007808300f6 0x10e432b84050b59 0x9341eb859a81f3) (w 0x2ba091c69b0dce 0xa1417286d10576 0x10641aa845902ce 0x10ac09780f90246))) (q (q (w 0x2be072800f00f6 0x2bc072c0550aad 0xc2c01c84ee815f 0x1ec277403980f6) (w 0x3c01c848281f3 0x2be10880e5015e 0x3c02a80390a6d 0x1a429c4039815e)) (q (w 0x108c01cc0af0072 0x4bc0648552815f 0x103c02a80af00ee 0xb0417940398072) (w 0x3dc088407786c6 0xb1c12180af84e2 0x1ec18582e10942 0x14a41a38419001e)))) (q (q (q (w 0x1a402a80390a4a 0xe602b8062801f 0x10641a082c705b9 0x1a6187835080c7) (w 0xfac064c1b10dbd 0x2f416480448247 0x11618782df05c2 0x2fc0f781ad0c89)) (q (w 0xd5402240bd8456 0x1b5c19d4045812e 0xd54144857c812f 0x50e1af8142829f) (w 0x1a52022c4190089 0xc3c3464161861e 0x101c0654163848e 0x116078804482cb))) (q (q (w 0x58629780f102c1 0xed20b3c24704c9 0x12620bec3e705d6 0x2cc05b82c30106) (w 0x62617b825105e6 0x2cc16080830c91 0x64613b837b05e6 0x36c07a80a10011)) (q (w 0x16ec10b82db03fe 0x3d61bd83270a96 0xbdc15580290321 0x6261be8189016e) (w 0x1ada023c0470099 0x1361f382c10532 0xce307810f0065 0x137c2838641079d))))))) (q (q (q (q (q (q (w 0x6461c48033092a 0x15bc2e3804702cd 0x29c0c882a9049a 0xdf413b81890152) (w 0xbc4224805502c2 0x9dc02a8449009a 0x13629d837b06fa 0x173c365820d07b9)) (q (w 0x50c060850b0d6e 0xdf41bd8277009a 0x58402a844901ea 0x1472026c20506be) (w 0x152c07381ff0326 0x58402680eb01da 0x1b2c1d785e4809b 0x59403440c18582))) (q (q (w 0x18c133829f04e2 0x1064187805102c6 0x1a6103852f048e 0x25e1bd8277012d) (w 0x1b44230807b02b1 0xd54075c4010832 0xff406786ac81eb 0x694117872d03b2)) (q (w 0x34c2ee814b0272 0x84c08c85cb038a 0x81c1e981ff06aa 0x42407a40cf809a) (w 0x14ec20c83a3074e 0x33c103824700ba 0x28436840cf809a 0x91c08e85dd06aa)))) (q (q (q (w 0x6d2069c04d040e 0x3d60ca840b0dda 0xff42018653039d 0x76c098845c8233) (w 0x464356807b02d2 0x3d607a80ed0832 0x4b40e7806b027d 0x24405c80090076)) (q (w 0x10241cf86d100f6 0x4a407a403b87f6 0xddc217848300c2 0xec2ee810907a6) (w 0x152c07680d306aa 0x91c02e853b019e 0xee026820700d2 0xe8c1d3810901d5))) (q (q (w 0x17429d83550076 0x13420c8207048e 0x4f40bd81f28077 0x67c2d680d50bfa) (w 0x4bc20c8045001e 0x664244403b8076 0x11a409383ed0962 0xec2b3404d82e6)) (q (w 0xc2c07f814c80bb 0x152c02e834708f2 0xec022852880c3 0xf94064403b80ea) (w 0x186c10c846d04a2 0x48a034c20d0416 0xecc17b82f10ca2 0x1b7c041872680d7))))) (q (q (q (q (w 0x8640be8251009a 0x82c1c4846b0c36 0x29c2f0404d841a 0x17541ed81b10ca2) (w 0x1b14239864d0c12 0x6c40e640758c12 0x24617985890586 0xe74322827d0179)) (q (w 0x193c00f810d0162 0xbb424883ed0e1e 0xee41288091014e 0xe24034846700d6) (w 0x13a034c20d0416 0x12d2027c0330106 0x1ae30d821904a2 0x246054825105ed))) (q (q (w 0x18a401380f90169 0x2c601180a904a2 0x20c02c83d700d5 0x2fc094818d00fa) (w 0x13a02cc1db03ea 0xe2402680690122 0x89c074851c809b 0x1ca027c1db00b2)) (q (w 0x124402cc2c3014e 0x77408781ab018e 0x7c05f839b094e 0x53c2be807b078a) (w 0x7d200fc389009e 0x3a40a7851d01b2 0x9c05a80b700f6 0x1ac31483d7024a)))) (q (q (q (w 0x1400080a904a2 0x3a40ad4005803e 0x16200fc6430452 0x12440d781ab018e) (w 0x7743278503094e 0x3a40198229044e 0x3cc3a680410a3a 0x6c06d8009025a)) (q (w 0xd1c1c48419009e 0x7c05880f7000a 0xd941ab805d068e 0x1124026807506c6) (w 0x14102853a800b 0xec10380610ade 0x101c06580ae800b 0xc2c123841d00c6))) (q (q (w 0x1402e83470832 0x6e15a826a800b 0x3a002c0050ae5 0x161028005008a) (w 0x114a00fc04b0135 0x6640fb40338662 0xcac137403b87d6 0xd841af86b904ee)) (q (w 0x12e076829b0876 0x2dc01380290771 0x1c2a1404d8ca2 0x1660f68230809f) (w 0x4241f28107074d 0x1760f181b70366 0x18602a80050aa5 0xb52031c34d0d11)))))) (q (q (q (q (q (w 0xfd41834069857e 0x1ce1a2838680d7 0x1d61db86630769 0x2d204dc33d0705) (w 0xd3c30c40a7804e 0x1242057c2b901fa 0x122203fc07f010a 0x17ac39640b180fa)) (q (w 0x55c0a8822a816f 0x2fe1fe85e6817b 0xbf2063c3690595 0x1a1431f837304ae) (w 0xd7c2bf40c9858a 0x33e21683008197 0x34e1b9837504e1 0xb72017c02f0dbd))) (q (q (w 0xfbc069824306a6 0xc0c12d82fd05f2 0x28406b40d5858a 0xd4c06940a181aa) (w 0x35c2d780d281af 0xbec191807881a7 0x92400482f904ae 0x1e606982c501aa)) (q (w 0xb8406ac3ef05f5 0x1e606982c500f2 0xb1403c80d505c5 0x34c06a407981a6) (w 0x1e616280790506 0x7442da81e5041d 0x10ec238859702ee 0x1e2069c4e909a6)))) (q (q (q (w 0x2c203cc3030142 0x5740f440a18106 0xdac07040b183ae 0x15429340d5819a) (w 0xc3c00f40d78a4a 0x15fc0bb8596803f 0x16e07e805a81b3 0x13203ec07d0101)) (q (w 0x8b434c404d8786 0xaf416a827b016a 0xa4c26d40818b3e 0x1a6404085810006) (w 0x15e4386805c8103 0x9742a5853b040e 0x167c004823704ce 0x31403d808b0126))) (q (q (w 0x15401a80070e8e 0x14607d80510626 0x20202ec0550af1 0x9ec1ca803b0152) (w 0x10f40db81b30b3e 0x14bc0f180870bea 0x14402e80070a96 0x1d94103403b806a)) (q (w 0x146003803b0a76 0x1a5c0f881530eb5 0xec29d811b0e92 0x5242cb403b80a2) (w 0x154002855480a3 0xa4414785968103 0x24e1b5809a8117 0xc9204dc3490ced))))) (q (q (q (q (w 0xcf420e40c5819a 0x1bd437f40cd858e 0xd7c06c40db8792 0x2f605e86fe81b3) (w 0x9dc025832b01a6 0x195406c836106f6 0xc2c04d404b81da 0xde413c844e8137)) (q (w 0xfd405f40d38666 0x36610f82da817f 0x392062c36b0189 0xd241c140e1800a) (w 0x3ae1a285ae81cb 0x38423e862700b1 0xc0c06440598aee 0x8cc0fe847c8193))) (q (q (w 0x10b405b818f045e 0x3641ae80590ac2 0xd601a80e3042e 0x3aa02cc0310389) (w 0x5540db40b78616 0x157a06cc1e70dfe 0x1842ad40818102 0x32621680c880c3)) (q (w 0x118a075c3330e05 0x1be42ab40f383ba 0xa6a07ac52f0af2 0x14402140f983ca) (w 0x155c1b78561057a 0x1bc2b98427061a 0x16c2021c57906ae 0x10a028c53b082a)))) (q (q (q (w 0x444138404382d6 0x3dc06280fb80c6 0xfd40f185f1064e 0x16c42bc831107e2) (w 0x10c0c183110086 0x1bbc2a540438622 0xc44028804301fb 0x91c066801a8087)) (q (w 0x7600e853a8037 0x94a028c0bd0e1d 0x28c29d40bd8516 0x184c07886bc8147) (w 0x25429d40cd83c6 0x3c62f1853a812b 0x14ea07fc32b06f5 0x80429d40198032))) (q (q (w 0x42608a853a820f 0x14ea086c1bf0a75 0x70429d4115823e 0x4760de853a8233) (w 0x14ea04ec09d0a75 0x163c29d411f8372 0x27e04f853a8247 0x14ea047c08f0a75)) (q (w 0x26429d408d811a 0x49620d853a8133 0x14ea093c4210a75 0x46c29d4131833e) (w 0x4e6101853a8237 0x14ea09fc5fd0a75 0x179c29d414985fe 0x5362f6853a8297)))))))) (q (q (q (q (q (q (q (w 0x14ea0a7c1f10a75 0x5fc29d41538c02 0x55e166853a82ab 0x14ea0acc6610a75) (w 0x1a4c29d41218242 0x296052853a82b7 0x14ea0aec37f0a75 0x4ac29d41618eb6)) (q (w 0x58e3a4853a8257 0x14ea0b2c36d0a75 0x16e429d413b8276 0x5a62f4853a82cf) (w 0x14ea007c1a9001d 0xfac30140bf817e 0x36006800b05ae 0x5ae2ac806f0aa9))) (q (q (w 0x226044819d036d 0x1560b580550abd 0x4140bc818100c9 0x77c07c4065829e) (w 0x41601a854a81f3 0x4320b5c0c90aa5 0x16d2086c3ef07fe 0xb1c138417386c2)) (q (w 0x146028822682ef 0xcac0a8865502e5 0x3b4036822b0666 0x10ec0f185f10cd2) (w 0x3fe1ad80fe82a3 0x1c4a055c1dd0155 0x19ea0b6c16f02da 0x74004409d813a)))) (q (q (q (w 0x1aa41f7814f02ce 0x7626081310232 0x564004821d0981 0x29609880a50b8e) (w 0x22c1ec8365052d 0x58c0ed80328117 0x1c01d815f0a52 0x10ec11180a50a4a)) (q (w 0x1406b40338a66 0xfa019c2e90066 0x196201fc0ad0006 0x9bc02880f902de) (w 0x3bc15680ff09d2 0x4c409b40518876 0x71c094814e814b 0xec28a40d78262))) (q (q (w 0x54a07cc5170a3e 0xc43a681cb07de 0x4ea07fc13100b2 0x2ec00b810d02aa) (w 0x2200bc0e70132 0x2ec05f80ff0b8a 0x5e00b80e7012a 0x8204ac1310ce9)) (q (w 0xb94086821d0266 0xd2405181590b8e 0x861fe83ef0262 0x5940a98321029d) (w 0x149a04cc3ef0262 0xadc01c40338066 0x16c06f827101a2 0xfe406281c30062))))) (q (q (q (q (w 0x1d32018c05707fa 0xc40e2805b8082 0x58401980e901f2 0x39c21680210132) (w 0xe2010c42f002e 0x14c09180090b86 0xe60988115020e 0xae401c874d0231)) (q (w 0x8421780e701f2 0xe600b803301d2 0x56408e821d01ad 0x4c401c81270146) (w 0x144406740398042 0x4643a68115006e 0x8401c836f02ae 0x3b428c40218262))) (q (q (w 0x3bc29440378a26 0x19d4004403981d2 0x55c08c874d022a 0x159a04cc131085a) (w 0x5c04c803301da 0x61c31540218042 0x53c02980090292 0x1d3410d809f011e)) (q (w 0x3c400c81cb02aa 0xce0988569084e 0x643a6804102c1 0xcc076853101e2) (w 0xe401b802101ce 0x23c2874033802e 0x109c00c81cb013e 0x4c4074851f0033)))) (q (q (q (w 0x6429840378042 0x8400b8131006e 0x4540958008802f 0x7410e874d029e) (w 0xc403281648033 0x16c08c81c500b2 0x6402b80d5022e 0x5e0738033002e)) (q (w 0x15200cc109027d 0xc2c039401d8102 0xc632e805c8043 0x1b2019c17102d9) (w 0x93c04540378876 0x36042800c8073 0x6d2020c3890099 0x2e04180b50016))) (q (q (w 0x902026c3eb0201 0x1baa029c2d704f6 0x1242013c651004e 0x154202ac07f00d2) (w 0x14292405786de 0x1400e405b8a66 0x19a007c2e9001e 0x7140e582090812)) (q (w 0x2d200ec42b025e 0x56a014c029005a 0xf6c2d0402d8236 0xdc41384065841a) (w 0xc2c07240678126 0x1b6046814a80d3 0x6609281390031 0x44a027c04f0a81)))))) (q (q (q (q (q (w 0xb5c19780150e6a 0x94c0ba401585aa 0x52020c3890082 0x103c14e401583f6) (w 0x120421a4073885a 0x1d342fc407f8612 0x3dc1a180fa8103 0xcc42ab408386de)) (q (w 0x31c13840858af2 0x9c202fc30500be 0xd3c041408b818a 0x1cc03f4083860a) (w 0x10ca039c57701c6 0xc24212807300d6 0xfc4173406b8aee 0x4e23e801280e7))) (q (q (w 0x155a03fc1eb0aed 0x1ac2b0805d03d6 0xc5c066406b8aee 0x41407a80850aee) (w 0x1fc03584490ace 0xcb419a8184810b 0x1c9c21d81e30c26 0x31415a838106ae)) (q (w 0x1a441f883f50ade 0x15cc21383110866 0x21c309832700de 0x155c07e81e301ee) (w 0x2142bb806b00fe 0xc5434a852e80d7 0x214035852f0206 0x66c1bc406b8aee)))) (q (q (q (w 0x19fc0db406f86f6 0xbc1db407f88c6 0x83437d402f876a 0x9405c40338066) (w 0x2e401f80858166 0x4d4153403f8166 0x13cc1df81f90812 0x15cc2b08259025e)) (q (w 0x1f40388014811b 0x9400685d30332 0x3b404381d50172 0x2340078578802b) (w 0x2bc28e400f80d6 0xa64020407d8ace 0xf40cc81130712 0x12ac259803f015a))) (q (q (w 0x12f424d849309ca 0x2cc05c8085097e 0x3b403580ab01ba 0xf40438556807b) (w 0x41406482e90066 0x542ab403f801e 0x41417480c9007e 0x1ac0028560807f)) (q (w 0x1544043803c8083 0x1ac020803301c2 0x5600a85508067 0xd7c0a180c1012d) (w 0x104019801500ba 0xfc007810501da 0x1340088602802b 0x1c40294011810e))))) (q (q (q (q (w 0x12b424284dd00aa 0x4604380110952 0x21c01480270c51 0xf64129402780d6) (w 0xfa4017c02f02ea 0xc00080ad0016 0x12c425f84e50926 0xee2000c0ab028e)) (q (w 0xe014802b014e 0x44c1f481990922 0x12fc24784a90002 0x126405a40018156) (w 0x66408580030ba6 0x3a40d981b707d2 0x600080dd03c2 0x12c425f84e5005d))) (q (q (w 0x20c0b54003828e 0x138c27f400b802a 0xed4149807506ce 0x11bc23983e10882) (w 0xa014c3db041a 0xe2401380038e4e 0x21c000c0f30002 0x41417480290016)) (q (w 0x6a013c00f002a 0x2ac001401b8616 0x2f43a740038712 0x176425884e102ee) (w 0xc03d80a1081a 0x24011801b0aba 0xc2c061809b008e 0x41403580610aa2)))) (q (q (q (w 0x1600285568007 0xa2001c06b0006 0x1ac0828003000a 0x21c01480008007) (w 0x9c03080030076 0x3c00a810500d6 0x3401280108003 0xe04380b30172)) (q (w 0x2c00180e900f9 0x41e18015020a 0x1582000c00f00d6 0x15e4035800101c2) (w 0x1a401080668003 0xe07b847f0616 0x1600081510209 0x44403981770115))) (q (q (w 0x3dc1a4830b016e 0xbc405482548017 0x9b41b182c100ee 0x2e03d800a801b) (w 0x3e035803b0aae 0x139c27e800d066d 0x3c05580d90536 0x1bfc13f80370076)) (q (w 0x159c03581e30be2 0x360008005020a 0x16d41b1809109e1 0x3640db81d3021e) (w 0x9fc01c80650156 0x460f185f10dfe 0x34008800f0acd 0x360008105000a))))))) (q (q (q (q (q (w 0x10b407b806300bd 0x154402b800f860a 0x34043800b0023 0x156c03c85528017) (w 0x14043800b002b 0xdc03f400b801a 0x62c2e881b7072e 0x6e0f1808901b2)) (q (w 0x112421780030021 0x3400d806b043e 0x5400081050016 0x408280050036) (w 0x6297800b001a 0x16a001c36f001d 0x124000400580ba 0x50405880588003))) (q (q (w 0x1582005c12d027a 0x408a400d80ba 0x46000811e801f 0x4c200ac001024d) (w 0x40a4401b8002 0x8e00080f08043 0x53a012c0010299 0x40aa40278002)) (q (w 0xae00081568053 0x482017c00102b1 0x40ae40338002 0xe60008168806f) (w 0x23a01ec00102c1 0x408d403f8002 0x11e00080a48083 0x27200bc001002d)))) (q (q (q (w 0x408440498002 0x14e0008162809b 0x1b2016c0010059 0x400c40558002) (w 0x600080948033 0x6c019803f0011 0x14c020800b005a 0x76c01e80108017)) (q (w 0x2041048227009a 0x6c00080290392 0x462b0842d002e 0x442a080790a85) (w 0x24007874c8023 0x10b400d802b0392 0x9400440018002 0x1d34260400f8072))) (q (q (w 0x13d2007c019001e 0xf1c2ce836100a2 0x17ec00785790876 0x150c2ae855b002e) (w 0x4c00580110002 0x1340d14001801e 0x1b6401340118042 0x4600d84270022)) (q (w 0xdc00240018002 0x1142ac40058af2 0x15e402e80050a62 0x13ac03740058002) (w 0x36c069870f01d6 0x15fc2cb820b07b2 0x10ec1af83c30712 0x22009c00b0ade))))) (q (q (q (w 0x11c215801f00aa 0x1552004c0150ae6 0x5c00e835f0062 0x4c297800906be) (w 0x13c21b80488013 0x151c17483c3000e 0x1a3c2a440138016 0x24291801b0026)) (q (w 0x1600080050aee 0x2600d86a9005d 0x12a007c00f0af1 0x152c21d800106be) (w 0x7ac002c00f000a 0x4174800d0aae 0x3e0658000801b 0x3400782090045))) (q (w 0x512002c035000a 0x242a980070d1e 0x2c002801b0002 0x400885688003) (w 0xc2b04001800a 0x242ab40038002 0xc00085770076 0x10086)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2678316 : (runProg 5 (evenMask 217) (s2678316,get4 s2678316 0) p2678316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h44 h56 h58 h59 h64 h75 h78 h79 h81 h91 h92 h100 h116 h120 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u84 := (R (R (R Z4030 u20 20) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u63 := (R (R (R Z4164 u56 56) u120 120) u127 127)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2678316 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u78 Z1543 78),(R u121 Z2939 121),(R u1 Z3 1)⟩,⟨Z469,(R u101 Z1934 101),(R (R Z3314 u120 120) u127 127),Z469⟩,⟨(R u78 Z815 78),(R Z2222 u75 75),Z3756,(R u78 Z815 78)⟩,⟨(R u85 Z1167 85),Z2483,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1609,(R u121 Z2982 121),(R u65 Z71 65)⟩,⟨(R u78 Z503 78),(R u101 Z1987 101),Z3427,(R u78 Z503 78)⟩,⟨Z929,(R u37 Z2287 37),Z3923,Z929⟩,⟨(R u121 Z1268 121),Z2586,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1735 u33 33) u36 36),(R u63 (R u57 Z3117 57) 63),(R u84 Z173 84)⟩,⟨(R (R Z615 u75 75) u92 92),(R u57 Z2076 57),Z3525,(R (R Z615 u75 75) u92 92)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z2361,Z4068,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R Z1340 u92 92),Z2646,(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨Z400,(R u100 Z1853 100),Z3209,Z400⟩,⟨(R u79 (R Z772 u75 75) 79),Z2166,Z3644,(R u79 (R Z772 u75 75) 79)⟩,⟨(R u85 Z1107 85),(R u63 Z2390 63),(R (R Z4129 u56 56) u120 120),(R u85 Z1107 85)⟩,⟨Z1511,(R u57 Z2923 57),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1553,(R u121 Z2943 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z479,(R u101 Z1941 101),Z3319,Z479⟩,⟨Z883,(R u100 Z2257 100),Z3823,Z883⟩,⟨Z1182,(R u57 Z2490 57),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3039 121),(R u1 Z92 1)⟩,⟨Z521,Z2011,Z3488,Z521⟩,⟨(R u91 (R u84 Z967 84) 91),Z2330,Z3931,(R u91 (R u84 Z967 84) 91)⟩,⟨Z1288,(R Z2591 u116 116),Z1288,Z1288⟩⟩,⟨⟨(R u84 Z181 84),(R u100 Z1753 100),Z3158,(R u84 Z181 84)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u121 Z2100 121),Z3560,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1060 85),(R u78 Z2368 78),Z4072,(R u85 Z1060 85)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2771,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R (R u91 (R Z1390 u75 75) 91) u92 92)⟩⟩,⟨⟨Z406,(R (R u100 Z1869 100) u116 116),(R u63 Z3227 63),Z406⟩,⟨Z794,Z2170,Z3661,Z794⟩,⟨(R u85 Z1112 85),Z2409,Z4138,(R u85 Z1112 85)⟩,⟨(R Z1525 u14 14),(R u57 Z2927 57),(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u91 Z1580 91),(R u121 Z2974 121),(R u1 Z43 1)⟩,⟨(R u78 Z492 78),(R u37 Z1961 37),Z3325,(R u78 Z492 78)⟩,⟨(R (R Z904 u17 17) u20 20),(R u100 Z2266 100),Z3868,(R (R Z904 u17 17) u20 20)⟩,⟨(R u84 Z1220 84),Z2541,(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1655 u92 92),(R (R Z3100 u92 92) u116 116),(R u65 Z117 65)⟩,⟨Z566,(R u100 Z2042 100),Z3500,Z566⟩,⟨(R u84 Z972 84),Z2341,Z3937,(R u84 Z972 84)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2606,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z1785,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u78 Z702 78),Z2135,Z3609,(R u78 Z702 78)⟩,⟨(R u21 Z1080 21),Z2372,Z4114,(R u21 Z1080 21)⟩,⟨(R u21 Z1449 21),Z2796,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u1 Z421 1)⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3668,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1133 21),(R u79 Z2417 79),Z4146,(R u21 Z1133 21)⟩,⟨(R u78 Z1532 78),(R u121 Z2931 121),(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u79 Z1587 79),(R u121 Z2978 121),(R u65 Z65 65)⟩,⟨Z499,(R u37 Z1972 37),Z3351,Z499⟩,⟨(R u84 Z923 84),Z2272,Z3909,(R u84 Z923 84)⟩,⟨(R u57 Z1245 57),(R (R Z2562 u58 58) u178 178),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R Z139 u75 75),Z1729,Z3105,(R Z139 u75 75)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u100 Z2055 100),Z3517,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1016 84),(R Z2353 u14 14),Z4041,(R u84 Z1016 84)⟩,⟨(R Z1335 u92 92),(R (R Z2618 u59 59) u179 179),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1799 100),Z3205,(R u79 Z334 79)⟩,⟨(R u78 Z722 78),(R (R Z2142 u58 58) u170 170),Z3632,(R u78 Z722 78)⟩,⟨(R Z1102 u150 150),Z2383,Z4121,(R Z1102 u150 150)⟩,⟨Z1496,(R u63 Z2823 63),Z1496,Z1496⟩⟩,⟨⟨(R Z455 u75 75),(R u37 Z1908 37),Z3306,(R Z455 u75 75)⟩,⟨(R u79 Z809 79),(R Z2218 u75 75),Z3742,(R u79 Z809 79)⟩,⟨(R u85 Z1156 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4163 u56 56) u120 120),(R u85 Z1156 85)⟩,⟨Z1539,(R u121 Z2935 121),Z1539,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1544,(R u121 Z2940 121),(R u1 Z5 1)⟩,⟨Z473,(R u101 Z1936 101),(R (R Z3315 u120 120) u127 127),Z473⟩,⟨(R u78 Z816 78),(R u100 Z2251 100),Z3773,(R u78 Z816 78)⟩,⟨(R u85 Z1170 85),Z2484,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z88,Z1614,(R u121 Z3027 121),Z88⟩,⟨(R u78 Z504 78),(R u101 Z1988 101),Z3428,(R u78 Z504 78)⟩,⟨(R Z934 u81 81),(R u101 Z2311 101),Z3925,(R Z934 u81 81)⟩,⟨(R u121 Z1271 121),(R Z2588 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u84 Z175 84),(R u100 Z1749 100),(R u63 (R u57 Z3118 57) 63),(R u84 Z175 84)⟩,⟨(R (R Z616 u75 75) u92 92),(R u57 Z2080 57),Z3553,(R (R Z616 u75 75) u92 92)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u78 Z2365 78),Z4069,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R u91 Z1385 91),Z2649,(R u91 Z1385 91),(R u91 Z1385 91)⟩⟩,⟨⟨Z401,(R (R u100 Z1865 100) u116 116),Z3210,Z401⟩,⟨(R u79 (R Z773 u75 75) 79),Z2167,Z3645,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u85 Z1108 85),(R u63 Z2394 63),Z4133,(R u85 Z1108 85)⟩,⟨Z1513,(R u57 Z2924 57),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z1557 63),(R u121 Z2944 121),(R u1 Z38 1)⟩,⟨(R u78 Z486 78),Z1958,Z3321,(R u78 Z486 78)⟩,⟨Z900,(R u100 Z2260 100),Z3824,Z900⟩,⟨(R u84 Z1213 84),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 (R u91 Z3040 91) 121),(R u1 Z102 1)⟩,⟨(R (R Z533 u15 15) u27 27),Z2020,Z3491,(R (R Z533 u15 15) u27 27)⟩,⟨(R u84 Z968 84),Z2332,Z3932,(R u84 Z968 84)⟩,⟨Z1293,(R Z2593 u116 116),Z1293,Z1293⟩⟩,⟨⟨(R u100 Z182 100),(R Z1763 u97 97),Z3166,(R u100 Z182 100)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u121 Z2102 121),Z3561,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2369,(R (R Z4075 u56 56) u120 120),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u92 92),(R (R Z2774 u53 53) u56 56),(R (R u91 (R Z1391 u75 75) 91) u92 92),(R (R u91 (R Z1391 u75 75) 91) u92 92)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u100 Z1870 100) u116 116),(R u63 Z3231 63),(R u1 Z408 1)⟩,⟨Z795,Z2181,Z3663,Z795⟩,⟨Z1129,(R u79 Z2412 79),Z4139,Z1129⟩,⟨Z1527,(R u57 Z2928 57),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u79 Z1582 79),(R u121 Z2975 121),(R u1 Z44 1)⟩,⟨(R u78 Z496 78),(R u37 Z1969 37),Z3326,(R u78 Z496 78)⟩,⟨(R (R Z906 u17 17) u20 20),(R u100 Z2267 100),Z3895,(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1225 84),Z2547,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1657 u92 92),(R (R Z3102 u92 92) u116 116),(R u65 Z118 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2046,Z3501,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z979 91),Z2343,Z3938,(R u91 Z979 91)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2613,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1787 u33 33) u36 36),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u78 Z287 78)⟩,⟨(R u78 Z718 78),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3611,(R u78 Z718 78)⟩,⟨(R u21 Z1081 21),(R u78 Z2373 78),Z4115,(R u21 Z1081 21)⟩,⟨(R u21 Z1452 21),Z2797,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R Z429 u137 137),Z1905,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z429 u137 137)⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3670,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1140 21),(R u79 Z2421 79),(R (R Z4150 u56 56) u120 120),(R u21 Z1140 21)⟩,⟨Z1533,(R u121 Z2932 121),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u91 (R u79 Z1591 79) 91),(R u121 Z2979 121),(R u65 Z68 65)⟩,⟨Z500,(R u37 Z1974 37),Z3357,Z500⟩,⟨(R u84 Z924 84),(R u37 Z2278 37),Z3910,(R u84 Z924 84)⟩,⟨(R u57 Z1254 57),(R (R Z2563 u58 58) u178 178),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z141,Z1730,(R u63 (R u57 Z3106 57) 63),Z141⟩,⟨(R (R Z612 u75 75) u92 92),Z2064,Z3519,(R (R Z612 u75 75) u92 92)⟩,⟨(R u84 Z1021 84),(R Z2354 u14 14),(R (R Z4046 u56 56) u120 120),(R u84 Z1021 84)⟩,⟨(R Z1336 u92 92),(R Z2642 u116 116),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨(R u79 Z335 79),(R u100 Z1800 100),Z3206,(R u79 Z335 79)⟩,⟨(R u78 Z723 78),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3635,(R u78 Z723 78)⟩,⟨(R u85 Z1103 85),(R u63 Z2385 63),Z4124,(R u85 Z1103 85)⟩,⟨Z1500,(R u63 Z2824 63),Z1500,Z1500⟩⟩,⟨⟨Z459,(R u37 Z1910 37),Z3309,Z459⟩,⟨(R u79 Z810 79),(R Z2219 u75 75),Z3746,(R u79 Z810 79)⟩,⟨(R u85 Z1157 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4165,(R u85 Z1157 85)⟩,⟨(R u78 Z1540 78),(R u121 Z2936 121),(R u78 Z1540 78),(R u78 Z1540 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u78 Z1545 78),(R u121 Z2941 121),(R u1 Z9 1)⟩,⟨Z474,(R u101 Z1937 101),Z3317,Z474⟩,⟨(R u78 Z818 78),(R u100 Z2254 100),Z3810,(R u78 Z818 78)⟩,⟨(R u85 Z1171 85),Z2485,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3028 121),(R u1 Z90 1)⟩,⟨Z505,(R u101 Z1996 101),Z3430,Z505⟩,⟨Z936,Z2325,Z3929,Z936⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2589 u116 116),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u100 Z176 100),(R u100 Z1750 100),(R u121 Z3137 121),(R u100 Z176 100)⟩,⟨(R Z617 u92 92),(R u121 Z2093 121),Z3555,(R Z617 u92 92)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z2366,Z4070,(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u92 92),Z2753,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R (R u91 (R Z1388 u75 75) 91) u92 92)⟩⟩,⟨⟨Z404,(R (R u100 Z1867 100) u116 116),(R u63 Z3225 63),Z404⟩,⟨(R u79 (R Z775 u75 75) 79),Z2168,Z3649,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u85 Z1109 85),(R u63 Z2399 63),Z4134,(R u85 Z1109 85)⟩,⟨Z1515,(R u57 Z2925 57),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z1562 63),(R u121 Z2945 121),(R u1 Z39 1)⟩,⟨Z488,(R u37 Z1959 37),Z3322,Z488⟩,⟨Z901,(R u100 Z2263 100),Z3854,Z901⟩,⟨(R u84 Z1214 84),(R u121 Z2516 121),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨(R u1 Z103 1),Z1641,(R u121 (R u91 Z3041 91) 121),(R u1 Z103 1)⟩,⟨(R (R Z538 u15 15) u27 27),Z2026,Z3495,(R (R Z538 u15 15) u27 27)⟩,⟨(R u91 (R u84 Z970 84) 91),Z2335,Z3933,(R u91 (R u84 Z970 84) 91)⟩,⟨Z1296,Z2594,Z1296,Z1296⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z1765,Z3167,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u121 Z2106 121),Z3603,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1076,(R u78 Z2370 78),Z4076,Z1076⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u92 92),(R (R Z2776 u53 53) u56 56),(R (R u91 (R Z1392 u75 75) 91) u92 92),(R (R u91 (R Z1392 u75 75) 91) u92 92)⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1879 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u1 Z414 1)⟩,⟨Z796,Z2185,Z3665,Z796⟩,⟨(R u21 Z1130 21),Z2413,Z4141,(R u21 Z1130 21)⟩,⟨(R u78 Z1529 78),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z1529 78),(R u78 Z1529 78)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1584 91),(R u121 Z2976 121),(R u1 Z45 1)⟩,⟨(R u78 Z497 78),(R u37 Z1970 37),Z3327,(R u78 Z497 78)⟩,⟨(R u84 Z920 84),Z2268,Z3907,(R u84 Z920 84)⟩,⟨Z1235,Z2557,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z126 65),(R Z1658 u92 92),(R (R Z3103 u92 92) u116 116),(R u65 Z126 65)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u100 Z2048 100),Z3505,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z980 91),Z2346,Z4035,(R u91 Z980 91)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1788 u33 33) u36 36),Z3199,(R Z296 u69 69)⟩,⟨(R u78 Z720 78),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3612,(R u78 Z720 78)⟩,⟨(R u21 Z1083 21),(R u78 Z2374 78),Z4117,(R u21 Z1083 21)⟩,⟨(R u21 Z1458 21),(R (R Z2802 u117 117) u120 120),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1906 37),Z3302,(R u65 Z437 65)⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3689,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1142 21),(R u79 Z2426 79),Z4152,(R u21 Z1142 21)⟩,⟨(R u78 Z1536 78),(R u121 Z2933 121),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u91 (R u79 Z1596 79) 91),(R u121 Z2980 121),(R u65 Z69 65)⟩,⟨Z501,(R Z1983 u167 167),Z3359,Z501⟩,⟨(R u84 Z925 84),(R u37 Z2281 37),(R (R Z3914 u56 56) u120 120),(R u84 Z925 84)⟩,⟨(R (R Z1256 u17 17) u27 27),(R (R Z2565 u58 58) u178 178),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨Z152,Z1732,(R u57 Z3111 57),Z152⟩,⟨(R Z613 u75 75),(R u57 Z2067 57),Z3521,(R Z613 u75 75)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z2356,Z4047,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R Z1337 u92 92),(R Z2644 u116 116),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R u79 Z343 79),(R u100 Z1801 100),Z3207,(R u79 Z343 79)⟩,⟨(R u79 Z766 79),Z2164,Z3639,(R u79 Z766 79)⟩,⟨(R u85 Z1104 85),Z2387,Z4125,(R u85 Z1104 85)⟩,⟨Z1501,(R (R Z2829 u53 53) u56 56),Z1501,Z1501⟩⟩,⟨⟨Z462,(R u37 Z1911 37),(R (R Z3311 u120 120) u127 127),Z462⟩,⟨(R u79 Z812 79),(R Z2220 u75 75),Z3749,(R u79 Z812 79)⟩,⟨(R u85 Z1159 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1541,(R u121 Z2937 121),Z1541,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u78 Z1546 78),(R u121 Z2942 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z475,(R u101 Z1940 101),Z3318,Z475⟩,⟨(R u78 Z819 78),Z2255,Z3817,(R u78 Z819 78)⟩,⟨Z1180,Z2487,Z1180,Z1180⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 (R u91 Z3029 91) 121),(R u1 Z91 1)⟩,⟨Z516,(R u101 Z1998 101),Z3447,Z516⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),Z2329,Z3930,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2590 u116 116),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u100 Z1752 100),(R u121 Z3138 121),(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u121 Z2096 121),Z3557,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2367,Z4071,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R u91 Z1389 91) u92 92),Z2770,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩⟩,⟨⟨Z405,(R (R u100 Z1868 100) u116 116),(R u63 Z3226 63),Z405⟩,⟨Z777,Z2169,Z3651,Z777⟩,⟨(R u85 Z1111 85),(R Z2404 u15 15),(R (R Z4137 u56 56) u120 120),(R u85 Z1111 85)⟩,⟨Z1518,(R u57 Z2926 57),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1574 u15 15) u27 27),(R u121 Z2973 121),(R u1 Z42 1)⟩,⟨(R u78 Z491 78),(R u37 Z1960 37),Z3323,(R u78 Z491 78)⟩,⟨Z903,(R u100 Z2264 100),Z3866,Z903⟩,⟨(R u84 Z1219 84),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1653 u92 92),Z3052,(R u1 Z104 1)⟩,⟨Z565,(R (R Z2034 u36 36) u56 56),Z3496,Z565⟩,⟨(R u91 (R u84 Z971 84) 91),Z2340,(R (R Z3936 u56 56) u120 120),(R u91 (R u84 Z971 84) 91)⟩,⟨Z1305,Z2600,Z1305,Z1305⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1782,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u78 Z698 78),Z2117,Z3608,(R u78 Z698 78)⟩,⟨(R u21 Z1077 21),(R u78 Z2371 78),Z4077,(R u21 Z1077 21)⟩,⟨(R u91 (R Z1393 u75 75) 91),(R (R Z2777 u53 53) u56 56),(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩⟩,⟨⟨(R u1 Z420 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u1 Z420 1)⟩,⟨Z797,Z2188,Z3666,Z797⟩,⟨(R u21 Z1131 21),(R u79 Z2415 79),(R (R Z4144 u56 56) u120 120),(R u21 Z1131 21)⟩,⟨Z1530,(R u121 Z2930 121),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 (R u79 Z1585 79) 91),(R u121 Z2977 121),(R u65 Z64 65)⟩,⟨(R u78 Z498 78),(R u37 Z1971 37),Z3328,(R u78 Z498 78)⟩,⟨(R u84 Z922 84),(R u100 Z2269 100),Z3908,(R u84 Z922 84)⟩,⟨(R u57 Z1242 57),Z2560,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z130 65),Z1712,(R (R Z3104 u92 92) u116 116),(R u65 Z130 65)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2052,Z3506,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z982 91),(R Z2351 u14 14),Z4039,(R u91 Z982 91)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z331 79),(R u100 Z1796 100),Z3204,(R u79 Z331 79)⟩,⟨(R u78 Z721 78),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3613,(R u78 Z721 78)⟩,⟨(R u21 Z1085 21),Z2382,(R (R Z4120 u56 56) u120 120),(R u21 Z1085 21)⟩,⟨(R u85 Z1475 85),Z2806,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z441 65),(R u37 Z1907 37),Z3303,(R u65 Z441 65)⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3694,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1144 21),Z2435,(R (R Z4162 u56 56) u120 120),(R u21 Z1144 21)⟩,⟨(R u78 Z1538 78),(R u121 Z2934 121),(R u78 Z1538 78),(R u78 Z1538 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1606,(R u121 Z2981 121),(R u65 Z70 65)⟩,⟨(R u78 Z502 78),(R u101 Z1985 101),Z3425,(R u78 Z502 78)⟩,⟨Z926,(R u37 Z2284 37),Z3915,Z926⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2574,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z1734 u33 33) u36 36),(R u57 Z3112 57),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z614 u75 75) u92 92),(R u57 Z2074 57),Z3524,(R (R Z614 u75 75) u92 92)⟩,⟨(R (R u84 Z1038 84) u116 116),(R u78 Z2359 78),Z4048,(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1338 u92 92),(R Z2645 u116 116),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨(R Z349 u69 69),(R u100 Z1846 100),Z3208,(R Z349 u69 69)⟩,⟨(R u79 (R Z771 u75 75) 79),Z2165,Z3641,(R u79 (R Z771 u75 75) 79)⟩,⟨(R u85 Z1106 85),(R u63 Z2388 63),Z4126,(R u85 Z1106 85)⟩,⟨Z1504,(R (R (R Z2856 u117 117) u120 120) u127 127),Z1504,Z1504⟩⟩,⟨⟨Z463,(R u37 Z1913 37),(R (R Z3312 u120 120) u127 127),Z463⟩,⟨(R u79 Z813 79),(R Z2221 u75 75),Z3753,(R u79 Z813 79)⟩,⟨(R u85 Z1166 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u78 Z1542 78),(R u121 Z2938 121),(R u78 Z1542 78),(R u78 Z1542 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2678316 ok2678316)
