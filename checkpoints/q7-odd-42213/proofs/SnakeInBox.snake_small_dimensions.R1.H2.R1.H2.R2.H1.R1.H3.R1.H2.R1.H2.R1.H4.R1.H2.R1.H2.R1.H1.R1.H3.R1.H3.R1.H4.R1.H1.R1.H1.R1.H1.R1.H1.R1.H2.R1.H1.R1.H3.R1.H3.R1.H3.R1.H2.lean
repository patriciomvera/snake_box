import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10200834072) (lf 155655) (lf 155655)) (lf 1532067) (lf 5302181903) (lf 811059)) (node (node (lf 96216999387271) (lf 13087604776) (lf 96216999387271) (lf 96216999387271)) (lf 7084346957107568115856) (lf 16711950551) (lf 141304358904033)) (node (node (lf 14429642887) (lf 126458870415456) (lf 14429642887) (lf 14429642887)) (lf 35738222026781) (lf 59930162274341) (lf 3424553)) (node (lf 811043) (lf 1614019) (lf 132507057823917) (lf 3490145))) (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 7583965263) (lf 8389615707)) (node (node (lf 936845490254913676) (lf 125356405981236) (lf 936845490254913676) (lf 936845490254913676)) (lf 1387141674136010772) (lf 68725987057741) (lf 9482770506746634698944)) (node (node (lf 14698373275) (lf 16644882534) (lf 14698373275) (lf 14698373275)) (lf 106115557187765) (lf 1612345298024710182) (lf 3522869)) (node (lf 125905692598437) (lf 6912925767) (lf 69826572574767) (lf 3342701))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 1080987069898670284) (lf 1711436585126035516)) (node (node (lf 29139004497941) (lf 131954281152576) (lf 29139004497941) (lf 29139004497941)) (lf 11946737814) (lf 14832738461) (lf 3482023)) (node (node (lf 14966595739) (lf 139654889193596) (lf 14966595739) (lf 14966595739)) (lf 7084401006900703232156) (lf 136905372803303) (lf 3293511)) (node (lf 127005338443943) (lf 180325276237892) (lf 8855513644349823500462) (lf 3187075))) (node (node (node (lf 9887797121270329483268) (lf 15302156388) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751783081) (lf 1810629) (lf 1720444884832075838)) (node (node (lf 12147990677) (lf 2031683) (lf 12147990677) (lf 12147990677)) (lf 136902151184553) (lf 9371954918371161194702) (lf 3473689)) (node (lf 12953329817) (lf 175926223011888) (lf 1941739) (lf 3359063)) (node (lf 128105521225897) (lf 6241755205) (lf 141303419363561) (lf 83572547584016)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 14966989007) (lf 2056403)) (node (node (lf 13892706439) (lf 126455112319016) (lf 13892706439) (lf 13892706439)) (lf 3959857203) (lf 136354475983000) (lf 141304224751841)) (node (node (lf 1677910037) (lf 16644833376) (lf 1677910037) (lf 1677910037)) (lf 68723570860061) (lf 1603340847750348836) (lf 3244331)) (node (lf 1859747) (lf 1613893) (lf 139104127590605) (lf 3391845))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 62128917192781) (lf 17114833147)) (node (node (lf 1812127763) (lf 131953475846196) (lf 1812127763) (lf 1812127763)) (lf 846777897163571364) (lf 12839366271999406604316) (lf 3187075)) (node (node (lf 10478164998020038606868) (lf 16108052592) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139100906021045) (lf 128108608413863) (lf 3350935)) (node (lf 125906229502117) (lf 56630687883271) (lf 110621361574202983892762670) (lf 3342703))) (node (node (node (lf 891803995751956615) (lf 12080021539) (lf 891803995751956615) (lf 891803995751956615)) (lf 62125695688745) (lf 1080987069898653840) (lf 139105067180221)) (node (node (lf 10182836931262867980292) (lf 14362001475) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16711622837) (lf 140202833862875) (lf 3293453)) (node (lf 10403111055) (lf 9298010295745849426076) (lf 132506789388457) (lf 3457353)) (node (lf 15503581351) (lf 1679555) (lf 62129856946257) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 1925283) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607919) (lf 1761367) (lf 1153061709118554334)) (node (node (lf 47830433718291) (lf 17046683715) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 23623114832) (lf 3375389)) (node (lf 88521223381137) (lf 141300197630113) (lf 1941613) (lf 3490135)) (node (lf 1044936279962468516) (lf 14027432133) (lf 141303419347121) (lf 98965710602256)))) (node (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 16040714439) (lf 1728691)) (node (node (lf 114908697059469) (lf 16644374568) (lf 114908697059469) (lf 114908697059469)) (lf 12148170899) (lf 14967087323) (lf 141304224555201)) (node (node (lf 828750302635278484) (lf 15772450916) (lf 828750302635278484) (lf 828750302635278484)) (lf 35738221912093) (lf 1062977070778040516) (lf 3178801)) (node (lf 55528894308389) (lf 15369609413) (lf 8855504637150434525356) (lf 3359079))) (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 62128917192721) (lf 17114816699)) (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 14832853149) (lf 3252619)) (node (node (lf 103914654638229) (lf 16913358972) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472885) (lf 1071984270166999238) (lf 3473729)) (node (lf 8412490009117514285188) (lf 127007486173319) (lf 140203907735759) (lf 3457393))) (node (node (node (lf 2751668229) (lf 1597475) (lf 2751668229) (lf 2751668229)) (lf 35737416605713) (lf 1761491) (lf 1153060609606910172)) (node (node (lf 10537312403) (lf 15301640259) (lf 10537312403) (lf 10537312403)) (lf 12416524441) (lf 17114603743) (lf 3211543)) (node (lf 122056529363086) (lf 1432179870104240174) (lf 1080992019110461608) (lf 3195211)) (node (lf 1333091880732508196) (lf 1794255) (lf 1657386792662171696) (lf 3539325))) (node (node (node (lf 112710479093893) (lf 2031779) (lf 112710479093893) (lf 112710479093893)) (lf 132503030833321) (lf 188022327394326) (lf 140204511707358)) (node (node (lf 10268893331) (lf 126458199326806) (lf 10268893331) (lf 10268893331)) (lf 12685107379) (lf 141302345474257) (lf 3522845)) (node (lf 123708011454621) (lf 1153027620096835744) (lf 68727060930637) (lf 3178845)) (node (lf 876603) (lf 13758931085) (lf 8892402629997261095088) (lf 123154966773776)))) (node (node (node (node (lf 172037) (lf 15771828248) (lf 172037) (lf 172037)) (lf 15906250925) (lf 16040714383) (lf 16712016057)) (node (node (lf 936836693155233932) (lf 12080144436) (lf 936836693155233932) (lf 936836693155233932)) (lf 33538661834789) (lf 1810525) (lf 141303419248833)) (node (node (lf 10537361555) (lf 139653278580836) (lf 10537361555) (lf 10537361555)) (lf 68723570810925) (lf 1062977070777794724) (lf 3391797)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 69826572574823) (lf 3506535))) (node (node (node (lf 1543626759) (lf 10469859356) (lf 1543626759) (lf 1543626759)) (lf 11879702671) (lf 132506252353741) (lf 68726792364093)) (node (node (lf 15944596496403) (lf 125357211287616) (lf 15944596496403) (lf 15944596496403)) (lf 12349489318) (lf 15101304989) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 138554572243056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103915996946589) (lf 1071983720075411622) (lf 3178821)) (node (lf 56627600613383) (lf 1035945575395639430) (lf 140203773452463) (lf 3359091))) (node (node (node (lf 204817) (lf 14362632278) (lf 204817) (lf 204817)) (lf 62125695639569) (lf 14698569875) (lf 1153060608667254972)) (node (node (lf 99516071190661) (lf 1925187) (lf 99516071190661) (lf 99516071190661)) (lf 106115288703129) (lf 140202699579599) (lf 3326231)) (node (lf 10805813393) (lf 1441187619047702576) (lf 893035) (lf 3342667)) (node (lf 128105521160359) (lf 1053962173398220994) (lf 132507192107241) (lf 3441023))) (node (node (node (lf 918828891648401540) (lf 17046986878) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751733905) (lf 999917328870719638) (lf 141304359002305)) (node (node (lf 1237139) (lf 16644751446) (lf 1237139) (lf 1237139)) (lf 16845856923) (lf 6913040483) (lf 3309863)) (node (lf 1335331) (lf 565315) (lf 110016382146554406048989228) (lf 3375457)) (node (lf 1532077) (lf 1695823) (lf 1007715) (lf 16644177936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10939990040) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 7449731087) (lf 679987)) (node (node (lf 113809185431687) (lf 117659019165736) (lf 113809185431687) (lf 113809185431687)) (lf 8855301943827497320616) (lf 2040033) (lf 141304358904001)) (node (node (lf 1761431) (lf 15033262176) (lf 1761431) (lf 1761431)) (lf 68723839311931) (lf 1603340847750594628) (lf 3522857)) (node (lf 1351843) (lf 1630403) (lf 139104396091597) (lf 3514795))) (node (node (node (lf 4630683653) (lf 10469269532) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 62128917192783) (lf 8389615675)) (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (lf 103915996995733) (lf 53332555702301) (lf 9482770504547611443392)) (node (node (lf 981886983818403986) (lf 138553901154406) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187741) (lf 1612349146650951718) (lf 3277117)) (node (lf 99517145063557) (lf 5839052807) (lf 69826438291535) (lf 3211631))) (node (node (node (lf 11208417415) (lf 139648446742556) (lf 11208417415) (lf 11208417415)) (lf 1071953480082833550) (lf 1008921229322190992) (lf 141304224768221)) (node (node (lf 29138736029701) (lf 16644571200) (lf 29138736029701) (lf 29138736029701)) (lf 12953526453) (lf 16980353181) (lf 3514795)) (node (lf 10805764239) (lf 9298023808194401697964) (lf 132506789404841) (lf 3375433)) (node (lf 11342766215) (lf 745551) (lf 9372026984762365821102) (lf 3219847))) (node (node (node (lf 86321394720901) (lf 15435874339) (lf 86321394720901) (lf 86321394720901)) (lf 97318524493969) (lf 1810581) (lf 210015244730430)) (node (node (lf 12147925125) (lf 2031811) (lf 12147925125) (lf 12147925125)) (lf 136902151184537) (lf 1843297) (lf 3490073)) (node (lf 12953329809) (lf 106115557105825) (lf 1958123) (lf 3408215)) (node (lf 828759099802173604) (lf 7315497029) (lf 141303419363537) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 16040730831) (lf 2056371)) (node (node (lf 13892968591) (lf 11275165736) (lf 13892968591) (lf 13892968591)) (lf 3557187603) (lf 1794139) (lf 141304224751809)) (node (node (lf 153933305790484) (lf 138553498501216) (lf 153933305790484) (lf 153933305790484)) (lf 35738221977645) (lf 130307766132901) (lf 3260715)) (node (lf 1351717) (lf 6778626117) (lf 139104127590573) (lf 3424613))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 7584096337) (lf 16980599003)) (node (node (lf 5570224147) (lf 16644472884) (lf 5570224147) (lf 5570224147)) (lf 846777897163571348) (lf 12839492372788972978204) (lf 3195139)) (node (node (lf 103914386186389) (lf 2031723) (lf 103914386186389) (lf 103914386186389)) (lf 139100906021021) (lf 131407143526599) (lf 3375425)) (node (lf 125906229436549) (lf 98531217821735768159698950) (lf 140203907735783) (lf 3375473))) (node (node (node (lf 2751668231) (lf 12080930868) (lf 2751668231) (lf 2751668231)) (lf 62126769446959) (lf 1728595) (lf 141304224653533)) (node (node (lf 86321931657363) (lf 14362894422) (lf 86321931657363) (lf 86321931657363)) (lf 12953526441) (lf 15101321435) (lf 3244303)) (node (lf 14966546583) (lf 9298023808193998979228) (lf 136904835899561) (lf 3490121)) (node (lf 15503515783) (lf 1794253) (lf 62129856946225) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 16107044899) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849681) (lf 188022327492678) (lf 140754603163886)) (node (node (lf 47830433718279) (lf 17047249022) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 193520556802128) (lf 3391773)) (node (lf 106113677893785) (lf 869298094524989600) (lf 68727060930661) (lf 3539287)) (node (lf 1044936280432255142) (lf 15906513101) (lf 132507057660081) (lf 105562780467216)))) (node (node (node (node (lf 1597587) (lf 125354526933016) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 13893165199) (lf 137454121795762)) (node (node (lf 114910844559503) (lf 138549740404776) (lf 114910844559503) (lf 114910844559503)) (lf 1532083) (lf 14967070875) (lf 141303956250849)) (node (node (lf 1269787) (lf 131956697071716) (lf 1269787) (lf 1269787)) (lf 68723839311917) (lf 1062977070778040484) (lf 3244337)) (node (lf 55528088969221) (lf 13758931077) (lf 9298240007368015970476) (lf 3408231))) (node (node (node (lf 188423) (lf 123155772080156) (lf 188423) (lf 188423)) (lf 7449468967) (lf 132506252353743) (lf 16846119099)) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (lf 12416606375) (lf 139103053766813) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 17046683755) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557073053) (lf 1071984270166999206) (lf 3506497)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 140203907735727) (lf 3482023))) (node (node (node (lf 204805) (lf 1335363) (lf 204805) (lf 204805)) (lf 62126769446957) (lf 1794259) (lf 1153060609606910140)) (node (node (lf 12147925139) (lf 15302418532) (lf 12147925139) (lf 12147925139)) (lf 16711622825) (lf 140202699612375) (lf 3227927)) (node (lf 122056529330318) (lf 1432213954964701230) (lf 1117024664621465768) (lf 3244363)) (node (lf 97318121824421) (lf 1925327) (lf 13577312605488510795824) (lf 3359103))) (node (node (node (lf 112711552835717) (lf 16912449571) (lf 112711552835717) (lf 112711552835717)) (lf 106114751766673) (lf 14967038151) (lf 141304359002361)) (node (node (lf 10268893319) (lf 14362173526) (lf 10268893319) (lf 10268893319)) (lf 12685107355) (lf 17248821457) (lf 3309861)) (node (lf 106113677861009) (lf 1153027619828400288) (lf 68727060930605) (lf 3277149)) (node (lf 10994736881380318609442) (lf 15906611405) (lf 9445818464107209818288) (lf 126453501706256)))) (node (node (node (node (lf 303109) (lf 131951596797976) (lf 303109) (lf 303109)) (lf 12684992677) (lf 8781650092566125265038) (lf 140754200363192)) (node (node (lf 936845489248256140) (lf 13087703092) (lf 936845489248256140) (lf 936845489248256140)) (lf 1387141674136125476) (lf 68725987057755) (lf 9482770506747171700960)) (node (node (lf 12550643867) (lf 15435915366) (lf 12550643867) (lf 12550643867)) (lf 68723570810909) (lf 1892455) (lf 3424565)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 62129856897103) (lf 3539303))) (node (node (node (lf 2617434119) (lf 15771861020) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 123709085556881) (lf 1711436586065690716)) (node (node (lf 29138736029715) (lf 126456722931776) (lf 29138736029715) (lf 29138736029715)) (lf 12349489302) (lf 123709890863261) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 139654083887216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971885) (lf 132506789404901) (lf 3227973)) (node (lf 10846892702916925472774) (lf 5436399685) (lf 131407143362735) (lf 3391859))) (node (node (node (lf 335889) (lf 15033172003) (lf 335889) (lf 335889)) (lf 62126769446929) (lf 1810643) (lf 2089087)) (node (node (lf 10268876933) (lf 1597547) (lf 10268876933) (lf 10268876933)) (lf 136902151184565) (lf 14967038159) (lf 3375385)) (node (lf 12953329821) (lf 175926223028284) (lf 909419) (lf 3490125)) (node (lf 101716705222821) (lf 1679437) (lf 141303419363565) (lf 3473791))) (node (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607913) (lf 1843415) (lf 141304358969585)) (node (node (lf 14429642899) (lf 138552827412566) (lf 14429642899) (lf 14429642899)) (lf 1126003273486450842) (lf 15504023779) (lf 3326247)) (node (lf 303139) (lf 581699) (lf 110016824881924623630434348) (lf 3408225)) (node (lf 1925293) (lf 5436465223) (lf 1007699) (lf 138548129792016))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 12322920481182758518798) (lf 1666398938913718322)) (node (node (lf 11745239183) (lf 123156577386536) (lf 11745239183) (lf 11745239183)) (lf 8855234388183685070992) (lf 1843353) (lf 141304358772929)) (node (node (lf 14429642887) (lf 15772418144) (lf 14429642887) (lf 14429642887)) (lf 33539064504349) (lf 1603340847750594596) (lf 3162411)) (node (lf 1368227) (lf 1728707) (lf 139104396091565) (lf 3539297))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 6510223437) (lf 8523833435)) (node (node (lf 1543675923) (lf 12080472116) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 68725987057693) (lf 9482761497348356702400)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 131407277777095) (lf 3211583)) (node (lf 125906229469349) (lf 6912794631) (lf 69826438291503) (lf 3244399))) (node (node (node (lf 13355901063) (lf 11274616867) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 1080978823360118928) (lf 141304224768189)) (node (node (lf 29139004465157) (lf 138551351017536) (lf 29139004465157) (lf 29139004465157)) (lf 12416622761) (lf 139103053652125) (lf 3547567)) (node (lf 14966595735) (lf 9298023808194401697948) (lf 136904835915945) (lf 3408201)) (node (lf 15503532199) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 3375485))) (node (node (node (lf 95117487743109) (lf 15436374118) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849705) (lf 1613973) (lf 210015244632126)) (node (node (lf 6641530511650192507012) (lf 16912449603) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614182553) (lf 193520556802128) (lf 3522841)) (node (lf 15100813457) (lf 141300197728433) (lf 1925347) (lf 3424599)) (node (lf 8560118009301034123428) (lf 7315628109) (lf 141303419363505) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 14027448463) (lf 1859795)) (node (node (lf 927837190414786694) (lf 15771959336) (lf 927837190414786694) (lf 927837190414786694)) (lf 11289668610479358230546) (lf 6241869907) (lf 141304224686305)) (node (node (lf 12416393365) (lf 139653010145376) (lf 12416393365) (lf 12416393365)) (lf 35738221977629) (lf 128108474179749) (lf 3309867)) (node (lf 29140078370853) (lf 6778560517) (lf 130307497500845) (lf 3457381))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 6510223377) (lf 16980598971)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 828761849185206420) (lf 15101305051) (lf 3219847)) (node (node (lf 121506572230797) (lf 2031851) (lf 121506572230797) (lf 121506572230797)) (lf 106115557138605) (lf 127008828350631) (lf 3408193)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 132507192058063) (lf 3408241))) (node (node (node (lf 204807) (lf 12885426211) (lf 204807) (lf 204807)) (lf 35737416605737) (lf 6107619411) (lf 141304224653501)) (node (node (lf 10268876947) (lf 15033172035) (lf 10268876947) (lf 10268876947)) (lf 12953526425) (lf 140202833862863) (lf 3178773)) (node (lf 87971266216078) (lf 69823350956091) (lf 136905372803241) (lf 3539273)) (node (lf 8486285992611741450374) (lf 1925325) (lf 62129722499121) (lf 3473789))) (node (node (node (lf 112711552868493) (lf 16107462768) (lf 112711552868493) (lf 112711552868493)) (lf 106114751766697) (lf 188022327492630) (lf 140754603163870)) (node (node (lf 1252013892092182534) (lf 123159664394326) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 4228341811) (lf 17248821471) (lf 3440925)) (node (lf 106113677893777) (lf 1153027620096901296) (lf 62129722662989) (lf 3359067)) (node (lf 1044936280432255140) (lf 14027432077) (lf 9445818464107210014928) (lf 13087408144)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 16040845519) (lf 17249018089)) (node (node (lf 97317584773261) (lf 139649252048936) (lf 97317584773261) (lf 97317584773261)) (lf 1466515) (lf 16846119067) (lf 141303956250817)) (node (node (lf 50029725442067) (lf 16644866148) (lf 50029725442067) (lf 50029725442067)) (lf 68723839311901) (lf 1044961022799544484) (lf 3309875)) (node (lf 29140078338053) (lf 125907840311429) (lf 9298226494919463764140) (lf 3424615))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (lf 7449600047) (lf 123709085573265) (lf 9372081034554964132026)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416508055) (lf 15101305037) (lf 3293443)) (node (node (lf 8117414157133615939732) (lf 17047576702) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472877) (lf 1044962122311188646) (lf 3522881)) (node (lf 1368103) (lf 963883583311200390) (lf 132507191861423) (lf 3506545))) (node (node (node (lf 335877) (lf 1597603) (lf 335877) (lf 335877)) (lf 35737416572945) (lf 1728659) (lf 1153060609606779068)) (node (node (lf 86321931657349) (lf 15435874371) (lf 86321931657349) (lf 86321931657349)) (lf 16711622809) (lf 14967070935) (lf 3277079)) (node (lf 122056126677134) (lf 1581121) (lf 1117024664621449384) (lf 3260747)) (node (lf 101716168335525) (lf 1794243) (lf 1657386792661942320) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 16912769148) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607917) (lf 14967038103) (lf 141304359002353)) (node (node (lf 1253527) (lf 15772336214) (lf 1253527) (lf 1253527)) (lf 16845873339) (lf 9445746397716005126304) (lf 3211559)) (node (lf 123708011454609) (lf 9445602263833815416992) (lf 68726792429645) (lf 3293533)) (node (lf 1433773) (lf 15906480269) (lf 9445818464106941382832) (lf 15771762704)))) (node (node (node (node (lf 565253) (lf 16644243480) (lf 565253) (lf 565253)) (lf 11611185293) (lf 1712209) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 117659824472116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136125460) (lf 53332555816989) (lf 9482770506747171700928)) (node (node (lf 14698127515) (lf 15772467302) (lf 14698127515) (lf 14698127515)) (lf 68723570745373) (lf 1612349146651181126) (lf 3473717)) (node (lf 99517413531813) (lf 5839118407) (lf 62129856897071) (lf 3178861))) (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 132505178579089) (lf 1711436586065690684)) (node (node (lf 29139004465171) (lf 12885778496) (lf 29139004465171) (lf 29139004465171)) (lf 101167016493206) (lf 139103322218653) (lf 3416479)) (node (node (lf 10805797015) (lf 16913465468) (lf 10805797015) (lf 10805797015)) (lf 139100905971869) (lf 136904835916005) (lf 3293509)) (node (lf 10847144907794593103878) (lf 663623) (lf 140203773255855) (lf 3252619))) (node (node (node (lf 335897) (lf 15033720928) (lf 335897) (lf 335897)) (lf 91880723694654925561987088) (lf 1728709) (lf 69827243663423)) (node (node (lf 12147957909) (lf 16107044931) (lf 12147957909) (lf 12147957909)) (lf 136901614280873) (lf 17114587351) (lf 3408153)) (node (lf 15100813469) (lf 1441187619047702576) (lf 876643) (lf 3359055)) (node (lf 128104984289445) (lf 6241787981) (lf 132507192107217) (lf 3506559))) (node (node (node (lf 1215997189231337478) (lf 105564391079976) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 132503030800529) (lf 2040023) (lf 141304358969569)) (node (node (lf 14429642899) (lf 139652339056726) (lf 14429642899) (lf 14429642899)) (lf 1548349) (lf 8634112179769926238370) (lf 3375401)) (node (lf 319523) (lf 680003) (lf 139104396091621) (lf 3440993)) (node (lf 1532079) (lf 7449747535) (lf 1007667) (lf 139647641436176))))) (node (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 14027448519) (lf 2056419)) (node (node (lf 13892722831) (lf 125355600674856) (lf 13892722831) (lf 13892722831)) (lf 1466419) (lf 2039961) (lf 141304224751857)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 1603336999258325028) (lf 3195179)) (node (lf 1466531) (lf 1859779) (lf 132507057627309) (lf 3375461))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 7583965261) (lf 8523833403)) (node (node (lf 3422724115) (lf 15772057652) (lf 3422724115) (lf 3422724115)) (lf 101716973625493) (lf 68725718491165) (lf 3162371)) (node (node (lf 10478020865789331144716) (lf 16107044971) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 103916399665309) (lf 131407277777063) (lf 3277119)) (node (lf 125905424130181) (lf 56630687948871) (lf 110620845065368920025317422) (lf 3285391))) (node (node (node (lf 13356032135) (lf 11275624488) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 1080987069898670224) (lf 139105067180253)) (node (node (lf 10182728842672787832836) (lf 139650862661696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12416622745) (lf 9298167940976811278492) (lf 3383707)) (node (lf 14966595727) (lf 9298023808194401632412) (lf 136905372803301) (lf 3424585)) (node (lf 127004935774343) (lf 1695949) (lf 1974385) (lf 3391869))) (node (node (node (lf 112709673787525) (lf 1335403) (lf 112709673787525) (lf 112709673787525)) (lf 106114751783057) (lf 120960373522580) (lf 141304358887647)) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (lf 9150449853405299277976) (lf 23623114844) (lf 3195163)) (node (lf 15101075617) (lf 141300197695665) (lf 2056427) (lf 3473751)) (node (lf 1044931881915957412) (lf 100344827939109294114897932) (lf 141303419347177) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 117657945423896) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 14966972615) (lf 1859763)) (node (node (lf 5436219409) (lf 131952670539816) (lf 5436219409) (lf 5436219409)) (lf 1482931) (lf 12765696388745191374874) (lf 141304224686273)) (node (node (lf 12416458905) (lf 126459138850916) (lf 12416458905) (lf 12416458905)) (lf 68723839311925) (lf 130307497435301) (lf 3326251)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 139104127393965) (lf 3539301))) (node (node (node (lf 882795696851353733) (lf 13087506460) (lf 882795696851353733) (lf 882795696851353733)) (lf 7449485359) (lf 7583965201) (lf 17114816731)) (node (node (lf 10403094675) (lf 139650057355316) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 16980353243) (lf 3227907)) (node (node (lf 88521223348365) (lf 16912449643) (lf 88521223348365) (lf 88521223348365)) (lf 106115557138589) (lf 131407143297191) (lf 3440961)) (node (lf 8412526040113757855906) (lf 118211393151111) (lf 132507192058031) (lf 3441009))) (node (node (node (lf 335879) (lf 12886237248) (lf 335879) (lf 335879)) (lf 62125695672361) (lf 5839151123) (lf 141304224522429)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 16711688377) (lf 15101321423) (lf 3277077)) (node (lf 122056529363094) (lf 69823350956079) (lf 1117024664621465828) (lf 3162443)) (node (lf 1384489) (lf 1695939) (lf 1657386792662171728) (lf 3506557))) (node (node (node (lf 95118293049477) (lf 2031651) (lf 95118293049477) (lf 95118293049477)) (lf 97318390276241) (lf 1540278906820018198) (lf 140754603065566)) (node (node (lf 1252047976952643590) (lf 125358687682646) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 4228341787) (lf 15101321377) (lf 3490077)) (node (lf 123705863938193) (lf 1153027620096901280) (lf 62129722662957) (lf 3490139)) (node (lf 483373) (lf 15906480325) (lf 9445818464107210014896) (lf 117657408552976)))) (node (node (node (node (lf 1089541) (lf 10201423896) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 14966972559) (lf 17249018041)) (node (node (lf 792721505079378060) (lf 105565196386356) (lf 792721505079378060) (lf 792721505079378060)) (lf 1482805) (lf 9224371956933029675162) (lf 141303956119745)) (node (node (lf 1270046982634954770) (lf 138553766936676) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 33538661785629) (lf 1062975421309026468) (lf 3375413)) (node (lf 55528894341157) (lf 15369543813) (lf 1957999) (lf 3457383))) (node (node (node (lf 581639) (lf 126454307012636) (lf 581639) (lf 581639)) (lf 11879702695) (lf 132505178595473) (lf 2072701)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (lf 12013854871) (lf 16980386013) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 16644964464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472861) (lf 1071984270166769830) (lf 3547567)) (node (lf 56628003282983) (lf 1035941177349128326) (lf 140203773452495) (lf 3539313))) (node (node (node (lf 2751668241) (lf 14362001443) (lf 2751668241) (lf 2751668241)) (lf 62126769446953) (lf 14698602707) (lf 1139548160517701820)) (node (node (lf 10537345173) (lf 15436636262) (lf 10537345173) (lf 10537345173)) (lf 106115288703145) (lf 17114587355) (lf 3293463)) (node (lf 10805813401) (lf 35738356260913) (lf 1925227) (lf 3293515)) (node (lf 128104984289447) (lf 1925339) (lf 1657386792527724592) (lf 3408255))) (node (node (node (lf 774704907479523460) (lf 17046683683) (lf 774704907479523460) (lf 774704907479523460)) (lf 132503030833297) (lf 14430036119) (lf 141304359002337)) (node (node (lf 10268893319) (lf 131955757547606) (lf 10268893319) (lf 10268893319)) (lf 12550824091) (lf 1859683) (lf 3227943)) (node (lf 8265006124671490523280) (lf 1597507) (lf 68726792429613) (lf 3318163)) (node (lf 1417379) (lf 8707854109071898083468) (lf 9445818463007429755056) (lf 131951059927056)))) (node (node (node (node (lf 2483134469) (lf 138548666662936) (lf 2483134469) (lf 2483134469)) (lf 15906218149) (lf 6510223439) (lf 8523849851)) (node (node (lf 936845490254913678) (lf 123157382692916) (lf 936845490254913678) (lf 936845490254913678)) (lf 1387137825643986964) (lf 68725718605853) (lf 9482770506747171569856)) (node (node (lf 14698111123) (lf 131956831289446) (lf 14698111123) (lf 14698111123)) (lf 95509714830349899919622172) (lf 1612349146651181094) (lf 3506485)) (node (lf 95119098552453) (lf 6912860231) (lf 69826572574799) (lf 3309933))) (node (node (node (lf 11208351879) (lf 16644276252) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 132506252353681) (lf 1711436586065559612)) (node (node (lf 15944596496389) (lf 15772155968) (lf 15944596496389) (lf 15944596496389)) (lf 12349390998) (lf 16980353229) (lf 3449251)) (node (node (lf 10805797007) (lf 17047683198) (lf 10805797007) (lf 10805797007)) (lf 139100905906333) (lf 128108608659625) (lf 3342661)) (node (lf 11745435815) (lf 663621) (lf 9372026984762366017742) (lf 3449251))) (node (node (node (lf 1155085) (lf 15301640227) (lf 1155085) (lf 1155085)) (lf 91882494582086001678942224) (lf 1728661) (lf 210015244730478)) (node (node (lf 10537312389) (lf 16107724912) (lf 10537312389) (lf 10537312389)) (lf 106115288604825) (lf 17114587343) (lf 3424537)) (node (lf 10805780625) (lf 175926223028272) (lf 1007723) (lf 3457359)) (node (lf 128105521160357) (lf 7315529805) (lf 132507192107185) (lf 3539327))) (node (node (node (lf 9731956871) (lf 11274838056) (lf 9731956871) (lf 9731956871)) (lf 132504104607889) (lf 1761433) (lf 141304358969537)) (node (node (lf 1237127) (lf 125359358771296) (lf 1237127) (lf 1237127)) (lf 35738222026805) (lf 1876069) (lf 3408169)) (node (lf 417827) (lf 811075) (lf 132507057823949) (lf 3473761)) (node (lf 1925295) (lf 7449731143) (lf 811091) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa4a1c3a108d5 0x130c41f4945874e 0xbf41868657128f 0x1b7c3df877c9293) (w 0xaea4a6c4e71297 0x187c331494f851e 0x254e2fd866292a3 0x1eb44aac7c90f11)) (q (w 0x1b1c3b0847092af 0x1e24adc6db12b3 0xb64155407987e2 0x257e3ea876092bb) (w 0x1f243e349618e86 0x18ec4b2c77b12c7 0x12844b4c4e712cf 0x904046496b8aea))) (q (q (w 0x25be307853292db 0x1b6a4b8c5990cc1 0xf624b9c46d12be 0x11b24bac4cf0996) (w 0x18a432849778c06 0x25ee3ea87d292f3 0x18ec4bec9630f59 0x30414e497f8b9e)) (q (w 0x260e301830d1303 0x261614a82930245 0xb9646182e510f9 0x22bc4c3c67312f1) (w 0x22da4c4c8ab115a 0x23124c5c68b0d12 0x262e4c5890b0d2e 0x1baa4c6c4f90a39)))) (q (q (q (w 0x263e3bd86eb8f92 0x264631486790ca9 0x264e48481671185 0x1bb638d87bf0dd9) (w 0xb924cac7c90e59 0x19cc46242e385c6 0x1a2c46349978cfe 0x1d424ccc9971282)) (q (w 0xb7c448499b8f86 0x1952171c2e505c6 0x1f543bc42e58c52 0x13a44cfc7d3133b) (w 0x1b1c3dc86049343 0x268e3df871a8f73 0x24f449f86791185 0x1ecc3b349a59332))) (q (q (w 0x26743b049a78f2e 0x1e024d4c46b133b 0x26ae39987818f06 0x265438c49ad89d2) (w 0x2024170881c935f 0x197a4d8c2e3100a 0x26d623589b38bf6 0x194a4dbc7c90ef5)) (q (w 0x244410249b98c52 0x26ee0c1819d034a 0x1b9a4dec7d50e55 0x1b4407646e78f86) (w 0x27060ab814c937f 0x8124e1c19d0409 0x197c1a949c584da 0x1eaa4e3c5fd0512))))) (q (q (q (q (w 0x272e3c889c98faa 0x1b5a4e6c57d0cb1 0x1b0c37746b78d6e 0x1b5e3bc84e88d87) (w 0x1ddc3ab46ef8d8e 0x273e0f983c50e1a 0x274606982910555 0x26d24e9c0d30029)) (q (w 0xdca200c4010806 0x1aec387440382c2 0x70c15f470f83e6 0x275614a82ba936b) (w 0x19524ebc6010a0d 0x18b410249d9867a 0x1b4e3de86d293b7 0x1c6236cc6bb0db1))) (q (q (w 0x238c00a49dd8f92 0x160c32c48e390e2 0x1e0c38f49df898a 0x278e0df82be93c3) (w 0xd824f2c9bd0fa5 0x19cc30d49e7935e 0x60c0c281e893d3 0x27b62b4865893d7)) (q (w 0x198a3c8c7d50f21 0x184415e49ef8c4a 0x27ce315849693e3 0x1f4a386c70d03e5) (w 0x27d62ea89c99392 0x17da4fbc0e10555 0x54a4fcc58504e2 0xaf24fdc16709a2)))) (q (q (q (w 0x1f2a4fec185030e 0x18fc14e89a39346 0x27fe06084a50636 0x18fa500c7bf0f95) (w 0x38c4e94a039346 0x95c4f382a093a7 0x129431f4a058322 0xb541648806940f)) (q (w 0x282e395835a9413 0x1f1a506c5131025 0xfbc2c94995932a 0x284624984e0941f) (w 0x284e0a9814d081e 0x114c50ac6330c25 0x280e501829a942f 0x11aa50cc31b094a))) (q (q (w 0xbe40aa4a1b8ec2 0xf144cd87a2943b 0x287e1a7899b8b4e 0x28863a183890781) (w 0x1f64511c7bf0ec9 0xd82513c46b144b 0x54c0ac87ff061a 0x112c50e86129453)) (q (w 0x1cac363876108d6 0x86410282811452 0x20642fa85ed048a 0x15a45064a1d86aa) (w 0x7442eb818b0322 0x1afc36087010f62 0x1d1a360c72f0e62 0x16c3f04a0d8f7e)))))) (q (q (q (q (q (w 0x95c3608a291457 0x201450e881b0856 0xad416981c90566 0x1b060da81851412) (w 0x202250ec6290cd1 0x185c3608a29859e 0x28b63de86ae8d83 0x1b5a517c0030e12)) (q (w 0x14444094a318856 0xf042b4856b0712 0x1afc3e387470c76 0x1dec3be84a50d7a) (w 0x54c0ad84e90ffe 0x10ac3b0847101ce 0x202421586ef0c3e 0x145410f85928ddf))) (q (q (w 0x1bbc40f4a338a22 0x1b0430d88090d16 0xed42098407081e 0x11c297852d0706) (w 0x11f440785290736 0x28d619d82048ddf 0xac4308864f08cd 0x180c14f464f855a)) (q (w 0x1af43b0871908d6 0x74437e86ff0d8e 0xac0d64a378322 0x204c28885150b16) (w 0x2dc4e98807146e 0x28e6402839b0706 0x7443d787bf0e01 0x14542b4818b0bae)))) (q (q (q (w 0x12642334a3b8a22 0x11ac272844b147b 0x1b1c35f87610efa 0x201a51fc6fd0e02) (w 0x204c0c581910c9e 0x28d2327ca3b03a2 0x28ee1558a358652 0xe6c51c8a3f0c9d)) (q (w 0x14a402381b5030a 0x196c1aa86a10a5a 0x201412b84e30b8e 0x1afc3be84e88c9f) (w 0xe2451cc3c10e8e 0x10ac37781c50c9e 0x101c20786c10c36 0x14b41c183b50826))) (q (q (w 0x14a41cd80470a5e 0x28e2327c47d101e 0x126c27346ef8736 0x1e8c3568751078a) (w 0x254432f834f0b4e 0x202c40b877d0fb2 0x28b43a946ad8c3e 0x113405583c50006)) (q (w 0x11ac238804f00aa 0x109435686bf0eca 0x205c400839b0dde 0x169a055c80f1016) (w 0x187c4a8865f069e 0x5540ac89848ddf 0x39c516c2bb02a6 0x29062b4863c947f))))) (q (q (q (q (w 0x1afc3b28a3f08e1 0x109421686ad0fc2 0xf842724a43903e 0x1b1c35f87790d5a) (w 0x1f82356c7610eca 0x1ab402d8471147e 0x203c1cd80ab1486 0x1e0427440ab903e)) (q (w 0xf4405588048d5b 0xed4207841307f2 0x18d2055c0470706 0x714055476585f2) (w 0x206c34a86871012 0x1b0430d851b0c9e 0xed42098407081e 0x14b423e880f0706))) (q (q (w 0x14a41cd80470a5e 0x193e4b384e48157 0x182c33849678942 0x1af43e3863e947f) (w 0x29164b2863e9487 0x182c15d4a4789d6 0xab2525c6711493 0xe5c51949c39386)) (q (w 0xbf41548806949b 0x141431e818b0322 0x1eb435e87890f8e 0x52527c56b0bae) (w 0x204c5268a5181f2 0xadc4028257149e 0x17ec2ff8a4b038a 0x14a402381850706)))) (q (q (q (w 0x208440c852d0a5e 0x206c2158809103e 0x20645108a329497 0x28843638a1a9443) (w 0x14a41cd881b0856 0x1ef43a94a1b8a5a 0x293e2fc85049443 0x274c529c28f0559)) (q (w 0x7440c58191100e 0x175c3d786bf0e02 0x15ac0e2880504ae 0x10ac5258a1b1026) (w 0x19ec40f88091036 0x2ac41086730cfe 0x101c20786c10c36 0x203c1da83c70826))) (q (q (w 0x6141cd838308fa 0x14bc2948047036a 0x12cc24b40ab8a5a 0xcfc10246c1823a) (w 0x64428347018656 0x292e4cf86629437 0x2d235cc6bb0d71 0x17a450746bb8522)) (q (w 0x144c0f685150432 0x522f4c2dd034a 0xa4c30940cf819e 0x29564af87c4941f) (w 0x7423b4c7830ed1 0xa4c10241d18322 0x296630f863e94af 0x13a24dbc9b70e31))))))) (q (q (q (q (q (q (w 0x25942754a5b8856 0x139c4d5835a94bb 0x26a64d484e694bf 0xa74530c9af06b5) (w 0x299621584ea94c7 0x17b2522ca4509cd 0x139a533c5f50432 0x103c3374a69933a)) (q (w 0x11c1c1847d076a 0x18c41024a6b8a5e 0xd844ca863c94db 0x1744414a6f861e) (w 0x18f2539c1c514e3 0x104c0aa4a758ae6 0x112c309863505f2 0x1de4363876108d6))) (q (q (w 0x13a41e883d3081e 0xe6c1c1842b076a 0x257c3744a778c6e 0x129418d812908d6) (w 0x184c415844b0182 0x55408982f90236 0x101c2078a67040a 0x225c46083b50826)) (q (w 0x1ba61cd8383117e 0x46c3fb8a670409 0x9141b0489782b2 0x20a441e830f0bea) (w 0x139c21684a5112e 0x20a6395877909d2 0x11ac22587650c25 0x55441486c70ec2)))) (q (q (q (w 0xf441e98407081e 0x18dc1cd8383076a 0xed420984e31426 0xacc1648a770dd2) (w 0x6141c181c9056a 0x29cc167852d008e 0x1d2a374c5290a5e 0x172c31e474b8f06)) (q (w 0x20a60ac814e8ecb 0x1ba2372c6c50dc9 0x1ba653580ab08fa 0x13a244bc15b06e5) (w 0x1ba430d4a738862 0x56c1b746e98a52 0x1ac4357800294ef 0x29ee11b836c94f3))) (q (q (w 0x221a53ec4950169 0x46c0a74a7f80ba 0x2a0e38787a89503 0x2a1620e85690be1) (w 0x209a543c0e70215 0x295c15d4a8980ba 0xaa2545c1850392 0x1b143814a8d851e)) (q (w 0x2a3e0e082048e07 0x4da548c56b111d 0x1b143904a938236 0x28be51781f2952b) (w 0xf0254bc2c914a5 0x1c240f94a998856 0x2a762fc85029537 0x8123a9c7530789))))) (q (q (q (q (w 0xc9c1024a9f8642 0xbd44e143278672 0x223a4e1c5670c16 0x2a8e2158aa180ba) (w 0x1dfc3d8c7b30f61 0x2a9e27585d7154b 0x2aa6339867b1271 0x2aa44a086871275)) (q (w 0x8143168a0e9553 0x6142fa8a67046e 0x2aae08e849694cf 0x1b72556c62f09ae) (w 0x1d12557c7190f92 0x95c0e84ab192aa 0x2ad602e887c9567 0x1cd42eb86c50f6d))) (q (q (w 0x2ade01582aa8d8b 0x1d2255cc21b0555 0x18c09d47498f66 0x2af61648a8c9577) (w 0x17455fc0590fcd 0x2b0e164894e9583 0x198a562c58b0a25 0x1a9c0014ac78bfa)) (q (w 0x4640a746a78d52 0x2b2639683608d53 0x2af4155802b019d 0x33e14782c9064e) (w 0x11c2059c0b30c25 0x39c5614acb81ce 0x29b62b38a6c959b 0x33e0c281c9019d)))) (q (q (q (w 0x1b7a567c11d07b1 0x42c39786df8f7e 0x2b4e314866a95a3 0xed256ac2cf1169) (w 0x2b6623e8ad78706 0xd0256dc05d1129 0x1c041798add8446 0x184c22d86550ca2)) (q (w 0x169c1a68a8295bf 0x2a0e32f8663046a 0xed420385f51541 0x14a402384690706) (w 0xa570c0ab0a5e 0x1c2435886af00a6 0x81c02e884503e6 0x159c316855b040a))) (q (q (w 0x184c32f834d069e 0x17ec227895301d6 0x11ac238837d0896 0x28c436387610fa6) (w 0x614159852d0736 0x2b6c05585290c36 0x2b4c0558ae10d5f 0x2ac55a852f0392)) (q (w 0x2ac3578ab48d63 0x1abe29781c915a6 0x130c51b80c11079 0x2b1410c8a7f0cb2) (w 0xa0c45482150426 0x2b7c0aa4709848a 0x1c2451bca670c12 0x61415982b5036a)))))) (q (q (q (q (q (w 0x1b1c39583608e13 0x11ac32a876105fa 0x299c225860908b6 0x101c2078709111e) (w 0xe0c1da83d30826 0x91402384690736 0xd844de87608e13 0x2ac2968708937b)) (q (w 0x14a430d81c90592 0x1ac635786b10a5e 0x104c203840f146d 0x1ac445f88c1076a) (w 0xb2415a82b30d5e 0x14bc02381850706 0x724294861b0a5a 0x29c2357c1c508d2))) (q (q (w 0x2ac35781c508fa 0x1abe294861b059e 0x11c40738a2d157d 0x13a43bc86c70ec2) (w 0x7141cd805d0856 0xed4207841307a2 0x29c455080470706 0x1abc343861708fa)) (q (w 0x28e2357c1c50156 0x11f447e46b18856 0x6141478a3a8e13 0x184c22589a8945b) (w 0x86c252820505ea 0x33c54b82ab104e 0x6141cd8383051e 0x724446852d008e)))) (q (q (q (w 0x11c4e9847d1106 0x7144498383030a 0x224c37486170d5e 0x1452067c6af038a) (w 0x17406749d3872e 0xbd41a340cf8156 0x9145424a378446 0x1f141b084e90c7a)) (q (w 0x2b5a51cc72b0ef2 0x46409a4a3b808e 0x2a162fe863e94cf 0x1af438c87c7053a) (w 0x1294275877b157f 0x1b8c4f0829c95bf 0x1bc139809c93c3 0x3e408d8015040a))) (q (q (w 0x20c43f78a1302a2 0x2b8602381850706 0x814199806f0275 0x54400a811b01be) (w 0x26742744ae381f2 0x12645534ae588e2 0x23bc57182590ad6 0x2b94418888315c2)) (q (w 0x6141cd83830856 0x138c50980e7008e 0x101c1e981c9038a 0xe0c1da8413081e) (w 0x1bac36e4aa7808e 0x129418d810b0252 0x29345508aa70182 0x44c05880e7002a))))) (q (q (q (q (w 0x61427181511426 0xf1c0e2852d0a52 0xed4207841307a6 0x2a22058c0470706) (w 0x187c4d4860313fe 0xed42528a88876b 0x2c40ad8adb14e2 0xe6c33f869508fa)) (q (w 0x2c60e286af0156 0x21f41dac05d0155 0x224a058c0b1038a 0x2ac05889ff80ba) (w 0x224a058c1c50d5e 0x2a9e35781c5076a 0xa74301846f14e1 0x1b1c35e87610e32))) (q (q (w 0x39c08586db0dba 0xc3c1cd86171492 0x7140588aa708fa 0xe5c5284ae18156) (w 0x1745484a518706 0x18242338a5114fe 0x4e404a813494a3 0xbe417a82811512)) (q (w 0x19ec2f8863503f2 0x18f424c856914a2 0x18742b383550c7e 0x18d40fc8594812b) (w 0x16562b3867b0be2 0xe5c2ca8aa30781 0x11bc3f74a518712 0x9c14d809b0c06)))) (q (q (q (w 0x2a8c2ca85150316 0x119c24c84eb011e 0x91407c801514a2 0x1d143bd871b06c2) (w 0x1af435f87610e5a 0x1f143e387cb0d8e 0xe6c1c180e7012a 0x2922047c609061e)) (q (w 0x2b8405b808f0c2e 0xf1c1e88413080e 0x14a402381851476 0x714357852d0a5e) (w 0x2c455380ab0392 0x19c4350408f88fa 0x246204ac35509c6 0x22540c581910a2a))) (q (q (w 0x18f42fe861f0536 0xd8412285f10ad2 0xc3c38b872b0f8a 0xa7405b84668b2b) (w 0x139c301844b0932 0x1f1c3e4877b08d6 0x1af63e887370e42 0x18f435e83b51105)) (q (w 0xd8412285f10ad2 0x16543ea8761061e 0xd543508adb0c3e 0x101c1d684e30d5e) (w 0x14a4296852f0156 0x2a0a1dacaa70736 0x187c42288870aee 0x15a4288805d0ab2)))))))) (q (q (q (q (q (q (q (w 0x1cb43e487c70c7a 0x1f4c56d861f076a 0x1a842ca85c70faa 0x14bc29685290a36) (w 0x101c1fc86af09c6 0x2a9c18780ab06aa 0x292436e8a86876b 0x18fc3e386170f92)) (q (w 0x187404780c1094a 0x14bc1da867b012a 0xc3c055840f0d5e 0x1dec27343b5954e) (w 0x225450d89188b2b 0x2540c5867b0a26 0x17e430f85690536 0x18fc32085fd0c3a))) (q (q (w 0x1f2438c87890f8e 0x14bc29685290b2a 0x2a9c187840f0d5e 0x184a1dac3b50712) (w 0x1bba296c455052a 0x1f0c3ea87a30fa6 0xf1430f87511472 0x17443f888b112a)) (q (w 0x23c04a85c70cf6 0xed425284a10936 0x14a428d8aa7061e 0x103c1fc86af0a5e) (w 0x11344d4408f8156 0x2d21dac49b012b 0xa54207c0d10232 0x17443d459588aa)))) (q (q (q (w 0x33c055808f0d7b 0x23c05886bc811f 0x23e0e280cf0156 0x27fa058c1c510f9) (w 0x23c374861b05a6 0x2b6435780ab0a52 0x1102047c487008e 0x5a404b809f00d6)) (q (w 0x33e07381108157 0x27c04b83ed0881 0x1afe34385f48d5f 0x18ea363ca610535) (w 0xbdc30946e98ad6 0xc6431e42f785f2 0x109427242f98ae6 0x1c664ce84e48ddf))) (q (q (w 0x2321a1c2f30685 0x9541b0408d847a 0x1c6e18d882a84ab 0xd2a390c32d153d) (w 0x17421a2c34503f2 0x1684124865f1392 0x1d16241890a8697 0x29ac3b0c4831219)) (q (w 0xb2430d4789811e 0x53c2098ace8f8f 0x242e1c1897502a6 0x20424bac08f0ec1) (w 0x19f42438a3980ba 0x28ee047878912ea 0xd82528cad106c1 0x7144424a61862a))))) (q (q (q (q (w 0x1e244ba867d1476 0x1f543c34789811e 0x28ee300850492eb 0x17fc28e4a6b853e) (w 0x1c82548c46f14ff 0x2a7e1b9836f04ce 0x27a553c08b02a1 0x166432f4acf810a)) (q (w 0x1f4e4ba87d295a3 0x14d24bac9f50cbd 0x2b6629e89f589f6 0xdbc11d82150509) (w 0x28043c54ae186e6 0x2af2571c63d1403 0x81255bc28f156e 0x19b2573c3230666))) (q (q (w 0x11c15e4ae989a2 0x10442e14aeb808a 0x2bbe10e813a95db 0x2bc62d185a5139d) (w 0x14ca579c5ff0a41 0x1efc3d74af589f6 0x2be63d585d495ef 0xdcc1348ae706dd)) (q (w 0x2bf606e82ac95f7 0x25d23c5c7bf0f15 0x1ecc3cb49758c3e 0x2bfe2b5863c8f2f) (w 0x2c062cb839b0a71 0x2c0e33585270571 0xaaa3c6c7b30f19 0x2bdc3a34b0581ba)))) (q (q (q (w 0x2bde11b83728e8f 0xae2583c0850485 0x46c17d4b098392 0x2c361c485069617) (w 0x23da587c11b0269 0x25f42eb4b118742 0x181c3354b138c76 0x2c5e30782a8962b)) (q (w 0x1ea58cc60f0559 0x1ae40014b1b87ea 0x2c4e30f8b128d73 0x1c8258ec2190a2d) (w 0x2bdc15c4b1f84d2 0x2c861d0852295ef 0xd1a591c08502a5 0x6ac1564b2583fa))) (q (q (w 0x2ca62cb866a964f 0x19ac595c23f0571 0x27943324b2d8c52 0x2cc627c851e965f) (w 0x1cd255ccab90559 0xd761ae87358e6e 0x2cce15f823d02a5 0x28259ac237057d)) (q (w 0x13e42904b37887e 0x187432b4b398742 0x84c1414b3b8ad2 0xa3c5968a34967b) (w 0x2cfe536866a965b 0x2d0648f82590fe5 0xae25a1c16706e5 0x1efc3ca4b458086)))))) (q (q (q (q (q (w 0x1efe21787e08f2b 0x8125a3c23b14d9 0xd225a4c335064a 0x2b4a5a5c1f503fa) (w 0x19aa5a6cb490476 0x2cd41b94b4f8c16 0x19b42d98a6c966b 0x288439d4b518cde)) (q (w 0x3d415d473b878a 0x2c7c1b74a21851e 0x181c28b4b1f86e6 0x25b25aac65116a7) (w 0xa403c496d8832 0x23601f808c80f3 0x171231ac5670c69 0x158c2df45c58ac6))) (q (q (w 0x17062b185c08b7f 0x13f21dbc383076d 0xe041cc44fd870e 0x7360c281cc8733) (w 0x170a1dcc3830771 0x15842c845c38ac6 0x164e2b085928b23 0x6b20d8c1830361)) (q (w 0x60c0d941ad8306 0x6be0c181ae8367 0x253a51bc649146d 0xb1c5104b578586) (w 0x2bb62b18aec9443 0x15e22bdc5590af5 0x5f40dd45798ab2 0x6f60be81bc8377)))) (q (q (q (w 0xe3a146c17f0519 0xdec1d5438f86f2 0x16a62ad85a88757 0x66a2d3c55b0b4d) (w 0x3fc4da419b82f6 0x2ade1648ab6936b 0xdba485c15d1215 0xd945a64b5982c6)) (q (w 0x2bc62ad8af0969b 0xa35ac6b50005 0x1acc00146ab8d56 0x1ace38281f28007) (w 0x7ca382c70703e5 0x1c5414641f38e16 0x1c1e3a783c4851b 0xf12385c7510789))) (q (q (w 0x1d5c1e247158eaa 0xf163ac83c48e9f 0x10121f3c75b07cd 0x1d7c20247518eba) (w 0x1d563b6848e880b 0x1812247c76f091d 0x1f543a846058f76 0x1d563ea87548ea3)) (q (w 0x1012302c7c90c09 0x1e0c37144058f66 0xf9e3c183e68dc7 0x1bc2247c783091d) (w 0x1f0435946f18e6e 0x1c1e3e087068d67 0x1c12355c7c30d55 0x1f0c38547058f86))))) (q (q (q (q (w 0x1bde3de86f68e17 0x7ca001c7a70005 0x1e9c38a41f38f4e 0x1b263bb86c88e2b) (w 0x1d0239bc7770e79 0x1ddc3ba473d8eee 0x1ad63bb86b48e83 0x1bea3a7c7770e9d)) (q (w 0xf3c00a46fb8e52 0xe161c28014879f 0x521c0c3810029 0x236c00a472990a2) (w 0xdde1bb80148eaf 0x521c1c3830029 0xf2400a4387870e 0xf561ea80148793))) (q (q (w 0x523acc8810029 0x22cc00a475b91a6 0x1d7e47380148ebb 0x523b6c8eb0029) (w 0x232c00a476f91be 0x1dde46b80148eeb 0x523c1c80d0029 0x226c00a47a7919e)) (q (w 0x1eee3f680148f67 0xf6200ac82f0029 0x21541ec40138026 0x2600483d88f7b) (w 0x1ef2007c00f07b1 0x62427e43d990d2 0x1ca60bc872889fb 0xdda3abc8670ead)))) (q (q (q (w 0x6241c3437790a6 0x1ef616589b4870f 0x1d6a3acc8470eb1 0x213c3ae475b90c2) (w 0x1d7e43a875e8ebb 0x1dba3b6c8790ed9 0x21643ba476f90da 0x1dde43287768eeb)) (q (w 0x1e9a3c1c8030f05 0x212c3d947a790ba 0x1eee3f287ba8f67 0xafa00ac8250029) (w 0x152c2f447c19516 0x1f0e0c88a6a8bd3 0xa6a284c1910a11 0x28ba3e4c19113ae))) (q (q (w 0x63c3eac28b0512 0x1f223f2c2a1053a 0x238a3e4c9dd12aa 0x24b4004800f0026) (w 0x3dc07888e28fdb 0x209651d829a901b 0x1f443e58a950f16 0x20be0c8856b0c7a)) (q (w 0xd02428c1c50a69 0x19442fb862d04e2 0x214e2a4857d0cb2 0x164442ac2230ca9) (w 0x2ae41a382aa90c3 0x228a432c60b0c62 0xe8c53c48678742 0x21d62368471089e))))))) (q (q (q (q (q (q (w 0xe12440c1a30559 0x194244dc9f10386 0x8545a3486190c2 0x1c743c685049167) (w 0x644417829b0bf2 0x130c32c48cb8ad6 0x234e5a68372919f 0x195246bc9e70535)) (q (w 0xe2423348db8986 0x234e469836e91bf 0x20be41785fd1195 0x175a465c02b0551) (w 0xd8439887b10856 0x18ea473c2570ad6 0x25544b185050bf2 0x26d610f859091d7))) (q (q (w 0x196432a821913b5 0x6dc0dc8a2e93af 0x279e314866c93b7 0xaac015821f0361) (w 0x196432a860b0552 0x9cc1338204945f 0x108c21483c49477 0x29ae312865e8853)) (q (w 0x1742545c60b0cad 0x1b025a3c5590ab6 0x1b0631584d508ae 0x21c44968a3b0ff1) (w 0x2d6e3c284e8969b 0x1b5607780030da9 0x1fb25aec1030575 0x1fc0a94b5f89a6)))) (q (q (q (w 0xe00186ce96c3 0x20aa5b1c49d09cd 0x1ed25b2c7eb02b2 0xfcc32a4b678d5a) (w 0xfcc25787ec96d3 0x2dae31489b90caa 0x2db626d84d50fd9 0x14725b7c0b90d69)) (q (w 0x1d725b8c4f90b32 0x2dce004800f0026 0x279a280c5010bad 0x1a404b4b758cf2) (w 0x141442f4b7780fe 0x28f25bcc17b0302 0x15ac2814b7b816e 0xde41bf88d111ca))) (q (q (w 0x234630f8afe86ff 0x18fa2e6c5cd09d5 0x4044714b7d8c46 0x8bc3304b7f81f6) (w 0x8bc3324b81845a 0x19e44dc4b83845a 0x2e1e14782ae970b 0x1564383879d0af5)) (q (w 0x169c32f4b89841a 0x15ee106857a9717 0x2e3614782c30555 0xf125c7c6751439) (w 0x157428246d98db2 0xdb41968b509723 0x19025c9c6830586 0xc0644b958416))))) (q (q (q (q (w 0x32601e85208007 0x3225cbc3311719 0x8c283403b8076 0x32627c85028047) (w 0x12aa5ccc41f0ea5 0x1c5453c87730172 0x40c1604b9b8ea6 0xabc3058654973b)) (q (w 0x15ec38787a0973f 0x156c32f457b8ab2 0x189c3314ba18abe 0x16ac3374ba3869a) (w 0x2e9e27c803a974b 0x19425d4c45108cd 0x2eb63148bab8ad2 0x2ebe27483fd0cbd))) (q (q (w 0x18f25c8c5591721 0xb41c04a9d953a 0x2ece0e482c09763 0x24009800f0eb5) (w 0x2e561068b94976b 0x2ec25dbc5f9175d 0x22fc5b94bb18306 0x1e963d285a696e7)) (q (w 0x2725dcc6270cc1 0xb925ddc087086e 0x9d41b84bbd8cea 0x2efe341815b16a2) (w 0x2f063a7879f0af1 0x2f0e123824d0e19 0x2f162d781c90a65 0x1a0c5c9827516a1)))) (q (q (q (w 0x2400787749727 0x198a5e3c8f50026 0xd4a5e4c72b12f6 0x114423c43538e4e) (w 0x2f365e4835a9797 0x2e8c4e74bcf8602 0x1b7c397835a9747 0x2cbe597835e97a3)) (q (w 0x2f4e26284b30fd9 0x2d425eac62d0cad 0x3845c64bd78d06 0x12fc3f64bd9865e) (w 0x2f7631587ec97b7 0x8125efc5970cbd 0x18b429a8531047e 0x196432a85850c0e))) (q (q (w 0x131c0ac809897c3 0x2f8e1e88087086e 0x6c25f2c62d0ca5 0x2f9e1648a8d156e) (w 0x29125f4c5af0a6d 0x3c5d84beb8c3e 0x2fbe004839897db 0x26e25f8c9ab09cd)) (q (w 0x15ac2eb4bf38ce6 0x2fde203844097eb 0x8125fcc4a509cd 0xaa213ac27504d2) (w 0x525fdc1870306 0xd825fec0e101c6 0x34c5fe4995932a 0x13f62b284fc97fb)))))) (q (q (q (q (q (w 0x2fca465c8cb0555 0x1e042734bff96d2 0x139c4cf865e9803 0x301630f865e9807) (w 0x2cfe13b826b167d 0x301e2c184bf12f1 0x302613580850139 0x2f9a605c5b30cd5)) (q (w 0xaaa5f3c2c9165a 0x27da193c0e1064e 0x1fc04b49f785fa 0x194c10f8abc981b) (w 0x19cc3148b2d17ce 0x1e543974be78592 0x2cfe59f85f4981f 0x30461c585750a05))) (q (q (w 0xf02609c3ef0731 0x147260ac37b06f2 0x305e27483fd07f6 0x196c29887890a65) (w 0x3066187863c8f13 0x13a260dc4a512d1 0x143c2334c1d885a 0x307e07382be8a1f)) (q (w 0x187c4bf4c21836a 0x1704335497f8b32 0x30962be86509847 0xdbc192827506e5) (w 0x30a63d885ce984f 0x2b5a615c56b1539 0xc3c6154c2d880e 0x30be2fd846c9857)))) (q (q (q (w 0x2676273899d08d9 0x2d241b685df1709 0x29125c2cad30b66 0x19e44694c318bf6) (w 0x30ce33c8ad291a7 0x1472613c68f184d 0x13aa1cfc59b073e 0x30d62ea8aa5954a)) (q (w 0x30de52285fb1339 0x190261cc6830805 0x2ae40d84a5d94ba 0x162c32b4c3b855a) (w 0x30fe10c8656987b 0x250a620c96f0571 0x150430d4af395e6 0x14c404785329887))) (q (q (w 0x311e27d8512988b 0x186a624c95f08d9 0x13ec2884c4b8a8e 0x3fc3ac4c4d8a7a) (w 0x34c3ac4c4f81f2 0x72c56c4c5181c6 0xa3c5a28ac298a7 0x315e3438c4a98ab)) (q (w 0xae262cc3a108e1 0x7242dc8b4f969e 0x317602181cc98b7 0x225a62fc1b5057d) (w 0x2642630c3231476 0x1d62631c3370986 0xaec15c80ad0086 0x292e52584e698cb))))) (q (q (q (q (w 0x319e29e84fb1889 0x1ae2634c53d0c35 0xf1443a80e901d6 0x8641b64c6b8ea6) (w 0xe74200875098db 0x10064bd895f0b3e 0x11c43a8c9a70a39 0x30a62b48c2898df)) (q (w 0x173a638c9a70a41 0x27262cc8ad11392 0xdaa630cc6116b1 0x19b2639c1631476) (w 0x1e445484c758cfe 0x8dc0e64a9192be 0x31e627c850498ef 0x31ee0a2814b0265))) (q (q (w 0x31f624d844d1339 0x15c453289650c81 0x2e541b04c7f8942 0x13ec3094b958626) (w 0x320e187882e9903 0x19ba642c59718cd 0x9040a94c878b66 0x322e21f84f49913)) (q (w 0x16ac3344c8d8d1a 0x323e266866e8cd3 0x1962648c21f0359 0x16dc29c4c93866e) (w 0x325e19b8654992b 0x32662d884df0cdd 0x302a64dc4c30cad 0xb6c4654c0b8c52)))) (q (q (q (w 0xa743768128993b 0x327e16d82aa8ddb 0x2382650c67313cd 0x1e342834ca3890e) (w 0xfbc2c84ca58e3a 0x32a60808478994f 0x6b2655c57d0a25 0x2ac41bf4cad8b1a)) (q (w 0xdfe1bc837b0782 0x11e2558c2a50a25 0x12e427a43af875e 0x32c626884f4995f) (w 0x164a5f2c57d17c9 0x13ec28a4cb3844a 0x29d61898a74996b 0x175265bc2230b25))) (q (q (w 0xc3c14d4cb984ae 0x250c4b08c149977 0xf024b0c37d0856 0x26843324c15941a) (w 0x10f403580a0997b 0x330616d861a997f 0x1442661c6751815 0x7a2662c5151922)) (q (w 0x1cd41b04cc7838a 0x15f433a86509993 0x1a1c30d4ccb8c52 0x333e33b8978999b) (w 0xa1c14e4cd1896e 0x2e5e06e8b9699a7 0x3332636cc6d1371 0x8740d64cd58a82))))))))) (q (q (q (q (q (q (q (q (w 0xb140d28a5299af 0x165c51f82c094a7 0x28fe290851d036a 0x4ca66cc30f06b5) (w 0x170a25dc4bb00d6 0x9844e24cdb8476 0x16bc13285ee938b 0x6b266ec6590e02)) (q (w 0x144410d8cdf805a 0x1944303851319c3 0x338e343857d139a 0x147429082330375) (w 0x339e27d885099cb 0xa3c16480e10559 0x8143808bd499d3 0x3c009878297ab))) (q (q (w 0x1aea675c8190012 0xa72676c45501a6 0xc6c50347d58faa 0xc6431f4a078c3e) (w 0x339e29f8ce699df 0x33c612084190b81 0x32ea679c60b15ed 0x1c7a65dc17b02fe)) (q (w 0x269c2384c019802 0x291267ac3a11672 0xae267bc4a5062a 0x38c3944cf9838a) (w 0x2f465e8810a99f7 0x33ec62ac2c918a9 0xa3c15c4cfb815a 0x13f40594cfd8592)))) (q (q (q (w 0x6fc0e287291386 0x294c0d18cfd0086 0xaac0bc805d108a 0xa3c1648cfb152e) (w 0x11f442b40b39586 0x1ca6243880082f3 0x6040be83a10a41 0x2ce059872890af)) (q (w 0x15ac5bc8a010c75 0x38c44049c390be 0x2ce059886e9103 0x2bd2500cb0d08cd) (w 0x26cc2364a538392 0x2bd630882ac9367 0x211267dc5ab15a5 0x19ec30d4cfd80ba))) (q (q (w 0x19c4304847899ff 0x340e30f8ad09a03 0x197c5688c8510c5 0x330633f8cc09a0b) (w 0x13aa683c42b0ba9 0x7045f44d09894a 0x342e2088ad697d3 0x121c4374d0d8a66)) (q (w 0x13944cf8d049a1f 0x165c2e7499f9386 0x218c3ed8c670f62 0x18e45bc89c91a0a) (w 0x21ac43b842b133e 0x29da4cfc6950cfe 0x120c42d899f05fa 0xa7c14d80c11046))))) (q (q (q (q (w 0x21244aa89dd02f6 0x21aa4cfc17f0166 0x153442f8b790ad6 0x32ec42449c38a96) (w 0x267c42649c98166 0x21424cfc9dd1392 0x267c4374cbb9a1a 0x21ba4cfcd0f1002)) (q (w 0x2724426899f059e 0x27744e4499f93ba 0x121c02e88009393 0x186a4e1c9c3108a) (w 0x19fc4e18d11859e 0x187c43b89c9109a 0x267e4cf886f12aa 0x21bc4e1c2d319f9))) (q (q (w 0x272468788009393 0x165c0e28c409393 0x21dc02e8c05108a 0x218c2a0861b0cf6) (w 0x267c3eb879310ae 0x343c400886f1392 0x120c52d885a908b 0x21bc422886b0ef6)) (q (w 0x16ac3c44845933e 0x272614982b8933f 0x27b2620ca950535 0x8942c849ed85fa) (w 0x1a2c6884d0f87ea 0x344e42288731a23 0x200268ac4611899 0x270e30d84871386)))) (q (q (q (w 0x326c68bc60908cd 0x2dc411c8230986 0xe242b482fd061a 0x141c282829b053e) (w 0x21240c0817b02fe 0x25543c28a950166 0xe6c2354d198ef6 0x217c6828ce70bf6)) (q (w 0x213442b88631a32 0x21dc343886b1a26 0x211443989c30ce6 0x1e444af848310b6) (w 0x13a467e877912f6 0x270c343886b0856 0x120c42d884510e6 0xe2441147298e52))) (q (q (w 0x2dc06082fd0ad2 0xa7c14d8b790a0e 0x1e6c3c98a9512aa 0x151442f88631672) (w 0x5ec0bf817d0a96 0x21cc05988490302 0x200467e8729108a 0xf7425540b3890e)) (q (w 0xfec2fd846a82f7 0xa4c585417d975e 0x2ce059886e82ff 0x6062388b011365) (w 0x5e21fdc541133d 0x5cc1ba40b38166 0x1ca62c2865882f3 0x20062c184390bed)))))) (q (q (q (q (q (w 0x202a059c0b310dd 0xfd4659480b9946 0x211633a8cfa9047 0x2fa225dc16f0975) (w 0x18a443248498a86 0x215e3148bfe909b 0x2c7a42dc2c3163d 0xf1c5f1485f8d06)) (q (w 0x219633c8b8490c7 0x111a435c54319b9 0x215a223c449078e 0x151c67144498ce6) (w 0x1006210840090af 0x2dba437c4f91435 0x143a439c0b3017e 0x195432c8b9f0c12))) (q (q (w 0x143e070833d0986 0x304a43bc01317d9 0x19643048467005a 0x38419e89d9173e) (w 0x174515499f8986 0x2766687813a9387 0x66414f4a1b8cb2 0x2c063408c8a9457)) (q (w 0x17da58fc2d30c35 0x11ba5b7c58504ee 0x2de61d0844f01d2 0xa7a5c2c54d163d) (w 0x15ac52e4b9f994a 0xe8428e4be38856 0x2ed25f4c4f90a3b 0x18a43094bb59222)))) (q (q (q (w 0x2ffe074846c97db 0x1dea609c1c303d1 0x322e2b58a6511d6 0x140a651c3a108dd) (w 0x32962ff838b0ada 0x54c0aa81570245 0x33760738cf49967 0x338e26f84d70fd9)) (q (w 0x245267dc4871259 0x293c57f4cfd97c6 0x344e24389089a0b 0x1eea68cc5970485) (w 0x1fd400780090026 0x346e3398a1c8feb 0x175268ec4bd0cad 0x1f0a115c22b0466))) (q (q (w 0x2684568423392aa 0x3486189863e9a3f 0x221aec35d0fa1 0x279a691c43b086a) (w 0x18342334d258cee 0x13a41ee84e69a4f 0x2a0e0598a829a53 0x1f92578c0b315e1)) (q (w 0x2cc4ed47e58166 0x1a9e05986a693b7 0x1ae2355c0b30d55 0x2cc53c46b98166) (w 0x1ad605986b494f3 0x1c3a386c0b30e19 0x2cc54d470f8166 0x1ace05986b29537))))) (q (q (q (q (w 0x7ca382c0b30e09 0x2cc43a41f38166 0x1b5605986d490eb 0x273a5d1c0b31745) (w 0x2cc5e149cf8166 0x2e6e0598b9a9787 0x15ea001c0b30005 0x2cc635457b8166)) (q (w 0x2ce05987d498d7 0x220a3eac41f139d 0x11fc47c4d2b88fa 0x121c4074d2d903a) (w 0x34b66968d2f88fa 0x2e12698c4871035 0x3544714d338d0e 0x1c543b940cb8196))) (q (q (w 0xa6a0bdc17b0ee7 0xe942904d35935e 0x71429f8532874b 0x17142f8452189f6) (w 0x66c35a86f29a6f 0x2a6c37b81ba8337 0x2400787a68377 0xf12379c9050026)) (q (w 0x50409d4d398d72 0x64414f41418272 0x34f630586509a77 0x4ea3dfc7bf1035) (w 0x2a3a69fc2250446 0x1dc42544a8f830a 0x840cd44a98e0e 0x26fa0cdc29b053a)))) (q (q (q (w 0x7f41a047718d56 0x7cc1a949bf83ea 0x2a361628a8c86a7 0xafc15d81bf14ad) (w 0x2c9a6a0c2d314af 0x220206cc0d9058e 0x117c3094881858a 0x14cc023853088bf)) (q (w 0x32a2023c5650ac6 0x187c4b84ca98766 0x350e23e8bc692e3 0x33aa6a2c54b163d) (w 0x15cc4e74d4780ba 0x352e24189049a93 0x2a926a6c6010a39 0x19aa552cd070856))) (q (q (w 0x317415d4d4f8cfe 0xf5c6a14c5d8572 0x20626a1c3cd07a6 0x121c6a34d51890e) (w 0x351e1eb83d3079a 0x24126a9c88d125a 0x1646754d55896e 0xf4c13c87f519f6)) (q (w 0xf5e6a983cd07ae 0x23d43fac3a10781 0x152c288847d0712 0x2b2a67dc5650ac2) (w 0x14e46abc2c10736 0x24c464d883a9ab3 0x144c66f85109ab7 0x15942b081fb19bf))))))) (q (q (q (q (q (q (w 0x357e0e985129abb 0x35860318397005d 0x17b26b1c3970a2d 0x31144828693087e) (w 0x24b42b285610ac6 0xf5c0fd82830502 0xb1c57e428183fe 0x15044964afd851e)) (q (w 0x7fc0fd82830502 0x151449641fb87ae 0xa04622892c8503 0x24140fd85650ac6) (w 0x24444dd85128503 0x15942b0820303fe 0xc3c1868d5a83ff 0x80e17e85610ace))) (q (q (w 0x11c298848115ad 0xf4c2b1892d0a8a 0x11e14081fb0aca 0x11aa0fdca870581) (w 0x28f46454281889a 0x1c3a141c18b0c22 0x26f21e9c2ff0616 0x39c45384710406)) (q (w 0x91415c82bf051e 0x250a240c3d7117e 0x26ee4af897b12a6 0x23d41d082d30901) (w 0x24b4023891d08fa 0x4dc0128134937b 0xb5402e8818947b 0xe842404d5b911a)))) (q (q (q (w 0x356c023891d1a86 0x2bca240c92d137a 0x159c33549bd8742 0x1e444de4af38ac6) (w 0x75c6af49bd92be 0x357e24085650ac2 0x2a5a6b2c59d139d 0x15942b3828f08be)) (q (w 0x117e240892d03a6 0x24b2607cc0f1671 0x303c1b04d6788fa 0x11c48e82450406) (w 0xf5c45f8481036a 0x357c488845f114e 0x11e6a98d6711ea 0x80e2b285610a25))) (q (q (w 0xf5e30d82d31ab5 0x30143ee878114b5 0x1a2c498845f8b32 0x311448e867f126a) (w 0x1a5449485650ac6 0x12061eb8697120a 0x17e4607c7910a39 0x10ac2748d1f0ef2)) (q (w 0x311448e8d538b32 0x1a1c49485650ac6 0x1a244828673126a 0x328a6adcd4307ae) (w 0xe845724d5f92be 0x39c5724d678856 0x23d444d842b0742 0x21a423e88810a5a))))) (q (q (q (q (w 0x24a42b18789123a 0xf5c33e89050cf6 0x15942b3828f0c26 0x356c49888e7111a) (w 0x19f4482867b1252 0x21a624088bf07ae 0x21a4488845d0a21 0x15842b3828f0c26)) (q (w 0xa0c15848698aca 0xf3407083990556 0x19f44828d5b1262 0xf5c33d892909fe) (w 0xc5441d82fd156e 0x22fc6ad893110d2 0x351c44642838902 0xa0e14181ff83fe))) (q (q (w 0x257c3c8839f18d5 0x126c274877900a6 0x23642ab84f917c6 0x158c3c4891d0856) (w 0x19f44828c7f0aca 0x19ec4948d5b1262 0xf36243881907ae 0x184c3a682871881)) (q (w 0x80c22e8cfb0316 0xf3448885111aba 0xc3c23e88f50856 0x15842b38283114e) (w 0x356c4988481117e 0x15942b18789123a 0x19ec494867d120a 0x1ad437c428387ae)))) (q (q (q (w 0x1e4407483cd99ca 0x2b94026805300ba 0x13a427c83a10ef2 0x31142f8891d083a) (w 0x11f448286a111ea 0x15942b085630906 0x12041eb804711b2 0x19f624388191ab6)) (q (w 0xa6a0ffc1ff0506 0xa1c20e84e9136e 0x241435086130be2 0x158c2b3848308ba) (w 0x24c418783d7008e 0x144424088bf1ab6 0x80c0c585610aca 0x7fc453867d1222))) (q (q (w 0x11e1eb86170506 0x14720ffc49b15e1 0x1e54101c9430bfe 0xa0e60287d91446) (w 0x1e643c08a651aa9 0x350c2cc849917d2 0x159c3288af3126a 0x24442a2891d0ac2)) (q (w 0x11c2a689290a96 0x250c2268c6a87af 0xe342cd847d11ea 0x1ec460885030b9e) (w 0x1de43bf895512be 0x155c21584e90ef6 0x15ac48e84f911b2 0x152c48883d71262)))))) (q (q (q (q (q (w 0x11c2a2854d1252 0x223430a8d511a96 0xd82023cd47008e 0x15b44e743d797e2) (w 0x289c56844818ade 0x17fc3ca851c8a07 0x166456885030fb2 0x64414d45038742)) (q (w 0x15863c08a648aaf 0xeda2b1c9ad06c1 0x168c32f45658082 0xa061d082808acf) (w 0x2f0a2b7c6b30f39 0x3e4207467d8d6a 0x2ee2207c455052a 0x113c53c4795869a))) (q (q (w 0x13a424d84288f3b 0x3ac35c481989ce 0xc1c31e483b81d2 0x1c1437a48698c46) (w 0xd3c1a6870c9103 0x11e023892c911b 0x148e15f81b50a45 0x147a44dc0290275)) (q (w 0x166456888a78bf2 0x1a9c36680c6917f 0x8c411a851e8d9b 0x84610885d68463) (w 0x349246cc1b303cd 0x134458048e789a2 0x24162bb863c91eb 0x175a488c6230c79)))) (q (q (q (w 0xc34150491d84b6 0x7cc39149298322 0x1ad4146431f863e 0x2efc1998b50851b) (w 0xc2c0cb82a08e47 0x24161898904925b 0xaea498c2cd057d 0x72c29a4935859a)) (q (w 0x2bce03f8048944f 0x15762af855d0f71 0x1ee60c6830b0541 0x198a580c5a10cc9) (w 0x11ba175c62705d6 0x175a5dcc0370066 0x9c66b4bbf87c6 0x10a45df83c497e3))) (q (q (w 0x61c0c282b8977f 0x63418b82a099af 0x186030812699f7 0x1442692c6070a21) (w 0x162c0d64d438a76 0x350e27d8d429a8f 0x2932102c0470409 0x11c3e04a4d808e)) (q (w 0x17a602385e88f83 0x28ca380c0470e01 0x11c3904a33808e 0x2b9e0238ae68e43) (w 0x28b2485c0471215 0x11c42d4a2d808e 0x2d260238b4890b7 0x2cb251ac0471469))))) (q (q (q (q (w 0x11c54f4b2d808e 0x260238008953f 0x28ea4ebc04713ad 0x11c0074a3b808e) (w 0x4e0238012801f 0x2fba5f0c04717c1 0x11c1934bef808e 0x21960238864864f)) (q (w 0x2f9a13ac04704e9 0x11c42f4be7808e 0x309e0238c2690bf 0x2bea469c04711a5) (w 0x11c6394afb808e 0x31860238c6098e7 0x21aa4e2c0471389 0x11c5ea486b808e))) (q (q (w 0x348e0238d2297ab 0x350243bc04710ed 0x11c5474d41808e 0x11e0238a56951f) (w 0x29640580a50ee1 0x1eca42dc69910b5 0x3fc15f4a578012 0x354612b85d69a97)) (q (w 0x195c1fa8d3f0b21 0x356e09d8bbd1aab 0x72413585af160d 0x35a6009875e9abb) (w 0x356a6aacd550275 0x1dda19ec33d0c52 0x356e0048013001e 0x2d940b1815b0fc5)))) (q (q (q (w 0x4c0078a5696cb 0x6842c0851294af 0x182c3364d6b8a92 0x1d626b6c0f50576) (w 0xdca6b7c0090026 0xdbc1928d71938a 0xee01d8ce49ae7 0x19026bac063005d)) (q (w 0x17f414d4d77861e 0x32d629f8cb49af3 0x35a6004800f1ad1 0x35ee17f830b0e19) (w 0x18fa6bec315104d 0xe8c2374d799af2 0x360627c85069aff 0x1f8e0ab815f0fc5))) (q (q (w 0x1a141b783231ae1 0x1c0413180968647 0x18c099813b0292 0x360e04280969ae3) (w 0x361613282710409 0x4d4034811b0409 0x32ca6c3c7010276 0x32ce67885c107a2)) (q (w 0x33926c4c1a51519 0x137c5b94ce589f2 0x3c00a4d8b89ae 0x196200ac0090026) (w 0x182c5744d8d8436 0x135c26f86f29b1f 0xc2c0cb829a9b23 0x35be0078d6e9b27)))))))) (q (q (q (q (q (q (q (w 0x2c3e3808b0f0409 0x365619289c51685 0x365e07c80ff0f4d 0x1482330c5a10cc1) (w 0x14da290cce715da 0x83c14d45dd8bba 0x1a3421984f49b33 0x367654082049b37)) (q (w 0x17421accb8106b1 0x183c1604d9f8b42 0x14cc6448aec9b43 0x15f46924c8990a2) (w 0xf02692cc250a92 0x9d41b84da387ba 0x3fc07c88e29b4b 0x328c4d38b389b4f))) (q (q (w 0x343668685349b53 0x2bb42994dab8a8a 0x1464411802e9b5b 0x36c6406894e9b5f) (w 0xb926d9ccf102a1 0x151430d42e58ce6 0x197c64288a29b6b 0x6845624ad195a2)) (q (w 0x36de02c87f8990b 0x1fb26dcc5af0a65 0x1fb26ddc4350876 0x133c6cd4dbd899e) (w 0x37063468c249b7f 0x370e2be85490a25 0xdaa6e2c58b0409 0xfbc2c94dc782da)))) (q (q (q (w 0x1cd43db45938a26 0x269e4d38be88f6f 0x2dda6e4cb811b3d 0x19fc4924dcb84de) (w 0x15c46a44dcd9176 0x373e00281b29a93 0x19c26e8c11d0fd9 0x1fb46e9c4df0b7a)) (q (w 0x1fb26eac611155a 0x13343f64dd78b6e 0xd3c1ac44cd8992 0x367e1258d9e86b3) (w 0x2dc26ecc1c5057d 0x33c43384b718742 0x7146d54ddb82a6 0x2abe557810a9b57))) (q (q (w 0xe0a4d3c9a71285 0x15bc2bc4ddd95d6 0x10ac38c89428adf 0x250c2fc87508e33) (w 0x1d462cc85030742 0xaf26efc9c91389 0x4740994de181e2 0x37962a5861a9bc7)) (q (w 0x792191c1710645 0x34e20f2c183030a 0x32126f3c3a9074e 0x16243f64de98c0e) (w 0x2141024deb8cae 0x37be35a888c9bdb 0x2b4a6f8c25306c1 0x16dc50e4df38b72))))) (q (q (q (q (w 0x37043038dc2943b 0xa4c6dc82049beb 0x21da6dcc2c10c1e 0x349431584330872) (w 0x214e6e08df510a6 0x173a692c2d31bb1 0x2f826e0c4010f56 0x1952424c8490e02)) (q (w 0x2d9c2e74be18e02 0x60c6e1886c9bb3 0x370e5ef8c4490db 0x36560b38d9506dd) (w 0x2b5a6fac76908d5 0x10544f34df78082 0x28ea6fcc6290cd6 0x58c1b78373064a))) (q (q (w 0xae453d8c5c9bf7 0x37fe11f82be9bfb 0x1f0a3f2ccfb0fc9 0x17023e1c2a113da) (w 0x2c2c10249ed847e 0x4ec09e81389617 0x4f614382b88273 0xdba67dc21b0359)) (q (w 0x351c28a4e0182c2 0x27140f54d478a22 0x16e461949c593d6 0x380e2dc853293d7) (w 0x22fe3c8897b117d 0x14d211dc23b14a5 0x27ac5a44dad9b5a 0xb040e48b0a93d7)))) (q (q (q (w 0x38162c18d6e9617 0x380a5f2cbe504e9 0x812701c205151e 0x2f1432c8e078b0a) (w 0x382632a86070c5a 0x2b5a567c26b159d 0x36fc29b8db901fe 0x382e380815d0392)) (q (w 0x812706cac7053d 0x302c380417f82fe 0x383e4f28ac69817 0x2b4a708cce313cd) (w 0x84c28945d98bb2 0xd345784e1399be 0x382a70ac6630cbe 0x382e380833f0b5e))) (q (q (w 0x370a623c53b188d 0x2b4a6e1c6070c3a 0x1f4c5c84e178b82 0x1d8c5dc47d39742) (w 0x37163168dc49723 0x5fa6c8cd9113cd 0x35ba0bfc6570b16 0x319c4504e1989ae)) (q (w 0xa244e74e1b8b2e 0x387e1f588609c3b 0x1c0432a8dc50cb1 0x385e6fc8e169b8b) (w 0x354270fce1f0ca1 0x72c56b4e218ad2 0x2b12711c5330a62 0x27a562c58b1b1a)))))) (q (q (q (q (q (w 0x255c6a84d8d9a46 0x10042cf8af892af 0x92c6bd4af98842 0x294e2dc8a529c4b) (w 0x376a6b2c59b1ac9 0x63414d4e2781ea 0x2f565d98bd49c53 0x298a06ac0d51575)) (q (w 0x3cc0654abb9c1e 0x1ec46a84e0f826a 0x36614780d89c57 0x2a9a609c2d11825) (w 0x1a145744aa789be 0x200634688009c5b 0x21b247ac16511e9 0x8342bd486d8312))) (q (q (w 0x1dc640587708af7 0x302a6b9c2cb1ae5 0x179c2ec4c0b8cea 0x179e4738d908bb3) (w 0x35221b3c3671bbd 0x15642404d498ab2 0x36461bd8de68903 0x37526b2c55b1ac9)) (q (w 0x2e845414dd58c16 0xde61bc8bbe9507 0x21225dfc0071ae1 0x143c4cf48498a86) (w 0x267e0ac8dca8a1f 0x1c8a6b8c6911b29 0x1c040bf47238d06 0xde65a3837882ff)))) (q (q (q (w 0x314a5a3c159177d 0x101c2984bbf95d6 0x19643168e069b2b 0x377e3808dcb8caa) (w 0x181c3168c850409 0x7146444c8582fe 0x379e30582c09913 0x37426dec4cb1b79)) (q (w 0x36f40a9814f0116 0x6fc6f38d1d0b12 0x20fc25e815d190a 0x22e43882fd061a) (w 0x3672642c05d1121 0x2da44dc4b239646 0x2da608e814e9373 0x1cb44bd89dd1c19))) (q (q (w 0xb346134d9d8e56 0x2bde3078af69ba3 0x36c255dcabb06b5 0x1e226d8c2c701b2) (w 0x1e2627d853d0b6e 0x2cba703c43509e9 0x3d40884b2f8b42 0x5746de84f49c1b)) (q (w 0x38c6125870e9c5f 0xaea719c5bb15ad 0x33846234e358c1e 0x48424b4c4789f6) (w 0x11e16880468243 0xe6c0738da10a69 0x125e4af846b08da 0x21b42be84bd10d5))))) (q (q (q (q (w 0x1db225ec68d0b8e 0x241c3486b81fe 0x1952436c00f0026 0x125c38b4ce18c0e) (w 0x377c17e81c90542 0x7ea71bc4c31c12 0x72430784970db6 0x38e62618ddf178a)) (q (w 0xb041cd895f1595 0xa7430785370e2e 0xbf45e285af0392 0x2b2e2618e091bbe) (w 0x38ee54a89831511 0x254c32f8baf143d 0x1e143ef8d291742 0x11ac1de84e8943f))) (q (q (w 0x1c5c38f895f0f02 0x2aec446892d175f 0x221c41386b5061a 0x174029887f1116) (w 0x38f608580e901d6 0xd842fe82091505 0x382417e829d0542 0x11ac273839d0932)) (q (w 0x257c4bd87330f0a 0x1b6c37186e513ba 0x171c28d8e3d0dba 0x1af271cce390d7a) (w 0x17ec50f4acb9596 0x38ec35e4a1f86fa 0x180c2268acb143e 0x211456d851b1c72)))) (q (q (q (w 0x1a1c6424acb8b8e 0x1744424acb9596 0x38ee2418c849c73 0x120c44f4e3d9c72) (w 0x2c1e1358b069c7f 0x38f2720c68d1211 0x25543e14acb9596 0x32123e1c19113ba)) (q (w 0x211a565cacb0a82 0x2b2e5658e4380ba 0x1ffc1868baf0541 0x2ebe0c888031c6e) (w 0x113414f8a95143d 0x171c28d8baf0c06 0x211440888210322 0x204c2a086870906))) (q (q (w 0x2b2c40e8807100a 0x25ce4b9810a9597 0x36741af4baf81ce 0x3a4557829e9b3b) (w 0x2cbc3864aaf8516 0x3a44b94b2f911a 0xc2c5974973889e 0x256c0854b2f85fe)) (q (w 0xa840cc80b292b7 0x29ac4e74e37925a 0x2cbe7128b2e9c8b 0xd6a119c9dd0465) (w 0x1ad4712cb2f111a 0x42c49680eb00a6 0x1e1439a86e5152a 0x21fc44a897309d2))))))) (q (q (q (q (q (q (w 0x2eb2723c42b1116 0x165c6b785cf097e 0x279c3358df909ae 0x13a4314877f0f62) (w 0x223c2158e470ce6 0x1af402e8891110e 0x239c4844e479596 0x392e24188849c93)) (q (w 0x391c71e4e4d9122 0xd601a81bc9c7b 0x2d6c14f85c9138d 0x1c0c4ee823312f6) (w 0x6f60c886ff0dfa 0x1bd40de80351565 0xd3c0f987050e4e 0x281417f830b1b3a))) (q (q (w 0x20820dec2570322 0x1ffc26181bd05ca 0x205c50282fd061a 0x120c40841bd8a36) (w 0x2014409881b037a 0x2b2c71e881d100e 0x15f468a8856837b 0x17262298a0e83e7)) (q (w 0xd3c35a8d7b0539 0x199407580530bfa 0x2a544bd810b0cbe 0x25cc3c287790dca) (w 0x222c43f889509d2 0x12bc25f8d6e8ccb 0x8142e48d6e8dfb 0x1bf43288ac50b12)))) (q (q (q (w 0x18a452987890ce6 0x165c447842b0cca 0x14f47268c4503e6 0x13ec02e8891108e) (w 0x17522e4c6bd037a 0x1bfe2cb866596ce 0x206c63382570856 0x201424181f31022)) (q (w 0x6f60de85c9103a 0x13a42e4c94b0215 0x1646fd87e69297 0xb3c3458847138f) (w 0x28160de805d10fa 0x25dc32980e71491 0xa8414f856905fa 0x1de454a823312be))) (q (q (w 0x64427487850ef6 0x200c6fd89c28467 0x2ace2618c929493 0x2642565c16d06e5) (w 0x8cc409499193d6 0x206c408842b0a7a 0x1a2c66a84830c36 0x201c4028809059e)) (q (w 0x12220dec1bd140a 0x2816271823388d2 0x275a649c7c31229 0x207268ac37104ce) (w 0x6f60de8d9d990a 0x2156314885512f1 0xb020bec17d09d1 0x236c3ff4e3d850e))))) (q (q (q (q (w 0x391e0e4820491b7 0x37e425784bf19d5 0x18c06f813a9c9b 0x394604381529c9f) (w 0x102404f4e53899e 0x145a72ac08702a6 0xa7272bc5890722 0x20fc1868e3d9c7a)) (q (w 0x151458f4e599186 0x39660e28e59163f 0x349446189491c79 0x190c3258e3d838a) (w 0x190e26180e71cb2 0x1264321894d0215 0x192e0738de68c87 0x25ec0c04e59838a))) (q (q (w 0x24fc08586db12be 0x19543148e59163e 0x21420c0c1c519c2 0x36ae2a28dab008a) (w 0x36ac72cc60f0571 0x11a472dc2d31a4a 0x2ab46eb4e5d838a 0x16143518ce30ce2)) (q (w 0x37543514dd78b1e 0x66448a857d1cae 0x8141148d7b0d6a 0x62c186883f1bae) (w 0xa4c32b829f053a 0x379c143860f0c22 0x21c4470892b0582 0x39c07480eb1186)))) (q (q (q (w 0x287a6eac181038a 0x1a8c23685c7089a 0x24da6ebc8c3127e 0x1b943c2884514b6) (w 0x1b944af8dd70216 0x39746ea810b0db6 0x6f428d86430302 0x190e2578bda8303)) (q (w 0xa1c3018baf0581 0x2f6e0e28baf853a 0x6060de818105fa 0x1b8c2448a871a49) (w 0x6f423481810e3e 0x60472d89088303 0x6060de81c508d2 0xafc073842b1295))) (q (q (w 0x227c69982d31152 0x6f40e281811156 0x25ec2cb89b28303 0xe6c3bc853712be) (w 0x252e0738ae509d2 0x2cbc6f84dd58856 0x37c635a8dd79c4a 0x2c7a600c4991801)) (q (w 0x10cc5ee4e5b8d12 0x9c44fc86511002 0x7147048db90446 0x2bb2219ce5b10e2) (w 0x182c29988511766 0x27e60e2865519c2 0xd6c02982531bdd 0x2f764ee872d06c2)))))) (q (q (q (q (q (w 0x3a4470892b17b6 0x24dc473893f01d6 0x27e417e8bdb9cb6 0x22ac46184b70866) (w 0x10ce72d88e701ce 0x195417e8bdd175d 0x37be470892b1bce 0x17f41b089e50cc1)) (q (w 0x38dc14e824b069e 0x12dc6f7466197ba 0x150c49b88e7127e 0x39c07480eb0866) (w 0x396c46188ab038a 0x38dc4c18d7e8867 0x24544ee895f1aff 0x20fc36e86db069e))) (q (q (w 0x382c0858bd110a6 0x24ac2348e0905fa 0x230c25b887111c2 0x239c49f84331156) (w 0x27745d748539cb6 0xbf45d7c10b0dba 0x12dc0e289f91bdf 0x71465d49f991ce)) (q (w 0x32ec6f78ce09977 0x11a442989f901fe 0x396c25b88ab038a 0x379c32a48538866) (w 0x57406f8a1a93f3 0xc346bf4ce1896e 0x27e46d38ce1107e 0x27744af87b11b3e)))) (q (q (q (w 0x24ac36e86db0dc2 0x24dc473893f11c2 0x12dc32c8569122a 0x150c29f8def0216) (w 0x230c0e2843310a6 0x32ea219ce5b1156 0x214e0e280051b42 0x2cbc4fcc0530d69)) (q (w 0x36da597c8e11256 0x181c3078b0b133e 0x267e186883f10e2 0x2bb466d81f511b1) (w 0x267c29988510762 0x20fc2ca885311c6 0x22ac0e2830d0116 0x39c5ed808b9cb6))) (q (q (w 0x22ac33b868d08d2 0x27644a448539cb6 0x32ec06f860709f6 0x20fc07f8da702ba) (w 0x396c455830d0116 0x7145d7408b896e 0x11a4429808b11b3 0x396c34686771156)) (q (w 0x3ac5ee8e3c8117 0x238449588d901d2 0x19dc322864d127e 0x22ac34689370c8b) (w 0x396c461808b05fa 0x214e0738bae8c9b 0x71404582fd0c9a 0x22e72d88ab1186))))) (q (q (q (q (w 0x24fc07480eb165d 0x396c34689370cee 0x27646f386568c9b 0x25cc35a48d981be) (w 0x238416082871456 0x27743998e25122a 0x24ac08586dd0dc6 0x238c018830b126e)) (q (w 0x5742ca864d11b2 0x12dc0e2830d107e 0x14fc33b893f0d1a 0x3ac330464d9cb6) (w 0x7143268baf01d2 0x19dc49f88e11256 0x14fc48a868d126e 0xa468b464d9cb6))) (q (q (w 0x37c4ec813b0cae 0x2eba330c4b702ba 0x369c330883f061a 0x1a340e2864d01ce) (w 0x1912326ce5b0a7e 0x1a3449b864d05fa 0xbf44298e5b1186 0x230c0e2808b0c9a)) (q (w 0x6042198e5b1156 0x1a2c58f408b837a 0x21c46b882330303 0x6f404582cb0302) (w 0x12bc25f80148117 0x295a219c4c30303 0x94c446464589ae 0xc3466981fa8c9b)))) (q (q (q (w 0x13ec0d389d283f7 0x14dc4b78d568cef 0x125c2fd865f0b2e 0x214224bc97b12be) (w 0x119a429c3870706 0x242c0a683ef0256 0x25bc69e88510482 0x1c045d9860f0c22)) (q (w 0x4ae25b81c502ba 0x19361ad864d06c1 0x15b41c5842707cd 0xc1418b870c87cf) (w 0x11346528752860b 0x100418bc46d10ea 0xfa41cc48d992be 0x267e14982c09217))) (q (q (w 0x14e2515c2890539 0x26cc1cd85971cb2 0x2c2e4af897b08e2 0x34944088dd51041) (w 0x34cc72d89e91036 0x71440e854505a6 0x299a045c1bd0116 0x239c49f41bd81a2)) (q (w 0xa84104836093d3 0xb846da42098616 0xbf418688da94cf 0x2cbe2618be091b7) (w 0x101c2228d230731 0x17ac0f34baf87d2 0x20022f5c54309ea 0x2b5c5f7800d1b0a)))))))))) (q (q (q (q (q (w 0x14cc29a84670b5a 0x181c304862d0c56 0x14e2400c543096e 0x2ebc5478bef0816) (w 0x286c27a833f07d2 0x17ac6e78ad6975f 0x150c27a85dd1b36 0x18ac5d784668bbb)) (q (w 0x387c19586070c12 0x57425b84f51436 0x17ae0078ad689eb 0x4aa290c9bf0a41) (w 0x21c429f86771b4e 0x32ec0228c888257 0x19de29f84fb19ce 0x14d429984110bd5))) (q (q (w 0x18ac2338a8f0722 0x14fc27d86090c5a 0x17d407f8c2c8bd7 0xcfc13285af1b72) (w 0x150c70488491bbe 0x35622fac4c3038a 0x181c305861d17be 0x369a424c95f12f6)) (q (w 0x21c46de8bd50726 0x1924233860b096e 0x192619f84b70c12 0x119c63d86110581) (w 0x194443083ef07ea 0xcfc1958a8f0c92 0x12dc27a84ef1436 0x13fc41f832b816e)))) (q (q (q (w 0xcac41a43ef8182 0x17ac32a432b8182 0x12dc27d8ac50a42 0x4ac32a44ef8a7e) (w 0x12dc27d8ac50bd6 0xfbc19584ef0a7e 0x11a404580b70cb6 0x132c1ec85f48257)) (q (w 0xcfc0ae8dbf0bba 0x200432885830caa 0x20fc25e8469096e 0x30405b812b038a) (w 0x3232095c9090116 0x644412432b82ca 0x3c009838087df 0x12f61cb839107b2))) (q (q (w 0x2fbc009838508cd 0x13be1ec800f0012 0x321227ac1c91bbd 0x71424b412b8256) (w 0x4ae502812a8a43 0x148227ac18509e9 0xe6468b45218a86 0x276409d80751a3a)) (q (w 0x5743808b0f0cc2 0x21d41ff87a480eb 0xafa2eec4711366 0x4746c645eb808a) (w 0x98c59181511b4e 0x7d40ae8871010a 0x2dc03a8db709da 0x30441f8871096e))))) (q (q (q (q (w 0x17d427686768beb 0x20fc32d846902ba 0x255418b45f58182 0xc5e395872d12be) (w 0x196c35185f50115 0x38cc29a45f58256 0x2ccc307896f01fe 0x122324c1c91612)) (q (w 0xec404481cb01fe 0x119c03784bd0702 0x1824315813b037a 0x2260bf8701161e) (w 0x119c0bfc3970701 0x2ccc308829501fe 0x1d2044c0891612 0x57404485550c92))) (q (q (w 0x12dc05b846909da 0xb9c060883f10e2 0x4ac32d86a30bea 0x28140958e410116) (w 0x34fc68a807880eb 0x122203cc3370276 0x1824233807902e2 0xcdc2618ab30caa)) (q (w 0x2dc2348871107e 0x1e603a808b0182 0x1d403c86910911 0x8d44a9407588d2) (w 0x1e62ee89b308da 0x37c203ac0751155 0x1d2044c3170746 0x120c71c412b9cba)))) (q (q (q (w 0x221a18bc12b00ea 0xdec43e888f0112 0x2e8405d80c300ba 0x11c44bd89b307fe) (w 0x26cc2cb8c6712be 0x226084897b12be 0x2243bc8aa309d1 0xc5c09580750116)) (q (w 0x7245978a888113 0x25ec24b8dc3030a 0x1f745c5437b8182 0x1da43d186250452) (w 0x11c43558b9b1bbe 0x21fc4458847104e 0x1741de804d083e 0x2ec06180c10c6e))) (q (w 0x13a469484990b8e 0x1de4084851b09ce 0x224343854106f6 0x4ac0458075062e) (w 0x113 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(17,13134536697922051022853),(26,161635054764071),(29,108209708004949294739423255),(35,774712055513161878),(48,47193029724323313617874886896212115460),(58,626472621802425019665935425561),(60,7748727257969336604907863405674500),(68,5132021616057103316931361982816281),(69,9335092931777203462164),(70,113260906021007),(71,1121523314164293729),(74,436899747497435206),(82,108099036849946628),(85,594278926303732229410047271054),(88,1040437078246555688),(89,51177427936563469212387987540404125700),(100,1603340847884836932),(101,1116979029519540358),(103,828750302635261975),(106,66497856775238581711151237),(108,125906229338245),(144,9224371956933029675195),(149,626467481986074222377667584025),(156,8117414155483945795724),(158,12349390899),(160,8228238752157111845004),(188,77378373745326615895941265),(189,2515281262251981717995589676318748),(190,115465403821325875768123471),(191,1031432627436011654),(192,1139532215585308700),(205,51177306242105847302383458256748167174),(214,810742502202318980),(215,1026919682631073957),(216,1026915284316102788),(217,1026919682631049348),(221,32038674249289998237229062),(222,990895282853224595),(230,1035923583082487942),(232,10920927384338698674214),(242,1044936280432255139),(249,76473745654668521815572648),(253,762655695131779068966444670996),(255,21104030009139818081447655068085469228),(257,1612476690469806167),(258,102266259734690),(260,11807303351597028188180),(264,13577312588992682000429),(277,1657386790648406055),(280,1612345298024652847),(281,136354475475031),(285,1044962122512343215),(298,1441187618913329169),(314,1085473625552068770),(320,188023401308247),(321,572025879535607895),(326,19949416080169151068422148),(369,101715093749800),(370,1148557009912299708),(373,210015244230715),(379,124258908332187),(380,14020088513050473570349),(386,14905446626656480772125),(399,307041168638452088749129302044),(401,77077322904561673680732317),(403,6789217068525882196125),(405,9335137992517187502225),(414,631425893006340754539971584148),(417,9298023808193998979227),(418,1135012671898681500),(421,4686022496006420422697),(425,4649056922773817245740),(428,115464222261428487545389103),(430,1715907196317302832),(435,9482495745932913852578),(443,80273342496835),(444,1010270297401675909507230244912),(447,1135032458006888515),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,1459221259950268420),(460,125358017388676),(463,1612350795918622799),(466,1612345298024448007),(469,12027736550504854511622),(471,8191322758109539254407),(474,563003285842878534),(475,126457663250566),(476,126458200121478),(482,15053020595190753755202),(484,923326993851793540),(486,7261357683376656222098046144528388),(487,932334193106534532),(489,15089914069593136472110),(490,986377388634980484),(491,436899745752383536),(492,119860593524899),(499,15827815377532200001548),(503,107605761626495690752827433),(509,1148554810352263394),(512,1860056472676393039),(513,1153027619828400281),(514,15680227902597896912910),(519,1286291),(532,123314603042287727034376258),(537,139103053660188),(547,131956429430928),(548,1148557009912176828),(559,572025879736934497),(576,279807395833728110513388732462),(583,15827855904980976943130),(587,15238055567002373709911),(596,262472305979671133941301526556),(605,8301958157414907936913),(606,125908712800453),(614,1148554259522642124),(631,8412706209390170570900),(634,77380587593332082768928925),(638,15436906723),(640,111225344823614089892069413),(641,572024230469492823),(644,13134568224770857803817),(647,140754468380829),(654,1612349146651181143),(656,15238096099399221370967),(657,13208697501578230030406),(662,16779067539),(683,11363649245956354228265),(686,227056332455986),(688,235852828254300),(689,436893148682616880),(690,126457663250575),(691,1720444884832018511),(695,277331515939669825596911108140),(700,13429734148748914294828),(701,37480832969660160073408558),(712,1080994217999302828),(713,623994323909329235073576566948),(714,10537320595),(723,13503521126143398363182),(724,13503584176538181550126),(735,1144046262788341966),(736,1080995317645164718),(737,1144046262788145326),(738,1144045712428351662),(740,194065480204308),(742,12987016794579311231025),(748,1148557009375568105),(755,1153061709319602272),(756,77682782190775290553606313),(757,109413756354695),(770,1878068121400131634),(794,1144052860663316666),(801,139104865722574),(802,9408843893572164288564),(805,16845684759),(806,122113314269304002955452476),(807,4612235516962065317968),(818,508967237542608944),(820,9445881521099398504670),(830,2150098845719447346883892655210500),(851,1751936540138848260),(852,999887088743792787),(853,1769950938648330244),(854,28790497360),(855,72543814246061063361667214),(856,62128917102660),(857,1751958533056086060),(858,1823994134176776196),(859,3318039),(860,1842008532686258180),(861,7748447747163028619411),(862,98967321215001),(863,76473745654672370307825840),(864,139102919516317),(865,3514653),(866,1445717610041311280),(867,2398355985748044693540),(868,3318029),(870,19948309149407446254534660),(873,3252503),(874,3173137230899041058820),(875,27649646672),(876,10293760624173689438274),(879,3449113),(881,3514649),(882,3547417),(883,3219739),(884,14020088513050473963612),(885,3416349),(886,27807507699143586152136724),(887,193520556802125),(888,3547421),(889,1008926177124515936),(891,3252519),(893,3350823),(894,1139532215585407016),(895,1076422439858733104),(896,1139514621251829917),(897,3547433),(898,1769972931565568044),(899,14352044320389790793794),(900,139654687866966),(901,14499618272979467206722),(902,1819512527466643500),(903,1842030525603495980),(906,14794766178158820032578),(908,4169428084752466501714),(909,7084252354570109820981),(912,869298644079460514),(913,9408924967160811634845),(916,9445872508950931800237),(922,3547457),(923,3318085),(925,11990861078954968186946),(926,3318087),(928,3318109),(930,138555176222816),(931,3023177),(932,3481929),(933,3514697),(935,14942340130748496445506),(936,572019281995948114),(937,14610298737421724516418),(938,15237560094622271291418),(939,80273342496875),(940,756685010740740136),(941,1026900988382969956),(942,864771401797632064),(943,1134987379439861884),(944,139654687866976),(946,114852565098909483380736049),(948,3514711),(950,1143994578694602878),(951,1080944183911415920),(952,108099036648620036),(953,12876304794493026664514),(954,963850593599782998),(955,1035908187637710950),(960,3514721),(961,684627416702812184),(964,1148554809681158351),(965,3449189),(966,3481957),(968,3383655),(970,1720444884026400827),(971,3481959),(974,14647106653327127003140),(979,1008886589873487968),(984,3481969),(985,810728206269186100),(987,3023169),(988,11363487112520941248532),(989,657604719426961424),(990,12953395335),(991,1080947483116970008),(992,127005942448278),(993,1032519373351505834276999733268),(995,140754200363189),(996,15385039458423552778281),(1001,69826169839652),(1002,2150175605558518084890695901233196),(1009,88520953921552),(1010,51177427936563469212387985891740778502),(1014,136354073264332),(1018,1477237308465479748),(1029,548888),(1030,136349710737540),(1036,123323420671532150286983234),(1041,138554573168781),(1044,999885439275024529),(1047,4612194980714644938793),(1053,15089828501747556081668),(1058,140204713058535),(1060,15238141135395293749335),(1062,77078282130749907755303060),(1064,1044962122311188649),(1065,70126220694607953212260484),(1066,1153061709319733421),(1067,76473745654667421699965096),(1069,8892344059559182352544),(1071,77077913200372033191690400),(1072,77380587633869427754893516),(1073,76171218975292992468951180),(1074,9408979020801700724898),(1075,1035926876180766772),(1076,1711436585125765173),(1077,1143997328278978686),(1078,124809201172684),(1079,13134545706772720951337),(1081,14942159953224739758086),(1083,981897982156251301),(1088,1328620168083259436),(1094,14905541226988472623148),(1099,1153027619828400285),(1101,66498188942734347585355909),(1107,1612356293946564646),(1113,9408970012502665863330),(1119,1860056472676524070),(1125,846777897163571333),(1127,1153060608666992797),(1128,14020097521898996146236),(1129,9408978994412817498272),(1131,2398346974700297912356),(1132,68628616134686107977385322828968148996),(1133,633901773896261945780009869336),(1135,120960373129285),(1137,136349240836228),(1139,17114833121),(1141,15385147566807594008612),(1146,1148550411231920273),(1154,14020088513049668362285),(1157,125358352932996),(1160,1711436585125773371),(1166,13577312604387119996945),(1172,93091014645392451370721300),(1174,11363649248705133256724),(1176,106114013405334),(1178,106114818711702),(1185,188023401275474),(1186,1540287703248683087),(1187,139104865722396),(1188,76473782579684604398510133),(1189,574473999819498338228835639376),(1190,18858385500),(1191,12349513878),(1192,210015244755006),(1193,210015244410942),(1194,3416421),(1195,13171484234765509861417),(1196,227054990180374),(1197,391851652166107156),(1198,7121289988699581522068),(1199,3383639),(1200,508963389251969091),(1201,3416445),(1202,3121505),(1203,4612235516962065219661),(1204,563017030879158364),(1205,563017030409396301),(1206,131401304367238),(1207,1071984270166614182),(1208,14093884498193834369086),(1209,47830433693715),(1210,4686036006805437022256),(1211,188022327238678),(1212,1153061709319864540),(1213,3383679),(1214,3121521),(1215,38388006967749042118557776),(1216,11363464594523139842073),(1217,11363568183911840456729),(1218,119858781192347),(1219,1148557009912430812),(1220,8707854093673433104436),(1221,1157562001754161216),(1222,1612349146651205702),(1223,2892061),(1224,9408979015305954599074),(1225,136350247157824),(1226,209461327659056),(1227,1157565308677881920),(1228,1157562001888608320),(1229,2271904730338006202848682145497134),(1230,436899747228958742),(1231,12550717590),(1232,25703489616),(1233,3121461),(1234,141295700901952),(1235,495452590638293074),(1236,436899747228958790),(1237,2892097),(1238,21542740048),(1239,2629941),(1240,101709120864280),(1241,14094852773213029195798),(1242,1080994217999302821),(1243,2892085),(1244,9445881522749269713084),(1245,1860056472005304382),(1246,227056064061478),(1247,864795044384989340),(1248,707149814161391758),(1249,10201727017),(1250,8560158547196245254310),(1251,633901771793477293196823560217),(1252,12550865062),(1253,3023207),(1254,9445872508951536042172),(1255,262470492037476332793191841836),(1256,103366442524819),(1257,1044961022799282309),(1258,12349259923),(1259,77380587498732848208527522),(1261,2150190453584585897409895756611588),(1262,3416373),(1263,9445872508949925167261),(1264,1265544484197122068),(1265,101166815191190),(1266,3137857),(1267,140754603188446),(1268,139104865755262),(1269,9408979015304142626978),(1270,1080995317645164711),(1271,210015244476478),(1272,116010826121366),(1273,9335052421375286984858),(1274,1044962122512515238),(1275,828761849185148989),(1276,1823994134646636550),(1277,1148541612990840974),(1278,12349366422),(1279,138549740404761),(1280,107602515458931721138618404),(1281,37783433282875301464260644),(1282,136349643186263),(1283,14020097521897922011165),(1284,136901613223960),(1285,226503757905980),(1286,3449161),(1287,137454121795771),(1288,9371954918370892693659),(1289,76775054650753706875863182),(1290,1017933926403367090),(1291,124259512311986),(1292,37783433305389451108974621),(1294,9445881522747994783951),(1295,1069618581469871414994426028097),(1296,1482905),(1297,3449175),(1298,3137879),(1299,1044962122311188615),(1300,1121498022241894424),(1301,1387141674538803220),(1302,9334881263145949913236),(1303,633901773084911518939671339176),(1304,27649777761),(1305,76171182117838041390874820),(1306,1139514621721690274),(1307,1130533811484336284),(1308,123155503644713),(1309,869296994543485073),(1310,8117414157133615939717),(1311,108208269694868490568876102),(1312,1711498158918287420),(1313,1878069772278267964),(1314,563017030140919868),(1315,4612235510914415722556),(1316,77380587377133457567457304),(1317,572024229395660862),(1318,76171182117838041390874757),(1319,1603349094557589540),(1320,2398346971949840908308),(1321,1148545463832322223),(1322,3121495),(1323,981897982156111924),(1324,1711437685778513980),(1325,23623245921),(1326,4612172460519632535612),(1327,436899745752399932),(1328,1441220604597764125),(1329,2398355985748044693524),(1330,193521630584924),(1331,1153058409308233897),(1332,23019135068),(1333,210015244632155),(1334,1148555905367113890),(1335,4612235516959917514800),(1336,117659019165721),(1337,193521630584849),(1338,14020088513050473668653),(1339,1153027620096901277),(1340,1787965337157812228),(1341,9445602263833815408807),(1342,75868175800576053846638739),(1343,1612349146651058246),(1344,999901932352151702),(1345,945824577910313307722951958572),(1346,1711436584052031539),(1347,153941761531924),(1348,92369445945369),(1349,1139540462862303411),(1350,103366241099940),(1352,15237506057473788264470),(1353,8117414171977224265868),(1354,3547445),(1355,136901345706132),(1356,1477242806694625348),(1357,1783483730447679532),(1358,114861087508179586625601596),(1359,77378373727310567179550865),(1360,131952670539801),(1362,508967237542707248),(1363,1148531716178313370),(1364,1157562001888608368),(1365,9224371956933029675165),(1366,1148538865957093533),(1367,3209972179398599802899),(1368,71335183677961894706487477),(1369,1153060608667033757),(1370,105564391079961),(1371,136901815607429),(1372,828761849185280148),(1373,4685765762786892619796),(1374,136901815607460),(1375,15385147558008749203476),(1376,11275468825),(1377,16711590038),(1379,210015244238899),(1380,228702781145136),(1381,9445602261634255134865),(1382,16711589911),(1383,1085481871150940305),(1384,7748497031952146794153035915075636),(1385,140754603188462),(1386,1121513967375269952),(1387,117661570228358),(1388,1121523316177813670),(1389,139649252048921),(1390,8744621485983115149468),(1391,37782510891628420458061844),(1392,633897844481704541626427506832),(1393,1607853794636169276),(1394,436896997980028950),(1395,869298643609600157),(1396,140754603163873),(1397,109413756452999),(1398,1144046262788087982),(1399,66497856833789775383339156),(1400,314470321470415540720478142508),(1401,891803995751981191),(1402,950360688592978068),(1403,9445755388969925075104),(1404,572019280922140720),(1405,77380144655275689210282141),(1406,12148048025),(1407,14020088513050473963580),(1408,1720444884227702831),(1409,77380661420841874503434418),(1410,846777897163571353),(1411,1085498363825406097),(1412,127005942497455),(1413,124830114099726115526074390),(1414,1603389776018030628),(1416,1080981565830127687),(1417,38388006967749041380261936),(1418,140754603065571),(1419,1022420481855627428),(1420,1022418282630906004),(1421,1067447680156934276),(1422,8449626707038779580580),(1423,140754200354985),(1424,1612349146651090982),(1425,67101729398244386383511697),(1426,9298023808193663434908),(1427,8449437547608159715461),(1428,140754603163759),(1429,131403989008559),(1430,77380661434328480975593634),(1431,9445872513895646904477),(1432,1612349146651205670),(1433,999900284091367574),(1434,9445602261634188050582),(1435,8892344050211924091020),(1436,1612345298226176038),(1437,1139531664621265005),(1438,8855301943827497287845),(1439,633902378027517761154865971345),(1440,8855473062466562695209),(1441,1153045212618490032),(1442,101167016370311),(1443,626464157034187868781952508037),(1444,1139516821281816738),(1445,1135011022027219100),(1446,1116998822943662096),(1447,1153061708312805542),(1448,9445881516150320627874),(1449,1130533264211607716),(1450,77380587570812985120686244),(1451,12953493654),(1452,1153027620096901265),(1453,28991823952),(1454,14429913266),(1455,9408956492909435797708),(1456,999887088273989767),(1457,193520556793885),(1458,88514981232656),(1459,24763965520),(1460,999919524538196118),(1461,9445881522749135503548),(1462,136354408882380),(1463,77380587593332631719485585),(1464,13208440776058035019863),(1465,981897982156210240),(1466,140204712902849),(1467,6494033124652764766343),(1468,1540287703248216083),(1469,115461875015701),(1470,1711436584052031547),(1471,136353871487108),(1472,1720444884831576111),(1473,210015244132399),(1474,140754200436905),(1475,103366241058964),(1476,307042983687519092713074475057),(1478,106115490029716),(1479,1148557009375576286),(1480,228704257720327),(1481,9408924967160811790498),(1482,14020966716625669070893),(1483,139101174407321),(1484,119687567288490562035482690),(1486,14429864102),(1487,30528992813381748808515604),(1488,25636626539),(1489,63473212927219888730776961222961381420),(1490,1153061708514517214),(1491,1612345298225651719),(1492,120960709066900),(1493,1153060609606778989),(1494,1153061709319733357),(1496,108312969494662),(1497,127005539819670),(1498,1026940575633997924),(1499,14094897809208564785231),(1500,188022327492615),(1501,8892262985418631422092),(1502,1148557009375428796),(1503,9187519006127710158983),(1504,2271899778577775274351287710793772),(1505,14905446628855839596585),(1506,1085495069049110703),(1507,981902380337037398),(1508,176480140083262),(1509,122060220711062),(1510,572024227247931452),(1511,4686022469615054446621),(1512,2398355985746165415956),(1513,1139547059999326365),(1515,9408924967160811716770),(1516,12953493661),(1521,4612194980717128286268),(1522,633901773564567400001813487778),(1523,77078356174455570609537186),(1524,1612349146651205719),(1525,572025878663102524),(1526,1148557008368713906),(1528,98967322140813),(1529,1148557009912430780),(1530,13577366650332836921392),(1531,1080987069898653895),(1532,193522435891229),(1533,103366442524835),(1534,99515802632220),(1535,1540278906819649555),(1536,20738449505),(1537,572024230268117084),(1538,210015244755054),(1539,1153061709319905485),(1540,8892267488468502978700),(1541,9408979020801432109213),(1542,792721505079361671),(1543,1860047126156558423),(1544,1603350193599430733),(1545,1044928033289609351),(1546,231452566929476),(1547,13209454080476299665487),(1548,14020088513050138124341),(1549,563017030879158301),(1550,23623114769),(1551,12349390871),(1552,12348350487),(1553,77380661420845722727202990),(1554,9445872513900143747292),(1555,9335137974922450845856),(1556,1914160141344555088),(1557,940942028867029691635065167925),(1559,188024743452694),(1560,563003285909954620),(1561,140204713033921),(1562,4169459609949858037808),(1563,4612122918174616682518),(1564,9408924951217289167001),(1565,68915560935102388437680260),(1566,9335178527112722612397),(1567,9335178522162772713645),(1568,1950091627557437476),(1569,1153058409979633848),(1570,9187550532977523703905),(1571,596758434119240263244606505128),(1572,227054990278678),(1573,1153058409979617464),(1574,1121526065091354820),(1575,92369111253032),(1576,815243901531111464),(1577,1121523316177813639),(1578,16711590023),(1579,1139547611097505976),(1580,188023401275414),(1581,1153061707843043503),(1582,1035929081311772840),(1583,12349259815),(1584,9445602261633315610769),(1585,140204712665245),(1586,6789203552227763978280),(1587,1121527164602982497),(1588,1153058409308528824),(1589,6936846554941240811728777253167108),(1590,77380661434330680267309229),(1591,4058747620859629322262),(1592,1544791303614152742),(1593,7121289991448763318417),(1594,1148555360644874433),(1595,1035925232349929606),(1596,1603340847884836900),(1597,8228238735114278961292),(1598,563003285842878486),(1599,563012082338471996),(1600,1126026915805282482),(1601,4612194980714980483113),(1602,16644374553),(1603,1153061708514443439),(1605,4612194980717128286244),(1607,1153061708313141455),(1608,1067452079008948356),(1609,8458398706496569384114272252272660),(1610,9408879933364501004454),(1611,9445872513898734166173),(1612,140754603090127),(1613,1139548160517439645),(1614,9187347846801680384133),(1615,9187347846801680384148),(1616,140204713124062),(1617,1540287703248683030),(1619,1080994217999245484),(1620,1040453574143393927),(1621,9335137996365948010660),(1622,71637304344289428509073540),(1623,9445746397715199426717),(1624,9445881507354093682848),(1625,4868370109736605133493845147959442),(1626,1040457421158686884),(1627,1135039063399170237),(1628,13577312605486631624745),(1630,572017632325795902),(1631,8892253978219376779409),(1632,1148554809747972277),(1633,140204713058479),(1634,70126147164355531113824388),(1635,1044962119492378788),(1636,238048629981232),(1637,1148557009375502556),(1638,1139547611097530552),(1639,1148557009039925468),(1640,140204713017569),(1642,1139547611097522360),(1643,1507491),(1644,1441220604597878837),(1645,1144046262788145329),(1646,680100175360483366),(1647,71335183677961894102401192),(1649,140204377366732),(1650,108209708004950944006864902),(1651,127008962560169),(1652,136901345706141),(1653,981897982155882520),(1654,99516138307731),(1655,14020088513049064284205),(1656,131957436235919),(1657,9445863475360981967008),(1658,463926292795146262),(1659,563017030140698653),(1660,127005942497449),(1661,851279296895164548),(1662,74961813094416702725914684),(1663,1148554810352271544),(1664,9408911456363406213270),(1665,1720444885033427047),(1666,940942028867029695485570416676),(1667,1657386792662081584),(1668,1585335794821365789),(1669,131406002446470),(1670,8560329705974331129990),(1671,131957302001805),(1672,139104932921537),(1673,15033639008),(1675,138003474841748),(1676,792729752825872495),(1677,1148557009912447198),(1679,4686022496006085288016),(1680,14020088513049064382509),(1682,136904701190294),(1683,124809335308436),(1684,23623114829),(1685,136900472651816),(1686,704536),(1687,16710811672),(1688,136905304703000),(1689,139104932995241),(1690,1445688469291941924),(1691,5152328797761643523430703074508974),(1692,262470492037476332790507159556),(1693,11363649242107862130708),(1695,8744747577974843482260),(1696,1121490876557967510),(1697,1085497268072390852),(1698,140754200338601),(1699,626467786025566774630070681732),(1700,309519165997544756919495245870),(1701,12349390983),(1702,1612349146651090995),(1703,1148555360645005505),(1704,13577312604387119996969),(1705,572019281996030039),(1706,5132068672287477190466749028606100),(1709,1035947774888738918),(1710,132506654728337),(1711,1860043276791988246),(1712,8449347462419459481733),(1713,1062975421308764293),(1714,279808000370424893023302664236),(1715,508963389251969046),(1716,1135026966690889852),(1717,1085493419445690537),(1718,1153061707239063705),(1719,981897982156013608),(1721,9445872482559229968544),(1722,7231862353554629075077),(1723,14020088505352482988085),(1724,114859316620739711664037924),(1725,14905446628856040955950),(1726,6198808639032118452264),(1728,1603338098971279396),(1729,792729752423243916),(1731,626464157218677832465591206033),(1732,125906699329705),(1733,1148540514217754688),(1735,140754602959027),(1736,262474421489161483201370275844),(1737,11363649248705133297709),(1738,8781695141208057848015),(1739,123155436830816),(1740,11363685274753373192237),(1742,16644374680),(1745,1477231810236170308),(1746,77380144655277889844166816),(1747,16644235396),(1748,3800484190580791099414),(1749,9187519004480455909527),(1750,76775645027646455489609894),(1751,623994323909329218578687361157),(1752,136354811256985),(1753,8855513642150262997146),(1755,16644177945),(1756,72846340961457692071968918),(1757,1117016417277452433),(1758,136354543165644),(1760,38387564232380473133367375),(1762,77380587539282836839481501),(1763,7121289990348714778769),(1764,115465993148859566883962927),(1765,77380587593326033307549858),(1766,9482747976646218530880),(1768,9335137974920974434457),(1769,140204511453359),(1771,122113314269304002955452469),(1772,508967238280945744),(1773,77078245453459833968918678),(1774,7342632901535245418628),(1775,77380587593326032367927453),(1776,828760199112368275),(1777,8117553768722064375948),(1778,1153058409173942441),(1779,16845684886),(1780,9335183032362221281449),(1781,626473226892744839257891913916),(1782,837764099563724943),(1785,1153061709319823535),(1786,235851083300934),(1787,117661570228367),(1788,140754603188431),(1789,9445872482560236601489),(1790,77379738826908268099944616),(1791,131403988983958),(1792,1153027620096901273),(1793,631419546256495266526410383522),(1794,76473450488741795584081960),(1795,77379554490089513927573649),(1798,101165808427156),(1799,614084757342323854931743940759),(1800,1153061709319962828),(1801,71335183677961894102442152),(1802,7748194942240954521428800699899948),(1803,9445881522748598829230),(1804,9408843893572164190248),(1805,75264155477481682472017972),(1806,2150158270771006118239079124811820),(1808,13577871053489693007913),(1809,8781695141208057888974),(1811,77078245453459833968918681),(1812,11363464594523139973161),(1813,15680241428790008881193),(1814,140204511600833),(1815,77380403053827703516528797),(1816,123616834497173789994262572),(1818,15235219606),(1819,51177428023221085793878941840464576518),(1820,123156577386521),(1821,15100870681),(1823,136901278040116),(1825,11275624473),(1826,63473212937128244748338461938383437868),(1827,1040433780048060578),(1828,140204713115744),(1829,136900472733736),(1830,9445881522747323121688),(1831,8117414157133615865989),(1832,999912927468372113),(1833,1013423726350483601),(1834,932341890627584145),(1835,1139536614974398628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc0b6805b0fe1 0x20cc44282cf066e 0x2a22114c4830d16 0x2d241b689d70986) (w 0xb3c66b8b0b0392 0xc5e06081090d16 0xb3c19b816d06dd 0x3074518883d0fee)) (q (w 0x8a418b87790d16 0xb3c66a42298182 0x22c03a80890452 0x25ec03c40898256) (w 0x64001407992be 0x2b9423683a3089e 0x13a43bc895f1132 0x349435e412b8856))) (q (q (w 0x227c095822981ce 0x386c4d9412b8906 0x257c44c88a511b2 0x1de44aa822912f6) (w 0x2fc21584e90ef6 0x4ae241889f0256 0x22a43438b850d79 0x22404580750256)) (q (w 0x1d44f4890880eb 0x18a46f98b2e8113 0x8a660589de8257 0x22218bc5b70979) (w 0xb46634089940a 0x36ac07f876d1a4e 0x15141698d2501f2 0x56c167836e86f7)))) (q (q (q (w 0x11a41bd8ada8bbb 0x22406088430986 0xdee03a808b016e 0x4aa2fac0c11511) (w 0x19cc58f85f51c86 0x17d626f8d1a8257 0x4ac1bd46498b6e 0x295a095c0890116)) (q (w 0x165c6ec437b897e 0x2624330c56915a6 0x19de21588af0c6e 0x19dc1bdc4af06f5) (w 0x19cc32488451152 0x224241889f115e 0x11b203ac0750256 0x202c3664089889a))) (q (q (w 0x19de0ac8d868c93 0x34a42748b631731 0x1e9603a881c8d9b 0x151469281c51295) (w 0x200624188110856 0x1924052844f08d9 0x20941868562904b 0x64215895f009e)) (q (w 0x10ac36b887584ae 0xb3c524494b9036 0x252c404868b13b3 0x120c4088801100a) (w 0x1e9441088071036 0x2c32400c0750116 0x125c27b8d270f0e 0x130c6ef84f5178a))))) (q (q (q (q (w 0x1e402787709297 0x1f524efc80b0a36 0x34a41a7834d049a 0xd6c1b08b6309d2) (w 0xc344ef872b0ef2 0x252c3ff80c5017a 0x7cc40488130322 0x202c69982cf100a)) (q (w 0x204440b8803100e 0x208404580b70906 0x1d42a086870b8e 0x22e3d2880119aa) (w 0x200c33c8e4d1321 0x10ac12b856283e7 0x2004422881a9003 0x7cc402880911b6))) (q (q (w 0x20443398629163e 0x201c04587a50906 0x1214484407580ea 0x95c12d87e68117) (w 0x19441498adc83e7 0x1e966f382c10caa 0x237a4a5c07f0131 0x237e3e187c9016e)) (q (w 0x36924c8c1611ba1 0x19524efc6550c5a 0x251e17e830d128e 0x21c44f58df916d5) (w 0x301c6c5866c93d3 0x278408549eb8c52 0x257c4bb829c93c3 0x281636e86db13ba)))) (q (q (q (w 0x42a50dcc2108e1 0x14ec6234a05940a 0x130c0ad89de9463 0x29260608a0493bf) (w 0x1fca52bc6110571 0x17fc5004a89885a 0x28440a94a018896 0x28460428e55029a)) (q (w 0x184a547c8711321 0xb846f24aa385e2 0x8141c28aa2958b 0xf640098009001e) (w 0x211464c84d709fa 0x195466186291942 0x301c3148ccb10aa 0x155c60787169547))) (q (q (w 0x351a56ec59709f2 0xa1c56e8bb50a8e 0xe041c3830d0c26 0x6046ad8d6f070a) (w 0xf640098009001e 0x211464c8ad313d6 0x12bc2618c070c52 0x16c42fa41819546)) (q (w 0x6065c2818087b3 0x234c2fac145057d 0x11aa422cca1059e 0x257c2ab89eb8c06) (w 0x1e3e3c78787152a 0xae415d81b519b9 0x201416789c69547 0x1744ec49c7908e)))))) (q (q (q (q (q (w 0x325a4e3c487138e 0x18ac61249d98986 0x31342d68461097a 0x146256ec57d18ce) (w 0x26d43294b0d88c2 0x2b4a4dac2b10c16 0x3744ae4b0f8b62 0x64c1c6850692bb)) (q (w 0x2e2e5a48dca8327 0x80a4efc33713bd 0x2b40724b998b2e 0x2ebe29f8e029737) (w 0x273442b86071561 0x151c2be8c2518ae 0x2736243880890af 0x54a558c27d03d5))) (q (q (w 0x128c2754bd58082 0x91c1af4bdb884a 0x194405b8d1697bb 0xd3c5ee47c38f86) (w 0x2f7e135820497bb 0x2f860b982cd06e5 0x140e28185fb0ea1 0x212a5f7c2cd1c01)) (q (w 0x18245d54bfb97f6 0x237e4aa88df07de 0x15b42e582891c89 0x93c12483ef0aae) (w 0x5e6166817887df 0x37416c89b512b9 0x130c070833c8adb 0x1dce3b984aa867b)))) (q (q (q (w 0x35524aec1f918e5 0xe9c4c649b58986 0x257c0be498d8b36 0x2884454417d92f6) (w 0xc4412683609757 0x197c11a85a6981f 0x254e2fd89530cbf 0x2576166895d0f81)) (q (w 0xe842ff803b08e1 0x9ac5084c219286 0x311e0078384985b 0x13a4273849d0851) (w 0x1bdc2b387528853 0x250c61085fb089a 0x25ec5d0879112be 0x180401180a48def))) (q (q (w 0xf46c9892d032e 0x1894236846b1506 0x2e9c71b4023889a 0xf0400e838e807b) (w 0x30c05d86b89743 0x13a41de84709843 0x21ae07c886a98cf 0x1442639c0751029)) (q (w 0x1104644c3eb07d2 0x7ee06081fa991b 0x2ab264bc44f0ee1 0x3fc1604aad88a6) (w 0x2ffe2278bfe994b 0xf361d08b790799 0x2a4265dcd911521 0x1aaa661c0eb0752))))) (q (q (q (q (w 0x3292663c6f500a6 0x27e43864ca58396 0x33560d58d6299a7 0x3376343868f1185) (w 0x24da670c5031181 0x18dc4d289210a06 0x338445d4d1599ba 0x269468a868b19c3)) (q (w 0x26f268accdd0c6e 0xb343c3895f1436 0x230c0c883a118f2 0x245444889211156) (w 0x37e43214a1b8ad2 0x24dc281893f12f2 0x24844618a1b151e 0x22524bccd15090e))) (q (q (w 0x286e444888f0a06 0x24da68bcc071c21 0x18a44a38d171002 0x6d43254d1b9122) (w 0x257c4de894708e2 0x192e1d087870f1e 0x250c2388ba7192d 0xe843e187630f26)) (q (w 0xd341a7857a8f1f 0x20fc1868a5f07ae 0x15a43c784990986 0x64c63c83890716) (w 0x24fc281864b0a0e 0x13e408386371a36 0x15ee44889210322 0x2002325c95718f1)))) (q (q (q (w 0x10ac32585691292 0x6443148675126e 0x22ac48a88911242 0x2e9c02a8c968f87) (w 0x257c3c8894308e2 0x26f24abc3a10f0e 0x24a438b8c5f98be 0x436233810d016e)) (q (w 0x1dac2d18b891991 0x26a423589a7093a 0x432494c5030742 0x180c225829b1802) (w 0x202c18680f51252 0x1922086c191020e 0xa8459c828b0372 0x252454a87970aae))) (q (q (w 0x11ac304876b0ece 0x130c06b8a0108ce 0xe2c2b4810d107e 0x141c0c98c790712) (w 0x15ec3e1893f12ae 0x22ac27c81910742 0x242448a88911242 0x25e424381070c6e)) (q (w 0xf5c2268b88821b 0x21f2225c92907f2 0x15ee68a8891138e 0x271c3e1c05d1011) (w 0x15ec68a810d0466 0x24a635e88068af7 0xf364af87910799 0x13a402680530ef2))))))) (q (q (q (q (q (q (w 0x223c4d3c42b12f3 0x21fc40284f90302 0x271e1aa8891110e 0x6061aa81811a2d) (w 0x18a446d88011035 0x205246dc9c700ba 0x280644489c780ba 0x4342bd818111b6)) (q (w 0x236e51c88848303 0x1c420c0c10d0302 0x97e12f86b38d66 0xd840cb834d069e) (w 0x15a417e850506b6 0x3812388c6510caa 0x9ac35f85f70b6a 0x16d64238b6f040a))) (q (q (w 0x18ac2da86191545 0x1264388860b0c5a 0x1cac3bc878709ce 0x109421686f70fce) (w 0x225427c8979083a 0x222c443887f100a 0x16d62e388911112 0x1ffc675830d0895)) (q (w 0x126426184af097e 0x15a41c4838b0f1e 0x255c63c85070326 0x204c41084f90322) (w 0x171c02e86371016 0x206a225c5b5138e 0x16d641085079aa6 0x112c50d89c700ba)))) (q (q (q (w 0x4342bd818111b6 0x19cc34385b48303 0x1a1c244444b903a 0x17450d457b88d2) (w 0x112c2bd8c850ce6 0x4345008181021a 0x434494810d11b6 0x1214241881c821b)) (q (w 0x2242225c10d0303 0x38ec086457b8906 0x140c49f410d8896 0x16d624388048897) (w 0xb1c35fc28f1545 0x1bde0868915103a 0x121c4098a090d7d 0x1bde08682970dee))) (q (q (w 0xb2435f4711990a 0x1bdc388805d110e 0x12fc517410d821a 0xb6619882d90ada) (w 0x1e622b6c05d1039 0x28842b646ad8d5a 0x140c48646bf9122 0x248424389c68def)) (q (w 0x273a086c10d1112 0x121440e4711869a 0x255e54780748f1f 0x18a43348c0719c5) (w 0x237e54a88de8cd3 0x1d8a4e3c7850ef6 0x287a46fc76b11be 0x11aa500c6031882))))) (q (q (q (q (w 0x13a446f8a01077a 0xc340c889c716c6 0xe2c0118ba2877b 0x25543e4895f12f6) (w 0x1e143bd8779152a 0x139c1fc8247049a 0xef424c864307ae 0x8e49588e1061a)) (q (w 0x1de44e38849128d 0x10b458387f8848f 0x377c2d7824709d2 0x8c41f84c309ea) (w 0x41c2e388710a36 0x24fc48a80751156 0x4344ab88c30cd2 0x1d52011c6bf1122))) (q (q (w 0x12042278115093a 0x1546a88a790cba 0x1ec454d835f009e 0x168418883010e6a) (w 0x20043c287790efe 0x2be421584e90cca 0x21d4649411584ae 0x10ac274877b0ef2)) (q (w 0x20fc28788ab0986 0x23844958915022a 0x19aa123c107126e 0x1d21dec6290dfe) (w 0x454123883f0a1e 0x238412b83bd127e 0x24dc21589151256 0x91e2158b5a822b)))) (q (q (q (w 0x296c0da84970ef1 0x22ac123870303a2 0x230c16c856c848f 0x5e216cc891022a) (w 0x25ec20083ef05fa 0x1dec3bc8a9512aa 0x91449588e10f0a 0x91c52d82590ff2)) (q (w 0x245416c80751156 0x224408a88c3126e 0x5e44f4893e82f3 0x8c2aa81151186) (w 0x8e4488909021a 0x1ea432183f90b51 0x15a411a870f0cae 0x32e417e83110602))) (q (q (w 0x1ec41af83611aa2 0x24ac3c2877f0e6a 0x13a449f862904ae 0x122208ac42b0a36) (w 0x5e6234833d02ae 0x24fc0bc8115107d 0x22444848637134a 0x1a8c5cb856c822b)) (q (w 0x24dc44881150cb6 0xdac02d8b4c822b 0x39c3e081f902c2 0x72402a8b4911b2) (w 0x1dec3bc8955092e 0xb34438892b11c2 0x196c351842b09d2 0x245403a89371212)))))) (q (q (q (q (q (w 0x91e186880082f3 0x16e40e4896f1765 0x55c07a89b50e02 0x91c41f80d70c52) (w 0x22ac0bc89a5127e 0x24dc2aa811500ea 0x21c4484810d0c6e 0x19da08ac0231122)) (q (w 0xc2c44041799aba 0x7441b0834d006a 0x1cd45ee870306be 0x2b1c4128d3a806b) (w 0x1e1454a830d06ae 0x1543bc897b12be 0x2941504247809e 0x1540278079048e))) (q (q (w 0x1e1454a87790322 0x5e2123c785006a 0x91c274417981ae 0x2a0c3128ba2848f) (w 0xd44bd8bdd049a 0x9663c287790e6a 0x139c24c887102f1 0x91c20f842504b2)) (q (w 0x238449585c7020e 0x245402d87f90a36 0x1b1a0bcc29700ea 0x9345e1888d0512) (w 0x1f241dd846a85b3 0xd8401a872d0ed6 0x2d8c500874f05b2 0x9640bc883f061a)))) (q (q (q (w 0x146c123841f084a 0x41c2e3892b11c2 0x24540c8829700ea 0x1fe201ac891021a) (w 0x1afc455417980b6 0x19d466e893f006a 0x8e4848023022a 0x1e0a01ac48700e9)) (q (w 0x34c628811580ba 0x72451a8a2d156e 0xa3c62a8cd70572 0x121c08680750592) (w 0x3672011c023021b 0x8e0118485021a 0x14bc123c4110b81 0x18246f38479047e))) (q (q (w 0x23ca12cc66d0cde 0x38c59342d988fa 0xb6616c892a8603 0x142c10f85d90b21) (w 0x2cb455e8bf30892 0x306445e433d8f8e 0xb3c15d43bb914a 0xfbe3438adc877b)) (q (w 0x1206252831b1489 0x15e224bc5691831 0x12945f143e387c6 0x2fa40cb8d6489eb) (w 0x1d9c4aa879718f2 0x17ec310846f0ec6 0xe842b5863d1222 0x16a63e287871822))))) (q (q (q (q (w 0x2b5a2d7c5e91bc9 0xaf42d6847715d6 0xdca2ecc5330a6a 0x17a617081eb0c2a) (w 0x19b22e9c7b70ba5 0x35cc44844c98992 0x174348848310e2 0x337a0c0c18102ce)) (q (w 0x391a10ec513043a 0x185627d8539030a 0xee232ec4b11559 0x6408543b988ee) (w 0xa3c6d382c08cd3 0x195c31486a28d23 0x5d404f46598cb2 0x1b1e18c8e288d7f))) (q (q (w 0x2c0a37fc53d0a29 0x8541028a6d05e2 0xbc662d837306de 0x173a3c3c29304e9) (w 0x13e42d447a99aca 0x1ede573836e8b53 0x260c651484982e2 0x1b7436d89dd12be)) (q (w 0x331243ac0c10216 0x121c43848818a8e 0x23663398e16917b 0x3432401c8bd1005) (w 0x6260c48185001a 0x145a1f0c3e11b45 0x106468048bd8b12 0xeda20cc1530826)))) (q (q (q (w 0x307c5484407880e 0x1c47148df8b32 0xd1a003c00d0022 0x365fd82ad01c2) (w 0x335a4a3c47d0311 0x200c02e884705a6 0x1acc12e4007800e 0x175c2e7822f0d67)) (q (w 0x238a117c56b060e 0x260e3ba895788fa 0x324dac6a50cd5 0x8040c1818703ee) (w 0x96c1b0400d9096 0x1a140b38cb0830f 0x7de0818b2282cf 0x273a100c54510a5))) (q (q (w 0x8fc2e14853873e 0x327a4e3c5350a62 0x28ca500c28f0e42 0x286e562854b0d16) (w 0x19bc1b988b306dd 0x12945fe84669167 0xbf45464a1f8932 0x15ac47586410316)) (q (w 0x1c10048eb92c6 0x28be24186f2945b 0x28ba51cc54b1465 0x16bc5da4a8d9aa6) (w 0xb74532877b11d6 0x1db45f6875f143e 0x28b43bb83871aa6 0x255c5e38381070a)))))))) (q (q (q (q (q (q (q (w 0x1c1ea83c9079e 0xf241e78a2f051e 0x4522d7c00707aa 0x16bc3acc759090e) (w 0x145c10d8aee8b5f 0x84c58e48eb9a7e 0xc64539822e945f 0x257c3d887790b52)) (q (w 0x1ddc2158ca30ece 0x120c533875b0de6 0xe1c2e3867f1436 0x2f1c1c083770eae) (w 0xf541e483cf12ae 0x16bc3d981cf000e 0x15144e3422f86aa 0x8bc3b68a8d0eee))) (q (q (w 0x2f1c1c183870b8e 0xf541e483cf12ae 0xa6431e422f800e 0x25544b1860518f2) (w 0x15ac30f8b710f26 0x182c611429989f2 0x1db433f82bb13c6 0x255c5e387770532)) (q (w 0x16bc3d983d5079e 0xf2431b8a390eb6 0x171c1c380070702 0x271a14cc0e705c2) (w 0xa642a28a670cfe 0x1c1e78383045e 0x16a2117c5c7070e 0x37d43cc42999abe)))) (q (q (q (w 0xb4c15f81b51672 0xa6407387770742 0x2f1c1bb8a2d0eee 0x1d6c1ea83cf12ae) (w 0xe041e486371472 0xc3c2e38387000e 0x16bc3d9822f0eba 0x218424c8718845f)) (q (w 0x1db431486731bca 0x171c24186f30ea2 0x2f1c2d780350eee 0xf541e483cf12ae) (w 0x8bc3af82d3000e 0xa662ff8978845f 0x73c1bb84870f06 0x1bcc2158957178e))) (q (q (w 0xf241e7822f0906 0x1dda117c00707aa 0x1d64003822f0402 0x8be2cc851c8403) (w 0x238a2d4cdc9139d 0x7142aa42018402 0x11ba2aac5390a62 0x14ec65b446f8bf6)) (q (w 0x6ac66a8b870a2a 0x145a2d7c4fb072e 0x37aa302c2a5146e 0x190c233860908a6) (w 0xa9e03a82a7054a 0x1826676845505ed 0x18542dd84bd054d 0x21c4316862b040a))))) (q (q (q (q (w 0x16dc25b86a28de7 0x142c15386570ca6 0x14e429a853b0a1a 0x1bcc29688e30396) (w 0xa940d481ab09f6 0x238c0e58690854f 0x2c04386450b8356 0x215c086450d911a)) (q (w 0xb0c5a28b568de7 0x2ec3554751851e 0x258c54285568eb3 0x258c6bc479993ba) (w 0x4246b34a1b93ba 0x208447e812b124a 0x18dc554848708fa 0x1a264578689121a))) (q (q (w 0xf32516c54d1561 0x35021e6c053009a 0x67451bc87910d6 0x67649f88af0346) (w 0x67451ccadb1041 0x25a0cec93f090e 0x5b4206c0a1081a 0xb3c34a8c4a94cf)) (q (w 0x299450d877a950b 0x2a3e0ad813a951b 0x2ab62a3857f0a21 0x2082558c26715cd) (w 0x121c51c4ac580ba 0x121c49f4a39927e 0x23f427c89a6958f 0x249448c893b121a)))) (q (q (q (w 0x35145c2848308fa 0x269e0e788e9163e 0x208256ec41f15c9 0x74c1b349a7934e) (w 0x74e4d388c710f2 0xd9e0ad82e106d5 0xd9c57381bf0bd1 0x231c43c815b03a6)) (q (w 0x69c645891883a7 0x1a5449d818b146e 0xef21b3c697121a 0x67c435876d052a) (w 0x210c25287bd06ce 0x231c34b890d03a6 0x2b1c4d389a5134e 0x2fa20e9c93f1472))) (q (q (w 0x1d44928c790b96 0x1e3438b8791052e 0xd8438483678e3a 0x1a844ee872d0316) (w 0x1d8427183550b8e 0x28e456389a703a6 0xd4a1dec93f033a 0x24941af84f90462)) (q (w 0x11f447e807506ce 0x1a841de82ff0616 0xa5c0c589330b8e 0x1d8427189a706aa) (w 0x24fc51c8ac703a6 0x1c5c3c8819d1232 0xf3217fc9dd0e5a 0xd9e27c81cf11d2)))))) (q (q (q (q (q (w 0x249416981c503d5 0x24ec2a688fd06ce 0xd84122891908fa 0x1cb417f8aa9061e) (w 0x20844d3871713ba 0x67451c8ac703a6 0x16543b641eb927e 0xc3415e88430386)) (q (w 0xbfe14f82a1050e 0x1db414d81c30279 0x210c4a08595061e 0xb4c17f80c10d12) (w 0x4f643582970316 0x250442184c30271 0x4e617e830f061a 0x6d40e28da91249))) (q (q (w 0xa6c14386030572 0xb4c6a080e70272 0x4f4013819f0056 0x24640f5847d11fa) (w 0x20844d3818b10f2 0x67451c8ac703a6 0x68451b4139927e 0x28e449f8139034e)) (q (w 0xaec14982048273 0x12c45338008827b 0x12c4004419d8982 0xc6c15041d38982) (w 0x15cc32041eb8182 0x8b41a942ff863a 0x4cc1a1813a863b 0xd9e27d86fe8687)))) (q (q (q (w 0x19aa1dec4d50979 0xd4451459595c2 0x31bc0738d40806b 0x1d4451886709f2) (w 0xdec42a8487021a 0x212c5698df90b2e 0x11f444e88ad0ce6 0x37e41bd45e99142)) (q (w 0x37e4322437b8ce6 0xdec4c485891942 0x22b4339865b0bd2 0x22a46a9803486f7) (w 0xdec4578c57006b 0x34cc01a45e9915a 0xdec45785e9021a 0x1744034035915a))) (q (q (w 0xb4c43d837b890e 0x11f444e4035806a 0x39201ac0350bd3 0xd471f4645800a) (w 0x1ba456888a0806b 0x1dec3bc896312f6 0x1a2601a861f14ca 0x257c200805318d5)) (q (w 0x128445288990ef2 0x1a2601a86890936 0x29da37fc16306e5 0x2c5462247098cfe) (w 0x1c8e26e87228ec3 0x5423c3c78706d9 0x9a457347bd823a 0x21ae44b815b06de))))) (q (q (q (q (w 0x342a127c24f0bad 0xae415f896f01fe 0x2ac41b7408f811e 0x2d245f2487986e6) (w 0x15fc6a1426984d2 0x172427548ad897a 0x262608184788b93 0x269e029804d14f1)) (q (w 0x28de081815b029d 0xf8a51ccdb30ce1 0x348431d838f0ae2 0x17e427c879f0e72) (w 0x14c1e686b50d4e 0x1dec4b183c1009a 0x257c5bc877d141a 0x273a1c7c4eb0ef2))) (q (q (w 0x176c32a43e3928a 0x1a3c134479f8cae 0x299e33c8df884d3 0xade30882b708f1) (w 0x2ac62d884d9171d 0x301a32fc65f0cc5 0xdc1d54ac78cea 0x5640fb40378782)) (q (w 0xeae20f84e483ef 0x2b4614a80fd0579 0x1d4a570c68f1715 0x1e762d189430f3a) (w 0x1912555c4b11555 0x12c46f146458016 0x2bbe1c98ba895d7 0x2a4a04ec07f0139)))) (q (q (q (w 0x2a4e1338a3b15ce 0x2e92580c3971751 0x111c1fb4b038d06 0x2c5633a89e6960f) (w 0x12021d7c101075d 0x258c54e4b1d8c3e 0x25ec6024a9d92aa 0x30c3ac4b278e2e)) (q (w 0x2cb630582b88eb3 0x2ce640780c11061 0x11c423585ff0075 0xfda2ffc79112be) (w 0x2852033c39300ce 0xad435d445988b2 0x2b5a15ac28f0556 0xb0420886bb81fa))) (q (q (w 0xa3c00585350a66 0x34c15a4a1589f6 0x184c17b82f5142a 0xad614784fb08aa) (w 0x144c11180d3055d 0x13ec0e482050352 0x285615a8011051e 0x285414780ad0581)) (q (w 0x144c11182ae968b 0x1aec5d94b5b8352 0x10445a28b5b040a 0xad450a85350a66) (w 0xa3c27d800b0022 0xad602282c08023 0x16b4147852f15ae 0x72c0d588e28a5f))))))) (q (q (q (q (q (q (w 0x14544e983808d77 0x176c3e386ba942b 0x14bc29a81cb142a 0x14440c484fb0022) (w 0x14d40e58a151762 0x62400884fb0a5e 0xe0c0d58a148a5f 0x13ec29985310396)) (q (w 0x1dba35dc1890022 0x28540d5876f8402 0x72c15a8534968b 0x4414784fb168a) (w 0x1f1c4714b5b8312 0x14bc5ad4b6f8bb6 0x2dbc298452f8d76 0x6ac5d883830a22))) (q (q (w 0x13ec0088a15168a 0xecc5134011800e 0x13ec29780110707 0x241ca88bc8023) (w 0xb0c15c452f8356 0xb1c6f08ddc8a63 0x367235dc28f01b2 0x14a435d853f0a7a)) (q (w 0x18d2294c011000e 0xe4423384bf09ba 0x4a35dc49508a2 0x11e424a86bb09b6) (w 0x14a407e8ced0c12 0x13ec14784510c26 0x191c1f98cb6892b 0x2c040d58cd5055e)))) (q (q (q (w 0x191e0e582c087e7 0x38c1f946bb820a 0x255c069849487e7 0x114430986bb07e6) (w 0x4429d828f09f6 0x6a419d82ae87e7 0xa3c5d982048677 0xb1c6ce4495800e)) (q (w 0xa3c30484951572 0x34c008853f0a7a 0x2cac30a460989f6 0x2ae419087210d77) (w 0x1c14782c3171a 0x1aec10243218a52 0x3e430446bb85ea 0x18d41e885c28c13))) (q (q (w 0x22f43178316917b 0x33541c081cb0a72 0xabc19c82230c0a 0x13ec0fa81f90352) (w 0x4429d8007051e 0x1fb2111c6090a52 0x18541028e570b76 0x18ac316833b054e)) (q (w 0x14a4003828f09f6 0x14f41f988f9058e 0x16bc34842a78022 0x149c2dc86350796) (w 0x14a40038615040a 0xaba18bc0110a7a 0x88c18b82f50a16 0x1824008853d054e))))) (q (q (q (q (w 0x88e27d828f0c26 0x88c55c86bb0555 0x1c14784fb0c26 0x57465742238a52) (w 0x13041f5848918f6 0xd1c34e8cb71046 0x14bc72b8c46854f 0x1c1528517054e)) (q (w 0x195a152c453097a 0x3fc1c242a7897e 0xb1c15282af0356 0x8142dc8b2b0b76) (w 0xa3c27d8615092a 0x4429d80070a7a 0x88c30483f30a52 0x14f429f8c84854b))) (q (q (w 0x4429e881d0022 0x92c1298352862f 0xcee1478ca48673 0xcec1c280d9062d) (w 0x182400383210446 0x38c19d83c881b3 0x366304800701b2 0xabc2c583290549)) (q (w 0x6ac66a85af0642 0x36419d876f01c6 0x4429d828f09f6 0x10d404d40118c12) (w 0x13ec72b40d9810e 0x88e31482a68357 0x88c67d821b175d 0x162400884fb0356)))) (q (q (q (w 0x6ae00786470526 0x41456c8cd10911 0x16240d5804501ee 0xb020d5c00f0396) (w 0x12d41fb84f31b1e 0x19140b684468447 0x2a32152cba907ee 0x24f441f89090636)) (q (w 0x126426088ab126e 0xafc1738371054a 0x122422884790cce 0x72c29c8ad90446) (w 0x13ec28b8bf10316 0xafa111cce70022 0xdaa087c1cb021e 0x95c55242a5859a))) (q (q (w 0x224449b88c31212 0x165c24c810f054a 0xa9e24281cb0a72 0xa9c1fb8af3088d) (w 0x6b45178223090a 0x12f428b8cfb17e2 0x2b64673800f0022 0x6ac07f81cb09f6)) (q (w 0x3292111c76f000e 0x88c2c682050526 0x72c27d85390b72 0x88e003876f001e) (w 0x1634153c4bd0a21 0xa4c29285b9040a 0x1a146f382c10cd6 0x267c10242af89f6)))))) (q (q (q (q (q (w 0x14fc65a8a530342 0xc5c17382be862f 0x1141578011097a 0x1c24181cb001e) (w 0x3132157c76f0446 0x349425e83671922 0xecc00882af0912 0xabe3b78223008a)) (q (w 0x43e091810f0299 0x43c26080ab160d 0x6b410981f90b1a 0x114007801117e2) (w 0x12f43b782230082 0x26d2055c2af090a 0x14943e08de7059a 0x2ac28b85150b1a))) (q (q (w 0x13ec25e8487090a 0x1c0d5800f0396 0xabc3b78223008a 0x11c0d08c128157) (w 0x11415780ab0a7e 0x11e3b780070446 0x2ae0e583b11929 0x12f41538cad06cd)) (q (w 0x3132087c53d09f6 0x18d20d5c3f507e2 0xf2c270421383fa 0x12c53c4223878e) (w 0x126c3ea431780a2 0xc8669484e709d2 0xff42bc838d0781 0xca62ad874f0802)))) (q (q (q (w 0x113c194803314f1 0x3014238846b089a 0x1c343878a9b0f42 0x3012194c97b12be) (w 0x1fb219dc951046a 0x5421e0c4ad096a 0x1a0c64c43f38236 0xee602283b887fb)) (q (w 0x394a06ac16901a9 0x18bc264416982ca 0x12b62298aaa892b 0x277a264c675161d) (w 0x19cc19e44e18d1e 0x106626f8418867b 0x2c8a279c0df1ac1 0x3d44ae450b82b2))) (q (q (w 0x14be1ce8adc8a53 0x2aba29dc16d1525 0xf740bd45798176 0xf3602e83cc82f7) (w 0x4ea14cc37d0531 0xdf65f883430436 0xf764118d3f0685 0xf121ddc5590775)) (q (w 0x3a441d828d0aba 0x157c0f88c1901d6 0x7c641d83c50ab2 0x464146c0090edd) (w 0x7d4592455d823a 0x7f42e086708b5f 0x182630f86e88c0b 0x2a6a30ac31b1301))))) (q (q (q (q (w 0x349c28a462d934e 0x812323c1a7072e 0x38d44f1868f9ad6 0x183c149868e8d23) (w 0x1aee3808c9a8d1f 0x1a4615d82930d21 0x1e8626b815716d1 0x17623eac393005d)) (q (w 0xa4c4e245d9838a 0x28e24aec1c505a6 0xa124c0c62f023a 0xdbc10a859519e6) (w 0x16ac3b0421586e6 0x135c33645958cf6 0x354c49147618c5e 0x26d6243893c933f))) (q (q (w 0x31b215ec28f0579 0xd7448849c5866a 0x22aa181c303069a 0x6dc28f435d86f6) (w 0x2cac62e41b78b3a 0x147e13b8bde86f7 0x2412488c4a10e9d 0xc4e189824d132a)) (q (w 0x1cac399878102f9 0x13d618a84f4932b 0x277e3bd85fb1485 0x21ea50acdab1a49) (w 0x296a513ca1506ba 0x1a26241889f0d12 0x339a517c9a70ea5 0x289a51ccd2508ee)))) (q (q (q (w 0xb4c67c4a2788fa 0x289c307835d10f6 0xf361e6877886bb 0x227c44c84f909ce) (w 0x13435c487b8906 0x1e5c02e8ce4944f 0x289c0008b790ece 0x229425083c50df6)) (q (w 0x227c43d849b1132 0x602980350906 0x420f805d12f1 0x226423e889d10ce) (w 0x120c44f8487100e 0xd7445188a109f2 0x1aac37a85fe8003 0x3a43bc805d00a6))) (q (q (w 0x10ac6b384e9009a 0xd6241889f1132 0x22a433d8d450d79 0x1a4201ac807006a) (w 0x7b2348c2d31096 0x10b40d387e904fa 0x3fc07c8ae50f66 0x120c44f869101ce)) (q (w 0x22a449482d30a8e 0x219c01a88af0d12 0xd744518487100e 0x90a000c5e90002) (w 0x1a1424a40358b72 0x8145368a0e86bb 0x1a2620f84e88bd3 0x1a4623886691b21))))))))) (q (q (q (q (q (q (q (q (w 0x128427283df0c75 0xc8c43c821487bf 0x15cc12743238d0a 0x1af6250870a849f) (w 0x266a3d9cde90cad 0x89458d47e98936 0x600088aa844b 0x28622b2c4130ac9)) (q (w 0x1c8400048078c3e 0xcc619880009097 0x360a433c62f0cd9 0x204a43ccae70a76) (w 0x13645af487b890e 0x22664568b7289b3 0xd22426c84d0001 0x30cc0fa81fd1596))) (q (q (w 0xdec6fe8c5d046e 0x28ec37f42378572 0x335c11b82930693 0x8de28d8ac10cfe) (w 0x19fc10a81450cdd 0xdec293861a913b 0x19fc15c82bb113a 0x85429385f4913b)) (q (w 0x199210ac67f0c36 0x222448f8a891682 0x31d46a78597042a 0x85611b889d0c16) (w 0x8de06f80d10edd 0x384a293c38910dd 0x31dc6c145df8bbe 0x105c0a645f5839a)))) (q (q (q (w 0xb0c0004417829e 0x41407e876e8587 0x21be07c876e8ccb 0x23c3c7871bf9) (w 0x2884000489d9726 0x22865ec8000913f 0x207a451c72506a1 0x12840ff48a5936a)) (q (w 0x228e38288a283ff 0x22a634a867f0b85 0x14f427d859306cd 0x1140a94593835a) (w 0x174e2e983609157 0x2a5451189eb0535 0x22be60287df0fb2 0xb4c2ecc68f0bb1))) (q (q (w 0x1c243881f13fe 0x1a3e27d853d178a 0x35142f281e50bb1 0x13ec29e8bc505a6) (w 0x72c2f58c5283cb 0x179614a8bb10bb3 0x2efc1c080f90575 0x1444289802d0bca)) (q (w 0x13ec62285db0c2e 0x29f429645db8a7a 0x3e443b846508ba 0x144c2fb8bb107d2) (w 0x440f285df0b5a 0x117629e84fb188a 0x8140bf84590025 0x2f1422e85810afe))))) (q (q (q (q (w 0x14f427d8c450b5a 0x72c15a8c5282ff 0x8120bfc5db02fe 0x2ab42c08009142e) (w 0x2f140bf8c4d1102 0x13ec62281e50b5a 0x20c20bfc0110a7a 0x22bc403809702b2)) (q (w 0xfa422183830082 0x8745d8818b0272 0xe6c28885130bee 0xacc1028ad90b02) (w 0x5fc14382950526 0x165c27185db18d2 0xc3c2d68bc507f6 0x13ec62281e50bbe))) (q (q (w 0x251c00880010a7a 0x11941be417f8a7a 0x12640ac85110a26 0x306431f87e10ad2) (w 0x1cd44b187ff04aa 0x30143ef87d719ee 0x121c40288210c3e 0x876000830f06aa)) (q (w 0x66a0bfc17f0d1d 0x30520cdc29d0176 0x32e451987af0712 0x2014157842b0796) (w 0x442438d31043a 0x14f427d8c450b2e 0xe6c1d8800b02fe 0x3c415d42b598a6)))) (q (q (q (w 0x33aa1bec29505aa 0x8743178789021e 0xad43b7837d0a5a 0x13ec62285970022) (w 0x207a10ec17f0a7a 0x285410e82b5890e 0x43c009421d89f6 0x14b445e862f0f12)) (q (w 0x164c0fc81f509f6 0x185c433410f8022 0x2bb415782bf09ae 0x72c62983b1008a) (w 0x164c0fa810f0ede 0x4450a821d020e 0x5fc29e84fb188a 0x185c336421d88fa))) (q (q (w 0xd842fe8d34855f 0xdf64ff830f14de 0xad43df830f0ba5 0x31142cb81f306fa) (w 0xd9c0d3818b0ad2 0x313424380110002 0x5fc27d853d072a 0x270c44741f3843a)) (q (w 0x121c1b381a703e6 0x7ce10e817f072a 0x50c0a382af0575 0x18440f980a10136) (w 0x7242f48a6d167a 0x11f456b8535138e 0x31341b3858d034e 0xf1c0d58395191a)))))) (q (q (q (q (q (w 0xd54271853d09f6 0x874002817f000e 0x5fc29e84fb149a 0x28e450a4147843a) (w 0x203c538817f89f6 0x11f4008814700ea 0xbdc1024147890e 0x119409d813500d2)) (q (w 0x28c20d5ce4f1102 0x2d940d582fd1482 0x20ac60e84b10fd6 0x1f7424089630f02) (w 0x213c2cb8c050fae 0x31142d6889908a6 0x231430f80010a7a 0x13ec1fd88c707de))) (q (q (w 0x31140f28011178a 0x2a140a3853d09f6 0x6ae0bf8ab48023 0x27320f2c4d716d1) (w 0xf3a0a3c1470356 0xf1c6298a4d021e 0x14f427d88a915da 0x31a433f868b000e)) (q (w 0x176456b410f859e 0x43c0e485bb15b2 0x33e2087c2cf08fa 0x43c167853d12ba) (w 0x13ec6228011028e 0x17f460c40118a7a 0x4424188da821f 0x51e24188ec8023)))) (q (q (q (w 0x460bf84870021 0x183c42884771429 0x71416982b9057e 0x29a4238417f8a8a) (w 0x393c0de82008357 0x8761878be283e7 0xabe06180bb144d 0xc5a1b3c04d1c6d)) (q (w 0x18844b4437d97fe 0xfa616a8a28872b 0xc8a087c10f0539 0x92c1b3432382e2) (w 0x17ec67b800286cf 0x1b944ce86690216 0x1de44af8bff0f0a 0x5fc550400389ce))) (q (q (w 0x1d440f43ef9a62 0x204c1f4880f1906 0xb541f7801100ba 0x20621fdc2c90002) (w 0x1e1443485d71c62 0x1b8437289630f62 0x14bc3a944438dba 0x114e05d8109134e)) (q (w 0x1cd454a836706c1 0x42c41d88190f0a 0x24b21b3c053061e 0xd9c36e844313ba) (w 0x87463f849b08a6 0x224c10ec30f0ad6 0x21f4441842b0256 0x222c43f8887100a))))) (q (q (q (q (w 0xfbc0bf801107f6 0xb2400082cf05aa 0x136c23c412b88fa 0xfee2348d2c86cf) (w 0x1c82221c4f5104d 0x11661478ab71612 0xad222ec0231a5d 0x5fc22e89cd1906)) (q (w 0x21ec02e83ef0022 0x370222ec01100ba 0x128424d874f0b3e 0x187c1a5864f0e1a) (w 0x1c2441044658856 0x119223bc4870ffe 0xc1c18d84770fa6 0x15ac41782fd0632))) (q (q (w 0x8c15a81911016 0xbc430d44659a5e 0x17423242f18cfe 0xfbc008817f0256) (w 0x4402e887b08ba 0x1196011888288bb 0x234210ec42b0439 0x10ac44a84e912ca)) (q (w 0xbc40b6821488ef 0x1294413847702db 0x10ac2b5800714ba 0x10046354215900a) (w 0x193c4b5849b12be 0x2254274861f0ef2 0x10ac2b5887f1116 0xc6c413816d1106)))) (q (q (q (w 0x14c10e887d042a 0x222c0038487100a 0x1194449888310fe 0xfbc095847d052e) (w 0x5fc008845d110e 0x11dc4fb882682db 0x221c011889309ea 0xc9c22142159106)) (q (w 0x8545f38b091126 0x30ea10ac887051e 0x85443e845918ca 0x80210ac28f000e) (w 0x116461d80d318aa 0x38ac4044201851e 0x15ac27482010efe 0x17440988a50856))) (q (q (w 0x8542438023000e 0x87602e8d2c8403 0x872178c1cb1a95 0x80600082150402) (w 0x80210ac4f50ffd 0x44095847d02da 0x3412095c3ef02fe 0x5b62b5895512c6)) (q (w 0x38e4100c4871021 0x120c095821d82fe 0x876241821c8257 0xd3471b89b70641) (w 0xfbe1878abb069e 0xf14446899519b1 0x30c05d86b90d6a 0x13430f896b07de))))))) (q (q (q (q (q (q (w 0xfbe1878beb0936 0x5f4273896b0fd1 0x25ec30f8c050676 0x5f63e787810f8a) (w 0x203a1f7c3ef120a 0x1166441844380ba 0x2c7c2a087c700ea 0x11760958c4305aa)) (q (w 0x117415a8b1f13fd 0x2c7c538445d88fa 0x319a232cd2f08fa 0x1f2c3c58193014a) (w 0x18fc3b1877b1722 0x17f40c882a11436 0xc3c2ab86030c02 0x64c027864888ef))) (q (q (w 0xa2c30081910542 0x11dc252830f0aae 0x2014008881307d2 0x310c2328b1f05aa) (w 0x4ac2a087c70002 0x19220c9c21d08ba 0x64c4aa8b910032 0x180c1458477094a)) (q (w 0xc3c0c882a10aae 0x15043e3800107d2 0x2014008881308ba 0xb54232821d163e) (w 0x16520c9c12b1886 0x11de10e812b0a82 0x2414541839d0651 0x18f41ef834d06b2)))) (q (q (q (w 0x11dc410861f12a2 0x1d243c0872d0fa2 0x1c7c4ee8a9512f6 0x146c0c987170e3a) (w 0x204c40584650b8e 0x87416a88170022 0x462183e9061e 0x117409585410f8e)) (q (w 0x21f216ac05d0327 0x222c43f888707de 0x2c7c2e380110a36 0x117423281930c3e) (w 0x1f1c0008c43059e 0xb540958541043a 0xb5458f8ada85ab 0xc9a0c9c4770326))) (q (q (w 0x1faa16ac28f1612 0x14843bc8c1d145a 0x2c410e847d116a 0x1a5402e887d05a6) (w 0x1a544e6812b0326 0x1162058c12b0326 0xca60bf848708fa 0x1de460e8a2d0ff5)) (q (w 0xca416981c50a42 0x87409581930d0e 0x64c34382b513fe 0xfbc44344598256) (w 0x5fc43f861f1116 0x171c008851b00ba 0xca422c80b10256 0x2ee441243ef843a))))) (q (q (q (q (w 0x155c150838d0c06 0x1f6454a87c91446 0x11760c887df0fae 0x1f143bc89050641) (w 0x39c3c1801700f2 0x23c29b8e350396 0x202c23485c70a36 0xcec3ff840f102e)) (q (w 0x165c6228951069a 0x121c409845d180a 0xfbc0bf85b50022 0x2c4187861f19ee) (w 0x150410e832908b2 0x23e0c986170256 0x1504164818905a9 0x2ffc4d341898256))) (q (q (w 0x1d4c54187d91446 0x253c073852f18fa 0x20e44b5817d120a 0x146c3ff882d106a) (w 0x121c0c48cf70c3e 0x187c04780010592 0x44194846908b2 0x2c4095821d0b8e)) (q (w 0x33644f289508023 0x442438ac4811f 0x2c609581930cf6 0x44058817f1129) (w 0x4609581930cf6 0x158a058ca950c29 0x1884523412b84b6 0x120c100417d8936)))) (q (q (q (w 0x6262db8c8e82ff 0x20c9c8b318e9 0x374000420199da 0x8765278c1881bb) (w 0x224a16ac4c31061 0x1ea190c87d1afa 0x1ee04f8099042e 0x266009800f0519)) (q (w 0x157409980630889 0x10b43fb4217800a 0x3860708000851b 0x35220b6c16d0ef5) (w 0x124404c43298b3e 0x18a433984490caa 0x12cc262809887df 0x12bc25f8098888b))) (q (q (w 0x56c34a8afa8893 0x1e343e8821c88b3 0xc3c14d871d152a 0xc646cc863c843b) (w 0xb7616e800088bb 0xae2232c61f14dd 0x3fc62780630bea 0x5641478011129e)) (q (w 0x115c26a812088ef 0x353c3058aa28243 0x2c44134457859e 0xa3c573879b0002) (w 0xdec2d9851d050e 0x222427c84570b2e 0x224c34a80110f0e 0x2c642382cf10ca)))))) (q (q (q (q (q (w 0x34aa197c32f0001 0xb6c42f437b88d2 0x2a14058888688af 0x2c61bd85b51106) (w 0x225216dc2db0001 0xbd431a437b97d6 0x12462528a4685eb 0x2542bb830915e1)) (q (w 0xa0c4b48a4512d6 0x187c43f88830742 0x222425280b1112a 0x2a1444340b18022) (w 0x209c442847d0162 0x224c0118d2a8163 0x102c37e430989fe 0x15f413485f70bde))) (q (q (w 0xc24443854710ae 0x9a634a88471126 0x2c442382cf08b1 0x34aa058c48304d2) (w 0x221400888891aa6 0x9a6058888f0906 0x165c2248bad1bb1 0x19fc314866b1bf2)) (q (w 0x22142158269112a 0xc26058888f0906 0x11662b585711741 0x173c2eb859d04b9) (w 0x1a9c389873908b2 0x1ec417f8b79134e 0x1344b1895f141a 0x1df43bf805900a6)))) (q (q (q (w 0x1294275877b0ef2 0x318212ec3a10856 0x19fc4238ac1059e 0x9744138269112a) (w 0x11f444183091126 0x120c4428487100a 0x4444480b1111e 0xaa2058c87f06aa)) (q (w 0x2e7a0d4c1a9065a 0x3ec35441998332 0x9760ad84dd01f7 0x2134c0df15dd) (w 0xabc08542a9943e 0x137c70c42ff9076 0xcb646580008613 0x13ba262c4df1ca1))) (q (q (w 0x2ea4580839315d6 0x13be0ac81d300c6 0x11da27ac3a10bfd 0x30743f385218592) (w 0x14f60008bf9104e 0x1b944af8bff0d21 0x222c29e87850ef2 0x41ed8acd18fa)) (q (w 0x11f444180111112 0x28ba29ec5b51126 0x15061ed888b10fe 0x15044a2841f0531) (w 0xed4008888916f2 0xa6600888890742 0x15022a2c4530215 0x1de4344854501d2))))) (q (q (q (q (w 0xa643b5895f0dca 0x222c43f83a1076a 0xa66008888907b6 0x30455f877b17f1) (w 0x25140f84541894a 0xa8424d86030036 0x27744b18abf053a 0xc3c395872d12be)) (q (w 0xa2411683e28037 0x126c66c83610c06 0x257c399829d0412 0x1b6c37189dd157e) (w 0x16d20f8c30f0dba 0x220c449853d0532 0x2b0c000429988fa 0x7c42508abe87c7))) (q (q (w 0x1d846b7453d8dba 0xa4400045459932 0x157661889a88523 0x22241d08acd0355) (w 0x22b1c0010022 0x11dc41342c98592 0x158c56082c9094a 0x11de0008487100a)) (q (w 0x2252229c4531409 0x101426b895f0f3a 0x1f46b787790efe 0x8b41fc841f0d12) (w 0x33641b086cb0ea6 0x42400d8059134e 0x128422980e900a6 0xe841da855d009a)))) (q (q (q (w 0x222c43f8487100a 0x21f418780111112 0x387414e401b8162 0xd6c1b0822d0412) (w 0x188424d8a4480fb 0x224c00d84768213 0x6e23e88830532 0xe0d583a90005)) (q (w 0xabc0f8805305fd 0x444448487100a 0x126c1e280b110fa 0xfe444584a110fe) (w 0x1294413865d1ade 0xabe4dd8a0a83e3 0x258c4a1860308b9 0x1cac396895f13ba))) (q (q (w 0x21c21b809e85ff 0x91412887e702b2 0x1d3c44682ff06c2 0x126c445887f07f2) (w 0x187c25288270942 0x21f41578d53111e 0x94600888890162 0x114c56080e71051)) (q (w 0x35bc08e8487100a 0x21fc0f8889504a2 0x209c250849b1116 0x2b020f8c883094a) (w 0x424388050a42 0x6c14c81f104a3 0x224c252882708fa 0x6c18782508037)))))))) (q (q (q (q (q (q (q (w 0x129441380b110fa 0xc3c1bd401b9126 0x2c443e865d0ac6 0x32620f8cd6f1106) (w 0x10ac1c742518cf6 0x2254128888f0742 0x222443f830f17d6 0x2014058887d0022)) (q (w 0x6c14c81f1090e 0x7c623e88831126 0x7c40008acd0005 0x21f443f8487100a) (w 0x220c00888890162 0xe00d889308fa 0x223c1bd867b0a89 0x209c2a085b483e3))) (q (q (w 0x224c00180b10642 0x1e142e6864085ff 0x42c36e86e512c6 0x172c65d437b94a2) (w 0x258c1b086410ae2 0x1e143bd87790e6a 0xdec05f80b914ca 0x121c4028acd18fa)) (q (w 0xc840f882ff0002 0x220c00d8003104e 0x224c445829908fa 0x2c443e80111112) (w 0x6e55b80008007 0x2dca05fc0c10411 0x5600a8d69062a 0x20f8c2ad0001)))) (q (q (q (w 0xaac0004299929e 0xab615880008557 0x2072c29701c9 0x38c00040d381a6) (w 0xac616b800081c7 0x20d1c1a30001 0xb1c00042c5858a 0xa3e1478000858f)) (q (w 0x216bc2970681 0x69400042a38546 0xb9e14b82e6834b 0x6ca0d6c2970359) (w 0xa5c0d741b3852e 0xbfe14b8344835f 0x2190cabd0001 0x1f1c0004341952e))) (q (q (w 0xdee5ab8000868b 0x21c7cab90001 0x2a7c00043a9946a 0x135e58b800088ef) (w 0x2d2a290cb190001 0xc9c0004541852e 0x151662a8000864f 0x22b1c85f0001)) (q (w 0x33a40004581993a 0x143e28780008b27 0x26fa2caccc10001 0x3624000459d852e) (w 0x16ce42d80008b5b 0x1e922dacdb10001 0xa5c63945cd852e 0xcf619e80008ba7))))) (q (q (q (q (w 0x1d22ecc2971101 0xa5c5cd4075852e 0x177e58280008bb7 0x21a1c2970685) (w 0x274400045e59402 0x17d63a880008bd7 0x19121ddc2970775 0xc040004617852e)) (q (w 0xa5e14b83dc8603 0x21eec5310001 0x2bd400042bd857a 0x191657e80008a63) (w 0x222bc4570001 0x2cd43db40018352 0x3fc07c87748353 0x12c426080988c93))) (q (q (w 0x19a61aa8ad48c9f 0x1fb403f81190791 0x26042628153029e 0xdf2347c0071b4e) (w 0x22321bec72b12be 0x1d4c1be835b181e 0xdf6251849d0e9e 0x12c53c887312e5)) (q (w 0x1441a6888d1536 0x26541ad8c0f17ba 0x2e44b9404b86fa 0x144470831680a3) (w 0xdf62fd8cf68173 0x43e4ee8963021d 0x30c53c8d290ea5 0x1a9e33c89c48d23)))) (q (q (q (w 0xc3c18682d511f5 0x99c0b9836a85ab 0x23e40838d2e84cf 0x11146e987008d53) (w 0x111631486510ca6 0x1c42329cd2f11f1 0x1b2e1ad8bdd181e 0x63c30081b70165)) (q (w 0x2ce150829d031a 0x6de18d84a5157d 0x131c436857d054d 0x1c2626184af098f) (w 0x1c464af897b1365 0x11aa389c2c3057d 0xe9c4af879114fe 0x263c09443a78b36))) (q (q (w 0x7c150472189ce 0x7e37589dd024e 0x2242375c2c90679 0x3284001474988fa) (w 0x1d46448857b110a 0x44c3f3808702a9 0x1bf4390805901ce 0x3041868a050932)) (q (w 0x151c343834510ae 0x20140118d53111e 0x220c0088889090e 0x2244058887d0006) (w 0x22143a48751112a 0x354c44440b18af6 0xc65088950022 0x22143a488831122)))))) (q (q (q (q (q (w 0x1bcc44747218af6 0x130c3a488830e42 0x221400180b1104e 0x223a058c8910af6) (w 0x222405886871aa6 0x22543a488830022 0x15ec44280031942 0x12fc18440b19122)) (q (w 0x354c725457b8162 0x22243a48883112a 0xc22379c8910022 0x1bcc2bd89870b12) (w 0x220c01180b11122 0x10542f643098e92 0x15f442b86fd0812 0x223c34380b10a8e))) (q (q (w 0x220c08688910612 0x392a058c8910e92 0xe44880b10006 0x94c14d820f0ba1) (w 0x1a1c42b40b18616 0xc2e21085ce8613 0x214a115c22b114d 0x133c70342318462)) (q (w 0x133e62c88f88813 0x356a16fc2df0005 0x24822bdc7ed0022 0x102c6ca45d18a06) (w 0x17b62c185f28817 0x18a470b859d0ca9 0x16f42db8e168be7 0x37c27745bd95a6)))) (q (q (q (w 0x187c4828e1489df 0x16b62d680028de7 0x63c05989db0749 0xa8430082890516) (w 0x2344e040b3853a 0x110a046c157082e 0x34cc00143a58d52 0xe940014443874a)) (q (w 0x1c8619b8a768dfb 0x11123a4c3490fdd 0xd5416b8dd90ad2 0x111442288b4888b) (w 0x216457488ed0856 0x165c0fe81f511ee 0x2364314866b047e 0x110c65083ef0022))) (q (q (w 0xcf211fc6731bf2 0x1bf411f885905ba 0x151443783e2847f 0xa6200dc4430036) (w 0xcf60d182dd0c92 0xd0415181bf0571 0xb7400d83a9067a 0x1b6a00dc6fd10b2)) (q (w 0x39c0da810b117e 0x8146a082930572 0xd54092859d0182 0x1ab459842a385a6) (w 0x7b40da854b11de 0x44478859903c6 0x1fbc151826f0856 0x44478885900b2))))) (q (q (q (q (w 0x86c16986a9101e 0x4447888590546 0x86e47b86a9101e 0x2d1c151c0590fdd) (w 0x278c32484c301be 0x86c418870105a6 0x110c354880f10b2 0x6c11f88fd0dfa)) (q (w 0x1a2c02c87488437 0x22d442c83250cd2 0x51c354880f0436 0x203c5ac82a28437) (w 0x19a4345821b0d52 0xb762c587b28547 0x69c3708c290a31 0x39c324810b072e))) (q (q (w 0x1aa440788591a82 0x130c32343258a96 0xc9432480b71672 0x6c21588591a82) (w 0x4447888fd0b32 0x1aa422188f7047e 0xb72192c6fd0a96 0xc942c581a1161a)) (q (w 0xb7637e821b0a96 0x2a543c8803d0215 0x1e143bc824b0dca 0xf62158a65186a) (w 0x16646ec8b3b1a3d 0x2ce401e43258856 0xc9424c82d50986 0x232447982dd11de)))) (q (q (q (w 0x23dc11f88fd0b32 0x86c00888f10886 0x203c00d82a3116a 0x247200dc1470d52) (w 0x7b4001403d885e 0x6960d2800283db 0x1fb210dc42b0519 0x19fc0c9423f886e)) (q (w 0x1a5c33f890c8327 0x6de0db877a851b 0x1c3a0f4c1e90005 0xd6c1b0834d049a) (w 0x25c2151cbdd07a6 0x25ec43482f90462 0x1eb43d589630f22 0x25fc2e784a10936))) (q (q (w 0x10ac30f856b09f2 0x74c63d42318b32 0xeb404c41d389be 0xb76070813a85ab) (w 0x238a192c6291371 0x121c471433d8906 0xf8e401838087a7 0x1643dd43ef80ba)) (q (w 0x6145d881e704fa 0xc3b7854d07c6 0x6161c0887107de 0x131a1c0cd330edd) (w 0xe0401183090a8e 0x1fb4343850f0906 0x1c1e483cf07aa 0x432011c75f0ede))))))) (q (q (w 0x1fb40118d330bb2 0xf3c0c283870ede 0x1d7c00383c907aa 0x10cc23340239306) (w 0x3732086c0b70182 0x18cc09043098022 0xe0608186488243 0xeea1f1c01111b1)) (q (w 0xf1c45643bb8abe 0x10260b2840887df 0x4f21eec28f07b9 0x15642b7413d93fa) (w 0x10ce0088554885f 0x2f02221c55b1335 0x5640f944458ab2 0x3e7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8449478081654073696308),(1,1376296),(3,163),(4,119860593524869),(6,1135012671562997812),(7,119860593524871),(8,2040039),(9,119860593524883),(10,76170370343991461681528893),(13,139104932773974),(15,126032730542820661523546117),(17,80273342496892),(26,9408879905874562564238),(27,99143944944950097314693188),(29,108209708004949294739423255),(30,1657386792527601681),(35,631421964108148024178109464708),(37,172881056634404904272801227475779668123673),(40,47830702170131),(48,47193029724323313617874886896212115460),(51,8707854109071897665669),(58,1139537709519003701),(60,1022576859977026959049090056196),(61,62871669612204502599975044),(62,435612607086797223265232412330160902545428),(68,188022595969046),(69,16644251744),(70,6161919670433151631504),(71,572025876515373109),(74,436899747497435206),(76,131956026753228),(78,7674638256168252833927),(82,108099036849946628),(85,1148544913740783751),(88,911216960371609801127262306349),(89,487335527000796358573901588477979444715540),(92,14647831735064479375385),(95,96725429056282854917644313),(100,1603340847884836932),(101,1116979029519540358),(103,828750302635261975),(105,10000425012),(106,8117414155484079988869),(108,1013423727424184460),(110,10268876852),(112,10537312308),(113,10000310324),(114,5756068780064155664437),(125,999917325514940563),(132,68725987041340),(134,76472306650985532246663189),(135,126035128867268016761905172),(138,684627416702812201),(144,120960977658043),(149,4169401053807041282065),(156,17047003262),(158,101166748106902),(160,8228238752157111845004),(163,136903559741526),(179,1148541614803255489),(180,123708950888593),(182,13023964328121550209060),(188,16644177961),(189,307041169708493862060008423452),(190,563003285842821180),(191,16710893592),(192,16980385985),(194,108311694327940),(195,1441214007528095761),(196,1153061707843379407),(201,77078208478886549741912224),(204,30528992813381748808384517),(205,51177306242105847302383458256748224518),(206,66800272769640569601360005),(209,92919806599220),(210,125905154768936),(212,77378373727300121684844694),(213,436899747228860438),(214,774711505958502453),(215,1026915284316102709),(216,1026915284316102788),(217,1026915284114505781),(219,13023964319322235707412),(221,32038674249289998237229062),(222,990895282853224595),(230,1035923583082487942),(232,10920927384338698674214),(233,77077248955437648905863301),(242,1148538312241422486),(244,1044936279761125416),(245,11363757328497979400217),(246,1044936280432214056),(248,828760198978109492),(249,8117414155483543027825),(251,8191322737215798485137),(253,93097619034640999629692953),(255,2576175538225075449395465035399212),(256,84672462872628),(257,1612476690469806167),(258,102266259734690),(260,11807303351597028188180),(264,13577312588992682000429),(265,1144052860663316655),(266,386283236050378982394293657624),(267,4868323061667661521313334088073349),(269,131951059804241),(270,37782916814576383022219300),(273,1144037465621446861),(274,130302598029444),(276,77380661434357069687046301),(277,911232072313303401007386591279),(279,13208440776058034995287),(280,2576175538829649066693219771236405),(281,136354475475031),(283,131951932645510),(285,1044962122512343215),(287,9150670547930928742545),(291,1080995317645107374),(295,13577366650331427348521),(296,140204444623055),(298,1441187618913329169),(300,9445881515600565166230),(302,1148536115432759443),(303,277330607474187983474303238160),(307,7121289990348647637137),(308,990910129280098437),(314,1085473625552068770),(320,188023401308247),(321,572025879535607895),(326,1157562006384918624),(327,1466420),(328,12013690932),(331,5111761502976050173704969630416949),(332,12349259828),(337,123624471543818438381576233),(338,869298093987987609),(339,8707908163813708087502),(340,63475837256996001871011892),(341,846777896961998900),(342,846777896022474804),(343,4685936913316963663932),(344,106115288604724),(346,138555176222744),(347,999917328065257639),(350,101166211055668),(353,12953526324),(354,12416524340),(355,12416393268),(356,16711622708),(362,8855477606755704864967),(363,7084401006900166230069),(364,876630),(365,136902151184436),(366,8117414157133615824948),(367,106115288473640),(369,101715093749800),(370,1148557009912299708),(371,9150449853404493840437),(373,210015244230715),(376,15503655047),(378,1144052860663316669),(379,124258908332187),(380,14020088513050473570349),(383,1135012671898484789),(384,1031425481684066356),(385,4686036004053637881904),(386,14905446626656480772125),(388,1157562001888428096),(389,1657386792662171727),(393,4612235513111626752041),(395,1787965338701471762),(398,4649056922773817270316),(399,307041168638452088749129302044),(400,136901815468084),(401,77077876451004021852094621),(402,1153061709319610556),(403,6789203555527171481652),(404,2576175538829833561149505236582446),(405,9335137992517187502225),(406,846777896961876020),(407,106115556941876),(408,139101174472756),(412,38085332759438776219418673),(413,210015244754991),(414,123704857116804),(416,136900204724276),(417,5111711971772292256281481385705525),(418,140754200363060),(420,9445602262734303674513),(421,4686022496006420422697),(425,4649056922773817245740),(428,115464222261428487545389103),(430,140202833830081),(435,968389382498730134),(443,80273342496835),(444,1010270297401675909507230244912),(445,12953239604),(446,563003285305827357),(447,1135032458006888515),(448,10134519894),(449,1044962122311327879),(450,950348591616016516),(451,124804368744580),(455,828760199582089268),(458,563009333559525467),(460,125358017388676),(463,1612350795918622799),(466,14362001449),(467,1860048775423909967),(468,1139514621251829812),(469,193520556802127),(471,999917328870793351),(474,563003285842878534),(475,126457663250566),(476,15436669079),(477,1711473419906539573),(478,1031446924644434117),(480,136354543149262),(482,15053020595190753755202),(484,923326993851793540),(486,13023865240682471374873),(487,932334193106534532),(489,84122438516868),(490,986377388634980484),(491,436899745752383536),(492,1148557009912471759),(494,12953370676),(495,14021110831815758454861),(496,180326148710470),(497,1148557009912463534),(499,15827815377532200001548),(500,136901613322264),(503,1085494519159013581),(505,999901932352151694),(509,1761304),(510,140203907473601),(512,1860056472676393039),(513,1153027619828400281),(514,15680227902597896912910),(515,126457864577158),(516,1153045214430617745),(517,1044962122311278799),(518,932341890627543180),(519,1286291),(523,113810192154774),(524,1148536116372308118),(532,123323420617485105863606301),(535,33853944789819433645621292),(537,8855509139100794634438),(545,277332120254960645426268094510),(546,277331515718263861816842534956),(547,131956429430928),(548,139104328851662),(549,1144050652378095703),(553,17614238560737193540154003866645635094),(555,77078208564454941185540148),(556,99143871261571439259156550),(558,114859316620756203868667949),(559,572025879736934497),(562,4686036004053637832752),(567,1540298698364862486),(571,77378373727300121684746292),(576,563017030140600349),(583,15827855904980976943130),(584,4612235510913610252317),(586,140754602959067),(587,14020592917858610585653),(596,262472305979671133941301526556),(598,137453853434013),(605,8301958157414907936913),(606,125908712800453),(610,1148531715171598481),(612,140204713058511),(614,1148554259522642124),(615,1540367426364694550),(619,1022420481855488052),(620,1148554259388358860),(624,1139543209829220509),(631,968387180119597189),(633,1031414485158600837),(634,1860148281226223656),(638,15436906723),(640,111225344823614089892069413),(641,69826572509271),(643,72541157559089942221217816),(644,13134568224770857803817),(645,8191129076933927813265),(646,1000371008844342418963274612780),(647,140754468184116),(654,1612349146651181143),(655,1085469776657268881),(656,1022418281489924148),(657,13208697501578230030406),(659,13134969046239419998249),(660,8523265060146861252753),(662,16779067539),(663,53332153065494),(664,950360687451996212),(669,66498041319243261519470732),(670,382498151756759435198178190410558715895828),(672,1135011021691519029),(674,16711213108),(683,11363649245956354228265),(686,4612122918174616764476),(688,235852828254300),(689,77077913200372031916605492),(690,15436669071),(691,1720444884832018511),(694,16644243497),(700,391842307055493139),(701,119860593524838),(704,9187347846801478688820),(712,1080994217999302828),(713,136900204798004),(714,1148554809747972148),(718,864795044049289269),(723,13503521126143398363182),(724,34897455101275552221723189660698893114725278105644),(726,125906698272808),(727,1135012671898640540),(729,8892344059557907267636),(730,136354811027508),(734,1153061709319897295),(735,1144046262788341966),(736,1080995317645164718),(737,1144046262788145326),(738,1144045712428351662),(740,3579082725447514112020),(742,633901772789637500874244931637),(744,1117019159948828759),(745,9334737104521325355032),(749,5756068781163868618805),(750,1153058406758056093),(751,846777896962039860),(754,9187347839103823675444),(755,1153061709319602272),(756,9408857406568056324258),(757,103366442246196),(758,77380587593335930254631088),(761,5192928284428276736200244227964981),(762,12953116724),(767,15238334719805224435752),(770,77078245453459833969295547),(772,14020097521898996146268),(778,11363757328498918924313),(779,702645114753835061),(790,32038969451239472898449426),(794,1144052860663316666),(801,139104865722574),(802,11007107124),(805,279807093676109723846278717476),(806,122113314269304002955452476),(807,131956228079773),(809,14362001432),(812,626472622134718654160500687036),(814,17114554525),(815,115465919361883271978598478),(816,77380661434354864489242704),(818,131955824976004),(820,1121513967912951894),(827,76472675441733133644497041),(830,2150098845719447346883892655210500),(836,23623114831),(839,5172628539734697185761644663414916),(840,479135186863242091029519513687367696400390),(851,1148557006153908397),(853,1769950938648330244),(855,72543814246061063361667214),(856,62128917102660),(857,262462633281657466569179332624),(858,1823994134176776196),(859,3318039),(860,1842008532686258180),(861,9335178530957926088861),(862,973058653721318497156032217154),(863,8301971688006475718798),(864,139102919516317),(865,3514653),(866,1445717610041311280),(867,11363757328498919055401),(868,3318029),(869,435582533303392589543607963695422059651101),(870,14611406631727425667101),(873,3252503),(874,3173137230899041058820),(875,27649646672),(876,10293760624173689438274),(879,3449113),(881,3514649),(882,3547417),(883,3219739),(884,14020088513050473963612),(885,1148557009911824436),(886,27807507699143586152136724),(887,193520556802125),(888,3547421),(889,63478344428853673276751626299618377793),(891,9371954857890303180887),(893,3350823),(895,1153027619828400273),(896,1139514621251829917),(897,3547433),(898,1769972931565568044),(899,14352044320389790793794),(900,626470506219354898182767755468),(901,14499618272979467206722),(902,1819512527466643500),(904,1860056472475066390),(905,106114013380660),(906,14794766178158820032578),(908,4169428084752466501714),(909,7084252354570109820981),(912,1153060605781278877),(913,9408924963312520937629),(916,9445872508950931800237),(922,3547457),(923,3318085),(925,11990861078954968186946),(926,3318087),(928,3318109),(930,138555176222816),(931,3023177),(933,3514697),(935,14942340130748496445506),(937,14610298737421724516418),(938,15237560094622271291418),(939,80273342496875),(940,14499438108649850052614),(941,1026900988382969956),(942,864771401797632064),(944,17181958363),(946,114852565098909483380736049),(948,3514711),(950,1143994578694602878),(951,131951194325124),(952,108099036648620036),(953,307041169708493860410606764060),(954,963850593599782998),(955,1035908187637710950),(960,3514721),(961,684627416702812184),(965,3449189),(966,3481957),(967,16644841496),(968,3383655),(970,1720444884026400827),(971,3481959),(972,126035128835757662777286697),(975,9335178533711067709628),(976,1148538312040063126),(979,1008886589873487968),(980,61146779985817524438604509915531132972),(984,3481969),(988,11363487112520941248532),(989,657604719426961424),(990,999919524538196110),(992,127005942448278),(993,105563317338153),(1002,923328093497688197),(1009,88520953921552),(1010,51177427936563469212387985891740778502),(1014,136354073264332),(1018,1477237308465479748),(1024,508960088569380905),(1029,548888),(1030,136349710737540),(1041,138554573168781),(1042,103366367436633605014601732),(1047,4612194980714644938793),(1053,15089828501747556081668),(1060,77379554359465331309953181),(1061,869298643609600052),(1062,77078282130749906077515828),(1066,1153061709319733421),(1072,77380587633869427754893516),(1073,76171218975292992468951180),(1076,1711436585125765173),(1077,9445818439364708155549),(1082,31133049881308641494245398),(1084,544751954929962657786606264460),(1085,136904499298328),(1094,14905541226988472623148),(1099,1153027619828400285),(1101,66498188942734347585355909),(1102,9408924967160811634740),(1103,1253428),(1104,12953296948),(1105,3910998008641085620268),(1106,16912449560),(1109,999908529421795463),(1111,314474552969025094856703647780),(1127,1153060608666992797),(1128,14020097521898996146236),(1129,9408978994412817498272),(1131,2398346974700297912356),(1135,1022594089162317431762280177734),(1137,136349240836228),(1139,17114833121),(1141,567044850418962585529831628948),(1146,1148550411231920273),(1154,14020088513049668362285),(1157,125358352932996),(1160,1002769214664167623753611198530),(1174,11363649248705133256724),(1176,106114013405334),(1178,106114818711702),(1185,188023401275474),(1188,76473782579684604398510133),(1189,936836693155217543),(1190,18858385500),(1192,210015244755006),(1193,115465919361877773749215310),(1194,3416421),(1195,118207298977924),(1196,227054990180374),(1197,391851652166107156),(1199,3383639),(1200,508963389251969091),(1201,3416445),(1203,4612235516962065219661),(1205,563017030409396301),(1206,131401304367238),(1207,1071984270166614182),(1210,4686036006805437022256),(1211,188022327238678),(1212,255045270354429102496128761881),(1213,3383679),(1214,3121521),(1218,119858781192347),(1219,1148557009912430812),(1220,122060220809414),(1221,1157562001754161216),(1222,13208377720165559361615),(1224,1139543209829220505),(1225,136350247157824),(1226,1445725305884565583),(1227,1157565308677881920),(1228,1157562001888608320),(1231,76170812710020874381303895),(1232,25703489616),(1233,3121461),(1234,141295700901952),(1235,218257487503378),(1236,436899747228958790),(1237,2892097),(1238,21542740048),(1239,2629941),(1240,101709120864280),(1245,1860056472005304382),(1246,227056064061478),(1248,707149814161391758),(1249,10201727017),(1251,76775645027646455489872070),(1252,12550865062),(1253,3023207),(1254,136902083084312),(1255,262470492037476332793191841836),(1257,1044961022799282309),(1258,12349259923),(1259,77380587498732848208527522),(1260,1153060609606557853),(1262,3416373),(1263,1589839394113216572),(1264,2213848007114865426452),(1267,140754603188446),(1268,9445881522749135708353),(1270,1080995317645164711),(1271,210015244476478),(1272,116010826121366),(1273,9335052421375286984858),(1274,1044962122512515238),(1276,1823994134646636550),(1277,1148541612990840974),(1278,12349366422),(1281,37783433282875301464260644),(1282,3210003713941840248852),(1283,14020097521897922011165),(1284,136901613223960),(1286,3449161),(1288,628941247698870792182650028177),(1289,76775054650753706875863182),(1293,15385147558008749203492),(1294,9445881522747994783951),(1297,3449175),(1298,3137879),(1301,1387141674538803220),(1303,32039854985043497655148562),(1307,999917327729533082),(1310,8117414157133615939717),(1311,108208269694868490568876102),(1314,563017030140919868),(1315,4612235510914415722556),(1316,3210003713942108708886),(1317,572024229395660862),(1320,2398346971949840908308),(1322,3121495),(1323,14161477798),(1324,1711437685778513980),(1326,4612172460519632535612),(1327,436899745752399932),(1328,1441220604597764125),(1329,2398355985748044693524),(1330,193521630584924),(1331,140204712779969),(1333,210015244632155),(1334,1148555905367113890),(1335,4612235516959917514800),(1337,193521630584849),(1338,14020088513050473668653),(1339,1153027620096901277),(1340,1787965337157812228),(1341,9445602263833815408807),(1344,999901932352151702),(1346,136905372770497),(1347,153941761531924),(1349,1139540462862303411),(1351,8117436690524915531916),(1352,15237506057473788264470),(1354,3547445),(1356,1477242806694625348),(1357,1783483730447679532),(1358,15385147566807593812028),(1361,828760194884083799),(1363,1148531716178313370),(1364,1157562001888608368),(1366,9187564042126802657476),(1368,1148557009375387855),(1369,1153060608667033757),(1375,15385147558008749203476),(1379,140204713058509),(1380,228702781145136),(1383,1085481871150940305),(1384,118209849376915),(1385,140754603188462),(1387,117661570228358),(1391,37782510891628420458061844),(1392,9335137989766461898914),(1393,1607853794636169276),(1394,436896997980028950),(1395,869298643609600157),(1397,986376289861664908),(1401,891803995751981191),(1403,9445755388969925075104),(1404,572019280922140720),(1405,77380144655275689210282141),(1407,14020088513050473963580),(1408,1031445275376517253),(1409,1148550411634589889),(1412,127005942497455),(1413,124830114099726115526074390),(1416,1080981565830127687),(1417,38388006967749041380261936),(1418,140204713058526),(1422,572025878662783005),(1424,1612349146651090982),(1427,169883070341230),(1428,140754603163759),(1430,16845832358),(1431,9445872513895646904477),(1433,999900284091367574),(1435,8892344050211924091020),(1439,633902378027517761154865971345),(1441,1153045212618490032),(1444,1139516821281816738),(1446,1116998822943662096),(1447,1153061708312805542),(1448,9445881516150320627874),(1449,1130533264211607716),(1450,77380587570812985120686244),(1454,14429913266),(1456,999887088273989767),(1457,193520556793885),(1458,88514981232656),(1459,24763965520),(1461,9445881522749135503548),(1462,136354408882380),(1466,140204712902849),(1467,6494033124652764766343),(1468,1540287703248216083),(1469,115461875015701),(1470,1711436584052031547),(1471,136353871487108),(1472,1720444884831576111),(1473,210015244132399),(1482,14020966716625669070893),(1484,1612476699126849623),(1486,14429864102),(1488,12102523333613684621382),(1489,63473212927219888730776961222961381420),(1491,1612345298225651719),(1492,120960709066900),(1493,131951663906868),(1499,14094897809208564785231),(1501,8892262985418631422092),(1502,1148557009375428796),(1505,14905446628855839596585),(1508,176480140083262),(1509,122060220711062),(1510,572024227247931452),(1511,4686022469615054446621),(1512,2398355985746165415956),(1513,1139547059999326365),(1514,999908529421860999),(1515,9408924967160811716770),(1517,193520556679197),(1518,1441221704109383721),(1520,1153027619291340945),(1525,572025878663102524),(1526,1148557008368713906),(1527,140750441906329),(1530,13577366650332836921392),(1531,1080987069898653895),(1535,188022327025683),(1537,572024230268117084),(1538,210015244755054),(1540,8892267488468502978700),(1541,9408979020801432109213),(1542,792721505079361671),(1547,13209454080476299665487),(1548,14020088513050138124341),(1549,563017030879158301),(1550,23623114769),(1551,12349390871),(1552,15089733919008555704326),(1554,9445872513900143747292),(1555,9335137974922450845856),(1557,940942028867029691635065167925),(1558,628946386002710172616673640593),(1559,188024743452694),(1561,140204713033921),(1563,4612122918174616682518),(1564,9408924951217289167001),(1566,9335178527112722612397),(1567,9335178522162772713645),(1572,227054990278678),(1581,1153061707843043503),(1583,1860087811240943703),(1585,140204712665245),(1589,6936846554941240811728777253167108),(1591,4058747620859629322262),(1592,1544791303614152742),(1599,563012082338471996),(1600,1126026915805282482),(1601,4612194980714980483113),(1603,1153061708514443439),(1604,1044961022799651021),(1619,1080994217999245484),(1620,1040453574143393927),(1621,9335137996365948010660),(1623,9445746397715199426717),(1625,4868370109736605133493845147959442),(1630,572017632325795902),(1631,8892253978219376779409),(1633,15237506057473787895815),(1635,1328598175635881990),(1637,1148557009375502556),(1638,1139547611097530552),(1639,1148557009039925468),(1641,262463237744553761984097697798),(1644,1441220604597878837),(1645,1144046262788145329),(1646,141304224686144),(1648,8855473088856519794752),(1649,140204377366732),(1650,108209708004950944006864902),(1653,981897982155882520),(1655,14020088513049064284205),(1656,131957436235919),(1658,463926292795146262),(1659,563017030140698653),(1662,74961813094416702725914684),(1663,1148554810352271544),(1665,1720444885033427047),(1667,1657386792662081584),(1668,1585335794821365789),(1671,131957302001805),(1672,139104932921537),(1673,15033639008),(1675,1153061709319962865),(1676,792729752825872495),(1679,4686022496006085288016),(1683,124809335308436),(1684,23623114829),(1686,704536),(1688,136905304703000),(1691,5152328797761643523430703074508974),(1692,262470492037476332790507159556),(1700,309519165997544756919495245870),(1701,12349390983),(1702,1612349146651090995),(1703,1148555360645005505),(1704,13577312604387119996969),(1705,572019281996030039),(1714,279808000370424893023302664236),(1715,508963389251969046),(1718,1153061707239063705),(1722,7231862353554629075077),(1723,14020088505352482988085),(1725,14905446628856040955950),(1728,1603338098971279396),(1729,792729752423243916),(1739,123155436830816),(1747,16644235396),(1750,76775645027646455489609894),(1751,623994323909329218578687361157),(1755,16644177945),(1756,72846340961457692071968918),(1757,1117016417277452433),(1758,136354543165644),(1762,77380587539282836839481501),(1763,7121289990348714778769),(1764,115465993148859566883962927),(1769,140204511453359),(1771,122113314269304002955452469),(1773,77078245453459833968918678),(1775,77380587593326032367927453),(1779,16845684886),(1782,837764099563724943),(1787,117661570228367),(1788,140754603188431),(1789,9445872482560236601489),(1791,131403988983958),(1798,101165808427156),(1799,614084757342323854931743940759),(1808,13577871053489693007913),(1809,8781695141208057888974),(1811,77078245453459833968918681),(1814,140204511600833),(1815,77380403053827703516528797),(1818,15235219606),(1828,140204713115744),(1831,8117414157133615865989),(1834,932341890627584145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c220cec0630339 0x168419444c7896e 0x43e187810e8653 0x74a00fc0c5003d) (w 0x126c1ca41d381be 0xd6630f8358872b 0x4aa2aac16310f1 0x1534001412b8862)) (q (w 0x9b613680028863 0xa137c26f0005 0x67c001427184e2 0x9861308002833f) (w 0xa13cc2790005 0x152c001427b84f6 0x15262a480028a97 0xa29fc53f0005))) (q (q (w 0xb4c00145438a86 0xb86170800285a7 0xa165c2cb0005 0x9f400142b18562) (w 0x996132800284fb 0xa131c2630005 0x77400141e183c2 0x75e0eb800283bb)) (q (w 0xa0d1c1a30005 0xb1400142d185a2 0x77e0ef8002858b 0xa0ecc1d90005) (w 0x70400141bf837e 0x71e0e380028383 0xa0e2c1c50005 0x69c00141a18342)))) (q (q (q (w 0x76e0ed8002834f 0xa0eac1d50005 0x78c00141c38386 0xe0f3800283c7) (w 0x6c20e6c1cf0399 0x73c0d641b1839e 0x6be0e781ae835b 0x154a0f3c1cf0509)) (q (w 0x73c2a84285839e 0x73e0e782e68a9b 0x1452173c30f0a79 0x71429a453d834a) (w 0x15462a485148a6b 0x1dbc21881d50c35 0x545f5455391c6 0x61414783270552))) (q (q (w 0xf241c280230c6e 0x560c183cf07aa 0x22bc25085a3145d 0xaa6187857917d6) (w 0x6fc1d083b5002a 0x19ec3d3875d0eda 0x1dd42a986930d2a 0x1d5c1bb81d508fa)) (q (w 0xf542bd818b0046 0x238c0c183c9079e 0xed415441d58ede 0x84c30942a98742) (w 0x1dd4154828f002a 0x1ddc675875d0eda 0x121c34a867b08fa 0x1dbc3ab83770022))))) (q (q (q (q (w 0x62c0118637070e 0xf3c1ea83c9070a 0xa8200ac7a70306 0x19f20c1ca1b16f6) (w 0xb1c2ef4213809e 0xb2c15f42a9851e 0x6fc57343c9838a 0x40c4fe82bf06d6)) (q (w 0xb8430d43cf8596 0x1742a9c6950862 0x1e0c3b7875d11c6 0xf4c08a455987a6) (w 0x17c43e28496822b 0x1eec37d827d0bfe 0x107c2168597078a 0x13e44bc8283083a))) (q (q (w 0x186c00a85510eb6 0x1db430f8beb0942 0x10c41d083b519fe 0x1dbc3ab8377022a) (w 0xf4c3c18387030a 0xcf43d38559061e 0x1dd400887770046 0x1e0c02e82d312ae)) (q (w 0x10c200ac8e307a6 0x1dbc00a834500ba 0x75208ac3d30f06 0xae40fe8321039a) (w 0xf54309863505ea 0x1a5433d800d070a 0x1dbc14782c9022a 0x1e0c0118637070e)))) (q (q (q (w 0x54471801107a6 0x8e5c0825e801b 0x18c13e816f166d 0x7142a18002830b) (w 0x1dbc06f821683ab 0x364050807f0876 0xa04bc4b9012e 0xea06cc2710342)) (q (w 0x9bc050403b998e 0x3210bc06503fb 0xafc296825f8386 0x17c217ac2d31c6a) (w 0x121c40a43218a92 0x8121bbc011067b 0xafa132c27104ca 0x84c0e84385837e))) (q (q (w 0x19642158e2083a3 0x84e1aa8909126e 0x9a2114c6750451 0xae21c3c3c717a6) (w 0x321eac1c50596 0x26009800f0012 0x3e2bf83910a31 0xb2c56b80450f81)) (q (w 0x9040aa40138a6a 0x17dc2e280af09da 0x23d407285db0be2 0x1643fc806b04fa) (w 0x107621c881d078e 0x9ec34c85490bed 0x1474594893e885b 0xb2c1ba4497845e)))))) (q (q (q (q (q (w 0xa8441f82fd025e 0x1e6c54a80b703d6 0x23e4328893d092e 0x4be27b8607103a) (w 0x24841bac6850895 0x4bc13c8db68aa3 0xa9c6938551025f 0x121440e83cb078e)) (q (w 0xe4423d88f91242 0xfb42168937096a 0x349a2acc48307ea 0x11ec242881d025e) (w 0x10b449b84b50722 0x4be24183f507da 0x145c0ef81dd1685 0xfd41c88921025e))) (q (q (w 0x24841ba85590906 0x10b449b847b11f2 0x4be24183f507da 0x1f6c6818167127d) (w 0x125c5aa8797127a 0x145c5a984f70aa2 0x10b449b812f0316 0x23e449083f507da)) (q (w 0x120c25a839108f6 0x59e0b3844a825f 0x10ec1fb857f126e 0x12d41c8847b11f2) (w 0x15fc21641dd8906 0x20435f41df8872 0x34c1308077001a 0x4180884b065e)))) (q (q (q (w 0x145c30784d70a42 0xfdc09781a50562 0x120c4388391096a 0x1de6dd8db68003) (w 0x121440e83cb0002 0x7746db40018906 0x77c00085891046 0x120c4908485103a)) (q (w 0x1c4c03f81cc8003 0x13b46d38b3302a6 0xa3c16184770602 0x4be0ba848310e2) (w 0x23e20eec53b0139 0x120c490847b02ce 0x12d42bf83eb126e 0x36dc40e41678906))) (q (q (w 0x7320efc483090a 0xdc430b82c10a82 0x1a6413f85b30bb6 0x145c142860f1a4e) (w 0x60424184850a32 0x6b4097428582ea 0xfdc035806d050a 0x59c0ef843b00ce)) (q (w 0x12d41c888710002 0x257c4a140018906 0x120c242856c825f 0x69c20e81a482cf) (w 0xfdc15385191a4e 0xf1c21c857f0a92 0x12d41c884850796 0x334a0efc1670906))))) (q (q (q (q (w 0x3ac129824b05de 0x42c093836106b6 0x1b0c396883f16f2 0x2774035895f0dc6) (w 0xa843fc87170e3e 0x2074470892b00b2 0x1ac6db412780be 0xc3c09380c1107e)) (q (w 0x49e40e818b034a 0x1b7c5bc803b0215 0x1cac397895f0f22 0xb1415d403b8742) (w 0x1d92142c60f01ce 0x258c4af8a9108de 0xa1408586dd0db6 0x34018803b06c2))) (q (q (w 0x13dc1d088e101a6 0x37b2018c315016e 0x2bc0b2814d05f6 0xc407285db05fe) (w 0x1fe4035806d107e 0x183c693802500b2 0x21c4093851716a6 0x23e44908485103a)) (q (w 0x77c49b81671186 0x425a839108f6 0x112a012c483127a 0x1dc1fb8025199e) (w 0x207449081df126e 0xe4423d88f9090a 0x961e58483096a 0xbb41a386150b59)))) (q (q (q (w 0x92c281835305d2 0x2a54530835b04a6 0xc5449587d10e6a 0xc649e88c3107e) (w 0xba443483470b59 0x1d1c5d0403b927a 0x359421087370b9e 0x92c01d89cf0e1a)) (q (w 0x24ac27f8a6104a6 0x24f4461883f11c2 0x1b62cd830a8077 0x257c3d88b79145e) (w 0xec395873100ef 0x127c1d088e11256 0x20fc18a80310c82 0x14c2018c93d1186))) (q (q (w 0x6940708467058a 0x1f1201dc6211832 0x23e4226803b025e 0x1f3201dc48308f6) (w 0x2e8203bc7c500ee 0x1ae43a9873f0842 0x2be029804d134e 0x19046bb82fd05b9)) (q (w 0x238449580ae81cb 0x12a40b780e4815f 0x138c01e806d0ff2 0xf609288e11256) (w 0x257c5068b79015d 0x1dc01e87ab0f5e 0x24ac27f80310076 0xe84242881d11c2))))))) (q (q (q (q (q (q (w 0x24f4461847b11f2 0x1624411858d0906 0x24841ed80250ad2 0x120c0ef893702ce) (w 0x600084b50722 0x70c012cda7057d 0x24fc12d84648063 0x2c04d80470ff2)) (q (w 0xf1c29a8ad70082 0x14fc49b84fb0796 0x336c4f885e88077 0x2b5c022823b03b6) (w 0x71429a803b1c46 0x208c2c681a7127a 0x14f428a85690b12 0xf1c29f82a71912))) (q (q (w 0xfbc23d84fb10e2 0xe4424180010796 0xee24184850ada 0x14fc153858d0025) (w 0xf1c01d88c302ce 0x13ec1e5848308f6 0x77400640018002 0x9c28b403b881e)) (q (w 0x307c585403d87ea 0x41415f4041838a 0xb3457d40458386 0x1de0d18644808f) (w 0x274a057c27d03d9 0x39629f84fb034e 0xafc093c1bf0409 0x97a097c2bb0526)))) (q (q (q (w 0x59e15d82bf052a 0x3de07b80f10019 0x76e2cc87910a45 0x28aa0efc2951269) (w 0x3c40ef424b860e 0x71429f89f481e3 0xa166cb829883bf 0x10c466642b18346)) (q (w 0xa14071834085bb 0x1cac6eb42858562 0x118c42a41db83b6 0x76c4868673025e) (w 0x39c07580e90d6a 0x233406f883310ea 0x344c408890310ba 0x24041d082dd120e))) (q (q (w 0x76e00b82850022 0xe4c0df8a5708cd 0x19cc2f383e3097e 0x240437b81db05ba) (w 0x76e16e89070022 0x76e0ed8d9702cd 0x142c006826f16ed 0x33fa142c159081e)) (q (w 0xb4c0ed42b18862 0x15dc0cb850483b7 0x65e18c857715c6 0xbb642581bf07b9) (w 0x2f2a17dc19f0005 0xb2c02242ff876e 0xc2e07389e0808b 0x2dd43538475025d))))) (q (q (q (q (w 0x1ca45a843158596 0x6b601681ac865f 0x6260c484950131 0xd1e1ea860b1c59) (w 0x6862c581a10a25 0x86610c821f03d9 0x87e15f819f04bd 0xb140e181050579)) (q (w 0x13740818258820b 0x82e105821084b3 0x79620c81e50011 0x27c03580830131) (w 0x10d404c4083813a 0x2c82041c0830876 0x3cc4b6409d836a 0x846043800881e7))) (q (q (w 0x1ea215ec2cb0645 0xc8e24d84a10c72 0x2426984b3065d 0x19d455882291816) (w 0x1e8426280088453 0x9e46e3432f82be 0xdcc130884886eb 0xfac220439182e2)) (q (w 0x1a4050840d044e 0xfae6898810844f 0x295c30786a70bd1 0xb2c0e283d518b6) (w 0x1a40fe43d58cf2 0x40457941fd82b2 0x33a0e3c3b3038e 0x98c12140cf81ae)))) (q (q (q (w 0xfb62dc81c1010a 0xada1f7cdff0ce1 0xafc15d8671048e 0x27b4498424787de) (w 0x8f40e642b79866 0x54c7138de7007e 0x227c409403f81ea 0xfbe1838b7c847b)) (q (w 0xcba1fac30f1405 0xebc0f9432f81ea 0x18a42288dd30e02 0x1ac60644198986) (w 0x10762778009001a 0x18c206442d82b2 0x159445583b68873 0x118e0d384f28897))) (q (q (w 0xb041d982950019 0xece0e2866508f2 0x4fe10b813f0135 0xedc0aa800b0245) (w 0x2c02005c5650772 0x1114434446581be 0x25bc5ce41ef83de 0x1c8c005446f838a)) (q (w 0x18bc5eb81f91312 0x19bc2d88b030cda 0xf4a0fcc0070d06 0x1c18a43d381b6) (w 0x11de25e8ba8862b 0x5633289d50029 0x10ac12783230165 0xc3c38d40b38496)))))) (q (q (q (q (q (w 0x32fc108809e8647 0x584613421182b2 0x2224ac00705be 0x9f465f8211086e) (w 0x10de0df8b488423 0xdaa046c11b0119 0x30fa16fc16b05be 0x54a24bc36b0c16)) (q (w 0x564081808709b6 0x8d611a88a28967 0x10be3638557085d 0x9262d082491a0d) (w 0x1964123858f09b1 0x18a415f81c507c6 0xcfc003812f03ea 0x49a123c007025e))) (q (q (w 0xaec15f82070526 0x1cd454a8208824f 0x8460ac82108413 0x1b8c4ee873300f9) (w 0x168c65e407d8dba 0x2edc60b43e3883e 0x12d63c2879b0fbe 0x2f44145803301dd)) (q (w 0xb641f186d914c6 0x2c5456384d881df 0x9f4259842c85b3 0x12ce6db842d881e) (w 0x12fe23f881d0d82 0x137408182851b6d 0x207432e8099070e 0x1dcc00383f908fe)))) (q (q (q (w 0x238449581250c6e 0x10646db44d3897e 0x11fc40e865d0132 0xf6c00384d9126e) (w 0x134e25f893f09a6 0x6cc5f682b30005 0x163c2a784fd025e 0xd7c4a482450b12)) (q (w 0x6ce003862906b6 0x12435d82390005 0x36041cd85690316 0x1260038a990192) (w 0xa7414f83570a01 0xacc0248389021a 0x14b45f6800d050e 0x18a448a854f09fa))) (q (q (w 0x12649089370856 0x4c413180810d5d 0x11dc32c86bb046e 0x6cc12380490b12) (w 0xd541e383870cca 0x11fc40e845109c6 0x262024c0070c52 0x1cd402484d90832)) (q (w 0x1dec4aa8785152a 0x1dfc3d8877d141a 0x36dc49b842b09d2 0x126003847f103a) (w 0xfb465482370ced 0x206003845109ba 0xb0430784730a71 0x7141d986650cce))))) (q (q (q (q (w 0x36dc04080488133 0x122c49f847f103a 0x12625f849909a6 0x12d43a087351bad) (w 0xf82040c7730956 0x26243d7839b141a 0xf6c1f28b6d0b9e 0x49449085990102)) (q (w 0x10ac22888e11256 0x32616a89888103 0x34098c1c71b6d 0x6ce23f881d070e) (w 0x103c0d98b6d0191 0x114431b80810d82 0x20602484bf126e 0xe245d481c7046d))) (q (q (w 0x28346eb873d006e 0x1e143be89210e6a 0x18942748db71a3e 0x11a421580810786) (w 0x11fc40e892b0932 0x11f402484bf126e 0x6fc0ec8d36806f 0x13f42968de70576)) (q (w 0x16743cf4049852a 0xa9c19086070b8a 0x70c57940818a92 0xd5404080488193) (w 0x1240e28b9c8093 0x19c064800d052a 0x36dc2c1843d04fa 0x135426d847308ea)))) (q (q (q (w 0xb642348d2d16da 0x8140df82c08093 0x554103898505ee 0x11a427e80ef111a) (w 0x20fc08180c1061a 0xfe43a783d11242 0x206003892b11c2 0x32613e817702a5)) (q (w 0x1044040857d0641 0x26242b283b7080e 0x26c0bb844a8103 0xd54485839907e2) (w 0x195a0d9c56509c6 0x364315812105ae 0x6cc2a4857d08ee 0x185c1d781c31752))) (q (q (w 0x15940648081000a 0xd544c4810309c6 0x20616c893f08a2 0x19c00682951739) (w 0x4fa033cdb7087a 0x2a2c00685e30442 0x2e744f9829512de 0x36dc03387ed0b9a)) (q (w 0xeb46dc82710b0a 0x2042a181c51952 0x11fc02481031312 0xd5422884691a5a) (w 0x2a540fd4049800e 0xa2c4d340678dca 0x164432c40818ea6 0x2c0fa859d0796)))))))) (q (q (q (q (q (q (q (w 0x19c420885c10c0a 0x9bc17d40c98c52 0x264292852b0bd2 0x19c406481c507da) (w 0x18a427183551312 0x13744f380590ff2 0x2fdc04d40c9800e 0x1432c83cb044a)) (q (w 0xbfc2ce82630016 0x40c2b285c10c0a 0x1631486710822 0x262400280e50131) (w 0x1fe426e89e70192 0xd542348d2d00b2 0x12449f845109c6 0x1b240548060800b))) (q (q (w 0x8246eb810b13f2 0x14c39a86e50de2 0x1642748785009a 0x2e215830d0182) (w 0x238449584691a5a 0x20fc0248937000a 0x126441f84a3093a 0x2072002c47d006e)) (q (w 0x5646db403788fe 0x1264c4856502a6 0x24fc22884dd0206 0x24f42528037107e) (w 0x16ac2374037800a 0xde49f80370a86 0x1241fd84d50965 0x12622883fb0206)))) (q (q (q (w 0x161c2fb843d1b6d 0x67c0ea406196da 0x9c40308ca9001a 0x71420781031b72) (w 0x1144024854307f6 0xdc32d869f000e 0x129441f84e306aa 0x1fb201bc005127a)) (q (w 0x71c006404984d2 0x2db409582690ff2 0xeb4024800c80c3 0x1844c48ca9095a) (w 0x40c20784511bce 0x347c4904061838a 0x96449f861f00c2 0x1a9449b830f0856))) (q (q (w 0x24f4252883f006e 0x1427183550932 0xde2a5861a800b 0x11f4002406185a6) (w 0x1c093888c800b 0x1402e83fa8133 0x26e26d83bc800b 0xbf43bf87b10425)) (q (w 0x10ac271880109d2 0x6b428840c9926e 0x15f461286071956 0x89a06cc6870a8e) (w 0x303408c800d0056 0x7d40ac8677026e 0x1c034826f067e 0x10d421d80088057))))) (q (q (q (q (w 0x6840df813c8243 0x2422093ce35057e 0x1623e800508f6 0x3411d81a70005) (w 0x14fc27d83831b5a 0x18c0064003838a 0x20e0b7840d0106 0x20c050806b0011)) (q (w 0xb02041c16f1b76 0x98c6c140a1838a 0x195453d8b2c826f 0x1a2c19b8dc5059e) (w 0x56c0d4413f800e 0x19aa0d0c0070206 0xaec15f860b13da 0x6ce00384e0835b))) (q (q (w 0xdb20e3c47d0ad9 0xdc20eac2610596 0xcdc6e2826102b6 0x24820ecc0071186) (w 0x2a3c11b8d1f0262 0x1446184990856 0xcdc68789370c3a 0x7640d989d91566)) (q (w 0x4c600288c30932 0xe00181c515a1 0x1b0413c8e550839 0x36dc0ad8337037a) (w 0x2ea2080c4990202 0x40411b800d1136 0x126419b815b037a 0x24240988cdd1186)))) (q (q (q (w 0x2d2461e4101800a 0x182c14981bf040a 0xb2c0818b5d057e 0x144618131800e) (w 0x86454541b38932 0x6fc2a78b49027a 0x40c5ae82bf038a 0x126400382cb037b)) (q (w 0x71c0d980051186 0x1c0de41b388fa 0xafc143830a837b 0x7540df82fd0572) (w 0x40441f80c10596 0x2b8466e881d038e 0x11f446184990366 0xc52080c007000a))) (q (q (w 0x230c080893f00ba 0x40623e881d000a 0x1446182cb0341 0x68649e84a5107e) (w 0x68207dc15b01f5 0x40432d869b00ba 0x68623e8909103a 0x6ce20f89a10acd)) (q (w 0x56c72780630aa9 0x56c1e741c7800e 0x14461827b03ab 0x242449e84a5107e) (w 0x7ee5ea898883b3 0x56c21e806b03b9 0x2db46db81dd800e 0x2dfc0ad845103f6)))))) (q (q (q (q (q (w 0x26c5d4421388ca 0x84c00680d101f6 0x104c024409b88ca 0x262451b8153023a) (w 0x1260ad84510206 0x1245bf81fb0019 0x129441f815b08a2 0x12624c80051186)) (q (w 0x50419981af005d 0x3ee06f80710726 0x340ee80570ff1 0x26c0248b6d01f6) (w 0x129441f81a103b2 0x230c40e8101127a 0x11f424c8909000a 0x24f4252883f081e))) (q (q (w 0x12623e89090202 0x1446181c71b6d 0x24f4252883f103a 0x126423e89090202) (w 0x345ea8bca8137 0x137412e815b16fe 0xb2c022801481f7 0x24fc04d80fa802b)) (q (w 0x24f4252883f0092 0x1446189090202 0xaf2002c47b08fa 0x41c1fd4045800e) (w 0x2992002c0050093 0xc0de409b8ef6 0xe00382cb07aa 0x3ee50385610f9d)))) (q (q (q (w 0x5400280e519f9 0x24dc001893d0636 0x6f2001c83f1212 0x273a00ac2cb0262) (w 0x1ec41cf8d650456 0x188431185730f22 0x29743bc877f0bf2 0x10ac5328c7f148e)) (q (w 0x248400288e11256 0x5449e89370636 0xe41f89090006 0x11e44c2856502a9) (w 0xb2c0818b5d09b6 0xc22884af0892 0x17240738366802b 0x114406080050856))) (q (q (w 0x5449b8449075a 0xc40e883f1212 0x30455f809a8007 0x20fc001893d0636) (w 0x24dc484881d000a 0x9b4130813c8007 0x5616581d50206 0x10dc1b640038006)) (q (w 0xb2c081809b857e 0xb2c04d4101800e 0x3374080409b800e 0x7e2080c27b06aa) (w 0x184458e893f09ba 0x40449e82cb16ba 0xe001883f1212 0x40626084b10011))))) (q (q (q (q (w 0xa08ecbbb0fd9 0x2a43164003802a 0xd842e4822d05de 0x3041ad80bf0252) (w 0x1c044eb4015861a 0x7dc26d841d04c6 0x56426186c10056 0xc3c52c40bf800e)) (q (w 0x1ad405180bf127a 0x24ac32d8dd70d46 0x258c3c2873511c2 0x242449b8a650ef6) (w 0x1a9205fc0051186 0x9640f28285070e 0x4a600384dd02b2 0xcc02980bf127e))) (q (q (w 0x20fc6db85c901ce 0x1cd454a86f1002a 0x24dc2158a650f0a 0x24ac47089091186) (w 0x4a46db40bf800a 0x1ad46eb893f0206 0x2fc06180bb009a 0x2a543788015107e)) (q (w 0x10ac53287850e6a 0x238448488c3126e 0x207400180051256 0xa2c05486ec802b) (w 0x42c01980530daa 0x11a4060830d129a 0x20fc46188e1000a 0x2a6484881d0006)))) (q (q (q (w 0x10b205fc00509cd 0xc3c5f541038d82 0x146db8103127a 0xc72081c9091186) (w 0x33641b083ef172a 0x1e143bd873512c6 0xc3c4958005017e 0x1c49f8229127a)) (q (w 0x2a448488c30206 0x15b440e8003002a 0x1c102400388f6 0x560038a6c800b) (w 0x2d22054c00715cd 0x1c1d440bf800e 0x4a600389d68207 0xc9a098c0071139))) (q (q (w 0x1c13a4141800e 0x6860038b3e82ab 0x234a0dec0070ac5 0x1c6fd41d5800e) (w 0x7760038dde83b3 0x302a0f2c0070a15 0x1c59741f7800e 0x7ee003867683f3)) (q (w 0x14a2102c0071321 0x1c3754213800e 0x88600385e48433 0x21aa112c0070a3d) (w 0x1c22b4227800e 0x6a600381a88453 0xd220c9c0070325 0x1c1c84239800e))))))) (q (q (q (q (q (q (w 0x11e00380468477 0xea123c00704c9 0x1c176403b800e 0x1e003812e84b3) (w 0x4be34c817506e5 0xafa001c0490005 0xc6c248417583ae 0xb8433f803683af)) (q (w 0xe23e800284bb 0x12220ccc38d0331 0x23e2131c00309c6 0x9a600182658ba2) (w 0x170c12088ab15ad 0x9062058e23138e 0x1fb406881190975 0x27446f40d18106))) (q (q (w 0x2761d085990f22 0x9208cc269127d 0xb2c08c80e5038a 0x7d42dd8012804b) (w 0x14fc0e28dad0a66 0x9449b401389f6 0x18544d188d0804b 0xd940f141198636)) (q (w 0x119c01680290276 0x46441f823b046e 0x295c15f82871b4e 0x24f449b8d4b0572) (w 0x24fc40e82cb0302 0x2484016c1c5122a 0x24244c980250a06 0x23e449f893704c6)))) (q (q (q (w 0x9600188c30932 0x36f40f98da716c1 0x1ac01d41199c9e 0x36ec0b88e4f0232) (w 0x207402e80248077 0x46628188f8804b 0x23e449e807504c9 0x18520b8c93f0006)) (q (w 0x26bc6eb40818102 0x2063a784a90102 0x20421589ad1bad 0x24404b40818e9e) (w 0x1fe46dd87bd0126 0x103c7178735030e 0x20fc3e88dbd02ba 0x12842538c191212))) (q (q (w 0x24dc24c83db07ca 0x1fb2048c30f0c3e 0x238c1d880938002 0x714072853f13ea) (w 0x3440f0853681cb 0x1fe41cd85970812 0x1040c3846b180a 0x1f1439a895f12f6)) (q (w 0x39448a88d10fa2 0x18dc34e8937038a 0x34649f840f06aa 0x145c47580270685) (w 0x8dc3b78297072e 0x245427d82f101cb 0x103c06881cf1906 0x1234484883f02ba))))) (q (q (q (q (w 0x204245849b093e 0x126449588e10122 0x207400188f9061e 0xd5431b869d04d2) (w 0x24dc49f802502e2 0x180c02e819a8103 0x1014238846b0072 0x23e4470839d0842)) (q (w 0x288c53a8aff0006 0x1f5c3ec87db12c6 0x2042cf8b27180a 0x940b8830f0c3e) (w 0x9649f8937103a 0x24fc49e80750ba1 0xe600188f9126e 0x31ac061824b06a1))) (q (q (w 0x1c54393833b12a2 0x25ec4af87d1152a 0x1f14200892b11c2 0x13c4043809e8103) (w 0xb2c01683730782 0x20431f402d84f2 0x207449f861f004a 0xe449b800311f2)) (q (w 0x230c02e80128103 0x27e48a80918006 0x1643fc89930059 0x27c27f838b0a12) (w 0x248446180810ae2 0x24243e5878b103a 0x18fc3e7878114ca 0x9449f80390c3e)))) (q (q (q (w 0x244490402d926e 0x16a2040c81d122a 0x1f344bd84010f62 0x2042b586e90f8a) (w 0x9447c892b11c2 0xc49f861f126e 0xe40168319060e 0x248400180128103)) (q (w 0x1aca048c81d00ba 0x2c4c6e480590a12 0x1ec404889150716 0x1f2c3e6897b0f16) (w 0x15c4213863b0f8a 0x24dc012892b0102 0x2074461893f0c3e 0xe40168319060e))) (q (q (w 0x45c0ca81ea805b 0x228c39286e70d56 0xcec17780eb06a2 0x1d540448bff12a2) (w 0x1f1454a895f12f6 0x187c49588e10fa2 0x20600188f9089a 0x25ec4a8833b1145)) (q (w 0x1fe425c803a8123 0x2994484848b00b6 0x20fc00980910ef2 0x33bc48a82fd0636) (w 0x20430483ef0c7e 0x24dc012881d1256 0x248446180390c3e 0x4e001802d127e)))))) (q (q (q (q (q (w 0x24fc00980030231 0x1d3c3264013926e 0x1f14200892b11c2 0x24dc52c87d10e6a) (w 0x24fc00188f9061e 0xf9c02f8096805b 0x14fc5898915048a 0x48425686070482)) (q (w 0x19c41f840f195e 0x18dc1aa869d038a 0x1e04532890902ca 0x1cd40c387f90f9e) (w 0xc1878a590fa2 0x24dc2138571127e 0xb42b884271aa2 0x29643e687b1126e))) (q (q (w 0x2452016c30f127e 0x143400080c3125a 0xf6c1a68c6b0e9e 0x23840168dbd12a2) (w 0x25ec4af8a951256 0x299448487c50802 0x29643e887cf0f02 0xc47c830f126e)) (q (w 0x183c050402d927e 0x448a84331906 0x39c1cd814f1b7a 0x22423585970226) (w 0xb42268a6b0eaa 0x187c532890902ca 0x1e043e2897b12be 0x1cd40c387f90f9e)))) (q (q (q (w 0xc3c52c87d1126e 0xb600188f9127e 0x18040e780b10375 0x2743ca8cc31642) (w 0xb44908599045e 0x2a541aa89371256 0xd643e687b10f22 0x1f4439a87c512f6)) (q (w 0xe4187802514b2 0x23e4009893f103a 0xb2c0ec40138006 0x24f44d28db700ba) (w 0x207446180130cb6 0x20bc0008914804b 0x24243428189068e 0x4c012893704c6))) (q (q (w 0x174022402d9186 0x20fc13189090073 0x2074461802d0636 0x960098921004a) (w 0x48a016c0030911 0x264c4fd815101f2 0x19b4318835d09c6 0x33c401c88c30d0a)) (q (w 0x1a1428d881d0cde 0x230c0098025005a 0x96009802d09a2 0x10a437c84f50ef1) (w 0x3a4029883b0d6a 0xe602e887501d6 0x13461082e70215 0xe841da852f078a))))) (q (q (q (q (w 0x1161868a488077 0x17e1d384230dad 0x19e00982631c91 0x2f4452882890671) (w 0x2ac3f6408193c2 0x12e427d800101ca 0x96c04187f88003 0x1caa041c937048a)) (q (w 0x29bc1b085fb1892 0x448a856b0106 0x20fc207815d0cba 0x23e449580810182) (w 0x2074009865b126e 0x98c484800306aa 0x94033893d061e 0x1740ef40019242))) (q (q (w 0x5a40a9807f15ae 0x207402c87f902ca 0x242400984d10006 0xefc615408184c6) (w 0x2a542e7878d0fa2 0x43c14e87ad0e3a 0x2b22048c56b061e 0xe2432e8a9d0106)) (q (w 0x2dc0608467107e 0x165c2db83c10122 0xa1c30882950ce2 0x15ac0e282c11bce) (w 0x134404089151906 0x4c49b800101ce 0xc3c1318909103a 0x24840128067127a)))) (q (q (q (w 0x1cac4af84ce8003 0x20404183608103 0x21d441f830f1212 0x103c32e800311f2) (w 0xc47c8875107e 0x18bc0494081927a 0x13440b281691bb6 0x36dc009808101ce)) (q (w 0x9403380010a36 0x2061318909103a 0x37c03182170685 0x12e432e868f0242) (w 0x28fa041c16509a2 0x21d408780e70f26 0x15ac041883f0182 0x20448a84f91906))) (q (q (w 0xd5440e83a11b6e 0x23e40128067127a 0x24dc000851b0006 0x98c484801309a2) (w 0x4e36283608003 0x9fc097805d0595 0x242440e80011b6e 0x1f12012c8c304c6)) (q (w 0x2a41b540679522 0x22344dd408182b6 0x1b343c287790412 0x3ac06089f9134e) (w 0x345a041c87501d2 0x7dc5de40918cea 0x17142f68dbc8127 0x102413e832b159e))))))))) (q (q (q (q (q (q (q (q (w 0x1643fc8165087e 0x1a3425b881d11ce 0x24f403a8001005a 0x207402e800311f2) (w 0x25e0c28da680eb 0x15a448a85970641 0x1f7c31e8905180a 0x1ad444682090fa2)) (q (w 0x20fc0608051179a 0x134187892b11c2 0x9f4016843f00a6 0x207402e80011b6e) (w 0x9430f800311f2 0x132c0f2409d80ea 0x27410881fd012e 0x20746db843f00ba))) (q (q (w 0xf0204bc001005a 0x39c0b288f5098a 0x23e441f80c1140a 0x9403a830f0006) (w 0x25c49f881d1b6e 0x32ba012c02d0002 0x940b78cbf099a 0x9f404b893f0d02)) (q (w 0xb46db805d087e 0x1f2000c001103a 0x1043bc4025861e 0xb66a9892109d2) (w 0x10ac00188f9127e 0x98405f836e80eb 0x1f633c840302c2 0x230c00082e300ea)))) (q (q (q (w 0x2fc1b54075927a 0xba40e48173169a 0x2a6c1668b0b0ff2 0x840c68a7900b6) (w 0x168414e829b089e 0x257c388897708da 0xe8c3c28779152a 0x354c4908ae509d2)) (q (w 0x449588e1127e 0x10ac00188f9127a 0x359c4f489208043 0x230c03a80210cf2) (w 0x8600188f9127a 0x72405f821302f1 0x1d649e893f1616 0x37da010c021126d))) (q (q (w 0x4a204bca130826 0x2761b4826106c6 0x24f401082050001 0x129407d40219186) (w 0x29dc13080a8813f 0x70401a40a1912e 0x9b4002403584c2 0x52408d80350102)) (q (w 0x11642cd873a806b 0x18fa055c5d70baa 0x1de44b1895f185e 0x1fb2058ca650ef6) (w 0x4cc0548071154e 0x58401a880d147a 0x35c0b0865d0222 0x1bbc22140358002))))) (q (q (q (q (w 0x11c4044833b07fe 0x25ec3888781099e 0x281c3e287cf12be 0x23e449f88e1094a) (w 0x35c70640718006 0x1c6038883f0113 0x2de17c897d049d 0x2068c2cd0001)) (q (w 0x344044403f807e 0x129441f800102c2 0x24dc00188f90162 0x10ba058c8c30042) (w 0x1c5c3bc863d07be 0x1c400040e58f8a 0x20fc2528c3680e3 0x171c0388683044e))) (q (q (w 0x23e4068800102c2 0x9fc5f040718006 0x1c405840d182f2 0x24f2010c8c30042) (w 0x98405f407180fa 0x248203ec36f06e6 0x39c49b8d530792 0x23e40008071127e)) (q (w 0x230c49e84950006 0x2c600082e30042 0x10ac27289df0e31 0x20fc06b811081f7) (w 0x4085c161094a 0x45e07d8920821f 0xc47c8937021e 0x2c7441f41198792)))) (q (q (q (w 0x9ec61c8081127e 0x230c15f81bf0232 0x4171802101ce 0xb3446140818162) (w 0x125c15d40b18002 0x43e0833502c2 0x23e449f8d531242 0x46607389370006)) (q (w 0x58415d8985082d 0x190c25784c30243 0x48e00080e70232 0x1a9c53387c1056d) (w 0x230c000893d0246 0x48e058802101ce 0x44208bc117126d 0x45c0e5876f01b6))) (q (q (w 0x42c49880f102c2 0x400188f90246 0x2c401080e71186 0x230c102893c81e3) (w 0x3c4461810b022f 0x401080e70162 0x81c17787048217 0x1f04226848f0f46)) (q (w 0x26f449084430b4e 0xeac21282bf036a 0x2544602833b09ca 0x1f143e7897b0f02) (w 0x45c30f810b0c7e 0x449588e1127e 0x171c00188f901ce 0x8601080b101e2)))))) (q (q (q (q (q (w 0x3c4010868301a1 0x8604088c30002 0x13a43a784010ef1 0x10ac18284a3093a) (w 0x24dc215802c8103 0xdb2016c8f9127e 0x230c13d893d19ba 0xc6c16f883e81a3)) (q (w 0x4016827b01a2 0xc01082fd1186 0x1684388402d8162 0x13a441f87790102) (w 0x449588e102d6 0xc47c80211186 0x1c443bc40d18856 0x10ac04084e90b42))) (q (q (w 0x184458481e68103 0x1bc014846706d6 0x4ec088880d01aa 0x344040883f01ae) (w 0x24ac47084990232 0x8417e88c30002 0x354c490802d0162 0x23e449e893f126e)) (q (w 0x12bc09040298006 0x1d407381190c86 0x924105831f024a 0x1dfc4bd87b105d6) (w 0x24f40148a650ef2 0x8446180011256 0x2484016842b0162 0xc47c89371aa6)))) (q (q (q (w 0x1a6c5f74029927e 0x230c00080290c6e 0xa6271802105fa 0xdac13f808d02a9) (w 0x20fc0b580f5057e 0x2c401481170636 0x8417e88c30002 0x338c50e803e8053)) (q (w 0xb8c016c00102c2 0x26945b583250002 0x24f401082fd0cb6 0x1c201fc0291186) (w 0xc94000803f005a 0xbf432d89a516d6 0xa4461893d0042 0x24f44d28b6b07fa))) (q (q (w 0x196c01082fd1186 0x383c087402d8052 0x20fc0b582fd0932 0xb8c46180210636) (w 0x3cc1f9403f8002 0xd2037ca810ce2 0xc26789210202 0x29943bc895f019e)) (q (w 0x46c01f806f09be 0x9841368015000a 0xa417e836b06ea 0xb418d883f02d6) (w 0x417188c30042 0x6bc6ba4015926e 0x35422d84611902 0x10c40680cb039a))))) (q (q (q (q (w 0x18c44e48293027a 0x1fe45a6826704e6 0x5405882a500b6 0x20fc0b5802905fa) (w 0x230c010802d0636 0x1a0c02340158002 0xc6c41f816b002a 0x230c0008029005a)) (q (w 0xb4402040158042 0x13a43bc88010043 0x222014c42b061a 0x843bc8a730fc6) (w 0x23e46a9892105a2 0x130c0644021907e 0x95c5e4835e805b 0xca44b340358c3e))) (q (q (w 0x168401a834d139e 0x187c05b897502fa 0xd612b842b061e 0x2be401a802d1279) (w 0xa441f802104ae 0x238449b8d531242 0x24fc00a80011256 0xafa010c00311f2)) (q (w 0xf4a014c2d1038a 0xb4462f4035819a 0xd4088403f81ea 0x1de460e87f902be) (w 0x248415f81c3007e 0xc47c80f50052 0x1ea014c00105a2 0x5341118493047e)))) (q (q (q (w 0x36c471807f02a6 0x235a01ac15f019a 0x1dc435b818f1786 0x6e4301844f01da) (w 0x257c4de84cf1286 0xd3400081071256 0x23e4014830d055e 0xfe49f80150006)) (q (w 0x2f6c5b186890789 0x10639587790546 0x10e60e89ab04a9 0xe8c14e80bd01d9) (w 0x2774235846d0bfa 0x1e8c39689530cbe 0x1a2438586d30d96 0xc345ed86cd16c6))) (q (q (w 0x11e020897b12be 0x1e402780a50fc9 0x1cd45ee8a95002e 0x10401f80470f0a) (w 0x24ac08380210b8e 0x4014830d11c2 0xc47c893f002a 0x1c60e58af280df)) (q (w 0x7c25e81d11229 0xb04089811f036a 0x115414a80b508ce 0x1bc038800d0146) (w 0x49401a8e550c86 0x1dec4908b1d127a 0xd84122834d0e06 0x1e1439a835b012e))))))) (q (q (q (q (q (q (w 0x171c020803f008e 0x238449581070042 0x10c3fc815f01ea 0x5447c8029061a) (w 0xc2718001127e 0xd64318100803f 0xd0c13b8cbf0239 0xfe00080d715d6)) (q (w 0xfa023c4c303f5 0x541aa84e3006a 0x1fc08d89c0806b 0x18c03488e3000a) (w 0x103c6168047006a 0x1fe43f180f501ae 0x138c00180010086 0x20fc00a80290042))) (q (q (w 0x894508403f803e 0x55c09a811b008e 0x1fe406b84c301ea 0xbf4187893d00b6) (w 0xa400f883f007e 0x5427180010042 0xe4c220401f8006 0x1940cf840d005e)) (q (w 0x7b2010c26f042e 0x19c465982710bc2 0xa4c30580071ada 0x6fc0e282bb052a) (w 0xbe07a82d1057e 0x338c03980db0fa9 0x59c003819f005e 0xd4a017c0f505a2)))) (q (q (q (w 0xf5c311822d049a 0x24f42528cf714be 0xbc40089370122 0x7c32d80011256) (w 0x26a2017c015061a 0x1201fc4a506fa 0x11e0108063026e 0xa4017802d107d)) (q (w 0x2004014402d802a 0xb449e830f126e 0x130c049402d802a 0xcbc035803480cb) (w 0x40ab80430ff2 0xb4032893d061e 0xa400f802f107e 0x22c0004015802a))) (q (q (w 0x354c4a04001802a 0x4447d89391246 0x20f468f8836802b 0x86c00a861f03ae) (w 0x7e00080110006 0x20f441b8d531085 0x1ff46a987f08053 0xb63f787f70fe6)) (q (w 0x16fc30583c710c1 0x50c0df82430572 0x2741b6809b017e 0xd60ba809a805f) (w 0x1c44021c0591041 0xee40a1841b0b2e 0x13ac3bc803501ce 0xdc01784990892))))) (q (q (q (q (w 0xb3c345861b0022 0x4001801b1386 0x7c021402f8436 0xfaa017c02f003f) (w 0x111c0bb802f00b2 0xc0008011005a 0x186c4e18034805f 0xd600082cf0d16)) (q (w 0x2434480850311d9 0xd400f8043920e 0x5dc016802f028a 0x7e00080110006) (w 0x23dc47e809f1061 0xd62818900805f 0x262032c5071029 0xb4c2518a5f13f2))) (q (q (w 0x246c48f88010016 0x2e186801111aa 0x354c46e89270105 0x3ac07480e70016) (w 0x3384005c065008a 0xe446340458022 0x23a4499893b00cb 0x58c0228821124a)) (q (w 0x6c00f80110052 0x76a022c0010006 0x58c034c8b700ba 0xc00d804507d6) (w 0x24ea00fc01f0002 0x129458e892501f6 0xc01780290636 0x54022c0010022)))) (q (q (q (w 0x10c00f80010006 0x7e00080110006 0x23ea005c0110015 0x267c49c402f805e) (w 0xbc0008011008a 0x121c00f40438006 0x15c016401f8002 0x1a2c16781d900fa)) (q (w 0x354c2e9800b1176 0x4001801b0022 0x1f402d802c8017 0x230434582cf03b2) (w 0x2374493881b0106 0x6c008800b123e 0xa400f80010006 0x400880030036))) (q (q (w 0x7644e1807c8017 0x194022c68b059e 0x249447489331276 0x44014800b1042) (w 0x4001801b003e 0x1a402280008017 0x4001801b07d6 0xf32005c01f0016)) (q (w 0x10ac2488a650bf2 0x24ec00fc31b094a 0x54410892511d2 0x2c01780290086) (w 0x2e00080110006 0x243447680110069 0x4001800b120e 0xbe24380008017)))))) (q (q (q (q (q (w 0x2a01acce1118d 0x37e4224400b805e 0x5140d6402f8be6 0x19b41678a6703aa) (w 0xbc31486730022 0x400586730022 0x10ac0db8d08805f 0xc6c25280fa8087)) (q (w 0x35941154045903e 0x1e443d8839f1a92 0x17e431086230ae6 0x297463f87790efe) (w 0xc6c25284eb03ae 0x232447888fb0856 0x4008800311ee 0x248c060804280af))) (q (q (w 0x25e2021c011102a 0x239448b806589f2 0xdfc00f406984ba 0x1a6215825d00d2) (w 0x105463780e70359 0x182c3368d4f0b2e 0x174034406f9546 0x2314458801e80d3)) (q (w 0x23944978038803f 0x1a400f830d15be 0x10c022842b0182 0xe61e68d08803f) (w 0xe410d82790dfd 0x237412e891309f2 0x206c33f8011123e 0xfc460403985a6)))) (q (q (q (w 0xc588805d0072 0x206c0008011123e 0x4005801f1272 0x4243802f00ae) (w 0x9740328834803f 0x4441b842b105a 0x17c69c403980ba 0x3a40758167002e)) (q (w 0x31fc169803b01ce 0xe4415832300ba 0xe8441c882d076a 0xc4188011106e) (w 0xe6420883d0002 0x7c01c84870ffd 0x7e017800b0002 0xe8400884f900dd))) (q (q (w 0x97201cc2cf0cfe 0x22dc01c88ff00ba 0x185201dc0111202 0xb4c38b82bb050e) (w 0x39c663805d0bfe 0xec43a804d00a2 0x4448083a1119a 0x23b4419802f0e8a)) (q (w 0x4005800307d6 0x121c410400b803e 0x2c2418000803f 0x6e00d88fa8017) (w 0x1a2c017c2e10141 0x4449188bb0077 0x1d144c587208087 0x282022c01b1aa6))))) (q (q (q (q (w 0x10c17080451332 0x11600d8011006a 0x173a02bc997005d 0x10ac4ac87ab1652) (w 0x1a02fc6290742 0x15a402f80e705a6 0x2314261898710aa 0x1144cb8057116e)) (q (w 0x400d800b0086 0x1a2c2ee40438006 0x2c0088923066e 0x153430d40458002) (w 0x17e02e804280af 0xad46a98c63003d 0x2c022805f07d6 0x11600180010036))) (q (q (w 0x2b4c4af87911731 0x11402e89cc80bf 0x15a021c0430002 0x1a2c01d82cf027e) (w 0x10c46089390986 0xee000800b0022 0x257c6eb8bff13f1 0x13a43c287790e6a)) (q (w 0x261a021c42b009a 0x10c49286730cc2 0x4448d88d50856 0x240449184c3067a) (w 0x11628180438022 0xc00080650035 0x8dc0fd40578856 0x7a401681bf0386)))) (q (q (q (w 0x24642a584c300b2 0x44474813900ae 0xec02182d3008a 0x400580030036) (w 0x359c0738006808b 0x10c022867310aa 0xc00d800b0986 0x76c00082d30076)) (q (w 0xc000801b0076 0x18c0108342808b 0x359c021405781be 0x2c001801b0076) (w 0x19600080450e8a 0x184423383890d61 0x39c0b382bb01be 0x10c1d082d300ca))) (q (q (w 0x2c001801b0076 0x19602280010e8a 0x9140a8812d0819 0xde426f808702b2) (w 0x1fec5bc8a990d72 0x1644af8a0d0f62 0x1df43bf804d00a6 0x299404a83f90ef2)) (q (w 0x250403284990c9e 0x23943a283a11aa6 0x6c0058043008a 0x11601d80030002) (w 0x1eac2e7859715a5 0x19cc4c389590ad2 0xe846a9842b003e 0x7435540538986)))))))) (q (q (q (q (q (w 0x250c37a87f5089e 0x1df44af84f5141a 0x10ac27480330ef2 0x10c4058053003b) (w 0xfac000800b0036 0xad401d8003008a 0x174019c001008a 0x1161bb80008087)) (q (w 0x1eaa029c01f0001 0x261c2b485d700be 0x354c21580530ce6 0x6c00584c3008a) (w 0xfac01982570002 0xad401d80030086 0x32019c0010086 0x244c20780ff08c6))) (q (q (w 0x1bd43318ce50132 0x1ad431287970fba 0x86c3b387690eb2 0x13406180bb02f6) (w 0x256c0d58ae508e2 0x14bc49388dd024a 0x281452b810c8087 0xbf42de8ca7037e)) (q (w 0x261c42a803703f2 0x24ec554862905ca 0xb4c008891f0086 0x49a01bc9390986) (w 0x1a021c2d30a96 0x13e44bc821b0056 0xdc07380431226 0x4448f82d31622)))) (q (q (q (w 0x24e400584c311ba 0xc00d803b120e 0x34c402e80010066 0x424180010066) (w 0xce33f80a08057 0xac005845f11fa 0x4447888b50cd2 0xc47680030002)) (q (w 0x340e18d4a806f 0x71a021c40f0077 0xb2022c279033a 0xb84021804500b2) (w 0x400880031176 0x10a016c65b0016 0x140c0164045838e 0xc24017402d806e))) (q (q (w 0x359a029c0111176 0x14c00ec961003a 0x40058037005a 0x8606f8020806f) (w 0xdc45b828d005d 0xb6000800b005a 0x8c4350806111dd 0xd5401586370cb6)) (q (w 0x4447888f31192 0x59a017c0030002 0x37c02340378702 0xb4c1a9803705d2) (w 0x33641b0822d04a6 0x1fbc3c2873502b2 0x10ac017812b09d2 0xc3c005800111e6))))) (q (q (q (q (w 0xbe001802d0056 0x8201bc0ff0019 0xb4c003816702b2 0x246c3f9845301ce) (w 0x2c000801111aa 0x4240958c7f005e 0x1e015802d061e 0x56420780570075)) (q (w 0xb4c01586370016 0x7400340218002 0x272c0364007805e 0x10e401d401d931a) (w 0x197420781590012 0x4c122825b0fe2 0x4e1ed84270ae2 0x152c0d383971b5d))) (q (q (w 0x31ac52a8d76805f 0x23fc2b5801d0952 0xec00b80df005e 0x18dc0058125081e) (w 0x24041698903119a 0xac00188ed0022 0x760008007005a 0xbe42e58d4d0335)) (q (w 0x1e5c1b08c1915fe 0x1d9c39a8a9512c6 0x11344a1876b0ec6 0xbe026830f0c42) (w 0xb4c01780130039 0x2434466830f0016 0x400889010a06 0xc476802b005a)))) (q (q (w 0x11410d4007800e 0x10a009c49915ca 0xf14009883b002e 0x249c1da861f0366) (w 0x244a009c4a111ba 0x4448f825d0072 0xc1c18c8234803b 0x4c5228a4b1806)) (w 0x249c00e893b0c3e 0x23041708011123e 0x27 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031669),(1,1761333),(2,12483674284),(3,8855446023823079833625),(4,14631420108),(5,16107405365),(6,9798992004),(7,1085495068914720932),(8,2040039),(9,2776769474377941677853440690207654791587627033),(10,76776087826070365180756065),(13,136903559970902),(15,139654687866904),(16,72543814309120253230489640),(17,63473212966840620112853604467378290704),(18,46691668915616118532025549192419516436),(20,76775645018598015891071004),(21,16107143221),(24,1116993871718416424),(25,9408960980014307975208),(26,9372026979811743948864),(27,10134634628),(28,77078208559951337598263383),(30,8449626711987856711813),(31,4612122915424696803357),(32,8356667225514579886667377781579805),(36,1761433),(37,172881056634404904272801227475779668123673),(40,47830702170131),(51,14056914436756376961046),(59,84121565429800),(65,21103644623548494313357609015846346777),(71,572025876515373109),(72,140204713115889),(76,1000311167864884772604549259304),(84,106115557081245),(85,4103783587766514538205580751662098357181497392),(87,8892375579807630630952),(89,33618529911249951626432171977823152672423033511956),(92,14647831735064479375385),(105,10000425012),(108,626472924403035518565576253481),(110,10268876852),(112,10537312308),(113,10000310324),(114,560806112347872026631124188117534387847209),(119,11601817866736280165085654326225467260468447092756),(123,10268893316),(125,37783101291041914176069692),(128,14832746653),(129,139100905914420),(130,118206560108584),(132,68725987041340),(138,1153058403603497092),(149,508960088569380881),(152,1148550411030372404),(156,17047003262),(158,101166748106902),(160,828760199649271860),(163,136903559741526),(182,13023964328121550209060),(189,307041169708493862060008423452),(190,563003285842821180),(191,16710893592),(193,1032535087800632760920801976356),(201,9408960995957830779040),(203,4612235513113841410093),(204,3726683684793225478149),(207,95118829854760),(208,77380661380312226703474833),(209,90718635196456),(210,125905154768936),(212,9445602261633181393046),(213,436899747228860438),(216,1026915284114505769),(217,572024229798355023),(222,9408924951217289035828),(223,11745419304),(225,11208286248),(226,15503515688),(230,1035923583015108649),(233,9408843866630572310661),(238,9445872508950931685533),(246,1044936280432214056),(247,63140865378312755687914631901024313397),(248,828760198978109492),(255,2576175538225075449395465035399212),(256,84672462872628),(257,1612476690469806167),(264,1085487367500996648),(266,386283236050378982394293657624),(268,140204713123892),(270,37782916814576383022219300),(271,6789181032580426907688),(272,1121502421765488692),(274,132503634845841),(276,9408961006403191046196),(281,136354475475031),(283,131951932645510),(284,1153027619962683537),(286,125351036878872),(291,132503634845736),(296,140204444623055),(300,106115556081704),(303,91819019894824),(318,132503030603816),(320,188023401308247),(321,572025879535607895),(327,1466420),(328,12013690932),(332,12349259828),(340,12617719860),(341,846777896961998900),(342,846777896022474804),(343,4685936913316963663932),(344,1148554810351878184),(346,138555176222744),(353,12953526324),(354,12415565864),(355,12416393268),(356,16711622708),(357,12953526312),(360,12416393256),(361,16711622696),(365,136902151184436),(366,1139547611097137192),(378,1126036806107693096),(384,1031425481684066356),(385,4686036004053637881904),(393,4612235513111626752041),(395,1787965338701471762),(406,846777896961876020),(408,139101174472756),(416,136900204724276),(418,140754200363060),(421,4686022496006420422697),(428,115464222261430136812830767),(443,16710942744),(445,12953239604),(448,10134519894),(450,101166815035432),(455,828760199582089268),(458,68726725288027),(466,14362001449),(467,1860048775423909967),(477,1711473419906539573),(491,436899745752383536),(492,1148557009912471759),(494,12953370676),(495,14021110831815758454861),(497,572013784035090494),(500,136901613322264),(501,15033171992),(506,37783433282878050243330084),(519,1286291),(536,136905372803112),(546,277331515718263861816842534956),(553,17614238560737193540154003866645635094),(558,114859316620756203868667949),(576,563017030140600349),(606,125908712800453),(611,76473450466229845768126668),(612,140204713058511),(638,15436906723),(647,140754468184116),(654,1612349146651181143),(659,13134969046239419998249),(662,16779067539),(663,53332153065494),(674,16711213108),(678,1080992019110461481),(681,136905372475432),(683,11363649245956354228265),(686,4612122918174616764476),(691,1720444884832018511),(694,16644243497),(704,9187347846801478688820),(713,136900204798004),(714,1148554809747972148),(727,1135012671898640540),(730,136354811027508),(757,103366442246196),(762,12953116724),(802,11007107124),(805,279807093676109723846278717476),(807,131956228079773),(809,14362001432),(814,17114554525),(820,1121513967912951894),(840,479135186863242091029519513687367696400390),(858,1823994134176776196),(862,973058653721318497156032217154),(889,63478344428853673276751626299618377793),(899,14352044320389790793794),(906,14794766178158820032578),(922,3547457),(930,138555176222816),(933,3514697),(935,14942340130748496445506),(937,14610298737421724516418),(944,17181958363),(948,3514711),(952,108099036648620036),(960,3514721),(966,3481957),(967,16644841496),(968,3383655),(972,126035128835757662777286697),(988,11363487112520941248532),(993,105563317338153),(1029,548888),(1042,103366367436633605014601732),(1062,77078282130749906077515828),(1085,136904499298328),(1103,1253428),(1104,12953296948),(1106,16912449560),(1127,1153060608666992797),(1137,136349240836228),(1160,1002769214664167623753611198530),(1189,936836693155217543),(1192,210015244755006),(1197,391851652166107156),(1199,3383639),(1201,3416445),(1205,563017030409396301),(1210,4686036006805437022256),(1213,3383679),(1226,1445725305884565583),(1240,101709120864280),(1245,1860056472005304382),(1246,227056064061478),(1249,10201727017),(1254,136902083084312),(1255,262470492037476332793191841836),(1258,12349259923),(1271,210015244476478),(1284,136901613223960),(1298,3137879),(1303,32039854985043497655148562),(1314,563017030140919868),(1324,1711437685778513980),(1340,1787965337157812228),(1346,136905372770497),(1347,153941761531924),(1354,3547445),(1357,1783483730447679532),(1361,828760194884083799),(1366,9187564042126802657476),(1379,140204713058509),(1394,436896997980028950),(1397,986376289861664908),(1403,9445755388969925075104),(1412,127005942497455),(1416,1080981565830127687),(1447,1153061708312805542),(1458,88514981232656),(1459,24763965520),(1473,210015244132399),(1488,12102523333613684621382),(1489,63473212927219888730776961222961381420),(1491,1612345298225651719),(1493,131951663906868),(1511,4686022469615054446621),(1518,1441221704109383721),(1525,572025878663102524),(1530,13577366650332836921392),(1540,8892267488468502978700),(1548,14020088513050138124341),(1549,563017030879158301),(1558,628946386002710172616673640593),(1591,4058747620859629322262),(1592,1544791303614152742),(1601,4612194980714980483113),(1603,1153061708514443439),(1637,1148557009375502556),(1658,463926292795146262),(1659,563017030140698653),(1672,139104932921537),(1676,792729752825872495),(1684,23623114829),(1688,136905304703000),(1701,12349390983),(1705,572019281996030039),(1725,14905446628856040955950),(1739,123155436830816),(1747,16644235396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x126401080590fed 0x4c1aa830f0aba 0x247c015800b1622 0xc47b80010022) (w 0x64a003c007120e 0x1a009c2cf02b6 0xcc404400780ba 0x20546a988211362)) (q (w 0xd54010401d8022 0x1f8440a80fb0932 0x4400e830f0256 0xac00183eb0ca6) (w 0x1c00084870016 0x4cc57b803c803b 0x2425e8237022a 0x3fc0a580a90c9e))) (q (q (w 0x4c0d4836f09be 0x19740ad83e9081e 0x354c41088090cfe 0x204a009c011102a) (w 0x208440480130072 0x4e00888151aa6 0x1ce43d583a70e0d 0xe842158ba10156)) (q (w 0x6e400c88248043 0x1e444de87b50166 0x1d0c3a58a9512be 0x3ec25080210e9a) (w 0xc3c215880b02fa 0x4c40b8c8304ae 0x40088487102a 0xac329800b024a)))) (q (q (q (w 0x74001800707d6 0x1e00080071a62 0x2e2ad80670775 0x1e0008483000d) (w 0x22d434a86690c35 0x400384310006 0x9454380988027 0x128424d874f01de)) (q (w 0x291430f81b3061e 0x84200cc61f061e 0x28ba00ec06315d6 0x187c0d984a10936) (w 0x4c16980190176 0x400888f10036 0x291400188c911e6 0x6c009861f061e))) (q (q (w 0x40a380010006 0xb4c15840138006 0x1c00988fd0033 0x4e02e80010006) (w 0x231200dc2d30c35 0x10c400d86870d2a 0x6a010c001000e 0x6e00080070862)) (q (w 0x7b4616821f0279 0x74006402584fa 0x1fac5b2802501fe 0x9200ec82b081e) (w 0x745b280df006e 0x164415840f0fd6 0x1c218800305a6 0x231c30f84810002))))) (q (q (q (q (w 0x6c33d8695116e 0x120c01080070002 0x8443fd401d8002 0x103c012402180b2) (w 0x16407387fb02b2 0x5ea012c84112b6 0x6ac57280210916 0xe84472892f0a5e)) (q (w 0x289414040219082 0x35ec1af86911706 0xf8c157872b0ef2 0x1ad407380991376) (w 0x8402680bb0186 0x23941d08083004a 0xc3a28923125e 0x19ec00e84310022))) (q (q (w 0x1c00d86930d0e 0x8600082d30026 0x1ad4305801705e9 0x39c07480990576) (w 0x42402684a108a6 0x246c4808beb011e 0xc3c169801111aa 0x30641068022804b)) (q (w 0x1cd44b187dd06c2 0x1dac3b187690016 0xc3c1aa847100b2 0x23c1a683a10c3e) (w 0x140cf81ec8017 0xa4c0df82f5048e 0x39c15d82bf0c16 0xb4c21885c70016)))) (q (q (q (w 0x1c3498021004a 0x4c000801d0036 0x4e00b800c8017 0x4e402c80af0ff9) (w 0x6c33d82d30016 0x2e00380010862 0x5e00484bd1559 0x362005c05d0015)) (q (w 0x1a1c26188cf067e 0x76003857d0002 0xb0423581b518e1 0x8614386010c06) (w 0x8e000800b06ed 0x1c00086951399 0x10c44d8861b0016 0x960058001000e))) (q (q (w 0x4343800b0569 0x3fc009402b800e 0x264150828b018e 0x1d3c107845d0d9e) (w 0x126c0f789cf0e2a 0xf7c2b3835912a2 0x1de43ee8a590c7a 0x1da439a8a9512c6)) (q (w 0x171c3b5876312be 0xb4c187880b000e 0x4e30f800b0002 0x2fac0d989110131) (w 0xa0423880e7055e 0x1bca016c61f0742 0x1f7452c83df0936 0x1da400989630ef2)))))) (q (q (q (q (q (w 0x103c016876312be 0x208430f803f0ffe 0xc3c24382d3102e 0x4405801b0056) (w 0x194c01280230742 0x270a009c0030016 0xfa455182930472 0x1a54001865306ee)) (q (w 0x4003800b1012 0x6c542887a8037 0x2c00080071012 0x4c00dc001090e) (w 0x17bc1498224804b 0x6d407385970582 0x1e444de84710406 0x15f43ff804112be))) (q (q (w 0x205c4058547003a 0x205402d87e10742 0x2c00186530022 0x7600380010d0e) (w 0x113c3b880c50331 0x11ac2388ba70c06 0x202c020895f0f22 0xc32983a1102e)) (q (w 0x4008881509f2 0x6d468c402b8016 0x13e41d08cf518de 0xb40738c2c805b) (w 0x5640ee826b010a 0x204c01587ff0986 0x138c0038687003a 0x4440a805b0fc2)))) (q (q (q (w 0x2c00186530002 0x126c4bd8ba2803b 0x155c1fa85750e2e 0xc3c005880b043a) (w 0x1d8a015c1910c3e 0xa2423581ff0f32 0x13e40cb802b0c06 0xc00586531016)) (q (w 0x168c2d2861f061e 0x39405387b88057 0x1d4c0f7844514f2 0x18fc31e83df0936) (w 0x257c54a89630ef2 0x13c02a876b0ec6 0x202c00385c708e2 0x168c2d2861f061e))) (q (q (w 0x194c1d082830056 0xfd2016c0030016 0x3b40c786d10d7a 0x7ba017c80b0ee2) (w 0x1f143bc80e507be 0x113c01781b9137a 0x1c2e3828108d6 0x169430f830f1016)) (q (w 0xe84141802b0b46 0xb4001800b0ca6 0x1f741a689508057 0xac4af876901ca) (w 0x187c18780070b8e 0x2c32982830b4a 0xb407380210006 0x205c1d0801d103e))))) (q (q (q (q (w 0x4c0008011102a 0xc0058653004a 0x400f8001090e 0x6400340138016) (w 0x6c00cc0130002 0x332c26484c68037 0x2a540c1401d958e 0x165c28e879b0f26)) (q (w 0x183427b818b0cd6 0x2400b800f0c0e 0x194c3b08251097a 0x151c33d80030016) (w 0x207c18780070002 0x1c0008547003a 0xf64004400f8016 0x1c563867b0ec2))) (q (q (w 0x18645a740178002 0x31bc0da85970342 0x2c32983a119ea 0x2421e84f90006) (w 0x1c33d876104a2 0x149c1fb401d8002 0x87438e85690f1a 0x7e18781910aae)) (q (w 0xa1c160894b0399 0x302400e80e7003e 0x10f40ac810100d6 0x16c01f87e10ffe) (w 0x443b082510012 0xe8400080070cf6 0x3c40980030ca6 0x121c0058017103e)))) (q (q (q (w 0x6400d80010026 0x4005817f0046 0xe0df82b88003 0x16d2003c0fd13a9) (w 0x354c40a40098002 0xa4406981f08017 0x2440e400f8002 0xc0401888e28013)) (q (w 0xa3c0d282c5001e 0x26004805d0002 0x3e00083810531 0xaec07c85450019) (w 0xc0400082c9051e 0x400482c9051e 0x4e00081f08013 0xb6a00bc0010555))) (q (q (w 0x416140198002 0x7600082ac8037 0x34a00fc00101c1 0x407140218002) (w 0x96000828e8047 0xa62015c0010661 0x4504402d8002 0xc60008340805f)) (q (w 0xdea019c0010689 0x444f40378002 0xee000838e8073 0x213201ec0010205) (w 0x409840418002 0x11600081408087 0x6f2023c0010a89 0x4196404d8002))))))) (q (q (q (q (q (q (w 0x14e0008580809f 0x164a02ac0010401 0x428740578002 0x16e000859480b3) (w 0x86202fc0011755 0x411040618002 0x19600085ea80c7 0xf72033c0010be9)) (q (w 0x432240698002 0x1b600088a080d7 0xb1a037c00101b9 0x416440718002) (w 0x1d6000822880e7 0xb1203cc0010345 0x4154407b8002 0x1fe000810480fb))) (q (q (w 0x1da040c00104b1 0x411e40778002 0x20e2d781cc8003 0x13e032804f0019) (w 0x8601080230019 0x21601180790025 0x1fc04280070019 0x15b2003c02500f6)) (q (w 0x1e47c80070092 0x3401180790039 0x11f4003401d80ca 0x94042800e8047) (w 0x8c1d2800705a6 0x3e0048914800f 0x97a011c2d10709 0x1417982bf00aa)))) (q (q (q (w 0x1f401d80f70046 0x94168806f00ee 0xf400e4005903a 0x8e03d81bf0386) (w 0x140838233000d 0x1260128aa2800b 0xb4c00889171246 0x1c16982dd0012)) (q (w 0x19601182b880ab 0x15449c806f804a 0x11202ac00505a6 0xb4c01280778006) (w 0x20d41d0803e80f3 0x20da01fc009121e 0x9401f8cf71546 0x187c169801100f2))) (q (q (w 0x22e402488ba807f 0xb4c0088007007e 0x1602a80050012 0x1d4a01fcb091241) (w 0xf5a02acd29062e 0x12e12683110096 0x1e61a7834d1535 0x15203fc627179d)) (q (w 0x26544bd878113de 0x2a6c5ee872b0e66 0x1e4025805100fe 0x24ac47080b90096) (w 0x14601c881c8097 0x1e6002805580ba 0x12201dc03b0361 0x121c4098815005e))))) (q (q (q (q (w 0x2403c8011000e 0x1e60238020805f 0x16002805d005d 0xbe00380390465) (w 0x641bb80490001 0x8c03440018012 0x1fe2a68d1080d3 0x154c4898049123d)) (q (w 0x17400480190022 0x1c002802f0002 0x1ec032893c8003 0x354c01f4005804a) (w 0x229403e8071007a 0x20fa00cc025103a 0x6449e80590096 0x171c35188c3000a))) (q (q (w 0x16003865b0002 0x9403d8077107d 0x1430f88c319ee 0x167c21189748033) (w 0xe541898303139e 0x24ac461825712d6 0x3c2b5834b11c2 0x1430f80010032)) (q (w 0x446a9890e800b 0x121c005400f8012 0xb4c037400b8022 0x171c32d8469002a) (w 0x1740038001000a 0x1400080070016 0x13a417e816c8017 0x15c21580170316)))) (q (q (q (w 0x33dc014801f004a 0x196c169800f006a 0x5e30f80110b8e 0x1a8400b854d0065) (w 0x1c32d800b0c6e 0x1400880010b8e 0x8c6a540058012 0xb2c49e802b003a)) (q (w 0x196c00a400b800a 0x248a00ac5c708d2 0x2c0088d5300d2 0x2e0028001000e) (w 0xbc008807f0029 0x42e380070016 0xa2005c009000a 0x3c2b58c1b00da))) (q (q (w 0x4430f85c70cb6 0x4003800b005e 0x365c0164001800a 0x1cc0128001010a) (w 0x41f5890900ba 0x2002c4850003 0x1440e40018906 0x2401d8012800b)) (q (w 0x1602e8004800f 0x11c15c8083009d 0x2e03980250022 0x940428da70059) (w 0x4002800f80f6 0x34020852c8003 0x1ec0128002800b 0x1601080048007)))))) (q (q (q (q (w 0x11400281c30571 0xc03d8025010a 0x146c27e893f000b 0x4e004800106aa) (w 0x1ec49081c50571 0xc2009c013004a 0x4c09c801580f2 0x13f41aa80050002)) (q (w 0x4e00480130022 0x231c00884fd0009 0x240008013001e 0x18c056800c800b) (w 0xdc033808100a6 0x3c00280250006 0x132002c05d0007 0x6c01b8043028a))) (q (q (w 0x9c0e9400d9186 0x114003802d190e 0x9433d8057003e 0x2c003c00300e6) (w 0x5449f400f80c2 0x4e00081390002 0x4c01c800f1039 0x242007c00306aa)) (q (w 0x14007401580c2 0x10c0a28074801f 0x1cc01282bb0016 0x5400680070006) (w 0x206a003c013001e 0xc003805d00be 0x4e40358820800f 0x18402840018002)))) (q (q (q (w 0x600288a50002 0x95c48a8b6717e9 0x1c484842b0002 0x852002c0090006) (w 0x10ac325818b00ae 0x204c40888150ad6 0x40028011090e 0x1740048003000e)) (q (w 0x1743c780018006 0x120c00040058006 0x1540014001800a 0x2e2a6805a800b) (w 0xc00080390f85 0x1c2e3800a8003 0x2400280010022 0x130006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  intro h4 h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h91 h95 h106 h108 h122 h123 h188
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3920,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1069 85),(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨⟨Z332,Z4021,Z332,Z332⟩,Z1229,(R u108 Z2255 108),Z3298⟩,⟨⟨(R u79 Z556 79),Z4134,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1503,Z2560,Z3510⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),Z2792,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3939,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R u36 Z2017 36),(R u57 Z3111 57)⟩,⟨⟨(R Z405 u68 68),Z4042,(R Z405 u68 68),(R Z405 u68 68)⟩,(R (R Z1314 u28 28) u58 58),Z2343,Z3314⟩,⟨⟨(R u79 Z660 79),(R Z4151 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1527,(R (R Z2618 u52 52) u59 59),Z3570⟩,⟨Z922,(R u36 Z1773 36),Z2815,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R Z2058 u100 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z471,Z4075,Z471,Z471⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u106 Z2373 106),Z3335⟩,⟨⟨(R u79 Z754 79),Z4167,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1547,Z2678,Z3649⟩,⟨Z969,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2855,Z3866⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4002,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1213,(R u108 (R u106 Z2154 106) 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u106 Z504 106),(R Z4097 u60 60),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1438,Z2429,Z3436⟩,⟨(R u79 Z809 79),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3716⟩,⟨Z1033,(R u37 Z1910 37),Z2890,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z344 79),Z4027,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1242 57),(R u108 (R Z2274 u100 100) 108),Z3302⟩,⟨⟨(R u4 Z567 4),(R Z4138 u60 60),(R u4 Z567 4),(R u4 Z567 4)⟩,Z1510,(R (R Z2567 u52 52) u58 58),Z3521⟩,⟨(R u85 (R u65 Z875 65) 85),Z1712,Z2796,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,Z2025,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z417 1),Z4046,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1336 u122 122),(R Z2351 u42 42),Z3318⟩,⟨⟨(R Z694 u16 16),Z4155,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1533,Z2630,Z3613⟩,⟨Z927,Z1785,Z2832,Z3825⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3983,(R Z139 u68 68),(R Z139 u68 68)⟩,Z1189,(R Z2063 u100 100),Z3193⟩,⟨⟨(R Z484 u42 42),Z4083,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u91 Z1424 91),Z2411,Z3378⟩,⟨(R u79 Z761 79),Z1551,Z2686,Z3656⟩,⟨(R u91 Z980 91),(R u101 Z1890 101),Z2862,Z3875⟩⟩,⟨⟨⟨Z287,Z4008,Z287,Z287⟩,Z1217,Z2170,(R Z3258 u123 123)⟩,⟨⟨Z516,Z4101,Z516,Z516⟩,Z1447,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3451⟩,⟨Z814,Z1652,Z2753,Z3722⟩,⟨(R Z1039 u68 68),(R u101 Z1932 101),Z2900,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3931,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨Z383,(R Z4031 u60 60),Z383,Z383⟩,(R u121 Z1271 121),(R u101 Z2304 101),Z3306⟩,⟨⟨(R Z612 u68 68),Z4143,(R Z612 u68 68),(R Z612 u68 68)⟩,Z1514,(R Z2588 u122 122),Z3545⟩,⟨Z898,(R u106 Z1755 106),Z2802,Z3784⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,(R u21 Z1140 21),Z2031,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z443 65),Z4065,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1340 u122 122),(R u106 Z2362 106),Z3322⟩,⟨⟨Z709,Z4159,Z709,Z709⟩,Z1539,(R Z2641 u123 123),Z3617⟩,⟨Z932,Z1810,Z2840,Z3829⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3990,(R u4 Z155 4),(R u4 Z155 4)⟩,Z1196,(R u121 (R u106 Z2093 106) 121),(R Z3205 u122 122)⟩,⟨⟨(R u106 Z492 106),Z4087,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u91 Z1428 91),(R u79 Z2418 79),Z3424⟩,⟨(R (R u79 Z774 79) u95 95),(R (R Z1574 u15 15) u27 27),(R Z2696 u100 100),Z3663⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1895 101),(R (R Z2881 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨Z291,(R Z4012 u60 60),Z291,Z291⟩,Z1221,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R Z3263 u95 95) u123 123)⟩,⟨⟨(R u91 Z541 91),Z4126,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1478 85),Z2475,Z3458⟩,⟨Z819,(R Z1656 u95 95),Z2767,Z3742⟩,⟨(R u21 Z1057 21),(R u101 Z1938 101),Z2908,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3935,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R u108 Z3098 108)⟩,⟨⟨(R Z401 u68 68),Z4036,(R Z401 u68 68),(R Z401 u68 68)⟩,Z1293,Z2329,Z3310⟩,⟨⟨(R u79 Z645 79),Z4147,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1518,(R Z2593 u122 122),Z3564⟩,⟨Z903,(R Z1761 u100 100),Z2811,Z3791⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3955,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1158 85),Z2051,Z3178⟩,⟨⟨Z460,Z4071,Z460,Z460⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u106 Z2368 106),Z3327⟩,⟨⟨Z722,Z4163,Z722,Z722⟩,Z1543,(R Z2646 u123 123),Z3632⟩,⟨Z946,(R Z1815 u100 100),Z2850,Z3833⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),Z3998,(R u36 (R u4 Z159 4) 36),(R u36 (R u4 Z159 4) 36)⟩,Z1201,(R u121 Z2109 121),(R Z3210 u122 122)⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,Z1432,Z2425,Z3430⟩,⟨(R u79 Z805 79),(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3670⟩,⟨Z1024,(R u101 (R Z1904 u69 69) 101),Z2886,Z3883⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4016,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1225,(R Z2222 u123 123),Z3294⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z4130 u60 60),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,(R u85 Z1493 85),(R u57 Z2490 57),Z3505⟩,⟨Z830,(R u37 (R u1 Z1666 1) 37),Z2776,Z3758⟩,⟨(R u85 Z1062 85),Z1958,(R u57 Z2923 57),(R Z3915 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),(R u37 Z1974 37),(R u57 Z2928 57)⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,Z1230,(R u108 (R u106 Z2261 106) 108),Z3299⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4135,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,Z1504,(R (R Z2562 u52 52) u58 58),Z3515⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),Z2793,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3941,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),Z2019,(R u57 Z3112 57)⟩,⟨⟨Z406,Z4043,Z406,Z406⟩,Z1320,Z2344,Z3315⟩,⟨⟨(R Z669 u69 69),Z4152,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1529,(R (R Z2619 u52 52) u59 59),Z3602⟩,⟨Z923,(R u36 Z1774 36),Z2823,Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1180 u95 95),(R Z2059 u100 100),Z3187⟩,⟨⟨Z473,(R Z4076 u60 60),Z473,Z473⟩,(R u91 Z1421 91),(R u106 Z2374 106),Z3337⟩,⟨(R u79 Z755 79),Z1548,Z2680,Z3652⟩,⟨(R u91 Z970 91),(R u37 Z1879 37),Z2856,Z3868⟩⟩,⟨⟨⟨Z284,Z4003,Z284,Z284⟩,Z1214,(R u108 (R u106 Z2156 106) 108),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u106 Z505 106),(R Z4098 u60 60),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1439,Z2435,Z3437⟩,⟨(R u79 Z811 79),Z1646,(R u101 (R u85 Z2742 85) 101),Z3718⟩,⟨(R Z1036 u68 68),(R u37 Z1911 37),Z2893,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z346 79),Z4028,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1245 57),Z2276,Z3303⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4139,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1511,Z2580,Z3522⟩,⟨Z883,(R u36 Z1724 36),Z2797,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3946,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u36 Z2028 36),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z421 1),(R Z4047 u60 60),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1337 u122 122),(R Z2354 u42 42),Z3319⟩,⟨⟨Z703,(R Z4156 u60 60),Z703,Z703⟩,Z1536,Z2632,Z3614⟩,⟨Z929,Z1791,Z2837,Z3826⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3984,(R u4 Z149 4),(R u4 Z149 4)⟩,Z1191,Z2064,Z3198⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,(R u91 Z1425 91),(R u79 Z2412 79),Z3385⟩,⟨(R u79 Z763 79),Z1552,Z2688,Z3658⟩,⟨(R u91 Z982 91),(R u101 Z1891 101),Z2863,Z3876⟩⟩,⟨⟨⟨Z288,Z4009,Z288,Z288⟩,Z1218,(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R Z3259 u95 95) u123 123)⟩,⟨⟨Z521,Z4102,Z521,Z521⟩,(R u21 Z1449 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3452⟩,⟨Z815,(R Z1653 u95 95),Z2764,Z3724⟩,⟨(R Z1040 u68 68),(R u101 Z1934 101),Z2901,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3932,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z389,Z4032,Z389,Z389⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2317 101),Z3307⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,Z1515,(R Z2589 u122 122),Z3547⟩,⟨Z899,(R u106 Z1756 106),Z2803,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3952,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u21 Z1142 21),Z2045,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z447 65),Z4066,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1369 91),Z2365,Z3323⟩,⟨⟨Z719,Z4160,Z719,Z719⟩,Z1540,(R Z2642 u123 123),Z3618⟩,⟨Z934,Z1811,Z2841,Z3830⟩⟩,⟨⟨⟨(R u36 (R u4 Z156 4) 36),Z3991,(R u36 (R u4 Z156 4) 36),(R u36 (R u4 Z156 4) 36)⟩,Z1197,(R u121 (R u106 Z2096 106) 121),(R Z3206 u122 122)⟩,⟨⟨(R u106 Z495 106),Z4088,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u91 Z1429 91),Z2420,Z3425⟩,⟨(R (R u79 Z775 79) u95 95),(R (R Z1579 u15 15) u27 27),(R Z2698 u100 100),Z3665⟩,⟨Z1016,(R u101 Z1896 101),(R Z2883 u64 64),Z3880⟩⟩,⟨⟨⟨Z292,Z4013,Z292,Z292⟩,Z1222,(R u108 Z2201 108),Z3291⟩,⟨⟨(R u79 Z543 79),Z4127,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u85 Z1481 85),(R u108 Z2478 108),Z3495⟩,⟨Z820,(R Z1657 u95 95),Z2768,Z3746⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z2909,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3936,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u85 Z1107 85),Z2009,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z402 u68 68),Z4037,(R Z402 u68 68),(R Z402 u68 68)⟩,(R (R Z1310 u28 28) u58 58),Z2332,Z3311⟩,⟨⟨(R u79 Z647 79),Z4148,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1519,Z2594,Z3566⟩,⟨Z906,Z1765,Z2812,Z3792⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),Z2052,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z462,Z4072,Z462,Z462⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2370,Z3328⟩,⟨⟨Z723,Z4164,Z723,Z723⟩,Z1544,Z2674,Z3635⟩,⟨(R Z957 u27 27),(R u36 Z1819 36),Z2851,Z3835⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z3999,(R u36 (R u4 Z160 4) 36),(R u36 (R u4 Z160 4) 36)⟩,Z1202,(R u108 (R u106 Z2144 106) 108),Z3211⟩,⟨⟨(R u106 Z500 106),Z4093,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1433,(R u79 Z2426 79),Z3432⟩,⟨(R u79 Z806 79),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3677⟩,⟨Z1026,Z1905,Z2887,Z3884⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1226,(R u108 (R u106 Z2250 106) 108),Z3295⟩,⟨⟨(R u79 Z551 79),Z4131,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1496 u95 95),(R u121 Z2516 121),Z3506⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2777,Z3759⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),(R u57 Z2924 57),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1983 u47 47),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z334 79),Z4025,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1231,(R u108 (R u106 Z2262 106) 108),Z3300⟩,⟨⟨(R u91 Z558 91),Z4136,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1506,(R (R Z2563 u52 52) u58 58),Z3517⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),Z2794,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3942,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),(R u36 Z2022 36),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z408 1),Z4044,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1325,Z2345,Z3316⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,Z1530,Z2626,Z3608⟩,⟨Z924,(R u36 Z1775 36),Z2824,Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3981,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R Z2060 u100 100),Z3188⟩,⟨⟨Z476,Z4077,Z476,Z476⟩,(R u91 Z1422 91),Z2375,Z3339⟩,⟨(R u79 Z757 79),Z1549,Z2682,Z3653⟩,⟨(R u91 Z971 91),(R u37 (R Z1888 u5 5) 37),Z2858,Z3873⟩⟩,⟨⟨⟨Z285,Z4004,Z285,Z285⟩,Z1215,(R u108 (R u106 Z2158 106) 108),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z506,Z4099,Z506,Z506⟩,Z1440,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3439⟩,⟨(R u79 Z812 79),Z1647,(R u101 (R u85 Z2745 85) 101),Z3719⟩,⟨Z1037,(R u37 Z1913 37),Z2894,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R u101 Z1988 101),(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4029,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1256 u27 27),(R u37 Z2281 37),Z3304⟩,⟨⟨(R u108 Z607 108),Z4140,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1512,Z2583,Z3524⟩,⟨Z894,(R u36 Z1728 36),Z2798,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u36 Z2029 36),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1338 u122 122),(R u106 Z2356 106),Z3320⟩,⟨⟨Z706,(R Z4157 u60 60),Z706,Z706⟩,Z1537,Z2636,Z3615⟩,⟨Z930,Z1808,Z2838,Z3827⟩⟩,⟨⟨⟨(R u36 (R u4 Z150 4) 36),Z3987,(R u36 (R u4 Z150 4) 36),(R u36 (R u4 Z150 4) 36)⟩,Z1193,(R u57 Z2076 57),Z3199⟩,⟨⟨(R u106 Z489 106),Z4085,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u91 Z1426 91),Z2416,Z3412⟩,⟨(R (R u79 Z771 79) u95 95),Z1557,Z2691,Z3660⟩,⟨Z985,(R u101 Z1892 101),Z2875,Z3877⟩⟩,⟨⟨⟨Z289,Z4010,Z289,Z289⟩,Z1219,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3260 u95 95) u123 123)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4124,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,(R u21 Z1458 21),(R u108 Z2467 108),Z3454⟩,⟨Z817,(R Z1654 u95 95),Z2765,Z3733⟩,⟨(R Z1041 u68 68),(R u101 Z1935 101),Z2906,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3933,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1104 85),(R u101 Z1998 101),(R u108 Z3095 108)⟩,⟨⟨Z393,Z4033,Z393,Z393⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2322 101),Z3308⟩,⟨⟨Z625,(R Z4145 u60 60),Z625,Z625⟩,Z1516,(R Z2591 u122 122),Z3560⟩,⟨Z900,Z1757,Z2804,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3953,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u21 Z1144 21),Z2046,Z3155⟩,⟨⟨Z455,Z4069,Z455,Z455⟩,(R u91 Z1375 91),(R u106 Z2366 106),Z3325⟩,⟨⟨Z720,Z4161,Z720,Z720⟩,Z1541,(R Z2644 u123 123),Z3619⟩,⟨Z936,(R Z1813 u100 100),Z2842,Z3831⟩⟩,⟨⟨⟨(R u36 (R u4 Z157 4) 36),Z3992,(R u36 (R u4 Z157 4) 36),(R u36 (R u4 Z157 4) 36)⟩,Z1199,(R u121 (R u106 Z2100 106) 121),(R Z3207 u122 122)⟩,⟨⟨Z496,Z4089,Z496,Z496⟩,(R u91 Z1430 91),(R u79 Z2421 79),Z3427⟩,⟨(R (R u79 Z776 79) u95 95),Z1606,(R Z2699 u100 100),Z3666⟩,⟨Z1017,(R u101 Z1898 101),(R (R Z2884 u52 52) u64 64),Z3881⟩⟩,⟨⟨⟨Z293,Z4014,Z293,Z293⟩,Z1223,(R u108 Z2203 108),Z3292⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z4128,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,(R u85 Z1482 85),Z2485,Z3500⟩,⟨Z823,Z1658,Z2770,Z3747⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),Z2910,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3937 u60 60),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u85 Z1108 85),Z2011,Z3105⟩,⟨⟨Z403,Z4040,Z403,Z403⟩,(R (R Z1311 u28 28) u58 58),Z2333,Z3312⟩,⟨⟨(R u79 Z648 79),Z4149,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1520,(R (R Z2615 u52 52) u59 59),Z3568⟩,⟨Z920,(R u36 Z1770 36),Z2813,Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2053,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z465,Z4073,Z465,Z465⟩,(R (R u91 Z1391 91) u123 123),Z2371,Z3331⟩,⟨⟨(R u79 Z751 79),(R Z4165 u60 60),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1545,Z2675,Z3639⟩,⟨(R Z962 u27 27),(R u36 (R u4 Z1825 4) 36),Z2852,Z3854⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z4000,(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,Z1203,(R u108 (R u106 Z2145 106) 108),Z3226⟩,⟨⟨(R u106 Z501 106),Z4095,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1435,(R u79 Z2427 79),Z3433⟩,⟨(R u79 Z807 79),(R (R Z1630 u16 16) u64 64),(R u37 (R u21 Z2719 21) 37),Z3680⟩,⟨Z1028,(R u37 Z1907 37),Z2888,Z3885⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u15 15),Z4019,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1227,(R u108 (R u106 Z2252 106) 108),Z3296⟩,⟨⟨(R u91 Z554 91),Z4132,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1500,Z2537,Z3508⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),Z2790,Z3760⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R u57 Z2925 57),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3923,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z335 79),Z4026,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1235,(R u108 (R u106 Z2265 106) 108),Z3301⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,Z1507,(R (R Z2565 u52 52) u58 58),Z3519⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),Z2795,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R u36 Z2023 36),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z414 1),Z4045,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1328,Z2349,Z3317⟩,⟨⟨(R Z692 u16 16),Z4154,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1532,Z2627,Z3610⟩,⟨Z925,Z1782,Z2829,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,(R Z2062 u100 100),Z3192⟩,⟨⟨(R Z481 u42 42),Z4078,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u91 Z1423 91),Z2379,Z3341⟩,⟨(R u79 Z759 79),Z1550,Z2684,Z3654⟩,⟨Z972,(R u101 Z1889 101),Z2859,Z3874⟩⟩,⟨⟨⟨Z286,Z4007,Z286,Z286⟩,Z1216,(R (R u106 Z2168 106) u122 122),Z3245⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,Z1446,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3443⟩,⟨(R u79 Z813 79),Z1650,(R u101 (R u85 Z2746 85) 101),Z3721⟩,⟨(R Z1038 u68 68),Z1931,Z2896,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨⟨(R u4 Z372 4),Z4030,(R u4 Z372 4),(R u4 Z372 4)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2299 u47 47),Z3305⟩,⟨⟨(R u108 Z610 108),Z4141,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1513,Z2586,Z3525⟩,⟨Z897,(R Z1737 u42 42),Z2799,Z3783⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3948,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u21 Z1133 21),(R u36 Z2030 36),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z437 65),Z4049,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1339 u122 122),(R u106 Z2361 106),Z3321⟩,⟨⟨Z708,Z4158,Z708,Z708⟩,Z1538,Z2639,Z3616⟩,⟨Z931,Z1809,Z2839,Z3828⟩⟩,⟨⟨⟨(R u36 (R u4 Z151 4) 36),Z3988,(R u36 (R u4 Z151 4) 36),(R u36 (R u4 Z151 4) 36)⟩,Z1195,(R u57 Z2080 57),Z3200⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,(R u91 Z1427 91),(R u79 Z2417 79),Z3417⟩,⟨(R (R u79 Z773 79) u95 95),Z1562,(R Z2694 u100 100),Z3661⟩,⟨Z989,(R u101 Z1894 101),(R (R Z2880 u52 52) u64 64),Z3878⟩⟩,⟨⟨⟨Z290,(R Z4011 u60 60),Z290,Z290⟩,Z1220,(R (R Z2194 u44 44) u59 59),(R (R Z3262 u95 95) u123 123)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4125,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R u21 Z1461 21),(R u108 Z2468 108),Z3456⟩,⟨Z818,(R Z1655 u95 95),Z2766,Z3739⟩,⟨(R u21 Z1046 21),(R u101 Z1937 101),Z2907,Z3908⟩⟩⟩,⟨⟨⟨⟨Z35,Z3934,Z35,Z35⟩,(R u85 Z1105 85),(R u101 Z1999 101),(R u108 Z3097 108)⟩,⟨⟨(R Z400 u68 68),Z4035,(R Z400 u68 68),(R Z400 u68 68)⟩,Z1288,Z2325,Z3309⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4146,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1517,(R Z2592 u122 122),Z3563⟩,⟨Z901,(R u106 Z1758 106),Z2806,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3954,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u85 Z1156 85),Z2047,Z3158⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,(R u91 Z1381 91),(R u106 Z2367 106),Z3326⟩,⟨⟨Z721,(R Z4162 u60 60),Z721,Z721⟩,Z1542,(R Z2645 u123 123),Z3620⟩,⟨Z943,(R Z1814 u100 100),Z2849,Z3832⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3997,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1200,(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨⟨(R u106 Z498 106),Z4090,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1431,(R u79 Z2424 79),Z3428⟩,⟨(R u79 Z804 79),Z1608,Z2700,Z3668⟩,⟨Z1022,(R u101 Z1901 101),(R (R Z2885 u52 52) u64 64),Z3882⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4015,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1224,(R u108 Z2205 108),Z3293⟩,⟨⟨(R u91 Z546 91),Z4129,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u85 Z1490 85),Z2488,Z3501⟩,⟨Z829,Z1659,Z2771,Z3756⟩,⟨(R u85 Z1061 85),Z1957,Z2911,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3938,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1109 85),(R u36 Z2016 36),(R u57 Z3106 57)⟩,⟨⟨(R Z404 u68 68),Z4041,(R Z404 u68 68),(R Z404 u68 68)⟩,(R (R Z1312 u28 28) u58 58),Z2339,Z3313⟩,⟨⟨(R u79 Z657 79),Z4150,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1524,(R (R Z2616 u52 52) u59 59),Z3569⟩,⟨Z921,(R u36 Z1771 36),Z2814,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3958 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),Z2057,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z470,Z4074,Z470,Z470⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),(R u106 Z2372 106),Z3333⟩,⟨⟨(R u79 Z752 79),(R Z4166 u60 60),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1546,Z2677,Z3641⟩,⟨(R u91 Z967 91),(R u36 (R u4 Z1831 4) 36),Z2853,Z3861⟩⟩,⟨⟨⟨Z247,Z4001,Z247,Z247⟩,Z1205,(R u108 (R u106 Z2147 106) 108),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u106 Z503 106),Z4096,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1437,(R u79 Z2428 79),Z3434⟩,⟨(R u79 Z808 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3684⟩,⟨Z1030,(R u37 Z1908 37),Z2889,Z3886⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4020,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1228,(R u108 (R u106 Z2253 106) 108),Z3297⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4133,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,Z1501,Z2541,Z3509⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),Z2791,Z3761⟩,⟨(R u85 Z1068 85),(R u37 Z1970 37),(R u57 Z2926 57),Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
