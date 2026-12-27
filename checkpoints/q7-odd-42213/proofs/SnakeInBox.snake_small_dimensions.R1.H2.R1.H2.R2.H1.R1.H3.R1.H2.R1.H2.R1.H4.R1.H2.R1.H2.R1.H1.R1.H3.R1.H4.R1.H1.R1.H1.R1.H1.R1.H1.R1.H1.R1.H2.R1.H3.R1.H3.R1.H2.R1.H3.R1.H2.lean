import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2733367 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1925315) (lf 286725) (lf 286725)) (lf 4094009381) (lf 53331750363153) (lf 1007667)) (node (lf 110512261111941) (lf 103915996881045) (lf 136903762043093) (lf 69826438225983)) (node (lf 117657878806662) (lf 1614019) (lf 17114587343) (lf 3227973)) (node (lf 125905424130181) (lf 110514274869385) (lf 57731139051561) (lf 14362001443))) (node (node (node (lf 1409359877) (lf 125358553464916) (lf 1409359877) (lf 1409359877)) (lf 4228243471) (lf 1728595) (lf 1859795)) (node (lf 13892722831) (lf 136902151184565) (lf 14967087323) (lf 2072769)) (node (lf 6241394709) (lf 125907840344261) (lf 13060772241828668530722) (lf 3293521)) (node (lf 6912598055) (lf 876635) (lf 128108474212521) (lf 17046683683))) (node (node (node (lf 7231862348606289805445) (lf 15033262176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751783057) (lf 50583239802900) (lf 17114783959)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 6510321749) (lf 3178761)) (node (lf 270353) (lf 56630687948871) (lf 9003074085041039229092) (lf 3285391)) (node (lf 468396903785332744) (lf 7315497029) (lf 68726792429613) (lf 12886376500))) (node (node (node (lf 13356032135) (lf 16643981419) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 52232641372183) (lf 17114816731)) (node (lf 5704687637) (lf 8523341883) (lf 53332690001999) (lf 3244331)) (node (lf 1859747) (lf 8486430125394151096454) (lf 135805189808295) (lf 15771762704)) (node (lf 385059) (lf 7449862223) (lf 16040911023) (lf 14362869846)))) (node (node (node (node (lf 1161947396767268868) (lf 116561655005256) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 12685025453) (lf 14027448521) (lf 67076786634802)) (node (lf 900812293645844612) (lf 9002839869819446395028) (lf 136904298930389) (lf 69826371108926)) (node (lf 2147663892) (lf 1613893) (lf 53332689952801) (lf 3211591)) (node (lf 6641602578041397330052) (lf 119311039013001) (lf 128108608659657) (lf 15301640227))) (node (node (node (lf 4630683653) (lf 138552693194836) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 6107619411) (lf 16712114405)) (node (lf 44533509529617) (lf 136352328261800) (lf 16846151899) (lf 16711950529)) (node (lf 414348759649124364) (lf 125908377247941) (lf 59930162520133) (lf 3211615)) (node (lf 127005338443943) (lf 1925325) (lf 9150634525732254580904) (lf 13087604776))) (node (node (node (lf 4764803079) (lf 139653010145376) (lf 4764803079) (lf 4764803079)) (lf 106114751766673) (lf 121510599237829) (lf 16711884985)) (node (lf 12013723795) (lf 8389107771) (lf 68725718556749) (lf 3244301)) (node (lf 12953329809) (lf 12027736550504854511622) (lf 9003074085041038983332) (lf 3187075)) (node (lf 92919941079177) (lf 14832771277) (lf 15906676941) (lf 117659824472116))) (node (node (node (lf 4899020807) (lf 17046683755) (lf 4899020807) (lf 4899020807)) (lf 1482805) (lf 51682885550102) (lf 2072701)) (node (lf 98966046916740) (lf 12953575599) (lf 69825364418639) (lf 3178801)) (node (lf 29139809902597) (lf 40136939708425) (lf 9076843046387410583718) (lf 11274616867)) (node (lf 1433773) (lf 14966989007) (lf 9372022478413690945710) (lf 1572971)))) (node (node (node (node (lf 1597573) (lf 126457259802696) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 14027432137) (lf 2007251)) (node (lf 9887797121270329483268) (lf 4228276247) (lf 1117015867454554312) (lf 2089209)) (node (lf 1269787) (lf 55531042054213) (lf 53332622835744) (lf 3195211)) (node (lf 8412526040113556504708) (lf 8560262138234951729288) (lf 15638257833) (lf 876579))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 8781505959783715618958) (lf 14698586323) (lf 16980549845)) (node (lf 7674638256168252850316) (lf 8254890043) (lf 1810525) (lf 3187075)) (node (lf 10805797007) (lf 8412634141899923931268) (lf 486445941139456068) (lf 3178861)) (node (lf 1035923583015338118) (lf 1794243) (lf 876643) (lf 123156577386536))) (node (node (node (lf 9597689991) (lf 136354743648356) (lf 9597689991) (lf 9597689991)) (lf 11879653521) (lf 9003002018649834406084) (lf 8389615707)) (node (lf 172051) (lf 8389107757) (lf 139103053766869) (lf 3178789)) (node (lf 1335331) (lf 127008023060679) (lf 61029808136231) (lf 10939924496)) (node (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 1957999) (lf 12080472116))) (node (node (node (lf 4899086345) (lf 139654889193596) (lf 4899086345) (lf 4899086345)) (lf 29140413874196) (lf 9076798002144061571270) (lf 68727664902204)) (node (lf 5838659603) (lf 17114325167) (lf 123710025195735) (lf 3326257)) (node (lf 55528894275589) (lf 57729259970569) (lf 66527500755045) (lf 1572899)) (node (lf 1925295) (lf 13893165199) (lf 1941713) (lf 17047224446)))) (node (node (node (node (lf 1335443) (lf 138551887888456) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 15101206729) (lf 2023635)) (node (lf 1216014781417381894) (lf 4161159190) (lf 6376087635) (lf 17114603713)) (node (lf 14698111123) (lf 11953868503918762827780) (lf 15101304993) (lf 3342667)) (node (lf 2751782919) (lf 745549) (lf 16712016101) (lf 16643981347))) (node (node (node (lf 13221601413) (lf 138552827412566) (lf 13221601413) (lf 13221601413)) (lf 1369121227842879504) (lf 14698569875) (lf 16443416757)) (node (lf 1543675923) (lf 16845873339) (lf 68725718605909) (lf 3260675)) (node (lf 999887088542466190) (lf 56630151028807) (lf 125909316706469) (lf 3342701)) (node (lf 26940786663433) (lf 5436448837) (lf 1925347) (lf 15771959336))) (node (node (node (lf 11208351879) (lf 15772467302) (lf 11208351879) (lf 11208351879)) (lf 3959857203) (lf 9003002017000365523092) (lf 114248139091603012690067514)) (node (lf 434197) (lf 139101174472885) (lf 1135030266232520908) (lf 3227943)) (node (lf 811043) (lf 118211393151111) (lf 495453140528185382) (lf 116557896908816)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 13503516619794991923246) (lf 139650057355316))) (node (node (lf 110510650499207) (lf 103915996995749) (lf 9076798002144061472918) (lf 16980598973)) (node (lf 5838659603) (lf 12953559201) (lf 14967070935) (lf 3309887)) (node (lf 99517413531813) (lf 468418346611163144) (lf 66527500754985) (lf 13422362659)) (node (lf 3288703013) (lf 53331750412361) (lf 1908913) (lf 15033983072))))) (node (node (node (node (node (lf 155655) (lf 16644595832) (lf 155655) (lf 155655)) (lf 7315234853) (lf 12396576851988690042896) (lf 811091)) (node (lf 110512261177481) (lf 6936804533563976614036) (lf 123709622509769) (lf 69827176546398)) (node (lf 2214780949) (lf 1630403) (lf 1843297) (lf 3293509)) (node (lf 99517413499013) (lf 114912455614601) (lf 66527500509225) (lf 14362632278))) (node (node (node (lf 2483101701) (lf 14227955796) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 5839167571) (lf 1859763)) (node (lf 11745222791) (lf 136901614280873) (lf 14832853203) (lf 16980385985)) (node (lf 6241624097) (lf 125908377215173) (lf 15504023779) (lf 3342673)) (node (lf 6912532487) (lf 1486246157188972620) (lf 16712016073) (lf 17046986878))) (node (node (node (lf 1105927) (lf 15772418144) (lf 1105927) (lf 1105927)) (lf 11879702673) (lf 46734747664404) (lf 16577781975)) (node (lf 10403094675) (lf 1548349) (lf 68725987057741) (lf 3211529)) (node (lf 794657) (lf 56630687883271) (lf 8707908163813707907236) (lf 3309935)) (node (lf 468400752277372936) (lf 7315628109) (lf 13429720636300764741676) (lf 13087703092))) (node (node (node (lf 7305658333200028598407) (lf 16644923512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148170899) (lf 51682885648454) (lf 17114816699)) (node (lf 3556941829) (lf 8523341871) (lf 69825498701911) (lf 3260715)) (node (lf 1351717) (lf 8486466157489704943750) (lf 9076870068535266394310) (lf 136349106503696)) (node (lf 483375) (lf 7449731087) (lf 17114718415) (lf 15033958496)))) (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 123709085573265) (lf 2023669)) (node (lf 1155085) (lf 9002857884217955877012) (lf 136903762026697) (lf 9408965512754617893054)) (node (lf 1476558856) (lf 46734412161093) (lf 53332555735073) (lf 3227975)) (node (lf 8412526040113757855906) (lf 8560262142083443769540) (lf 128108608659625) (lf 15302156388))) (node (node (node (lf 4630814725) (lf 139652204838996) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 5839151123) (lf 16712114389)) (node (lf 2951623176328392572936) (lf 1531963) (lf 14967070875) (lf 1843393)) (node (lf 414364153214615564) (lf 117111747289221) (lf 59930162520101) (lf 3244383)) (node (lf 127004935774343) (lf 1695939) (lf 1925227) (lf 109962437656616))) (node (node (node (lf 2617434119) (lf 126459138850916) (lf 2617434119) (lf 2617434119)) (lf 11879686289) (lf 121510599237781) (lf 9187586568371679461560)) (node (lf 14161240211) (lf 4094074925) (lf 8389369941) (lf 3211535)) (node (lf 15100813457) (lf 118211393167559) (lf 1892455) (lf 3195259)) (node (lf 128104447385737) (lf 14832738501) (lf 15906676909) (lf 123157382692916))) (node (node (node (lf 2751537157) (lf 17047576702) (lf 2751537157) (lf 2751537157)) (lf 33538661720085) (lf 135804653084887) (lf 68727732019293)) (node (lf 116558232961156) (lf 140200686117039) (lf 12913153249393756520526) (lf 3211569)) (node (lf 55528894308389) (lf 44535120453641) (lf 9076870068535266164902) (lf 11275624488)) (node (lf 1925293) (lf 14027448463) (lf 1958125) (lf 1925312)))) (node (node (node (node (lf 1204359) (lf 13422649416) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 114912724066449) (lf 2007219)) (node (lf 95117487743109) (lf 3422871575) (lf 1794139) (lf 17114800321)) (node (lf 6107389979) (lf 55530236715013) (lf 53332488618016) (lf 3244363)) (node (lf 1368103) (lf 8560262142083443769480) (lf 136904835915977) (lf 1925155))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 14295916691) (lf 16980549813)) (node (lf 7674638256168252850312) (lf 4228341787) (lf 53332555817045) (lf 3195139)) (node (lf 14966595727) (lf 8412670172895966150788) (lf 486445941139456036) (lf 3195245)) (node (lf 1384489) (lf 1925339) (lf 1007723) (lf 125355600674856))) (node (node (node (lf 10134560903) (lf 138553766936676) (lf 10134560903) (lf 10134560903)) (lf 12953460881) (lf 8117540287063797563540) (lf 8389615675)) (node (lf 3556941843) (lf 106115557187765) (lf 123709890928845) (lf 3227941)) (node (lf 303139) (lf 118210990497927) (lf 495453140528414790) (lf 98965710602256)) (node (lf 8560081976655523119240) (lf 1695823) (lf 69826438291535) (lf 15772057652))) (node (node (lf 4899282953) (lf 32988905898004) (lf 8191327264458147414166) (lf 68727664771132)) (node (lf 188423) (lf 1144019871287689390) (lf 15101321435) (lf 3211583)) (node (lf 88253503491431971867082756) (lf 468418346611163204) (lf 57731273498697) (lf 1573027)) (node (lf 1925307) (lf 16040845519) (lf 1941681) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 139651399532616) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 123709085524113) (lf 2023603)) (node (lf 1216014783430647814) (lf 3355754518) (lf 8255168603) (lf 2072825)) (node (lf 119859250946194) (lf 11953940561512800755716) (lf 8302034753247350751392) (lf 3178833)) (node (lf 6912548903) (lf 876621) (lf 15638241481) (lf 16644333688))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 1369121227708629008) (lf 1744981) (lf 16712130791)) (node (lf 5570207763) (lf 12819325083) (lf 8389369947) (lf 3293443)) (node (lf 999903581619568790) (lf 56630687899719) (lf 128108474179749) (lf 3211631)) (node (lf 26940786647049) (lf 6241787981) (lf 2056427) (lf 136350717116456))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 3557187603) (lf 9003002018649834291348) (lf 17114833147)) (node (lf 696341) (lf 139100905971885) (lf 1826911) (lf 3309863)) (node (lf 1351843) (lf 127007486173319) (lf 128108608413863) (lf 117657408552976)) (node (lf 385069) (lf 6375989319) (lf 13503584176538449985582) (lf 1597632))) (node (node (lf 110512261111943) (lf 99517816152213) (lf 9076798001593970114710) (lf 9335178535360133824700)) (node (lf 5838659591) (lf 12953526449) (lf 17114587355) (lf 3350935)) (node (lf 125905692598437) (lf 468418346611146760) (lf 57731273269289) (lf 13423108168)) (node (lf 4094042157) (lf 53331750412305) (lf 1071986469257216176) (lf 15302418532))))) (node (node (node (node (node (lf 286727) (lf 16913031292) (lf 286727) (lf 286727)) (lf 7315365933) (lf 12396644407632502292496) (lf 811059)) (node (lf 756683911430455428) (lf 9002857885867424759972) (lf 136903762043081) (lf 69827176546366)) (node (lf 1543675913) (lf 1728707) (lf 53332690051153) (lf 3342661)) (node (lf 125906229502117) (lf 119310502125705) (lf 15638257893) (lf 15033172003))) (node (node (node (lf 4630585349) (lf 15772319828) (lf 4630585349) (lf 4630585349)) (lf 4058562945784431820814) (lf 6107603027) (lf 1728691)) (node (lf 13892968591) (lf 136902151184553) (lf 16846135515) (lf 2040033)) (node (lf 6241296397) (lf 117111478853765) (lf 8634112179769926238370) (lf 3227987)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 16712016041) (lf 98967321215016))) (node (node (node (lf 1543577607) (lf 136354475212896) (lf 1543577607) (lf 1543577607)) (lf 106114751766697) (lf 50583239688212) (lf 2039929)) (node (lf 12013707411) (lf 4094124085) (lf 6510321741) (lf 3326217)) (node (lf 6509830161) (lf 12027664488512367419398) (lf 9003056068993060733092) (lf 3342703)) (node (lf 468400752277356552) (lf 3984911095072614285324) (lf 13429788191944845393964) (lf 109963242962996))) (node (node (node (lf 1122313) (lf 16912449643) (lf 1122313) (lf 1122313)) (lf 12550824083) (lf 51682885648406) (lf 16846119099)) (node (lf 117110136283283) (lf 1432213954964701230) (lf 69825498701903) (lf 3309867)) (node (lf 29140078370853) (lf 1646665) (lf 9076870068535266394278) (lf 138548129792016)) (node (lf 876591) (lf 4058707078566841466894) (lf 140203773452463) (lf 15302393956)))) (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 14027448465) (lf 2056437)) (node (lf 3020038157) (lf 9002857885867424645268) (lf 1117015867454570708) (lf 2089213)) (node (lf 2147663880) (lf 55530505183301) (lf 53332622934096) (lf 3342663)) (node (lf 8412490009117514285188) (lf 7969930299079227113608) (lf 16712016103) (lf 15435874339))) (node (node (node (lf 9463472261) (lf 123159664394326) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 12470404365078758055954) (lf 16712114357)) (node (lf 6493974569610265067656) (lf 4228358203) (lf 14698569883) (lf 1144052860462039232)) (node (lf 414364153214566412) (lf 125908377182341) (lf 55531981545509) (lf 3318163)) (node (lf 127005338427527) (lf 1794255) (lf 893035) (lf 116559507521576))) (node (node (node (lf 4764917767) (lf 15301697636) (lf 4764917767) (lf 4764917767)) (lf 106114751733905) (lf 119311307415701) (lf 2056315)) (node (lf 7748434236364146507923) (lf 68723570810925) (lf 8389369933) (lf 3244303)) (node (lf 15101075617) (lf 127007486189767) (lf 57731273252903) (lf 3219847)) (node (lf 128105521160329) (lf 15906480325) (lf 130307497500845) (lf 125356405981236))) (node (node (node (lf 4899020805) (lf 138555109113976) (lf 4899020805) (lf 4899020805)) (lf 32988906012708) (lf 119311441649815) (lf 68726792364093)) (node (lf 1237015) (lf 17114341567) (lf 12913288357932669026382) (lf 3244337)) (node (lf 55528088969221) (lf 57729259986953) (lf 9076870067985174806694) (lf 12080021539)) (node (lf 1433763) (lf 14966972615) (lf 1958097) (lf 16644571256)))) (node (node (node (node (lf 1335431) (lf 15772221512) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 15101206733) (lf 2056439)) (node (lf 112709673787525) (lf 4228177943) (lf 6376104027) (lf 2089185)) (node (lf 1270064576834265106) (lf 55531042086981) (lf 15101305049) (lf 3260747)) (node (lf 3154452519) (lf 8560262142083443753096) (lf 136904835915945) (lf 1335403))) (node (node (node (lf 10000375941) (lf 15772336214) (lf 10000375941) (lf 10000375941)) (lf 26941189333009) (lf 14698602707) (lf 16443547861)) (node (lf 7674638256168252833928) (lf 8254906427) (lf 68725987057755) (lf 3227907)) (node (lf 14966513807) (lf 1630279) (lf 468429893160960036) (lf 3244397)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 1941739) (lf 126455112319016))) (node (node (node (lf 11208302727) (lf 139653278580836) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 9003002018649834406036) (lf 8523833435)) (node (lf 5704425491) (lf 139100906021045) (lf 139103322218709) (lf 3309861)) (node (lf 319523) (lf 127007083520135) (lf 495453140528414758) (lf 12886081552)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 69826438291503) (lf 136351522422836))) (node (node (lf 79791760605864921497911300) (lf 103916265447603) (lf 9076798002144061571222) (lf 68726725247036)) (node (lf 5838659591) (lf 12953575609) (lf 123710025162959) (lf 3244351)) (node (lf 88255274378863047984037892) (lf 360328107062231048) (lf 57731273498665) (lf 1597475)) (node (lf 1053944579064430754) (lf 8781650092566125265038) (lf 15906513073) (lf 14228676692)))) (node (node (node (node (lf 873787397950718084) (lf 117661971955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 14027399313) (lf 2056419)) (node (lf 9731956871) (lf 4161060886) (lf 6376087579) (lf 16980582593)) (node (lf 4093911067) (lf 11953940565911115702276) (lf 1859683) (lf 3211601)) (node (lf 56627600613383) (lf 745551) (lf 15638241449) (lf 16912449571))) (node (node (node (lf 13221666949) (lf 125359358771296) (lf 13221666949) (lf 13221666949)) (lf 106114751783081) (lf 51132995510293) (lf 16712130775)) (node (lf 5570224147) (lf 12550824091) (lf 53332555767885) (lf 3326211)) (node (lf 999903581619536014) (lf 47833655336967) (lf 130307497435301) (lf 3244399)) (node (lf 57727112224777) (lf 7315529805) (lf 1941613) (lf 138549740404776))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 483379) (lf 1761367) (lf 16980599003)) (node (lf 3556941829) (lf 1135012671898730668) (lf 53332690034775) (lf 3162411)) (node (lf 1368227) (lf 127008023044231) (lf 127008828350631) (lf 123154966773776)) (node (lf 368675) (lf 7449731143) (lf 17114718439) (lf 13423345736))) (node (node (lf 92918464454789) (lf 103916265447589) (lf 123709622509781) (lf 2089087)) (node (lf 14429642899) (lf 12953526433) (lf 14967038159) (lf 3178821)) (node (lf 99517145063557) (lf 114912455614661) (lf 66527500738633) (lf 14227767331)) (node (lf 3288702989) (lf 53331750395977) (lf 1007715) (lf 15436636262))))) (node (node (node (node (node (lf 286739) (lf 17047249022) (lf 286739) (lf 286739)) (lf 11879686309) (lf 123709085573321) (lf 679987)) (node (lf 900799099506311300) (lf 9002857885867424759956) (lf 123709622493385) (lf 69827176415294)) (node (lf 2214764553) (lf 1859779) (lf 53332690051105) (lf 3162439)) (node (lf 125906229436549) (lf 114912455598217) (lf 136904835916005) (lf 15033720928))) (node (node (node (lf 2483200005) (lf 136353669906516) (lf 2483200005) (lf 2483200005)) (lf 11879702695) (lf 5704933395) (lf 9224480056518695862450)) (node (lf 1187857) (lf 136352328261812) (lf 14832853147) (lf 2040001)) (node (lf 270233571573268492) (lf 125907571875973) (lf 1876069) (lf 3277139)) (node (lf 96218610196615) (lf 1679555) (lf 15638012073) (lf 12886278184))) (node (node (node (lf 2617319431) (lf 138553498501216) (lf 2617319431) (lf 2617319431)) (lf 11879686313) (lf 121510599237843) (lf 16712016057)) (node (lf 10403111059) (lf 68723570860085) (lf 8389402717) (lf 3195149)) (node (lf 6509830161) (lf 12027736546106405347334) (lf 9003074083391570215076) (lf 3252619)) (node (lf 97318121824421) (lf 14027432133) (lf 16980484325) (lf 116560312827956))) (node (node (node (lf 2751537159) (lf 16913358972) (lf 2751537159) (lf 2751537159)) (lf 837768498751226002) (lf 47834259308566) (lf 9372081034554964132026)) (node (lf 117110136283269) (lf 12953575611) (lf 69825364451415) (lf 3326251)) (node (lf 55528357437477) (lf 44535120453701) (lf 8781695141208057757862) (lf 139647641436176)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 131407143362735) (lf 15436611686)))) (node (node (node (node (lf 1335429) (lf 125357748158536) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 123709085556937) (lf 2007267)) (node (lf 5167521805) (lf 4228276263) (lf 1117015867454570696) (lf 17114833089)) (node (lf 2147647496) (lf 42336097181701) (lf 53332622934048) (lf 3162443)) (node (lf 8412526037914533249156) (lf 8560226109437932765320) (lf 15638257865) (lf 15436374118))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 16040452239) (lf 14430150867) (lf 16980549861)) (node (lf 7674638247921714299016) (lf 4094124083) (lf 9224371956933029675162) (lf 3162371)) (node (lf 10805797015) (lf 7822338331541218279556) (lf 59930162274341) (lf 3195235)) (node (lf 783718705347707014) (lf 1925327) (lf 909419) (lf 117659019165736))) (node (node (node (lf 4765048839) (lf 15772450916) (lf 4765048839) (lf 4765048839)) (lf 12953460905) (lf 121510330671253) (lf 8523849851)) (node (lf 1220629) (lf 8389107765) (lf 123709890978005) (lf 3244315)) (node (lf 123708011454609) (lf 113812943986823) (lf 56631493189671) (lf 9663963152)) (node (lf 6789194545579406164104) (lf 13758931085) (lf 9298226494919463764140) (lf 126455917625396))) (node (node (node (lf 2751602697) (lf 139654620758136) (lf 2751602697) (lf 2751602697)) (lf 32988906012692) (lf 135804250415255) (lf 68727664902236)) (node (lf 188435) (lf 17114325179) (lf 12913288357382577635406) (lf 3309873)) (node (lf 55528894341157) (lf 44535120437257) (lf 1908841) (lf 12080930868)) (node (lf 1532079) (lf 16040714439) (lf 1941737) (lf 16913006716)))) (node (node (node (node (lf 1597575) (lf 136352864600136) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 14027432081) (lf 2023651)) (node (lf 112161729912964) (lf 4161159206) (lf 6241869907) (lf 2089153)) (node (lf 12550627475) (lf 55531042021381) (lf 15101305041) (lf 3293515)) (node (lf 56628003282983) (lf 647245) (lf 128108608430249) (lf 1925283))) (node (node (node (lf 11074117765) (lf 136353804124246) (lf 11074117765) (lf 11074117765)) (lf 26941055115281) (lf 14430134419) (lf 16443547829)) (node (lf 1204243) (lf 4501284810151336230938) (lf 6510321755) (lf 3252619)) (node (lf 855771900466610318) (lf 47834058006599) (lf 486445941139210276) (lf 3309933)) (node (lf 22542605918217) (lf 1679437) (lf 1958123) (lf 11275165736))) (node (node (node (lf 13355786375) (lf 15435915366) (lf 13355786375) (lf 13355786375)) (lf 434227) (lf 9002984002601856041108) (lf 8523833403)) (node (lf 172037) (lf 106115557138605) (lf 139103053717709) (lf 3211559)) (node (lf 417827) (lf 127008023109831) (lf 468430992672604198) (lf 13087408144)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 13503584176538450182222) (lf 138550545711156))) (node (node (lf 92918464454791) (lf 101716973740197) (lf 9076770979996205891734) (lf 16980599005)) (node (lf 712727) (lf 12953559217) (lf 15101321431) (lf 3277119)) (node (lf 88255274414894044026257412) (lf 468414498119122952) (lf 66527500755017) (lf 1597603)) (node (lf 1417261) (lf 1712209) (lf 1908945) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 15101206673) (lf 2056371)) (node (lf 11745239183) (lf 106115288703145) (lf 4501428942933745877018) (lf 2072801)) (node (lf 4093911061) (lf 117111747322053) (lf 6913040483) (lf 3244369)) (node (lf 3154436103) (lf 876623) (lf 136904835899561) (lf 16912769148))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (lf 11879702697) (lf 50583239802948) (lf 17114783975)) (node (lf 3025491222364862709779) (lf 16845856923) (lf 68725987057749) (lf 3350935)) (node (lf 1318945) (lf 56629748359175) (lf 9003074085041039229124) (lf 3260783)) (node (lf 468400752277372964) (lf 6241755205) (lf 68726792429645) (lf 139649252048936))) (node (node (node (lf 13355901063) (lf 139653412798566) (lf 13355901063) (lf 13355901063)) (lf 417811) (lf 52232641470535) (lf 16980598971)) (node (lf 5704425477) (lf 1564735) (lf 69825498701915) (lf 3195179)) (node (lf 1466531) (lf 7896134315035445444742) (lf 131407143297191) (lf 9664552976)) (node (lf 483373) (lf 5302181903) (lf 16040911055) (lf 14228652116))) (node (node (lf 110510650499205) (lf 101716973625493) (lf 119311441764553) (lf 69827243663423)) (node (lf 14429642887) (lf 7121298999747529801888) (lf 17114587351) (lf 3195205)) (node (lf 125906229469349) (lf 119310502125765) (lf 66527500738601) (lf 14228414548)) (node (lf 7315267629) (lf 53331750395921) (lf 1007699) (lf 1597547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x118a32cc5b30cb1 0x184c14648738676 0x193c34342838506 0x21de211846490eb) (w 0x21e633785ff087d 0xcca43dc5ff0d0d 0x9ba43ec6370c72 0x220612b887f81c2)) (q (w 0x220e2ab86050535 0x1522442c33b08d1 0xa5a2a1c5430c1e 0x5d40f382e3032a) (w 0x1ac435b86d10dc2 0x152600486af0d6a 0x221e30d86230ac9 0x432444c0f70211))) (q (q (w 0x180414c488b80e2 0x223e3038464911b 0x114e22d861108a5 0x11d222dc4230881) (w 0x190c1b048918c82 0x11e2449c47308ea 0xd2c239c4730c32 0xc9422b447989ea)) (q (w 0x9ba44bc0e7112b 0x171c3e6489981b2 0x5343f7489b8fae 0xba40fa489d908e) (w 0x147c2a942e785ce 0x22863a68710913f 0x11d2451c35108ed 0x17fc34148a589ee)))) (q (q (q (w 0x1142454c463114f 0x213c0fa48ab863e 0x22b60ad817902fe 0x18a457c35308e5) (w 0x15c441e40638356 0x22ce0bc81f49163 0x7d245ac61b050d 0x87414b4245848a)) (q (w 0xc7c229421d8442 0x22de12b82708443 0xe8c372872d0e2d 0x98c14348b983ce) (w 0x39400e48bb81ca 0xf7c1f188a8917b 0xf8e1a9801c87bf 0x1b9e0f386bf0dcd))) (q (q (w 0xe4a454c6050a69 0x7245fc391078e 0x11da401c79b1006 0xc0c1f148c186a6) (w 0x56c0ae81d487c7 0x231621184429187 0x4da463c6550d0d 0x181c22148c98186)) (q (w 0x1b9637281e69197 0x23362cb81ab03ad 0xed2467c3ef0bd1 0x75a468c4a10796) (w 0x99a469c5a7049e 0xa9415081af03de 0x95414d426782ba 0xf2c1da84a50c4e))))) (q (q (q (q (w 0x20540c9845508ae 0x199a46ac0ed0c56 0x6bc31381ef094a 0xa94349869d04ce) (w 0x7401e84510fba 0x57444988d50182 0x18ac325842f102a 0x131c167867284cf)) (q (w 0x193c27f881a8d27 0x39c45e48938d26 0x115c44987c5117b 0xed426b83cb1032) (w 0x2054217862b0942 0x1a6c40c48d582ba 0x7407287c51126 0x235422a8451007a))) (q (q (w 0x2024217862b04ce 0x57431d830306be 0x99e2ae855b00c2 0xa2a449c25704dd) (w 0xf2416e83950062 0x7418f845309ae 0x18942188433076a 0x235e252862691ab)) (q (w 0xc7c00e83b504c6 0x235422b8455064a 0x173c2fd48d5917a 0xfdc03283948b9f) (w 0x236e35387e091b3 0x17ea46ec4b10ce5 0x234422a48df8b7a 0x193c33948d188ae)))) (q (q (q (w 0x238e35387de91c3 0x19de313867708a9 0x189a472c3230a89 0x33c13948e78cca) (w 0xc7c208839491d3 0x7a40f788d491d7 0x180433948d5835e 0xa8415188d491db)) (q (w 0x18ac245864b02ba 0x23be271846291ab 0x23c61d188a10e75 0x1d1c35a48f38bb2) (w 0xb5416d81f491eb 0x2447a871285b7 0x22cc14448f58746 0x23de12b826c9167))) (q (q (w 0x14ca47cc7470e25 0xc4421f48fb8bfa 0x23fe13081f491fb 0x14d2480c257052d) (w 0xaec179490382d6 0x1af215dc13d0272 0x98c06642f38d7e 0x1afe06784448d7b)) (q (w 0x14c2482c5bd0cdd 0x2412483c43f0c06 0x197431349098c9e 0x243630082969217) (w 0x11a2487c5c90a7d 0x244e271891181ee 0x43248ac4f908e9 0x16040e0491781da)))))) (q (q (q (q (q (w 0x246e327866e9233 0x22482c9050a81 0x14fa35ac6b70d6a 0xc4422246b78c52) (w 0x247e0ae81ae923b 0x24763f2891d0fb9 0xdda490c3090889 0x432491c0730b02)) (q (w 0xf1c197492580de 0x249e2a085fb007e 0x19ba494c43511cd 0x249c35b492b8782) (w 0x71c0d749278c52 0x16f42a08927044e 0x1840ae83030cde 0x193c2ae855f0ab6))) (q (q (w 0x18a425f843b06a2 0x24b6131801c924f 0x1f02497c1a903e9 0x38445b49318d4e) (w 0x2476353891c9267 0x1a9c49ac6910fe1 0x24e635387f0926f 0x24ee0b183090a89)) (q (w 0x24f633182650c4d 0x79a493c927126d 0x181414b46e18dc2 0x250616f868a927f) (w 0x250e22085ff0cdd 0x14c24a2c6010cdd 0x1cc1bb49478bfa 0x12fc1a8891c9293)))) (q (q (q (w 0x1c4e38983a2923b 0x24724a5c2d303e9 0x24b248ec0db124e 0xa36146828702fa) (w 0x16ec30f82b91165 0x22ce2ff86728573 0x171c2a04927887e 0x25360188088925b)) (q (w 0x9c2105c20b050d 0x954145494f81c2 0x254e06d844492a3 0x224aac06d021d) (w 0x1fba357c6b10d5e 0x247434d86b18d4e 0x255e2608440923b 0x116a4acc0f708cd))) (q (q (w 0x20e44adc0db0982 0x1304287495d923a 0x25860a1850e92bf 0x108c25f80db0881) (w 0x259627d868a92c7 0x236a4b3c4db0a1d 0x236e48e895d12c6 0xbfa48ec0f30219)) (q (w 0x33c084495d8292 0x236e34d88da92c7 0xa6a4b4c42308cd 0x5ac48c496b84ae) (w 0x25b6032810c9233 0x18ec181834d11a9 0x23562ae855b00c2 0x98c22c80330039))))) (q (q (q (q (w 0x82414481d90c4a 0x82645e828d02f2 0x189c0be84330039 0x82447f88bd0512) (w 0xe941d683af09b2 0xae4240848b06be 0x6a4151828d0c96 0x18b42ae855b0c76)) (q (w 0xc0c0ae8061117a 0xa36030891e8413 0xae623386070535 0x1ebc47fc0f7066a) (w 0x64c31d864b0902 0x140c104862d0ab6 0xa843d3496f8d36 0x140c34d820912de))) (q (q (w 0x25c6348866692df 0xc0c1af83ad0d36 0xcb42a2497380c2 0x25de00e85cf12eb) (w 0x9f44b986270866 0x157c2ad863b04ea 0x1a6c0ae862d0aba 0xe9411381ef03d2)) (q (w 0x2354181835f07ce 0x25da13ac06103e2 0x22f4144827d84c6 0xc0c1af83e7074a) (w 0x61c2e749738c5a 0x10cc4bbc01d0b9f 0xd7c1f383a50c4e 0x25cc13c862d0606)))) (q (q (q (w 0x7c411388d504ea 0x157c2ae869b03d2 0x18ec0ae80610ab6 0xeb40f7869b12e2) (w 0x7c446a830306be 0xa8416e427580c2 0x18ec13a84810c96 0x7a4316869b0ab6)) (q (w 0x50c086427583de 0x1cc4b9c0ed12e3 0x10bc468826708ea 0x236c31d83570902) (w 0x57403088bd0c5a 0x7c446a896f0606 0xa0c131897684cf 0x9f2468c62d050e))) (q (q (w 0x14f42fd427d84ee 0x740c6843308ae 0x192413e828b0b9e 0x15742af855b11a2) (w 0x8240ae88bd0c5a 0x89c0f485030d36 0xd7c1f383a504ea 0x7c446a830304ce)) (q (w 0x1cc086426780c2 0x82413381ae84eb 0x1a6c030815d0a06 0x826271850e835f) (w 0x6be46d81af11c5 0xae2133c0dd021d 0x193c349427d81ee 0x157620085108ab7))))))) (q (q (q (q (q (q (w 0x1a44353855b0fe1 0x43a2e7c69b0d62 0x33c22c464980e6 0x22f603989188d27) (w 0x23463d784e30f7d 0x24c246ac42911dd 0x1a2a0d7c1af0b9e 0xb3c43f45cf85de)) (q (w 0x236e25f867290ff 0x189a471c42f08e9 0x1ca215ec2bf057a 0x13bc15fc3a31142) (w 0x173e33185ce9143 0x19d216bc2d71295 0x10bc22b494b8b7a 0x25de265867292df))) (q (q (w 0x192a22dc4cb08b5 0x192a315c62b0902 0x180c2a945a38b46 0x36c22d497988ce) (w 0x25ee04f80b288b7 0x15a24bec4cb0881 0x25fe31d85870a46 0x11c24c0c5e503e9)) (q (w 0x13c4238498389ea 0x219c16b4985886a 0x1d3437f498785b2 0x25da4c4c71d0dff) (w 0x175445c49778c9e 0x180c2ab498b8ba6 0x263e20c8394931b 0x161c4c8c6290c95)))) (q (q (q (w 0x263423349938c76 0x53c12480b2932b 0x238e23e88e2829f 0x265e01780310505) (w 0x15124ccc33b08cd 0xbdc4bd499b8066 0x183c311828492f7 0x183c3118288933b)) (q (w 0xbce1798008933f 0x15a24d0c63f0ac9 0x268e29185850c86 0x2ca4d2c09f0279) (w 0x7bc16e49a7813a 0x18dc0c382889353 0x26b628f85549357 0x1fba105c20b0511))) (q (q (w 0x147c2ab49af8d3e 0x6324d9c33b1363 0x26d614484570646 0x26de20c858f0725) (w 0x158a4dcc4d508a9 0x193c34249bb8a46 0x26fe1aa89b6937b 0xc6c1d188f90e01)) (q (w 0xdc106818c8637 0x16ec333403782b6 0x17a62db85e88ccf 0xd821b1c30306c5) (w 0xc1c29243618606 0xd7e181835e8a4b 0x21f2199c3010665 0xc04197487d8602))))) (q (q (q (q (w 0xcc61808330865f 0x6c223cc48308f1 0x56c0c641b182ba 0x6260ad8188831b) (w 0x6420c7c15b031d 0x56c0c5419182b6 0x233e2db88ce8317 0x1712315c63d0c55)) (q (w 0x16b42e145c58b5a 0x6960aa81a48b87 0x176a0b9c15302e5 0x16bc2eb45db8b5e) (w 0x17662d785d88baf 0x5d2290c5b10a41 0x54c0bb417582a6 0x233603d88cc82ef))) (q (q (w 0x25d2472c63511c9 0x15cc4d948f98c6a 0xf7e27483de92eb 0x262a33bc6310ced) (w 0x54c2a4498b8b5e 0x1aee35d80088a93 0x22359c6b30011 0x1b740f340098d72)) (q (w 0x1b7636f81e68d73 0xe8a0f3c6e303cd 0x1c441d146df8e1e 0x1c3e38a83a28dc7) (w 0xe8a388c7170745 0x1c9421643a38e32 0x10b6393842c8e2b 0x1962290c72f0a41)))) (q (q (q (w 0x1d2438346598e96 0x1ae63a486b88e0f 0x1b1a36fc7490dbd 0x1d3439946c78e9a) (w 0x1ace3a686b28e2f 0x1b8a36ec74d0db9 0x1d3429046e38e9a 0x19663a686588a43)) (q (w 0x1b62369c7470da5 0x1d1c38046d98e8e 0x1c2e3a3870a8e03 0x1cfa38ac7470e29) (w 0x1d0400447198e82 0x79e3a081e68013 0x1c0a387c7410e1d 0x1cb439047038e5a))) (q (q (w 0x1aee39686ba8e43 0x1b12388c72d0e21 0x1bec37846c58df6 0x1bee400801c8de3) (w 0x721d5c3ab0039 0xc0400e4305860a 0x1c963ba801c8603 0x72393c7ff0039)) (q (w 0xc1c00e43038606 0xe9e1d3801c860f 0x721d8c3b10039 0x1fec00e472d8f52) (w 0x1cce3f9801c8e5f 0x7239fc7f50039 0x201400e47418fb6 0x1d26403801c8e8f)))))) (q (q (q (q (q (w 0x723a5c7f70039 0x1fe400e474d8ffa 0x1ea63e1801c8eeb 0xed200ec7570039) (w 0x1ddc1da401b8036 0x4600883b48eaf 0x1d5a00bc0170769 0x1e5c37d43b58f2e)) (q (w 0x14960b085248df7 0x1c9a392c1510e49 0x58418347278f2a 0x14860ac8520860f) (w 0x1cba396c76b0e59 0x1dec399472f8f16 0x1cfe3bf873e8e67 0x1d1a3a0c7730e81))) (q (q (w 0x1e8c3a447478f3e 0x1d2e3c1874a8e93 0x1dd23a6c78f0e99 0x1dbc3d447578f0e) (w 0x763a8801c8eeb 0x9b23a8c16b0a6d 0x203a3bbc16b1152 0xe523bfc5830afe)) (q (w 0x1e1e20c859b0646 0xa2410580310319 0x5c00d88028f2b 0xe523cbc8630022) (w 0x1ea62cd8419064e 0x198c10582dd050d 0x98c14442dd8c3e 0xf0445c47c382fe)))) (q (q (q (w 0x14cc29a85ad03fe 0x10ac19e86b48fb7 0xa223f9c46508d2 0x15f442a47f582fa) (w 0x183416e47f79036 0x1f142be87cc85bb 0x214c2be88188ff3 0x1ff62e886848ff7)) (q (w 0xc623ffc03b0509 0x17f433748018dfa 0x109447a48058a66 0x13044a94807884e) (w 0x26ce06d810e9153 0xa0c4e0c1630a69 0x111421f80cf0c06 0x271603388069387))) (q (q (w 0x9ba4e3c4db08f5 0x9040fa48cb9196 0x3bc35a42498492 0x272e16f82fe9393) (w 0xb840df81670dc9 0x231a4e6c2e3052a 0x35c08748c789be 0x27460cd89ac939f)) (q (w 0x274e08682950385 0x6fa4eac0ef11e9 0x3324ebc15502a6 0x27324ecc43701fa) (w 0x1ac03380ef0d76 0x27124e6c9d30212 0x36c087844100d6 0x3cc17949c58982))))) (q (q (q (q (w 0x43406f80d513b7 0x35408449dd821e 0x19c17949df81de 0x27764ef89dd00d6) (w 0x3bc4f0c25f0531 0x27960ca86e093c7 0x12cc4f3c4df0a1d 0x27ae303829893d3)) (q (w 0x25a4f3c4b713cd 0xc6429b49ed879e 0x14cc0b6831893df 0x34409449f18a62) (w 0x27d601f833093e7 0x27de07780d10211 0x147c4fcc19b0aad 0x27f626b88aa93f7))) (q (q (w 0x1e5a4ffc0e708a9 0x1aea500c4fd09f2 0x6c3a04a0381a2 0x11d2502c011002e) (w 0xc441bd4a0781da 0x66414d4a0980e6 0x4400b87489417 0x1e44d34a0d90d6)) (q (w 0x5642998788941f 0x3cc4e44a1182a6 0x284e13186269393 0x276a457c0ff115d) (w 0x43c4fb810d01ae 0x285625f851293b7 0xab417281e70ded 0x1bde2d9866e83cf)))) (q (q (q (w 0x228250bc47f08a9 0x286647086730ca2 0x228437282ad0d09 0x3fc4604a1b8e22) (w 0x287612e86089183 0x287e16486530ce5 0x225a510c6410d15 0x3fc40148978c72)) (q (w 0x8643424a2381fa 0x12c3574a25842e 0x14bc08681c102aa 0x10fc03780df01aa) (w 0x1c8421284030882 0x171439887370dbe 0x144c28783bd07ae 0x7fc0a18a278b5a))) (q (q (w 0x33c0874a2986ca 0x28b64ee87229457 0x19c086804b0381 0x28c603789b2945f) (w 0xf5c5188a2d0805 0xd940a185130a1e 0x28a448383151422 0x171438b86ea9453)) (q (w 0x28b60ff83bd0472 0x28ce36f87310b89 0x28d62d681ff077a 0x28d4513842511f9) (w 0x144c28783d703fe 0xf5c18a89c491fb 0x204c50885130a1e 0x50c47e89070622)))))))) (q (q (q (q (q (q (q (w 0x1ac0e048fd9452 0x28a62d68a32944f 0x24345124a3383fe 0xd22486c217042a) (w 0x1f6c0e0851f009e 0x243411c81df03f2 0x137c37186eb0e12 0x176434147db87b6)) (q (w 0x1ba251bc5fd0a3e 0x1c6a51cc2390d72 0x28ee201871b8dbe 0xa5a51ec2e1052d) (w 0x14c429b8605036a 0x29061708a38947f 0xee429b8a3f03f2 0xd442384a439476))) (q (q (w 0x7fc2e24a458c86 0x28f612e8a3c948f 0xa418c82f30e09 0x16c40b688f49493) (w 0x284452485310a6e 0x137c05c80f31452 0x28ec2d889f091eb 0x1c7437f8717148e)) (q (w 0x11fc23a4a298806 0x290451f4a4b885e 0x28442fe81f9144a 0xee41de85310a6e) (w 0x28fe1b28a290736 0xffc08788f50219 0x28fc11bc06f046e 0x23d61b283d709be)))) (q (q (q (w 0x6e608681b90535 0x14dc51fc029021d 0x3cc359816d00d6 0x27c430281b901de) (w 0x1bfc38b8a471422 0x13ba38bc4030e3a 0x3cc520c6b30e52 0x18140b681b901de)) (q (w 0xef429885371422 0xf5c38b83990772 0x1904525471786ca 0x4343ef87f101da) (w 0x1a8447a871700de 0x143c26d851311fa 0x1ba411c47178286 0x14cc18981f90d5e))) (q (q (w 0xc4c49146e98a62 0x16c41d187db05e6 0x43405c80f30dd2 0xf5c5148073021e) (w 0x1ba64868a2d09be 0x14cc304816312a1 0x23d62d885328fb7 0xff451a8a110dd1)) (q (w 0x28a626f83d70fba 0x1fc2526c4010fb9 0xc4c3594a4f8d1a 0x13bc2d887290a62) (w 0x28a45274a519142 0x23f438b86a1149a 0x1c5e0a185130a1e 0x137c1eb82371485))))) (q (q (q (q (w 0x10041fe86e8846f 0x1e74432890d046e 0x8de1eb84df146a 0x1ba632b85d90d09) (w 0x1fba514c6050aad 0x290e4388a358d2e 0x144c2878717046e 0xe8a11bc8fd0286)) (q (w 0x16b42df82390de2 0x13943378a2503f6 0x1c5e32788e109be 0x23f610b82150539) (w 0x1bda526c217052d 0x1bc38b46f78b5a 0x27740aa81530382 0x144c1eb86f70746))) (q (q (w 0x193c33785bf09be 0x176428f8608949f 0x1d0c45c8a1b04ba 0x54c0e04a1b8e22) (w 0x10b450d4a5382aa 0x43405c8a530e1e 0x293c38b806f021e 0x19bc51281fb0b7e)) (q (w 0x1bdc32788e109be 0x19d238bc51307ae 0x293e2e08a1b83f6 0x144c1eb86f71389) (w 0x16fc18a8906938b 0x100a4e2c9c514ab 0x8e403986ef0e42 0x293c4e281e114a6)))) (q (q (q (w 0x28c452a851307ae 0x1bdc50f8a388e43 0x2444f949c5949e 0x100c38e86c70d66) (w 0x1b1e039806b00ce 0x1c3420183491245 0x274435a82f30e3e 0x3bc0b6852f01e6)) (q (w 0x19bc363810d0382 0x1bdc4508651093a 0x19ba4f9c51307ae 0x251e2df83b9128e) (w 0x271410c821513e5 0x50c2898947149e 0xc6438186ee93e7 0x294c29a823900e6))) (q (q (w 0x40a9815903c2 0x144c4a38a4f13e6 0x262420146ef8286 0x35c07986b49313) (w 0x2e437b8a1f0dc2 0x8d4087810d14a6 0x1c5c39086ef00de 0x258411b8a4f0286)) (q (w 0x1bbe0268556846f 0x1ac4f9c0df021d 0x295e28f85329463 0x11042228315100d) (w 0x296e1f0855294b3 0x1ac51f4a5d87b6 0x43405c82f2947f 0x297e0dd816d021e)))))) (q (q (q (q (q (w 0x14ca377c04b0ddd 0x23f40dd8605145a 0xc62530c10d0372 0xef45234a638772) (w 0x85c4a88296948f 0x5b435a86ed0472 0x25460b181f9036a 0x2842532c4ff10e1)) (q (w 0x14c2533c1e1145a 0x1cc0e04a698a3e 0x1abc52f8a2694d7 0x1c4a513c7310e72) (w 0xe642014a6d87f2 0xf0c29b439d873a 0x34435a4a6f877e 0x10bc50b4a718e26))) (q (q (w 0x3cc07786b294e7 0x5b411c810d0dd6 0x29d60a981f90376 0x16c451f89d50371) (w 0x284429985370c0a 0x27565178a6f1466 0x1b2c04d81250155 0x43c07980ef0d66)) (q (w 0x6ec0b68a75021a 0x125427289d502a6 0x176204dc5070a0a 0x1ad4341873d07b2) (w 0x28bc07785fd147e 0x298452b85330a6e 0x24345168a6714ea 0x27c421e85308157)))) (q (q (q (w 0x1c143a28a47146e 0xeec0da8a5f144e 0x275414a88c6824b 0x3cc07781250382) (w 0xfec086810f14a6 0x1444055806f0802 0x8dc486809b0286 0x16cc2d786828137)) (q (w 0x1fa434788688157 0x1a843f8412590ca 0x29220ddc68d036b 0x1a5c438443d887a) (w 0x27560dd8a428d97 0xf0c298409b8136 0x12dc26283a293e3 0x43407780f305e6))) (q (q (w 0x28b631c8828944f 0x2064414863914e5 0x28de1a885629467 0x1bba523c5dd0b1e) (w 0x10bc22c4a5f8a3e 0x299e20e838e94c3 0x1a0a53ac06b139d 0x29de272851107b2)) (q (w 0x19c247ac5ad11e9 0xc0253cc5c103f6 0x10041bd4a7b807e 0x170447d8a7894fb) (w 0x8dc263809a91f7 0xd4c072872e8137 0x11fc23b889708aa 0x285c4074237885e))))) (q (q (q (q (w 0x4340848073019e 0x1a843f24a17885e 0x29fe033891c94f3 0x26c2638a7910a5) (w 0xddc51f831c94f3 0x203c19a807307fa 0x20842178a4b08f6 0x2a0601381c0947f)) (q (w 0x2f606a80bd0881 0x1aec3698177145d 0x276a517c6e50dc2 0x29fc3c482f300d6) (w 0x1a0414b4a8381de 0xd142ab85590c0a 0x137c0cd83a307fa 0x190432188551096))) (q (q (w 0x2a0c382870d147e 0x136c53f884d01da 0xe7408a4a3f87ae 0x7ec367871f0256) (w 0x1bc51c86b503fa 0x97412f807300d6 0x28fc47e81b9021a 0x213453f850f0a26)) (q (w 0x5c39741b98f12 0x6e20fec0110036 0x6e604d8a790286 0x194c541c5c30cdd) (w 0x28be11c8a2f07fe 0x215250dc1ff1435 0x28ba542c90d0d2e 0x1a844294a1b9436)))) (q (q (q (w 0x9a45428a1b145f 0x1ce428987e5109a 0x277c35986eb13ba 0x50c5188a7f0f12) (w 0x26e04d8a790372 0x7120dcc30914c1 0x228a375c16d00d6 0xa6a4efc42f08fe)) (q (w 0x18cc5164a1b836e 0x28b607387468c67 0x1e7c4c34a799052 0x13e4239498785b2) (w 0x4241a9801701da 0x114406780e50602 0x11fc44b89fd08aa 0x2a1621787eb0ee6))) (q (q (w 0x43c1bd80cf0371 0x2a143ee807307f2 0x1f7c35a871307a6 0x18cc53f87ef0fd2) (w 0x28ce3508a328373 0x269a542c6a11031 0x107412989a78292 0x2a14350876514f2)) (q (w 0x20a253cca3301ca 0x1bc53c4a858d42 0x6e4542806500e6 0xddc1fc834894f3) (w 0x2984519830906f6 0x43c0e180cf0336 0x1acc3848a8514f2 0x12dc26289f70372))))))) (q (q (q (q (q (q (w 0x275c37584c70c66 0x1304258809b14fe 0x56c53d41b98286 0x29e626d84729467) (w 0x2440954a7b81da 0xbcc1d186c9093a 0xff41fc84010d6a 0x143c02580b902ce)) (q (w 0x1bac0e281c30a26 0x2a1e039810d021e 0x1ad2502c7eb1409 0xb444f24a8993ee) (w 0x100c0378a190386 0x29fc4fb86b50e3e 0x287c289850f07ae 0x281e503810c93cb))) (q (q (w 0x100c06a86b50e3d 0x2866033806f14b2 0x2a2e1dc83bd120d 0x1bc35a871f0805) (w 0x1104087842700ce 0x143c1eb8a8b01b6 0x2a364eb8a310a26 0x3b453cc33514f1)) (q (w 0x126c297866e951f 0x1ad44038713087e 0x7140e180bd0096 0x28c437b8a19021a) (w 0x12c40340bd87ae 0x4340e1843f0b5a 0xdec54583f9120e 0x7140a9810f01be)))) (q (q (q (w 0x1762483c0730622 0xab414c4a198e7a 0x2a4612987669517 0x262224ec49d0d8d) (w 0x2792363ca630772 0x251c37586f713ae 0x1bc51d49898a26 0x1b8c26f89d49527)) (q (w 0x2a561eb84030e3a 0x41407789cd1481 0x18140db829b052e 0xe641de85310a6e) (w 0x1b1c03389d7152a 0x273637583d700de 0x29062d685b10a61 0xf5c03786c7139a))) (q (q (w 0x195c34246c78dd6 0x1d1437486e0939b 0x43c05c89db0d6a 0x298c52046e9821a) (w 0x27544ed86e90e0a 0x275c4e9819b032a 0x70c086804b0dd6 0xf5c36381c502ce)) (q (w 0x1b1e289850f1312 0x1bdc50f81950dc9 0x1f6a374c1c313ae 0x1b8416182b10932) (w 0x143c1eb8a870746 0x59c067851307fa 0x2e435a82f3038a 0x70c086804b021e))))) (q (q (q (q (w 0xac64eb86eb00e6 0x16cc1d0868514a1 0x1764491852d0562 0x274c0cd81950692) (w 0x1714359873b0e12 0x143c1eb86bb0dd2 0x43c05c86af0e62 0x275c0e1810d0096)) (q (w 0x59c28983fd0dd6 0x18cc158c073038a 0x2e40b386bb0dd2 0x43c0e281c30096) (w 0x1bac3638073021a 0xe860dc809b13ae 0x14b622b83cb09b1 0x6e404d89071519))) (q (q (w 0x2c204dc1430742 0xfd20dcc0a1081a 0x28420685df06ae 0x3b411b43a189fa) (w 0xc0a11bc639142e 0x26c3f246c78036 0xee41de88788dd3 0x144c51f850e8fb7)) (q (w 0x10ec31c8a17098e 0x1c4439b85c2920f 0x19bc3ed82051313 0x27a425f851311c2) (w 0xef44c449d38c9e 0x238433784df040a 0x241c25885130a1e 0x193c53b89d31042)))) (q (q (q (w 0x241e34b8855109a 0x254a4e9c7450bb1 0x27764ee83a30772 0x1ba40a18907145d) (w 0x259c238409b8136 0x1f92374c42f08fe 0x2772483c09b0afe 0x27a4287851307ae)) (q (w 0x13044eec69710aa 0x1e2442682371042 0x277441042378c86 0x241c11b84b10dd2) (w 0xd443218789109a 0x1dfc2bf85791096 0x10fa04dc1430136 0xddc0268807144e))) (q (q (w 0x282418883f907fa 0x15fc039810d1462 0x1dfe04d87e0846f 0x208634784c71071) (w 0xf5c037849d1525 0xe7224ec57f128e 0x1ad439186e1046a 0x35c4508a7f13b6)) (q (w 0x1274086810f0172 0x19f44198781143e 0x144c4a3850f07ae 0x8d62bf8821149e) (w 0xb5c0e08a7f12a1 0x33c05c8213042a 0x1004086810f138a 0x207431c823500e6)))))) (q (q (q (q (q (w 0x1e043c188350e42 0x20842bf85130a1e 0x15fc1584235905e 0x20cc3c089e50c72) (w 0x15fc3758513128e 0x8dc05e42b19042 0x251c11a82b1103a 0x20cc3c0850f0a26)) (q (w 0x2f641788210afe 0x6c00880170e95 0x1a3c41c4235906a 0x29fc54440bd817a) (w 0x1c5c4a387130dd6 0x131c287851309be 0x20cc3c0864f14ee 0x15fc3bf80bd1076))) (q (q (w 0x20e205ec09b105e 0x276c1d142378d42 0x1dfc05e82368563 0x19ba04dc1430136) (w 0x1cc1bd40bd8b7e 0x1276263850e846f 0x1a2a38bc09b0fd9 0x82c4da47218c3a)) (q (w 0x225c31c826301ca 0x1dfe18f838c8e47 0x10fa410c42f08f5 0x1a5c4374907884a) (w 0x26d638b809b12a3 0xac24e2c51f0a69 0x137c263851307fa 0x1cc430879909ca)))) (q (q (q (w 0x12744da809b102e 0x26d60cd81c08563 0x21b24edc9b3104d 0x26c15889dd8d42) (w 0xef433742b18e2e 0x28262898a3b13cb 0xd94430864f098e 0x282250bc9dd00de)) (q (w 0x131c1b28861014e 0x1ad44f988269413 0x3b407780f31496 0x2184389810d0f32) (w 0xffc504876293e7 0x131c327851313e6 0x3cc1a2855693e7 0x434504c19b0a3e))) (q (q (w 0x216c05e87130e16 0x193c26389f30c86 0x2f61b2883710c2 0x28224f9c91708f5) (w 0x2772504c7130e16 0x137c27284db017a 0x131c4ee40bd92a2 0x190c37489da93bb)) (q (w 0x27742ba885b06a2 0x139426f8a17017a 0x26c41b885112a2 0x21b205ec2b10e2e) (w 0x2912158c6a1093a 0xac224ec47f085e 0x26e05e87170136 0x2f62c783510725))))) (q (q (q (q (w 0xcc204dc1430135 0xac622a84570796 0x1f72374c3ad09b1 0x17842b5471780e6) (w 0x2776184837693b7 0x18f42178481140d 0x285e00b8a32940f 0xf2c513c0110661)) (q (w 0x1c42517c45508ae 0x1c4a518c4e509be 0x1f7a51fc4e509be 0x281e38b809b140e) (w 0x2832520c4b10a25 0x281a506c86b0036 0x28ba503c7171366 0x28be27c84fd1456))) (q (q (w 0x2916217848108a9 0x28ba527c91708ed 0x1f7c21784810fd6 0x281c38b809b0c5a) (w 0x28be25f850e940f 0x294627c84fd1409 0x1c5e38b89b3140d 0x144a503c3ef0d15)) (q (w 0x282425e8a6387fe 0x143c27284df021a 0x57c0ad82849413 0x2a2630f8288950f) (w 0x1c5e04d86a70e2d 0x11ea546c7090691 0x2a560768a93866a 0x2a5e23d86210ad1)))) (q (q (q (w 0x270e4e182c3124d 0x1d8238bc1430e2d 0xd4c3634a9984a6 0x39418146c78696) (w 0x2a7621788969537 0x11c254fc6510cdd 0x1b1a550c34b09fa 0x292c23b84ab063e)) (q (w 0x39407e80cd08ae 0x2a8e54e842f04c6 0x2a9645f83330721 0x18f423b80fd0e81) (w 0x12ac1d484d8954f 0x3345518a451496 0x6413180e501fa 0x2a7431685030e82))) (q (q (w 0x18f4242842f1182 0x57c48583b48957 0x19da485c3070606 0x98c0728aa30b72) (w 0x12ac4fe890b0032 0x2a7455088c1154e 0x121431e862d085e 0x158c116891e8957)) (q (w 0x136c28846778ad2 0x5c03c88be9217 0xe4a3acc8250eb2 0x1d92522c079083a) (w 0x1d6434d8a45145e 0x11cc21a84db09fa 0x18f41a980ff1182 0x259c23a4759890a))))))))) (q (q (q (q (q (q (q (q (w 0xe524b3c43701fa 0x1d5420e807f1242 0x130406d89670e82 0x1d64242863d0fbe) (w 0x26c32387170956 0x14962dc85248eb3 0xe2a042c0851549 0x11c24b3c3930066)) (q (w 0x10445288a05086a 0x6cc04289670812 0x15d45044085814e 0x1fc43ef87e7097e) (w 0x29e3f287e90fde 0x2a9431080550ad2 0xd94042800b1182 0xd44053408580de))) (q (q (w 0x18f434d8691010a 0x12ac037848506ca 0x26c38b86470eb2 0x29e0728456810b) (w 0x6fa255c7ff050d 0x2142d146478336 0x1c5c242863d0c5a 0x129433340858136)) (q (w 0x199e21b83048b47 0x21238bc64f0d05 0x1f840a1809b0d4e 0x29f2042c09b0d4e) (w 0xf6c288475980e2 0x25f23ffc3f906e6 0xce452d48c181b6 0xc342df853092fb)))) (q (q (q (w 0x291619a84709413 0xdca52dc3cd0661 0x29742884a7d8672 0x2a86381873694bb) (w 0xc562df831510f1 0x2724551c1a30535 0x2a9637286e10d76 0x2a9e2a981a30689)) (q (w 0x2aa61ec83d50aa5 0x9543044a5d94ba 0x2ab639d85da9557 0x2abe059802d0161) (w 0x291a558c20302e5 0x37c2224a478c82 0xc8c0c64ab3862e 0x15760a3855c956b))) (q (q (w 0x2c4059802d012d 0x2ade1f68362805b 0x150a46ec2c311b9 0x16343254ab98b7a) (w 0x2af619c85529577 0x1e9a55fc4db115d 0xc9455a4ac18d42 0xa24105818c956b)) (q (w 0x2b1621884589587 0x1502439c98d10e5 0x15924c6c5cb030a 0x1502563c563035e) (w 0x2ad42294ac98a46 0x39c072872c9597 0x254e1888952959b 0x18ec2c38523158d))))) (q (q (q (q (w 0x3c407a82f2959f 0x2b4638983a30fe6 0x11421efc3df07c9 0xc4429a43e5885e) (w 0x52412482fe95a7 0x121c191845095ab 0xa242438aca95af 0x2b6626589529597)) (q (w 0x2b6e25a84dd0a1d 0x2b7624a84990881 0x2b7e0aa8157052d 0x18a4570c5230c4d) (w 0x114401e845495c7 0x2b9e2f8854295cb 0x26ca574c19b0535 0x50c08449b38286))) (q (q (w 0x2bb60a1851295d7 0xa0c14382631465 0x2bc606c810895df 0x2bbc22c4af38286) (w 0x11d4305845495eb 0x2be620c851a95ef 0x28da57dc34d0ac5 0x18dc3e14afd8c86)) (q (w 0x2c062c1837695ff 0x622581c64308ed 0x190c4514b05841e 0x2c1e19184569147) (w 0x26e2584c3570ced 0xfb423b49b98c62 0x50c4444b0b88ea 0x22661678898961b)))) (q (q (q (w 0xf2c22b4b0f84ae 0x14b422a4b1188aa 0x11c402f84748a5b 0xd661ac84729627) (w 0x9440e94b1581fe 0x10d400b4b1780ca 0x22fc23b847307d2 0x17431e84850726)) (q (w 0x3fc23d4b1980aa 0x2c7607b82989637 0x43258fc3230a7d 0x18d45834b2181ee) (w 0x12c455f850e960f 0x11fc31889fc957f 0x100404849fd885e 0x12b425384549647))) (q (q (w 0x2c9e27b88ae964b 0x2ca61ae81ab1345 0x43a595c0cf1189 0x10cc5834b2d80de) (w 0x2cc61a6838a965f 0x192a43fc25710fd 0x2c642b44b338b2a 0x164c1a8863d0cee)) (q (w 0x144a59ac5231633 0xe2a46cc10f11b2 0xd2c204859b0646 0x2ce648f8564966f) (w 0x24521f2c32307c9 0x10d423a4915886a 0x2cf6310853e9677 0x18842a28b050a7d)))))) (q (q (q (q (q (w 0x172c2a14b058c22 0x2d0610f85da967f 0x15025a1c5eb0a81 0x223c14d4b458b96) (w 0x11d41ae8666968f 0x18a333c64308e6 0xa12031c35d013a 0x2d2e0bf8b4984c2)) (q (w 0x75a122c23d0489 0x158a5a6c1a9047e 0x190c1af4b4f8c7e 0xe8a5a8c5650ace) (w 0x277a1e1c3c3092a 0x18fc2b549df8c86 0xb8c45c4b538bba 0xfc0c44b5585c2))) (q (q (w 0x10cc07286bc96af 0x101c20780168d7b 0x223e447829896b3 0x18d41f24b5b81ee) (w 0x2d76166867287cb 0x22aa2e6c5cd0a8d 0x80c33a48ab89a6 0x119a5afc2cd04da)) (q (w 0x2d8607d829b009e 0xa6a5b1c2630e49 0x138c43b4b6581ee 0xa1c060872496cf) (w 0x2dae0398a5296d3 0x1fd631c80e70fe9 0x2b4a54ec47f1539 0x2da2569c15902a6)))) (q (q (q (w 0x51c2884b698956 0xd444d14b6d89c6 0x229e453846496df 0x21da5b8c06514a5) (w 0x5545b24b7381ee 0x11fc5834b6582ae 0x1dc0314b75885e 0x28de2918a3680c7)) (q (w 0x1dc25bbc70f0859 0xf341974b798d42 0x2df6353877096f7 0x2dfe32784e30d05) (w 0x1e025b3c0f716cd 0x131c289478196ca 0x1d3e3a784011703 0x270a5c1c0650381))) (q (q (w 0x7d24e1c3110afa 0x172c5c2c2d71696 0x5fc0e885410352 0x93c31b8523053e) (w 0x15f42c187890ed2 0x1e643c981510ade 0x2e125c3c77116fa 0x93c2e581d10352)) (q (w 0x1dc414f879302a2 0x148c31b817f0a82 0x2e1c5b587690b16 0xa144cb8b62970b) (w 0x7640d581a905ae 0xa7c3c9815103a2 0x1d3c3c249978ee2 0xbfc09f814d0292))))) (q (q (q (q (w 0x1d3e3b88b790f3a 0x8c402b809f010d 0x6a42f08b4d0ad6 0x265c0be874f05ae) (w 0x1df431c824f0b22 0xa7c5c2878915a6 0x2b7c5b582df0ed2 0x1e4c0a88365170e)) (q (w 0x276a4cbc6430ee2 0x3b423d49db8352 0x136c304829b0842 0x5343c284c70a1e) (w 0x2b7c16f82ff027e 0x5542ee87a10c9e 0x2de43ce815902ae 0x1de41a886430ee2))) (q (q (w 0x50c517414d932e 0x1df426d878516c7 0x228c4ef847b0906 0x183c311862116d2) (w 0x276c16b814d0ac6 0x1e4c0a8824f119a 0xd443218b790f3a 0x1de42cb8771053e)) (q (w 0x271c341414d932e 0x17432786090842 0x291c33b85d10f42 0x5640ab85690ac6) (w 0xd443218b790f3a 0x265c3bc858f029a 0x120c5b889b68efb 0x1e2404d857f0f0a)))) (q (q (q (w 0x5343b4877d0a46 0x11744cb877906a2 0x26e3c08b7d0f32 0x2d2a0a6c4330e45) (w 0x1c8e14f863705a6 0x23223bcc141021d 0xbc0878725027e 0x1c923bec065019e)) (q (w 0x18dc3e1899f1336 0x16740e881d900aa 0x1e4c0a88723048a 0x1e060bf8771053e) (w 0xbc39280c10ef9 0x6c4114822b0f02 0x16740ec81d100aa 0xa7c0bf8723048a))) (q (q (w 0x26c3b8879302a2 0x1c34378823882a3 0x155c03783dd068a 0x5544eb8a530aaa) (w 0x7840ee8159000a 0x5443b4857916ca 0x2df43cc809b0f1a 0x5443b4857916d6)) (q (w 0x26c3c68b7d0f32 0x182424b8b7682a3 0x1a5c3d0864f11c2 0xa7c127874f0586) (w 0x155c16f876907ba 0x2b7c5b58ad30aaa 0x55c0aa8a570b7e 0x1e440ac8153000e))))))) (q (q (q (q (q (q (w 0x2d943b88b790f3a 0x26c3c687890ae2 0x1e0a88b7d0f32 0x1bfc37184250631) (w 0x16fc1ee83450e12 0x284429a85550aae 0x55c0aa864f0c12 0x5640a980050002)) (q (w 0x2d945bc879d0f22 0x1e340a887890ae2 0x1c5be87990136 0x434b87a08003) (w 0xfbc1af40018ee2 0x36413840058aca 0x43b68153000f 0x51c287400182ae))) (q (q (w 0x18d419184588137 0x54e25f844082a3 0x24420aac2c311d1 0x23ba0abc4e30676) (w 0x56653b83d50bfe 0x2c9a0eec7070df9 0x11fc1f241e18906 0xd1624387868473)) (q (w 0x26b21f2c5711361 0x15c452f46f18ae2 0x1c1e31d8ac68dff 0x2b8a392c63515ad) (w 0x18e44ff474f8c76 0x18e07f80628ed3 0x2cda3b6c5911699 0x16b41e1477188fe)))) (q (q (q (w 0xb7632d82dc8787 0x53232dc57114ad 0x132418a414d8032 0x1df631c8af4862b) (w 0x27123c0c57513a1 0x7e447d47858aea 0x1ba61d286e88f0f 0x15aa3c4c20b1595)) (q (w 0x29522b3c5670c2e 0xeec4a3456b8992 0x1e4626487da8f1b 0x212a3c4c6390f11) (w 0x200a3c9c5790afe 0x22da3ccc7bb00f6 0x12f41d1479d82d6 0x147c48147a18966))) (q (q (w 0x406b8a028f87 0x212e00d8a168fb7 0x9c2464c5710f85 0x19c0e048e982e2) (w 0x50c13a48ef833a 0x3dc039810a91f7 0x244603989b29207 0x251e21580f108cd)) (q (w 0xab455249978676 0x414d82990342 0x85c49f85549337 0x14ec19842178432) (w 0x154a49fcb11007e 0x26de28f89b18676 0x7f24e3c0f70215 0x2e452441fd909e))))) (q (q (q (q (w 0x2746000810f021a 0x1efa4ebc0f108c9 0x1aac42449db8afe 0x1b8c39484ec93ff) (w 0x28460738a9a9407 0x284422c837f08a9 0x3e412f829a86ff 0x1324495843e942f)) (q (w 0x5de0fc817694a7 0x238252ac0f7168d 0x5142894a5f898e 0x2b1e26384011537) (w 0x2602565c4c70ec9 0x260631f856d0b6e 0x2b4e24b84990a19 0x11ca56bc4990859))) (q (q (w 0x261256fc05300ae 0x1a0a4c2c64306a2 0x1a12571c65509ce 0x1c341a3488d911a) (w 0x139c27488b88e1b 0x15f41b94af58002 0x183c3108458964f 0x14441dd850e966f)) (q (w 0x262e000898a8777 0x22357c0010d5d 0x435940098002 0x201e00088068d67) (w 0x1ad2179c00105e5 0x435d46b58002 0x1b9600086e48d77 0x1b82373c0010dcd)))) (q (q (q (w 0x435c46e18002 0x1b7600086dc8d73 0x29623f9c0010fe5 0x445c4a598002) (w 0x28e60008a389173 0x29c221ec0010879 0x45244a718002 0x79e00081e69493)) (q (w 0x2a924e4c0011391 0x45684aa58002 0x60008b5495a3 0x2d2e35d86db0349) (w 0x239251bc589146d 0x1aec3724b4d8b36 0x2d9635a873c96ab 0x17125b4c5e90bf5))) (q (q (w 0x81c2fd4b6b8782 0x1abc3604b71841e 0x5c3ab46c180ea 0x2dde421801b0022) (w 0x15525bcc2f30745 0x24025bec29b0c0a 0x24ba5c2c1a105c6 0x12b408d492f82ba)) (q (w 0xd8423940cb8196 0x5bc13644ad8cce 0x6ac1ae856882df 0x13743894b878c86) (w 0x39c22c4b8989c2 0x95c58e4b8b8c72 0x2e3e2c68706971b 0x15fc5c8c24f0f71)))))) (q (q (q (q (q (w 0x2e562c18b909727 0x16d431a8589163d 0x138c43a4b1f8b72 0x2e662c28564972f) (w 0x16dc2b280610ac5 0x1c2c1a34b9b8b72 0xd7458d4b9d8e26 0x2e7e0cd81c29637)) (q (w 0x1a125d0c16b03f9 0x15e45c84ba39316 0x2a660378a989723 0x16d419186350a7d) (w 0x58c3234ba58b72 0x16d411985f90a82 0x218c5c887b90b72 0x38408546478d4e))) (q (q (w 0x9ac4908542974f 0x23840cd81bf02c6 0x17e45bb886b097e 0x209443386ab0d2e) (w 0x18dc31a862f0fa6 0x1a9c4318b910c8e 0xecc1d783a90466 0x9ae42787b90b6a)) (q (w 0x2e7a323c19b14a9 0x2a643dc49218aea 0x9ac3dc82331242 0x2486340829c84d7) (w 0x9aa54cc2c71125 0x163442c426b849e 0x1aa44214b9184d6 0x16e42db8b910e0e)))) (q (q (q (w 0x159a354c26b10b2 0x138c52a4707866a 0x158c0c98643106a 0x2e462dc85b70ace) (w 0x274a386c2f30e19 0x2e843e949d38dce 0x221c30582850a82 0x7140c981630aca)) (q (w 0x93c3dc80730386 0x16d42db8233172a 0x218c17d82f70b72 0xea41d783b30d52) (w 0x221e2fc826b10b2 0x11a427186ab1085 0x18fc19a886b01ee 0x2bf441a85650ace))) (q (q (w 0x16e42fc8887102a 0x2e5613588590b6e 0x6fc5d0c16b0fa5 0x7f40c68b93050a) (w 0x1aa443181eb0466 0xbdc1d483af0766 0x186c305819305f6 0x2e540f8891f0016)) (q (w 0x2cac14341fd8f72 0x14fc41281890612 0x2c0fe8b1f0a82 0x7ac305861b123e) (w 0xbec17b85b503e2 0x221c40a8afd106a 0x21642db85b90bf2 0x247a0f5cb9504d6))))) (q (q (q (q (w 0x7c45ca81eb1736 0x7ae13588590bf2 0x15942b1819311fd 0x16e457e883503fb) (w 0x93c0f5426b8b6e 0x15045ab853e83d7 0xea605d860885f7 0xece01e80c30605)) (q (w 0x2de22fcc35d1671 0x22b42a046a987ae 0x16d40f981f1109e 0x27ac4ac41f38b72) (w 0x2b92456c0f7110f 0x23fe26a8631085e 0x7ca0f5c1eb0fd5 0x5ca0f9c84f0c6e))) (q (q (w 0x8142994173804e 0x18d42a04b1f8402 0x21ce19d88729657 0x26561a180fb1329) (w 0xa5a59cc6d30dc1 0xa12514c19b1452 0x7125abc60b0c36 0x1b9c3a24b9380e6)) (q (w 0x2e6e3278670972b 0x232a5d4c6a70fd5 0xc4c29a48cb81c2 0x16c1b0416d82da) (w 0x2eb603689c89757 0xa642a88a3f06f2 0x16ac48089bd10f6 0x27243704baf84ae)))) (q (q (q (w 0xe0c2b081d69763 0x284a135c1eb04d6 0x5f41af86fb085e 0x75c0ec856100c2) (w 0xde441280650c72 0x2054593857d0622 0x16ec14f81f304d6 0xfdc0f585b9075e)) (q (w 0x9ae19a8ba910c6 0x107441a8b6d0ec1 0x20922b0c3f706a2 0x150c31a81631266) (w 0x16ee2dc85b50a7e 0x22dc13782010dc1 0x16ac03681051392 0x16ec4274a1384ae))) (q (q (w 0xde41ba857d0612 0xa6c17182e11426 0x2e1c5a881931202 0x16dc13587d304ae) (w 0x218c1fb85b9075e 0x17e440a83351752 0x158448988350c86 0x16e40f88b91066a)) (q (w 0x16d42db81eb0bf6 0x2e020f8c69710d6 0xfdc20e8761028e 0x1c4c25a850c84d7) (w 0xea21d7c5ab147e 0x272435a810b04be 0x7621d4c37b0626 0xea403283691382)))))))) (q (q (q (q (q (q (q (w 0x7ac19f8339075e 0x147c2b88a090c9e 0x75a2b0cba910c6 0xf941bc819300ca) (w 0x15c413588150ac2 0x17ec1fb829f03e6 0x21ac2da85b703d6 0x218c0f888590d2e)) (q (w 0x3bc08441f39752 0x182438a80bb0ac3 0x20945d2884f0a3e 0x12fc26184e3147e) (w 0x51c2898511096a 0x193c2d5841d0ec2 0x16dc0f585fb07ee 0xb340b745f98b6a))) (q (q (w 0x22e44c58abc82df 0x2b4c5d782e102de 0x16ac28f86091412 0x15dc3278b8504ae) (w 0x284a0b7cba910c6 0x266a412c1051532 0x22dc13680d3059a 0xa6c0c981d302c6)) (q (w 0xdec032806d104a 0x5bc42785bb0612 0x2e142fc88150aee 0x16ac0f987d304ae) (w 0x16dc0f585fb07ee 0x216434b886b0b6a 0x5be5d4886303e2 0x16dc0f5826b0bf5)))) (q (q (q (w 0x2145d041f38b6a 0xc240b18543109e 0x55c039837b0382 0x15e40cd81f3102a) (w 0x7c442c816f0f72 0x2ea4431869710d6 0x16dc0f585fb07ee 0x12fc4e1416f8b6a)) (q (w 0x21ac2ad87d283e3 0x210c35088670d2e 0x210a0f9c7eb0d56 0x1a8443386ab02de) (w 0x156c435416f8fd6 0x14d4558853084d7 0xea403683690a63 0xcfc19c83af0da6))) (q (q (w 0xea628f8a090c9e 0x2cc05b809d0df5 0xebc0be81490d6a 0x1c42e981cf0ec2) (w 0x64c0d1806500da 0xea41f283790aa6 0x147c50481b303d6 0x2ea443187d3053e)) (q (w 0x16de1618a5e8753 0x19cc12e8b1f1171 0x1c4c38a85050c12 0x26f446388750baa) (w 0x16dc17f82df13c6 0xfe420087610292 0xa7c0f881570752 0x147c504826b0fa6))))) (q (q (q (q (w 0x16442ce8859109e 0x17dc32781eb0b56 0x21ac35088670ade 0x218c35588430d2e) (w 0x96413641579752 0x7c651e8a3883d7 0x7e42a383090eb2 0x2e7c10b81c102c6)) (q (w 0x152c2d486370336 0x21ac2dc85b50b56 0xd942b787eb0d2e 0x9ae3dc80731752) (w 0x10a42ec8a0911e1 0x244c23283370c06 0x2dfc43a822301ee 0x1614427808509c6))) (q (q (w 0x1ee40f9826b10b2 0x5bc2b785ab02ae 0x1a5c43586a110ce 0x55e3f586ab1086) (w 0x7ce27285d30d05 0x253c13880dd0631 0x51c5128a3884d7 0x1ad403582670dd6)) (q (w 0x1c04135825904b6 0x1fac34b886b0b56 0x12d404d426b82d6 0xebc51f87130806) (w 0x16fc2e0826b0e3e 0x5ac464865b11de 0x218c32781f30b56 0x1fac34b886b1752)))) (q (q (q (w 0x21427186468137 0x1ee442c809b0fa6 0x166c2d3858f109e 0x5bc2b78157102a) (w 0x1aac350884310ce 0x26e3f5869710d6 0x55e17987050639 0x5be27b847d0a35)) (q (w 0x1cc2135c4b9120d 0x1c6c20243a98d72 0x6741a183e4875f 0xdec1df8512833b) (w 0x18c4539440387fa 0xc344f88512880b 0x2724084430d87fa 0x16d610f86e68b57))) (q (q (w 0x1ad2264c4c90cdd 0x19ba2dbc6e10332 0xbca24ac651092a 0x19c22dcc0f101ea) (w 0x25822ddc653058e 0x11c15c45f9898e 0x1b5a15cc0f70092 0x1b9e0d286d38dba)) (q (w 0x155237dc1930539 0x17dc05947018bfa 0x1c6e2618a628e2b 0x155238fc1a31329) (w 0xe323b0c21b0446 0x16c09c47b987ee 0xbcc1a184668fa7 0xf7438b47eb8b72)))))) (q (q (q (q (q (w 0x20962748463102b 0x2cc1f8809d06c5 0x17043384835871e 0x285c2d78b789087) (w 0x1b8a427c19b0f02 0x285c38481b711ea 0xae4427870d068e 0x2b741df8311062e)) (q (w 0xf6c2208443138e 0x3dc43b842312b2 0x2166033810a909f 0x213a431c6f305c9) (w 0x50403a484f81b6 0xc5c15c83a30d8a 0x271c56e83bf0622 0xf6c22084431112))) (q (q (w 0x3dc43b842312b2 0x213c3db80db0623 0x106c2cd838e862f 0x213440988410ebe) (w 0x1ac03785070636 0xcd41ed806500e6 0x3dc233810b0212 0x110c56e8309077e)) (q (w 0x2dcc18b84230882 0x213e1dc85128ebf 0x182221fc7a1087e 0x5dc0e147a18a9e) (w 0x36c3af41778382 0x941b4831a8ebf 0x2b74233810b07b6 0x110422183bf10ee)))) (q (q (q (w 0x1edc18dc0f70846 0xe8a18bc75f062e 0x36c18b443f887e 0x110e20c838a862f) (w 0x84540475f8b1e 0x16cc2d8860890cf 0x241e2c78b5290d7 0x253e2d6891b10c9)) (q (w 0x5ac12b81650a91 0x195c1568686932b 0x17742918b4e9337 0x166c2a149c18b0a) (w 0xb1c0f549c38b8e 0xa4c11286e083d7 0x18224f8c25d0522 0x1a843f142b5856a))) (q (q (w 0x2fa51ec69f1427 0xf042e140bf81f2 0x148c2ee8b9894bf 0x1c0c36a4a638c7e) (w 0x2a062c2853e94e7 0x1f3a07cc0f913c1 0x27863e687d914c6 0x64c0cd8a6310b9)) (q (w 0xd1e0cd83469533 0x18bc540c5231501 0x226e3e687cf1136 0xb9a0fac09b03e9) (w 0x26c16b42e78136 0xb6e04d82da85af 0x922008c09b0021 0x26c00b42498136))))) (q (q (q (q (w 0x6e04d801a802f 0x1b1a513c09b144d 0x26c56a46c78136 0x2af604d8b189563) (w 0x2cd2122c09b0489 0x26c5ac4ad38136 0x212e04d884a95ab 0x1f6204dc09b125d)) (q (w 0x24be3e0868f8d1e 0x1e3a58cc6f710c9 0x5743c587a314c6 0x28763298a1c964f) (w 0x1dd259ac23305fd 0x6c3a34b4f8022 0x101c56a801116a3 0x5c3a64407881e))) (q (q (w 0xc5a56ac0110036 0x16445a943178366 0x6c00b8b4e96b3 0x2d160bd8b44969f) (w 0x2cfe2ce817b167d 0x1cb25b6c6950fc5 0x7d25b9c0110036 0x182c45a42f185e2)) (q (w 0x2e06300826c916b 0x2d46008801716a1 0xf925c0cb810ce5 0x119a5a0c89f1682) (w 0x2b219ec0fb067a 0xc4418d4b91813e 0x1ee2188c31701b6 0xc5e087851100ca)))) (q (q (q (w 0x182218dc651093d 0x5c5b947b98ca2 0x2e6610d81a496e7 0x1dd25d0ca1701f2) (w 0x9140ec4ba58182 0x2ea60bf87230b42 0x2ebe06a80df05e5 0x26ba5d9c2230bb1)) (q (w 0x1aac3f449af8d56 0x1a0c2718841176b 0x2ede18885af0b66 0x16cc2d684cb0cdd) (w 0x4961888bb7024a 0x1592002c0050ad1 0x15440143118bc2 0x2ee63488848976f))) (q (q (w 0xe8a5ddc6b51711 0x18ec5994baf975e 0x150401e8b7a9667 0x5e40fa4b7b8a8a) (w 0x2ef6143828304c2 0x1d9a5d1c0011745 0x170457a4bbf828e 0x1f4e02f87d29783)) (q (w 0x150a5e1c0471695 0x118a5e2c5c90642 0x159a5e3c391066a 0x185c2a24bc98ba2) (w 0x64c14d4bcb8c16 0x2f3e35587ec979b 0x272a4c8c59f1321 0x86c0f349cb8586))))))) (q (q (q (q (q (q (w 0xea61d485c297a3 0x2f4e0328335071d 0x2f425eac13f0211 0x5740e84bd7859a) (w 0xd045bc4bd982b6 0xcd45e44b798686 0x2f6e35087ec9793 0xde20bacb3902e9)) (q (w 0x186c0664b398802 0x26560b4899497bb 0x2cb25efc05b06bd 0x51c4924be1828e) (w 0x2f8e2ef8566924b 0x15125f2c33506ed 0x15a2193c327030e 0x18bc496405d80ba))) (q (q (w 0x230c12281d6925b 0x276e4ed88549187 0x1e925f3c5e50ac9 0x1de25f4c7cd0afe) (w 0xd345f14beb80de 0x7d404d8be697c7 0x2d9c51e4be78c7e 0x28325b3c66913aa)) (q (w 0x2bea5f6c5dd0bbe 0x15d452b4afb8bbe 0x2fbe0b588f694af 0x2f2212dc25b04e1) (w 0xbbc1784bc98326 0xbc62c28ac885df 0x43227dc4fb16e5 0x5941364ac980ce)))) (q (q (q (w 0x27b601c89ec97e3 0x28da4c2c4831309 0x11f447f4a378c86 0x2f162cd8bc491ff) (w 0x10f25f1c58f17c5 0x15d43e1443d877e 0xc9e31b83268f87 0x2e7a57dc58f15f5)) (q (w 0x190c54b4b9f8af2 0x226e334889a952f 0x2ea205fc25f017d 0x2a1c5de4ba9853e) (w 0xdfe31c837e977b 0x2e8210bc1a1042d 0xb844e640038006 0x15ce2b989b6939b))) (q (q (w 0x111205fc42b017d 0x5a413849b78246 0x25b64b6838e9743 0x1e4c3d985710f69) (w 0x1ec42bc883e8f27 0x1efc2bc885e97e7 0xdf41e3832e97eb 0x21542b8885e865f)) (q (w 0x1f342b887ce86fb 0x22c6458883e97ef 0x1c3627082b90e19 0x2fe63c585710f1d) (w 0x5843d185dd1341 0x4418349a182ba 0x2e725fdc0170036 0xcd44ee4bfd87ba))))) (q (q (q (q (w 0x134426b8b7297ff 0x300e271892e9803 0x23e4602c03b08a5 0x23545684c07865a) (w 0x235603683f906d6 0x3026291858911c9 0x302e291818111f1 0x139c2148655093d)) (q (w 0xb1416586e4893f 0x303e1e38330981b 0x22342e887071159 0x1bee07b86fb01ee) (w 0x1fa436947078b22 0x86c0348201034a 0xa6c4e38893055a 0x3dc12b88b70532))) (q (q (w 0x1b4e0d9854b0f82 0x1940ea85970fb9 0x58c14d89c70326 0x1f0407b8257116e) (w 0x75632282a70da6 0x1b45a5811d017d 0x424449821b00d2 0x95c5c6829b138e)) (q (w 0x10ac5a546d381ee 0x300c5a384651823 0x1c1c17186a30f96 0x3dc4e3806900da) (w 0x152c0d986d303aa 0x6cc2a586d30d1e 0x21ac36e46d383aa 0x6945a586d70856)))) (q (q (q (w 0x8c15c8201055a 0xa6c4e388930436 0x3dc12b88b7171a 0x1b5e5e488a6834b) (w 0x300c383c913168e 0x21ae07b86a30f96 0x6943e2859703aa 0x1a3c369854b0366)) (q (w 0x152c0d981d5034a 0x22dc50d81a483ab 0x21aa369c0f704ae 0x1b4c3e087c50b1e) (w 0x1f04347854b138e 0x271c36987a51206 0x30420eac54b03aa 0x2d6c5a3846505c6))) (q (q (w 0x3dc38346d381ee 0x2c34422470789c6 0x1a6c3f6486b8d46 0x7544354a1b83aa) (w 0x1a7450d41d59436 0x13c23441d583aa 0x15b62f3856c8d3b 0xed400b801b0601)) (q (w 0x28622f3c32d0652 0x11a445387f307ba 0x21ae1dc83768fe7 0x28ea50cc0f51591) (w 0x119445383dd0852 0x286e2718469124a 0x229c232822310f5 0x3643e047f38fe6)))))) (q (q (q (q (q (w 0x1b4a0eac6a103aa 0x1a7607b8b470d3a 0x1b4e232870d08cd 0x2d3a386c325091d) (w 0x119243dc4d109ae 0x2d6e2738ac98852 0x29b24ebc42b13ad 0x29b61dd851113ce)) (q (w 0x2f2617181951201 0xbc207dc0fb1415 0x2cf45834a0b8c5e 0x18c42e383230b36) (w 0x38e07188e8967b 0x18c4268843108a1 0x300e07b8af291d3 0x1922574c25715d1))) (q (q (w 0x304e0a18c1181b2 0x30560b585810389 0x249260bc2df111d 0x85451c4c1981ee) (w 0x2ce60388b389837 0x5b24b1c13f12c5 0x504445416d8b02 0x30760cd827c9117)) (q (w 0x307e0cd833b04f9 0xc12610c0c101d1 0x87c45c4c23876a 0x309e07b8970984b) (w 0x90c0164c2980e6 0x13142894c2b83d2 0x16e2617c3fd185b 0x2840164c3181ae)))) (q (q (q (w 0x2f866188be09867 0xb605882110059 0x7d2108c33b1291 0x2a1c3b749498486) (w 0x23544e78ad0950f 0x286c5f08a3a91ab 0x14440ac88d50746 0x138c0a189e70776)) (q (w 0x19a435089d50fd2 0x1ac2dc41599582 0x286e055886891ab 0x2c32568c09f1855) (w 0x3dc2324be1819e 0x1a0a618c4291857 0x1345ce4bb39766 0x143a61ac46308ca))) (q (q (w 0x25b261bc4dd096e 0x28aa230c33508c2 0x9ec0a8496d80ca 0x9340e7427b8c4e) (w 0x16bc2b988569873 0x1b8c10f8aac9877 0x15ce61d857312ea 0x2e24288836b08d1)) (q (w 0x12dc5384975985e 0x143c1dd846907aa 0xffc61644b78a22 0x25d403a84b71712) (w 0x34435a86b30d86 0x286c25b46c38042 0x138c43486c2896f 0x43415c8021096e))))) (q (q (q (q (w 0x5640d980f70212 0xe3a0acc1430d1a 0x154a25bc5a10646 0x2392361c60308be) (w 0x1a843ee49758b42 0x2ab635087e69437 0x15365a3854d08d1 0x30b63f385710fc9)) (q (w 0x30ee3f2857d0fb9 0x30f63f385770fb9 0x30fe42f85771035 0x31063e785770f89) (w 0x18c459b81550cf5 0xe2a0aac1630c3a 0x2662621c39500ae 0x104400849eb93d6))) (q (q (w 0xa542ac4c458812 0x1a042344c4792f2 0x312607b88ad12f2 0x1acc187806d06ed) (w 0xf842768a030e52 0x25e423484290b5e 0xcec07b871f12b2 0x564509430f932e)) (q (w 0x936126895c82b3 0x1aea0acc69f02b1 0x1dea4aac7db12aa 0x151a3c5c78b0afa) (w 0x2f6a501c187065a 0x9a40ea4bdb8d36 0x195c17086869897 0x21340b588f4989b)))) (q (q (q (w 0xd442cb856891eb 0x26ae07389aa989f 0x16c42d785790aa9 0x26ee2ef89ba98a3) (w 0x1ad2629c61108e1 0x6542db4c5581ba 0x13cc267851a8b6f 0x214c1a2881889e7)) (q (w 0x26b228dc8471052 0xa342b149ad8342 0x182c23a428d8aca 0x3166589836098af) (w 0xde262dc1590fc1 0x43a62ec10d152a 0x5843134c5f808a 0xd2c2384c6182be))) (q (q (w 0x246410a81c498c7 0x318a48cc16b00e6 0x1d7a631c4f50906 0x4456a83010d8e) (w 0x2b5624180170036 0x30ba629c60b18a5 0x840844c658286 0xd0c13e4021821a)) (q (w 0x161c2b143438346 0x298a633c63b0a46 0x1142634c9c100c2 0x31b62f38c6b89a6) (w 0x2c425f8c2cd17e1 0x23e2309c6130c4a 0x201a4cfc187133e 0x11142208045004a)))))))))) (q (q (q (q (q (w 0x155a022c109021e 0x1bfc08680470092 0x186c3128470808f 0xc0c18284708093) (w 0x201e2c385448dff 0x364139c2cf04e5 0xe941e38b6898df 0xa7c16b8bbc96d3)) (q (w 0x31ce04287ae98e3 0xd440ae81610ad1 0x1f2263ac7830c86 0x93c5ec4c7782b2) (w 0x295c0ff81be97b3 0x171c50541ff82ce 0x57400a80049417 0xafc275400582c2))) (q (q (w 0x13ae2c78c74857f 0x295e0b0815b1655 0x29f2595c2951109 0x23943bd4a7d9552) (w 0x5840ad856f0aee 0x19343208c609553 0x2fe45e2877a8c9b 0x1dee2a5815b0aee)) (q (w 0x110263cc3db1171 0x2aa45fc4c7b884e 0x56c5a64aa98a96 0x22cc220416182c2) (w 0x2a9e5538554969b 0x30e254fc4b5153d 0x115a61cc15d02b6 0x114263ec47d0c6a)))) (q (q (q (w 0x164c33b4c7f8c72 0xbb6176824c9903 0x2c4a640c63b1901 0x13c45894c8389ea) (w 0x321e2ff8466990b 0xe3a562c6391589 0x34c3594c898826 0x323649c886e9917)) (q (w 0x217a647c0731641 0x144a648c81b183e 0x26ea649c3fd0986 0x1e1442f4c9586ae) (w 0x2fb42048b708f0b 0x10743b34c979096 0x3266032806f072a 0x301249fc93f08ad))) (q (q (w 0xc8c5824c05807e 0x8462bd82109937 0x2c1a487c599121d 0x58c0034c9b9936) (w 0x1384234400784ae 0x3f407f8748993b 0x133c5068479193f 0x328623f842f1156)) (q (w 0x160c2918b870f7d 0x328e40d856f187e 0x13c42f38c6b1419 0x31ae31a842f09ea) (w 0x328c3df81810e91 0x422651c81b0b06 0xc5e0a1831714f6 0xc5a53dc0cf116d))))) (q (q (w 0x1f64072874906a6 0x58c650884914f6 0x8e4191847f0c6a 0x20ac5ba803b019e) (w 0x7141738b3494f7 0x1e8c324813f0fe2 0x29ec40d807302c6 0x9fc14087bf1946)) (w 0x20ac0bf818501ca 0x2cd66468a7b019e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,38387305887874955239481388),(1,1324114371378741267),(2,9076843046386605293731),(3,1351733),(4,220453289377796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,2147663877),(22,62871669742819887916654734),(27,125355601207437),(34,32039928803546090067722260),(35,36573843430036157654892551),(36,999917878962077875),(46,74357498236005667501695111),(49,1040449722765156487),(66,1026920227353051177),(77,1040433780048076967),(83,73752444949314404689027219),(85,8523702366),(94,8523368657784785150088),(95,47830500802579),(101,14161494171),(113,55528894382085),(124,5838979091),(125,47832111587335),(146,6980034645),(166,65289853477490068022427795),(167,68009752068147399820951688),(168,8449599694789079015572),(169,563003285440184340),(170,626468994877572400713565511733),(171,30226244885681618611650564),(172,2072663),(176,125908377215139),(182,454917443333464069),(183,8302025743299115614368),(185,10773132750418941878293),(186,262473513614020486333089488900),(187,722988418703555085364703068164),(196,810742502202318980),(197,1026919682631073957),(198,1026915284316102788),(199,1026919682362613892),(200,1026919682631049348),(206,4464575992130506661895),(210,459414994304696340),(215,1121523314164293729),(216,126455515504774),(218,17047724158),(220,932341890627543180),(221,2072702),(234,139103724535895),(238,2679109),(240,123709488177287),(243,4649056922774018572332),(245,68723436593188),(248,38387305703209776183558160),(249,572024229798355023),(250,102266259734690),(254,9076870068535266394199),(255,3837386693621563334694),(260,572010485164728352),(261,9002839869819446468756),(264,463918595274473513),(267,57181517258799),(270,3355828239),(272,8117540287063462060180),(282,981902380337037398),(283,468418346611146793),(284,1031445275377049801),(290,869296994543542434),(292,869296994543485073),(294,7121298999747529744529),(301,29139474219027),(307,29139205685253),(309,68725584339012),(313,68723033800724),(314,40134926139414),(317,340323245631283837767893022109068359540901),(318,5839044646),(321,846777897163456660),(326,74357719601440902301991080),(344,604183655912936430039030988932),(346,441397847687389234),(348,5838544903),(349,76774980764684476340158606),(350,9076897086833086128283),(351,32040076422541273759072332),(363,869298644079460514),(365,1139514621721690274),(366,9408969986663807099028),(371,106115691282594),(374,9408708775686396256401),(375,140200551743650),(376,1099008066954502308),(377,224851335888900),(381,604186074354943536044875022504),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(390,31435797993689342836023328),(391,4649047937567345533001),(392,9076843046387410395302),(394,68726255427661),(395,65289927264474060448079892),(397,4612109407376003186714),(403,8560320698774204096645),(407,954878033323925636),(408,1026932878649892996),(409,1026937276964839556),(414,47834259333127),(417,6912925703),(418,1031448024021803144),(419,98530332314965985013850118),(428,8191327264457945694343),(431,963883583378350214),(432,1035941177416278150),(433,1035945575865442438),(446,9371981942711529709673),(447,544758000333999643855835906182),(462,1513259508011958288),(464,127008023109777),(465,1837526928123871308),(467,923326993851793540),(468,32947139744644019507281964),(469,932334193106534532),(471,32040076400018327283007504),(472,986377388634980484),(473,7342691439533838475398),(474,119860593524899),(477,53332622811168),(481,1837528577726980174),(495,38387453479846891496267846),(497,7933005284632488460420),(498,544992186539229222),(513,3837359658831538552840),(514,9335043411426850447508),(515,9298172442926567202940),(534,14757800630218742456338),(542,3431418694817707868166),(543,1010191112170163812991679184928),(545,8560302678878136615108),(553,990910679573102740),(557,8389320789),(560,574467049787510283661124100128),(569,999917878962077846),(572,1013428127551529110),(586,68726725271643),(590,1040453574143418569),(591,572007736318550042),(597,9002857885867424759941),(598,4503229787095005882048728666259588),(603,69218862422772157221511304),(612,563017030879060045),(629,127007083225174),(633,8302021240249244057760),(637,9408843893572164190248),(653,76167344708611022822998088),(656,216060880781411),(658,15436906723),(662,623995532539951399431013286036),(664,722988418740655753939327975428),(673,1062977070777794724),(676,21103644616109065685745928690177458180),(678,472934592031678486),(685,69827377766453),(686,53332622778385),(688,2147647507),(691,1071984270166769830),(693,563007134804648013),(694,74357461319989076585472166),(697,4665266200863350616088533407465545),(721,1144052860663341242),(725,218255205761028),(730,15089936610131060293671),(731,32038674240281149647765508),(732,224855966539780),(733,68726724976693),(737,1639370194458083372),(738,1639378441399271468),(742,73752924623204367514050724),(743,1148553160883421371),(747,1648386740300070990),(748,1648378493358686254),(749,1648386740299874350),(755,1031444175731146949),(756,1144045712428351662),(764,8389402718),(777,972894631259168916),(789,1121523864994226360),(793,134702322122836),(803,56631157776425),(804,40134926139412),(806,9408938474112543907963),(812,14499708363666732302394),(813,544994935452770340),(819,69823657410009289765077124),(827,74357498236005667501834374),(839,1139516820677443636),(841,9003002017000365522965),(846,4685932413567103205380),(852,262472003637495232341699772420),(855,213856219611140),(856,16913473660),(857,216055242866692),(858,218254266122244),(859,9187541525778134745284),(860,1751958533056086060),(861,222652312633348),(862,959366236768223379),(863,81919790981188),(864,21762140573662811898560516),(865,4058752127208572772435),(866,3350793),(867,65894390187793823386845316),(869,138551418142844),(873,2069045966237253913933491984211972),(875,574473998380395573308752715798),(876,3252519),(878,1769972931565568044),(879,1751958535203831884),(880,1783483730447679532),(881,1769972933713313868),(882,1819512527466643500),(883,262474118076930293647676858374),(884,138553499295951),(885,468429889805295621),(887,468430992672219143),(888,544996034964398118),(891,8389484636),(893,1044962115666501694),(895,609133602681357510002217107588),(896,554003234286264358),(897,3318085),(899,1044962115666583639),(901,3252551),(902,74961665934850811890278533),(903,1806001730732277836),(904,1824016129241759820),(905,1783483732595425356),(906,8596975459853730431112),(907,69827377872990),(908,3285359),(909,563003284902903825),(911,57181517570055),(912,9408947493957323702462),(913,1031430430090764457),(914,8449622216635707965641),(915,80273342496875),(918,756685010740740136),(919,1026900988382969956),(921,900800198816596040),(927,954843394345042004),(928,105562915258500),(931,1134987379439861884),(932,1143994578694602878),(933,963850593599782998),(934,1035908187637710950),(935,9224493560170953719986),(936,3984965149812410720297),(939,1008886589873487968),(940,468427692459982865),(943,8523409190730717511876),(944,468430992672546863),(948,8117540287063797440645),(950,1040432680737775752),(952,1031442526463713481),(954,810728206269186100),(955,3837377668281373466665),(956,1342316552),(957,923327541929648231),(958,544758000333941088814342766726),(959,65289853509026811628535944),(960,60480052568105),(962,76775275615311941937209380),(963,563007134804353069),(964,4564086918821627727067571132104852),(965,1026930677142986857),(966,563007134804615245),(968,68725181653069),(969,1035953269896061033),(970,604183654732200676539210301577),(971,1117012568181407864),(972,74960817064825511073480744),(974,55528894308372),(976,4501469469831491633191),(980,8449622214435878797445),(988,563003835598651442),(993,463926291520200745),(1001,999908529421893767),(1005,27179261958),(1013,15089900570890291265540),(1017,38387158331941711673212932),(1018,7859141737249454235781),(1019,9371972920119112179817),(1020,8412616116501197168692),(1021,9298185943824139755625),(1022,131400163344446),(1023,3837359659931050475552),(1024,14315051745353585434628),(1025,1116972980930379896),(1026,4612172464368527310884),(1027,75264635322576059558822052),(1034,572025878461669447),(1040,9076798001594171441302),(1042,572025877991931983),(1050,38552277361872608571644550915801882760),(1057,563017030409093165),(1061,981897982156251301),(1063,436899746557763616),(1068,22541464928263),(1073,1765480327390117934),(1075,468396903785209861),(1077,3837287601237500936200),(1081,3837386689776091471910),(1082,69827377741886),(1083,51682885672982),(1084,563009333223923780),(1085,9335047913926496256052),(1086,1103494072113733764),(1087,8389304373),(1088,5704745013),(1089,468430990793293846),(1090,463922444504735766),(1091,47833453936662),(1092,5838733332),(1093,4899127313),(1094,69826370846742),(1095,51682885484566),(1096,9408839395470833500310),(1097,4026966036),(1098,73752444949314405024301189),(1099,7969952822025367494789),(1100,8389042226),(1101,9334935305786890158132),(1102,138549270642784),(1103,495453140528439366),(1104,38085074455495893823635532),(1105,8523368657784919367830),(1106,9076811512942943682710),(1107,572017632124526614),(1108,6510256196),(1109,73752777004220180550230217),(1110,5839044670),(1111,999917878962102407),(1112,8486529217774857560160),(1113,68725651431484),(1114,1112492474403037332),(1115,3557064724),(1116,32039854985043497118449708),(1117,9002970478057333629075),(1118,454903698095939622),(1119,8560262140434176327816),(1120,8389304402),(1121,70124818818631641123307656),(1122,47834460618772),(1123,69825498669118),(1124,4464575992129231691817),(1125,46733808074805),(1126,8523301086745796616327),(1127,1144045712428294318),(1128,9371909852130196578344),(1129,7416460413525734768776),(1130,1842020079101992969),(1131,74357940935342691024781490),(1132,574469467639149514019320365076),(1133,563017030140862524),(1134,121508719468666),(1135,1071984268623085677),(1136,69827377725500),(1137,9076811516241478590614),(1138,8560320698775009566884),(1139,74357940935341590908985522),(1140,1139531116745236676),(1141,8560262144832491298952),(1142,68725651243059),(1143,468430988847120391),(1144,1652879343401680972),(1145,33551602663466231273193518),(1146,1026879545892315177),(1147,4026966052),(1148,8560320698775009263749),(1149,53331213230102),(1150,3288719382),(1151,1139534415213011077),(1152,4161183782),(1153,47833655091220),(1154,604184865318429912086009036892),(1155,1148544912062988454),(1156,130300651741276),(1157,122602056712224),(1158,8523227183),(1159,9187577552925684768964),(1160,53332018798633),(1161,69825498636358),(1162,1108005919353659542),(1163,10133700616),(1164,3837377671029682724905),(1165,69827377856604),(1166,2147549191),(1167,95668787273862),(1168,572018181947047958),(1169,454903699237011497),(1170,53329065590801),(1171,563000536661000252),(1172,74357940935341591244529842),(1173,563017029805252677),(1174,1139538264443338916),(1175,139100301541428),(1176,16711581748),(1177,5704687652),(1178,16711680126),(1179,2039934),(1180,17047691390),(1181,9003056068993059692581),(1182,77078097897519442973646995),(1183,604185167070210948325499510932),(1184,9408965512754617892927),(1185,563009333223923732),(1186,68726725247027),(1187,5839044627),(1188,837766849014022289),(1189,130300517253180),(1190,900812295524917382),(1191,138546988802140),(1192,136352394887288),(1193,55531511914569),(1194,1823997983407095814),(1195,53332018872340),(1196,5839142982),(1197,6510272597),(1198,7121298999747529801873),(1199,53332622876704),(1200,6510329948),(1201,10805747734),(1202,9408965512754617868478),(1203,8560262142083443769477),(1204,47834460635158),(1205,3557081110),(1206,10000343072),(1207,9002984003701568995476),(1208,6509740040),(1209,10134233096),(1210,8449626716386238996644),(1211,69827377668156),(1212,4058752127208035762198),(1213,62871263914449716550705288),(1214,3837386691975651647561),(1215,1121523316177813670),(1216,631419243840446821342454792354),(1217,74357239914028594649227462),(1218,1040455223679312073),(1219,869298644079460476),(1220,32947139744651717431099436),(1221,38387490413869084560539692),(1222,9003056068993060610221),(1223,8560302678878136598664),(1224,9187586560124268249257),(1225,1121523316177961144),(1226,314468808652767403370537435142),(1227,56630687899667),(1228,463918595878494230),(1229,69825297096763),(1230,1022420481855627428),(1231,70126147105802138955186309),(1232,127558852305022),(1233,1040457422433992870),(1234,8191210148874247389329),(1235,7674714826158011121799),(1236,1135012671898640556),(1237,8449568153646822473861),(1238,495453140528439343),(1239,1843324),(1240,4058752127208774099017),(1241,6510256136),(1242,468430988847120392),(1243,382843355815747604),(1244,9335065929974743187604),(1245,9076843046387611984070),(1246,69827377872958),(1247,8523409190730717003911),(1248,140203236565190),(1249,1139536613296603300),(1250,468430992873914404),(1251,5838635016),(1252,26642407428),(1253,7121271971551084273725),(1254,8523726907),(1255,2147549189),(1256,25390246441303524990058502),(1257,33551602663459632861003820),(1258,1032316),(1259,6308945939),(1260,968371786755506323),(1261,9371972902526926135401),(1262,887266306096152584),(1263,1040449725718405270),(1264,6641575533349660557364),(1265,507923),(1266,563017029805285453),(1267,69825498669088),(1268,572010485097603104),(1269,463918595274424342),(1270,13221855373),(1271,6571768138067424790125690472398852),(1272,980481760485000033621063688206),(1273,74357129229057803178737672),(1274,1026932878649893029),(1275,262163),(1276,468430992672604201),(1277,468430992873930793),(1278,1139528917520589001),(1279,139650929770592),(1280,1117015317564457080),(1281,73753182891143744342892677),(1282,119860593524928),(1283,77078245480477032680317118),(1284,4612154448320548937801),(1285,139103724937380),(1286,1144034165945630846),(1287,7674750854956036792455),(1288,7859209291242790887558),(1289,16980377696),(1290,563003285440167968),(1291,5838782483),(1292,47831507533831),(1293,16980181064),(1294,68726054076475),(1295,8389361723),(1296,9408965508355497582782),(1297,1117010915222388856),(1298,69827176046639),(1299,8412697195593711812805),(1300,468430990793490473),(1301,9999482888),(1302,76170185763930494244798588),(1303,563003286044188704),(1304,14942434715138039472204),(1305,108312969494662),(1306,17114824828),(1307,1071983720276877513),(1308,3910970979345934680080),(1309,32039854998555396720361488),(1310,2072672),(1311,14610393321811267543116),(1312,121502545084448),(1313,16912466044),(1314,9076798002144061571143),(1315,1148544913740849353),(1316,25390246441303524251942918),(1317,9076798001594171465878),(1318,27491079413798),(1319,74356907868128918664118280),(1320,122609976574144),(1321,563017029335531597),(1322,6308945958),(1323,1062977070777933987),(1324,262473817100029646078455365636),(1325,1067478469435760772),(1326,3837386691975785865248),(1327,1639370194458026028),(1328,9003002018100078477460),(1329,140203236565158),(1330,1135029716073300092),(1331,8560194582591139094664),(1332,486445941273698372),(1333,468414496172720164),(1334,119688342092277903646072864),(1335,468429892825489444),(1336,32039854985043494635094020),(1337,2662693),(1338,2751725573),(1339,572024229395554336),(1340,972895727079120967),(1341,76775239122699143445725268),(1342,3837386691974577856580),(1343,2751725575),(1344,1099008066954502340),(1345,110016861820443818581393452),(1346,116561185570900),(1347,1098981675520778292),(1348,9261364504478491115668),(1349,33539064479766),(1350,14462706768234515324934),(1351,972895723387936791),(1352,1144020420103487504),(1353,9076798001593969721415),(1354,9076798001593969074199),(1355,70126220933327874010955926),(1356,9408974510600371904551),(1357,53332488618001),(1358,968391031363379333),(1359,68726725288027),(1360,2990405),(1361,56628204453895),(1362,262474420308403212803259908100),(1363,807170154911494033511581073480),(1364,959356338948612199),(1365,98414478770258),(1366,16980426854),(1367,7674638256168252850309),(1368,58337681405932864185581713),(1369,55531511914501),(1370,7859218307238809895077),(1371,1035950524204638342),(1372,1044961020786016365),(1373,9187586568371612352696),(1374,9187519004480523280552),(1375,66801121495532534292553760),(1376,16979918888),(1377,604183654732200676539210301572),(1378,8117553797861740028052),(1379,68725986893841),(1380,51683154124822),(1381,1134986277444886544),(1382,7859128219301800099880),(1383,1121527164602982497),(1384,936860884424458385),(1385,9187519006129790722216),(1386,557138912068617926376649146470),(1387,14757823148216879308818),(1388,68726255427657),(1389,563003285842878496),(1390,52232909922324),(1391,999917878961578119),(1392,75566940623003906559590578),(1393,69826371084375),(1394,9003002018649834406021),(1395,1044961021658693796),(1396,56628405936150),(1397,6509740052),(1398,6510313552),(1399,73751743860435318383739014),(1400,3557031958),(1401,6509994006),(1402,314468810017979606455237853228),(1403,549711876332749477534313398420),(1404,8302034753247350694048),(1405,1108012517094449353),(1406,8781695141208057897161),(1407,8449437547607555735699),(1408,4464440867097980248072),(1409,8523368657784919343254),(1410,70126147096801536703266948),(1411,8449581680390569533588),(1412,609136625549358437523493552262),(1413,9076770979996205965462),(1414,6510272532),(1415,1024053),(1416,9002984002601856114836),(1417,9076798002144061571207),(1418,999917878962151559),(1419,8560050449808729710601),(1420,16912310364),(1421,9076838537839242788999),(1422,5838979122),(1423,468429893160902701),(1424,5838733320),(1425,663565180496804335751172038660),(1426,9002997515050206584980),(1427,89618654216292),(1428,1040457422433755271),(1429,3800452665382795730983),(1430,22542136016913),(1431,8449581680389965119635),(1432,70126220906302428560302276),(1433,9187577554024525136041),(1434,628942758893061311116377833556),(1435,1022438075987951764),(1436,468427692459999249),(1437,9076798003793396162710),(1438,9335083944373252595860),(1439,125907236135081),(1440,906210194384796718875747663942),(1441,9003087595839921340580),(1442,9003056068993060544681),(1443,51682885287958),(1444,9002857887516893552804),(1445,30829305680793252013326340),(1446,563000536660934676),(1447,981897982156111924),(1448,1135026966690889852),(1449,1148545463832068262),(1450,32038674249289996760563716),(1451,1112492474403037348),(1452,1148544911861424294),(1453,69825095983126),(1454,563017029805056045),(1455,563000534513369133),(1456,47834259144711),(1457,68725987065941),(1458,201761591705604),(1459,16979255381),(1460,628944875140655633598753669294),(1461,1639378441399214124),(1462,17114333280),(1463,1040457422434017446),(1464,1071984268623061157),(1465,981897982156013608),(1466,1031442526463664276),(1467,1008926177124515936),(1468,262474421489161483201370275844),(1469,604184865318429938479321612437),(1470,495453140527923222),(1471,572025879535558743),(1472,563000534983155748),(1473,617050326306177060),(1474,69825901010991),(1475,8560329705974398263431),(1476,14610298741271156154444),(1477,8117526774614708363397),(1478,5838979125),(1479,1121527164602957921),(1480,6494042131851214160008),(1481,468414496642506788),(1482,1652879341253935148),(1483,572025878663061566),(1484,10847144917140509089798),(1485,69827377856572),(1486,262474119257666047147497807878),(1487,544992182982221832),(1488,238718270792957957),(1489,2576168109073682431062086114557996),(1490,6641507992001781465140),(1491,46732801130504),(1492,69218419633349396719222920),(1493,1035941177416278159),(1494,218257957249033),(1495,32039855016569795229425670),(1496,3910970977696532848644),(1497,110621398517228527652814911),(1498,1843307),(1499,9150337241971252297848),(1500,136904231075936),(1501,262472608284899501991146864644),(1502,73751411801025943365296276),(1503,1143993478645817377),(1504,21104030004188964766253810777286197294),(1505,30829305680793252013350916),(1506,125907840344228),(1507,574469467639149535459931775058),(1508,69822545518633),(1509,1112516666678870180),(1510,11207589910),(1511,16644841592),(1512,4649056922774018555943),(1513,8560226109437797523465),(1514,10804707348),(1515,38085775481295445602770983),(1516,1044941228771451043),(1517,2072696),(1518,9113637413006729183379),(1519,963883583378350223),(1520,10000015447),(1521,127007486189734),(1522,896273505350877192),(1523,631419546256495266526410383522),(1524,8412526037911579992116),(1525,2751627281),(1526,1076487319165960318),(1527,55529364168745),(1528,562979093835259945),(1529,8486511172590022500448),(1530,9371981909726180876393),(1531,8486529193585601749044),(1532,1035953269560516713),(1533,124809201172684),(1534,274854729019115365490221441030),(1535,896324634721984520),(1536,9335047913926496157736),(1537,6510272565),(1538,990910679572848773),(1539,70126147164368727669645445),(1540,1040457422299799716),(1541,8560329707623531487365),(1542,1819512527668027438),(1543,1026935627428962436),(1544,40135731519520),(1545,53331213328425),(1546,3726571094802407170056),(1547,105009669398550),(1548,53332152754193),(1549,3910970979345800421392),(1550,56630687875113),(1551,56630687899689),(1552,98966181159044),(1553,65894242622850078675615876),(1554,274854728576339464524724011047),(1555,6510272520),(1556,53332153016361),(1557,6308946002),(1558,1035953271506673769),(1559,53331481927712),(1560,6308978775),(1561,62871780490838325389951121),(1562,2150187986168168849249794175631432),(1563,53332421566496),(1564,7121271967702995574920),(1565,1026930679089143913),(1566,1035937878343884905),(1567,9371981927318366920809),(1568,8486403092796035375156),(1569,8560262142083443753095),(1570,119860794826885),(1571,4058752127208035762239),(1572,572014334193623110),(1573,139103723774005),(1574,8523595835),(1575,74357461319993474833260710),(1576,544994385696464934),(1577,1103503968993730758),(1578,1787958190533656582),(1579,9039904513996642467990),(1580,4990042282019735149658621567631559),(1581,16980295872),(1582,4990022472863264538348701790502920),(1583,17593729712135),(1584,1126035163149123747),(1585,9076811512392852299977),(1586,6510190665),(1587,1121527164602982598),(1588,140203236565127),(1589,628942759262185371816894832766),(1590,4949474987839121394242693149343949),(1591,8389042212),(1592,73751596254952032952402068),(1593,8412679167448890220630),(1594,1044962120633180246),(1595,139102583685172),(1596,262472003637472711597468532780),(1597,50583239294995),(1598,69219305176161721517637780),(1599,8117540287063797563573),(1600,75264155684696749931561094),(1601,74357239914028594649227399),(1602,74357239927539943622721671),(1603,67625804152854),(1604,70125261608051102956265608),(1605,1769943792024076292),(1606,17046683768),(1607,47833655091232),(1608,9371981927318366642217),(1609,563003284903239712),(1610,9076843046387612049615),(1611,4706091022239321729953967820284030),(1612,628943665624409599269111406601),(1613,4706086069875033720009534223843460),(1614,436896997912920086),(1615,1144032512986611838),(1617,5152299080852659236938518908313705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733367,get4 s2733367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58c59a88b70fb1 0xfb42f34b35819e 0x10bc33384770942 0x32542f34ca18c86) (w 0x32840648627094a 0x1e8c61f8ca30c86 0x14e401f8635085e 0x5fc03987be9947)) (q (w 0x115c01f8c9e994b 0x20ac31a8b35085e 0x1cc12887be994f 0xcd41f783770bf6) (w 0x143c1fb84db08e6 0x13442f381430a26 0xc243ac87670962 0x17ec54886ac9953))) (q (q (w 0xfbc1f984729957 0x1d9c2068caa995b 0xdcc53c850c995f 0x25c56f80ae94f3) (w 0x7a4121822f095a 0x32b442585e90942 0x32a453c83f71956 0x191428187590ece)) (q (w 0x14f41848b111036 0x29ec49f8ca30962 0xfc6538ca1191a 0x2cd4217845708aa) (w 0x25e3d1882b0c6a 0x2c3c1bb8ca50fb1 0x26e42398871066a 0x329c04b884918d6)))) (q (q (q (w 0x115449f83091946 0x20ac31a842f08ae 0x323453d881b166a 0x8be03989b4812f) (w 0x1f640bf82438f7e 0x26d60b1885f161e 0x1a403680b70d69 0xd7438983770e92)) (q (w 0x2fb423d8493066a 0xfdc65589b50c86 0x131c28987ff185e 0x1d6432288690286) (w 0xfc184884910e2 0x25c23e83290a7a 0x10bc53d881b191a 0x22da0ddc1bb1056))) (q (q (w 0x1efc0bf87d901b2 0x9e413687d88fff 0xb0c33c862704aa 0x2dc44a4467982c6) (w 0x179c1f983e90bf6 0x19e433d865f0cba 0x14e431a842f0f46 0x11ac41584490a7a)) (q (w 0x2e4c3df446b812e 0x32ba33cc23304a2 0x13e442543f387e6 0x1d6429e864507e6) (w 0x6ec23588490612 0x29ec40d87590ece 0xc2423e8849191a 0x6ee04b882b0652))))) (q (q (q (q (w 0x1ffa1f9c61f0199 0x58c0dd846b8b06 0x6ee6468a7b1036 0x11ae40d816308d5) (w 0x22e43df819514d5 0x144c3ec83d702fe 0xb3c61782d10a1e 0x194c0b188690286)) (q (w 0x21c433786750ca2 0x12c440d85bd0b8e 0x2cd431a8a6108d6 0x25c23e88490376) (w 0x187e4158c8d14f6 0x12e034804b0219 0x12c45b80d318a9 0x154c10f85db0e7a))) (q (q (w 0x25f423d83350aae 0x1f640a1850f09b6 0x12c4217816302fe 0x185c28e885f0486) (w 0x58c30f853f1502 0x18d4530846b1036 0x11f442481bb166a 0x20ac6468a7b012e)) (q (w 0x11f40a188488097 0x1efa0ddc82b012e 0x217c2b7822f0b3a 0x29ec40d81630c86) (w 0x2e40ab42438096 0x23bc1bb810d0052 0x1efc19a80730c92 0xff426d859d08f6)))) (q (q (q (w 0x10bc0b185130a1e 0x212453d881b0a4e 0x12c42b7809708fa 0x18d4025853b14c2) (w 0x90c0dd8b351056 0x90e0398c5c8377 0x12c2c281bb10bd 0x1f6457487be8097)) (q (w 0x3b464f81870302 0x95c5e641bb8096 0x5fc2c587d90ad2 0x12c236846f01da) (w 0x6ec42f8523012e 0x17602e867688d7 0x217c23585230b0a 0x12c237846d0376))) (q (q (w 0x190c02e404b812e 0x6ee47d881a812f 0xec22b846b88fe 0x1174042818f007e) (w 0x3b430787bf085e 0x25c1a881ba88df 0x25e07687bf08de 0x2e4c48c82c71471)) (q (w 0x12c44388b81124a 0x24fc602881b0c62 0x58c434846d06a2 0x3b44ed8855085e) (w 0x63c01d87d9012e 0x1efc042818b03ee 0x4fc056409788ba 0x12c4492850f0ece)))))) (q (q (q (q (q (w 0x11c460284db026a 0x11ac01880ed085e 0x63c0c58207012e 0xdc3df845d010a) (w 0x260a04bc64301da 0x4209ac64306ae 0x6ee60284d3099e 0x212423e8135193e)) (q (w 0x2dc204bc42f012e 0x62c1f383ef0b52 0x182c31c8c5318c6 0xec0dd845709ea) (w 0x191423e8c9f007e 0x2e0204bc097085e 0x2bcc3ec418b859e 0xd5e04b884901da))) (q (q (w 0xd5c1f3c45d0109 0x25e04b88490f7e 0x1efc22e8085031d 0x62c43843578096) (w 0x301422b84b10c62 0xec01f842f02c6 0x11fc609881a88d7 0xd5c1f387d908d6)) (q (w 0xd5e415804b0f7e 0x6ec22b84f518ad 0x6ee23e842f0076 0x28343a484f506b1) (w 0x115c26984cf01ca 0x6ec0c7863918fe 0x1e120c7c47d085e 0x58c27b87a30cce)))) (q (q (q (w 0xc2423e87bf10aa 0xd5c424818f007e 0x20ac0258c8d012e 0x63e23c884a812f) (w 0x10bc27884cf15ed 0xd5e30588a48377 0x63c1584359885e 0x10bc0dd83591622)) (q (w 0x3343a4418f807e 0x11cc23a83530c36 0x2712066c4a1094e 0x228c0ddc85f06fa) (w 0xc2442a842f02c6 0x21c426d85f886b3 0xac4305863108ea 0x10bc0c7884906b2))) (q (q (w 0x63e01f8c9f007e 0x5240eb86bd054d 0x2bc05a855f0262 0x1942c886790bf6) (w 0x1d643b3833506ee 0x2bc09980b48263 0x72c0e485688267 0x4c423d82510266)) (q (w 0x217c32180630e92 0x1d6428e851f0ece 0x10bc32281630a6a 0x4c6424803f0612) (w 0x296c1e783c7193e 0x11f440d87f70662 0xfc42a818f08fe 0x6ee0dd8854831f))))) (q (q (q (q (w 0x13dc1e783c70261 0x206c3fb833114b6 0x1e8c0dd89df0cce 0xfc184885502c6) (w 0x12c04b818f089a 0xfc64f882b191a 0x12840608b368263 0x7245068749189e)) (q (w 0x1024208803100a6 0xd4424e838b0722 0xdf423f864313be 0x114a0c7c56f0fee) (w 0x43c07680cf019a 0x28344248147021a 0xe2c20484190822 0x233c5b840cd885e))) (q (q (w 0x18e405341c983d2 0xe0c0e48191014f 0x1d9c3a480cd06a2 0x194018808300f6) (w 0x144a066c5a7085e 0x51c45b81a3087a 0x1d2405b80a70fb2 0x646424885f02c6)) (q (w 0x12c43818c0d1701 0x5f460283190fb2 0xf0410f8191003e 0x14d42998557113e) (w 0x283428f88e910e2 0x1074208885f0ece 0xd2c1a8835307ee 0xe441ca898f066a)))) (q (q (q (w 0x58c43485a7019a 0x4c40c78855085e 0x20ac646804b012e 0x33c13940cd86ca) (w 0x4fc17382fe8323 0x6842ab8369021e 0x14c0eb41c98f46 0x16441ae81ab08ee)) (q (w 0x72442f81cb8c86 0x1fc435d824f0dca 0x181412f85350626 0x170450f804310d2) (w 0xb944f14273900a 0x72436e8aa50de6 0x147c43485350626 0x1fc412781cb10be))) (q (q (w 0x201450f85c104e6 0x9fc14084b10e92 0x1f640bc8c7f01ca 0x58c067803b0322) (w 0x63c066881b085e 0x215441580970262 0x1f62066cc8d0096 0x115c25886390316)) (q (w 0x10bc0b180cd08a6 0x21c2066c82b0262 0x1712066c0cd036a 0x242c62e418b896a) (w 0x143a0c8c36906ce 0x143a0dacad7092e 0xa4c2ab418b8316 0x18241b78367021a))))))) (q (q (q (q (q (q (w 0x62c1e1849b0a26 0x241798713036a 0xc4c4fb8a5d0d6a 0x196c02381bb061a) (w 0x58c434854b0a3e 0x212423f881b08ba 0x63c42a80cd08fa 0x323402580970262)) (q (w 0x31c2023c7371056 0x1f6437286390426 0x42412b825d019e 0x62e43487a30536) (w 0x144a0dac1b50f71 0x10b41fc86090cd6 0x242e281b50e26 0x62c07789c90522))) (q (q (w 0x6cc41588691732 0x24720c5c7370db6 0x19b447b41c980d2 0x18e431887d910e2) (w 0xdbc28984b114c2 0x2d2a0e5c5330a6a 0xa6c10d827381a2 0x33c0e586050a3e)) (q (w 0x6cc0108109021a 0x44409343598392 0x93404886bd0586 0x5f414f8c2f0e92) (w 0x9c403186c90fb2 0x1b408287671392 0x3b43f8816300e2 0xacc591812a8123)))) (q (q (q (w 0x1b2417281e70a26 0x1be44e482130962 0x1f6c06b8c7108b2 0x21a43d187d90c72) (w 0x100c06c80cf0fe2 0x147c42f8091021e 0xa4416f81c9085e 0x21540c7881b06b2)) (q (w 0x11c0c5411182c6 0x14d418683130d76 0xd6407781110a66 0x11f4424845d02c6) (w 0x11fc40d81c90fe2 0x25c098818f019a 0x323402588551056 0x17144f881b48223))) (q (q (w 0x1c4c04c823b0bae 0x1bb436683f90802 0x1f6204cc73d0e6a 0x22dc23d80631422) (w 0x4140e584db0ece 0x2641bc851100e2 0x1e8c29985350322 0x10bc22e816310d2)) (q (w 0x3b423e88490366 0x217c32180091392 0x4444f186bb008e 0x33423f881b0392) (w 0x20ac04b8131031e 0x26646804b10aa 0x19404882f503ad 0x93c302852906ee))))) (q (q (q (q (w 0x16442b483350fe2 0x1f62031c51d0c86 0x4140eb88b7053e 0x12d4402409180ca) (w 0xde41fc871313aa 0x15a419a80630122 0xa5c0c98591049e 0x21a400486050a3a)) (q (w 0x1fc423e884902c6 0x11c42f86431392 0x72408889e30d76 0x63c066847f1036) (w 0x215441580970262 0xeea004cc8d0096 0x241cb839909de 0x212422e89c90e56))) (q (q (w 0x2641580cd08fa 0x206c004806d139d 0x2641580cd08fe 0x43430280cf0395) (w 0x44400482990212 0x212423f881b02c6 0x63c42a80cd08fa 0x323402580970262)) (q (w 0x9cc14d40099056 0x33c0e586050a3e 0x6cc0108109021a 0x17f442140478392) (w 0xa0416c81cb10e2 0x1f6414f824d0586 0x1c40828767116e 0x58c0ed804705ce)))) (q (q (q (w 0x2692031c7a303ee 0x100426d87670292 0x116425885130a1e 0x3643ec863918e2) (w 0xb9c031810f019e 0x7dc0ed804701da 0x10bc0b187a30012 0x11f4424847f1036)) (q (w 0x4c40c78855019a 0x20ac646804b012e 0x11f442481430fe2 0x2ef2004c82b019a) (w 0x71c0d382ff12c6 0x9343b34047853e 0x12e14f81090282 0x1aac469848f127d))) (q (q (w 0x4fc086806503ae 0x2ef4312823d05fe 0x11c02580cf050e 0x2441d80f70c8a) (w 0x18e445d8749191a 0xb9c0be882b053e 0x176a023c1790f46 0xda44d8846907c2)) (q (w 0x147c32d83c11492 0x1db439d885f0376 0x34403282b90d66 0x58c084810d0042) (w 0x20ec109885501ee 0x27fa025cc8d0012 0xb5c14f804b0286 0x12e0bf80470f46)))))) (q (q (q (q (q (w 0xe14031c433014d 0x17842b387490702 0xdf4466809b0eda 0x8f4025856f0fee) (w 0xa7c02382d705a6 0x1e8c0bf817902fa 0x23da023cc8d1056 0x21a45c6829b17ae)) (q (w 0x564438825701ee 0x20ec02387d902c6 0xb1c2db40478012 0x23dc5f880d301ba) (w 0x1f6412b829b116e 0x564438816310d2 0x19d2025c7bf01ee 0x4344e3811f0242))) (q (q (w 0x56443884871932 0x1e41c7409181ee 0x17ac2b3409786aa 0x321c14d83350326) (w 0x131c04cc66f128a 0x14fc2de80911092 0x276c40d85230646 0x21c42b78bf50b06)) (q (w 0x18e43df80f702b2 0x16f404c40cd8096 0x66c5c140999502 0x52404c885f106a) (w 0x24943b38a91083a 0x29c25884871092 0x21c421980e502a2 0x18e441d80f702b2)))) (q (q (q (w 0x176a088c3230b36 0x2df447e806b16ca 0xd0450b81bf0382 0x49e07b8c1d0336) (w 0x212204bc41d012d 0x25c3b38091124a 0x49c42f8a810b7a 0xc8c08887490086)) (q (w 0x3dc0b181870b36 0x1d7a048c6391076 0x1d9c4928849090e 0x4461aa858f012e) (w 0x119423383db1739 0x180c2df84930263 0xc7c29a8537192e 0x10c0c681110612))) (q (q (w 0x1efc0b188690016 0x163c2a5885506ca 0x124c07d81308223 0x325c30286030b7e) (w 0x2ad418f85350a6e 0x152c1b281630612 0x1944b8418b8b1e 0x1d9c20e8149016a)) (q (w 0x29c2438849124a 0x81c0c187490866 0x60e0a480b4814f 0x63e3b38a91083a) (w 0x24944248487131d 0x29c0c68031031e 0x21a42c781110316 0x215407b815910e2))))) (q (q (q (q (w 0x12c0668091006e 0x49a053c7bf1076 0x2154053885f033a 0x12c3df81630122) (w 0x206a048c83b019a 0x10c422b40a79116 0x107c20b848f141a 0x2b605680b507d6)) (q (w 0x123c50684310561 0x2c4206841f082e 0xdc018894d00a2 0x2b420b89f48163) (w 0x29c3b380b1016a 0xb02053c639006e 0x7d41438b2505ea 0x185430d848f05ae))) (q (q (w 0x15a435585e117da 0xddc1fb83350bf6 0xc24194853d046e 0x16140c280730c72) (w 0x12c404c40ad8a46 0x21c4322848f08a6 0x161441d80f702b2 0x29c05686390d56)) (q (w 0x8cc067813f0326 0x240c42f810d0382 0x206c60f80731726 0x19140b187a30122) (w 0x33402587bf01ee 0x2441580471076 0x115a004c7f1191a 0x160c5c940478866)))) (q (q (q (w 0x24610689ec8097 0x2cea04cc3b90639 0x148c40340a789e2 0x13e42f340ad8c52) (w 0xa7c12781d08163 0x4461a8875e819b 0x18e421980e508a9 0x62e27b84ac824f)) (q (w 0x63625f87910a25 0x420c7c6970f81 0x2d3a0c8c6c70696 0x67625083e90792) (w 0x25820dac4cf169d 0x3f437f41bb8962 0x3a20e3c66701fe 0x50c10441cb8016))) (q (q (w 0x7de06d804483b7 0x4444c2831f169d 0x6d2103c42f026a 0x18d411c87711156) (w 0x11f4217820717ee 0x18d46368b4e836b 0x29c0608454840f 0x302c3ba8207099e)) (q (w 0x4d431a87a5170e 0x1fe42c186430a46 0x11f40da87c51882 0x189a0dac56f085e) (w 0x30406284750952 0x32840648626818b 0x31422a8457094a 0x148c3218635085e)))))))) (q (q (q (q (q (q (q (w 0x3263218c94818b 0x179c104c5c91501 0x3140648b4f041b 0x1e945c38c0b0eea) (w 0x1f1462085830a46 0x8ee31a856f0ede 0x12741a8819d0715 0x5145208238833b)) (q (w 0x5161fb841d0ea6 0x20c3a98147021d 0x33c0a2839500ca 0x15e43d2832316ea) (w 0xc8c11c819d0f9e 0x4320a2c56f0476 0x20c3a9819d828e 0x228c07680bd00ca))) (q (q (w 0x13e45a740bd885e 0x127405e841107d2 0x5143fc8bf717d2 0x4641f984ae817b) (w 0x113422485e709f2 0x131c3374145885e 0x9ce2de823b8c9e 0x18d444d853f0fae)) (q (w 0x15dc2be81450523 0x302c3ba80fd0192 0x160c3d2856f170e 0x1fe462085230f8a) (w 0x2f9a158c0bd08fe 0xac43ec42c1927a 0x302c3ba8b450582 0x148c31a87a5170e)))) (q (q (q (w 0x31043fc85830c86 0x1dbc05e847f0f8a 0x1f2a05ec56f085e 0x2e9205ec0bd036a) (w 0x29c642845515ca 0x10bc09a8207099e 0x312053c6430c6a 0x3f40a241b5801a)) (q (w 0x11f43e58291028b 0x1f64064854b0a4e 0x1dd421786430582 0x16145a28b871816) (w 0x81e3b785230c6a 0x3143e585e70521 0x152c2938207014e 0x190c16087d90192))) (q (q (w 0x2e1c6058775085e 0x148c31a8585168a 0x5140da40a78ede 0x17242a28b4f018b) (w 0x18d43b782fb0312 0x29c2c280c90a46 0x3142f34145801a 0x1dbc0a285cb0a7e)) (q (w 0x161406485230c6a 0x70449d8376818b 0x64c3e2833500e6 0x1f644f08a471382) (w 0x1614291854b0a4e 0x12c401d8458828b 0x16f42e5891b0312 0x226c54085450fae))))) (q (q (q (q (w 0x148c2a586350a4e 0x243437041b58b0a 0x7044e6870b03f2 0x64c2e883490386) (w 0x8dc4d1856307aa 0x10c1ae807306ee 0xcb419187750f8a 0x11743e881b50612)) (q (w 0x148c321854b085e 0x1e940a280c50b0a 0x29e05e8635014e 0x11ca062c0fd0ee9) (w 0x2f41bb833512e6 0x1ad20a2c0730612 0x1f2a0dac06d00d2 0x6044ba42078286))) (q (q (w 0xfdc10385128523 0x1f2a158c5030962 0x1362158c2b10a2e 0x2a6c3a942c18792) (w 0x172c54042fb883a 0xc4e3778aa2861b 0x2d3a1a4c6a10f81 0xb21acc4f909fa)) (q (w 0xb61208149013e 0x90623988af0189 0x1a1a064c5850191 0xfe428643679766) (w 0x1a5c2f4436f89ca 0x52405943838bf6 0xe661ae8b02872f 0x1fe42c18b290f49)))) (q (q (q (w 0x14421e1c3651882 0x52405983f70286 0xe8a1f4c55d0ea6 0x278c03682f318ca) (w 0x4f41fb82df06f2 0xfae3e881490166 0x13941f58b390ea5 0xcd402184db09be)) (q (w 0xfa402f805700b6 0x15c02d83c3049e 0x94c1cb405f8f82 0xde41fb84010ea6) (w 0x1f0402f87a500e6 0x15c02d83350786 0x1ec1a784b680bf 0xd640748b10872f))) (q (q (w 0x4c23b84730c16 0x10bc23f83530016 0x11da1e1c7c501fe 0x114c305830917ca) (w 0xe621f4c42f08aa 0x6ea1f5c42f01fe 0x134c5a743f389b6 0x12841f987cb09ea)) (q (w 0x31607f80c487e7 0x1e9208bc11713b1 0x194039813304a2 0x1d643a980c507d2) (w 0xf3c195831f0f8a 0x1f2c2298309078e 0xfcc27b8359017a 0x1f5a099c9310faa)))))) (q (q (q (q (q (w 0x17c1b043c78692 0x17ec0628cad08e6 0x1f2c3ea82510b3a 0xf1c48d85bd0f8a) (w 0x5143ac87a50ea6 0x29c191832d0f8a 0xc2449887d5017a 0x17e3e582b10962)) (q (w 0x1f02053c1490f81 0xe405380b504a6 0x1d6419887530066 0x2f72053c30906ca) (w 0x3140c88475094e 0xf0c19287750482 0x4cc217876f0f8a 0x2f4158805f014e))) (q (q (w 0x24c43ea81330f96 0xdcc1fb80a680bf 0xcd406283250f8a 0x182c31a8c5308ea) (w 0x10bc184805f08aa 0x1f5409987cb017a 0x974612405f9262 0x44de8299053a)) (q (w 0x1394053c96109be 0x3b410285bf12c2 0x1f5c3e688e11236 0x18c431a84b108ea) (w 0x17c22b84530c16 0x4cc21787d10f96 0x51635587c080bf 0xcac062405f80be)))) (q (q (q (w 0x4cc305847508a6 0x316217805f1622 0x238427282d1014d 0x12c426987cb0376) (w 0x11d43eb80ed018a 0xedc588860b0c62 0x10bc3e8813300be 0x1f4407680a680bf)) (q (w 0x190c5d187ce818b 0x279c26d80c508ea 0xb24168850f14ee 0x1f5c327814311c2) (w 0x12c426984d70f96 0x3161db842f0fa2 0x262c2e1851f1439 0x190c4de842d0f9e))) (q (q (w 0x1c3c000873701de 0x137c51880a708ea 0x246c4b0820509b6 0x10bc21d845d0fa2) (w 0xedc099c4c711c2 0x50c53b41bb8f96 0x1f2c32781bb0483 0x4c0c541bb878e)) (q (w 0xe943b7803d01d2 0xd5c228403d86ca 0x6ec062805f007a 0xd5c455403d885e) (w 0x1f120c5c42f0376 0x5ba01ec18b007a 0x33c5ea80c5082a 0x31602f803d01da))))) (q (q (q (q (w 0x3b40628aeb0f95 0xf602f80cf007a 0x1c4a062c0130395 0x30bc0c5c06d1392) (w 0x2d3c0c883d30f8a 0x6ee0a1876f0fa2 0x139448d83bd0265 0x21ec2878aed0fae)) (q (w 0x11cc0dd83ad0962 0x33c084810f01da 0xf40a189e700be 0x11441d984ae8267) (w 0x18540dd81330397 0x1dbc23984750c16 0x43c4f3803d085e 0x33c0a1810901da))) (q (q (w 0xf41ac805f018a 0xf40a287ca807b 0x14445d68a3e807b 0x50c0848c2f021e) (w 0x1f2c23f87c50fa2 0x12ba02fc03d08fa 0x62c08741338c1a 0x1f440a189e70212)) (q (w 0x1f2c02f83f907fa 0xf423f87c508fa 0x62e51f8a6c80bf 0x1a40688c2f0d6a) (w 0x1f440a18021021a 0x1f2c02f847f0f8a 0x2762034c03d08fa 0x272451f41bb8232)))) (q (q (q (w 0x40c08284030fa2 0x11f43e5805f00d2 0x1f1424087d5017a 0x2982158c03d08fe) (w 0x1ad4318804d13ba 0x17e453684b10fae 0x11fc3e287d10a1e 0x1f5423e87cb017a)) (q (w 0x35c158803d0902 0x40c08280b9019e 0x322a01ec05f00d2 0x8c45b405f81ba) (w 0x262034c26701ba 0x80c2978a5f1542 0x152c2b940bd8056 0x266c1118b9484cf))) (q (q (w 0x139c571887506ce 0x9418c42b18c9e 0xd7c1f68a0686af 0xd8621c88d686b3) (w 0x26321d9c43911cd 0x1cc58043c38c6e 0xfce331898087d3 0x105631b81850b99)) (q (w 0x2be050840b015d 0x102e31a85e70a7d 0x105e21880c508ad 0xc6e21284b90635) (w 0xc3631a83230619 0x1bd417282b3017d 0x2e6428986d9020e 0x3e410d899706d6))))))) (q (q (q (q (q (q (w 0x2fe4eb84e3142e 0x1ad207cc0d90ef1 0x2f9a083ca751432 0xcf2216c61d0cc6) (w 0x163c4d0433d8c0e 0x10f631a8ae08873 0x1c5a224c0f70539 0x11ae43a844d8446)) (q (w 0xfd402c822b123d 0x18e445d40598ace 0x45e132811688db 0x267a132c6371405) (w 0x121c455446f81ce 0x125e2c289ba88ef 0x243a24dc4351909 0x163c04b44a98c52))) (q (q (w 0x4462418110812f 0x71a256c42f18f9 0x18741f941c78c86 0x12e62d789d287e7) (w 0x2da21dac3b515a9 0x15d40ff43cd879a 0x13be19b8c9c83ff 0x96a117c57b045d)) (q (w 0x18dc13d425b81a6 0x20642bb885c84f7 0x21742b888528a53 0x1c8c04d80cc8a7b) (w 0x26e29183c302fe 0xa322afc3210411 0x89e2fd8565044e 0xa36429857f0f79)))) (q (q (q (w 0x1aac5b3845b0fdd 0x20642c187bc8ae7 0x16a635587dc8aeb 0xb345cd820311ed) (w 0x261419083b48b8b 0xed62a581110192 0x2222e6c1e91351 0x1f82009c00d0026)) (q (w 0x6fa2ebc7df0ae6 0xabc54541bf949a 0x5c1ad8496855f 0x125e31d85230952) (w 0x89a254c7fd0bf5 0x158c0c3817f065e 0x2a0417885230c86 0x4c2113c6370b0a))) (q (q (w 0xa8c599413181ee 0x17a61ed8814865f 0x187e08f812111c1 0x18a61ec83d70e2d) (w 0x1ef2126c29f0499 0x88c2ac465382b2 0x2641bb45598436 0x3164629409986f2)) (q (w 0x19ae07b88388ccf 0x220a33cc32d0959 0x278a363c5790336 0x1abc12e80bb056a) (w 0x80c29886d10d72 0x147c4e28a69004e 0x10c426787248407 0x1b2612281d0856b))))) (q (q (q (q (w 0x1b22366c5eb0d15 0x1b2614f817f0e46 0x43436dc1470ec9 0x229a376c0650106) (w 0x312427186ef8aa2 0x50c01046f581ee 0x1c0e17286f30d66 0x1bcc23386590f41)) (q (w 0xa3c38182e50856 0x1b2a147c1a101ee 0x196607b888f09c6 0x1c0a147c4dd051d) (w 0xd0c07b828f13ae 0x2712147c6f50342 0x214c28f853316d6 0x19439b81cf02fe))) (q (q (w 0x50c586810d0fb6 0x91447b87d7053e 0xa3c15581df055a 0xd0c07b879f0326) (w 0x97438141df8f7a 0x295414d8a1709c6 0x3dc0ef8b7d0446 0x2f1a0efc6590686)) (q (w 0x12f435a88191712 0x3d40328371004a 0x424087844101e2 0x108c43288c50612) (w 0x117421d848d0ade 0x3c62b98847024a 0x1341ea84b314e1 0xeec28888770a1e)))) (q (q (q (w 0x211c211886508c6 0x1b4a026c0df0ae6 0x1fac086896906da 0x10fc09284230b72) (w 0x35402684e109ba 0x108c43280f101be 0x211c0a18573108e 0x256c423404d8ae6)) (q (w 0xc8464440d58ae6 0x159c02d823081bf 0x2e42078c585035a 0x1c1c43840f58492) (w 0xe1441c88471382 0x3945978b75090e 0x15bc03f87470312 0xc8c04b830d1812))) (q (q (w 0x15e442e8575051a 0x244c43841258f7a 0x1294131843d0c7e 0xc9c5088ac50e8e) (w 0xcd419185230f3e 0x300c3eb428f8862 0xd3441c8b51051e 0xe5428d838f08fe)) (q (w 0xc8c2af8097024a 0xa342b7843b0c6a 0x15e442e857f0b06 0x25e3de8575083a) (w 0x190c27c805d08f5 0x37c5a8805d886a 0x37e29180c906a2 0x190c06f80790ced)))))) (q (q (q (q (q (w 0x20a4026883906a2 0x15d42b78645012e 0x1ef42bc885d0a46 0x3064423404d851a) (w 0x1ef402687650832 0x30643b240798aea 0x2d42026c7bd009a 0x211c15a84871662)) (q (w 0xc8c2af8079009a 0x15bc06a88290c6a 0x15e442e8575051a 0x10441c7404d8f7a) (w 0x15402e8b510642 0x2dbc1a8805d8cee 0x15bc29186430192 0x2174146804d1072))) (q (q (w 0x1362ba87bd0af2 0x2dbc064864300b9 0x136c5a3405d8a46 0x10242ef80590326) (w 0x1c1c423405997c6 0x3dc02c8b51056a 0x35441486350abe 0x2704438805d1072)) (q (w 0xa3c57987d680b3 0x2d4407b82b5108e 0x35441486350abe 0xd441a683551072) (w 0x1834544405980b2 0x1e6353886c80bb 0x158204bc3290829 0x130c33740df8fb6)))) (q (q (q (w 0xa362b88a68824b 0x7da147c58d0ced 0x235408741f78286 0x2c7c5cd42ab8212) (w 0x474470430d8b82 0x138c25a849f0a1e 0xdc6271846a86db 0xf40c7c18f0fb1)) (q (w 0xf562da87448777 0x1b8c0da886b06f1 0x10562ed873b0e7a 0xd5a211c6df1001) (w 0x29244e882ab0e0a 0x16fc26444359432 0x118e301816c887f 0x2522235c61f0219))) (q (q (w 0x1844333424b8496 0x2c1401888e4891b 0x6d4086449f8c42 0x1c443a18366894b) (w 0x12ce31a82f086cf 0x242225ec4c715d9 0x845bc44c98962 0x130c4f2850c8a37)) (q (w 0x107404184b68ac3 0x15d626087c6896f 0x16d6129841d141d 0x29a2dcc11f0889) (w 0x258426f87131392 0x137c4c48ab30fa2 0x12fc3e8896109ca 0x50c0c640a78f8e))))) (q (q (q (q (w 0x19bc10280a70bb7 0x1f1c25f864f0ce6 0x1a5c3ec86a10fae 0x2a542ab46118f96) (w 0x181c21086030536 0x184630887c08c3f 0x23ca32cc9070f9d 0x138c48986470bd2)) (q (w 0x15843e88b7f06e2 0x193c01e87c909c6 0x1e9401e87c906da 0x63e30887cb031e) (w 0xdb663b803d125d 0x18441b6818f0fad 0xf438387c8831f 0xdb60c785a70f96))) (q (q (w 0x15362a686f5168d 0x138c1b687cf01ee 0xdb63e5803d0f92 0xb8c45c811d0635) (w 0x1c5c43a850d07b2 0x1f442878561189a 0x236c25f891b040a 0xf042dc411d8c9e)) (q (w 0x8143e88001031a 0x193c46d84bf1236 0x47608e84e509be 0x93c2fd83f705f5) (w 0x169c0c787cb0f82 0x26f42e8891b0b7a 0xdb43e384bf023a 0x1f2c0c783490fae)))) (q (q (q (w 0x246c10280a6823b 0x176c3278673007a 0xf1c3e5803d0f8e 0xf601e87cb0aea) (w 0x1c1a053cb2b10e5 0x29c0c787cf0b22 0x1f5c08e87c510ea 0xf43e484e318ee)) (q (w 0x1c1c62040a78f96 0xf43e480a70ade 0x24c43ea87cb023a 0xd0432c87c4807b) (w 0x11a40c98335066e 0x1f6427080f714aa 0x251a053c7cb007a 0x1b141798075017e))) (q (q (w 0x3dc08682b90042 0xff406886c080eb 0x6cc3e880750746 0x42456d80a7031e) (w 0x3dc08682b90042 0x117463b87d70f96 0x1d41ff8a7080eb 0x43408480210572)) (q (w 0x3dc05387d115b6 0x117463b87d70f96 0x1f2c57687cb0286 0x117463b87d7098e) (w 0xf434740758f96 0xf45b187d6807b 0x1f243e583bb0f8e 0x2dba053c7c100ea))))))))) (q (q (q (q (q (q (q (q (w 0xf5c0fb40bf8326 0x12fc103818d142a 0xeec01e87c70fae 0x1f243e587d10f82) (w 0x6c201ec0a700ea 0x51401e407580aa 0x3dc4908a54807b 0x4761f88baa814f)) (q (w 0x6fa0a2c97b05ad 0xb5c01e418d832a 0x6c616c803c831f 0x2d320dfc3bf1255) (w 0x1a2a0fbc4cb01b6 0x1742e888710c36 0x136c3618c490512 0x221419d80cf05be))) (q (q (w 0x21744e389eb1332 0x16842c580651032 0xa7c07b86c9039e 0x1e7c391824502fe) (w 0x3940d38746840f 0xa1414487f5130e 0x81c0c9829b04aa 0xa7c0ac80f70c72)) (q (w 0x39457f420782fe 0x1b240ec80550e8e 0x914103856f08de 0x5643cf817f0e46) (w 0x11b45164207853e 0x1e7c31c82d718e2 0xe0402342d9853e 0x159c3a38a11070a)))) (q (q (q (w 0x1db40d485e10102 0x1fec12788cd05b2 0x1e7c31c856f0a7a 0x5043b24047853e) (w 0x230c0328083021a 0xb5c5a442fb8b2e 0x58c0e7823d048a 0x11c42381df0dda)) (q (w 0x6cc07b8207135e 0xa7c0ac879f0c72 0x10520e7c15910ba 0x265c1f086810852) (w 0x22b44bc846908ce 0xcec07b827d0342 0x21740e788190a52 0x211a0e7c15910ca))) (q (q (w 0x56443884e30d56 0x1d940a0888883bf 0xb5c63882ed019e 0x5643cf829f0c72) (w 0x6ac0d482d8848b 0x9340ef8c1684fb 0x4240a08765048a 0x3dc16b8c71019e)) (q (w 0x9160ac879f0c72 0x35c40c806d138d 0x275c0278b4b05f6 0xa7c0d9846914aa) (w 0x2f7a027c0f70a96 0x10b41f983f10b2e 0xbac2f2868b0462 0x13c26d81df0c7e))))) (q (q (q (q (w 0x7a40f78213047a 0x1e7c22e827d048a 0x29c365404f82b2 0x64c42e804716fa) (w 0x13c0e7815901ee 0x3945164047840e 0x73e0a18648809f 0x11f423f88471032)) (q (w 0x240c40c41df819e 0x20e45868847090e 0xb9a0efc0cf03be 0x1d9404e841b029e) (w 0x240c0a080651032 0x2c344238889138e 0x784423414f8f3e 0x42403981431032))) (q (q (w 0x8bc40c41e98216 0x614042884703c2 0xb9c16b828502c6 0x53c41c879f05d2) (w 0x20e4217839910ba 0x33c02781df029e 0x82c17341ef8c72 0x20e2103c79f0c72)) (q (w 0x7bc0a780ed03d2 0x1ef410380cf009e 0x5c04b8084829f 0xb9c27b8915108e) (w 0x2c4c0f480ed1616 0x11743cf80cf03be 0x211c27b88e2812f 0xa0c0c281df810a)))) (q (q (q (w 0x1e7c17482e705ae 0x25c07f81ef88ba 0x25c58e8838812f 0x7bc41c409785be) (w 0xb7c14c80ed01ee 0x188c3128097009e 0x1ef40a7861b04aa 0x77c2c2846e812f)) (q (w 0x3dc0cd883910ba 0x53e14c829701da 0x441bb84f51489 0x115422b84cf0612) (w 0x211c039847d0c26 0x117454e80851032 0x77e312861b0c72 0x248c4c383350ad9))) (q (q (w 0x225c1848aef1032 0x1454027863908ae 0x1d920f7c4cf0022 0x8dc44583f7005a) (w 0x121c18489871032 0x7bc57284590efa 0x11620f7c04f0c72 0x18e40f784d30656)) (q (w 0x104c0c141ef809e 0x2c4404a848f00fe 0x92431286450c72 0x2ac204ac2610f3e) (w 0xacc08a42078f3e 0x1fc020808b0256 0x1060a18457091e 0x10413a83251031)))))) (q (q (q (q (q (w 0x34424986b50d9e 0x9e4586814309b2 0x18e425882070586 0x53c00f82610c8a) (w 0x24943b2825501f6 0x3dc30d8625108e 0x1c3422c40419072 0x1d9404a804115ca)) (q (w 0x21740f78847124a 0x3dc14d81930336 0x18e442981df1072 0x98c3a382550c8a) (w 0x13c30d86230c4a 0x11bc2f782648083 0x188c13187470082 0x211c1f3848e8083))) (q (q (w 0x136203fc5150c8a 0x2561c683c9080e 0x1cc086813f0275 0xcd426d80951032) (w 0x40407b895908ca 0x128c22380cb1072 0x10d204ac421085e 0x32e29a85330782)) (q (w 0x32c301851f0da5 0x2c340a180d1021a 0x121c41c884701ee 0x115c03f836508fe) (w 0xc401f8853012a 0x10ec006801f1356 0xa240b1828705a6 0x3631c804f0082)))) (q (q (q (w 0x1124172825d0535 0x119436984e30336 0x16200fc06b01ee 0x117c00f407f8b12) (w 0x2563ed8a550df2 0xd0c60e810d0212 0x3dc03f885d0336 0x2dd442388390286)) (q (w 0x1ef41b2814d090e 0x2a640e040b7816e 0xb4c321843d0b46 0x18e41448163050e) (w 0x512080c81900e6 0x50442387650a2e 0x4343cf813f0286 0x2174080883901ee))) (q (q (w 0x20640098073045e 0x1d1c5618433016e 0x84c1448163001a 0x25c0208287130e) (w 0x18e402787bd009a 0x50407a8764801b 0x179a07ac79f027e 0x20e408c86431612)) (q (w 0x43407680f70d7a 0x244117885d01ea 0x2064009853b0a72 0x1d1c21980b708b2) (w 0xa240b182d31356 0x10414389870426 0x13c3de804d012e 0x432009c00d0c72))))) (q (q (q (q (w 0xfc07a8a610cd6 0x4c3ca8ac3006e 0xa1c4c382d30512 0x1ef402680970082) (w 0x4e0068639009e 0x3443ed86f9003d 0x108441c80f70212 0x211c22c8a610286)) (q (w 0x19c40c8789156a 0x82c144801300e6 0x10414389870426 0x13c3de804d012e) (w 0x5a006c00d0c72 0x4f2009c49b1906 0x3b444e80a309ee 0xa244c380cf03d2))) (q (q (w 0x20641178163050a 0x186c321885d03c2 0x140c04b87bd0c72 0x13dc589401f801a) (w 0x10bc006847d003e 0x11fc1918316803f 0x50c324881906a6 0x11744238085019e)) (q (w 0xfe201818a806f 0x190423d83350131 0x1c1401f887114ca 0x192406b89c905e6) (w 0x10c432843b0286 0x20640398527085e 0x211c042803716ea 0x25c407780ed08ba)))) (q (q (q (w 0xdc5ba881900e6 0x117400f8847010a 0x7e006804d0f7a 0x42411180d10129) (w 0x30742248b7d021a 0x50c64780f70336 0x6dc0654037908e 0x954020c6030536)) (q (w 0x33c0688ac30da6 0x214c086810900d6 0x206401b885d00fe 0x1ef44238143191e) (w 0x10ec35580f7009a 0x34021800b0c72 0x108a006c01f1072 0x16141e1401f8052))) (q (q (w 0x2dd404240298a46 0x26bc01b409188ba 0xada01bc8390686 0x25632b825d05c2) (w 0x10204bc33d01f5 0x1ac06886d30c0e 0x1fc429810d0212 0x211c0a18c8f1032)) (q (w 0xdc07b885d0d56 0x1343de843b1072 0x8e455f804e806f 0x211c042809108fe) (w 0x272413a404188ba 0x50c01f864901ae 0x2064365803f80e6 0x219442381430082))))))) (q (q (q (q (q (q (w 0x4740278b748083 0xbd409e405b80b6 0x238c239864300b6 0x19e202dc4f708fa) (w 0x3f407f8747009e 0x8cc057405b80b6 0x21740a08b9f0eca 0x289c0398135021a)) (q (w 0x206426780330072 0x2a74572896f1622 0x3f407f8747009e 0x11f4217863901da) (w 0xcd44fd885c8073 0xe447184730c86 0x11f427b805b10a6 0x1343de80370082))) (q (q (w 0xbf40064037801a 0x20a201bc079006e 0xb7401e40398982 0x49c57287408083) (w 0x209461a404d8c72 0x354414405b89c6 0x2acc52c407f9072 0x4140e04091897e)) (q (w 0x3bc0798995116e 0x66c4808ae905c2 0x138c37a8a54815f 0x68410b8224816f) (w 0x32e171821d0baa 0x89207ac0691391 0x8742ea81a1121a 0x17a423440fb85c6)))) (q (q (q (w 0x47626982208203 0x1aa2095c34f0715 0x109401283b901e6 0x424289810f084e) (w 0x36c4ab88a912be 0x23b2012c1430982 0x4ee44c82cf098e 0x5362c7835112cd)) (q (w 0x4720a7c4cb1211 0x11c006411d890e 0x2382006c83900fe 0x26f2023c8751396) (w 0xbc1d5407f8ba2 0x7a60ac883083bf 0xd5a0f7c1591059 0x81e32d89c50782))) (q (q (w 0x1d3a105c3b30035 0xf2109c6650946 0x1884451421d810a 0x20640ea880a8443) (w 0x89627185f883ab 0x8ce316863b1575 0x320402a85ed0725 0xcba11cc52312fe)) (q (w 0x394145423d8c5a 0x1374564424584c6 0x2d9c22d80d48493 0x2b3c0bf8b42849b) (w 0x1acc546425d8a46 0x9e60c98a9684cb 0x88624282211579 0x164c13ec707126d))))) (q (q (q (q (w 0x178410581f4850b 0x98c1f780290abe 0x18b431d874b1902 0x164c29183270f06) (w 0x82c1aa82388417 0xa143d78085159e 0x82e01e8593047a 0xa8411cc6a50fc5)) (q (w 0x18ec31685930c96 0x532105c03d0416 0x3f427c8757188a 0x2af4310847101fe) (w 0x536110863b06a2 0xa84110c0850f4d 0x117431685930c96 0xa1631d823d15a6))) (q (q (w 0x82c14286a50299 0x308a0a6c03d047a 0x244c4d0420b8022 0xcd418187570e96) (w 0x192c15087e2850b 0x17ac52b80848543 0x1634002856508ba 0x1cb41838303035e)) (q (w 0x1611e863b0eae 0x2e3c042c9591059 0x1884217835f07de 0xcd400287690842) (w 0x18841474005824e 0x1411e863b0ed2 0x6bc183828e835f 0x49c11e863b000a)))) (q (q (q (w 0x163431d82a0800b 0x9f463941af8c5a 0xfac2c681af047a 0x9fc5a141af800a) (w 0x18ec316864b08aa 0x179c24b428f8a46 0x9fc05642a18bbe 0x10c415040ad88a6)) (q (w 0x16340d78c67051e 0x179c05642a1800a 0x256463940ad9326 0xd6c21880ad010a) (w 0xa8419a800506ba 0x1592042c23d0842 0x6bc2918587051e 0x141508061010a))) (q (q (w 0x53401e86a50c76 0x216119803c800b 0x102c0fa82770425 0x17842f58a5705e2) (w 0xa4291858d0c5a 0x2b456787e2815b 0x1c1c11040ad8dd2 0x1a4449c80ad0fc6)) (q (w 0x1a94042858d0d36 0xf411e80050d4e 0x2161f082be800b 0x1f72056c6a70471) (w 0x2b43d387df1222 0x1f820d7c23d0d4e 0x5340d742138e0e 0x2d4a002c005007a)))))) (q (q (q (q (q (w 0x12243f1414d8326 0x2b4316825c835f 0x82a110c595007a 0x23ec056420b802e) (w 0x6d4590423381ee 0x2b40a1854b0006 0x30bc3db87130db2 0x3dc11984ef186e)) (q (w 0x1a9c3f080ad0286 0x1cc4d987de8467 0x8cc24080ad0d4e 0x1a9c3d34233800a) (w 0x13044a942338466 0x120410942398fca 0x1a4449c82390fbe 0x2b435380050442))) (q (q (w 0x1f82109c2330b2a 0x1f742c6848504fa 0x84c05680050d4e 0x2b627c8b76800b) (w 0x2b9425780c30601 0x1a9c3ee421388a2 0x1ac458780048443 0x34c08440058d36)) (q (w 0x8e616786708467 0x11d211ec2a30079 0x1d0212ec43701fa 0x2aba07fc0fd01fe) (w 0x1f4c1b1424b8496 0x9f634b87be84ef 0x2f42147c7b70049 0x140427d42a196be)))) (q (q (q (w 0xace255803c8547 0x22a4260884f0089 0x1eb41e987b701b6 0x1ec2022c6ab0f62) (w 0x1e4a15bc6ab0286 0x11216bc771093a 0x1a9c3dd82d7056e 0xade2fc8652808b)) (q (w 0x19f402287af11a2 0x11613e86ab0f62 0x136c15b42d789fa 0x1ec416b87af008a) (w 0x2dc47940458d56 0x138c32785610f6e 0x9f4329837116fe 0x2dc07b8248816f))) (q (q (w 0x11cc07e872c816f 0xade23f8a9d115e 0x1edc15b80250f59 0x2dc3d784fd0696) (w 0x1aac3d883d3008a 0x3b423f8472856f 0xf40128af30f5a 0x13f41a587b7056e)) (q (w 0xf4c02280b70f5e 0x1ec2022c6ab0f62 0x22e205bc6ab051e 0x23441b885611336) (w 0x81433e87b70f5e 0x9f4327866f0ce6 0xade0008874851f 0x147c55382c91315))))) (q (q (q (q (w 0x136c24e87b50f26 0x1b8c2938709056e 0x1eec1b287b71312 0x1174102827d0d4e) (w 0x292a15bc0b70f5a 0x2b3430b803b1842 0x166c5ba853f0a86 0x1ecc45786350646)) (q (w 0xadc2b085bf09b6 0x2dc3d6828f08fe 0x1ec433785bd0ce6 0xa3e13e864f0d56) (w 0x1b7438e81470739 0x143c286899b0446 0x1edc26f88c70e2e 0x19bc339820506ca))) (q (q (w 0x9f432786ab0f62 0x18a4272850c856f 0x1aac3d882b7051e 0x1aac3d884c704fa) (w 0x13e44578212851f 0x27f42028b730cba 0x18c43d7842f08fe 0x1dac3de86531802)) (q (w 0x11405b828f0f5a 0x2de07e8472808b 0xd9a109cac10f79 0x1e9a147c3f90a0a) (w 0x98c01e42b7808a 0xb5e25a850e84c7 0x2192106c6350419 0x15dc62442d982b2)))) (q (q (q (w 0x9fc0eb42dd8676 0x132c096427f83a6 0x5e60bc803c825b 0xf2144c2890079) (w 0xb4c01e4287850e 0xa2e145803c85a7 0x3a2141c2830079 0x21f401e40e984d2)) (q (w 0x396072803c85cb 0xf2073c0e70079 0x18e401e42eb8c5a 0xbc631b803c85db) (w 0xf214fc29f0079 0x98401e417d82fa 0xb5616a803c84c3 0xf20bfc17f0079))) (q (q (w 0x61c01e4185830a 0xa9e13482a6830f 0xf20c4c2690311 0xb6c01e42818502) (w 0xbd64ce803c85b7 0xf217dc6330079 0x1af401e42fd912e 0xc6e1348b04862f)) (q (w 0xf2197ca9d0079 0x284401e433d86fe 0xd265c5803c8687 0xf21a7cb570079) (w 0x22d401e43559752 0xc9e193803c86af 0xf213dc27b0079 0x9a4610435b88de)))))))) (q (q (q (q (q (q (w 0x49e093803c86bb 0xf21b3cc7f0079 0x18c01e40cd819a 0xdb6236803c80c7) (w 0xf21bfcac50079 0x9a420b409b8136 0x31613480c48703 0xf2113c2270079)) (q (w 0x9a424f405d80ba 0x136026803c870b 0xf2006c00d0079 0x91401e4145828a) (w 0x13e027803c848b 0x7521ccc2691935 0xdc01e41d584d2 0xa6014803c806f))) (q (q (w 0x216201ec27f0079 0x21443a426981e6 0xde2042c64f0d0a 0xafa13fc6290bd2) (w 0x1c407c437995ba 0xa6c5e48bb0873b 0x3745d043b384ae 0x240417083b28773)) (q (w 0x189a0b2c16902ca 0xa2a0b4c66304c2 0xb40c743b38586 0xeee3208820805b) (w 0x9c40d0802302e9 0xf420bac2570536 0xbc01a83950bde 0xd9c27b88e306ba)))) (q (q (q (w 0xc7c21784770c16 0xd608e8483081e 0x4bc57281330021 0x120c63188e306ba) (w 0x6a08ec035085e 0x11e423980190396 0x1854572835d01d2 0xd421784830c16)) (q (w 0x47608e8af8825f 0x4bc099c6ab0099 0x13dc0f0842f0906 0x7842418132825f) (w 0x13dc097811d085e 0x2c3c3a3411d8906 0xbb42298325080a 0x47422a860b0026))) (q (q (w 0x4e2418035085e 0x13c459d80c7095d 0x183463180130036 0xd408e84550c16) (w 0x11e2009c42f0906 0x134c267801b01fa 0x2b7c0ef40358026 0x1dca063c44f071a)) (q (w 0x22541d5411d8d56 0xd2c629842f018e 0x106427a81e1023a 0xd62418013006a) (w 0x134c01a86ab1409 0x1f7a009c013099e 0x1b5c23440358d56 0x29c5be40c7968e))))) (q (q (q (q (w 0x31a097c19b014f 0x4ce07b86fb0d02 0x71a06acb6701a9 0x1fba0e3c47d0ee6) (w 0x71e0e388ff161e 0x72e26984cf1409 0x2c4c0e581c70099 0x10bc23e813509ee)) (q (w 0x166c29f404d8c86 0x62209ac3210b92 0x5fc2a14189841e 0x95414441c78b42) (w 0x77e1e683328397 0x83e10f82231201 0x95616282cb1761 0xfa165c6970fc1))) (q (q (w 0x4fc13b403f8b06 0x171c20542778a26 0x1d92190c4d917f6 0x3e43ae433381f2) (w 0x19409d833281f3 0x102419084d101f2 0x1941e48419083a 0x166c19183910716)) (q (w 0x27f4474832081f3 0xcce3b8859b0646 0xc8c06c814311b1 0x7ba1a5c4b10b36) (w 0x58c637438d89aa 0x1ba41b18c09077f 0xd2c1c680f9108e 0xf0e28c8138871b)))) (q (q (q (w 0x30c00d83ed07e2 0x2c1c01880e906ba 0x166c19186191796 0xf1e1a284d3056a) (w 0x2bec018801b0605 0xc60b085231812 0x2cbc06180c10785 0xfc455b81610606)) (q (w 0x134c1e3803106c6 0x3e41c68345056a 0xbc1c28b068063 0xc4017c3230102) (w 0xc62cd838d068a 0x14fc32785bd0471 0x292c44886171092 0x4c21783230c6a))) (q (q (w 0x13641df8bc48187 0xbc1ae80c30942 0xccc4238b750b36 0xbe1a580310026) (w 0x3065ba80c10185 0x3041d8803b15cd 0xbc1ca82c10942 0x2dd40098333108e)) (q (w 0xc8c0b0834b0062 0xd1426c402f8b36 0xe64310807b026a 0x3141c08b07167a) (w 0xc8c31a802f0016 0x301c074402f8b36 0x114422986210866 0x166c1918635005e)))))) (q (w 0xc142048396805f 0x584219820b0636 0x4aa018c59b0646 0xc8201dc0170812) (w 0xc141c583670832 0x58418183a70756 0xc8c01780630b36 0x183)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,38387305887874955239481388),(1,1324114371378741267),(2,2040039),(3,1351733),(4,139649050722388),(6,76170222711481077169332276),(8,119860593524869),(9,123709488275657),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(15,262470492258846274375459053589),(16,2147663877),(18,7114334293),(20,127008962355252),(22,62871669760841433385934900),(23,1031443076219478069),(24,567042432309136510279140540469),(26,15101231188),(27,9298118385984391315508),(28,1135023662652203101),(29,70125741290954312686010503),(30,70124191552762044386181172),(31,4686017988557764370473),(32,9408969986663806828596),(34,110513871978536),(35,477900472245833618766617624668),(36,999917878962077875),(37,544975690307805220),(38,1040455223410860224),(39,9298118361792853803060),(44,76170886965429260732661884),(45,21104029996760115457125443911306281032),(46,1130504672546816052),(47,216057591799814),(49,972894630654926900),(52,3557031941),(58,126455515504777),(60,138551418126456),(63,131400163369022),(66,314474552821491685660534865982),(72,309517050082244055185573969926),(74,69823015378970),(75,47833655091207),(76,802216581217963555740656402436),(77,8560329707622189310004),(83,4685941425714160254998),(85,8523702366),(86,8265145765950108827744),(87,4685950433464244674601),(88,8449613206687674122437),(91,999917878962077843),(94,490938544308133925),(95,1040457422434017319),(96,69219046926248288606797956),(99,8560329651540451844118),(100,127008962699471),(101,572014334193319983),(102,8560158537849188417588),(106,8322211925),(111,222653252263942),(113,55528894382085),(114,117107988783156),(115,117107988668468),(116,81923415244853),(120,71939609694261269792940167),(122,218256615145495),(125,69825900986415),(127,118210386124932),(128,4686035996358533046294),(131,1787976883573620754),(136,1040455223410761924),(139,118210050556051),(142,1843363),(146,563017030879158349),(147,990910679572701236),(150,4612068857383210876940),(151,4685941425714160279574),(152,262474119257706582842947469318),(153,1044962115666698327),(154,1099004218328064201),(157,8389402677),(162,515041393987113531188221902900),(166,1148545463832068135),(167,130300651741269),(168,8449599694789079015572),(169,563003285440184340),(170,626468994877572400713565511733),(171,30226244885681618611650564),(172,2072663),(176,125908377215139),(178,4685950405422537293861),(180,77078097897519442973646900),(182,454917443333464069),(183,8302025743299115614368),(185,10773132750418941878293),(186,17614360279944850675042629406980997129),(187,722988418703555085364703068164),(188,95119098552372),(190,92919806599220),(191,125905424130100),(193,7674714826158011154568),(194,125905692565556),(195,125905155432500),(196,1067445481737584693),(197,119688342092277902438113312),(198,468401852191678500),(199,869298643609600052),(200,8043748802220925706402),(206,53327790481416),(210,459414994304696340),(215,1121515618522628192),(216,139101174472756),(218,218257957208073),(220,932341890627543180),(221,986406527840714899),(223,68727664648261),(227,8707894637619649519668),(228,4899209223),(229,9002839860471583375411),(231,53331213230100),(234,8523359642333554999349),(237,69825498677335),(238,2679109),(239,5152306513027400002140378831896708),(240,123709488177287),(243,4649056922774018572332),(244,139103657705574),(245,68723436593188),(247,139103255052384),(248,38387305703209776183558160),(249,572024229798355023),(250,102266259734690),(251,8389304380),(254,9076870068535266394199),(255,463926289976598566),(257,17614380569795091068424546575303483398),(259,6571800324508520073554724399644681),(260,1099005318041018564),(261,981900731069595794),(262,8523427206229543993549),(263,7449518127),(264,463918595274473513),(265,11275305000),(267,57181517258799),(270,1026874047126208553),(272,16711745608),(274,69827377766487),(275,71939794170730649237487668),(279,56629748113444),(281,29139205799955),(282,981902380337037398),(283,468418346611146793),(285,69827377856609),(286,136901614182452),(288,69827176439887),(289,4990022472863264538348701790576672),(290,9002970478055991173172),(292,53332421566486),(293,62871005538427247334113413),(294,712789),(298,3910984492343839875076),(301,3557064723),(302,1108007568621101203),(304,12550823988),(305,12013690932),(306,30830781591473526803578884),(307,311992023466418580665611681865),(308,2751627271),(309,68725584339012),(313,130300651741281),(314,40134926139414),(315,4665503918902459210591946941366352),(316,70126220933327874010824743),(317,41543364908085969758207428724790698036),(318,106114147401768),(319,4686036001855554265096),(320,103914923008052),(321,846777896022474804),(322,574474001959604417141375287428),(323,9002857885867223187508),(324,9002839868169239298100),(325,9002857882567748780084),(326,544994935452770372),(327,21103969149531304502127684517634867273),(328,8449626716386238996613),(335,106115288604724),(336,2555893127109860522943629316472871),(337,1148540514217558056),(339,136352328261685),(341,1842020079102066708),(343,4094124054),(344,2576175536713881254364135654137900),(345,9002857885867223064628),(346,1031448024424554697),(347,13490257960),(348,5838544903),(349,76774980764684476340158606),(350,9076897086833086128283),(351,32040076422541273759072332),(357,17114513494),(361,106115557187636),(362,139100906020916),(363,563003286044237856),(364,8322375767),(365,1139514621251829812),(366,572023680042459209),(370,1103494072113332276),(371,106115691282594),(373,16712114228),(374,16443416628),(375,140200551743650),(376,16443547700),(377,224851335888900),(378,1022420481855488052),(381,134698496589876),(382,7969952822025367101492),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(390,4686036001857030864941),(391,4649047937567345533001),(392,9076843046387410395302),(393,468430992672440327),(394,68726255427661),(395,959351393092788276),(403,8560320698774203703348),(407,968391031362986036),(408,1026932878649892996),(414,544758000333999643854560608308),(417,7859209280796557885492),(419,98530332314965985013850118),(420,8117526774614707970100),(423,1112492474402897972),(426,69218419633342799179481140),(427,1112492474402766900),(428,631424986976031819071848169606),(429,8560320691626237272116),(431,963883583378350214),(432,74357940935342691024519315),(435,8117540287063797563444),(438,959370087072161844),(439,572010485164662857),(440,572025878663061551),(444,262472306053440099686055247892),(446,9371981942711529709673),(447,8117553797861739757620),(449,584377824726676274136057512110),(462,4899381265),(464,127008023109777),(465,1837526928123871308),(467,923326993851793540),(468,32947139744644019507281964),(469,932334193106534532),(471,32040076400018327283007504),(472,986377388634980484),(473,9002812838873819226164),(474,1040457423105220809),(476,29140413915141),(477,9408839394920943370390),(479,11073986613),(490,13540410107939457957927),(495,38387453479846891496267846),(497,7933005284632488460420),(498,544992186539229222),(500,544975691784421417),(513,3837359658831538552840),(514,9335043411426850447508),(517,71335183677961896652873934),(522,20937592543553154054227872156991471634),(529,262470492258846274375459053572),(540,127007083225214),(543,563017030409297997),(545,8560302678878136615108),(550,572025878461538351),(560,574467049787510283661124100128),(561,454909196996255749),(565,572025873629356040),(569,999917878962077846),(582,609140554521360683072675758280),(586,68726725271643),(590,1040453574143418569),(594,1787969186388164626),(596,71335183583358810579746878),(598,8449622213886928781460),(601,1062976521022120100),(603,8449568162993812086929),(604,4095636594410358423596),(606,8389402704),(612,130306959990909),(629,127007083225174),(633,8302021240249244057760),(653,2150190460839210870385626239385618),(656,216060880781411),(658,15436906723),(662,623995532539951399431013286036),(664,722988418740655753939327975428),(673,1062977070777794724),(676,21103644616109065685745928690177458180),(678,4685936918816468164630),(684,468430990793498671),(685,69827377766453),(686,53332622778385),(687,1099005318041018569),(688,563017030140936269),(693,563007134804648013),(697,15100207189),(724,15101132872),(725,218255205761028),(730,905329638712156295),(731,32038674240281149647765508),(733,68726724976693),(737,1639370194458083372),(738,69827377405997),(742,138551351550127),(743,1148553160883421371),(747,123709421158592),(748,1648378493358686254),(755,1031444175731146949),(756,69827377619015),(764,8389402718),(783,74357129228999522687541286),(788,69827377635407),(789,1121523864994226360),(804,40134926139412),(806,9408938474112543907963),(813,544994935452770340),(841,9003002017000365522965),(846,4685932413567103205380),(855,213856219611140),(857,216055242866692),(858,218254266122244),(859,9187541525778134745284),(860,1751958533056086060),(861,222652312633348),(863,81919790981188),(864,21762140573662811898560516),(867,544992184458616854),(870,9408965512754550784190),(873,2069045966237253913933491984211972),(876,3252519),(877,1134986279256858657),(879,1751958535203831884),(880,1783483730447679532),(882,1819512527466643500),(883,262474118076930293647676858374),(885,468429889805295621),(887,38387195225429858958237718),(888,544996034964398118),(891,8389484636),(893,1044962115666501694),(895,609133602681357510002217107588),(896,554003234286264358),(899,1044962115666583639),(901,3252551),(904,1824016129241759820),(905,1783483732595425356),(906,8596975459853730431112),(907,69827377872990),(908,3285359),(909,563003284902903825),(911,57181517570055),(912,9408947493957323702462),(915,80273342496875),(919,1026900988382969956),(921,900800198816596040),(927,954843394345042004),(928,105562915258500),(931,1134987379439861884),(932,1143994578694602878),(933,963850593599782998),(934,1035908187637710950),(936,3984965149812410720297),(939,1008886589873487968),(940,468427692459982865),(944,468430992672546863),(955,3837377668281373466665),(957,923327541929648231),(959,65289853509026811628535944),(960,60480052568105),(963,563007134804353069),(965,1026930677142986857),(966,563007134804615245),(971,1117012568181407864),(972,74960817064825511073480744),(974,55528894308372),(980,8449622214435878797445),(993,463926291520200745),(1017,38387158331941711673212932),(1025,1116972980930379896),(1042,572025877991931983),(1073,1765480327390117934),(1075,468396903785209861),(1082,69827377741886),(1084,563009333223923780),(1087,8389304373),(1088,5704745013),(1090,463922444504735766),(1091,47833453936662),(1092,5838733332),(1093,4899127313),(1094,69826370846742),(1095,51682885484566),(1097,4026966036),(1100,8389042226),(1103,495453140528439366),(1104,38085074455495893823635532),(1107,572017632124526614),(1108,6510256196),(1110,5839044670),(1111,999917878962102407),(1112,8486529217774857560160),(1113,68725651431484),(1115,3557064724),(1116,32039854985043497118449708),(1118,454903698095939622),(1119,8560262140434176327816),(1120,8389304402),(1123,69825498669118),(1124,4464575992129231691817),(1125,46733808074805),(1129,7416460413525734768776),(1133,563017030140862524),(1134,121508719468666),(1135,1071984268623085677),(1136,69827377725500),(1138,8560320698775009566884),(1141,8560262144832491298952),(1144,1652879343401680972),(1145,33551602663466231273193518),(1146,1026879545892315177),(1148,8560320698775009263749),(1149,53331213230102),(1152,4161183782),(1153,47833655091220),(1154,604184865318429912086009036892),(1161,69825498636358),(1163,10133700616),(1164,3837377671029682724905),(1165,69827377856604),(1167,95668787273862),(1171,563000536661000252),(1172,74357940935341591244529842),(1174,1139538264443338916),(1177,5704687652),(1178,16711680126),(1184,9408965512754617892927),(1185,563009333223923732),(1186,68726725247027),(1187,5839044627),(1189,130300517253180),(1191,138546988802140),(1192,136352394887288),(1193,55531511914569),(1194,1823997983407095814),(1196,5839142982),(1198,7121298999747529801873),(1202,9408965512754617868478),(1205,3557081110),(1206,10000343072),(1207,9002984003701568995476),(1208,6509740040),(1211,69827377668156),(1212,4058752127208035762198),(1214,3837386691975651647561),(1220,32947139744651717431099436),(1221,38387490413869084560539692),(1223,8560302678878136598664),(1224,9187586560124268249257),(1227,56630687899667),(1232,127558852305022),(1233,1040457422433992870),(1235,7674714826158011121799),(1238,495453140528439343),(1239,1843324),(1240,4058752127208774099017),(1243,382843355815747604),(1246,69827377872958),(1247,8523409190730717003911),(1248,140203236565190),(1249,1139536613296603300),(1250,468430992873914404),(1251,5838635016),(1252,26642407428),(1254,8523726907),(1255,2147549189),(1258,1032316),(1260,968371786755506323),(1263,1040449725718405270),(1265,507923),(1267,69825498669088),(1268,572010485097603104),(1269,463918595274424342),(1271,6571768138067424790125690472398852),(1273,74357129229057803178737672),(1276,468430992672604201),(1278,1139528917520589001),(1280,1117015317564457080),(1282,119860593524928),(1284,4612154448320548937801),(1285,139103724937380),(1289,16980377696),(1290,563003285440167968),(1291,5838782483),(1293,16980181064),(1295,8389361723),(1296,9408965508355497582782),(1297,1117010915222388856),(1298,69827176046639),(1299,8412697195593711812805),(1300,468430990793490473),(1301,9999482888),(1303,563003286044188704),(1304,14942434715138039472204),(1305,108312969494662),(1306,17114824828),(1307,1071983720276877513),(1308,3910970979345934680080),(1309,32039854998555396720361488),(1310,2072672),(1311,14610393321811267543116),(1313,16912466044),(1319,74356907868128918664118280),(1320,122609976574144),(1321,563017029335531597),(1322,6308945958),(1323,1062977070777933987),(1328,9003002018100078477460),(1329,140203236565158),(1331,8560194582591139094664),(1332,486445941273698372),(1335,468429892825489444),(1337,2662693),(1338,2751725573),(1339,572024229395554336),(1342,3837386691974577856580),(1343,2751725575),(1344,1099008066954502340),(1345,110016861820443818581393452),(1346,116561185570900),(1347,1098981675520778292),(1351,972895723387936791),(1353,9076798001593969721415),(1359,68726725288027),(1362,262474420308403212803259908100),(1363,807170154911494033511581073480),(1364,959356338948612199),(1365,98414478770258),(1366,16980426854),(1368,58337681405932864185581713),(1369,55531511914501),(1372,1044961020786016365),(1379,68725986893841),(1381,1134986277444886544),(1384,936860884424458385),(1387,14757823148216879308818),(1388,68726255427657),(1393,69826371084375),(1395,1044961021658693796),(1396,56628405936150),(1397,6509740052),(1398,6510313552),(1400,3557031958),(1401,6509994006),(1402,314468810017979606455237853228),(1405,1108012517094449353),(1406,8781695141208057897161),(1411,8449581680390569533588),(1415,1024053),(1416,9002984002601856114836),(1417,9076798002144061571207),(1418,999917878962151559),(1419,8560050449808729710601),(1420,16912310364),(1421,9076838537839242788999),(1424,5838733320),(1427,89618654216292),(1430,22542136016913),(1439,125907236135081),(1440,906210194384796718875747663942),(1443,51682885287958),(1448,1135026966690889852),(1450,32038674249289996760563716),(1452,1148544911861424294),(1453,69825095983126),(1454,563017029805056045),(1456,47834259144711),(1462,17114333280),(1463,1040457422434017446),(1467,1008926177124515936),(1469,604184865318429938479321612437),(1470,495453140527923222),(1471,572025879535558743),(1474,69825901010991),(1476,14610298741271156154444),(1478,5838979125),(1483,572025878663061566),(1485,69827377856572),(1487,544992182982221832),(1491,46732801130504),(1495,32039855016569795229425670),(1498,1843307),(1499,9150337241971252297848),(1500,136904231075936),(1501,262472608284899501991146864644),(1503,1143993478645817377),(1504,21104030004188964766253810777286197294),(1505,30829305680793252013350916),(1506,125907840344228),(1509,1112516666678870180),(1511,16644841592),(1513,8560226109437797523465),(1516,1044941228771451043),(1517,2072696),(1520,10000015447),(1525,2751627281),(1527,55529364168745),(1529,8486511172590022500448),(1530,9371981909726180876393),(1532,1035953269560516713),(1533,124809201172684),(1534,274854729019115365490221441030),(1535,896324634721984520),(1537,6510272565),(1540,1040457422299799716),(1543,1026935627428962436),(1544,40135731519520),(1545,53331213328425),(1546,3726571094802407170056),(1549,3910970979345800421392),(1551,56630687899689),(1555,6510272520),(1556,53332153016361),(1557,6308946002),(1558,1035953271506673769),(1559,53331481927712),(1560,6308978775),(1561,62871780490838325389951121),(1564,7121271967702995574920),(1565,1026930679089143913),(1566,1035937878343884905),(1567,9371981927318366920809),(1569,8560262142083443753095),(1570,119860794826885),(1571,4058752127208035762239),(1573,139103723774005),(1574,8523595835),(1576,544994385696464934),(1581,16980295872),(1582,4990022472863264538348701790502920),(1583,17593729712135),(1584,1126035163149123747),(1588,140203236565127),(1591,8389042212),(1594,1044962120633180246),(1596,262472003637472711597468532780),(1597,50583239294995),(1603,67625804152854),(1606,17046683768),(1608,9371981927318366642217),(1609,563003284903239712),(1615,1144032512986611838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee01d84111885 0x30e193862105f9 0x30c191803b0181 0x1ec201dc59b005e) (w 0xfdc13b875d17d6 0x2c1c06782b5075a 0x310c20e84a70962 0xec430b8b130a46)) (q (w 0x18c0b0859b0186 0xc8c01783670942 0xf2060c03b0862 0x18406081c70bea) (w 0x30c1d88c4300ae 0x10c4583806302c2 0xc8c2cd802f0076 0x43c09f8138807b))) (q (q (w 0xe44032805300a2 0x128458380cf007a 0xec42188367094e 0x18c0b080c30076) (w 0xf6191859b005e 0x310c01e85f10a7d 0x18c061803b0762 0xc8c31a8161005e)) (q (w 0x2cb43de402f8b36 0x33c09d87650077 0x50c258843102a2 0xf61fb841d15da) (w 0x2fec47281890a7d 0xc8c31a803d188a 0xf620484110b36 0x102420884c716a1)))) (q (q (q (w 0x2b2c263803a80a3 0xf4028837f019e 0xc8c57684b10286 0x54201dc41d07ee) (w 0x1bc26881471456 0x1ebc11a875b0c42 0xec2e381590a7e 0x11fc2cd83230c6a)) (q (w 0x1024208841d005e 0xec1df817e8077 0x246c5df8512807b 0x166c01e8ae680a3) (w 0x51c3ad403d8646 0x14fa029c6db02b2 0x171c4e181c702aa 0x15e2cd83230c6a))) (q (q (w 0x15c41c84e31485 0xfdc28985110962 0x107401e80530076 0x82a01dc02f08fe) (w 0x5d201ec4330862 0x22dc4e38201058e 0x36407b81a51126 0x211c0d988410a4e)) (q (w 0x11fc01d882d03de 0x1f8a029c02f090e 0x584029805786aa 0xbc243803b0712) (w 0x1bc0a08b2080a7 0x11fc20e875d105a 0xbc243803b0f62 0x2ae4338403b80a6))))) (q (q (q (q (w 0x2264637860102c6 0x211c2cd8323059e 0xbc243847f03de 0x1d5c03d805680a7) (w 0x5840a8834901ca 0x15e01784870646 0x12c422583b30ce9 0x7bc423863500ae)) (q (w 0x16f4017848708fe 0x23943118323038e 0x15e2cd805302fe 0x4d4148803102fd) (w 0x15c310843111ca 0x259202bc59b0c6a 0x2940fa40618bd6 0x178c28083f50b9e))) (q (q (w 0x198409a8b7680c7 0x1b1c41f40a58c3a 0x5840318335069a 0x3dc02b87b10076) (w 0xbc243847f105a 0x136c4a0829c80c7 0x66c5be8a550ba2 0x3dc3d8883f17e6)) (q (w 0xc0c13186268183 0x31a44e08327007a 0x29406085230abe 0x166c31a816100c6) (w 0xbc243847f105a 0x150a031c05300ae 0x702052c5cb030a 0x3dc0cd86c717a6)))) (q (q (q (w 0x18fc0b1883f17e6 0x20b401d80631796 0x121c02b87b108fe 0x166c02980a5005e) (w 0x48c44440638646 0x12c40a880c1819e 0x14fc2de891b0ce2 0xc8c31a86170c32)) (q (w 0x2124327882d0b36 0x11fc0f7884700c6 0x4ba061c02f090e 0x3dc3d8883f17e6) (w 0x1d5c0d68310818b 0x54433280e503ea 0xf448d84b104f6 0x2bec19385bd16ee))) (q (q (w 0x148c604855f1502 0x18c42480c3018a 0x211c02b8053014a 0x18d40b0882d03de) (w 0x121c23f859b0646 0x1544479403d805e 0x244c05588a70bd2 0xb8c26184b514aa)) (q (w 0x3dc2718b971236 0x11fc11d883880a7 0x171c2de803d005e 0x15c2de805280af) (w 0x154442e4063807a 0x1c1c52a8913114e 0x15c271806301ee 0x15e01e859b0b8e)))))) (q (q (q (q (q (w 0x295448986ef0d39 0x1f82031c4e301ee 0x18a055c8390d42 0x2ae0d980ab01ba) (w 0x18c4188b851549 0x182405d825701ba 0x193c2e281eb0dee 0x33c0a884b10156)) (q (w 0x6cc0e38257116e 0x2a0401e802f08fe 0x18d429f851d0c42 0xc8c02b854302c6) (w 0x2f4c2ab40638b36 0x15e4055c19b0382 0x4ba05dc7af1062 0x2ff2061c0f70af2))) (q (q (w 0x244c12488a70332 0x21743278b470ac2 0x3dc27180c310ae 0x2ec0ac8365056e) (w 0x150c28e816300c6 0x18d402b853f1502 0xbc23f859b0646 0x1b4a02bc03d0076)) (q (w 0x285c14d806b0c0e 0x16da031c0f70382 0x19cc33782af040a 0x321c35a8b890986) (w 0xe3c19a8469128e 0x66407b806500d6 0x217403180bb92e2 0xc8c1b280ab10ae)))) (q (q (q (w 0x56401e803b0b36 0x1f9a031c2b701ee 0x2fd415b85790d2e 0x2172031c05700c6) (w 0x9242a78131024a 0x181407b89590536 0x16f42d886030bfa 0x180c28e8b610a7e)) (q (w 0x18d41b280630c0a 0x56401e859b0646 0x2564283846080c7 0x295414d8607128a) (w 0xbbc36640ab81ee 0x3dc05d87bf0546 0x1eda05dc5bd0156 0x2ac05d88570336))) (q (q (w 0x2ba401b40bb8b7a 0x2ec3de87ef10ba 0x150c30e85cb01ee 0x58c5e58bc511ca) (w 0x166c191816100c6 0x56402b803d0076 0x298c0c980aa806f 0x2a0402c80090b7a)) (q (w 0x18d421d80371812 0xf401d859b0646 0x1c8201bc15900ae 0xb2c41d40598c2e) (w 0xbc23f805700c7 0x16201bc0370157 0xbba05dc5e30a02 0xc8c01b8b3f02c2))))) (q (q (q (q (w 0x1845fd40bb8176 0x166c5e285430176 0x2cfc177861d0c2e 0x1860b08323006e) (w 0x95c0b182a104d9 0x1c0bf40bb82fe 0x142003c03700c2 0xcd42308509096e)) (q (w 0x19bc2ff8c8708ca 0x16f407b803d0076 0xc8c21d80090a86 0x56402b88710b36) (w 0x21c426380370156 0x56402b803d000e 0x10c401840078156 0x68c02f88628063))) (q (q (w 0x12c458c80bb10ba 0xab40c98a6302a2 0x2e344b5826d0436 0x58c0ac88b7019e) (w 0x95c21d80570012 0x166c472817f0062 0x1c09a80370522 0x1e05580f70c6a)) (q (w 0x21ba018c94b0a85 0x138c4a8403783b6 0x121c422847f106e 0x17e4017848b000e) (w 0x1c24388450fda 0x19ea01dc02f0916 0xf631a81510502 0xf4258868d006d)))) (q (q (q (w 0x270c29f861d0c42 0x18d401d886d0b8e 0x121c422859b0646 0x11fc2458007106e) (w 0x300c4224037805e 0xdc23f8837090e 0x1e017848b000e 0xbe08380d10555)) (q (w 0x1e9a01bc60b0919 0x30c4479403b8d56 0x14626f82d6807b 0x1ae4518844d118d) (w 0xdbc39887371312 0x1a1202fc66d0b86 0x273c35a4061841e 0x44f181c9036a))) (q (q (w 0x19cc1b78a3f040a 0x17e44f38c2f1236 0x193c3db84c70286 0x1ec402287ab04fa) (w 0xee10987a70076 0x1584156820500bd 0x21d446d84bf1236 0x85438040458c9e)) (q (w 0x67c480405f944a 0x1afc14540ab85c6 0x316067828a8177 0x200a030c2e300c1) (w 0x3e601d807d00ee 0x18a42e984e907bd 0x3bc07986ae8247 0xe62638038824b))))))) (q (q (q (q (q (q (w 0x30bc03689c90315 0xea095c10f0212 0x26c397412f83b2 0x160c2be874d0076) (w 0x25da04dc56f0aee 0x188c14341318586 0x93c01d41358c1e 0x5460bf803a8273)) (q (w 0x55640d8ac70ecd 0x720bac2630511 0xea0bfc733158e 0x15c40641859322) (w 0xea02bc849103e 0x131c33a41898b4a 0xea0d1c2cf033f 0xcd40a641ad91a6))) (q (q (w 0xb7c456829d029b 0x177407b81fd00b2 0x13f405640598c7e 0x16fc0df828c815b) (w 0x766184826a838f 0x13845c4802f0745 0x194433a850f077a 0x50c01d85130ce6)) (q (w 0x1f0c10e402f898e 0x82e172854083fb 0xc02109c6ab0e81 0xc24454411d823a) (w 0x85639f811d0eae 0x86e3cf86a10ee5 0x31d45fc42358602 0xdda11cc56f0f16)))) (q (q (q (w 0x741f4803b162e 0xc1c2b48759066a 0xc040ae8a330612 0x28e211dc11d0eae) (w 0x14dc0f58919040a 0x1d640b587770096 0x8ec2c8803b043a 0x1c9c32184eb0e66)) (q (w 0x8d4397874b0612 0xc0411c811d0eae 0x1740a1896c83d7 0xbb414f8c611872) (w 0x10bc1808a330276 0xbca02ec11d0eae 0x43c1d180ef004e 0x11a013c051021a))) (q (q (w 0xcfc013850b0a12 0x1940e6837706f6 0x19043a48149016a 0x854393874100ba) (w 0x303c53485bf138a 0xcc41e7851f14fa 0x1ccc3ac801d04a2 0x1d5c397874d0612)) (q (w 0x1d02023c03b023a 0x7412880470706 0xcc46078759074a 0xec18081ed0e66) (w 0x4743ab8a690b7a 0x11e397874d0612 0x1a5c1e980270e91 0xc4c00e8383028e))))) (q (q (q (q (w 0x95c0328083070e 0x1c9c066824f03a6 0x1d340f6815d1466 0xc042d3811d0eae) (w 0x16f42df80470ee6 0x27140fe8a690076 0x8e40f5874d0a3e 0x1d5c1808309046a)) (q (w 0x9e3a5872f023a 0x11e18086a70ee5 0x9e18080270f36 0x10e402d88250561) (w 0x1e3c10285bf0c06 0x23243bb87510a6a 0xba028c36502d6 0xb945f0828b0586))) (q (q (w 0x200c0ac874700a2 0x28cc18487270d4e 0x1d5c397830102be 0xc7c0d98027023a) (w 0xbe1808773042a 0x743b982530305 0x303c04483cf0eb2 0x6cc01787330662)) (q (w 0x4743ab83010612 0x16443838748805f 0xddc19d878f16b2 0x5740a480b500ca) (w 0xbc01d824f0602 0x1d6400e83cf181e 0x4743ab83090e66 0x117419883a506be)))) (q (q (q (w 0x67400e4051804e 0x74c032808301ee 0x28cc12780510b4e 0xbc01d830102ba) (w 0x1dcc08e8757004e 0x1a443d1402f8602 0x2fe4348879a80a3 0x16e2b787a31342)) (q (w 0x11c401870717f1 0x9c017856f00b6 0x9e08e87570602 0x1841ba85e91171) (w 0x16ec16681d300ca 0xa3c3a0809b049e 0x246c26184b51736 0x1c9c55485830076))) (q (q (w 0x4743ab815d0612 0x28cc49687470c9e 0x16f40b08733060e 0x15bc013830114ae) (w 0x1dcc1528bd8805f 0x143a6857b0076 0x584399802f0f36 0xbe013856f0602)) (q (w 0x150422280e105e1 0x1cfc25f891b0b7a 0x4743ab8309005e 0x9c2b7892d0e8e) (w 0x82a017c3071466 0x21e422285bd01c2 0x2aa43bd873f097e 0x1d1c08e87570612)))))) (q (q (q (q (q (w 0x2c9c1838a33125a 0x15bc01780270a4e 0xbc028405b8602 0xbe180805b0f36) (w 0x16f432180530e95 0x161425989a10476 0x584399802f1466 0x1d5c0138301042a)) (q (w 0x1460238803023a 0x36414582c3033d 0x33c31a815f0b7a 0x4743ab8027042a) (w 0x1d5a029ca330602 0x1e8a02dc11d098e 0x16c47086730c9a 0x57c519828b0586))) (q (q (w 0x10bc01383010c6a 0x2d74541405b842a 0x1ce41d184b50ca2 0x16c06980dd05e6) (w 0x1d2c19c833f07fa 0xec10883e9046e 0x1d340298a570b3a 0xc2439380cf00a2)) (q (w 0x1d5c10a81610e66 0x149c0238803023a 0xbe0178301004e 0x11e08e813b0ead) (w 0x5742ce80cd0ee5 0x1440e7803a80a3 0x5843998a33008e 0x1d5c0138301042a)))) (q (q (q (w 0x1d5a013c02f023a 0x9c10d402f8286 0x36409540278602 0x1a843a340478286) (w 0x169c01d40518e82 0x190427f86fe80a7 0x176176824480b7 0x2b204dc4fd1629)) (q (w 0x5242da40ad89ee 0x34e1d2820c819b 0x3c208ec5811231 0x3c12540f18bc2) (w 0x57e2d683a882bb 0x23ca0b0c5d51359 0x16b44c441838b5e 0x17e10c805e833b))) (q (q (w 0x5120cfc5711681 0xd04091414585f2 0x736123803a8247 0xea0bcc1790075) (w 0x167401d41cf8b3e 0x7ae2c5803a83a7 0xea0f6c5910075 0xa7c01d41fd8b2e)) (q (w 0x836128803a8417 0xea108c23f0075 0x1f401d40838106 0x1de03b803a80fb) (w 0xea03dc07b0075 0x69c01d417d82fa 0x6a60d4803a834f 0xea0d5c1ab0075))))) (q (q (q (q (w 0x60401d417b82f6 0x206040803a8303 0xea10ac23d0075 0x75c01d41d183a2) (w 0x75e0d9891e8077 0x22210cc1b30551 0x3bc11940898366 0x86e2d784148367)) (q (w 0x2b2119c7270049 0x312022c4db008a 0x8bc098810b02c6 0x12407680af00e6) (w 0x1d24022803708e6 0xe9c181872700b6 0x1ccc3a680510756 0x12c448d8748806f))) (q (q (w 0x58c2f78546808b 0x21fc0284049845e 0x1d04355849080b7 0x161429381d3006e) (w 0x166c2cc873f0ade 0x31607484ac806f 0x1d3401b86350091 0x166c0e985850e66)) (q (w 0x240201bc027060e 0x1cfc44080af03ce 0x85c2a2863505e2 0x8bc5cf816303f2) (w 0x9c18387270336 0x75a024c03700e6 0x15a4057c563045a 0xdc18183070c86)))) (q (q (q (w 0x19bc102815e81d3 0x12fc46d82230263 0x1c5c43a8561189a 0x79e32784db015a) (w 0x12fc46d85610261 0x1d0411186ab16ee 0xe9c38b8875189a 0x14432783ab0762)) (q (w 0x294c305861e8263 0x8142de819d0a7e 0x236c0f984df0cde 0x85e3278527097e) (w 0x4c2111c4830885 0xc1c0cd81e7042e 0x3a43a6852700a2 0xc0c01b822316ee))) (q (q (w 0xe9c1d583b1004e 0x2512098c0070e7e 0xbc414d853f0b7a 0x11ec0768ae90336) (w 0x4c43a4864109fe 0x1cfc1118b77097e 0x1d340248733000e 0xc0c013830701d2)) (q (w 0xeac1d883a7060a 0x1512024c051006e 0x21fc074c2f102a2 0x4c60288307004e) (w 0x16f401381a301d1 0xc1c098873f0816 0x14401b83b10756 0x31443f873e8263)))))))) (q (q (q (q (q (q (q (w 0x12407481310eae 0xdc0288027060e 0xdc02d80e88093 0x22da02dc307004e) (w 0x1d2448d84b10d26 0x58c2bb874d1382 0x102c2a287330b7a 0x16c39f8635000e)) (q (w 0xeac1d883050606 0x9c01b80e900a2 0x190c057405b860e 0x15e4399874d16de) (w 0xc1c024805b0b06 0x142024c0370606 0x131c34887491236 0x1a9435b8b770b7a))) (q (q (w 0x9c18380491006 0xeac1d883a700a2 0x28ac4b74037806e 0x1243058a4e8093) (w 0xc0c0138a150e7e 0x27ca024c051060a 0x24202dc303060a 0x1d2407989e9175e)) (q (w 0x136c02d8641021a 0x1cfc1fd83ff145e 0x194041847f003a 0x144c1fb838f0716) (w 0x14401b872f0e4e 0xeac1d8822316ee 0xc0c3998053074e 0x20c533405b804e)))) (q (q (q (w 0xfdc024408380a6 0x11fc1c8838b00ca 0x51c02d84bf0e7e 0x88c5bb8083003a) (w 0x144013873300a6 0xeac1d883a70606 0x16e0ed87488093 0x16c048c6970e81)) (q (w 0x16e0288757098e 0xb9c17f814902fd 0x238410581390586 0x14433487490d5a) (w 0x1241b280910eae 0x1d2c01b821d02f2 0x1d5c0ad84c700b6 0x6842aa403780a2))) (q (q (w 0x1c399405b841e 0x2be2bf85830e5e 0x3a2062c22903ad 0xc0c2b1413183a6) (w 0x1d2418385dd1342 0x7043c38c1a82ff 0x7b40bf41a3838a 0x716587805082ff)) (q (w 0x1d020bfc63f02fd 0xba0ebc8030d4e 0x33c095402f8426 0x82c54382830092) (w 0x16f41618547043a 0x1a5c3a4891b11c2 0xc1c0138727006e 0xbb4263845d0c8a))))) (q (q (q (q (w 0x1441098757038a 0x1d0439f802f03ae 0x84c1198756805f 0x2282017c02f006f) (w 0x1d22024ca9f1236 0x84c3ab417f82fe 0xbc3a581db8e0e 0x2bc2b8874d02fe)) (q (w 0xdc39f81d70ade 0x7b40ed817e815f 0x99a0bfc02f0e96 0x11a4340842912fa) (w 0xcec07b888712b2 0x147c504851f1362 0x144057817f0e9a 0x14c20edc02f0e96))) (q (q (w 0x8c4e341e78846 0xbc3a581c502e6 0x81c00f89c682e7 0x1bf40f38173138a) (w 0x1c9c38886df0daa 0xc340ed8037038a 0x48c32781c70a3e 0x144057817f0e9a)) (q (w 0x48e0eb802f0e96 0x48c21484e71855 0x110a091c02f0e96 0xcd43ab8173890e) (w 0x10a407b89590492 0x1cfc017874b004e 0x79e3998053006e 0x1d5c0a381c70a35)))) (q (q (q (w 0xcd4041801d02e6 0x1804303825f12b2 0xdc39f80270e4e 0x76c0f3873300a6) (w 0x75c028817f0e9a 0x81e017874b01ee 0x222438d801f0405 0x5cc00e8757028e)) (q (w 0x1c9c19a83410106 0xdc39f81c5004e 0x76c0f3873300a6 0x81c14d81a10e3e) (w 0x2bc0bf874d01ee 0x76017874b00a2 0xf840e388f1033d 0x744bc8c8708d2))) (q (q (w 0x48c0f3872701ee 0x2bc0bf874d03b6 0x75c017874b00a2 0x15841ee803c803b) (w 0x138c1b88b7f1226 0x2824399401f8c9e 0x163c10f86050306 0xa7414c84e909ce)) (q (w 0x2bc44786fb111a 0x30c3a680f700a2 0xbc3a580910e92 0x60a01ec01d03ae) (w 0xcdc30184291412 0x163c23484650e66 0x3dc02881330d02 0xb8c3a6802f0e96)))))) (q (q (q (q (q (w 0x16fc266891a8247 0x1bac02589ee82e7 0x17043c381670dfa 0x13a40b98af50dbe) (w 0xb840918ae30e2e 0x1d24061803d05c6 0x1c9c057801d0122 0x75c017874b00a2)) (q (w 0x11200ec72f006e 0xc1418184591382 0x16142de854502b6 0x240c3a680cf1502) (w 0x1c0988733183e 0xdc39f82ed003a 0xc1c0e2802f0e96 0x3200ec051004e))) (q (q (w 0x14c09740278416 0x8c138402f8272 0xa2a011c0dd0216 0x74c2fd403785da) (w 0x1160e6812e807b 0x12e0e6821103e9 0x150a028c0530725 0x1f9a048c5c90652)) (q (w 0x1a5c3f140af809a 0x148c0c088f88247 0x2374143415b83d6 0x20320bfc2ed08aa) (w 0xf6c2324181800e 0x1d8463c41a188ce 0x262c342889f0e2e 0x21220e2c64f0a3e)))) (q (q (q (w 0x15dc0c041cd8246 0x4ba0c0c83f1162 0x69c02a81f502f2 0x7b40d4831083af) (w 0x79e35187de83b7 0x80e0e981510a85 0xf9444f83d5033d 0x81e60f885c833f)) (q (w 0x720ebc1d703a1 0x4600d80170022 0x5e0bd85cb0965 0x74401981ab010d) (w 0x148c0a88131025e 0x17ac510401b83da 0x80c052861d05de 0xce0e984ff01d2))) (q (q (w 0x1f8c3f480250fbd 0x92052c6970d2a 0x3d408440e98fd2 0x11940d084ec81eb) (w 0x5e4022417b8ca2 0x1fa401287e2808b 0xc2431180ba8427 0x16f417885430a82)) (q (w 0x12fc45981528177 0x249c184803082a7 0x2ee16180ba8063 0xea10bc67d13a9) (w 0xee0f682110352 0xe36c80030d69 0x7d20dbc1b7116d 0xbd45bd416982d2))))) (q (q (q (q (w 0x88e1308928843f 0x8b612f84270c11 0x49408286d102ed 0x1ca40bd410590ce) (w 0x5ee1e0815e824b 0x3165318c690189 0x8ce33982050cdd 0xeea11acb190049)) (q (w 0x8e619a836b122e 0x7211dc4d10021 0x3e00c800f002a 0x1a343f1813b0fdd) (w 0xd8429640158d2e 0xf8c1a1833d04c6 0xcbc58984710a4a 0x190423f8019800e))) (q (q (w 0x3c176868d085e 0xf42f185e68277 0x16f40cf87e50066 0x124c32884950466) (w 0xfe411c820d1142 0x17e450f875507ee 0x131c5638c2f097a 0x1f9c3f787dd0286)) (q (w 0x19f422e87e30fd2 0x54052813b0d1a 0x2552019c697001e 0x237c02440df81be) (w 0x12f42fc83f707f2 0x1f740a184c7185e 0x127422e8a350fd2 0x177432085cf0096)))) (q (q (q (w 0x1a3401981ed0d2e 0x37a019c00f014a 0xcc0e640498392 0x4ec61e80338cfa) (w 0x4ee34b8015014a 0x148c01481a902d1 0x30ec0b4c00f14c6 0x1a5c24e801505da)) (q (w 0x10bc32080330276 0x2bcc4234033814a 0xce34a80328277 0x3bc1f48a7502ad) (w 0x9d42018a7f0472 0x10bc21d86410486 0x8742938073014a 0x160c0a1803308ba))) (q (q (w 0x1a5c3ee80150066 0x11fc24e80188067 0x3c176842f0c82 0x29410b86690066) (w 0x5634b87e3002a 0x5200cc0bd0381 0x1a2200ac4ff0d2a 0x1fa2019c2e3041e)) (q (w 0x171c01e40bd8d42 0x55e4e484a4807b 0x1e5a0cfc1eb0a81 0x42069c0c901a6) (w 0x13f405841a989f2 0x73603b801c8163 0x21b20f5c6431635 0x83e12b8bdb1132))))))) (q (q (q (q (q (q (w 0x19bc212830b0339 0x7d210bc441088a 0x3c17341f5801e 0x63e007818e8473) (w 0x64211ec00f05b5 0x3c5584191801e 0x9160078342847f 0xb20a2c00f0289)) (q (w 0x3c1f1402d801e 0x12e007804a848f 0x205a007c00f03ad 0x17c0e141d792a6) (w 0x156c3f7405f832e 0x1a9c3f886a70d36 0x83c35286a70fc6 0x74403a812e832f))) (q (q (w 0x83c348819680eb 0x148c31a819e832f 0x70e1848bca833f 0x72107c40d1865) (w 0x1532040c08100f6 0x93e3f8824b89c6 0x215203ec07d0399 0x4aa0e6c81b000e)) (q (w 0x136c62e42518286 0x26dc465425f8aba 0x7a442e426781b2 0x86e270821a83d3) (w 0x20a2135c6a30fc1 0x9ac41c41e783ce 0x9b60f5801c84d7 0x211a138c047107d)))) (q (q (q (w 0x97a13bc6a1008e 0x1f8a0a3c1470802 0x4bc032810f0286 0x58c1ce8755041a) (w 0xa9c06c81ed116e 0x65c322827104ee 0x1a8c3f3425f935e 0x54418427190ba)) (q (w 0x1a84438427b90be 0x9f60318197002a 0x1f840cb80150fe1 0x219212fc25f04fa) (w 0x1f8a12fc25f017a 0x20e2023c277008e 0x69213bc871002a 0x97e12f81a581b2))) (q (q (w 0x9c441f427d9826 0xcd44d1427184fa 0xc240e083e90326 0x171c5058a8102c6) (w 0x70603985830c5e 0x40c15781fb16a9 0x30540cc825b01ba 0x5ac3ce811d17de)) (q (w 0x304c608883d117a 0x65c2c188f500e6 0x65c12f81c104be 0x304c0f740dd84e2) (w 0x37634f825f01ba 0x37412f8c13108d 0x1f8206ecb0f135e 0x2dfc42041038d56))))) (q (q (q (q (w 0x543f0411d8b5e 0x1c40a3416b8fe2 0x20b400a8848828f 0x155414a8af28333) (w 0x16bc2d888410d0a 0x3742bb80470b66 0x2c3c4ea89af032e 0x20cc00a8868808f)) (q (w 0x7be0ac884681bb 0x18220fdcc5b0fdd 0x80445b425b95ae 0x135c11d42019126) (w 0x38c12a88928477 0x38e12b80d915e6 0x95612c82c504dd 0x96606c8c5f15e1))) (q (q (w 0x207a12fc26b1059 0x1a8c42441e783ce 0x9ae13b825f002a 0x9be08780690d81) (w 0x11c41c984370101 0x190c241841909ee 0x15220fec35103fa 0x95412c80690366)) (q (w 0x22dc12b814301c6 0x131404781288367 0x9bc3678a3f022a 0x19544f1814301ea) (w 0x18401982e30156 0x11c06c81b303c6 0x23e0768af280c3 0x2ae26d82791201)))) (q (q (q (w 0x4563f386ab107d 0x4a624e89fd0159 0x20320d9c69f101a 0x1d720f1c7dd0d46) (w 0x99c18481110106 0xca041c3510282 0x1b8407682e30156 0x79c04180f50212)) (q (w 0x7b406c82550366 0x20f2019c1e306a2 0x452041c7e50d46 0x26bc42340338066) (w 0x18412f80330157 0x1012019c9d5008e 0x42428780cf0962 0x277c24e80ed09b6))) (q (q (w 0x3d6346883a80c3 0x25ac5d380231785 0x11ec41180ed045a 0x108434184db093a) (w 0x95c1a886430c12 0x215c409883301ba 0x16cc0f285af0b62 0x8e0cb80470066)) (q (w 0x8a019c0251055 0x3641004023834a 0x282a011c0230223 0x22dc40781a582c6) (w 0x8c55680d90f3a 0x23c09441b3808e 0x282c47a408f93be 0x3bc0878549037a)))))) (q (q (q (q (q (w 0xee412a8af30286 0x58c134879d04ae 0x20a094c0d9116e 0x384499879d034a) (w 0x2ab4047812903ce 0x182041c1b30046 0x1fc413580330286 0x65c22e801501ba)) (q (w 0x44455681b30106 0x4c076813a80c3 0x2fc429408393be 0x384499879d02ca) (w 0x9dc43280831052 0x206442e819708ba 0x186011804700c2 0x22dc41781631811))) (q (q (w 0x20e62580d90f3a 0x97c04180251039 0x20cc02381d50046 0x20e03081e91896) (w 0x3dc4b581b7138d 0x20c011883901b2 0x1a45aa402380c2 0x95410080f301de)) (q (w 0x3ec06c8af30286 0x16c071406184ae 0x1841be81cd0a3e 0x2a9a02dc1970a96) (w 0x15c40b8831903ba 0x16c4426865b051a 0x16b41cf839b0b5e 0x5450d800700b6)))) (q (q (q (w 0x11c011843b032e 0x2f40308022808f 0x16c06e803280b7 0xce0cb8047002a) (w 0x8c031883300c1 0x20ca019c1590066 0x56412f404785b2 0x1a60ac880a80b7)) (q (w 0x182019c0331479 0x8e019802310ca 0x2aa030c6ab0fdd 0x9da011c0330046) (w 0xcc01181971806 0x211c34c87ee8107 0xcc01188710106 0xce27e81a88047))) (q (q (w 0x20e40580151035 0x20b2047c0a51055 0x2c3c01140bd8206 0x4e00980348047) (w 0x2fe3f381fd0fc1 0x5aa06cc24d103d 0x2dc00e40dd8d56 0xc940c884fd0136)) (q (w 0x101422b84d10476 0x26e318842f08fe 0x263c4df83250039 0x2de24380530102) (w 0x217a04dc9fd0135 0x88a070c8550966 0x3ce0fa80e38046 0x3240ed81310bce))))) (q (q (q (q (w 0xbc432185230052 0x10cc14240fb8046 0xbc40e9815b02d2 0x8c63489c10c7e) (w 0x13c0ba801c8207 0xd6c0e8812f00aa 0x54417881d30272 0x13e3f780230416)) (q (w 0x20640558865007d 0x13e0278277000e 0x1a5c43887070155 0x1c40c82070b0a) (w 0x13c3f7845d004e 0x113c01b404f8046 0x1c50d804e8157 0x8c055867a8223))) (q (q (w 0x1bf40da80988157 0x11ec36f8713066a 0x279c61780d701a2 0x94405880ff14fa) (w 0x30f43f387e30286 0x10bc21d85270fd2 0x185c07d869f000e 0x6c419683090a3a)) (q (w 0x24b430e86230156 0x5442e3820303a6 0xf204cc02305e2 0xdcc2a983f70ba2) (w 0x2c464f847b066a 0x84404c80e1187e 0xc2419680ab047a 0x185c30e86230a3a)))) (q (q (q (w 0x74c07d892d0406 0x54417885270b8e 0x8c0038015085e 0x316a01ec04f0222) (w 0x187431180ab0362 0x171c0e9892d0406 0x13c01e815105e2 0x2c4136403d8046)) (q (w 0x46a04cc42f065a 0x2ae09b84f9057a 0x38635087e9007d 0x160c324810504e9) (w 0x217c0cd81430046 0x13c0e0852701c2 0x38601e8111002a 0x28f2055c09d0155))) (q (q (w 0x2a4a070c04f01c2 0x2c404c83e901fa 0x266321842f0612 0x7407680ab03d5) (w 0x33c07280e70216 0x2ae0118643085e 0x1a4023803f0079 0x3d40708007009e)) (q (w 0xf6027815901c2 0x38401e869f1059 0x61201ec04f02b2 0x1e201fc023042a) (w 0xfa023c7ef007a 0x2f6a027c4810c7a 0x6ea01ec047007a 0x61c47c404784c6))))))))) (q (q (q (q (q (q (q (q (w 0x52456840698046 0x69c25e808707ee 0xd6c0e88075025e 0xf403cc20b0272) (w 0x5440e98091000e 0x203407d87dd0046 0x1d62058c0071016 0xbca070c1470386)) (q (w 0x4ac06883a301ae 0x50c4f38c930392 0x3d605887e9007a 0x42e13180e50511) (w 0x74403a81a7003a 0x3d4105813906b6 0x8c0a882f103a6 0xf432781f301eb))) (q (q (w 0x3f409e41118a96 0x8a4043801d0292 0x1d409781a70456 0x82c09c835b03a2) (w 0x74c04880ad0fc6 0x2c41b281510222 0x1f82043c0230a96 0x20b40e9809100f2)) (q (w 0xd940a8854b010e 0x1e6011803d0162 0x193c07d824101e9 0x3ec41f4087807a) (w 0x67a043c079010e 0x21c416883104e6 0x8c01e815100f2 0x172043c16b00f3)))) (q (q (q (w 0x12f400e83f7005a 0xd6c0e88075034e 0x1d9c10680870416 0x10bc00a80fb01c2) (w 0x2440cc80b1007a 0x8c0a8807903a6 0x20ea016c07900c6 0x15dc13d80fb0206)) (q (w 0xb60588079005a 0x1e607b824b003d 0x4e4161895d0035 0x1f8c11c8b9b0416) (w 0x20fc0cf80170b7a 0x1e4003805705ba 0x54421d867d023a 0x1f7200dc023007a))) (q (q (w 0x1a5c0e64079800e 0x6c03cc52700f2 0x156410d4087805a 0x265c4f58885188e) (w 0x40c61e87e70676 0x3dc124845d0fe2 0x72a058c01b06ca 0x64c4e3829b019e)) (q (w 0x4e409781d100ca 0x3dc0a882f103a6 0x2c4070c0230416 0x20fa043c02d010e) (w 0x20340818181061e 0x6c0438849000e 0x16a200dc02d08ba 0x2ffc256402d800e))))) (q (q (q (q (w 0x43c07680cf08e6 0x21e23e80711116 0x83c04980ff0575 0x13cc00881b90142) (w 0x83420f814b15a2 0x21a049ca5108fa 0x294404987550282 0x19f40e98091187a)) (q (w 0x5440b580bd009a 0x6c01683650a06 0xb600d86ab0046 0x21e00380e10fb9) (w 0x12e02580f103e9 0x12c13080c1006d 0x2e6c161805d003a 0x1bec2de82df1236))) (q (q (w 0x1f9c0cf815b002e 0x74c0a8803d05ba 0x1a543f840178046 0xb404380e1002e) (w 0x2bc3f040178036 0xb634b87ec8037 0x742025c0230215 0x4e41ad812f176e)) (q (w 0x544105804b03a6 0x5c3f6802305e2 0x251c0d08346802f 0x1c2c35a842b142e) (w 0xef40ce405d81ee 0x279c48d8233010f 0x203453b84c7097a 0x193c00385270b52)))) (q (q (q (w 0x20e0038083007a 0x1c2d481431019 0x148412d40838106 0x21d42ec873b0e32) (w 0x246327827f137a 0xa4c0cd819504f6 0x43405c8105052a 0x8c03985830c92)) (q (w 0x31440fc81f08143 0x66c1178b9f00be 0xc7202fc0730b06 0xac0df817714e6) (w 0x2e7c02f80a9046e 0x1cc2c1819b045e 0x662015c0230c9e 0x45402f816b0d56))) (q (q (w 0x149c05081430282 0x2a6041803d0876 0x2be00480990a89 0xa4c531809100c6) (w 0x4140c98195052a 0x149c324810d0172 0x160c01e843b05e2 0x148c2a5808300e6)) (q (w 0x24601180a90b0a 0x2ac54084c914c1 0x1f8a04cc2390132 0x2643ae404d809a) (w 0x148c039803d05e2 0x13435580230052 0x4fc0a18141017a 0x18c00a80ae809b)))))) (q (q (q (q (q (w 0x148c2c28091009a 0x20c21d82f10152 0xac050404d8046 0x13602680168057) (w 0x20e07b846b138d 0x1f7400f86ab00ad 0xf421d80071026 0x20a00fc0c30cfa)) (q (w 0xf400f805780e6 0x1e200fc04d002e 0x3dc00b801f11f6 0x22cc0924091809a) (w 0x48408f86b30ce6 0x43404880d101ae 0x1e403980971206 0xf402680f7002e))) (q (q (w 0x414087401f803e 0x15ec0cd814300e6 0x50c039810d0046 0x1c40b8527009b) (w 0x7203cc017003e 0x2c6c23d8245008e 0x34c03484f91446 0x190c291842f0b0a)) (q (w 0x20dc03c885b0046 0x2f3c4224047803e 0x2112023c01f008e 0x16143f687070d56) (w 0x205c0238c1f10b6 0x1a600f8017000e 0x864122804106b1 0x18fc63489c1018a)))) (q (q (q (w 0x1174034886f0d2e 0x5c0238c1f10b6 0x8c00f8007102e 0xd6c02a801c802f) (w 0x74c09c812f03a2 0x8c17881510096 0x17342f98074803f 0xfc1a786170a82)) (q (w 0xbc40a88215039e 0x5c002803d0cd2 0x7c3f0403d8046 0x8c00b804f042a) (w 0x1f7402687e6807f 0x149c35286a70fc6 0xfc00b8007000a 0xbdc169800e807f))) (q (q (w 0x8c10a864b069e 0x1a4412787e6801f 0x3dc0028215003e 0x1060118017007e) (w 0x88460f86a70fcd 0x5c00280070082 0x3c01e4041807e 0xbc40a8804b003a)) (q (w 0x5c0e7821506b6 0x85400f81af0046 0x20fa007c023002e 0x8840078c1f0d4a) (w 0x10400b8005000e 0x2ec48d4007807e 0xa5a007c0230062 0x5e30087010cfe))))) (q (q (q (q (w 0x4200fc8690049 0x28dc2af85e101e6 0x1a8400380388063 0x21a01ec0070fbe) (w 0x29dc287851309be 0x238448d82050286 0x29441585270c9e 0x1a84414803d000e)) (q (w 0x130401ec0070fbe 0xfc11a803c807f 0x1a84074803c807f 0xbd4482403d807e) (w 0x7201fc02305e2 0x87c1414041822e 0xfe161803e808f 0x8c00382f1008d))) (q (q (w 0x1360118286808f 0xa0a027c02305a5 0x8c07240558046 0x1d601180e680d3) (w 0xbaa03cc02304c5 0x8c17640878046 0x25e01182f08123 0xb5204cc02304c1)) (q (w 0x8c0c740a18046 0x2ae01182fa8153 0xaca057c0230439 0x8c18b40b18046) (w 0x2ee011832e8173 0x49a05ec02306ad 0x8c1b640c18046 0x34e0118226818b)))) (q (q (q (w 0x512006c0230019 0x8c01440e18046 0x39601182148053 0x82a073c02302a1) (w 0x8c09a40e98046 0x3c6011817c81db 0x9a079c02302f1 0x8c02240278046)) (q (w 0x3d6011817e808b 0x41201bc023006d 0x17840fa40238046 0x3ee003802901a6) (w 0x19ca07fc03d1425 0x74c07484cb007e 0xfe003881f01ce 0x181c1e080cb02bd))) (q (q (w 0x246c1198a1f088a 0x193c06d84cb1182 0x193c3f1803f0af2 0x212429380ff108e) (w 0x1c01e881f014a 0x19ec1e580108197 0x3ec050865f01c6 0x171c06486431502)) (q (w 0x25c06a8847105a 0x148c003803d103e 0x148c04b80308143 0xc632180c90052) (w 0x36c2658233042d 0x2034039858304fe 0x149c3f1803f0062 0x20fc050864f103e))))))) (q (q (q (q (q (q (w 0x1c05288490196 0x9344164031807a 0xf4003881f0062 0x211435387e28063) (w 0x72018c03d0062 0x120c0f080810f52 0x2865298378807f 0x97426586171209)) (q (w 0x74c0738097007e 0x1fbc00387df0906 0x5ac32784f70d3e 0x1a7c22e86ab0fde) (w 0x2960038034807f 0x32e4de85af0109 0x39c0e984cb001d 0xc434f8061014a))) (q (q (w 0x11c16181f6801f 0x184007816b01d2 0x39c22e803f014a 0x2f3c018869f03a6) (w 0x28a2007c0310d4a 0x5c343829d151e 0x8cc0bd40178336 0x132c4a1803f888a)) (q (w 0xb84171803501b6 0x1c2938579002e 0xed408a864f0906 0xc401e89af01ba) (w 0xc200bc00f08ba 0xac4044047935e 0xae2a580070a4e 0x174c01186070141)))) (q (q (q (w 0x26f443a829d052e 0x66c62885790c9e 0x132c01f891a8047 0x8c17082e301b6) (w 0x117401e85270056 0x11c327800f002e 0x1c01a80308047 0x1c0a780d28057)) (q (w 0x8240ec82be807f 0x7d40718a05076e 0xfc2e885e10e2e 0x190c039858304fe) (w 0x1f7429180290192 0xf404b87e70fd2 0x8c01586ab08ba 0x3c00b80470062))) (q (q (w 0x2f3c22e803101ba 0x175a007c0310d4a 0xc400786ab000e 0x11fc457801c800f) (w 0x1a4019800f8176 0x62a00bc09b13fa 0x94461780d702ae 0x1f74011c25101a2)) (q (w 0x1ab43ef87e9002e 0x1f8c3f081430cfa 0x1a403a801c8053 0xa610980288057) (w 0x152018c0e90359 0x69c018403381e2 0xfdc3bf403d80f6 0x13f427c85110022))))) (q (q (q (q (w 0x204123800f09b6 0x14b2008c47f0176 0x1a44ec803f8232 0x50c008804780f2) (w 0x186217847f002e 0x50c40c88650045 0x7403a8032812f 0x18435080968067)) (q (w 0xa454280290156 0x17ec0f6881080c3 0x4e434285d10baa 0xfdc1de80011172) (w 0x31401184bd0022 0xb4416485ad0b7a 0x246c26f84e50586 0x193c074850f11c2))) (q (q (w 0x72008c4c70286 0x14c2544047808e 0xef42de88090002 0x8c53b89e707ee) (w 0x50c25e891b0466 0x444118139098e 0x4601480610c9e 0x1ec45788eb0159)) (q (w 0x3d2030c05308fe 0x7403c807580d2 0x10bc05d847f00c2 0x222c14a89bc803b) (w 0x20fc3ae85d10de2 0x28c0ed823f0462 0x3cc0fa8239034e 0x15407680bd0132)))) (q (q (q (w 0x20f409c80e9009a 0x17dc022404d800e 0x27417f80b30472 0x194038875d0292) (w 0x112030c13901d2 0x8e404e80770e2a 0x4fc0a082ff0eba 0x1340678061021e)) (q (w 0x20fa022c13901d2 0x17442f089cd038a 0x8c425d84cd0b82 0x2e6c17481a70146) (w 0x11416180a90ce6 0x15f442081390c9e 0xca022c007107a 0x19401d4033818a))) (q (q (w 0x40e2827f107e 0x13342e0808505c2 0x2a43398b9b0976 0x15f402280330586) (w 0x211c327801d101a 0x207c42080910d42 0xa40748011107a 0xb8c25c4011800e)) (q (w 0x4200ec8750e2e 0x2c4201dc007015e 0x2b403781411456 0x24406688af0eba) (w 0x5c023847f085e 0x10bc04880bb08fe 0xb240898094802f 0x37c4e486e50e26)))))) (q (q (q (q (q (w 0x28240b681411116 0x7fc28f805f0baa 0x15fc13f819b0f02 0x12ec119404780e6) (w 0xedc171801d0306 0x2b443a8c4d0e2e 0x11c41f81eb09b6 0x9fc420864f0086)) (q (w 0x1c039883d0afe 0x27e419f80468087 0x992023c57f0a3e 0x222c53a8a7f01de) (w 0x22405a404d8282 0x124c513832b079e 0xebc0a482530742 0xfdc3c6804d0eba))) (q (q (w 0x2104184823707d2 0x20fc406883d0afe 0x16dc00c405f800e 0x29d412180ef07d2) (w 0x1cc0a0888b009a 0x14ac55580368033 0x126400c81a302c6 0xb0c00e84db057e)) (q (w 0x19cc50f82330b7e 0x17c22c84b10cde 0xac023883f0c86 0x211c327827f0086) (w 0x5c40680730d42 0x10bc048857f1082 0xec41e8029103e 0xc2008c0070022)))) (q (q (q (w 0x7d200bc07b0356 0x3cc07881db0082 0x66321805501da 0x2c423d80fd01d5) (w 0x7630786230c42 0xae168808d0259 0x10ec01c894f0049 0x9601480110d42)) (q (w 0xbfc370813f0b55 0x4e406582df05c6 0xb0c1688ab3084a 0x25dc26588c1143e) (w 0x20f4423831501b6 0x4407480251082 0xa435080070052 0xde00380ae804b))) (q (q (w 0x1aec297818d0dc9 0xb44559866f0c0e 0x287c1348c7b088a 0x36c4bb84cb1182) (w 0x2104423803b8c9e 0x1c01b883d0afe 0x4401280290d42 0x17ec000807e8023)) (q (w 0x4e42de85bf00a6 0xfdc33782331016 0x131c0118a7713ce 0x20e43278143097a) (w 0x20bc41680af1066 0x1a8400380290022 0x22fc50040118052 0x2ec3cc800f048e))))) (q (q (q (q (w 0x1a401f80b8801f 0x11fc0298a23001e 0x3e21780910176 0x10043b180f9134d) (w 0x31401984bd07ee 0x4f2011c81701d2 0x52404f815d1446 0xfdc20084db0ec6)) (q (w 0x13c25e850f05d2 0x3c40b80230152 0x211426381430272 0x77c1c7400f90da) (w 0x1ec1a98017007a 0x1c02981390016 0x2bf400e80188017 0x174442d864306a2))) (q (q (w 0x445c89bd0baa 0xac50f805310c2 0xfdc005843f1476 0x214432788610cfa) (w 0xd94263814301d2 0x17e427284df09b6 0x2854003882701b6 0x54a005c8270286)) (q (w 0x209c06d800b0586 0x131c007882703ae 0x1c422886d10a2 0x4441b8845015e) (w 0xa2005c0070052 0x882005c00b0d42 0xe43f287df12a6 0x18f432584850c56)))) (q (q (q (w 0x2c043818901ca 0x1a6c3f187e1000e 0x1a9c005400f8016 0x1f8c00380af001e) (w 0x7ea005c00b0d4e 0x2c112800f88ba 0x66112800a8023 0x1174350802710d9)) (q (w 0x2172011c00b003b 0x960ac886d0186 0x3dc012858f018d 0x2c008802309c6) (w 0x119423187f28047 0x3dc27188531032 0x942a58159000e 0x36006886c804b))) (q (q (w 0x4401180250039 0x4435380190016 0x440f7800a8023 0x7600887e28033) (w 0x1940188193014d 0x15c416e8083101a 0x2c00880f7107a 0x13345e04023800e)) (q (w 0x210441e88e11736 0x96003800b0022 0xcc02280171019 0x273417180250586) (w 0x7b409986fb018e 0x2440748023107e 0x2c00c80f7003a 0x8ca00bc011108a)))))))) (q (q (q (q (q (w 0x1b84389816714de 0x8402e40238afe 0x172012c0f714fe 0x8c041806700d6) (w 0x31c4e682e309d2 0x20342c781330df6 0x645ad864f1082 0x30c41f883d01ee)) (q (w 0x15c00380110016 0x211400c800b002e 0x36400e86a70022 0x1f92005c0110016) (w 0x46003800b0d56 0x2a00bc9af0015 0x1aac00540138026 0x10943f481c48033))) (q (q (w 0xc3426588c1143e 0x2c00c80bf0a3e 0x2ed4009803b0ad6 0x4e008800b002e) (w 0x140c06582e10389 0xc3432781c70016 0x134c0b740198a3e 0x5043aa8093083e)) (q (w 0x2c355867d027e 0x1b9425d8a1e803b 0x743f480490032 0x6c28f8161061a) (w 0x6600586ab0fbe 0x11c355801b0fbd 0x2c00985a90032 0x2c5da80170022)))) (q (q (q (w 0x2c56c85a88033 0x4c00b80190022 0x2c35580be8027 0x15c42be857f0b52) (w 0x1f84008800b0026 0x2a009c00b0d56 0x2c3528013179e 0xc3462386e68027)) (q (w 0x181c30186810536 0x256423482e305c2 0x4c07b8011115a 0x106424380508033) (w 0x16fc26683c48037 0x52c05a87130116 0x1d54001841f041a 0x222c036836906d6))) (q (q (w 0x17a400d87dd05ba 0x19415c8019066a 0xe07b8b5b0106 0x2c2eb87e9001e) (w 0x3a4008801308ba 0x8cc2df80008033 0x30427484b11236 0x1bec3278b5b018e)) (q (w 0x3c07b8487016e 0x175c61d8c2d0fd2 0x2c07480190ade 0x1c008801308ba) (w 0x16c006800e8003 0x2a006c45d0a06 0x1fa400880130006 0x1d2001c00b0d56))))) (q (q (q (q (w 0x121c05b80790866 0x1aac0018c3b185a 0xd4003864f0016 0x2c2b98001001a) (w 0x60058bcf0026 0x2ed438984e90201 0x1cc033806b00ba 0x3dc5ad808302e6)) (q (w 0x5c00980110016 0x600586a50002 0x136c52a814d08d1 0xe07b81ed00b2) (w 0x12c04080e9005d 0x1fc4004809101d2 0x274019400b8002 0x52403e80e10166))) (q (q (w 0x21c425e815507ee 0x1fc407481390d42 0x244025800b0002 0x1fc4074808f0012) (w 0x400f40098002 0x1aac3f840098012 0x24005c8490002 0x1e345dd40098002)) (q (w 0x12f42fc802101a2 0x30b438f814315d6 0x1f9407b80030fce 0x2400780070fd2) (w 0x2400a80630d2e 0xe004802d0002 0x24001869716d9 0x2600089350007)))) (q (q (q (w 0xe00486a70005 0x2625e878d1711 0x21c406881070bf2 0x21a42bf81590212) (w 0x50c05780f710aa 0x3600380010006 0x40058001191a 0x17e42bf80088017)) (q (w 0x3c3f287e9004a 0x1c00180af0286 0x2c091800b0d2e 0x3e01b80028013) (w 0x2400586910059 0x2e34a800a8013 0x3443740098012 0xd940578c91000a))) (q (w 0xc00080071092 0x30a400140058012 0x400a80630246 0x1cc613800e800f) (w 0x2ee442240038006 0x1400480070006 0xb0002 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h12 h14 h15 h27 h28 h32 h33 h44 h58 h59 h64 h76 h78 h79 h91 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733367 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4094,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1081 21),Z2029,(R u57 Z2925 57)⟩,⟨Z183,Z1331,Z2252,Z3231⟩,⟨(R (R Z562 u76 76) u91 91),(R u101 (R u65 Z1692 65) 101),(R u79 Z2428 79),Z3635⟩,⟨Z925,Z1848,Z2663,Z3997⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1143 21),Z2064,(R u121 Z2942 121)⟩,⟨(R u79 Z335 79),Z1433,(R u101 Z2304 101),(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u14 Z684 14),Z1750,(R Z2511 u33 33),Z3694⟩,⟨(R u27 Z954 27),(R u37 Z1885 37),Z2689,Z4015⟩⟩,⟨⟨⟨Z87,Z4135,Z87,Z87⟩,Z1216,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R u65 Z434 65),Z1496,(R u14 Z2342 14),Z3351⟩,⟨(R u14 (R u12 Z788 12) 14),Z1782,Z2589,Z3823⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1911 37),Z2771,(R Z4035 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),Z2188,(R u121 Z3143 121)⟩,⟨(R u12 Z475 12),(R u27 Z1566 27),Z2387,Z3521⟩,⟨(R u85 (R u65 Z875 65) 85),Z1814,Z2640,Z3913⟩,⟨(R u21 Z1049 21),(R u37 Z1972 37),(R u120 Z2839 120),(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4103,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1104 85),(R u120 Z2043 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z191 u76 76),Z1338,Z2261,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1712,Z2444,Z3644⟩,⟨Z930,Z1862,Z2676,Z4001⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4122,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u121 Z2974 121)⟩,⟨Z373,(R (R Z1445 u76 76) u91 91),(R u101 Z2316 101),(R u128 Z3309 128)⟩,⟨(R (R u14 Z693 14) u142 142),Z1755,Z2547,Z3752⟩,⟨Z969,(R u101 Z1892 101),Z2697,Z4021⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1222,Z2154,(R u128 Z3097 128)⟩,⟨(R u65 Z446 65),(R u14 Z1510 14),Z2346,Z3375⟩,⟨(R u79 Z811 79),(R Z1791 u33 33),Z2593,Z3866⟩,⟨Z1018,(R u101 Z1933 101),(R u120 Z2791 120),Z4040⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4160,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1288,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3158⟩,⟨(R (R Z506 u76 76) u78 78),(R u79 Z1587 79),Z2399,Z3545⟩,⟨Z897,Z1822,Z2644,Z3981⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),Z2858,(R Z4073 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),(R u120 Z2049 120),(R u121 Z2933 121)⟩,⟨(R Z270 u5 5),(R u27 Z1353 27),(R Z2275 u76 76),(R u128 (R u120 Z3295 120) 128)⟩,⟨Z618,Z1726,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨Z934,Z1868,(R u120 Z2680 120),Z4005⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,(R u121 Z2096 121),(R u121 Z2978 121)⟩,⟨Z403,(R u21 Z1456 21),Z2329,Z3318⟩,⟨(R u79 Z752 79),Z1761,(R (R Z2562 u58 58) u178 178),Z3810⟩,⟨(R Z988 u91 91),(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37),Z4025⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4145,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1227 120),Z2164,(R u57 Z3111 57)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1520 14),Z2361,Z3488⟩,⟨Z830,Z1799,Z2613,Z3899⟩,⟨Z1037,Z1957,Z2806,Z4044⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4167,(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2217,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z516 12),(R u79 Z1599 79),Z2409,Z3551⟩,⟨Z903,Z1834,Z2649,(R Z3987 u32 32)⟩,⟨(R u85 Z1068 85),(R u101 Z1997 101),(R u128 (R u120 Z2899 120) 128),(R Z4078 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R u120 Z2054 120),(R u121 Z2937 121)⟩,⟨(R (R Z322 u5 5) u15 15),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u37 Z2287 37),(R u128 Z3300 128)⟩,⟨(R u79 Z657 79),(R Z1734 u33 33),(R u128 Z2477 128),Z3670⟩,⟨(R u27 Z944 27),(R u37 Z1875 37),(R u120 Z2684 120),Z4011⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1206 u32 32) u56 56),(R u121 Z2109 121),(R u121 Z2982 121)⟩,⟨(R u1 Z408 1),(R u85 Z1482 85),Z2335,Z3323⟩,⟨(R u79 Z772 79),Z1771,Z2577,Z3817⟩,⟨Z995,(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101),Z4029⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1242 57),Z2168,Z3129⟩,⟨(R u14 (R u12 Z471 12) 14),Z1539,(R Z2379 u78 78),Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R (R Z2619 u59 59) u179 179),Z3907⟩,⟨Z1041,(R u37 Z1961 37),(R Z2829 u56 56),Z4049⟩⟩,⟨⟨Z174,Z1319,Z2221,(R u128 Z3188 128)⟩,⟨(R u27 Z528 27),(R u128 Z1648 128),(R u79 Z2421 79),Z3611⟩,⟨Z920,(R (R Z1843 u44 44) u164 164),Z2656,Z3993⟩,⟨(R u21 Z1077 21),Z2016,(R u128 (R u120 Z2903 120) 128),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4098,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨Z186,Z1335,Z2254,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z566 12),(R u101 (R u65 Z1698 65) 101),Z2435,Z3639⟩,⟨Z926,Z1851,Z2667,Z3998⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨(R u79 Z343 79),Z1435,(R u101 Z2307 101),(R u128 Z3306 128)⟩,⟨(R u14 Z687 14),Z1752,(R u121 Z2516 121),Z3696⟩,⟨(R u27 Z956 27),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2690 120),Z4016⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,(R u120 Z1218 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u65 Z437 65),Z1500,Z2343,Z3352⟩,⟨(R u14 (R u12 Z790 12) 14),Z1785,Z2590,Z3824⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1913 37),(R Z2776 u56 56),Z4037⟩⟩,⟨⟨⟨Z139,Z4157,Z139,Z139⟩,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u14 Z476 14),(R u27 Z1571 27),Z2388,Z3522⟩,⟨Z883,Z1817,Z2641,Z3915⟩,⟨(R u21 Z1050 21),(R u37 Z1974 37),(R u120 Z2840 120),(R Z4070 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),Z2046,(R u121 Z2930 121)⟩,⟨Z247,Z1339,Z2263,Z3263⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1723,Z2450,Z3645⟩,⟨Z931,Z1865,Z2677,Z4002⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4123,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u121 Z2975 121)⟩,⟨(R Z375 u136 136),Z1447,(R u101 Z2317 101),(R u128 (R u120 Z3310 120) 128)⟩,⟨(R (R u14 Z695 14) u142 142),Z1756,Z2548,Z3753⟩,⟨Z972,(R u101 Z1894 101),Z2700,Z4022⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1224 120),Z2156,Z3102⟩,⟨(R u65 Z450 65),(R u14 Z1517 14),(R u14 Z2348 14),Z3384⟩,⟨(R u79 Z812 79),Z1796,Z2594,Z3867⟩,⟨Z1031,(R u101 Z1936 101),(R u120 Z2792 120),Z4041⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4161,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1305,Z2202,Z3166⟩,⟨(R (R Z507 u76 76) u78 78),Z1588,(R Z2404 u15 15),Z3546⟩,⟨Z898,Z1825,Z2645,Z3982⟩,⟨(R u85 Z1064 85),(R u101 Z1988 101),(R u128 (R u120 Z2887 120) 128),(R Z4074 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2050,(R u121 Z2934 121)⟩,⟨Z285,(R u27 Z1355 27),Z2276,(R u128 Z3297 128)⟩,⟨(R u14 Z628 14),Z1728,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨Z936,Z1869,Z2681,Z4006⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u121 Z2100 121),(R u121 Z2979 121)⟩,⟨Z404,(R u21 Z1461 21),Z2330,Z3319⟩,⟨(R u79 Z759 79),Z1763,(R (R Z2563 u58 58) u178 178),Z3811⟩,⟨Z989,(R u101 Z1901 101),(R u37 (R u21 Z2720 21) 37),Z4026⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1228 120),Z2165,(R u57 Z3112 57)⟩,⟨(R u12 Z462 12),Z1527,Z2366,Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),Z1800,(R (R Z2615 u59 59) u179 179),Z3901⟩,⟨Z1038,Z1958,Z2823,Z4045⟩⟩,⟨⟨(R u12 Z161 12),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2218,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z1601 u91 91),(R u79 Z2412 79),Z3608⟩,⟨Z904,(R (R Z1839 u44 44) u164 164),Z2650,(R Z3988 u32 32)⟩,⟨(R u85 Z1073 85),(R u101 Z1998 101),(R u128 (R u120 Z2900 120) 128),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4113,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),Z2055,(R u121 Z2938 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2290 37),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1735 u33 33),Z2483,Z3689⟩,⟨(R u27 Z945 27),(R u37 Z1876 37),(R u120 Z2685 120),Z4012⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1208 u32 32) u56 56),Z2117,(R u121 Z3027 121)⟩,⟨(R u1 Z415 1),(R u85 Z1487 85),(R u14 Z2339 14),Z3325⟩,⟨(R u79 Z773 79),Z1773,Z2583,Z3820⟩,⟨Z1001,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101),Z4031⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1245 57),Z2169,(R u121 Z3132 121)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1544,Z2382,Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,Z2630,Z3908⟩,⟨(R u21 Z1044 21),(R u37 Z1969 37),(R Z2830 u56 56),(R Z4066 u32 32)⟩⟩,⟨⟨Z177,Z1322,Z2222,Z3209⟩,⟨(R u27 Z532 27),(R u128 Z1650 128),(R u79 Z2424 79),Z3613⟩,⟨Z922,(R (R Z1844 u44 44) u164 164),Z2657,Z3994⟩,⟨(R u21 Z1078 21),Z2020,(R u120 Z2908 120),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4100,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1085 21),(R Z2035 u56 56),(R u57 Z2927 57)⟩,⟨(R Z188 u76 76),Z1336,Z2257,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z567 12),(R u101 (R u65 Z1703 65) 101),Z2437,Z3641⟩,⟨Z927,Z1853,(R u120 Z2674 120),Z3999⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1154 u151 151),(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨(R u79 Z346 79),Z1438,(R u101 Z2310 101),(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u14 Z689 14),Z1753,Z2537,Z3701⟩,⟨Z959,(R u101 Z1889 101),(R u120 Z2691 120),Z4017⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1219,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3052⟩,⟨(R u65 Z440 65),(R u14 Z1506 14),(R u14 Z2344 14),Z3359⟩,⟨(R u14 Z792 14),(R Z1787 u33 33),Z2591,Z3825⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1931 u166 166),(R Z2777 u56 56),Z4038⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,(R u121 Z1280 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨Z495,(R (R Z1577 u15 15) u32 32),Z2390,Z3524⟩,⟨Z894,Z1818,Z2642,Z3916⟩,⟨(R u21 Z1052 21),(R Z1983 u167 167),Z2850,(R Z4071 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u120 Z2047 120),(R u121 Z2931 121)⟩,⟨(R u14 Z261 14),Z1340,(R Z2272 u76 76),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1724,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨Z932,Z1866,(R u120 Z2678 120),Z4003⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4124,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1168 85),(R Z2086 u33 33),(R u121 Z2976 121)⟩,⟨Z400,(R u21 Z1449 21),(R u101 Z2320 101),(R u128 Z3313 128)⟩,⟨(R (R u14 Z697 14) u142 142),Z1758,Z2551,Z3756⟩,⟨Z981,(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37),Z4023⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1225,Z2158,Z3105⟩,⟨Z455,Z1518,(R u14 Z2349 14),Z3385⟩,⟨(R u79 Z813 79),Z1797,Z2604,Z3868⟩,⟨Z1035,(R u101 Z1937 101),Z2798,Z4042⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4165,(R u12 Z156 12),(R u12 Z156 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2205,Z3178⟩,⟨Z512,(R u79 Z1589 79),(R Z2406 u15 15),Z3547⟩,⟨Z899,Z1828,Z2646,Z3983⟩,⟨(R u85 Z1065 85),(R u101 Z1995 101),(R u128 (R u120 Z2893 120) 128),(R Z4076 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),(R u120 Z2051 120),(R u121 Z2935 121)⟩,⟨Z286,(R u27 Z1358 27),(R u37 Z2278 37),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R (R Z644 u5 5) u15 15),Z1729,(R u128 Z2473 128),Z3666⟩,⟨(R u27 Z941 27),Z1870,Z2682,Z4007⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4128,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1188,(R u121 Z2102 121),(R u121 Z2980 121)⟩,⟨Z405,(R u21 Z1462 21),Z2332,Z3321⟩,⟨(R u79 Z768 79),Z1765,(R (R Z2565 u58 58) u178 178),Z3813⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101),Z4027⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,Z2166,(R u57 Z3117 57)⟩,⟨(R u12 Z463 12),Z1533,Z2367,Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),Z1801,(R (R Z2616 u59 59) u179 179),(R Z3903 u32 32)⟩,⟨Z1039,(R u37 Z1959 37),Z2824,Z4047⟩⟩,⟨⟨Z164,Z1315,Z2219,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z521 12),(R u128 Z1639 128),Z2413,Z3609⟩,⟨Z906,(R (R Z1840 u44 44) u164 164),Z2651,Z3990⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2009,(R u120 Z2901 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),(R u120 Z2056 120),(R u121 Z2939 121)⟩,⟨(R u79 Z331 79),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 Z2291 37),(R u128 Z3303 128)⟩,⟨(R u14 Z674 14),(R Z1737 u33 33),Z2488,Z3690⟩,⟨Z946,(R u37 Z1879 37),(R u120 Z2686 120),Z4013⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4133,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1213,Z2135,(R u121 Z3028 121)⟩,⟨(R u1 Z421 1),(R u85 Z1490 85),Z2340,Z3327⟩,⟨(R u79 Z775 79),Z1774,Z2586,Z3821⟩,⟨Z1005,(R u37 Z1908 37),Z2753,Z4032⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2170,(R u121 Z3137 121)⟩,⟨(R u12 Z473 12),(R Z1550 u78 78),Z2383,Z3517⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,Z2636,Z3909⟩,⟨(R u21 Z1045 21),(R u37 Z1970 37),(R u120 Z2837 120),(R Z4067 u32 32)⟩⟩,⟨⟨Z179,Z1325,Z2250,Z3211⟩,⟨(R u79 Z551 79),(R u128 Z1651 128),(R u79 Z2426 79),Z3632⟩,⟨Z923,Z1845,Z2661,Z3995⟩,⟨(R u21 Z1079 21),Z2022,(R u57 Z2923 57),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1103 85),Z2042,(R u57 Z2928 57)⟩,⟨(R Z189 u76 76),Z1337,Z2260,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z576 12),(R u101 (R u65 Z1704 65) 101),Z2439,Z3642⟩,⟨Z929,Z1857,Z2675,Z4000⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4121,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1156 85),(R u57 Z2074 57),(R u121 Z2945 121)⟩,⟨Z353,(R (R Z1443 u76 76) u91 91),(R u101 Z2311 101),(R u128 (R u120 Z3308 120) 128)⟩,⟨(R (R u14 Z692 14) u142 142),Z1754,Z2541,Z3703⟩,⟨Z968,(R u101 Z1890 101),(R u120 Z2692 120),(R Z4019 u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4139,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u120 Z1221 120),Z2144,(R u128 Z3096 128)⟩,⟨(R u65 Z443 65),Z1507,(R u14 Z2345 14),Z3373⟩,⟨(R u12 Z795 12),(R Z1788 u33 33),Z2592,Z3854⟩,⟨Z1016,(R u101 Z1932 101),(R u120 Z2790 120),Z4039⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4159,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1282 u91 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3155⟩,⟨Z505,(R u79 Z1582 79),Z2394,Z3525⟩,⟨Z896,Z1819,Z2643,Z3917⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z2851,(R Z4072 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),Z2048,(R u121 Z2932 121)⟩,⟨(R u14 Z262 14),(R u27 Z1352 27),(R Z2274 u76 76),(R u128 Z3294 128)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1725,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨Z933,Z1867,(R u120 Z2679 120),Z4004⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1171 85),(R u121 Z2093 121),(R u121 Z2977 121)⟩,⟨Z402,(R u21 Z1452 21),Z2325,Z3317⟩,⟨(R u79 Z751 79),Z1760,Z2560,Z3767⟩,⟨(R Z983 u91 91),(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37),Z4024⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1226 120),Z2161,(R u57 Z3106 57)⟩,⟨Z459,(R u14 Z1519 14),Z2356,Z3445⟩,⟨Z823,Z1798,Z2610,Z3898⟩,⟨Z1036,(R u101 Z1938 101),Z2804,Z4043⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4166,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2206,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u79 Z1595 79),(R Z2408 u15 15),Z3550⟩,⟨Z901,Z1831,Z2647,Z3984⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R u128 (R u120 Z2896 120) 128),(R Z4077 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4111,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u120 Z2053 120),(R u121 Z2936 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u37 Z2281 37),(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u79 Z656 79),Z1732,(R u128 Z2475 128),Z3668⟩,⟨Z943,(R u37 Z1873 37),Z2683,Z4008⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1194,(R u121 Z2106 121),(R u121 Z2981 121)⟩,⟨Z406,(R Z1470 u157 157),(R u14 Z2333 14),Z3322⟩,⟨(R u79 Z771 79),Z1770,(R (R Z2567 u58 58) u178 178),Z3816⟩,⟨Z992,Z1905,(R u101 (R u85 Z2742 85) 101),Z4028⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2167,(R u57 Z3118 57)⟩,⟨(R u14 (R u12 Z470 12) 14),Z1537,Z2372,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R (R Z2618 u59 59) u179 179),Z3905⟩,⟨Z1040,(R u37 Z1960 37),(R Z2827 u56 56),Z4048⟩⟩,⟨⟨Z173,Z1316,Z2220,(R u128 Z3187 128)⟩,⟨(R u27 (R u12 Z522 12) 27),(R u128 Z1647 128),(R u79 Z2415 79),Z3610⟩,⟨Z908,(R (R Z1842 u44 44) u164 164),Z2655,Z3992⟩,⟨Z1076,Z2011,(R u128 (R u120 Z2902 120) 128),Z4084⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R u21 Z1142 21),(R u120 Z2057 120),(R u121 Z2941 121)⟩,⟨(R u79 Z334 79),Z1431,(R Z2299 u173 173),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u14 Z683 14),Z1749,(R u57 Z2490 57),Z3691⟩,⟨(R u27 Z953 27),(R u37 Z1880 37),Z2688,Z4014⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1215 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R Z429 u137 137),(R u85 Z1493 85),Z2341,Z3328⟩,⟨Z777,Z1775,Z2588,Z3822⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1910 37),Z2770,Z4033⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2181,(R u121 Z3138 121)⟩,⟨(R u12 Z474 12),Z1553,Z2385,Z3519⟩,⟨(R u85 (R u65 Z873 65) 85),Z1813,Z2639,Z3912⟩,⟨(R u21 Z1046 21),(R u37 Z1971 37),(R u120 Z2838 120),(R Z4068 u32 32)⟩⟩,⟨⟨Z180,Z1328,Z2251,Z3226⟩,⟨(R u79 Z556 79),Z1653,(R u79 Z2427 79),Z3633⟩,⟨Z924,Z1846,Z2662,Z3996⟩,⟨(R u21 Z1080 21),Z2026,(R u57 Z2924 57),Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
