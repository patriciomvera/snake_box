import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2754820 : Store4 := (node (node (node (node (node (lf 57349) (lf 16845856923) (lf 15638257833) (lf 3219847)) (node (lf 1237015) (lf 869298094524989600) (lf 2056403) (lf 126459138850916)) (node (lf 3154452519) (lf 14027432081) (lf 1148555359906676926) (lf 3154452519)) (node (lf 35737416622121) (lf 1843297) (lf 3457353) (lf 35737416622121))) (node (node (lf 11074183301) (lf 95509714830349899919622172) (lf 16980484269) (lf 117657408552976)) (node (lf 1946378261) (lf 56630687883271) (lf 16577781975) (lf 1946378261)) (node (lf 10920940892388331929608) (lf 122610110881991) (lf 3490067) (lf 10920940892388331929608)) (node (lf 11879686289) (lf 1876069) (lf 3424599) (lf 11879686289))) (node (node (lf 13356032135) (lf 7084401006900703232156) (lf 16040714415) (lf 123155772080156)) (node (lf 6509830173) (lf 7315529805) (lf 8523833435) (lf 6509830173)) (node (lf 4094042157) (lf 1024091) (lf 3424553) (lf 4094042157)) (node (lf 1387137825643986964) (lf 57731273482279) (lf 3391845) (lf 1387137825643986964))) (node (node (lf 3422724115) (lf 140200686117051) (lf 1007699) (lf 139650057355316)) (node (lf 55528894308389) (lf 14027448519) (lf 139105000128700) (lf 55528894308389)) (node (lf 3288719375) (lf 69825498701903) (lf 3408183) (lf 3288719375)) (node (lf 136901614280873) (lf 1908841) (lf 3285391) (lf 136901614280873)))) (node (node (node (lf 1204359) (lf 68723839311931) (lf 136904835899561) (lf 3391869)) (node (lf 188423) (lf 827461) (lf 9224480056518695862450) (lf 136354877866086)) (node (lf 6912598055) (lf 745555) (lf 3187075) (lf 6912598055)) (node (lf 35737416605713) (lf 123710025179345) (lf 3244363) (lf 35737416605713))) (node (node (lf 2617319431) (lf 139101174472891) (lf 139104127393965) (lf 1474612)) (node (lf 103914654638235) (lf 126458200121478) (lf 3080313) (lf 103914654638235)) (node (lf 6789194545579406164104) (lf 9076770979996205891734) (lf 3326229) (lf 6789194545579406164104)) (node (lf 7084346957107568115856) (lf 55531981545509) (lf 3178845) (lf 7084346957107568115856))) (node (node (lf 1140924421) (lf 4362592303) (lf 1144045712428351662) (lf 138548935098396)) (node (lf 35736342732817) (lf 15906513101) (lf 16980599003) (lf 35736342732817)) (node (lf 7315365933) (lf 794653) (lf 3244331) (lf 7315365933)) (node (lf 9002857885867424759972) (lf 13208364209916567371846) (lf 3359079) (lf 9002857885867424759972))) (node (node (lf 10403111059) (lf 1581121) (lf 679987) (lf 126456722931776)) (node (lf 10773132750418941878276) (lf 16040845519) (lf 2089087) (lf 10773132750418941878276)) (node (lf 7449468967) (lf 8523604059) (lf 3391803) (lf 7449468967)) (node (lf 136351858458792) (lf 8121032807) (lf 3359091) (lf 136351858458792)))) (node (node (node (lf 4630585349) (lf 35738221977629) (lf 68726792429645) (lf 3359103)) (node (lf 10134634630) (lf 13691822212) (lf 16980549861) (lf 139654889193596)) (node (lf 127005338427527) (lf 679957) (lf 3260675) (lf 127005338427527)) (node (lf 11879702697) (lf 123709957996704) (lf 3178833) (lf 11879702697))) (node (node (lf 4764917767) (lf 106115557138589) (lf 69826438291503) (lf 1867876)) (node (lf 6375612439) (lf 1477237857751449608) (lf 1121531563521933528) (lf 6375612439)) (node (lf 385069) (lf 15034163414) (lf 3522847) (lf 385069)) (node (lf 483379) (lf 13134568226422339960868) (lf 3375457) (lf 483379))) (node (node (lf 95118293082253) (lf 8523358271) (lf 15906709713) (lf 125355600674856)) (node (lf 123705863938193) (lf 15906480269) (lf 16846119099) (lf 123705863938193)) (node (lf 11611185293) (lf 1024029) (lf 3457327) (lf 11611185293)) (node (lf 9002857885867424645268) (lf 128108608413863) (lf 3506535) (lf 9002857885867424645268))) (node (node (lf 3556941843) (lf 1441187619047702560) (lf 2007267) (lf 123159664394326)) (node (lf 125905692598437) (lf 5436465169) (lf 1720444884832075838) (lf 125905692598437)) (node (lf 11879702695) (lf 8523604047) (lf 3375425) (lf 11879702695)) (node (lf 8254890043) (lf 66527500738601) (lf 3375481) (lf 8254890043)))) (node (node (node (lf 10000343173) (lf 68723839311901) (lf 16980484325) (lf 3506559)) (node (lf 120409073885339) (lf 6912925767) (lf 16712130791) (lf 120409073885339)) (node (lf 26940786663461) (lf 52232641372183) (lf 3449251) (lf 26940786663461)) (node (lf 106114751766697) (lf 6913040483) (lf 3490133) (lf 106114751766697))) (node (node (lf 11208351879) (lf 139101174472861) (lf 16040911055) (lf 2080894)) (node (lf 10551960982613844508686) (lf 1794255) (lf 1121530463204868280) (lf 10551960982613844508686)) (node (lf 1532079) (lf 1007707) (lf 3211559) (lf 1532079)) (node (lf 29140480991253) (lf 9003056068993060733092) (lf 3228003) (lf 29140480991253))) (node (node (lf 113261375774854) (lf 516143) (lf 130857723101360) (lf 105565196386356)) (node (lf 1351717) (lf 7449747535) (lf 8389500989) (lf 1351717)) (node (lf 8707709976289488437388) (lf 69825498701915) (lf 3424565) (lf 8707709976289488437388)) (node (lf 170428463366166) (lf 8781695141208057757862) (lf 3178861) (lf 170428463366166))) (node (node (lf 3556941829) (lf 869299194305118384) (lf 2023651) (lf 125359358771296)) (node (lf 125906229436549) (lf 123709085573265) (lf 140203773386943) (lf 125906229436549)) (node (lf 12819226767) (lf 140202833862871) (lf 3522881) (lf 12819226767)) (node (lf 12685107355) (lf 15638257893) (lf 3473785) (lf 12685107355))))) (node (node (node (node (lf 141838207991812) (lf 1548349) (lf 136904835915945) (lf 3277179)) (node (lf 188435) (lf 1613893) (lf 2056371) (lf 136354743648356)) (node (lf 2751782919) (lf 15101206673) (lf 1148553160883421374) (lf 2751782919)) (node (lf 35737416622097) (lf 6510338081) (lf 3490121) (lf 35737416622097))) (node (node (lf 13221666949) (lf 95509714816837451367415836) (lf 15906480301) (lf 123154966773776)) (node (lf 4093878299) (lf 127008023109831) (lf 2039929) (lf 4093878299)) (node (lf 10920940892388331913224) (lf 9076798002144061571270) (lf 3522835) (lf 10920940892388331913224)) (node (lf 12953460905) (lf 59930430972003) (lf 3473751) (lf 12953460905))) (node (node (lf 1122313) (lf 1564735) (lf 140203773452495) (lf 125354795368476)) (node (lf 4362346513) (lf 630853) (lf 8523833403) (lf 4362346513)) (node (lf 7315267629) (lf 745501) (lf 3522857) (lf 7315267629)) (node (lf 1387141674136010772) (lf 61029808365607) (lf 3457381) (lf 1387141674136010772))) (node (node (lf 1812127763) (lf 140200686117039) (lf 1007667) (lf 117660629778496)) (node (lf 55528088969221) (lf 14966989007) (lf 139105000063164) (lf 55528088969221)) (node (lf 7449485359) (lf 8523620447) (lf 3424567) (lf 7449485359)) (node (lf 136902151184553) (lf 66527500755045) (lf 3309935) (lf 136902151184553)))) (node (node (node (lf 9798992004) (lf 33539064504349) (lf 16712016041) (lf 3416479)) (node (lf 5838659591) (lf 565253) (lf 16980582645) (lf 138553901154406)) (node (lf 6912532487) (lf 679955) (lf 3195139) (lf 6912532487)) (node (lf 35737416572945) (lf 123710025179297) (lf 3260747) (lf 35737416572945))) (node (node (lf 4764803079) (lf 139100906021045) (lf 1135037413527748780) (lf 1572928)) (node (lf 846764701413228684) (lf 4765294601) (lf 25233924200) (lf 846764701413228684)) (node (lf 8560118009301034123428) (lf 9076798002144061472918) (lf 3326235) (lf 8560118009301034123428)) (node (lf 434227) (lf 13134568226422340206660) (lf 3277149) (lf 434227))) (node (node (lf 2751537157) (lf 532543) (lf 16040960209) (lf 139648446742556)) (node (lf 53330676293661) (lf 14027432077) (lf 16980598971) (lf 53330676293661)) (node (lf 12685025453) (lf 8389402701) (lf 3260715) (lf 12685025453)) (node (lf 9002857885867424759956) (lf 13208364209916567371814) (lf 3408231) (lf 9002857885867424759956))) (node (node (lf 1220629) (lf 35738221944865) (lf 1666398938913718322) (lf 136352327729216)) (node (lf 10773348923201055662084) (lf 8781650092566125265038) (lf 69827243532351) (lf 10773348923201055662084)) (node (lf 4228243471) (lf 69825364418639) (lf 3277117) (lf 4228243471)) (node (lf 136352328261800) (lf 66527500754985) (lf 3391859) (lf 136352328261800)))) (node (node (node (lf 2483200005) (lf 68723839311925) (lf 68726792429613) (lf 3383707)) (node (lf 1946378259) (lf 1630279) (lf 16980549813) (lf 1946378259)) (node (lf 95668787273862) (lf 565269) (lf 3293443) (lf 95668787273862)) (node (lf 106114751783057) (lf 1013431976446263456) (lf 3375445) (lf 106114751783057))) (node (node (lf 4765048839) (lf 139101174472885) (lf 1648378493358686254) (lf 1884262)) (node (lf 6375858209) (lf 1477237857751433224) (lf 1121531563521933496) (lf 6375858209)) (node (lf 163831125229612) (lf 16644776150) (lf 3178789) (lf 163831125229612)) (node (lf 417811) (lf 9003074085041039229124) (lf 3490145) (lf 417811))) (node (node (lf 112711552966797) (lf 516155) (lf 130857723298000) (lf 126455112319016)) (node (lf 123708011454621) (lf 1695823) (lf 2072701) (lf 123708011454621)) (node (lf 15906218149) (lf 12839492374438240419868) (lf 3244337) (lf 15906218149)) (node (lf 170428463464486) (lf 131407143297191) (lf 3539303) (lf 170428463464486))) (node (node (lf 29139004465157) (lf 1441187619047604256) (lf 2007251) (lf 125358687682646)) (node (lf 125906229469349) (lf 6510223377) (lf 1720444884831944766) (lf 125906229469349)) (node (lf 12819243183) (lf 123710025195735) (lf 3408193) (lf 12819243183)) (node (lf 8254906427) (lf 7047258153) (lf 3408249) (lf 8254906427)))) (node (node (node (lf 13221568645) (lf 33538661785629) (lf 15906676941) (lf 3539327)) (node (lf 102265051635858) (lf 5839052807) (lf 16712130775) (lf 102265051635858)) (node (lf 22542605918217) (lf 1540282755446358086) (lf 3514795) (lf 22542605918217)) (node (lf 11879686313) (lf 194620404039779) (lf 3539285) (lf 11879686313))) (node (node (lf 13355835527) (lf 139100905971885) (lf 16040911023) (lf 98966515908636)) (node (lf 10551960982613844475918) (lf 14631420108) (lf 2056315) (lf 10551960982613844475918)) (node (lf 12483674284) (lf 1126021967331868826) (lf 3309863) (lf 12483674284)) (node (lf 33538661720085) (lf 9003074083391570215076) (lf 3309923) (lf 33538661720085))) (node (node (lf 7674638256168252850316) (lf 8523341871) (lf 130857454665904) (lf 123157382692916)) (node (lf 29140078370853) (lf 6375989319) (lf 1711436586065690684) (lf 29140078370853)) (node (lf 1433647) (lf 53332690001999) (lf 3506485) (lf 1433647)) (node (lf 1396149972701069334) (lf 9076843046387410583718) (lf 3244397) (lf 1396149972701069334))) (node (node (lf 10182836931262867980292) (lf 869299194305118368) (lf 2023635) (lf 126458870415456)) (node (lf 810742502202318980) (lf 14027448465) (lf 1148555360443678942) (lf 810742502202318980)) (node (lf 16040583343) (lf 140202833862863) (lf 3547567) (lf 16040583343)) (node (lf 16845873339) (lf 136904835916005) (lf 3506553) (lf 16845873339))))) (node (node (node (node (lf 1106053) (lf 35738222026805) (lf 16712016101) (lf 3309947)) (node (lf 5838659603) (lf 630853) (lf 1859795) (lf 138553766936676)) (node (lf 6912548903) (lf 1728595) (lf 9408965512754617893054) (lf 6912548903)) (node (lf 35737416605737) (lf 6510223393) (lf 3162443) (lf 35737416605737))) (node (node (lf 13221798021) (lf 106115557187765) (lf 139104127590605) (lf 1277980)) (node (lf 2214830101) (lf 117661570228358) (lf 25233924200) (lf 2214830101)) (node (lf 97318121824421) (lf 8191327264458147414166) (lf 3178773) (lf 97318121824421)) (node (lf 11879653521) (lf 57731139264549) (lf 3490135) (lf 11879653521))) (node (node (lf 1140924423) (lf 4362592315) (lf 140203773452463) (lf 126454307012636)) (node (lf 6509830161) (lf 893005) (lf 13946306041455445753914) (lf 6509830161)) (node (lf 4094009381) (lf 794701) (lf 3162411) (lf 4094009381)) (node (lf 103916265447589) (lf 56631493189671) (lf 3506533) (lf 103916265447589))) (node (node (lf 82814444134824463330082835) (lf 105565935583406) (lf 811091) (lf 123158187999296)) (node (lf 55528894341157) (lf 16040730831) (lf 1139548161054703804) (lf 55528894341157)) (node (lf 4228243495) (lf 69825364451415) (lf 3506487) (lf 4228243495)) (node (lf 105565532881064) (lf 7047274597) (lf 3342703) (lf 105565532881064)))) (node (node (node (lf 1409359877) (lf 68723570860085) (lf 1117020816129425576) (lf 3441021)) (node (lf 712727) (lf 6778560517) (lf 16712114405) (lf 139653412798566)) (node (lf 10847144907794660253702) (lf 14698602707) (lf 3227907) (lf 10847144907794660253702)) (node (lf 11215841098488869093392) (lf 123709958062288) (lf 3293515) (lf 11215841098488869093392))) (node (node (lf 1543626759) (lf 139100906021021) (lf 1957999) (lf 1753174)) (node (lf 846763051944411276) (lf 1477237857751449668) (lf 25233924200) (lf 846763051944411276)) (node (lf 8560081976655523119240) (lf 9076798001593970114710) (lf 3359007) (lf 8560081976655523119240)) (node (lf 3959857203) (lf 13134568226422340206628) (lf 3342685) (lf 3959857203))) (node (node (lf 2751602697) (lf 8523358271) (lf 16040960177) (lf 98967321215016)) (node (lf 53330676293649) (lf 15906480325) (lf 17114816731) (lf 53330676293649)) (node (lf 15906250925) (lf 1024077) (lf 3309867) (lf 15906250925)) (node (lf 9002839869819446395028) (lf 13208337187768711561254) (lf 3424615) (lf 9002839869819446395028))) (node (node (lf 29139004465171) (lf 11806208975238779502624) (lf 2023669) (lf 138551351017536)) (node (lf 10773348927599370608644) (lf 1712209) (lf 69826438225983) (lf 10773348927599370608644)) (node (lf 7449600047) (lf 6376054863) (lf 3326269) (lf 7449600047)) (node (lf 1531963) (lf 7047274537) (lf 3539315) (lf 1531963)))) (node (node (node (lf 4630683653) (lf 35738221912093) (lf 1639370194458083372) (lf 3408255)) (node (lf 10404369013426366930962) (lf 5839118407) (lf 16443547829) (lf 10404369013426366930962)) (node (lf 126455515504774) (lf 186922480205844) (lf 3326211) (lf 126455515504774)) (node (lf 12953460911) (lf 123709555343520) (lf 3391829) (lf 12953460911))) (node (node (lf 9597689991) (lf 106115557073053) (lf 1648386740299874350) (lf 2031736)) (node (lf 6375563287) (lf 181425459019852) (lf 1121531563521802424) (lf 6375563287)) (node (lf 1433773) (lf 16644833497) (lf 3227941) (lf 1433773)) (node (lf 12550840499) (lf 9003074085041039229092) (lf 3514795) (lf 12550840499))) (node (node (lf 918828891648401540) (lf 8523341883) (lf 130857723297968) (lf 136350717116456)) (node (lf 123708011454609) (lf 5436465223) (lf 8389615725) (lf 123708011454609)) (node (lf 15906349229) (lf 1826911) (lf 3375413) (lf 15906349229)) (node (lf 170428463464470) (lf 9076870068535266394310) (lf 3211625) (lf 170428463464470))) (node (node (lf 1946329093) (lf 1441187618913386528) (lf 2007219) (lf 126458199326806)) (node (lf 125905424130181) (lf 12396644407632502292496) (lf 1720444884026638398) (lf 125905424130181)) (node (lf 12819226791) (lf 140202833862875) (lf 3440961) (lf 12819226791)) (node (lf 94905178124558541550665754) (lf 8121032745) (lf 3424633) (lf 94905178124558541550665754)))) (node (node (node (lf 11074117765) (lf 68723570810925) (lf 15906676909) (lf 1179664)) (node (lf 119859250946194) (lf 6912794631) (lf 17114783975) (lf 119859250946194)) (node (lf 10920940892388331929636) (lf 1540282755446358038) (lf 3547567) (lf 10920940892388331929636)) (node (lf 106114751766673) (lf 15504023779) (lf 3359063) (lf 106114751766673))) (node (node (lf 11208417415) (lf 139100905971869) (lf 17114718415) (lf 105563585773596)) (node (lf 1318945) (lf 1679437) (lf 8523849851) (lf 1318945)) (node (lf 1417261) (lf 794715) (lf 3375401) (lf 1417261)) (node (lf 1387141674136125476) (lf 9003074085041038983332) (lf 3342691) (lf 1387141674136125476))) (node (node (lf 7674638256168252833928) (lf 1040447) (lf 129757943038128) (lf 125356405981236)) (node (lf 55528357437477) (lf 7449731143) (lf 139105000128748) (lf 55528357437477)) (node (lf 3288719399) (lf 69825498701911) (lf 3522869) (lf 3288719399)) (node (lf 106115288703145) (lf 9076870068535266164902) (lf 3309933) (lf 106115288703145))) (node (node (lf 85771907383428) (lf 869299194305052832) (lf 2023603) (lf 138553498501216)) (node (lf 1026915284316102788) (lf 15101206733) (lf 1148555360443678910) (lf 1026915284316102788)) (node (lf 8781505959783715618958) (lf 140202699612375) (lf 3375433) (lf 8781505959783715618958)) (node (lf 12819325107) (lf 128108608659625) (lf 3539321) (lf 12819325107))))) (node (node (node (node (lf 1204357) (lf 35738222026781) (lf 15638241449) (lf 3342715)) (node (lf 5838659603) (lf 6778626117) (lf 1859763) (lf 139653278580836)) (node (lf 56627600613383) (lf 712787) (lf 3162371) (lf 56627600613383)) (node (lf 26941055115281) (lf 1585320401457250336) (lf 3195211) (lf 26941055115281))) (node (node (lf 1543577607) (lf 106115557187741) (lf 139104127590573) (lf 1376296)) (node (lf 4093911069) (lf 126457663250566) (lf 25233924200) (lf 4093911069)) (node (lf 101716705222823) (lf 9076798002144061571222) (lf 3227925) (lf 101716705222823)) (node (lf 12953460881) (lf 59930162520101) (lf 3539287) (lf 12953460881))) (node (node (lf 2751537159) (lf 69823350956091) (lf 131407143362735) (lf 136349911810076)) (node (lf 6510092321) (lf 14027432133) (lf 17114833147) (lf 6510092321)) (node (lf 7315234853) (lf 1024097) (lf 3195179) (lf 7315234853)) (node (lf 6936804533563976614036) (lf 61029808136231) (lf 3539301) (lf 6936804533563976614036))) (node (node (lf 10134659219) (lf 139650796044462) (lf 811059) (lf 125357211287616)) (node (lf 55528894275589) (lf 14966972615) (lf 139104597409980) (lf 55528894275589)) (node (lf 3154436111) (lf 6376087639) (lf 3522871) (lf 3154436111)) (node (lf 136352328261812) (lf 57731273498665) (lf 3482023) (lf 136352328261812)))) (node (node (node (lf 2483101701) (lf 35738221977645) (lf 1941613) (lf 3506557)) (node (lf 5838659591) (lf 125907840311429) (lf 16712114357) (lf 139654620758136)) (node (lf 127005338443943) (lf 14698569875) (lf 3252619) (lf 127005338443943)) (node (lf 106114751783081) (lf 123709958062240) (lf 3342667) (lf 106114751783081))) (node (node (lf 2617434119) (lf 106115557138605) (lf 69826438291535) (lf 1835104)) (node (lf 846764701413179532) (lf 1477237857080344584) (lf 136904835801273) (lf 846764701413179532)) (node (lf 8560118009301034123400) (lf 136904298930391) (lf 3440927) (lf 8560118009301034123400)) (node (lf 3557187603) (lf 13134550210374361710628) (lf 3318163) (lf 3557187603))) (node (node (lf 79174032212100) (lf 69823350956079) (lf 16040927441) (lf 105564391079976)) (node (lf 106113677893777) (lf 13758931085) (lf 17114816699) (lf 106113677893777)) (node (lf 12684992677) (lf 630813) (lf 3326251) (lf 12684992677)) (node (lf 9002857884217955877012) (lf 13208364209916567142438) (lf 3457383) (lf 9002857884217955877012))) (node (node (lf 1946329107) (lf 1441187619047702576) (lf 2056437) (lf 139650862661696)) (node (lf 99517413531813) (lf 6510223439) (lf 1720444884832075870) (lf 99517413531813)) (node (lf 91277957943850287122137102) (lf 8523604055) (lf 3350935) (lf 91277957943850287122137102)) (node (lf 4228358203) (lf 8121032805) (lf 3252619) (lf 4228358203)))) (node (node (node (lf 4630814725) (lf 68723839311917) (lf 1639378441399271468) (lf 3441023)) (node (lf 120407060603027) (lf 6912860231) (lf 17114800375) (lf 120407060603027)) (node (lf 1384489) (lf 1761367) (lf 3350935) (lf 1384489)) (node (lf 11879702673) (lf 1859683) (lf 3473749) (lf 11879702673))) (node (node (lf 13355786375) (lf 139101174472877) (lf 17114718439) (lf 2064508)) (node (lf 10551960982613844508694) (lf 1695949) (lf 1121531562716496056) (lf 10551960982613844508694)) (node (lf 1532077) (lf 778331) (lf 3309861) (lf 1532077)) (node (lf 1482805) (lf 8707908163813707907236) (lf 3195235) (lf 1482805))) (node (node (lf 95667176464518) (lf 8523341883) (lf 1071986469257216176) (lf 139649252048936)) (node (lf 105563922071696) (lf 6376005711) (lf 8389615677) (lf 105563922071696)) (node (lf 15906218125) (lf 53332690034775) (lf 3391797) (lf 15906218125)) (node (lf 170427658059798) (lf 9076870068535266394278) (lf 3228009) (lf 170427658059798))) (node (node (lf 3557007381) (lf 106115557171361) (lf 2056439) (lf 139652339056726)) (node (lf 125906229502117) (lf 15101206735) (lf 14093884496544365527102) (lf 125906229502117)) (node (lf 16040452263) (lf 123710025162959) (lf 3506497) (lf 16040452263)) (node (lf 12819341499) (lf 13282196222757368004648) (lf 3449251) (lf 12819341499)))) (node (node (node (lf 13221601413) (lf 68723570810909) (lf 16980484301) (lf 85771570872336)) (node (lf 1286173) (lf 56630687948871) (lf 17114783959) (lf 1286173)) (node (lf 10920940888539839889416) (lf 1540278906820018198) (lf 3383707) (lf 10920940888539839889416)) (node (lf 12953460909) (lf 15436906723) (lf 3408215) (lf 12953460909))) (node (node (lf 13355901063) (lf 139100905906333) (lf 17114718383) (lf 117658213859356)) (node (lf 4362346525) (lf 663629) (lf 8389615675) (lf 4362346525)) (node (lf 3288703013) (lf 8389402715) (lf 3408169) (lf 3288703013)) (node (lf 1387141674136125460) (lf 1892455) (lf 3375461) (lf 1387141674136125460))) (node (node (lf 1543675923) (lf 8523341871) (lf 1007715) (lf 126455917625396)) (node (lf 29139809902597) (lf 7449862223) (lf 1139548161054703804) (lf 29139809902597)) (node (lf 4228259887) (lf 6510338135) (lf 3359031) (lf 4228259887)) (node (lf 136902151184565) (lf 9076870067985174806694) (lf 3211631) (lf 136902151184565))) (node (node (lf 98966046916740) (lf 869299194036617376) (lf 2056419) (lf 139653010145376)) (node (lf 1368103) (lf 123709085556881) (lf 1148555360443547838) (lf 1368103)) (node (lf 1450033) (lf 140202699579599) (lf 3408201) (lf 1450033)) (node (lf 12819325083) (lf 16712016103) (lf 3187075) (lf 12819325083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a4e05f824b04e1 0x71e0e3847503a1 0x9740e8c4bd09e5 0x1a56183831c88eb) (w 0x98613082630275 0x1702230c46109e5 0x11bc27145c18c16 0x184c2ce44e389ce)) (q (w 0x157a2bec57d09cf 0xd8c23a46978c26 0x182630586088d33 0xede1db84710779) (w 0x4cc12d810103a5 0x143c299854901d6 0xc283850d0a12 0x11ec24084fa877b))) (q (q (w 0x13cc23181d48d37 0x146c30b85650d3b 0x1a7e2d085a50a32 0x234350c1ab03a9) (w 0x1a9626384dc8d47 0xc7a353c6130c21 0xc72354c307011a 0xc1c046836f0d3e)) (q (w 0xc9423d832a8d57 0xcae0ba8114864b 0x137223dc48b0d49 0xe641e446a588ee) (w 0x184430985f08d5b 0x1382358c4a90d5f 0x184c2c946b3898e 0x182c2b946b58b3a)))) (q (q (q (w 0x12e423684b68d6f 0x12e63008586896f 0x161e11984930d65 0xe1c30886130b61) (w 0x1ad635a83148b63 0x17a628f85e908d5 0x168a2acc5f70ab1 0x155235cc5cf0bce)) (q (w 0x182c2ca46bb8d2e 0x16ce2da85b28d7b 0x18d235bc6b70aad 0x1afe313862b03c6) (w 0x18aa360c48b0969 0x137a361c62703ba 0x93427946c5898e 0x1b2630985708d8f))) (q (q (w 0x4ea365c6970ae1 0x59c0e946cd8332 0x68c140416782d6 0x1b3e2af81d282d7) (w 0x138a368c1ab0381 0x16bc2c646d38832 0x1b5609982b50a9a 0x138236bc49b0969)) (q (w 0x153a36cc4930466 0x17ca2a7c1330a2e 0x12a436dc5570c16 0xc6a36fc6d10dbb) (w 0x119c1d746e188c2 0x8f424984e08dc7 0x1b9e265813a8dcb 0x155a374c24304e5))))) (q (q (q (q (w 0x107c27145578c16 0x16642da855a8dd7 0x1bb618a81c10ab7 0x179c2cb46ef8356) (w 0xebc18a86f18b86 0x1bd626386e48de7 0x1662364c6c90c21 0x125c25945998b6a)) (q (w 0x1be61a386368def 0x138a37dc1e10965 0x17dc2fa46fd881e 0x1bfe25385f58aea) (w 0x1af42f9470184e6 0x1c0e18384a9062a 0x16fc2e4c6130b91 0x130626084f28e0b))) (q (q (w 0xc52383c4c90675 0x1534099470988d2 0x12d624b84b48a9b 0x25e18780970675) (w 0x9c2187c4610639 0x156430644618d96 0x183612681d28ab3 0x1186126846103a5)) (q (w 0x15062a085f70ae9 0x177a268c4d10911 0x10cc25cc2b50972 0x185c2d286e08aeb) (w 0x158c2b285190a36 0x1466126835d03a6 0x1b2e30b85f70b41 0x118c23486c70636)))) (q (q (q (w 0x12c228cc35d0a32 0x131c27d46e18932 0x185c2fb85628e17 0x1c3627981d30ac7) (w 0x1432387c04d0c39 0xc2a487118bde 0x8ac11d813a8e27 0x1c5e12881d08e2b)) (q (w 0xad400187110b11 0x1c660d581bc8e23 0x15fa38dc35d0635 0x74a38ec5950c16) (w 0x8fc09d471f8356 0x3841d7423f845a 0x145628b85148e43 0x1a6228bc4650755))) (q (q (w 0x44a308c51f0c22 0x16d42d247238082 0x472393c5650e4b 0x93438f472981c2) (w 0x122626484888e57 0x132c15d84290275 0x8fc27184e10992 0x6ac12e81d28853)) (q (w 0x146c2b280ff0e5b 0xa4c1ae831b0b4a 0x1464315472f860e 0x18a424784b303be) (w 0x3fc24c82930e5e 0x107c15d472f87a2 0x138c399c4c90e63 0xd24312823d0dca)))))) (q (q (q (q (q (w 0xa8c31483470c6e 0x189239ac72f0c5a 0x84c10886370852 0x189421486f88e6f) (w 0x43c39b84610196 0x6dc07f826903ca 0x97438644298356 0x3fc31b84bd06c6)) (q (w 0xec239bc1ab0c72 0x18c414480e107e6 0x16fc22a840f0832 0x9740e9855f0a3e) (w 0x78c08981710e6e 0x6ac214862b0d7e 0xf4c02080ff0946 0x12cc397862d0546))) (q (q (w 0x18e439a83d10932 0x10a424586f88853 0x146c2b2871e8853 0x146e121831b0b4a) (w 0x146c2afc1e10c51 0x5d43168113060e 0x13ec27e832106aa 0x122c26384b10966)) (q (w 0x1be402080ff0526 0xf4c1e884990852 0x146e14486668853 0x9c2397c3070635) (w 0xaea35bc1bf0d6e 0x116c22a82e10846 0x116c0a684528e6b 0x11bc19084fa8e6f)))) (q (q (q (w 0x12c239cc4b3096e 0x13f4190873b88de 0x1cdc215473d8a06 0xb9c152473f88a6) (w 0x44a3a0c4fb05cf 0x140a3a1c171024e 0x133c09d42e785ce 0x1d1e39381d68e8b)) (q (w 0x160a3a4c2e108b5 0x123c37d45838b6a 0x143c28680028df7 0x143e28f86ce8a1b) (w 0x9e228fc48d0765 0x9f2367c17502e2 0x114a3a5c17502e2 0xb24215474d85da))) (q (q (w 0x13423a7c45508b6 0xa2432e44d1861a 0x150e28e85428ea3 0x4ea2b3c51d0acd) (w 0x14742ae4753821e 0x157638981328a3b 0x74a2a4c5490265 0x117c1d5471388ce)) (q (w 0x16262c482b48eab 0xed2112c2250275 0x17042bf47578832 0x1d6e2e0853e8eb3) (w 0xc522c0c5e70b01 0x109c1da471d8e3a 0x1d7e24c84b28ebb 0xa3b0c46309e5))))) (q (q (q (q (w 0xc7a283c5090a0e 0x92c0ec45098e8e 0x1d8e26384fc8e8f 0x1aaa02dc05100b5) (w 0x23428446ab84ba 0x1d9e125871e8ecb 0xc7a3b4c21f0c79 0x8920edc1db0e4e)) (q (w 0x1cf41734225845e 0x1ce4237874085cf 0x5d417347398966 0x1d12173c0410226) (w 0x6fa39ec4cd0e6a 0x1cf43a046bb8d76 0xf443a182e7021e 0xb9e02083d30932))) (q (q (w 0xde4197873b09f5 0xf4424c82e70c5e 0x126439c842907a6 0x18e41e983d10082) (w 0xf462a1811c85cf 0x76a1e9c6130b7d 0x115239cc25d011a 0x13da164c45b0592)) (q (w 0x89239dc3c908be 0x64e13f827b0326 0x982112c4050965 0x67613d8281033a) (w 0x185a36bc32f0dad 0xffc259473d8bee 0xe741ed47418932 0x1b5a3a1c49907f6)))) (q (q (q (w 0xddc19146d7891e 0xc341b983228ed7 0xcb41c583288edb 0x89c11a813a8653) (w 0x1dbe35c831e844f 0x172a3b8c0d30501 0x10c436a47738c16 0x15f41574775885e)) (q (w 0x11d61b784748eef 0x119c2da85d10799 0x169618f81db0b4a 0x17322e8c6f10755) (w 0x179c2e746f18e7a 0x16563b985948b9f 0x1cf618387510629 0x1dce17b83770725))) (q (q (w 0x170a3bcc373071d 0x120c0e545c38bce 0x1df627385f08ef7 0xc72357c6af0949) (w 0x1dfe18384a50efa 0x742365c6cb0d29 0x106426f47818d5e 0xebc1e9859c8f07)) (q (w 0xe6414c8289063e 0xdbc365847487a7 0x11fc27e4475811a 0x11c424381c88d97) (w 0x1e1621b84fa890f 0xaca28ac5150005 0xa642d24787809a 0xc5405080b68f13))))))) (q (q (q (q (q (q (w 0x184c2fb85930a5e 0xa2418e859d0b42 0xe641e5452f860e 0x168638e82ae8b3b) (w 0xf322bcc57b0af1 0x1e2e14c871d8732 0x138a3c6c0bf0a5d 0x1d1427e478f82a6)) (q (w 0x18943c686308f23 0x24002807c8f27 0x17362fb85cc8f2b 0x4ea2fbc355071d) (w 0xf52114c2370452 0x15ec2984797873a 0x1e6625e84f08a63 0x1e6e25485f504e5))) (q (q (w 0x140c27f843f0e89 0x75412184fe8f3b 0xeea3cfc4630976 0x140a1ddc4dd08fe) (w 0x3f2280c50108ee 0x1d7200ec01d02a2 0xf943c541518922 0x1d1e04687468a07)) (q (w 0xa1ddc4910775 0x142c00145138a26 0xe28880028a17 0x192288c52100c9) (w 0x151409940658a46 0x148e2a381328a43 0x5ba099c54b0265 0x15a40fa416f8aa2)))) (q (q (q (w 0x15162c282b483eb 0xad22a3c58b0569 0x163c15a454b8b1a 0x15462dc839a856b) (w 0xe6a2b4c5bd0735 0x16ec1cd45858b6e 0x162e2f5846a8737 0x1312235c5ed08d5)) (q (w 0x181c262458d8c06 0x131630284c48b1f 0x7d2296c6130a59 0x182c2c541f58c16) (w 0x5be2f3816e8b17 0x192288c5b50a21 0x17fc29040658af6 0x15162ff85448a43))) (q (q (w 0x148a285c6010a15 0x18042c245238c02 0x149e2f785268af7 0x175a29ac5ef0a69) (w 0x17bc2a845858bde 0xe2f080028aa3 0x151a099c5e10265 0x16bc28945478bc2)) (q (w 0x152e2d7854a8a27 0x14a2295c56f0a55 0x15bc2b645298ade 0xf4e1f283d28adb) (w 0xec22b7c6ff04e9 0x1b8c0de45af81c2 0x94438045b581c2 0x84410986488b6f))))) (q (q (q (q (w 0x6bc0d6855c8b73 0x155c2e085b48b77 0x16f604681d48b6b 0x159c0ea45d78496) (w 0x132c0cd82408bc3 0x106427184dd08ba 0x114a2f3c4070922 0x6fa2f5c41b05fa)) (q (w 0x17b60d584a70db6 0x12a42f7c5f504e1 0x17be2f784a68bff 0x1806200843708a9) (w 0x1c2c27f817b04c9 0xd9c2a54603898e 0x1bfc349460586da 0x182e1f786868c0f))) (q (q (w 0xdec309c2f70719 0x1b8e1f786848c93 0x92c0d586bb0d45 0x17d62fa84a88d77) (w 0x722349c2190d26 0xc2438846ff8042 0x1c240df475d8616 0x1b9a3c5c5570d7a)) (q (w 0x1b9e27184e1029a 0x3f23d0c4c709fd 0x7240e5802102a6 0x8627184e10906) (w 0x16721acc3590981 0x6cc0ea44c1820a 0x1e9624f87a08f47 0x13823d3c37d0575)))) (q (q (q (w 0x4cc2b547a98996 0xf32111c2230267 0xd8c27a456b820a 0x118c0e947ab84ba) (w 0x1ebe08181d68f5b 0x9f212bc25709e5 0x58c27847b18486 0x58c27a47b382be)) (q (w 0x176420b47b582be 0x50c16087b78a8a 0x5743d687b28f73 0x15142c847bb82be) (w 0x1efe23383cc8f7b 0x17a23e0c15f03a5 0xc41e643a7874e 0x58c0ae859c8063))) (q (q (w 0x140421b868a8b3b 0xb6c16f83c88f87 0xc601780308f8b 0xeaa3e3c43708b5) (w 0xb141d847c98732 0x120c27047cb8586 0x124c11987cd839e 0x91c26184f28f9f)) (q (w 0x1f4e16283aa8fa3 0xc23e6c4930f99 0x103c26e47d58732 0x1f6620983b08faf) (w 0xe9a3edc24704e1 0x1d5426d43a789aa 0x1f7e26c83b08fbb 0x47a3f0c42101f9)))))) (q (q (q (q (q (w 0x1c04e47e38026 0x7600e80fd015a 0x1c2a04ec4c309e1 0x108436247e5887a) (w 0x10523f3c4930476 0x10ca3f4c54b0bba 0x8243ed45e58bca 0x6040c2854c8fb7)) (q (w 0x12b430885f08fd7 0x15c435384f28c23 0x9cc2a081208fdb 0x1fc62bc82708fdf) (w 0x1b523f6c7ed04e1 0x107c26e47d18fa2 0x9cc36484f48fe7 0x1fde26584e48feb))) (q (q (w 0x1e423fcc2610f39 0x1e460cf819504c2 0x47a3fdc289055d 0x4141d7875b8eb6) (w 0xb741e647fd8732 0x4141cc83e70982 0xf540bb813a8fff 0x108423f84cb07b6)) (q (w 0xf72400c4e309c2 0xfc04848038876 0x11fc1eb48058646 0x201e1ff843709f6) (w 0x10a427d847f07a9 0x201e1ff8807086e 0x1c32404c5670ba5 0x14f2405c4c30362)))) (q (q (q (w 0x1504136450f8a1e 0x15061a3866c84db 0x4ea406c23d0dd5 0x9820cfc19f032a) (w 0x69c14047e78fce 0x15c434b81d4901f 0x72e37f81ca9023 0x1cfa37fc4bd09dd)) (q (w 0x125c258473f887a 0x72c3f081c89027 0x1f8623b847d09be 0xbbc15682db070d) (w 0x205e08a812c902b 0x2066124810903a5 0xf2240dc10b03ad 0xc8a16ac2d905aa))) (q (q (w 0x51c074481d86fa 0xf5417383d681d3 0x136a173c49709d2 0xbcc1c3481f8426) (w 0x208e1f484a49043 0x1244412c41909b9 0x20a62f984a4904f 0x20ae24e84370f21)) (q (w 0x1b12416c40f0755 0x10fc1148279089a 0x1084271482f8ec6 0x20ce04686949063) (w 0xed241ac3e90ca5 0xf5a07bc41d01ee 0xe1a41bc3d50852 0x17c4252483986be))))) (q (q (q (q (w 0x20f61ce83b49077 0x1162417c7e7105d 0x1234112483f85da 0x1eda421c4971083) (w 0x1a941124845828e 0x1e82112c48d0832 0xa2437946a5892e 0x212637884f0908f)) (q (w 0xc522e8c5d10629 0x1ac427845178a2e 0x1df425446b1897a 0x5ae0ee816a8efb) (w 0x6fa425c6970be1 0x1a4048484d8356 0x21460d585d6909f 0x1a7e1ae824d0d3d))) (q (q (w 0xe422adc55b037d 0x12743c248538606 0x10f41bd85008f0b 0x215e1f884a690ab) (w 0x6fa3c1c4910f05 0x8e4271485980ee 0x131c11b84de90b7 0x169a42ec4270922)) (q (w 0xf442e345e18bc2 0xbe617c839287a3 0x9c242fc51d0b8d 0x7fc27f48119022) (w 0x62c13942018402 0x218e0d5858a90c3 0x1264432c3ff0961 0x21a6069839090cf)))) (q (q (q (w 0xc9a435c4050961 0x9ca01fc323007e 0x12c2436c24b018e 0xa42437c48b0936) (w 0xcbc25848718dd6 0x11cc25848738936 0x21de14883b890eb 0xb9a403c499100d)) (q (w 0x7141da4879886e 0x1466082851890f7 0x12aa10fc21f037d 0x120401f487d87ea) (w 0x6ac10f487f88ee 0x5ae119816a843f 0x9d2440c3790719 0x10643fb45f58bea))) (q (q (w 0x1c1e1b987069107 0x9ba2adc55b0629 0x133419d4885849a 0x102c25b488786ea) (w 0x222e12681d49113 0x13d2446c30d007d 0x131c3c145b18b62 0x123c0ef84b2911f)) (q (w 0x224e11e86d29123 0x2256263823d0f05 0x115237dc40b0df5 0x1152172c45d05ca) (w 0x32c13848978882 0x226621e845a8197 0x129244dc2a70645 0xc34193489d87de)))))))) (q (q (q (q (q (q (q (w 0x228620e83b6913f 0x209624884c71049 0x162a3ebc7d70755 0x122c25948a38372) (w 0x1f92453c3ff114b 0xbdc39f47e586f6 0x63c366473f856e 0x10ec0c88454831f)) (q (w 0xf52366c4e3047e 0x128415248a9893a 0xaba455c3d707b2 0x22b628182990236) (w 0x22be21b849d07b9 0x53c458c02501f5 0x137423f83b50a3e 0x18f2459c4190da6))) (q (q (w 0x8fc3fb48b5847a 0x1e428a47f78276 0xc3438348b780e2 0x5540fb813a8e0f) (w 0x6fa45cc4e109ba 0xc3440e45bb8b76 0x1ebc075481d893e 0x15242898535011e)) (q (w 0xcc18f47af8a9a 0x17c42b384e703ae 0x1a5245dc08f0bfa 0x1a8c04685650e4a) (w 0xf4e18383d2917b 0x17ba3b7c76f0799 0xeba45fc219017e 0xd7c3bf48c18512)))) (q (q (q (w 0x231612882709187 0x1e82362c41f0d89 0x20ea463c49f06f2 0xc0c1ca483b8d2e) (w 0x232e20584b29193 0x233621b849d0ec5 0x13c2467c3ff10e5 0xb3414845638ac6)) (q (w 0x1414240832c91a3 0x234e20a84da8a0b 0x22aa401c10f1005 0x1d3a455c3d905c2) (w 0x80c37e48d5886e 0x20a62ab882891af 0x8a236ec6dd0379 0xb8c1ca48d9887e))) (q (q (w 0x21e61ff887885c7 0x1c7a425c84b0ecd 0x9414848db9076 0x107c17e845c91bb) (w 0x238611c86ea91bf 0x1c72471c437054d 0xf8c3ea471d87c6 0x20de24c88368fab)) (q (w 0x200a441c4911105 0x11b43f048038802 0x8624980208fc3 0x1ff2459c48d1165) (w 0x100436647fd87ce 0xf6423c83dc8d9b 0xf761f384c087b3 0x20ba260c4051165))))) (q (q (q (q (w 0x122c359482f8926 0xfac1f886809167 0xcf41a282b491cb 0x1c861cc872091cf) (w 0xc5241ac3f51069 0x235c2d748e99146 0x12ac2f985c10b6a 0xc42ae45af87de)) (q (w 0x6f40af81ef00be 0x1c7c0eb811d0382 0x6ac2b385430a3a 0x5040de41ef820a) (w 0x150c28e81ef023a 0x4720f7c1050356 0xf9c2ce816d0a1e 0x144a287c3dd020a))) (q (q (w 0x75c00a803100be 0x170434b81c1075e 0x6ac29f853d0aae 0x4141f380e10732) (w 0x7bc00681c0802b 0xeba0f7c1ab0a3a 0x47c0f785c70556 0xf342a680150557)) (q (w 0x143c1cc810507ce 0xf3200ac0e10356 0xe6408283e70556 0x143e07381c08557) (w 0x22922cec4c90dc9 0x165428148d78816 0x23ae45683ae8b2b 0xeba166c2cd09c5)))) (q (q (q (w 0xe3a42fc1c110be 0x1c4c1e548ed8666 0x23be0b1815f0e27 0x23c61cc82990791) (w 0x8ee210823b09c5 0x10fc0aa88b90f39 0x107c15d83750e16 0x131c3f286b309ba)) (q (w 0x195e1f8865691e7 0xcb247ac299063d 0x75a47bc49f061a 0x1ea47cc0870366) (w 0x3b247dc5070a4a 0x61c17a48fd827e 0xd8c1af8676830f 0x23fe22283d88cef))) (q (q (w 0x2341b7825d061d 0x240612e8780861f 0x31606080c50c3d 0xebc1d58147082d) (w 0xb8c1c7461f88ca 0x21c04788fa85c7 0x127c1bc832c9207 0x241e17e8390920b)) (q (w 0x242612e808d03b1 0x1ada485c2bf070d 0x9441b18761018e 0x144c29d810c8d6f) (w 0x2e401685148a77 0x1cc050806d016e 0x2dc01680b880db 0x1b403888b7012a)))))) (q (q (q (q (q (w 0x242c16c82b50a56 0x16cc2b8852d070e 0x130c35b82710aee 0x13d4063835909e6) (w 0xad2016c36304a2 0x1fc430d406d916e 0xb60638251005a 0x1ce07585130a6d)) (q (w 0x211a050c32f0d81 0x89c3b840b78732 0x15c6067827c8a5b 0x1c7a2bbc2430d45) (w 0x424218825b0ac6 0x6ac07081c08ac7 0x23643b141c18d7e 0x55c0aa80ae8d6f))) (q (q (w 0x6fc00980728d83 0xb844714073837a 0x5540a6827c8ee3 0xa6c45b8568829b) (w 0x4e412047f18532 0x17c47d4139826a 0xd6c1ab858880bf 0x211e0b184328483)) (q (w 0x1c42108c21110b1 0x3fc1eb4859850a 0x238e1fc83d691b3 0x24361eb804107a9) (w 0xc52487c83b03a5 0x2343bf49118512 0x244e04685a48eff 0x243e0d58105121d)))) (q (q (q (w 0x41438f491587d6 0x7441b48774922f 0x52400a491989e2 0x6ac48b81bd04aa) (w 0x14f42e486970aae 0x38429f85c1075a 0xeb200ac3e70732 0x127427e43d187a2)) (q (w 0x14fe2a785e48a7b 0x155e1da88b10765 0x114a2f2c0bf0b6d 0xd3c2c4491b8606) (w 0x247628688fb0686 0x159c353876103a5 0x145248fc5fd0be2 0x5241d64085810a))) (q (q (w 0xfc44d43ad828a 0x1c8614487209243 0x159c2e487bf03a5 0x41425585fd0be2) (w 0x11b423e81c88f7f 0x249625e84da9247 0xab2493c0d90385 0x14623acc3ab0eb2)) (q (w 0x3840de45198532 0xebc07483aa9253 0x1f563ea851281d3 0xbd2495c5210bb1) (w 0xa341d742f58f7a 0xa8438e47bd81c6 0xa1c3e94107820e 0x276123809c850f))))) (q (q (q (q (w 0x1c762a481030a19 0x1f4e25f820d09b5 0x14e2496c0330a29 0x1532497c10d0a46) (w 0x2142498c24f048e 0x1162428c5fd0ace 0x4fc0de49338606 0x1a9c273830e926b)) (q (w 0x1b52187c4ad0be2 0x23446142d985b2 0x9bc08c871e9187 0x5940b683ca8233) (w 0x24de06385ee8797 0x105a41fc83f070d 0xeac49cc50d0bb6 0xe640f7811e9277))) (q (q (w 0x1e428641ef81c2 0x24fe06e854c927b 0x1bfa4a0c3390bd1 0x16ac1a9494385ba) (w 0xd0415a45478a8e 0x251620984da8b57 0x251e08288f90e21 0x22d24a4c3071221)) (q (w 0xb6c2a248b58466 0x253612186b09297 0x82019c033023d 0x16a41a940218466) (w 0x25464498686929f 0x1b542ec84bf11a5 0x136a2ecc3410a8a 0x17644a748d3897e)))) (q (q (q (w 0x934278494f8a8a 0x19b444a866e92a7 0x17a231ec6670c7a 0xd3415a44c5898a) (w 0x1a444a8864a912b 0x47c47e812092a3 0x4ce099822091fb 0x22561b2836b1129)) (q (w 0x255610780e50385 0x18da4a2c2171289 0x18a431c86250dea 0x21604282b48deb) (w 0xd0436a8209129d 0x234e10488d2929f 0x255e14582950e21 0x190a4acc1f10bd1))) (q (q (w 0x256e26388250dca 0x18a431b85870c71 0xd0c1a7871092bb 0x343f1495f80ea) (w 0x3400981228fc7 0x258e107888492c3 0x16ba12bc4c304ad 0x36c1de45af8512)) (q (w 0x22a21dec0e10356 0x25961fc8437073a 0xd4c2d482950a89 0x152c1cd49678586) (w 0x17a44b4c2950532 0x25ae161896709ae 0xa544b4854b0989 0xd341a08588898b))))))) (q (q (q (q (q (q (w 0x255c1cd894092db 0x1b4418a80e10586 0x250614c83070356 0x25be38f811b0565) (w 0x7c619c81f10b1d 0x25c631b8229111d 0x25ce03c80df0da1 0x163c15f81f312dd)) (q (w 0x16b4189833906a6 0x7c40de496f80ee 0x17a44b681ab12de 0xa5418381ab0fe2) (w 0x74c0f985e883e3 0x19b4412866683e7 0x13144ac81be852b 0xc1c4b48957035e))) (q (q (w 0x249c1dd44c58536 0xeee20c86d30406 0x1fc6142829b12ad 0xad418f808b116d) (w 0x1c418382850fe2 0xc7c0158032850b 0x22c18f40338116 0xc7c04385068117)) (q (w 0xb0c1a989670b52 0x144604385108b53 0x17a416f83cf0735 0x16344a082b50202) (w 0x144c28a83bd0f5e 0x82c05185110006 0x25cc2e485670bf6 0x6fc19b88bb0be2)))) (q (q (q (w 0xc1c18a82c30356 0x1b4406d85f30d7a 0xe25585fd0a3a 0x14342628087063d) (w 0xc2d4835d0482 0x1af418a83370586 0x14744b984e70be6 0x6ac45d85f10bfa)) (q (w 0xf3a001c3070956 0x906082891709da 0xc1c04681f1063d 0x1c428688b709ce) (w 0x17ec2c1856706de 0x25cc3bf80030be2 0x6ac45d85fd0a3a 0x14f2001c3070956))) (q (q (w 0xd7c00141f1886e 0xcdc1a940038efe 0x16b403b80e10f96 0xd6c4734353916e) (w 0x38436888b706a6 0xc1c0d588bb0006 0x17042fe851d0efe 0xac2001c4ab0be6)) (q (w 0x17242b483cf0236 0xd4e2fd85830be2 0x12741ce843711c5 0xa6c02382ae877b) (w 0xd340c085d8898b 0x9bc059856e89db 0xd4a276c4ed0167 0x21c16b82df0a2a))))) (q (q (q (q (w 0x25ac2f4831f010a 0x6fc1a3834d09ae 0x139c18a86d1066e 0x25cc2f986bd06a2) (w 0x22ec2f885fd0a3a 0x21618384ab0356 0x25b21a9c105079d 0x1c429ec50d06da)) (q (w 0xc1c0d588bb010a 0x12ac2fe851d12e6 0x1c7a042c0030efe 0x1534080872902be) (w 0x1c4106821d0a26 0x21407086d1037a 0xc0d589731176 0x17f42b385430a3a))) (q (q (w 0x18ba001c3070956 0x24c288408591da 0x22e14d808a82bf 0xb5c18f80270561) (w 0xbc18f402785b6 0x14dc14d804711fa 0x9e00080270a96 0x151c03784c512bd)) (q (w 0x9c38844c58626 0xeca29bc36706da 0x1bc4af456988fe 0xc7c0d9895680df) (w 0x15be183808d0bae 0x160c29b81b302bd 0x13ae27585e882bf 0x159c3a381030add)))) (q (q (q (w 0xcdc2f884e70bfa 0x1af418383150586 0x57a29bc4ab0be6 0x150c1b685470516) (w 0x17ec2f884e70bfa 0xc1c18a82c3066e 0x57e25585f30d7a 0x163624e84450e15)) (q (w 0xfe41d945a98e2a 0x176604387a28b5b 0x161c35985a90cd1 0x13ac2ec45a98926) (w 0xa2c28a44eb8366 0x13ae183839b09d6 0x145400b8011023d 0xef432f401191f2))) (q (q (w 0x254208fc65d0cc2 0x41408f806f12b6 0x159c3a380ff0206 0x18ea08fc4ab0bfa) (w 0x1314270834f0472 0x198432c8491098e 0xd3c31e47118cba 0x1c4431c84c50b0e)) (q (w 0x57c2fd8583023e 0x12ac1b3836d06de 0x4141de868a823f 0x47c31b44c581fe) (w 0x18f63bf8003023f 0x17a22d6c39d0b59 0x134c31e47118362 0x7ce0d881f28e53)))))) (q (q (q (q (q (w 0x1e8e47c87e300f5 0x1ca63bf835f0e51 0x18ca3d7c3bd0cd1 0x17a431c879f093a) (w 0x12fc388479f80c2 0x25840c382b2897f 0x1e7c03d4187801a 0x40425f854d030e)) (q (w 0x149c2a885910f46 0xd344b686050a8a 0xdbc1b6811f06a2 0x230c1aa8003011a) (w 0x17c42fe85430ace 0xc4c19b85fb0b06 0x47e3bf83070956 0x139c183808d11e9))) (q (q (w 0x47e08f84ab0be2 0x4407f81050f5d 0x199c337836d056a 0x19b41a680270ace) (w 0x17ec2c183150e52 0x47c2f986bd066e 0x17f42a185f109ce 0xc1c3bf80030956)) (q (w 0x4408284ea830f 0x61c1b588950a96 0xc5419b834d004e 0x150c35e84e70b06) (w 0x17cc2f885fb0ace 0xc1c33684ab0bfa 0x47c39480030efe 0x18940698084830f)))) (q (q (q (w 0xd5425183170c5e 0xd441a381870efe 0x61c1af815e830f 0x47e08f80030efe) (w 0x2ce27681850165 0x17a408e83c50735 0x85c26b87eb01da 0x152c29a80b30412)) (q (w 0x18418f82db12da 0xc18388fb00be 0x18242fe85430af2 0x12ac2f884e70be6) (w 0xd343bf8337023e 0x6141b6894e80bf 0x47a030c9610302 0x40c3a340b38d26))) (q (q (w 0x12ac2fe856700be 0xd3403080b3023e 0x17f42a1877f0166 0x47c25585f30c12) (w 0x9242a6405f9186 0x1dfc02f853680c3 0xd2431e405f823e 0x131434240b380be)) (q (w 0x4208fc69101db 0x47c3d18315004e 0x2cc1a288e70a52 0x18f41ad835d06ae) (w 0x1af4273858300be 0x17c42fd85670a86 0x1ca425585fd0be6 0x46001877f060e))))) (q (q (q (q (w 0x1f62013c2530da9 0xb6c144802701ba 0x23e42ec831f0202 0x17f42b38307010e) (w 0x139c2f9834d0b82 0xcdc00888570be2 0xcc29e405f8efe 0x17f42a1877f060e)) (q (w 0x17c42b85f109ce 0x1dfa059c011051a 0x44146805f0a7a 0xb6c12c8026823f) (w 0x23c081831f03b2 0xc1c05980dd023e 0x139c1a685fd0ace 0xcdc00888570be2))) (q (q (w 0x9c2de40b38efe 0x215c1a685fd0ace 0x1f8c080836d0022 0xcc209846711f6) (w 0x150c00183b1075e 0x17c427385c10bfa 0xc5402f877f066e 0x17cc35e83070166)) (q (w 0x1492019c01110ae 0x240c03d831f1296 0x2cc18a80330026 0x1dfc183833700be) (w 0x17cc1a686bd0006 0x4442b85f109ce 0x119c2eb403386a2 0xc019895c80bf)))) (q (q (q (w 0xa1c3de894680f7 0x159c1cc87ff020e 0x17242f985c10bfa 0x2ce00888570be2) (w 0x196433685a90cdd 0xcc1aa800300f6 0xdbc3bf83370166 0x17c14340038efe)) (q (w 0x159c01980110a8e 0x12ac2f985c10bfa 0x1dfc19b88c30006 0xce289893e8023) (w 0xd3c4af856f0629 0x1d1c00885d90206 0x159c183836d0496 0x139c2f986bd0bfa))) (q (q (w 0xcdc00184ab0be2 0x24c03240038efe 0x17e149831e8023 0xab2032c1ab1175) (w 0x22da03dc2db05ae 0x8bc130409380ca 0x41e130827a8167 0x47e20380f11141)) (q (w 0x57e23e81b50c05 0x6f2049c3070125 0x24b418f418788c6 0x92c04687470bb2) (w 0xb5e1b68367056a 0x6f4039813f04dd 0xd5e1e2810c80e7 0xd6e102820f0a99))))))))) (q (q (q (q (q (q (q (q (w 0xe6e2038419076d 0x18a21e2c399075d 0x1402262c62500ee 0x82436a44d7885a) (w 0x1e6c2f781830312 0x344315861d0496 0x18bc04280bd01a6 0xdb41aa84a3062e)) (q (w 0x18dc3128337069a 0x60e1a88636810b 0x134c37a4085810a 0x18c414683148313) (w 0x139c16b882500ea 0x17cc2f885670d7a 0xd3c31584ab0bfa 0xc1c04285870312))) (q (q (w 0x30c30e407586be 0x1d603a8628810b 0x17b412c821d004d 0x17f42b380930d46) (w 0xd3419b82b5094a 0x66c09d402780ea 0xdb401341898322 0xb5e1af862e804f)) (q (w 0x17a2275c53301d5 0x142c2c7853906ae 0xc5403c80710126 0xc7c12c82530586) (w 0x234351854703ae 0xcdc001802706da 0xc1c03282d70702 0x1af42fe85670356)))) (q (q (q (w 0x12942f884e70be6 0xea4075402780ea 0x141c2c785330bd2 0x28c10d85110a2a) (w 0x6fc18a80170416 0x9c03b83510da2 0x17c42fd851d0d7a 0x1940d585fd0be6)) (q (w 0xc1838075094a 0xe3bf8639066e 0x1ba2013c14f09c5 0x6bc008407582fe) (w 0x83c07281bc8023 0x28e1a4864a8127 0x124c119877b0db1 0x6be145885881cb))) (q (q (w 0xa1a16bc16d0865 0xa143c5c10732 0x211c1374003861e 0xbdc1c8430f89e2) (w 0xd5e3d9826e863f 0x1c403c850d12d9 0x200c45c4391862a 0x106424885688753)) (q (w 0xab2219c827080e 0x50449a44ed857e 0x23d435c85028a0f 0x102424686f68a17) (w 0x1af40d783148a23 0x19742ca873c8a4b 0x14a6201875e8a4f 0x17a299c43b07ad))))) (q (q (q (q (w 0x344464405f89ce 0x14f600186348a6f 0x15161ae869f0d29 0x151e20c84070769) (w 0x20da2a8c4270275 0x4c481456f8876 0x73423e84b28027 0x163e0798409091e)) (q (w 0x16460e6847d11ad 0xabc03d800d1239 0x171427385830e5e 0xebc043808f0b7e) (w 0xe6414c80b707a6 0xf5a03dc289060e 0x14f22d4c4f1085a 0x10b43a645bd8df6))) (q (q (w 0x18cc14c88f1055a 0x80c24c87dd081e 0x170c30786370512 0x165c2cc85c90b02) (w 0xc1c14483150b26 0x73403589230816 0x14f42de848f08fa 0x1ec31946058c62)) (q (w 0x16f4302849901b2 0x22222dec6310a7a 0x14a431946058662 0x1ac2c8460f891e) (w 0xb0449c4591891e 0xabc1568087001e 0x139c2c0808b11ea 0x17442c98597028e)))) (q (q (q (w 0x1ec06c8591062a 0xe6414484d3060e 0x16f429e860f0532 0x8c46845918c62) (w 0x232a011c3b9076a 0x163e2c7802308f2 0x16f60798409091e 0x11e423e80230399)) (q (w 0x14f42de859088fb 0xa8408585a48b23 0x16462c886288543 0x19622d2c48b0ded) (w 0x13c22dec63b0472 0x78431a460f82d2 0x1dda2c8c0030b22 0x214a31ec08b0536))) (q (q (w 0x5ec11f469381a2 0x1ae60bd88b88d3f 0x125c26386a50e16 0x1ba607a82908d4b) (w 0x11fc28f83b5058e 0x1bd6246840909ba 0x18a2158c5810561 0x186439d45918b22)) (q (w 0xc6c2d187250b9e 0xa7e14f836b085e 0x163e20480f30b1d 0x1bee221849d0e15) (w 0x163e24781e10b1d 0x89c13f81750a65 0x1c46238846d01a6 0x23a2394c39d10f1)))))) (q (q (q (q (q (w 0x23d41e9859f0d7a 0xf4e1cc8289060e 0x162c18a81b9075d 0xe421d7c6bd0b82) (w 0x39c37743918116 0xd5e12783568b17 0xf62377c2930635 0x5c3c54747885a)) (q (w 0x11b423c83b8802f 0xabc01483cc8e9b 0x1d7e12588bc8053 0xd0436a435f86be) (w 0x24ac20a4777869a 0xf4c26a83aa882b 0x167c2e083990512 0xe421e9c30711ea))) (q (q (w 0xd9c35e8725050a 0x22f42b0856506da 0xc1c35d824b0d46 0x164431582858426) (w 0x100c25b43678c6e 0x1aa439385d68723 0x34c38882808ac3 0x175e1a886248acb)) (q (w 0x100c2eb81a30ac9 0x159631781e30a52 0x2341e947118c66 0x14f41b385910e22) (w 0xbb415843d3868e 0x4bc22d85a30086 0x9fc0ba817b0d52 0x175c0d180d30a5a)))) (q (q (q (w 0x123429486330532 0x18c431781e30816 0xf4c29e8367068e 0x11c443c40438c6e) (w 0xac6085855c84ff 0x162a1b3c2930e8d 0x178434a43d3851a 0x15760d5888a8a5b)) (q (w 0x1822c5c4210275 0x8fc3594061848a 0x209c23f85468bc3 0xa0c21946958922) (w 0x1d1e10180ae8e23 0x8b411f8189112d 0x220c0c482e4845b 0x8b62038419045a))) (q (q (w 0xbdc172c2fd0575 0x209c2f384c90ef7 0x1dfe0a281328bcf 0x6ac126808d0a59) (w 0x1f5a3cfc36f0b22 0xebe2e083af0976 0x1d7a2f0c5e10989 0x17842c6875f86aa)) (q (w 0x1aea2c6c48b036e 0x18cc2c684e10406 0x16362458639098e 0x23c41aa842d0e15) (w 0xebc2cf85cb0e5e 0x122c18383990512 0x15821d7c299092e 0x6ac2c685618532))))) (q (q (q (q (w 0x1e7c29e80430bc3 0xc5c30240438b22 0xe0425181170d7e 0xd0c00885248c0b) (w 0xa8414f85a70b3e 0x1314046825d0d52 0x16440db83070c4a 0x122c29486330532)) (q (w 0xa04265818e8023 0x122c11c80d309c2 0x14441d78630853f 0x18cc14f80110c72) (w 0x1afc294862b0c5e 0x181424584a3022e 0x1ae427f40118b22 0x90418d429f89f6))) (q (q (w 0x90634b84e70b92 0xa0413d81730dcd 0x122c0df820304f7 0x189c08287388543) (w 0x6ac00883070532 0x38414486ec8a23 0x122c3a086328a4b 0x14b612e852c8c0b)) (q (w 0x2192288c5110c09 0x126418b83810662 0x111c25783d68d53 0x4ec15d874b05c6) (w 0x11fc26484cb05a2 0x216c27086c1015e 0x8e4354862f01a6 0x6dc245806b098a)))) (q (q (q (w 0x2be28886330932 0xa6e081829b0a11 0xf5407f82930a11 0x111c15d42e387ae) (w 0x132c21384250276 0x122c27084e30992 0x18c41fd839d05c6 0x6ac31984990a4a)) (q (w 0x17c3a144af860e 0x8a40df81770aaa 0x126417184af0406 0x1494318839d07f6) (w 0x23431983070356 0x144425186bf015e 0x2be260863080bf 0xa6412085bf0e42))) (q (q (w 0xc1c28886bf00be 0x18ac0db80110946 0x2de07080b680bf 0xf22120c2f30f0d) (w 0x14742e782a108ce 0x1aca150c5a70b46 0x6dc26282e38472 0xd5445e43c98916)) (q (w 0x13f438584af8486 0x21741304511898e 0x18c410187828d53 0x131c28e81c1037e) (w 0x11144b841c18356 0xa642d3831a8d73 0xd5435c86330382 0x18c442e82610f42))))))) (q (q (q (q (q (q (w 0xc1c0d585110a4a 0x70624b84a309a6 0xd541c582a10635 0x98427e87a1085a) (w 0xa6405b863110ba 0x70425a83310c0a 0x18e426384970792 0x122c18383170c4e)) (q (w 0x1d9202fc05f0022 0x7ca05bc1ab020a 0xba43d041c18d2e 0x18aa0f9c4c709fa) (w 0x1e0c3f0405f80be 0x173c47542a188ee 0x167c2d185c10b02 0x19743a8871b0732))) (q (q (w 0xa64183864d0cb6 0x77c420802085d3 0x18a40ef82330542 0x46315805f0022) (w 0x22c2010c4670de5 0x1e0c28f83b5046e 0xdbc296405f8832 0xf2614485d08543)) (q (w 0x138225ac42104c1 0xfcc05745118992 0x78c44884a30d7e 0x441f0848b0966) (w 0x14961f686be815f 0x18ca057c0af0c55 0x2bc00883e50932 0x78c02f86308a5b)))) (q (q (q (w 0x11dc1f0848b03be 0x14b4318822508f2 0x149202fc0af0022 0x89424c86690946) (w 0x19a400883e50cce 0x46057805f0932 0x17e157857d0e5d 0x2be46684af0f09)) (q (w 0xb32150c08d0541 0x944588291046e 0x10641fc83b3076a 0xa82157c39d0922) (w 0x4429e42a18356 0x233425a8454895f 0x21c225ac82b086e 0x4431a452581f2))) (q (q (w 0x14f624887568a5b 0xf5a2bec6570d0d 0x8cc29245a7888a 0x106415783b50766) (w 0x20d43288491073a 0x21c41d942af87c2 0xe742a3841901ea 0x14961f086310922)) (q (w 0xabc29286d30d01 0x18c2292c3f507de 0x8a421d84550832 0xa8434645478346) (w 0x8a420c8455087e 0x151c340865f0346 0xfbc15785250466 0x14b425783e107ea))))) (q (q (q (q (w 0xc5c33b8832855f 0xa6418380b6895f 0x14b41f48002816f 0x124434142af855e) (w 0x115421d82288a4b 0x151e441819e8a5b 0x174615782a10cb1 0x19bc26380af0cb1)) (q (w 0xa52057c2af0ba2 0x134c057866907c6 0x19ac00185d10cde 0x169a057c2af0022) (w 0xa5624e813b0ea6 0xabc33583ef0005 0xfa433445a78022 0x3cc1da839d0ba3))) (q (q (w 0x199c20c83f50c9e 0x19ac00183e10b4e 0x2bc2498011055e 0x20dc21d813a8023) (w 0x1384210847f0996 0x52c22a40af89c6 0x80c01642af8842 0x11bc04c833a8b4f)) (q (w 0x5c422a433b88e6 0x169431c417782ee 0x1b243b045a583ca 0x1816126846104e2) (w 0x421b3c0ff06cd 0x91c3ba435f86be 0x1c62327c4f309de 0x3fc1ec46578a3a)))) (q (q (q (w 0x13d4149860d085a 0x139c353871b0ec2 0xd742cd85930ace 0xffc0574659849a) (w 0x22cc33082e90cbe 0x1d62057c3810916 0xba6176840f0526 0x5d422d8455115e)) (q (w 0xabc0fb813b02e6 0x21e421b88cd072e 0x4c28542af87fe 0x41403d83490a4e) (w 0x19741f983070cbe 0x3fc3ad87d68027 0x20dc1ec847f072e 0x8fc02f843b0526))) (q (q (w 0x240c31d800d01c6 0x151432c873d0692 0xffc157866106ba 0x1d441f980af0026) (w 0x44183835f0cba 0x9a42d240138916 0xebc319405f8022 0xfcc02f83ff0c72)) (q (w 0x125c479405f8542 0xa8434340af8916 0x4c02f8679015e 0x17e0f287408027) (w 0x21c1a785c11275 0x142c48185cb011e 0x37407185270a06 0x197c03d8399020a)))))) (q (q (q (q (q (w 0x19743a883f300be 0x9a426983070026 0x2372009c48b0022 0x11fc28f83b5059a) (w 0x101420c848b0f06 0x4e260801280f7 0x6ac02f85610ca5 0x1934245801104d2)) (q (w 0x20f2009c6350026 0x144c1ad405f87f2 0xd6e2658550815f 0xc721afc42509b9) (w 0xd6c271431d8e4e 0x5421adc23f09c2 0x842013c427004e 0x36c0de41518356))) (q (q (w 0xa6e047829a8703 0x23da1d7c48b0d89 0x126c050442586fa 0xd7e248835e8143) (w 0xd6a285c3f30e41 0x11b423e435b8922 0x147e08488ee88fb 0xaaa293c3e51159)) (q (w 0x126445342ab81c2 0xfcc15786b28a8b 0x1ca424586310512 0x1c5435942af8c72) (w 0xfec1ce82e7088a 0xabe1578626888b 0x15461a486e50c49 0x158618385951221)))) (q (q (q (w 0xfb42cac24b1225 0xc1c31981050532 0xabe15786270022 0x19122d2c0bd0bed) (w 0x71402f45f78692 0x18ca31dc41900f6 0xcc4317851910ce 0x44198c48b062e)) (q (w 0x1bcc08080328a33 0x117c261860d0f7a 0x246c387403388c6 0x3fc1e48121081e) (w 0x10b41ea83d9072e 0xfcc39784f70526 0x1a9c273859b0a86 0x48618389110b26))) (q (q (w 0xec4233811b0c19 0x145415a82c10792 0xa242d082ad0096 0x16042cd856707e6) (w 0x12e48885970b86 0x11fc207871509bd 0xf641ed83c90876 0x7640ea80ff08ce)) (q (w 0xdac02582930632 0x159c2ec83f306ca 0x22c008824d0b36 0xc1c488859309ce) (w 0x116c181861c8097 0x484216817f0316 0x22c019804b09ee 0x139c35385c30bb2))))) (q (q (q (q (w 0x166c2c985970ace 0xc1c14483f31222 0x1264008824d0916 0x18ec318403387fe) (w 0xce24585450066 0x18cc31881050ac1 0x41414c85948097 0x1464019804a8237)) (q (w 0xed423f88268067 0x101420c807b038a 0x122c019804b844a 0xce00982af0c4e) (w 0x138427184cb0b15 0xf942c64121847e 0x71600886290086 0xabe00885e10c51))) (q (q (w 0xb0637a819108b9 0x14ec312815b0241 0x6ac1e980870422 0x18a42ae872b0116) (w 0x164c2b3851d09ce 0xc1c48883e50b36 0x21e00881170916 0x1ec10187110ab5)) (q (w 0xc1c31486310356 0xcc1578043010e 0xf9431940878022 0x14a431880110086) (w 0x21c045c1e10b1e 0x1392019c48b0066 0x1a3a043c2830ad2 0x10ec38a42af8d56)))) (q (q (q (w 0xa4417e82cd08a6 0xe7402f83b301f2 0xb3620c849307f2 0x9ba18cc8090799) (w 0x18d21b2c273014e 0xcc431c40338066 0xabe15780110c4e 0xabc00984c70aa1)) (q (w 0xcc60ba83bc855f 0x18ba1e4c08d0f19 0x110c17342af855e 0x72173c39d07f6) (w 0x138c3e684cb02a6 0x76372823d0b3a 0x1e4a023c0470c79 0x44126836f011a))) (q (q (w 0x24221e6c06b003a 0x4141b7808d063a 0xcc1e68638863b 0xfb43c443cd8026) (w 0x122c02543d3820a 0x116a025c3cd0026 0x219c1c488b902e6 0x1e14466843707fe)) (q (w 0x46a1c4c4c70916 0xe24318863307e6 0x46e00883070c4e 0xf4c319848b0889) (w 0xc1c313824b011a 0x4c025811b0022 0x1ac00e404b855e 0x1ba00ec0130066)))))))) (q (q (q (q (q (q (q (w 0x234125852f06da 0xfcc1448047017e 0x191c3418655060e 0x12c019801d0022) (w 0xb3418e8688803b 0xabc18388250d1e 0x4c025801d0caa 0x7624588128027)) (q (w 0x4c31482a10389 0xd6c20c82c0808f 0x10c1f080470c62 0xcc26280130022) (w 0x4e24580130116 0x18d2019c24d09e9 0xf8c32940138026 0x1c0a023c8e50ca2))) (q (q (w 0x4c00183e1010e 0xfd41f786508097 0xd543be883280df 0x11c2638785010f) (w 0x13d2023c0130006 0xd7438d891f06ce 0x22e2f886a709ce 0xc02386ab0af9)) (q (w 0xb1c14840478026 0xd5437788a8817f 0x22e126808a8237 0x5dc41384770a65) (w 0x10641ce86d30e2a 0x17c0a7855682ef 0x12441f08835073a 0x5dc41a414f8832)))) (q (q (q (w 0xf8402386d3029e 0xa023c0130006 0x1cd414a414f8c16 0x46c3c241778312) (w 0xc1c0a784c7086e 0x17c4273800307c2 0xea208dc0130952 0x1e141aa831b0526)) (q (w 0x11fc238814f119a 0x11c183811b08f2 0x4c25485f109ce 0x19741f1865e8237) (w 0x62642884a8829f 0x44001811b029e 0x22c32d411b8026 0x46e355811a8117))) (q (q (w 0x12ba045c08b0951 0x12a42f884e7104a 0x494300414f8026 0x1064248805f077a) (w 0x7140a7867e838b 0x22a0a7c0470236 0x44183814f0542 0x22e009800307c2)) (q (w 0x22c2f384190d99 0x46c023801104d2 0x70c06c839a8117 0x12c18a82030506) (w 0x10642488047060e 0x17cc35e85fd0a3a 0x1a32025c0130952 0x46c00183e9104a))))) (q (q (q (q (w 0x1ca0a7c0130116 0x15e412681ab00ca 0x80c25485fd0a3a 0x53c02580710da6) (w 0x45c0098011060e 0x4608d83a1008e 0x44025c3e90cbd 0x4600980030116)) (q (w 0x124c38a87a90275 0xfbc1f4868080cb 0x22e1f7863080e7 0x1a52009c0130006) (w 0x11c008801301e6 0x11fc23884e08023 0x11e0f285448027 0x4ea08dc43b08b5))) (q (q (w 0x78c294414f82e6 0x71623f88b882e7 0x9d20d6c1ad037d 0x6fe10781c3027e) (w 0x11dc23f84bb0b51 0x8e4069827a852b 0xabe04b82ba84f7 0xb0612d81010e3d)) (q (w 0x1a8a065c0cb0c49 0x124402f42cd8d2e 0xc760d589288637 0x7221aec3ef0ccd) (w 0x99a1b3c1dd01de 0x1ada09bc135026e 0x1162133c23704c2 0x24a21b6c4210296)))) (q (q (q (w 0x119418c43898a3a 0x1e1218cc50903ae 0x414281437586ea 0xea617e838c8737) (w 0x1b6407984830391 0x21ea1e6c23303ba 0x89436984c108fe 0x8962028419104e)) (q (w 0x1921e9c37b0df5 0x4140f7423b8476 0xe242fe41ef8a86 0x108612a854c8713) (w 0x155a060c0c10c95 0x1b4c23f82370466 0x4ea222c419104e 0x22d42de44af832e))) (q (q (w 0x137e071811c8983 0x17b216bc2d709dd 0x13d2052c0a7014a 0xfbc32140a784be) (w 0x13be1f4868c89cf 0xa9227ac3e90c65 0x14261ea83d70082 0x146638a878f00c9)) (q (w 0x39c29182050379 0x24c086853b0a72 0x1c7c2ec81d5011e 0x23e0d585670a3a) (w 0x39e13f83ff1025 0xa2442f84690de5 0x1e5a086c0e107e6 0x11cc191427f8872)))))) (q (q (q (q (q (w 0x14be2dc86ba8873 0x14ea29cc1010e39 0x1c8c1ea4545805e 0xdbc419455187ae) (w 0x37c14586ec8aaf 0x7e4054809a8517 0x24153406980d2 0x7e4034809b064a)) (q (w 0x1384236892080d3 0x201444f406980d2 0x1c1c05484e108da 0x132404b838f061a) (w 0x26e008862c812f 0xc0c1c780d7012e 0xfc4274097871a 0x1c1c03484a1113e))) (q (q (w 0x4415c862d061a 0xe3c04b80d30992 0x25e11b883080d3 0x1f22054c27709c5) (w 0xa0c1dd41f98512 0x9de24f870a846f 0xaea192c0e10ff9 0xddc17c438f85c2)) (q (w 0x1a61b9806885f3 0x22a21ddc46d0871 0x4b221cc4430546 0x156e07a83b90036) (w 0x15864b280410779 0xad21c0c21d0701 0xc3314569867e 0x13413681228afb)))) (q (q (q (w 0x84c36e41238316 0x7060e0852284db 0x13c218dc4190635 0x162e25e85238d5e) (w 0x9da276c2c309d9 0xa5c156458d86f2 0xb6c36a42d585aa 0x6362a9818c8b1f)) (q (w 0xf3a2a9c0711279 0xa9a085c10b053a 0x1bf41d542e185c2 0xf3e488820308ca) (w 0x164e0d582131021 0x22a22cac373007d 0x11fc26684cf02ee 0x5de3c284370802))) (q (q (w 0xf4213fc2a304fd 0xc621e8c1050732 0x1b4218cc1050532 0xa8c3b544cf9052) (w 0x50c2fa45978942 0x22ac22d459b8292 0x16860d5826c8b3b 0x124418d86e90b59)) (q (w 0x8de11b83148b53 0x2182292c48b0a49 0x101c22e45bd8186 0x21241ee45c38836) (w 0x5ee0bd813a8bb3 0x159c08287ad0bb1 0x235a2e9c3dd0ba6 0x173438945d983c6))))) (q (q (q (q (w 0x33c40745cd8ace 0xb861708392819f 0x21aa0f1c1e30721 0xe46197849b091a) (w 0x117422d815502f5 0x1b2c41b415583ee 0x89c13e417b892e 0x125e0d885388727)) (q (w 0x13c430d85cd0c2d 0x65411485468a73 0x8a6250827e832b 0x9fe40e888d054d) (w 0xa964b285610549 0xca018c0311035 0x1aa40f9403386c6 0x1d5427941f3893e))) (q (q (w 0x69e0d385708a8f 0x15c621e837f04ed 0x13ca114c3f90451 0xb7415642d785ae) (w 0x1736125893685bb 0xec22f0c49f0ff1 0x50413945e7828a 0x11be23784fa8beb)) (q (w 0x53a14fc4c7053d 0x18243ee460183fe 0xb3c14846178b82 0x52c0a7401f803e) (w 0x125407b414b83ee 0x53e186848881ef 0x6f42dc87690cd9 0x12260618622859f)))) (q (q (q (w 0x58c16f83370ae9 0x15e413784f309e2 0xb142f886a70bfa 0x182410984bd103e) (w 0x35417c41638be6 0x118c41d860c85f3 0xc3c16284b88b73 0x15e419b84bd09b6)) (q (w 0x1a9c2f986090bfa 0x1e0416f84a70be2 0x50c26d430f8b16 0x13b20a1c21704de) (w 0x12e625285fb0b06 0x1b5a0b9c48b02e5 0x11c40e244ed83be 0xd9e1178366838b))) (q (q (w 0xf322cac30d0b29 0x123411243cd8926 0x18361f787fa844b 0x16a20aac14b02a9) (w 0xf9c1e845a98832 0xc661f6831887a3 0xa2a0f7c3e703dd 0xfa4345428b80f2)) (q (w 0xf5c0b885508c47 0x13341ba445788ae 0x1d140b883d686eb 0x1cda0b8c49d08fe) (w 0xf8421b83750ef6 0x1400d88168aa3 0x3c422e82fd0522 0x1cc0cd841d023e))))))) (q (q (q (q (q (q (w 0xf8409a8551106a 0x1bc1988744823f 0x10dc0bb87850a02 0xcc617b82ea80df) (w 0x116c20d812510ed 0x221c15d412588a6 0x11e4198812505fa 0xe40ff84fb08da)) (q (w 0x4ec3a280050082 0x140434d8175022a 0xb3c16685548073 0x18dc136862a8083) (w 0x364079804b0356 0xa4426684fb0e9a 0x4417b82fd0576 0x1bc039883507c2))) (q (q (w 0x47c043850104c2 0x192208ac0050006 0x180444382bb0666 0x454229845b0836) (w 0x1cc1f084a3062e 0x21c280869b00de 0x15a08ac003023e 0xbac22d8179034a)) (q (w 0x44020405785ee 0x12c00582af0356 0x20d406c80f301ea 0x221a005c00300e6) (w 0xee4148855b0c02 0x13ec23684790016 0x17ac02b82bb099a 0x98401c81150552)))) (q (q (q (w 0xc5c280869b0486 0x1bc039883507c2 0xe6001811f010e 0x14ba020c3e90c89) (w 0x19b202bc0770022 0xc020805706a2 0x7c05640578022 0x221c24280230772)) (q (w 0x4560fb81ff0676 0x73c0118485110d 0x45402b804b092a 0x10f415d807307c2) (w 0x7fc130808700de 0x10fc09d81fd03ee 0x456001811f0072 0x1a4c02a807f0159))) (q (q (w 0x2c025800900ae 0x7dc08a80f301ea 0x20d4121826103fe 0x10fc3a2813b00e6) (w 0x21c0378039087a 0xe32004c003023e 0x2e18b84a30666 0x3d414883b30896)) (q (w 0xe4039883507c2 0x1e7423c846d00de 0xc043811f0012 0x113400288168097) (w 0x1d341da82910036 0x1e7423684790096 0x1cc41a83e10012 0xc08f808700de))))) (q (q (q (q (w 0x2a004c039087e 0x26043800905fa 0x1a42005c4750c72 0x4400580090d56) (w 0x24940a387188013 0x18242fe851d043a 0xbdc15d400b8be6 0xe600886728037)) (q (w 0x12e33580090cc5 0x115a02ac7c10239 0x128407c80f3017e 0xfe42d6805f073a) (w 0x3244304057892a 0x1be1bb861280bf 0x21fc44d407f8576 0x21e2408477056e))) (q (q (w 0x250a056c2510fd9 0x2c25440bf85b6 0x84c06185fe8193 0xc1c35a88f481eb) (w 0x456205887281f3 0x1bb2092c2e70549 0x15e408c40218042 0x3741e841198ace)) (q (w 0x5e60c587ee81bb 0x5f20bdc43702f5 0xfe408883d90076 0x44612e869c8077) (w 0x1d720bec3490c7d 0xbd20c5c911058a 0x10aa0e7c341069a 0x24920abc15705a2)))) (q (q (q (w 0x18242e08413075a 0x9b630080aa83fb 0xc9a0d0c1a1095d 0x562154c49b10ea) (w 0x334410401f803e 0x9261248520819b 0x2532157c2fd0b85 0x5f433842b7885a)) (q (w 0xe1c0a082d882fb 0x1ed41ac82571216 0x1a9c2d988c50066 0x17f42f885fb0af2) (w 0xce12880c70f36 0x4042b3854300a9 0x50603b884c80ab 0x87a166c37b063d))) (q (q (w 0x8cc31442cf80ee 0x4142dc85388467 0xfe407b42d1849a 0x9540fa40f7873a) (w 0x1c620fac4c30362 0x125a08cc51d0232 0x147c0b742d98366 0x96c0b384310212)) (q (w 0x75c0b282b08213 0x18fa0b2c1ab0d42 0x2433a41678012 0x1fa43e986d482df) (w 0x24940a381c28563 0x4433842db843a 0xbae197806885cf 0x207a147c28f0575)))))) (q (q (q (q (q (w 0x43c47f42f58ab2 0xbfe17f8394864f 0x82198c2170a9d 0x20e2010c10d08ca) (w 0x384010410d817a 0x4a010c28907e6 0x78429443338b4e 0x4437c41e1891e)) (q (w 0x12fc1c0854c875b 0x171c2df851d00aa 0x3841f981ab1182 0xee624586e080ab) (w 0x14ca0f1c32f03c5 0x84c42643d1821e 0x112e0b986f88827 0x112c0b985650c6d))) (q (q (w 0x18541ab808e8897 0x6ac431846b0ae6 0x93425e8213060e 0xe8c17a8718811f) (w 0x84c25e808f074a 0x5de3af8176811f 0x218c1b586150e2d 0x17542c2857b12da)) (q (w 0x18e425e808f07ee 0x128c315804302ee 0x7843148117077e 0x10e225862d060e) (w 0x10c047c09b0c6d 0x5de1a3862e8087 0x13841908327047d 0x1264263801d053e)))) (q (q (q (w 0xf4200ec48b0806 0x100c24c81210666 0x10c00e86390916 0xd1c1a486370c4a) (w 0x10a00ec1e10c52 0x5742a24115822a 0x1574395807100f2 0x15e42b3878b04de)) (q (w 0x254c144861b0c2a 0x45c1df83d7085a 0x169438642f5849a 0x18c417a80ff08c2) (w 0x93408a8471091a 0x18dc1098499097a 0x100c021832f0772 0x18a40d5801d0c5e))) (q (q (w 0x39c31c411583c2 0x74317832f022a 0x5dc31b401d8086 0x18ac0b981e301cf) (w 0xe5200ec01d0086 0x34c3bc877305ca 0x10e31783510c4a 0x10e021832f0c5d)) (q (w 0x21e408ac2a10c71 0x1c42898055072e 0x6ac010828b0536 0x12641ff88910c52) (w 0x18b4183801d0c4e 0x49408a40558086 0xfec31688910c52 0x126402180550c62))))) (q (q (q (q (w 0x122c467809a8087 0x10c31b862f00ab 0x18b435586388087 0xe741fd887310f2) (w 0x9b208ac62f091a 0xe2c229873702ae 0x13f427d82fd0592 0x1cfc1ba847f0576)) (q (w 0xffc24c8879086e 0xcbc355862c824b 0x123c0f241738c5e 0x7861ff8867096e) (w 0xd5409283c90c49 0x13ec17e824302aa 0xdd423f82bb09fa 0x18e443c84370e7e))) (q (q (w 0x78419781730c5a 0x18ac00e849907fe 0x45431880430c5e 0x75416c81d88087) (w 0x18bc02a8042822b 0x64a02ac3470087 0x1be2059c19d0166 0x496021801d044a)) (q (w 0x48400984290a65 0x126424582391002 0x8426286f907fe 0x18a431381250c62) (w 0x18ac00e84991122 0x18e20aac04307fe 0x10c121824d02f6 0x18c20b9c3ff02aa)))) (q (q (q (w 0xa8c4004125824a 0xffc04d848b0932 0xa520bdc0550c6e 0x185440084e10852) (w 0x5cc1ff848b0932 0x64e02180550c6e 0xeac1cb856f0475 0x7431383f30b82)) (q (w 0x18a409282890086 0x49602a863707fe 0x18e41d787a7100d 0x26c021817b0326) (w 0x32a0bdc0550c6e 0x15cc0bd8203047a 0x18a40218155024a 0x32e02a863702e6))) (q (q (w 0x10ec41b847f09b9 0x103c11d83ff0916 0x18dc02186290196 0x6dc023404380aa) (w 0x18dc0aa82690086 0xbfa00ec01d00aa 0x44331404381a2 0x110c1bf870a808f)) (q (w 0x32e102892e80ab 0x12c2068c24d0b25 0x91412441258916 0x5ce24d876c82ab) (w 0x18a20bdc2310c51 0x72c314419383be 0x72e3618628833b 0x9fa019c3630065)))))))))) (q (q (q (q (w 0x61a0efc2b906fa 0x166c13a881f027e 0x3bc3144187841e 0x7260e4862881df) (w 0x18a20e6c1cd0c51 0x71c31441e1845e 0x78e2478628838f 0x18a20f2c4930c51)) (q (w 0x7743144225892a 0x6d60da862883bb 0x18a2115c22b0c51 0x6dc0f440f381e6) (w 0x79e0db81e683d3 0x18a207dc1b701f5 0x1b94314422f847a 0x8f638a86288463))) (q (q (w 0x18a2124c4870c51 0x161c314426d901a 0xa2e3e7862884ff 0x18a214ac82f0c51) (w 0x1b64314429b8fce 0xbd6449862885b3 0x18a209cc1b70271 0x6dc262415f82be)) (q (w 0x5ae0b58628836f 0x18a2072c0e50c51 0xf3431442ff88fa 0x19603286288643) (w 0x18a2193c3670c51 0x8ec31443338a32 0xd5e27686288477 0x18a202bc0570c51)))) (q (q (q (w 0x2cc31440f781ee 0xa34384850e8167 0x59e1a8816686cf 0x144c12982590a99) (w 0x1e406f86de86d7 0x1e400b81c281bf 0x5e2fe851d0be6 0x106c22e82c7076d)) (q (w 0xcc61048330858f 0xe8e0d884bd1231 0x17240e984670ad5 0xe962fe85f10ace) (w 0x13ea18ec6db0639 0xebe24f84cd06fa 0x18da1dcc2330da5 0xc41b543c98022))) (w 0xc2e234830b03a6 0xd4a1b5c1050749 0xdac2e4824309ae 0x3538be2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8121024599),(4,15100485719),(5,1697926886896082989),(8,2072663),(9,16980402364),(10,10957937993567776972841),(11,207261968801797),(13,123709689569484),(14,2040039),(15,8707750515283405938852),(16,55528894308372),(17,9003056068993060470933),(19,1139538264443338925),(20,886464203882927368394072686599),(22,572010483352567861),(24,108210298305266003730644999),(25,1697926886628008001),(28,139103523487844),(29,71939609694261269792940167),(31,9076798002144061571207),(32,1035913684323213340),(33,1013428677172764817),(35,139102583783488),(37,1117016417008877632),(42,9408979023553030185167),(43,8781713155606768705588),(45,62870636653085369849487502),(47,11806208975237504278545),(48,222105711403052),(50,139099899265076),(52,1139534415481471191),(54,3320765255823652986886),(55,123709555400911),(57,126459139006569),(58,1441256895997812768),(61,139104932896956),(63,1013429777423065292),(66,9664208929),(67,9261301474976778084557),(69,15301812329),(71,1753212),(73,11363649248705133297709),(75,16980123821),(77,2072790),(78,1720444884026400827),(80,1139547610023649464),(81,139648446742625),(82,544992733073514525),(83,1720444884026638383),(84,1139540461050339489),(86,4686022485558174384160),(87,19647295310230786880356356),(89,9408708773485762191412),(91,56630687735849),(95,1720444885033148487),(96,1144000075715584033),(98,85771571437601),(100,572025880273395757),(101,2068966730215651793863039443591174),(102,1585320401457127441),(103,869298094524833937),(104,4686035980413332357142),(110,3984960646211441106985),(111,66524010586117),(114,1139516820946059316),(115,2064608),(116,7221260807318735326679160785797124),(118,9408974452874400833575),(119,95119098552372),(121,125905424130100),(122,4612230989720588820497),(123,127008962355252),(124,463918594938552340),(125,774711505958502453),(131,9408708775686396280992),(132,1052357243690982083009507115055),(133,1612349146718330887),(134,1585355586030723152),(136,1720545490481430550),(138,11437260573068826427396),(140,15975173135897138208809),(141,1044962121103048879),(143,1148541611648426089),(144,139104596902045),(145,257511175503594338563137994769),(146,1139547611433074904),(153,37479061866046405432672284),(155,17047216301),(156,864795044049289269),(160,169328817643549),(161,114859759342613973703311405),(165,12819341489),(166,1067459227310989472),(167,76473634987712128990503090),(168,169329153187869),(170,213859374194732),(171,138554371768461),(175,9408979010356273111092),(177,113945944534679554819080245),(178,767553956336851874659996680196),(179,1013427574372540537),(181,1139516819939524660),(183,1035951623715627110),(184,77078282337941882249027756),(185,9187491979034535583942),(187,1835133),(188,257511175503508768520681955336),(189,106115556941876),(190,123159664885846),(193,2064413),(195,7708108024104677745792057365340192),(196,66526292484149),(197,102762716512357993192407044),(198,14610042008051426590736),(199,106115355779241),(201,136902151184436),(202,139103590424753),(206,9002857885867223064628),(207,12953534641),(208,12483698833),(211,869299194304897169),(214,1387141674538803220),(215,405366852047486982),(218,12550823988),(219,10469416981),(223,96725429056282854917668884),(224,124836090457450244542398502),(226,139103456190638),(227,846777896022474804),(228,9002857885867223318580),(229,101709120962600),(230,9002839868169239298100),(231,563002735415902224),(232,1720444885033271358),(237,26297162157932335048474646),(238,106115288604724),(239,9408947489558740271319),(240,106115557072948),(241,16712114228),(242,16980549684),(243,136352328261685),(244,136351858360373),(247,15976492713130697596969),(248,140204511649982),(249,9408979014206107541697),(250,1878070867628875802),(252,1603340847951962213),(254,126035202730826948493983789),(256,1148553159809392795),(264,1387144422915194909),(271,1387177408263856148),(273,37478951172067865758367772),(274,16443547700),(275,106115557081245),(276,127008962699471),(277,139100906020916),(278,1139536613699035293),(279,139100905775156),(280,139104999415860),(281,139101174472756),(283,102770059001129490243297300),(285,16979968052),(286,139100905914420),(287,139100905914525),(288,12101532540045590077457),(292,1022420481855488052),(299,210015244501051),(304,140200686117036),(307,1148557009710751933),(310,139101979516980),(315,1148557009174118615),(317,9335151503314123161757),(319,140204712665140),(322,68725315739701),(323,1878058226131181645),(325,1139516819603882036),(327,1031444175261311109),(330,9408979023550479794228),(333,1148557006153965620),(335,1148557009711169758),(336,8523538485),(338,1148544913942167758),(340,9187523505881194619030),(341,13209201878897367883817),(343,1031448023484727465),(344,7707625164623922361790233290588204),(346,224306412503116),(347,1076465322825851001),(352,1396185707030372393),(355,1044961021390094500),(356,130857454641328),(358,140202833731744),(359,169333179719709),(360,38387859380283454536556585),(362,108210962388052657274740804),(363,115465919361883271307444302),(364,139104999710772),(365,114859316629765052390809620),(366,12101564069092077985860),(368,69521536662592224731857030),(369,1148557009576534173),(370,123709689569486),(371,139103255052384),(372,71636566447463096424087620),(373,1139547610023682263),(378,139103590129716),(380,8302007728900203356305),(383,9113736533432499208244),(389,7261870192367526728201492295368708),(391,314474553374930043264500744252),(396,463918593730748438),(397,139103724937380),(398,1697912588882845737),(399,123709957988512),(400,1139536612759511092),(402,3800484180133484503048),(403,9002880400566489784372),(404,74357239909522245437104278),(405,126456656355462),(408,1842040971433844782),(409,139099899207732),(413,1103503969194827933),(425,113950667338012690381062185),(427,1121520016703365172),(428,1720444883154198590),(429,139103590269085),(430,1026926276277772352),(431,139105000005837),(434,1441187619047604253),(435,12545173134336619347973),(437,13909313462567795408937),(438,1139541561568633005),(442,140203236532443),(448,11363757328498919055401),(452,13909299928128272351273),(455,119860794851527),(456,136904567431383),(457,7121298993149788815517),(461,1612345298226176041),(465,945824578020953225473837916204),(467,124826203052176779900239909),(468,123709958062285),(470,794711),(471,140203706245335),(475,1062977070777794724),(476,139103590424628),(477,1103503968993730758),(478,140203236565158),(482,13134550211474074664996),(484,1015895),(485,13208337187768711503919),(487,881516076000378930396207226900),(489,1148557008704381135),(492,1071984270166769830),(494,1612349146651205673),(521,1387177409069359124),(522,4021840609816753848364),(528,1819524072674279468),(530,1148538315932745878),(537,139103590449321),(540,9408884439714182652111),(546,9335151507164829851816),(567,1148553161353314526),(573,140204713124076),(580,1008885487811174433),(602,1148557008771539137),(603,136904768684216),(604,66527433433158),(608,1139514613868953628),(615,544992733073539092),(616,74357940935341591244529842),(623,89464348029139843910254597),(625,16980476092),(627,1026906485068472348),(629,14315123785353289572356),(631,1144040757646008425),(634,15436030057),(640,140203706269886),(641,1612345298226176038),(642,631423777755100336306609701014),(643,1387137825644093485),(644,74357719601440902302318798),(645,1603338098971156521),(646,218254266122244),(648,139104597270716),(649,222652312633348),(650,224851335888900),(651,107606942218118060183158804),(653,125357211033664),(654,3547445),(657,4686022500404601618494),(658,139104663568484),(659,886464203846024866999950450725),(661,3350811),(662,76473265998790206305050800),(664,3547423),(665,9076843046387410395302),(666,3252517),(667,123709554925713),(669,30829305680793252013326340),(670,1139538264443338916),(671,4095636594410358423596),(672,138551350796352),(673,3547433),(675,7748761920290289030617868620300350),(676,217707194990636),(677,222657145061452),(679,224854020571180),(681,218256615055366),(683,22952271959),(686,1396185707835727894),(687,136901614182452),(688,140203236565127),(689,572024229797994543),(691,3547447),(692,1837537373954097228),(694,3350845),(696,140204712845519),(698,4095636601008770613294),(699,170437120811061),(700,3547457),(702,963875881494577216),(704,3481929),(705,3514697),(708,217709342736460),(709,4686036011203483729982),(710,1148557009174143191),(711,28715308972093318854197292),(712,92915712581684),(714,9076811514592278274183),(715,8523409190731657134287),(716,3514709),(718,71939646596776407676010630),(720,563016478237302820),(724,1139537714687344809),(725,224308761313356),(726,1099008066954502340),(727,1139477232956645417),(728,38387453493361538668937248),(729,3514721),(730,126034354072493372836585513),(731,4686017987456105054240),(733,762589200042650530362150666244),(734,1441187619047546897),(736,3416421),(740,3383655),(742,544992736026566716),(743,3481959),(744,1035933475532513344),(745,4685968447312864198697),(747,1278077),(748,1139547611432755369),(752,1148539965200146604),(754,4686017987456105054237),(755,107598382910851808959635501),(756,1860053722890649650),(757,1071984270032773325),(758,544992733543440404),(759,4464580475937247166496),(762,11806208975238846586912),(763,126454307012705),(769,9408979023552426016954),(770,4685896368825353682976),(771,544992733879042077),(772,3416445),(773,1144039658134380649),(774,1477247205009571848),(775,14093884496541143916583),(776,572025880273813601),(777,123709958062287),(779,126035128867289459990233148),(783,901327947572963502295234478148),(785,1135033558257049705),(807,7748194942240954539450896461865004),(811,238048294379556),(841,123709957578897),(843,3383607),(844,210015244755041),(845,140203706269907),(847,1139542110183596189),(848,170428463489046),(850,1148557009912496350),(851,3383679),(853,1040471),(854,13208364209916567396422),(856,572025880273862718),(862,3416405),(863,101712879157288),(867,1720444884831944769),(871,869298094524981415),(872,169328347742228),(873,16980418748),(874,3320765255823988736044),(879,66524010545172),(881,1135032458745421929),(885,16980222140),(888,3137895),(891,1148554810553598136),(892,2064481),(895,1720444885033402462),(896,4464580475937247068192),(898,2941285),(899,1139534415481462938),(901,1148557009711120606),(903,9664012297),(905,108210298332288151586324518),(907,1720444885033271361),(908,169328817643556),(911,170428463489062),(914,3514711),(917,1396185707835727910),(918,170432825565222),(920,139104127500494),(921,139105067180238),(923,130857454665901),(925,7748766872050519959116362566647870),(927,9408974512256620175567),(930,140204578291884),(931,720662261975318589),(932,1071984268556165296),(933,869298093920936096),(935,9298230997419579277484),(942,373841655125557252),(944,1720444882952634419),(945,1148557009711120574),(947,170428664815654),(951,257522661627167870579594543126),(952,1148549310646378630),(954,38387490413869084560539692),(955,562992838267486252),(957,15101280465),(959,37479061866046405432614940),(960,4686036011203080994878),(962,140204511650014),(965,1878038432035807252),(968,1148553160883183793),(970,10470203527),(972,1720444885033402430),(973,544971293200875552),(974,1148553159809417388),(978,1148557008100319422),(979,1148540514956067020),(981,210015244632161),(984,869298093987987519),(985,1720444884831576111),(986,1720444882952527919),(987,4575283472122610548780),(988,4575283472122811891761),(989,1720545490481061935),(990,13134550210374361489413),(991,4464580496828504981545),(993,9408974506756511072358),(994,13208337187768711766095),(995,1148545463832150192),(996,13134568226422474448964),(1000,7748194933777994114737284432904236),(1002,1002839635146589524105638330372),(1005,11806488233050628382752),(1007,107599010100150315084390436),(1009,10920940888539839766533),(1010,1148557009711014095),(1012,4021840617514677665836),(1017,139105000128717),(1018,38387453479834795660148768),(1019,9335151509360161947805),(1023,1612345298226110505),(1029,572008833883791398),(1034,106397573658627413702639648),(1036,1396172513696170031),(1039,14020088513050138124341),(1041,25233924199),(1042,17114833125),(1043,16980590821),(1045,140203236270257),(1046,13135149190774271000644),(1048,16980082861),(1055,106394253839212728713723936),(1057,140204444524728),(1058,4575283472122610548773),(1061,207262304346150),(1062,169328817643540),(1066,140202833731774),(1067,206716307021865),(1069,139104060186781),(1073,1878068121400131637),(1076,1013431975909269661),(1078,175928370536496),(1079,1139547610493419735),(1081,1121530463204942039),(1086,25233924137),(1088,1148541614534877392),(1089,139103590383803),(1090,1441221704109490224),(1091,1148541614736162970),(1095,140204712960188),(1100,1148545462288638128),(1102,25233924197),(1105,126035018141776923609833493),(1106,1139547611433074872),(1115,224853684822022),(1119,4612231011161266962461),(1120,1603338648727339044),(1123,1148557008301646014),(1126,140204712976574),(1129,1711436585125814331),(1130,77078319204407881946759340),(1132,9076870068535266394151),(1133,544992733677658150),(1134,13691822245),(1135,1139538264174731440),(1136,139101979811997),(1138,1035953266741813289),(1139,27381211214),(1146,1540287703248683030),(1152,572025880273813598),(1153,3209967671400791711748),(1154,9408852905719624155286),(1155,123709957972128),(1158,9076870068535266394247),(1159,4464580496827968036905),(1160,186923755388948),(1162,544992183921844265),(1163,1396172513494868009),(1167,1697926884815781926),(1175,30829748429675369062522886),(1176,1819524072808636460),(1177,1071986468787191953),(1186,14020088513049668362285),(1188,186923755429908),(1193,1720444884832075841),(1194,11363649248705133256724),(1198,106111328813108),(1201,11806488200064474153005),(1202,140203236565190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754820,get4 s2754820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40e081808903ad 0x1f7a0ebc1a3055d 0x13aa157c2890b82 0x52c22a415582aa) (w 0x5b446d414b8ec6 0xcc254416d82d2 0xf362198444874b 0x95a015c02b0a29)) (q (w 0xde414f43d186c6 0x17ac15d43f7893e 0xfee1fc843706ea 0xa9a1ffc13f0e31) (w 0x126c19781730b2a 0xa9e2fa85ee82e7 0x1dc1088469046d 0xe34043838e80ef))) (q (q (w 0x272043c4810646 0x2763f4841505be 0x8461b483710569 0x5ce00e82b902e5) (w 0xbe38f802f0d41 0x1634463869f09c5 0xae603c8366846f 0x12ec22f882d09c9)) (q (w 0xd9e0a485e68647 0x1eda1c7c32f00fd 0x1e2c18a82130612 0xce43db43098d7a) (w 0x6e418883a70bd2 0x12b42f985f10612 0x8bc2714147828e 0x127c0f2829e8373)))) (q (q (q (w 0x245c1dc430986f2 0x10642b385ad0c66 0x12ac31885fd0922 0xa0c12e83f50512) (w 0x6dc18a86270507 0x9ee239830504f6 0x18cc25082a30659 0x1a84040827b122e)) (q (w 0x159c04d837704ba 0x189c2f986bd0bfa 0x18c20f4c4a303d2 0xf4c0f986330556) (w 0x26c31381e90c72 0x17c42e485fd0a86 0x62c42d81b683d3 0x15c404d418b881e))) (q (q (w 0x7e4018818a83e7 0x62e0d583990572 0x86c1a1834f0da9 0x147431281410416) (w 0x8b4105c4ab0bfa 0x6ac084818b0c62 0x17f428e856705a6 0x17242f985c10d7a)) (q (w 0x18e40f485f90be2 0x82a084c4ab03e6 0x3fc1ad81d304be 0xff41ea83db088e) (w 0xb4c0d58631073a 0x62e25585fd0ace 0x18940db83cf0281 0x34c18f420b8512))))) (q (q (q (q (w 0x1284151818b0416 0x7cc31c81090c66 0x147435e85c103d2 0xddc25585fd0be6) (w 0x8a431941098136 0x4241f783e90c62 0xa2419241098136 0x1afc38783910c62)) (q (w 0xcbc050863305f2 0x9a404d8635003a 0x75c2d441098212 0xfbc1f486330c62) (w 0x18d20c5c3f50c4e 0x4240c582bb02e6 0x75e1f081a311be 0x7a629288730d05))) (q (q (w 0x7a41f981d70c4d 0xa420c5c18b07c2 0xf3426488df051e 0x124420c84dd032a) (w 0x26c08483e10316 0x75e08482ba8317 0x75c20f80a90729 0xcbc05082eb0ef6)) (q (w 0x2132050c09b0c6a 0x23842718203036e 0x12ac2fe851d083e 0x18ca054c0a10316) (w 0x7e4236874b0a66 0x4c27084510276 0x8e44348099081e 0x18c410580d310b6)))) (q (q (q (w 0x1c1c2648097104e 0x147408482bb06e6 0x17cc2e086bd0bfa 0x26c050818b0956) (w 0x165c04340998152 0x1cc4240847706ee 0x26411982d909c6 0xa24318408780d2)) (q (w 0xafc178875c8143 0xab448880450092 0x17142c185990c1a 0x187431882890762) (w 0xcb41f082930c6a 0x3643678067025e 0x63c032804f00fa 0x103c193819d0392))) (q (q (w 0x11dc24084830996 0x138c190806b0f2a 0x3541c580e505b2 0x8cc0b581dd01a6) (w 0x21c04c835703ca 0x2641ab86348093 0x138c39982d880cb 0xca2033c0990466)) (q (w 0x116c048840d0546 0x67c2208007000a 0xddc07e831f05ee 0xa2c199841902a6) (w 0x8cc271835700d6 0xb64265848108ee 0x1603380490132 0x257431882830a2d)))))) (q (q (q (q (q (w 0x1af42e080050da6 0x134c1fa84ab0be6 0x103c03280490c4e 0x26c04c823309c6) (w 0x1a9c307871e800b 0x16d2003c25b0d2e 0xb3402c4049855e 0x14402d805d006a)) (q (w 0x5fc317861d0606 0x9bc05e80c70186 0x129c2fe85790bde 0x5e201ac8bf0c4a) (w 0xf940fc404d809a 0xab4006802a80a3 0xd24312400d8566 0x16612681628057))) (q (q (w 0x16e12d80c90841 0x11641f0842d0a45 0xfa43df405d88ba 0x19e0d1862680cb) (w 0x189a03ec0f30c4d 0xf0439d40878816 0x218c2e786190786 0x2462cf85a30e4a)) (q (w 0x542df85c90555 0x17240f740158a16 0x39628e86d08153 0x10dc152882b0e91) (w 0xe9a079c3f912ca 0x1d416441098622 0xb7c29f407589fa 0x118c3b08953025f)))) (q (q (q (w 0x5ae063862e82a7 0xaea0bcc0c70911 0x1a4c375837306ee 0x103c02e418b845e) (w 0x17bc0dd831480bb 0x177403083b10c3e 0xd1440a854b0f6e 0x17ec2d985830b82)) (q (w 0xa242f986bd067a 0x17f428e81ab0126 0x1764313418f895a 0x68e2458636833f) (w 0x77a02ac49d00a9 0x122c35241d7893e 0xee21d803a83bf 0xb420e7c347039d))) (q (q (w 0x135445141e987d6 0x189c2c8839900a2 0x168c2e785810a4e 0x167c2e083c501f2) (w 0xf241f2830711ea 0x66431340f98512 0x66e0cd86268333 0x189a077c0ef0c4d)) (q (w 0x101c31341ef8812 0x7e6200862683e7 0x189a0eec1dd0c4d 0x64431341a5834a) (w 0x49e09386268323 0x189a087c10f0c4d 0x157c31340f181e2 0x4ae09586268437))))) (q (q (q (q (w 0x189a094c1290c4d 0x45c089412d825a 0x3f608b80fc8227 0x6a207dc11701f5) (w 0x45c0f541a9822e 0x140c38288c0822f 0x195c2fe41eb8732 0x96e0ba8112845b)) (q (w 0x54a12fc087096d 0x7540ec81b102d2 0x12f41268953128a 0x66c078812c82a7) (w 0xf7c08981f8825b 0x1e1421b847f07aa 0x9ee0ee827882d3 0x4ea141c01d0c65))) (q (q (w 0x16d2145c19b0322 0xa3e1f982890e8e 0x20406880bd05c1 0xd5401f82a90776) (w 0x11cc0f181a30e2e 0x126c00e808710e6 0xcbc037403f865e 0x34603c853a80df)) (q (w 0x2ba0bcc1a502f1 0x1a9c0a940af8106 0x17cc2f885670c12 0x23407c41538bfa) (w 0x6b610681ac8347 0x1052148c0b10bdd 0x21c45242a5858a 0xaae04386f68553)))) (q (q (q (w 0xab612784310f31 0x1ab437f83cb0b1d 0x12f41cc877509e2 0xae61f4867a855f) (w 0xaec20f814b09c5 0x12743c2843706fa 0x99a02ac055098e 0x131c3f942bf893e)) (q (w 0x220c1cf42d183ca 0x180c0a787a503ee 0xaec1be878502be 0x15c426381e505a2) (w 0xb6633e82e7093e 0x1e1412189150cf5 0x131c173837d0f4a 0x19e418e84a485c3))) (q (q (w 0xaec375835f0406 0x15c426382d905c2 0x15216cc67d05ce 0xcec14f405583f2) (w 0xa7e24f837d0c06 0x154c2ed841700a1 0xaf43758203109a 0xc4049829f0576)) (q (w 0x159c2b886410356 0x17cc2e085fd0a3a 0x199425585f10b92 0xb6402a867b0732) (w 0x19e40a8867d05ce 0x199425585fd0a3a 0x190421f823e8063 0x223c03b81f30296))))))) (q (q (q (q (q (q (w 0x147435e80310832 0x199425585fd0be6 0x19f417382d9093e 0xaec21f83ae8063) (w 0x1de2b882d1047a 0x24e21f820104c9 0x1441e282d51089 0xe2442b414b8732)) (q (w 0x6ac37580550406 0x1a0202ac2d10cce 0x17c2100c8e5121e 0x982054c5fd0152) (w 0x77413d81c701de 0x8b611684a4847b 0x99620c852d0da5 0x80c11c81410c95))) (q (q (w 0x6541fc82648283 0x7e40878532832b 0xb86207885a84cb 0x17f42b381050e25) (w 0x2372173c5f10b92 0xa2c1d9853d11be 0x1b4c41381fb08fe 0x7ee0f984910832)) (q (w 0xe5c22a82e908b5 0x10ec132819107b2 0x11620c8c1f9021e 0x6a6224836d0352) (w 0x9c012c02501f5 0x3ee20c8056804f 0x5c2174c46d08dd 0x5c621b87c70e6e)))) (q (q (q (w 0xaca00cc019009d 0x354059404f801e 0x35606989068167 0xdc356812d0c61) (w 0x1dc4227842d0526 0xde443483af084a 0x13fc26682ba806f 0x4b624f837910aa)) (q (w 0x10b4040869b1209 0xd4c17381d90526 0x17f42b38379020a 0xbe6069839285e3) (w 0x19c3e382c90035 0x6e21b837503f2 0x5a41ef803d1209 0x11fc21b869b093a))) (q (q (w 0x116201ec3790f0a 0xaec0b4c2fd0846 0x167201ec03d0546 0x7e421d810f0076) (w 0xee03382f9073a 0x124421380f10769 0x1c4189800c821f 0x94c12c8132801b)) (q (w 0xa2419e814a8267 0xc764128072860b 0xc7618e83470c45 0x134c412818f0c61) (w 0xb4415d418f818e 0xc862b881d7063f 0x20941a283050071 0x134c0c783210cea))))) (q (q (q (q (w 0x170400184a3066a 0x160c2f885c90be6 0xc7437c84ad0bf6 0xaec19a81d68073) (w 0x199c19e814b057a 0x134c2b888250a36 0x17041f4857d0946 0x160c2f885c90be6)) (q (w 0xe433488230bf6 0x59201cc0390a82 0x91403081550faa 0x1684109818704e2) (w 0xe601c862e80c3 0x8dc0a5c29f0e61 0x54431b86250fca 0xe425685fd0a3a))) (q (q (w 0x7ec3114151893e 0x23c0a8803900e6 0x4ec0ff870680e7 0x1bac418843f0576) (w 0x546463858d0ae2 0x4fc2a980f50319 0x90c07ac26f005e 0x18405e8907025a)) (q (w 0x1c6403886331032 0x18242e481ab0bda 0x5c2bc85670a3a 0x12b42fe85f30be2) (w 0x1cc01c83790426 0x84c07a401789ea 0x12a42fe85670af2 0x17b440c824b0b42)))) (q (q (q (w 0x17f42b382130356 0x5c0b783e90952 0x18da00bc03900e6 0x18600b80390612) (w 0xaec211805302b1 0x1e7427f80ef099a 0x14e24f837910aa 0xc341d78093110d)) (q (w 0x2262039c49f06f2 0x1f416382bb05ee 0x10f422c409383e6 0x24c15d83030856) (w 0x5fc03989070c3a 0x17bc13780bd0186 0x127c1bc879d0486 0x4d4125803481eb))) (q (q (w 0x17f42bc84d301ea 0x2143cd40358952 0x14207ac17f034a 0x5562e0863109b2) (w 0x3d402980730125 0x86431281550496 0xe431980350406 0x18425485f3002e)) (q (w 0xd616682ba802f 0x2431684f5002d 0x41a00bc62b0072 0x238410540398332) (w 0x15c441282bb0c62 0x17f428e83e90c6e 0x208c2f985c10d7a 0x14c190863680a7)))))) (q (q (q (q (q (w 0xcd41a3863303ae 0x14e31780170946 0x34c0bd80390501 0xafc0a8403983ba) (w 0x3fc01b803480c3 0x90c350871f0102 0x189406980d505f2 0x19c3198637059e)) (q (w 0x1841bc85e1026a 0x17c42b3851d0b92 0x178408f84a90bfa 0xde00b805306f2) (w 0x1e5419580190251 0x3bc0598279047a 0x19c0ee803903c2 0xde42f08037002e))) (q (q (w 0xae200bc01700a6 0x5c3168003075a 0xde004862c8033 0x53a00bc0170032) (w 0x60c312401982be 0xbc15380ca8073 0x92c43685cd02ba 0x159c2bc8767018e)) (q (w 0x12a2029c4a90bfa 0x5c1de80ff1096 0xb240bc80748167 0x131c2b883af0576) (w 0x19f437180528197 0x12a42fe85790196 0x7e421b849d077e 0x42430b4053802e)))) (q (q (q (w 0xd1c33c828907de 0x17cc2f8851d0826 0x6ac25485a10bfa 0x14e05980530426) (w 0xaea059c8250a81 0x15c402a80cb875e 0xd1c02ac4370cda 0x5c02986650166)) (q (w 0xbec0e2850880a7 0x33431081a508b6 0xfbc0c885fb0b66 0xd54339889d0512) (w 0x19c4466870b104a 0x10dc24e83c90c6e 0x5dc059c01703f2 0x11c2a040cd80a6))) (q (q (w 0x11e02980cd0cca 0x11fc0b8843905c9 0x14e1ba83790f0a 0x5c0fc8047006e) (w 0x18bc25a86f8808f 0x6c023801703f2 0x32a023c017008e 0x732065c57105a2)) (q (w 0x994011813b036a 0xe7407b807d044a 0x32c31b40cd83f2 0xd1c07ac43701df) (w 0x41e3178017008e 0x41c1e480b30cc5 0x1be2059c62f068e 0x2cc0ee862f052a))))) (q (q (q (q (w 0x2ce0238017093a 0x332083c7e5063d 0x12741de8093024e 0x2ac0b3409386ea) (w 0x17f42bc8075017a 0x7dc25484a30096 0xa2c0f8815703fe 0xbf4164817108a6)) (q (w 0x18dc049873f0576 0x7e41ba8053020e 0x11c00b849d086e 0x5c059801b0166) (w 0x11e2a985ba802f 0x86147806b0041 0x40435080af0231 0x159c08187670496))) (q (q (w 0x924011404b8356 0x1ae0da84d08047 0x1d633e88cd0cf5 0x1e9a049c3f5002d) (w 0x2ae3d2857105a2 0x94c08180470a91 0x14742b381ab04b2 0x5c06f84a90bfa)) (q (w 0x11c1a48132808f 0x3b2057c24b008f 0xd9a059c0170dd6 0x80c15d80b30512) (w 0x8b408e837f06fa 0x2bc09e80db0f3a 0x17cc2e085fd0a86 0x24c24f80170952)))) (q (q (q (w 0x2be12183c90c5a 0x2bc059c0ab0c6d 0xd1c12183c90c5a 0x19e4133888e815f) (w 0xfac054849f0062 0x19f403a86710156 0xc600b84a90792 0x189203ac0af0c5d)) (q (w 0xaec1a8862b01aa 0x127c42a84ff099a 0x2a6004862d06f2 0x92c31688c70c6e) (w 0x1d612180750012 0x10b414980810a09 0x414173836b03b2 0x2062fe8567093e))) (q (q (w 0x2be03a816b0f35 0x2063d280810f85 0x1a2c33488e10bed 0x36e466863681ab) (w 0xaec00b891701aa 0x204059837d06fe 0x17f42b380170062 0x2bc0bb80ed894a)) (q (w 0x158412d410380ea 0x16bc1004107877a 0x5c48b868b104a 0x42625285fd0ace) (w 0x42421b870b0c6d 0x10b41734109893e 0x257431b866904ee 0x3d4252801709d2)))))))) (q (q (q (q (q (q (q (w 0x8434240f58212 0xe1c0628097017a 0x116417683010596 0x15413087910846) (w 0x127c48b80d5020e 0x17f42b385f3002e 0x3bc25285fb0b66 0xdfc1be84f90576)) (q (w 0xd1c010c0f506aa 0x156057810300ea 0x18ba057c9170535 0x156001862d00aa) (w 0xc316802101d9 0x3160d583808043 0x3561bc89070259 0x9a448380730069))) (q (q (w 0x9cc05e80d506f2 0x15425385fd0af2 0xd6001862d00ea 0x202030c0610c55) (w 0x18b425383790152 0x18aa039c0170006 0x98c01e4081806a 0xdd404082611056)) (q (w 0xbc40398633086e 0x15401a862d094e 0x24c03a80170006 0xaec27c8018806b) (w 0x2ac0f282d10196 0x12a00cc6370ae2 0x15625485fd01be 0x1dc4474073802e)))) (q (q (q (w 0x17f203ac0730c6e 0x1cc00c404b8096 0x9a424f8075073e 0x177c18581c08033) (w 0xf741cc84350f7a 0x41441286730ffe 0x61400c86750c6e 0x159c01a84e90302)) (q (w 0x17242f985c10bfa 0xc00b84a90be2 0xd428380468033 0x6ac25485fd0a3a) (w 0x18b401082430166 0x2ba00cc0030032 0xb64018867d0486 0x17f42b380190cf6))) (q (q (w 0x24c0bb80170952 0x107c135883e8033 0x90c1aa82bb0232 0x23340658277075e) (w 0x18dc21b817f0ae2 0x16cc2fe8019006a 0xc600b84a90bf6 0x131c02a823102f9)) (q (w 0x5c00180310c6e 0x8412180da8063 0xd1c31780190062 0x6600b83f50c5e) (w 0x641fb807303c9 0x18da010c08f0c6e 0x24010862d00c2 0xdd401e40218032))))) (q (q (q (q (w 0x1dda018c135086e 0xbc41a98245052e 0xde40c281810c66 0xd400b8021094e) (w 0x67407e403d8032 0x136c10181170392 0xbf422c840f103e 0x5d41ef82a30576)) (q (w 0x11fc24184bb0e8a 0xc4174850107f2 0x10dc02983750f0a 0x129c2f98609007a) (w 0x9a4010817f0946 0xde424f8035002e 0xdc00b83f50032 0x1ec417840378032))) (q (q (w 0x18cc2f080d3046a 0xd40bf83790c56 0xdc3168017095a 0x8201ec0190012) (w 0x1782010c03d0bae 0x5fc31583790062 0x2401b862d006a 0xfd401040198032)) (q (w 0xaea00bc0170032 0x18c04a401985a6 0x18e2010c0bb0172 0xd61b18031802e) (w 0x1f4449887b50e01 0x152c25285f10d4e 0xb5c14e8028806f 0x4fc0de846308ce)))) (q (q (q (w 0x6fc13a88b70626 0x14742bc8037041e 0x17c435385c90bfa 0x152c2f182b50b06) (w 0xd1419e838705de 0xa625285fb0b66 0xde267877f0bd9 0x18c412182890a8d)) (q (w 0x216c36981a7081e 0x18ac30e86370472 0xbcc17781cf0052 0x17cc2e08035070e) (w 0x17ec2d985f10d4e 0x28a014c031094a 0xa40154035802e 0x88201ec0c70053))) (q (q (w 0x342f684cf028a 0x34401b400d8ada 0x10bc48f802f0106 0x1eac12e811102da) (w 0x1a9c12b85fd0ace 0x95c00688e70be2 0x361c28383068e 0x160c2f886a7013e)) (q (w 0xa401884ab0bf6 0xbc0364047807a 0xd1c12e803706b2 0x15600b80c080a7) (w 0x17c435380a50019 0xf425485fb0b06 0x36014804700aa 0x106408782650fed)))))) (q (q (q (q (q (w 0x43c3fb40298922 0x1a4201ec4910832 0xd1c250839d0052 0xf8400b84ef0c16) (w 0xa62548033001a 0x99401e86990cd9 0xd742e8839d0942 0x12a42f886a707c2)) (q (w 0xa600680290062 0x97421688d9123d 0x17c435383630f56 0x65431b4033873a) (w 0xa427a86990116 0x17c4353800d0062 0xd601a80298952 0x12a201ec3490081))) (q (q (w 0xd2427340338066 0xd401e83e10066 0x34014803d0942 0x1dd405386d4801b) (w 0x37c02584ac8053 0xb7201ac00d0067 0xdc029831305de 0xd141a387ab07a2)) (q (w 0x5043698686806f 0xf6348866f0b5e 0x160c2f886a7006d 0x17f42b382c10bf6) (w 0xd401e8037895a 0x17f428e8017068e 0xd604f800d095a 0x28c1a48033006d)))) (q (q (q (w 0xce01a800d002e 0xd62b8814b08f5 0x83c37580190da9 0x80c10285110406) (w 0x122c016812102b6 0x6613480350c72 0x8201ac0830a19 0x1fd430d81610a62)) (q (w 0x8609884310052 0xd84177842f0b61 0xd1400c86348053 0xdf43984019867a) (w 0xde2b8847b03be 0x21ba00cc0190055 0x7bc259403d810e 0x7c1db4041891a))) (q (q (w 0x7e0cd841d01e2 0xeca00cc0190df1 0x209c23f853d004a 0x11e082872a804b) (w 0x122c20284190049 0x12e0b982e4804b 0x38409182510c71 0xe5405e86310c3a)) (q (w 0x1bac17e80430406 0x49401e82bb07c2 0xe44197806f05d6 0x6424d80370c5e) (w 0x14e00c862e8087 0x18e410984bd0159 0xe341ca8355017a 0x5cc15d82fd1102))))) (q (q (q (q (w 0x104a02ac32f00de 0x185428e88630622 0x15402940618c36 0x5a2021c0430c6e) (w 0x132c09d84490342 0x1bac26e81390352 0x1bc15d841f05fa 0xbac01b848b003a)) (q (w 0xde31782690c6e 0xde41c686130095 0x175c01b404b865e 0xcbc01e8636806f) (w 0xfa01ec0370c5e 0xe44321839900c2 0x192c25e801d0c8a 0xdc01e804b06a2))) (q (q (w 0x18d402180190c5e 0xea4034807e8033 0x7400a8632806f 0x67c04b80250c62) (w 0x39c24d80190c56 0x18e4171802a802b 0x1be400c848b0c56 0x5631a862f002a)) (q (w 0xe5406980050071 0x1bc0b982bb05fa 0x5431a8025865e 0x152200ac0190c56) (w 0xd200cc20d043a 0x46c17c40358112 0x209c23f853c807b 0x10e05b862c807f)))) (q (q (q (w 0x9742ab809103b5 0x12f404681ab06de 0xc1c1e488430c72 0x18b400e86330532) (w 0x14e31a80150d7e 0x18b402981a30c61 0x18d400e80150c66 0x5431683c9050a)) (q (w 0x18d414180150086 0x18da019c033002b 0xadc01e4005800a 0x4bc0e8403d88b6) (w 0x34c13e82430d62 0x6b425e8039000e 0x3431780050132 0x14742f6820300ce))) (q (q (w 0x129c2f886a70bfa 0x18b431580170c72 0x24bc3964039802a 0x6429a80eb0002) (w 0x18dc0d684bd000e 0x159c28e831b109a 0x1b7c2fe85f101b2 0x5c31c86330952)) (q (w 0x604583ef002a 0x39200cc0150072 0x129c2f685fd028a 0xc6c31b4039802a) (w 0x1b7c064804381b2 0x6401c808b002a 0x5400b86390c66 0x69404282728033))))))) (q (q (q (q (q (q (w 0x364497812b0f76 0x79c017820501fe 0x9342f6872b0da2 0x9a431981f90946) (w 0x17f428e85670af2 0x18e425385f10d4e 0x640008015002e 0x10c3184001802a)) (q (w 0x18244aa81c305b6 0x83c2fe85f30a3a 0x18cc00c80010952 0x600a80170c72) (w 0x1400cc0330c5d 0xacc01d80a08067 0xbe01780450486 0x14ec289805b0e3d))) (q (q (w 0xbb4181861d005e 0x18bc0388079007a 0x12f4003800d036e 0x19c00081f90066) (w 0x160c2fe85670be2 0x5c31c84a70bf6 0x54319862d0c56 0x7440f6812e805f)) (q (w 0x7c121813b0d62 0x6dc31782270076 0x17c43538007001a 0x99400081f90952) (w 0x18dc25e84a1073a 0x5c31c8633032a 0xbc04580150c5a 0xca003c62b002a)))) (q (q (q (w 0x5c31c84a70016 0x32431b401f802a 0x1c00f808b032a 0x5c31c86330c56) (w 0x1b1a003c0150c5a 0x159c126855d0522 0x129c2f886a70bfa 0xec422f81bb002a)) (q (w 0x8fc271840f0756 0x7ec31882890322 0x128400681b70c5e 0x17cc2e080010c66) (w 0x18b400b8639094e 0x18da000c015000e 0x18e4253800100b2 0x600a8007002e))) (q (q (w 0x7e10783ff1109 0x18b400681fb0c5d 0xbe00a80010116 0x93c12382a5103d) (w 0xbc31b84bd02c6 0x12a42f9860907de 0x5c31c80070002 0x7ec31b402f802a)) (q (w 0x94401681630c5e 0x22c254802f041e 0x5c31c80070002 0x1e1508001802a) (w 0xbb40a6810d0c5d 0x15dc22a88d50036 0x7e421b80f30f8e 0x159c31580670022))))) (q (q (q (q (w 0x12a42fd85b30bfa 0x540008633062e 0x4400386388023 0x600a80010312) (w 0x1400083e90031 0x1e00a862d0c56 0x18e400a83e90c21 0x4600a8001002e)) (q (w 0x90c358842f0eed 0x189410180d304fa 0x158c0d6821f109a 0x147400b8639097a) (w 0x541f484a70bfa 0x12e421785aa8033 0x153c2a9829d0216 0x18e425e85630a92))) (q (q (w 0x129c2f885c9002e 0x75200dc01507d2 0x95c10681f5016a 0x18bc00c801b04aa) (w 0x19c00b86390022 0x159c0d580070c56 0x17c435385f30bfa 0x5400083e9094e)) (q (w 0xb5414381468023 0xe6402882891182 0x3431781fb0c62 0x17242f985c10c5a) (w 0x129c2fd85830be2 0x5400083e90022 0x1f140a3400d8c6e 0x2741cc82891182)))) (q (q (q (w 0x207c16283410c9e 0x1a9c00682ad097a 0x17c42e086090b92 0xfa400884a70be6) (w 0x5400b86390002 0x5400584a6801b 0x18e400083e9000e 0x1e0068015002e)) (q (w 0x15e4006851d003d 0x41f484a70bfa 0x5400b8639000e 0x5400083e90006) (w 0x1e019862a8003 0x106424880270b59 0x2e1ce83f90636 0x400585af0c61))) (q (q (w 0xac2005c637002a 0x240419b8371069a 0x18242fe85670582 0x41fa84a70be6) (w 0x5c31c800d802a 0x46319800b002a 0x4407082890091 0x41fa84a70be6)) (q (w 0x2e319800b002a 0x5400083f50065 0x11c00540118c5a 0xfd425385fd0ace) (w 0x400a80170c72 0x32008c0110c56 0x129c2f985c10a16 0x18e4000800b07ea)))))) (q (q (q (q (q (w 0x2e0088015002e 0x541fa80070c59 0x6144b140078002 0x18e425385fd0af2) (w 0x2c00a83f5002e 0x2c06280070002 0xfd425385fd0a3a 0xfd400180150002)) (q (w 0x15a2000c0150002 0x10443e440038696 0x5c43c240078586 0x2e1fd82f706f6) (w 0xfa006c00100d5 0x46000807d03e6 0x56000822b1105 0x66000821b0081))) (q (q (w 0xcc200dc3630159 0xc104852b0042 0x94400d834b067e 0x1dba001c4bd06c6) (w 0x41418c846708d2 0x6e1f6808d0532 0x18d400b83a50c71 0xd2426086d2803f)) (q (w 0x7e00f86f90002 0x5ec0ee8023038d 0x40f9807d044a 0x1ec117802a8043) (w 0xd1c00f86370002 0x10ec07d809a803f 0x3dc31b80150276 0x40c940158002)))) (q (q (q (w 0x9e00081e08047 0x792016c00103c5 0x4112402f8002 0xe600082328067) (w 0x72a01dc001045d 0x4136403d8002 0x1060008222807f 0x240a021c00105e9)) (q (w 0x413f40458002 0x126000895c808f 0x57a029c0010461 0x417f40558002) (w 0x16e000823a80b3 0x15a030c00101d1 0x407b40578002 0x1a6000817a80c7))) (q (q (w 0x1f2035c0010435 0x40dc406d8002 0x1ce000818a80e3 0x9ea03ac00105a1) (w 0x405540778002 0x1ee00080ca80f3 0x18da000c0010199 0x10c31b40118022)) (q (w 0x18740bf89328087 0x17f42bc805f0bca 0xfac0f484a7085a 0xe443158635049a) (w 0x18bc04d8625000a 0x18dc00f84190086 0xfdc31c40118022 0x7c019862f0136))))) (q (q (q (q (w 0x234a008c0110c6e 0xd341a087770fd2 0x10bc2bc86090286 0x1ac42fe85f30862) (w 0x18e425e83a11046 0x5c31c824d002e 0x18bc01988730c6a 0x10e00881f3003e)) (q (w 0x10c31580210bad 0x16400c40218022 0x18b4004863500d6 0x1b40f9862f0042) (w 0x30c0264019803e 0x14543f183148043 0xd341b48211035e 0x2fc14e84690366))) (q (q (w 0x414032878103a6 0x1af42fe85430ace 0x129c2f886a70be6 0x5c31c825d07d6) (w 0x18bc00883910c6a 0x18b2008c019003e 0x4600c80110036 0x5e006815b0275)) (q (w 0x18ca00cc01f0c5d 0x85c0974015802a 0xc3c3c0858b0412 0xd3400b86d48037) (w 0xb7c1a088d30576 0x50c38b840f0836 0x15e430486a700ae 0x17f42f985f1085a)))) (q (q (q (w 0xcc12684a90d62 0x8a425e8063073a 0xf400040178942 0x24343a581128003) (w 0x241c15d401f87ae 0x1bfc09d8355001a 0x1a400f842d0876 0x1a9c2eb84a101a6)) (q (w 0x18ac000887d0be2 0x18b411484a1002e 0x18d400580090c72 0x741ce806307f2) (w 0x4401980150c66 0xd408a40018032 0x18d4012862a8013 0x3612583648017))) (q (q (w 0x18ba008c0310c69 0x52406e4015874a 0xc4058041030a 0x41401484310c0a) (w 0xe1b1824d0ba6 0x5631580150c69 0xbc01c832309e5 0x17c431b85c10d4e)) (q (w 0x12ac1a382890be6 0x18c41b1825d0116 0x18d431780150002 0x18b424d82a8802b) (w 0x5e00a806b01ce 0x4318816b0005 0x5c00e8633013e 0xe015862b002a))))))))) (q (q (q (q (q (w 0x170402882e10df1 0xa2430e82410afe 0x18c431980cf07ce 0x40348023003a) (w 0x5400b80030056 0x18c2001c6ab0c5e 0x1ac12f40158002 0x1e1f18006802f)) (q (w 0x103c13280510c65 0x1c402d801308ee 0x13a009c03b00a6 0xb541e280610f72) (w 0x16a00cc3990f92 0x6431984a10322 0x81c2a485350512 0x3430387bb042a))) (q (q (w 0x17f42b385790686 0x160c2f886a70b92 0x170400986250bf6 0x5431b84a70be6) (w 0x1522006c0010116 0x85410381810012 0x159c12686070bca 0x172009c4a70bfa)) (q (w 0x1ef407183b108be 0x1794009817f051a 0x187403983030c4a 0x17f42bc824d0b7a) (w 0xfc425385f30b82 0x18dc00a800d0006 0x1c36a400d8c5a 0x1ecc16f83690036)))) (q (q (q (w 0x9442db858b0f02 0x1f6c2f886a70b82 0x18244a285fd0af2 0x5425e84a70be6) (w 0x75400383a28027 0x159c00980b102a6 0x18244a285c10bfa 0x1c5c12684bd0be6)) (q (w 0x5425385f10d4e 0x36000808b001a 0x4e0b9803f071d 0x10b427b86f107b9) (w 0x35c25d819708b2 0xbf420f839509ba 0x1bc02d83550576 0x5c0b9802d006e))) (q (q (w 0x4c00e8633065e 0x14dc2eb40138006 0x4c31b80210c3a 0x18cc1f08105049a) (w 0xb41978873002e 0x343168635003a 0x3600a800304d2 0xd4306800f1181)) (q (w 0x6c40e981d5078e 0x1c0fe82af0b12 0xda41b8858b0732 0x17f42b3825d0f02) (w 0x1a9c2e485f30b82 0x129c2fd85830be2 0x9c09b8076800f 0x7e40038632801f))))) (q (q (q (q (w 0x134c2c5842d0e9e 0x19c007825d000a 0x22c00084e90006 0x137c004400f8002) (w 0x162409881010f66 0x1c12e80150aea 0x24042c5837106d2 0x150c2b384bd04ba)) (q (w 0x129c2f886a70bfa 0x1400783f1069a 0x5400680030c56 0xc006862d0016) (w 0x1144a440038d56 0x172c1a880e30d7a 0x161cd80f903d6 0x53a003c0030021))) (q (q (w 0x1d427c82bb00aa 0xbc03d80790ae2 0xc31c4009893e 0x1ac01682ab0017) (w 0x24073400d800e 0x2c003801d073e 0x1c005804b0002 0x12007c62d0013)) (q (w 0x1600683e7020a 0x24047800f002a 0x1e003801d0c66 0x1c005804701cd) (w 0x94002862c8013 0x18c402480110506 0x400180070012 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h36 h42 h44 h46 h58 h59 h64 h76 h91 h100 h106 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2754820 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1493 85),(R u120 Z2680 120),Z3868⟩,⟨Z512,(R Z1658 u128 128),(R u121 Z2940 121),Z4141⟩,⟨(R u27 Z941 27),(R u120 Z2053 120),(R Z3261 u128 128),(R u27 Z941 27)⟩,⟨Z1187,Z2435,Z3656,Z1187⟩⟩,⟨⟨(R u65 Z69 65),Z1524,(R u120 Z2794 120),Z3908⟩,⟨(R u46 Z678 46),Z1785,(R u121 Z3039 121),(R u46 Z678 46)⟩,⟨(R Z1014 u28 28),Z2201,Z3408,(R Z1014 u28 28)⟩,⟨(R u120 Z1224 120),Z2541,Z3719,(R u120 Z1224 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1547,(R u120 Z2842 120),Z3952⟩,⟨(R u15 Z781 15),(R u37 Z1908 37),(R u57 Z3117 57),(R u15 Z781 15)⟩,⟨(R u21 Z1078 21),(R u46 (R u42 Z2335 42) 46),Z3510,(R u21 Z1078 21)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2598,Z3776,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z414 1),Z1583,(R u57 Z2924 57),Z4049⟩,⟨Z898,(R u101 Z1985 101),(R (R Z3207 u110 110) u128 128),Z898⟩,⟨(R u21 Z1132 21),Z2390,Z3574,(R u21 Z1132 21)⟩,⟨Z1435,Z2647,Z3823,Z1435⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1504,Z2688,Z3874⟩,⟨(R u27 (R u15 Z529 15) 27),(R u42 (R u36 Z1726 36) 42),(R u121 Z2945 121),Z4151⟩,⟨(R u27 Z954 27),(R u57 (R u42 Z2070 42) 57),Z3318,(R u27 Z954 27)⟩,⟨Z1196,Z2466,Z3665,Z1196⟩⟩,⟨⟨(R u1 Z91 1),Z1530,Z2799,(R (R Z3923 u12 12) u76 76)⟩,⟨Z700,(R (R Z1815 u97 97) u100 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z700⟩,⟨Z1036,Z2220,Z3420,Z1036⟩,⟨Z1229,Z2551,Z3742,Z1229⟩⟩,⟨⟨(R u36 Z154 36),(R u27 Z1558 27),(R Z2858 u117 117),Z3959⟩,⟨Z791,(R u101 Z1934 101),(R u121 Z3137 121),Z791⟩,⟨(R u21 Z1085 21),(R u46 (R u42 Z2342 42) 46),Z3521,(R u21 Z1085 21)⟩,⟨Z1336,(R Z2615 u59 59),Z3784,Z1336⟩⟩,⟨⟨(R u65 Z443 65),Z1606,(R u57 Z2928 57),Z4072⟩,⟨(R Z904 u17 17),(R u101 Z1998 101),Z3211,(R Z904 u17 17)⟩,⟨(R u21 Z1142 21),(R u15 Z2398 15),Z3591,(R u21 Z1142 21)⟩,⟨(R (R Z1444 u76 76) u91 91),(R u36 Z2655 36),Z3833,(R (R Z1444 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1512,Z2770,Z3880⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z1760 u97 97) u100 100) u106 106),(R u121 Z2977 121),Z4167⟩,⟨Z981,(R u46 (R u42 Z2124 42) 46),Z3323,Z981⟩,⟨(R u120 Z1215 120),(R (R Z2485 u110 110) u128 128),Z3689,(R u120 Z1215 120)⟩⟩,⟨⟨(R u1 Z103 1),Z1538,Z2824,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u15 Z731 15),(R (R u36 Z1843 36) u44 44),(R Z3099 u128 128),(R u15 Z731 15)⟩,⟨(R u21 Z1044 21),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3467,(R u21 Z1044 21)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2567 u58 58),Z3758,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z287,(R u15 Z1563 15),(R u120 Z2897 120),Z4026⟩,⟨Z818,(R u101 Z1941 101),(R u121 Z3150 121),Z818⟩,⟨(R u85 Z1108 85),(R u46 (R u42 Z2348 42) 46),Z3540,(R u85 Z1108 85)⟩,⟨Z1340,Z2630,Z3791,Z1340⟩⟩,⟨⟨(R u42 Z469 42),(R (R Z1629 u28 28) u64 64),(R u121 Z2932 121),Z4124⟩,⟨Z922,(R u36 Z2018 36),(R (R Z3233 u59 59) u64 64),Z922⟩,⟨(R u85 Z1156 85),(R u15 Z2402 15),Z3614,(R u85 Z1156 85)⟩,⟨(R u21 Z1456 21),Z2662,Z3858,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1516,(R u120 Z2790 120),Z3885⟩,⟨Z654,(R u36 Z1773 36),(R u121 Z3027 121),Z654⟩,⟨Z990,Z2188,Z3333,Z990⟩,⟨Z1219,(R u57 Z2490 57),Z3713,Z1219⟩⟩,⟨⟨(R u65 Z126 65),Z1542,(R u120 Z2838 120),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u15 Z748 15),(R u101 Z1895 101),(R Z3104 u128 128),(R u15 Z748 15)⟩,⟨(R u85 Z1066 85),(R u46 (R u37 Z2284 37) 46),Z3500,(R u85 Z1066 85)⟩,⟨Z1296,Z2591,Z3769,Z1296⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u27 (R u15 Z1570 15) 27),(R (R u120 Z2909 120) u128 128),Z4035⟩,⟨Z883,(R u37 Z1961 37),(R u46 Z3178 46),Z883⟩,⟨Z1128,Z2385,Z3566,Z1128⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2643,Z3810,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨(R u42 Z479 42),(R Z1654 u128 128),(R u121 Z2936 121),Z4133⟩,⟨Z929,Z2046,Z3257,Z929⟩,⟨(R u85 Z1169 85),Z2414,Z3619,(R u85 Z1169 85)⟩,⟨(R u85 Z1481 85),(R u120 Z2674 120),Z3862,(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1500,Z2682,Z3870⟩,⟨(R u27 (R u15 Z524 15) 27),Z1712,(R u121 Z2941 121),Z4145⟩,⟨(R u27 Z944 27),(R u120 Z2057 120),(R Z3262 u128 128),(R u27 Z944 27)⟩,⟨Z1190,(R u46 Z2439 46),Z3658,Z1190⟩⟩,⟨⟨(R u65 Z70 65),Z1525,(R u120 Z2795 120),Z3909⟩,⟨(R u46 Z681 46),Z1808,Z3052,(R u46 Z681 46)⟩,⟨(R Z1015 u28 28),Z2217,Z3410,(R Z1015 u28 28)⟩,⟨(R u120 Z1226 120),Z2542,Z3721,(R u120 Z1226 120)⟩⟩,⟨⟨Z141,Z1553,Z2849,Z3953⟩,⟨(R u15 Z785 15),(R u46 (R u37 Z1910 37) 46),(R u57 Z3118 57),(R u15 Z785 15)⟩,⟨(R u21 Z1080 21),(R u46 (R u42 Z2336 42) 46),Z3515,(R u21 Z1080 21)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2607,Z3780,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z417 1),Z1588,(R u57 Z2925 57),Z4069⟩,⟨Z899,(R u101 Z1986 101),(R (R Z3208 u110 110) u128 128),Z899⟩,⟨(R u21 Z1133 21),(R u15 Z2392 15),Z3575,(R u21 Z1133 21)⟩,⟨Z1438,Z2649,Z3824,Z1438⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1506,(R u120 Z2691 120),Z3875⟩,⟨(R u15 Z530 15),(R u42 (R u36 Z1727 36) 42),(R u121 Z2973 121),Z4152⟩,⟨(R u27 Z956 27),(R u57 (R u42 Z2074 42) 57),Z3319,(R u27 Z956 27)⟩,⟨Z1199,Z2468,Z3666,Z1199⟩⟩,⟨⟨(R u1 Z92 1),Z1533,(R Z2804 u117 117),(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z721 u110 110),(R u36 Z1822 36),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z721 u110 110)⟩,⟨Z1037,Z2221,Z3449,Z1037⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2562 u58 58),Z3746,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u36 Z157 36),(R u27 (R u15 Z1559 15) 27),(R u120 Z2888 120),Z3960⟩,⟨Z793,(R u101 Z1935 101),(R u121 Z3138 121),Z793⟩,⟨(R u85 Z1104 85),(R u46 Z2343 46),Z3522,(R u85 Z1104 85)⟩,⟨Z1337,(R Z2616 u59 59),Z3786,Z1337⟩⟩,⟨⟨Z459,Z1620,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4076⟩,⟨(R Z906 u17 17),Z2009,Z3227,(R Z906 u17 17)⟩,⟨(R u21 Z1143 21),Z2399,Z3602,(R u21 Z1143 21)⟩,⟨(R (R Z1445 u76 76) u91 91),Z2656,Z3835,(R (R Z1445 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1513,Z2771,Z3881⟩,⟨(R u15 Z619 15),Z1765,(R u121 Z2979 121),(R u15 Z619 15)⟩,⟨(R (R Z983 u81 81) u91 91),(R u46 (R u42 Z2135 42) 46),Z3325,(R (R Z983 u81 81) u91 91)⟩,⟨Z1216,(R Z2486 u128 128),Z3707,Z1216⟩⟩,⟨⟨(R u1 Z104 1),Z1539,(R (R Z2829 u53 53) u56 56),(R (R Z3933 u12 12) u76 76)⟩,⟨(R u15 Z734 15),(R (R u36 Z1844 36) u44 44),(R Z3100 u128 128),(R u15 Z734 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3488,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2588,Z3762,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z293,(R u27 (R u15 Z1565 15) 27),(R (R u120 Z2906 120) u128 128),Z4027⟩,⟨Z819,Z1958,Z3158,Z819⟩,⟨(R u85 Z1109 85),(R u46 Z2353 46),Z3547,(R u85 Z1109 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2639,Z3792,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z476,(R (R Z1631 u28 28) u64 64),(R u121 Z2933 121),Z4125⟩,⟨Z924,(R u36 Z2029 36),(R (R Z3234 u59 59) u64 64),Z924⟩,⟨(R u85 Z1157 85),Z2409,Z3615,(R u85 Z1157 85)⟩,⟨(R u21 Z1462 21),(R u36 Z2663 36),Z3859,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1517,(R u120 Z2791 120),Z3886⟩,⟨(R (R Z665 u69 69) u79 79),(R u36 Z1774 36),(R u121 Z3028 121),(R (R Z665 u69 69) u79 79)⟩,⟨Z992,(R (R Z2191 u44 44) u59 59),Z3337,Z992⟩,⟨(R u120 Z1221 120),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3715,(R u120 Z1221 120)⟩⟩,⟨⟨(R u65 Z127 65),Z1544,(R u120 Z2839 120),Z3944⟩,⟨(R u15 Z749 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3105,(R u15 Z749 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2325 u110 110),Z3505,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1305,Z2592,Z3773,Z1305⟩⟩,⟨⟨Z403,(R u27 Z1571 27),(R (R u120 Z2910 120) u128 128),Z4041⟩,⟨Z894,(R u37 Z1969 37),(R (R Z3180 u58 58) u64 64),Z894⟩,⟨Z1129,Z2387,Z3569,Z1129⟩,⟨(R (R u27 Z1367 27) u59 59),Z2644,Z3813,(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨(R Z480 u12 12),(R Z1655 u128 128),(R u121 Z2937 121),Z4134⟩,⟨(R Z930 u81 81),(R u120 Z2047 120),(R Z3258 u128 128),(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),Z2416,Z3620,(R u85 Z1170 85)⟩,⟨(R u85 Z1482 85),Z2675,Z3863,(R u85 Z1482 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1501,(R u120 Z2684 120),Z3871⟩,⟨(R u15 Z525 15),(R u42 (R u36 Z1723 36) 42),(R u121 Z2942 121),Z4146⟩,⟨(R u27 Z945 27),Z2064,Z3263,(R u27 Z945 27)⟩,⟨Z1193,(R u46 Z2450 46),Z3661,Z1193⟩⟩,⟨⟨(R u65 Z71 65),Z1527,Z2796,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u46 Z684 46),(R (R Z1813 u97 97) u100 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u46 Z684 46)⟩,⟨Z1016,Z2218,Z3412,Z1016⟩,⟨(R u120 Z1227 120),Z2545,Z3722,(R u120 Z1227 120)⟩⟩,⟨⟨(R u36 Z148 36),(R u27 Z1554 27),Z2850,Z3954⟩,⟨(R u15 Z786 15),(R u46 (R u37 Z1913 37) 46),(R Z3129 u53 53),(R u15 Z786 15)⟩,⟨(R u21 Z1081 21),(R u46 (R u42 Z2340 42) 46),Z3517,(R u21 Z1081 21)⟩,⟨Z1325,Z2610,Z3782,Z1325⟩⟩,⟨⟨Z429,(R (R Z1600 u79 79) u91 91),(R u57 Z2926 57),Z4070⟩,⟨Z901,(R u101 Z1987 101),(R Z3209 u110 110),Z901⟩,⟨(R u21 Z1140 21),Z2394,Z3578,(R u21 Z1140 21)⟩,⟨(R (R Z1441 u76 76) u91 91),(R u36 Z2650 36),Z3825,(R (R Z1441 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1507,(R Z2697 u100 100),Z3876⟩,⟨(R u27 (R u15 Z531 15) 27),(R u42 Z1732 42),(R u121 Z2974 121),Z4153⟩,⟨(R Z959 u17 17),(R u121 Z2102 121),Z3321,(R Z959 u17 17)⟩,⟨(R Z1205 u56 56),(R (R Z2482 u110 110) u128 128),Z3668,(R Z1205 u56 56)⟩⟩,⟨⟨(R u1 Z99 1),Z1536,Z2806,(R (R Z3930 u12 12) u76 76)⟩,⟨(R Z722 u110 110),(R (R u36 Z1839 36) u44 44),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z722 u110 110)⟩,⟨Z1038,Z2222,Z3460,Z1038⟩,⟨(R u57 Z1242 57),(R Z2563 u58 58),Z3749,(R u57 Z1242 57)⟩⟩,⟨⟨(R u36 Z160 36),(R u27 Z1560 27),(R u120 Z2889 120),Z4017⟩,⟨Z797,(R u101 Z1937 101),(R u121 Z3143 121),Z797⟩,⟨(R u85 Z1106 85),(R u46 (R u42 Z2346 42) 46),Z3524,(R u85 Z1106 85)⟩,⟨Z1338,(R Z2618 u59 59),Z3787,Z1338⟩⟩,⟨⟨Z465,(R Z1627 u28 28),(R u121 Z2930 121),Z4077⟩,⟨(R Z908 u17 17),Z2011,Z3231,(R Z908 u17 17)⟩,⟨(R u21 Z1144 21),(R u15 Z2400 15),Z3604,(R u21 Z1144 21)⟩,⟨Z1447,(R u36 Z2657 36),Z3841,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1514,(R (R Z2776 u53 53) u56 56),Z3882⟩,⟨(R Z643 u5 5),(R u36 Z1770 36),(R u121 Z2981 121),(R Z643 u5 5)⟩,⟨(R (R Z988 u81 81) u91 91),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3327,(R (R Z988 u81 81) u91 91)⟩,⟨(R u120 Z1217 120),(R (R Z2487 u110 110) u128 128),Z3708,(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z115 65),Z1540,(R (R Z2830 u53 53) u56 56),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u15 Z737 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3101 u128 128),(R u15 Z737 15)⟩,⟨(R u85 Z1060 85),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3491,(R u85 Z1060 85)⟩,⟨(R u121 Z1268 121),Z2589,Z3763,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z296 u69 69),(R u27 Z1566 27),(R (R u120 Z2907 120) u128 128),Z4031⟩,⟨Z823,(R u37 Z1959 37),(R u46 Z3166 46),Z823⟩,⟨(R u85 Z1111 85),Z2382,Z3563,(R u85 Z1111 85)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2641,Z3794,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u42 Z477 42),(R (R Z1632 u28 28) u64 64),(R u121 Z2934 121),Z4126⟩,⟨Z925,(R Z2035 u56 56),(R (R Z3236 u59 59) u64 64),Z925⟩,⟨(R u85 Z1166 85),Z2411,Z3616,(R u85 Z1166 85)⟩,⟨Z1470,(R u36 Z2667 36),Z3860,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1518,(R u120 Z2792 120),(R (R Z3895 u12 12) u76 76)⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1775 36),(R u121 Z3036 121),(R (R Z670 u69 69) u79 79)⟩,⟨(R Z1011 u28 28),(R (R Z2193 u44 44) u59 59),Z3339,(R Z1011 u28 28)⟩,⟨Z1222,(R u121 Z2516 121),Z3716,Z1222⟩⟩,⟨⟨(R u65 Z128 65),Z1545,(R u120 Z2840 120),Z3946⟩,⟨Z777,Z1905,(R u57 Z3106 57),Z777⟩,⟨Z1076,(R u46 (R u42 Z2330 42) 46),Z3508,Z1076⟩,⟨(R (R Z1310 u28 28) u58 58),Z2593,Z3774,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z405,(R u27 (R u15 Z1572 15) 27),(R (R u120 Z2911 120) u128 128),Z4042⟩,⟨Z896,(R u37 Z1970 37),(R (R Z3205 u110 110) u128 128),Z896⟩,⟨(R u21 Z1130 21),Z2388,Z3570,(R u21 Z1130 21)⟩,⟨Z1431,Z2645,Z3816,Z1431⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z1656 u128 128),(R u121 Z2938 121),Z4139⟩,⟨(R Z932 u81 81),(R u120 Z2051 120),(R Z3259 u128 128),(R Z932 u81 81)⟩,⟨Z1180,Z2420,Z3652,Z1180⟩,⟨(R u85 Z1484 85),Z2677,Z3864,(R u85 Z1484 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1503,(R u120 Z2686 120),Z3872⟩,⟨(R u27 Z528 27),(R u36 Z1724 36),(R u121 Z2943 121),Z4147⟩,⟨Z946,(R u57 (R u42 Z2067 42) 57),Z3317,Z946⟩,⟨Z1194,(R (R Z2460 u44 44) u64 64),Z3663,Z1194⟩⟩,⟨⟨(R u1 Z90 1),Z1529,Z2797,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u46 Z687 46),(R (R Z1814 u97 97) u100 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u46 Z687 46)⟩,⟨Z1020,Z2219,Z3415,Z1020⟩,⟨(R u120 Z1228 120),Z2548,Z3724,(R u120 Z1228 120)⟩⟩,⟨⟨(R u36 Z151 36),Z1557,Z2851,Z3958⟩,⟨(R u15 Z787 15),(R u101 Z1932 101),(R u121 Z3132 121),(R u15 Z787 15)⟩,⟨(R u21 Z1083 21),(R u46 (R u42 Z2341 42) 46),Z3519,(R u21 Z1083 21)⟩,⟨Z1335,Z2613,Z3783,Z1335⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1605 u79 79) u91 91),(R u57 Z2927 57),Z4071⟩,⟨Z903,(R u101 Z1995 101),(R (R Z3210 u110 110) u128 128),Z903⟩,⟨(R u21 Z1141 21),(R u15 Z2395 15),Z3579,(R u21 Z1141 21)⟩,⟨(R (R Z1443 u76 76) u91 91),Z2651,Z3830,(R (R Z1443 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1511,Z2753,Z3878⟩,⟨(R u27 Z532 27),Z1757,(R u121 Z2976 121),Z4166⟩,⟨Z969,(R u121 Z2109 121),Z3322,Z969⟩,⟨Z1213,(R (R Z2484 u110 110) u128 128),Z3670,Z1213⟩⟩,⟨⟨(R u1 Z102 1),Z1537,Z2823,(R (R Z3931 u12 12) u76 76)⟩,⟨(R Z723 u110 110),(R (R u36 Z1842 36) u44 44),Z3098,(R Z723 u110 110)⟩,⟨Z1040,Z2255,Z3463,Z1040⟩,⟨(R u57 Z1245 57),(R Z2565 u58 58),Z3756,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1562,(R u120 Z2891 120),Z4019⟩,⟨Z817,(R u101 Z1938 101),(R u121 Z3144 121),Z817⟩,⟨(R u85 Z1107 85),(R u46 (R u42 Z2347 42) 46),Z3525,(R u85 Z1107 85)⟩,⟨Z1339,(R Z2619 u59 59),Z3789,Z1339⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z1628 u28 28) u64 64),(R u121 Z2931 121),Z4078⟩,⟨Z920,(R u36 Z2016 36),(R (R Z3232 u59 59) u64 64),Z920⟩,⟨Z1154,(R u15 Z2401 15),Z3613,Z1154⟩,⟨(R u21 Z1449 21),(R u36 Z2661 36),Z3854,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1515,(R (R Z2777 u53 53) u56 56),Z3883⟩,⟨Z651,(R u36 Z1771 36),(R u121 Z3026 121),Z651⟩,⟨Z989,Z2170,Z3328,Z989⟩,⟨(R u120 Z1218 120),Z2488,Z3712,(R u120 Z1218 120)⟩⟩,⟨⟨(R u65 Z118 65),Z1541,(R u120 Z2837 120),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u15 Z747 15),(R u101 Z1889 101),(R Z3103 u128 128),(R u15 Z747 15)⟩,⟨(R u85 Z1062 85),(R u46 (R u37 Z2278 37) 46),Z3495,(R u85 Z1062 85)⟩,⟨Z1288,Z2590,Z3767,Z1288⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u15 Z1569 15),(R u120 Z2908 120),Z4033⟩,⟨(R (R Z824 u76 76) u79 79),(R u37 Z1960 37),(R u46 Z3168 46),(R (R Z824 u76 76) u79 79)⟩,⟨(R u85 Z1112 85),Z2383,Z3564,(R u85 Z1112 85)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2642,Z3795,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u42 Z478 42),Z1644,(R u121 Z2935 121),Z4132⟩,⟨Z927,(R u120 Z2045 120),(R Z3237 u59 59),Z927⟩,⟨(R u85 Z1168 85),Z2413,Z3618,(R u85 Z1168 85)⟩,⟨(R u85 Z1475 85),(R Z2669 u56 56),Z3861,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1519,(R u120 Z2793 120),Z3896⟩,⟨Z671,Z1782,(R u121 Z3037 121),Z671⟩,⟨(R Z1013 u28 28),(R (R Z2194 u44 44) u59 59),Z3341,(R Z1013 u28 28)⟩,⟨(R u120 Z1223 120),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3718,(R u120 Z1223 120)⟩⟩,⟨⟨(R u65 Z129 65),Z1546,(R u120 Z2841 120),Z3951⟩,⟨(R u15 Z780 15),(R u46 (R u37 Z1907 37) 46),(R u57 Z3112 57),(R u15 Z780 15)⟩,⟨(R u21 Z1077 21),(R u46 Z2332 46),Z3509,(R u21 Z1077 21)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2594,Z3775,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z408 1),(R u15 Z1573 15),(R u57 Z2923 57),Z4043⟩,⟨Z897,(R u37 Z1972 37),(R Z3206 u128 128),Z897⟩,⟨(R u21 Z1131 21),(R u15 Z2389 15),Z3572,(R u21 Z1131 21)⟩,⟨Z1433,Z2646,Z3820,Z1433⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z1657 u128 128),(R u121 Z2939 121),Z4140⟩,⟨Z936,Z2052,(R Z3260 u128 128),Z936⟩,⟨Z1182,Z2425,Z3653,Z1182⟩,⟨(R u85 Z1487 85),(R u120 Z2678 120),Z3866,(R u85 Z1487 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
