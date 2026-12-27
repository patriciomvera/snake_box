import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2651029 : Store4 := (node (node (node (node (node (lf 155653) (lf 14832804045) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 13503521126143398363182) (lf 99517413531813) (lf 99517413531813)) (node (lf 33538661720085) (lf 3187075) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241755205) (lf 1736788) (lf 6241755205) (lf 6241755205))) (node (node (lf 11208302727) (lf 194620404039779) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 1007715) (lf 26940786663461) (lf 26940786663461)) (node (lf 12416622761) (lf 3277083) (lf 12416622761) (lf 12416622761)) (lf 663629)) (node (node (lf 3556941829) (lf 60480052543526) (lf 3556941829) (lf 3556941829)) (node (lf 4094042157) (lf 1859763) (lf 4094042157) (lf 4094042157)) (node (lf 1564735) (lf 3178821) (lf 1564735) (lf 1564735)) (lf 50583239802948)) (node (node (lf 712727) (lf 62129722662957) (lf 712727) (lf 712727)) (node (lf 1450033) (lf 68727664902236) (lf 1450033) (lf 1450033)) (node (lf 1468220762757849094) (lf 3318163) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1108007568553951382))) (node (node (node (lf 4630585349) (lf 778331) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 1974385) (lf 125906229436549) (lf 125906229436549)) (node (lf 32988905898004) (lf 3260675) (lf 32988905898004) (lf 32988905898004)) (node (lf 1695823) (lf 1966192) (lf 1695823) (lf 1695823))) (node (node (lf 335881) (lf 59380406698052) (lf 335881) (lf 335881)) (node (lf 26391030841380) (lf 811059) (lf 26391030841380) (lf 26391030841380)) (node (lf 4501284810151336230938) (lf 3211559) (lf 4501284810151336230938) (lf 4501284810151336230938)) (lf 1728595)) (node (node (lf 10182981059645083369476) (lf 9076843046387410583718) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7315365933) (lf 16980549813) (lf 7315365933) (lf 7315365933)) (node (lf 1613893) (lf 3293511) (lf 1613893) (lf 1613893)) (lf 1098999269653364932)) (node (node (lf 180232) (lf 13429788193594314162220) (lf 180232) (lf 180232)) (node (lf 7583703081) (lf 9445872513900345131196) (lf 7583703081) (lf 7583703081)) (node (lf 14430036103) (lf 3309933) (lf 14430036103) (lf 14430036103)) (lf 6241869907))) (node (node (node (lf 10000343173) (lf 6376054863) (lf 10000343173) (lf 10000343173)) (node (lf 2751782919) (lf 62129722499121) (lf 2751782919) (lf 2751782919)) (node (lf 9002857884217955877012) (lf 3178765) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6375989319) (lf 138552693194836) (lf 6375989319) (lf 6375989319))) (node (node (lf 1216014783430647814) (lf 9003074085041039229124) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8560118009301034123428) (lf 2007267) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1423171021246464044) (lf 3244331) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 6107619411)) (node (node (lf 12147925125) (lf 16175145191) (lf 12147925125) (lf 12147925125)) (node (lf 7449485359) (lf 16577781975) (lf 7449485359) (lf 7449485359)) (node (lf 1459221259950268420) (lf 3244363) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 9003002017000365523092)) (node (node (lf 29140078370853) (lf 139104396091597) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174686377) (lf 9445872510601273245884) (lf 16174686377) (lf 16174686377)) (node (lf 127556637982856) (lf 3285391) (lf 127556637982856) (lf 127556637982856)) (lf 8389369947))) (node (node (node (lf 1543626759) (lf 770128) (lf 1543626759) (lf 1543626759)) (node (lf 6912532487) (lf 62129655382064) (lf 6912532487) (lf 6912532487)) (node (lf 4161159206) (lf 3244303) (lf 4161159206) (lf 4161159206)) (node (lf 1712209) (lf 138552827412566) (lf 1712209) (lf 1712209))) (node (node (lf 5570224147) (lf 9003074085041038983332) (lf 5570224147) (lf 5570224147)) (node (lf 483375) (lf 2056419) (lf 483375) (lf 483375)) (node (lf 16980091061) (lf 3178813) (lf 16980091061) (lf 16980091061)) (lf 14698586323)) (node (node (lf 1237015) (lf 16175145129) (lf 1237015) (lf 1237015)) (node (lf 4228243471) (lf 1007675) (lf 4228243471) (lf 4228243471)) (node (lf 14295801989) (lf 3227987) (lf 14295801989) (lf 14295801989)) (lf 51682885648406)) (node (node (lf 55528088969221) (lf 7584211047) (lf 55528088969221) (lf 55528088969221)) (node (lf 417811) (lf 8188051518) (lf 417811) (lf 417811)) (node (lf 14631420108) (lf 3187075) (lf 14631420108) (lf 14631420108)) (lf 68725718556749)))) (node (node (node (node (lf 141838207991812) (lf 16980353237) (lf 141838207991812) (lf 141838207991812)) (node (lf 99517145063557) (lf 132507192058063) (lf 99517145063557) (lf 99517145063557)) (node (lf 32988906012708) (lf 3195139) (lf 32988906012708) (lf 32988906012708)) (node (lf 7315497029) (lf 1753174) (lf 7315497029) (lf 7315497029))) (node (node (lf 1122313) (lf 15504023779) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 1007699) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228358203) (lf 3178789) (lf 4228358203) (lf 4228358203)) (lf 925777)) (node (node (lf 5704425477) (lf 56631426072614) (lf 5704425477) (lf 5704425477)) (node (lf 7315267629) (lf 1728691) (lf 7315267629) (lf 7315267629)) (node (lf 516155) (lf 3293509) (lf 516155) (lf 516155)) (lf 50583239802900)) (node (node (lf 5838659591) (lf 68727060930637) (lf 5838659591) (lf 5838659591)) (node (lf 62125695688745) (lf 68727664902204) (lf 62125695688745) (lf 62125695688745)) (node (lf 1468229558850871302) (lf 3228003) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1108003719927611542))) (node (node (node (lf 2483200005) (lf 778327) (lf 2483200005) (lf 2483200005)) (node (lf 810742502202318980) (lf 62129856946257) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6936804533563976614036) (lf 3293443) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436465223) (lf 2064508) (lf 5436465223) (lf 5436465223))) (node (node (lf 11342520455) (lf 59380406698020) (lf 11342520455) (lf 11342520455)) (node (lf 22542538801160) (lf 679987) (lf 22542538801160) (lf 22542538801160)) (node (lf 1548349) (lf 3309863) (lf 1548349) (lf 1548349)) (lf 5839167571)) (node (node (lf 12147925139) (lf 9076870068535266164902) (lf 12147925139) (lf 12147925139)) (node (lf 15906218149) (lf 16443547861) (lf 15906218149) (lf 15906218149)) (node (lf 55531042086981) (lf 3342663) (lf 55531042086981) (lf 55531042086981)) (lf 990909030104334484)) (node (node (lf 163848) (lf 13429788191944442740780) (lf 163848) (lf 163848)) (node (lf 11879702697) (lf 9445872513900345000124) (lf 11879702697) (lf 11879702697)) (node (lf 15503777927) (lf 3342701) (lf 15503777927) (lf 15503777927)) (lf 6376087635))) (node (node (node (lf 11074084997) (lf 6376104017) (lf 11074084997) (lf 11074084997)) (node (lf 6912548903) (lf 62129789829200) (lf 6912548903) (lf 6912548903)) (node (lf 9002857885867424645268) (lf 3244301) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7449731143) (lf 125358687682646) (lf 7449731143) (lf 7449731143))) (node (node (lf 26389218689032) (lf 8707908163813707907236) (lf 26389218689032) (lf 26389218689032)) (node (lf 8560081976655523119240) (lf 2007251) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1423205656064114732) (lf 3260715) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 5839151123)) (node (node (lf 14295408773) (lf 15638257833) (lf 14295408773) (lf 14295408773)) (node (lf 4228243495) (lf 1024123) (lf 4228243495) (lf 4228243495)) (node (lf 14295867589) (lf 3260747) (lf 14295867589) (lf 14295867589)) (lf 1098999269653250196)) (node (node (lf 55528357437477) (lf 139104127590573) (lf 55528357437477) (lf 55528357437477)) (node (lf 434227) (lf 7449862207) (lf 434227) (lf 434227)) (node (lf 127557309071496) (lf 3309935) (lf 127557309071496) (lf 127557309071496)) (lf 6241820749))) (node (node (node (lf 2617434119) (lf 753744) (lf 2617434119) (lf 2617434119)) (node (lf 10847144907794660253702) (lf 9445818464107210014896) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4161159190) (lf 3178773) (lf 4161159190) (lf 4161159190)) (node (lf 7583965263) (lf 138553766936676) (lf 7583965263) (lf 7583965263))) (node (node (lf 1220629) (lf 1892455) (lf 1220629) (lf 1220629)) (node (lf 163831125229612) (lf 2056403) (lf 163831125229612) (lf 163831125229612)) (node (lf 2072765) (lf 3277117) (lf 2072765) (lf 2072765)) (lf 14295916691)) (node (node (lf 188435) (lf 1941613) (lf 188435) (lf 188435)) (node (lf 7449600047) (lf 16980599003) (lf 7449600047) (lf 7449600047)) (node (lf 15369543813) (lf 3277139) (lf 15369543813) (lf 15369543813)) (lf 47834259308566)) (node (node (lf 55528894341157) (lf 7584211023) (lf 55528894341157) (lf 55528894341157)) (node (lf 12550840499) (lf 7382745150) (lf 12550840499) (lf 12550840499)) (node (lf 5436448837) (lf 3219847) (lf 5436448837) (lf 5436448837)) (lf 12839492372788973043788)))) (node (node (node (node (lf 9798992004) (lf 16980353229) (lf 9798992004) (lf 9798992004)) (node (lf 125906229469349) (lf 131957436235982) (lf 125906229469349) (lf 125906229469349)) (node (lf 32988906012692) (lf 3227907) (lf 32988906012692) (lf 32988906012692)) (node (lf 7315628109) (lf 1867876) (lf 7315628109) (lf 7315628109))) (node (node (lf 2751537159) (lf 1876069) (lf 2751537159) (lf 2751537159)) (node (lf 26940786663433) (lf 1007667) (lf 26940786663433) (lf 26940786663433)) (node (lf 4094124083) (lf 3227941) (lf 4094124083) (lf 4094124083)) (lf 16174948559)) (node (node (lf 5704687637) (lf 9076870068535266394310) (lf 5704687637) (lf 5704687637)) (node (lf 4094009381) (lf 16980549861) (lf 4094009381) (lf 4094009381)) (node (lf 516143) (lf 3342661) (lf 516143) (lf 516143)) (lf 46734747664404)) (node (node (lf 180244) (lf 68726792429645) (lf 180244) (lf 180244)) (node (lf 3288703017) (lf 68727664771132) (lf 3288703017) (lf 3288703017)) (node (lf 13893165191) (lf 3178861) (lf 13893165191) (lf 13893165191)) (lf 9076798001593970114710))) (node (node (node (lf 4630683653) (lf 778319) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 62129856946225) (lf 1368103) (lf 1368103)) (node (lf 9002857885867424759972) (lf 3326211) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376005711) (lf 125358553464916) (lf 6376005711) (lf 6376005711))) (node (node (lf 11342520453) (lf 55531914428452) (lf 11342520453) (lf 11342520453)) (node (lf 26391030841352) (lf 67076786634802) (lf 26391030841352) (lf 26391030841352)) (node (lf 68723570860085) (lf 3162411) (lf 68723570860085) (lf 68723570860085)) (lf 6107603027)) (node (node (lf 14295408787) (lf 9076870067985174806694) (lf 14295408787) (lf 14295408787)) (node (lf 3288719399) (lf 16443547829) (lf 3288719399) (lf 3288719399)) (node (lf 55531042021381) (lf 3162443) (lf 55531042021381) (lf 55531042021381)) (lf 1098999269653364884)) (node (node (lf 155037179535378) (lf 139104396091621) (lf 155037179535378) (lf 155037179535378)) (node (lf 16174686383) (lf 9445872513899808129212) (lf 16174686383) (lf 16174686383)) (node (lf 127557309087940) (lf 3162479) (lf 127557309087940) (lf 127557309087940)) (lf 1810525))) (node (node (node (lf 2617319431) (lf 6308986960) (lf 2617319431) (lf 2617319431)) (node (lf 3154436103) (lf 62129789829168) (lf 3154436103) (lf 3154436103)) (node (lf 3422871575) (lf 3260685) (lf 3422871575) (lf 3422871575)) (node (lf 7449862223) (lf 126458199326806) (lf 7449862223) (lf 7449862223))) (node (node (lf 43981404733448) (lf 9003056068993060733092) (lf 43981404733448) (lf 43981404733448)) (node (lf 8560118009301034123400) (lf 2007219) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1423205656064065580) (lf 3309867) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 12470404365078758055954)) (node (node (lf 14295670933) (lf 16175145189) (lf 14295670933) (lf 14295670933)) (node (lf 3154436111) (lf 8389615707) (lf 3154436111) (lf 3154436111)) (node (lf 15369609413) (lf 3293515) (lf 15369609413) (lf 15369609413)) (lf 1761367)) (node (node (lf 29139809902597) (lf 1135039063399170220) (lf 29139809902597) (lf 29139809902597)) (node (lf 3959857203) (lf 8188182622) (lf 3959857203) (lf 3959857203)) (node (lf 745551) (lf 3342703) (lf 745551) (lf 745551)) (lf 8389369941))) (node (node (node (lf 4764917767) (lf 1859683) (lf 4764917767) (lf 4764917767)) (node (lf 96218610196615) (lf 9445818464106941382832) (lf 96218610196615) (lf 96218610196615)) (node (lf 3355754518) (lf 3277077) (lf 3355754518) (lf 3355754518)) (node (lf 663631) (lf 138553901154406) (lf 663631) (lf 663631))) (node (node (lf 3556941843) (lf 61029808136231) (lf 3556941843) (lf 3556941843)) (node (lf 12483674284) (lf 2056371) (lf 12483674284) (lf 12483674284)) (node (lf 12685058221) (lf 3326269) (lf 12685058221) (lf 12685058221)) (lf 1744981)) (node (node (lf 5838659603) (lf 68727060930661) (lf 5838659603) (lf 5838659603)) (node (lf 4058562945784431820814) (lf 16980598971) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 125908377182341) (lf 3342675) (lf 125908377182341) (lf 125908377182341)) (lf 51682885550102)) (node (node (lf 55528894275589) (lf 7449927759) (lf 55528894275589) (lf 55528894275589)) (node (lf 12148170899) (lf 17249050865) (lf 12148170899) (lf 12148170899)) (node (lf 6241787981) (lf 1376296) (lf 6241787981) (lf 6241787981)) (lf 14832853205)))) (node (node (node (node (lf 2483101701) (lf 1826911) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 131957436039342) (lf 125906229502117) (lf 125906229502117)) (node (lf 29140413874196) (lf 3252619) (lf 29140413874196) (lf 29140413874196)) (node (lf 6241755149) (lf 1884262) (lf 6241755149) (lf 6241755149))) (node (node (lf 2751537157) (lf 59930162274341) (lf 2751537157) (lf 2751537157)) (node (lf 26940786647049) (lf 811091) (lf 26940786647049) (lf 26940786647049)) (node (lf 8254890043) (lf 3162407) (lf 8254890043) (lf 8254890043)) (lf 16174948557)) (node (node (lf 46732801122309) (lf 8781695141208057757862) (lf 46732801122309) (lf 46732801122309)) (node (lf 7315234853) (lf 16980549845) (lf 7315234853) (lf 7315234853)) (node (lf 1153025970829459632) (lf 3227975) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 50583239688212)) (node (node (lf 1476558856) (lf 13429734148748914294828) (lf 1476558856) (lf 1476558856)) (node (lf 62125695672361) (lf 68726725247036) (lf 62125695672361) (lf 62125695672361)) (node (lf 15503909063) (lf 3244397) (lf 15503909063) (lf 15503909063)) (lf 6376104027))) (node (node (node (lf 4630814725) (lf 6376087639) (lf 4630814725) (lf 4630814725)) (node (lf 3154452519) (lf 62129856716849) (lf 3154452519) (lf 3154452519)) (node (lf 9002857885867424759956) (lf 3350935) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449747535) (lf 126458065109076) (lf 7449747535) (lf 7449747535))) (node (node (lf 1207006484530044932) (lf 59380406452260) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 26391030824968) (lf 2056437) (lf 26391030824968) (lf 26391030824968)) (node (lf 68723570810925) (lf 3195179) (lf 68723570810925) (lf 68723570810925)) (lf 5704933395)) (node (node (lf 117110136283283) (lf 15638257893) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 16443416757) (lf 4228259887) (lf 4228259887)) (node (lf 1459212463857246212) (lf 3195211) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1098995421161226388)) (node (node (lf 1351717) (lf 132507057823949) (lf 1351717) (lf 1351717)) (node (lf 16174686381) (lf 9335178535360133824700) (lf 16174686381) (lf 16174686381)) (node (lf 1044949476048404616) (lf 3211631) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 6241869909))) (node (node (node (lf 4764803079) (lf 770140) (lf 4764803079) (lf 4764803079)) (node (lf 6912598055) (lf 62129789599792) (lf 6912598055) (lf 6912598055)) (node (lf 4228177943) (lf 3211535) (lf 4228177943) (lf 4228177943)) (node (lf 16040730831) (lf 131955757547606) (lf 16040730831) (lf 16040730831))) (node (node (lf 1543675923) (lf 9003074083391570215076) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 2023651) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1548469) (lf 3326251) (lf 1548469) (lf 1548469)) (lf 14430150867)) (node (node (lf 117110136283269) (lf 15638241449) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449468967) (lf 1007707) (lf 7449468967) (lf 7449468967)) (node (lf 15369674949) (lf 3342667) (lf 15369674949) (lf 15369674949)) (lf 51682885648454)) (node (node (lf 55528894308389) (lf 1957999) (lf 55528894308389) (lf 55528894308389)) (node (lf 483379) (lf 8188182590) (lf 483379) (lf 483379)) (node (lf 181425459019852) (lf 3252619) (lf 181425459019852) (lf 181425459019852)) (lf 8389369933))) (node (node (node (lf 4765048839) (lf 6913040483) (lf 4765048839) (lf 4765048839)) (node (lf 127004935774343) (lf 9445818463007429755056) (lf 127004935774343) (lf 127004935774343)) (node (lf 4161060886) (lf 3244315) (lf 4161060886) (lf 4161060886)) (node (lf 7583965261) (lf 138554572243056) (lf 7583965261) (lf 7583965261))) (node (node (lf 5704425491) (lf 60480052543558) (lf 5704425491) (lf 5704425491)) (node (lf 3288703013) (lf 1859795) (lf 3288703013) (lf 3288703013)) (node (lf 16980091061) (lf 3350935) (lf 16980091061) (lf 16980091061)) (lf 51132995510293)) (node (node (lf 188423) (lf 62129722662989) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 2072701) (lf 16040452263) (lf 16040452263)) (node (lf 1630279) (lf 3178845) (lf 1630279) (lf 1630279)) (lf 1108007568553951430)) (node (node (lf 10773348923201055662084) (lf 7449927727) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1482805) (lf 3162371) (lf 1482805) (lf 1482805)) (node (lf 7315529805) (lf 1474612) (lf 7315529805) (lf 7315529805)) (lf 16980353243)))))
set_option maxRecDepth 65536 in
private def p2651029 : Prog := (q (q (q (q (q (q (q (q (w 0x42e08582b50225 0x762089c2d305f1 0xa8c17c41ab8356 0xbc415782ec856b) (w 0x3cc0228104855f 0x8cc158823885db 0x8e615581d88467 0x72e0e982b30395)) (q (w 0x46a0e9c2bb0399 0x5640e742bb81e6 0x87c11f405780ae 0xbc61bd834e82b3) (w 0x78a1d0c1670491 0xb4c17a43a382ce 0xe9e15182f4874b 0x41a1d4c2d305ed))) (q (q (w 0x35408c43ab81e6 0x54c0e540d581b2 0xcd41b0835481b3 0x43a0a9c0bb02ee) (w 0xeb602780fd81fa 0x4e6164813905d5 0xbae05d830f066d 0xaba19bc2c70399)) (q (w 0xbe2102c20504e2 0xaac0e2427185ae 0xcd619a80ba875f 0xec612c80f10169) (w 0xb9206cc20101b1 0x8c0b943b385a6 0xb4c17141998332 0xede0ab8234876b)))) (q (q (q (w 0xdba0ebc20b03ad 0xbc6140817705e2 0xcc41dcc3770609 0xee41a843bb8006) (w 0x40a1dcc1770006 0xaa408c43bd81e6 0xf060798118877f 0x8a2186c30f0619)) (q (w 0x3f2187c1c1054e 0xb4c17040fd8096 0x82c03081dc8787 0xc1c1828002878b) (w 0xc1e0c182e0860b 0x2ea1e3c0450755 0xcc405d43bb8776 0x70c15182e08663))) (q (q (w 0xd461a881768793 0xa1e5c045020d 0xb8217fc30105fe 0x1a2180c2d304ba) (w 0xec03243cd80be 0x3cc08e43cf80b2 0xec0f681cc87a3 0xf56020806a87a7)) (q (w 0x8fa0aec15d0395 0xbd20e5c1db054e 0xa8417041db84f2 0xf6610f824087af) (w 0xa521edc06f0215 0x97417143dd84f2 0xf7e13682e885c7 0xf8615882c10219))))) (q (q (q (q (w 0xf6a186c30d0005 0x87c121412b8256 0xede16583b687b7 0xa185c30b0005) (w 0xc2400143038606 0xc2619680ba8007 0x2ea196c32f0175 0xd340bb40bb8666)) (q (w 0xcce1a78176865f 0x5da1a6c35302ed 0xd5c0bb434f86aa 0xd4e1ac81b482ef) (w 0x6d21aac35b0369 0xd8c11041b586ba 0xc9e1bc83268443 0xc221abc37906d9))) (q (q (w 0xde4197430986f2 0xc0e1bd8302865f 0xcca196c37b0659 0xddc192433386f6) (w 0xd1e1bb8346864b 0x8821a9c37706a5 0xdc418a422186ee 0xe1b88002862b)) (q (w 0xd3205dc3710175 0xd841a1434d86e2 0xd261b083488687 0xd3a185c3610615) (w 0xcfc19e434f86c2 0xcfe12d8236867b 0x40a1acc0f30209 0xd040a7435b80ee)))) (q (q (q (w 0x8ac114832f00f2 0xd861eb822a86bb 0x6be0d781ad0771 0x7921b1c19f0435) (w 0x16c18241e5840e 0x9e4049824086db 0x59c1264371843e 0x9c6104827086ef)) (q (w 0xde60cd819f02ed 0xa4a16bc2d705e9 0x82416b425f84be 0x5da16bc28f06f2) (w 0x83410482f304be 0x50c17582d70432 0xbdc16c82ea84bf 0xb5e138828f06f2))) (q (q (w 0xdee03481170159 0x16c1dc43d78052 0x8ac10e837687c7 0xeea1bbc08d0142) (w 0x2ac08c807901ee 0x9dc14683768777 0xe34049838f05a2 0xeec053822a86ef)) (q (w 0x46402f805b0552 0xe341468377023e 0x8621bbc0e701c6 0x9aa1ddc29705e6) (w 0xc32135c34f06d2 0x1a4021803f00be 0xfc03243e580d6 0x9418643e780b6)))))) (q (q (q (q (q (w 0xf9c1f283e9804e 0x7cc106817687cb 0xf941bc821b0432 0x46a1f6c27107d7) (w 0xbac18680f700b6 0x1e40398091011e 0x46a1f7c0af015a 0xfba07cc05b01f2)) (q (w 0x85a1f4c0f907d2 0xfb21f7c1ef0412 0x46a1ebc38107ae 0xc18e43ed8556) (w 0xfce02a81cc87e3 0xfd60db82c90406 0x8a41158079029d 0xcbc1af81fa87ef))) (q (q (w 0xd7e1fa83d683f7 0x6540f383e902ed 0xa6414b83bb030a 0xe4c0d1821b0432) (w 0xa9408c435f86be 0xeee1f783ea854b 0x7821b6c05f06d9 0x7b410381cd079e)) (q (w 0x7860db821b0432 0xa4a1afc0e906bd 0x97412f82d706ee 0x38c1dd8391071a) (w 0xce4098425f81ce 0xde21bbc30905af 0x86c16a812705d6 0xd821e7c2e705c2)))) (q (q (q (w 0x97a1ebc25d03ea 0xcbc16b425f86be 0x66c0cf82d5024e 0x1cc14c82e705c2) (w 0xb5e0fa83d704ba 0x5dc14b81950431 0xb541ae43d786f2 0x48c089435d8542)) (q (w 0x2a4039813107d3 0xb440b3824d011a 0xfdc10e821f071e 0xde4197833d0682) (w 0xb8c17081f10426 0x66c0cf827706ba 0xe3412e8299052a 0xd7c07f83bb0722))) (q (q (w 0x5641ce40a984be 0xe720acc15f02ce 0x19210ec2d106e2 0x81c02c821707a6) (w 0xa3c0ac81df03c6 0xb3c1cd821d03c2 0xb3c1f94159836e 0x48c17b41e1836e)) (q (w 0x86a0f1c34f066a 0xfca10ec3cf0522 0x39c0ac821d03da 0x6dc167835f01c6) (w 0x9c0a740e38152 0xbaa073c0af045e 0x2e4098415987d2 0xd04073807302b2))))) (q (q (q (q (w 0x84c1eb832f067a 0xd7417182e103e2 0x97414c819b033e 0x38c1c5838501cf) (w 0x3fc1af80a9037a 0x38e16181cc8153 0xe6407482d701cd 0xd7c07f80a90726)) (q (w 0x15e16780568153 0x39e06780d105ed 0x1a4055801b05fd 0xa4021803f044e) (w 0xcbc0d681c30382 0x5fc0c6826906ca 0x3a6061821b042e 0xfbc098c3e502ed))) (q (q (w 0x2aa0acc18d0296 0x66e01280690036 0x85c0748159061d 0x9a2074c0a90436) (w 0x2aa0acc32f06ca 0x30c0ac419f804e 0x33415280e6835b 0xa0417a40cd819e)) (q (w 0x876150821f037b 0x77e168816703bd 0xd12126c0c304d1 0x53e006814f061a) (w 0x53c11780790771 0x82401b805f02b2 0x3940d0806b00d2 0x472072c18d0052)))) (q (q (q (w 0x1aa052c069014a 0x2a4072400d801a 0x39610b821b01d2 0x4c2074c28105ed) (w 0x994104821b031a 0xab2098c2d305c2 0x78c07b8281043e 0xd541a7837302a6)) (q (w 0x1ac0348037069a 0x30413281310052 0xecc10482e101ce 0x86c0c680a905a6) (w 0x9940a5830e8263 0x78e1f8804882b3 0x39610b813101c9 0x1aa00ec01d0485))) (q (q (w 0x6ba098c0270086 0x52e0e181c70296 0x6460c88195047d 0xc32006c0270019) (w 0x1e40358069006e 0x6c00e4195814e 0x9360bf824c803b 0xdac17f8195033d)) (q (w 0x614117419f86ca 0xf8c05241858302 0x8ac11782a9001a 0x360cd8185035a) (w 0xc401a8187005d 0xc0c17f83170622 0x1e4034805f00b6 0x83400680bf014e))))))) (q (q (q (q (q (q (w 0x8a2052c21303ce 0x93410e83f7037e 0x6540cf834506ea 0x9c2050c17d0142) (w 0x284055800d022e 0x1a4035805f00b6 0x29410c8029033a 0x3607280a9019a)) (q (w 0x912050c2d905f1 0x87c00e40a582ce 0x84c0ce81bc819b 0xd5c18a802f006a) (w 0x64066831b063a 0x1ac01b81e30092 0x2fc053807900d2 0xb4c07381f703ea))) (q (q (w 0x8640c782f48033 0x45c0744035841a 0xa405580690126 0x6401a833306de) (w 0x39c0f881f701fe 0xdc0f1401985a6 0x39400c800c806f 0x941e6400d8152)) (q (w 0xfc01c81c28033 0x3600683848073 0x9e03c8027015d 0xda024c1b70745) (w 0x2b4034806b0036 0x3401380ff0052 0xa840948330804f 0x1b409a82690452)))) (q (q (q (w 0x6fc039808f022a 0x1a403580af015a 0xcec1b3802906f6 0xf9c00183050642) (w 0x7cc0f780190262 0x2a407f802703ea 0x5fc1874003801a 0xc4019403782f6)) (q (w 0xc4c18c808f005e 0xe4039801b060a 0x4c403480af015a 0x85c01b818d0052) (w 0x9c001800d0436 0x36091811a8007 0xbda013c20d05f1 0xda4133402985b2))) (q (q (w 0x86a017c17f069e 0xd42018c1f30342 0xc1c24033868e 0xde10f822c8007) (w 0xba201cc1b703bd 0x8241a8407385ba 0x3b405e40a7841a 0x6dc02b40a981de)) (q (w 0x2ae02781ce80af 0x582056c1910431 0xd0c1b440e5803e 0x472074c26702a2) (w 0xc2c1b680998132 0x8fa076c3350662 0x2b6056818f0316 0x3be0a68043038d))))) (q (q (q (q (w 0x45617f834102a1 0x79208bc27305dd 0x1840ec41358352 0x5ee13d82f482a3) (w 0x6161658157039d 0xeda045c0cb0115 0x55c11940cb8446 0x63e0d28172830f)) (q (w 0x1ca0c8c1bb0399 0xb141ef407384da 0xa7c0cb829a832b 0x1ac0cc821a832f) (w 0x8d404582308333 0x472045c2b3057e 0xb44024419b8472 0x4ec17e82ae8093))) (q (q (w 0x18411c811a833b 0x6861d381d8833f 0x2920d4c1b70309 0x82c17a40a58446) (w 0x7cc1b141ad85a6 0x62c15181d6837b 0x6dc19b418b806a 0x4ec10241b78406)) (q (w 0xb1403941bf85fa 0x5660fc815880e7 0x73e12382b70495 0x5da03bc0770755) (w 0x4e20bbc1ef03e6 0xb1c101805503a6 0x77e03e810683a7 0x4e20d5c0610355)))) (q (q (q (w 0x46209cc2db03fe 0x90208cc123024a 0x33e06880cf077e 0x762068c06100cd) (w 0x1840cd405d80ba 0x7a40f5821483c7 0x5ee151817a83cb 0xa4c14b80c304d5)) (q (w 0x7a60f583548187 0x8ac0c1826102a5 0xd2c0b141eb845a 0xac415f81d083f3) (w 0x8640be821683a3 0xc2c195809a83ff 0xe4c0658394840b 0x29612780a48197))) (q (q (w 0xa4a10ec1450781 0x63613d82f5031a 0x8a607980610235 0x58a116c20b0225) (w 0x86a117c351068e 0x95411842338346 0x91602280668473 0x91e030809307a1)) (q (w 0x47a125c09303c5 0xc340fc424d85e6 0x47415581d683f3 0x98611082ac84bf) (w 0x75e03083ed03ad 0x996020803d01d9 0x6d2133c36d0661 0x82c12541b5861a)))))) (q (q (q (q (q (w 0x9a61b680648497 0xc12052c2d10149 0xa2135c3310122 0x79c170428f8286) (w 0x3040a941e785aa 0x5c00a825e82a7 0xcb4194425f80c2 0xb840be82928523)) (q (w 0xa4404d417d84c6 0x14e029815c8523 0x9e40ed82a10481 0xc2419c813282bb) (w 0x96012806683b7 0x6aa149c06100c9 0x49c15641ab8416 0x2860a180a0824f))) (q (q (w 0x67211bc273046d 0x3dc093419d84da 0xd8409582e681ef 0x34c04d412784ba) (w 0xfc021830c8257 0x9ce062807e807f 0xa6606d80c906ed 0x73a14dc0d705ed)) (q (w 0x38414b429f84ee 0x57e0af829e81c3 0x48c14bc0c503b5 0xa0e141829c853f) (w 0x2260ad80890469 0x2a40aa819702f1 0x1cc15c823105b6 0x95413682c5032a)))) (q (q (q (w 0xf1c13982ec80e7 0x56e0d282828153 0x40a0afc08d02bd 0xb34044410380e2) (w 0x33e04b80ce8113 0x656164813f01f9 0xb2410180e3021d 0x7e2071c13f00aa)) (q (w 0xa5209fc27b04f2 0x24411741978192 0x80e03a81068123 0x7e20c5c18b0431) (w 0x3d408241f98326 0x8660d9820481eb 0x97c06281230521 0x474068835901a6))) (q (q (w 0x18407983ab0452 0x66c0af81a081a3 0x51410c415f878a 0x1840cf819b03b2) (w 0x8a600f81dc8433 0x1a2031c063023a 0x18c0fc422f802a 0x18410583c50342)) (q (w 0x8ec01e804101e6 0x8a410c40638526 0x7620fcc0610336 0x172107c20f0362) (w 0x23c1e0405d8366 0x74c1bf41b3828a 0x56e128815a83a7 0x5420aec09302b9))))) (q (q (q (q (w 0x7ec10b41518362 0xb7c0c581ff02a2 0xa020c5c20b0356 0xa8c15a82f501b6) (w 0x7ee1a4832a8363 0x5be12b815702dd 0x5e205fc0bf07b9 0x7720d3c1a5034e)) (q (w 0x1840eb81cb05e6 0x23e047826a8397 0x104047836d0239 0x40a047c0f3007a) (w 0x5c1214103825e 0x5e0668069002a 0x8fa019c03302c1 0xb82034c24101ca))) (q (q (w 0x71c1518149067e 0x1a2066c1f50386 0x2aa034c351068e 0x732055c1bb059e) (w 0x2b403440e583fa 0x5141bb4069837a 0x7404c40ad8286 0x93c06f8248803b)) (q (w 0xa1c16881670446 0xfbc0344099850a 0xb8414c83a480d3 0xb4c08983b30246) (w 0x10c0d781c081bf 0xac0b2816e8087 0x10400383aa82c3 0x60408a400787aa)))) (q (q (q (w 0xe0208ac1c50386 0x144002416f8356 0x21c11b404b8096 0x7ec0954051859a) (w 0x4ac08e416382c6 0x10c0e3412b8236 0x44c06d83a48087 0x6f616783ac835f)) (q (w 0x58a039c2fd00e5 0x31c1de4163803e 0xb920e0c12f076a 0x58c0cd41c383ea) (w 0x320b1c061078a 0x93c1d0400d824a 0x642092c2d10446 0x8f40d0404d809a))) (q (q (w 0x1840e5820b0323 0x6be10581ae838b 0xafc0458013076d 0x45e16281168027) (w 0x7dc10a817f05c1 0x2400780ae82ff 0x2be0e2819a8013 0x716030824d03c5)) (q (w 0xe2a0c0c181060d 0x4dc1bf41cb8316 0xe640d58390826f 0x25c06780dc8357) (w 0x25e0a280d504fe 0xa5a067c00706d9 0x47408d800d01a6 0x3c11380e881a7)))))))) (q (q (q (q (q (q (q (w 0x3e1d583c9038e 0x5b206ac0950439 0x31c08440dd82ca 0xe62074c12f076a) (w 0x5bc1c141098396 0x5960c583948237 0x53a0b6c18b0725 0xc1bf414f8306)) (q (w 0x3960dc80e48007 0x64098803f04d1 0xfe0fa838a8033 0x40c1ac808f0661) (w 0x34c083410381e6 0x7841bf4131820a 0x15602a837e8307 0x51409f807903d5))) (q (q (w 0x28400f82a702f6 0x67c0cd805d0342 0x7e10781dd03b2 0xdfa02ec13d06fd) (w 0x4341bf40798102 0x436087837e8103 0xdfa087c11106fd 0x13c1bf410b8216)) (q (w 0x446167837e809f 0xdfa09ec2cd06fd 0x20c1bf41218242 0x3ee07d837e8107) (w 0xdfa042c08506fd 0xf841bf4087810e 0x22e07f808a827f 0xdfa02bc05706fd)))) (q (q (q (w 0x49c1bf41398272 0x3f607e837e824f 0xdfa071c0e306fd 0x2241bf417b832a) (w 0x2ae055837e8113 0xdfa0cac1bd06fd 0x1441bf404b8096 0x4e07f801280a3)) (q (w 0x3fe0a683af03bd 0x19a012c05f0049 0x6cc133406786da 0x80a08ec0f3023a) (w 0x50c08e414d8082 0x1c603a80710782 0x79c09180e702a5 0xea41da818d052a))) (q (q (w 0x1d6169817d074a 0x292073c13b00e5 0x60400740998132 0x3e16981f5038e) (w 0x2960aa826f0471 0x47612a81a702e5 0x35e06b80db0781 0xeac01b803d029d)) (q (w 0x3cc10f83cb0456 0x440098184806f 0x5e2008c157005a 0x14052802b031e) (w 0x13415f81b90116 0x55c16581c900a6 0x6940b0401384aa 0x6ec0bc808b000a))))) (q (q (q (q (w 0x372026c25502ae 0x662029c179034a 0x7b402681850076 0x954009820103fa) (w 0x4408e404d82ae 0x55c00981fd009a 0x224002401184aa 0x61407282bf00a6)) (q (w 0x954165805501b2 0x460ab80110156 0x78c1e2819103f1 0x4e020820b00c2) (w 0x6a402b804f0009 0x13e02a81a8809b 0x14e10582790341 0xbc202bc20b0341))) (q (q (w 0x21c087408982a2 0x47c04a8376810f 0xaea006c05f001a 0x1a200dc3c10036) (w 0x11c07f406984f2 0x22e03883c6808f 0xf0204ac01b0409 0xbfa052c1450536)) (q (w 0x4aa02fc05b00be 0x17c1e88245002a 0x3cc0548323064e 0x2ae05b837c8153) (w 0xdf205bc1370215 0xec41be4085810a 0xa6091802881b3 0xdf2011c02300d5)))) (q (q (q (w 0x87c00b40db84b2 0x1e603c837c802f 0xdf206ec0eb06f9 0x95c1be40e581e2) (w 0x3c6129837c81d7 0xdf207fc12106f9 0x20c1be402b8056 0x27604e837c8107)) (q (w 0xdf204fc09f06f9 0x2c41be402d805a 0x2d605a837c8163 0x222059c0b306f9) (w 0x6b41e2817f0326 0x226169820b035e 0x2da087c0ff028d 0x27c0e740b780aa))) (q (q (w 0x4b407a411d82d6 0x2f403c80aa81eb 0x86058809d0042 0x21a032c0cf00c9) (w 0xb8202ec13d00ba 0xcc2043c2e50192 0xdb41e8406780ce 0xeac14b83588157)) (q (w 0x51406b82fa8163 0xa601481da8193 0x33e082829f020d 0x35e096812f0661) (w 0xe92045c0930115 0x12049c27b0422 0x2ba016c02d0056 0x4c06840af8416)))))) (q (q (q (q (q (w 0x2e404d811881a3 0xce418181330652 0x314069805f00b6 0xcc414880aa80bf) (w 0x7c40c6834e8137 0xc0412e833503ee 0xc7a055c2d3025a 0x82415d806d06da)) (q (w 0xb6405081430252 0x41401e83bd0016 0x31c05f406d81e6 0x414005803d01da) (w 0x65a005c0f3077a 0x83417a40b98182 0x1b408140bf84f6 0x31e0b2839c8183))) (q (q (w 0x6c2033c0f500cd 0x3b61a981e902ea 0x3e413881b501ed 0x40e096806c81ef) (w 0x4c2083c0f304c9 0xeaa08cc0f300c2 0x812062c359018a 0x3e41e0801b000e)) (q (w 0x2541e0401b8286 0xdb411783d0812b 0x50c08fc3310136 0xf6020803d012a) (w 0x17a00dc01b0161 0xd6400d80d5000e 0xf400dc0f30756 0x81c01c8382807b)))) (q (q (q (w 0xe041c3803d0192 0xf4022801a807b 0x1e00380a88037 0xf4404681250709) (w 0x17e0ad8178807b 0xe3a00dc0d10035 0x25601d8045036e 0xec02281b70701)) (q (w 0xe2c00d80a9818a 0x31c03183828037 0x1aa00dc01b00c7 0x2541d580710146) (w 0x2840ed835a80d7 0xe402c8207007a 0xe60d980f30092 0xf6092808d00e1))) (q (q (w 0x16c05081350229 0xe3406981db00b2 0xeac0128105007a 0x6cc0b382d100ee) (w 0x9601c80f3029a 0xe401280450701 0xe2c054801b00d6 0x2e4014401b80c6)) (q (w 0x25c13c828f0016 0x33c07b400b81e6 0x9607983590162 0x94083810100d9) (w 0x7401b807b00fa 0x960798097043e 0xa609d80730709 0x9c05381f30295))))) (q (q (q (q (w 0x34c1b682d90142 0xf1c02380b1019e 0x9400e804505da 0x2c1c48029043e) (w 0x7600d80f3012e 0x9e008800b0711 0xe6a00ec18b0039 0x75400d8027004a)) (q (w 0x462012c01d0722 0x7401283990026 0x740128399048e 0x2c00d40138036) (w 0x23401180b28017 0x25c067806f0782 0x6c02280f3078e 0xe7c06d80e50026))) (q (q (w 0x4c045801d0016 0xa2c1e1400b8036 0x7a40f881e5074a 0x88400082ad06a6) (w 0x2ec055832500fe 0x3cc07480f501ae 0xb4c05283590756 0xdb400a83d08027)) (q (w 0x35c07a809b00ce 0x3b4130401586b2 0xdbc00a800103be 0x35c19680bb0026) (w 0xd6407980e901ea 0x1a000c2d3014a 0xd6407480010156 0x400782d3014a)))) (q (q (q (w 0x47a000c00b01d2 0xb4c05281030382 0x34400580010082 0x41c03283308003) (w 0x40c0e080f3012e 0x3e0758186800f 0x600580070001 0x1c2003c08f01ad)) (q (w 0x1a009c0670146 0xeaa003c0c10206 0x5340e081b30026 0x7040d9800701e6) (w 0xe62000c00b0002 0x2da003c001009e 0x4027400b81fe 0x1c0ea81088027))) (q (q (w 0x5a40158170800f 0x40ab804d01d6 0x4e0098382802b 0x74a003c0070316) (w 0xe5a00dc00105fa 0x1d200ec011002a 0x1c13c800f04b6 0x32a011c001010a)) (q (w 0x894011801501d6 0x56000801d010a 0x222005c0010015 0x1c00ec061015e) (w 0x58c1164015802a 0x184049820b00a6 0x74410082748047 0x1c16f805500ba))))))) (q (q (q (q (q (w 0x3c1db80010582 0xa24042815701d6 0xe22007c0150002 0x5fc04840118022) (w 0x15c1e2820b038a 0x24c00ac2d300c2 0x92c030820f0022 0x1e009800f000e)) (q (w 0x57410682130185 0x1c1c0400f84f2 0x86c104802e8023 0xfa009c035042e) (w 0x9600881ed033a 0xb4c04380130785 0x9414482250716 0xec066401381ce))) (q (q (w 0x21407f810b027e 0x4dc1c58001027a 0x10a012c0110002 0x34182828d0012) (w 0x2b405380f90752 0x2fc043826301be 0xe2416983b30786 0x9401f80010716)) (q (w 0x82004c0130022 0x12c000808501d6 0x45c010c0bd01ba 0x42c04082bd01f6) (w 0x4f40f6813b01fe 0x82012c001010a 0x3ec0e3814900a2 0x42c040813f0076)))) (q (q (q (w 0x4f4012813b01fe 0xd42010c001010a 0x2640c481770032 0x46c1c381f303de) (w 0xb7c0f9800f000e 0x1e1c4822503de 0x8400382330711 0x1e00980110012)) (q (w 0x432004c001026d 0x4085400f8002 0x4e00080548023 0x3ea00cc0010221) (w 0x400140218002 0x9600081828007 0x49a013c0010271 0x407e40298002))) (q (q (w 0xd6000817a805f 0x65201bc0010159 0x406f40398002 0xf600080e28077) (w 0x3201fc0010095 0x407f400d8002 0x10e00080828083 0x43a022c00100f1)) (q (w 0x2400740018002 0x29c0068304808f 0xecc0ac8087006e 0x3e2006c0ef05a6) (w 0xecc043800d006e 0x10406c400d85a6 0x39417e80008093 0x10c00840018276))))) (q (q (q (q (w 0x2740244011800a 0xf41c5402b8056 0xfc008403d8082 0x12e01e8380807f) (w 0xac0f680290711 0x11405e8385004a 0x14009800f0042 0x24017800b0086)) (q (w 0x1600380190082 0xe02007c0390021 0x11a002c04b000a 0x12008c0190026) (w 0xf6a002c0070006 0x2d200cc27d0066 0x47404f827701c2 0xdc089402581e2))) (q (q (w 0x7d40e1800d010e 0x641ec400d85a6 0x23413880170062 0xb400080490282) (w 0xe22000c041006a 0xe1410f800100d2 0x9c02f4001800e 0x5e07282fd037e)) (q (w 0xfc02081a30049 0x41c380170712 0x10401a802d0012 0x1c1c2800d0716) (w 0x1c0014001800a 0x2f2000c3830002 0x3c02280210056 0x4c00580090022)))) (q (q (w 0x92c1ce40038082 0x9440af40058036 0xc1058061000a 0x2001c0010712) (w 0x6aa001c003003a 0xc00081d50316 0xe6a001c001003a 0x75400f800702da)) (q (w 0xf4001820b00c2 0xc01180058002 0x9ec00a40078002 0x82c01d81ad03e2) (w 0xc00280070496 0x816f0002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2651029 : (runProg 5 (evenMask 217) (s2651029,get4 s2651029 0) p2651029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h80 h91 h96 h100 h108 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u78 Z806 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z815 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z817 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z819 78) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u8 := (R (R (R Z3897 u15 15) u72 72) u79 79)
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2651029 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u78 Z2373 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z920,(R Z2829 u53 53),Z920,Z920⟩,⟨Z1305,Z3318,Z1305,Z1305⟩,⟨(R u37 Z1910 37),(R (R Z3970 u15 15) u79 79),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R u57 Z2923 57),Z990,Z990⟩,⟨(R u96 Z1431 96),Z3446,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u48 (R u8 Z2026 8) 48)⟩,⟨⟨(R u12 Z473 12),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u21 Z1078 21),(R u121 Z2943 121),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1553,Z3632,Z1553,Z1553⟩,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z2766,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,⟨Z1182,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1182,Z1182⟩,⟨(R (R Z1787 u33 33) u36 36),Z3756,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R Z2219 u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 (R u48 Z2385 48) 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z929,Z2859,Z929,Z929⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3323,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1958,(R (R Z3977 u15 15) u79 79),Z1958,Z1958⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u57 Z2927 57),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R Z1470 u157 157),Z3500,(R Z1470 u157 157),(R Z1470 u157 157)⟩,Z2064⟩,⟨⟨(R Z484 u14 14),Z2644,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u21 Z1085 21),(R u121 Z2979 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1712,Z3649,Z1712,Z1712⟩,(R Z2164 u108 108)⟩,⟨⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R Z2777 u53 53),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u8 Z1201 8),Z3206,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨(R u100 Z1800 100),Z3816,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u37 Z2281 37)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z2399 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z944 27),Z2875,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1339,Z3372,Z1339,Z1339⟩,⟨(R u37 Z1969 37),Z4122,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z2588,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,⟨Z1037,(R u121 Z2932 121),Z1037,Z1037⟩,⟨(R (R Z1521 u14 14) u32 32),Z3521,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u57 Z2076 57)⟩,⟨⟨(R u78 Z502 78),(R u100 Z2679 100),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u21 Z1133 21),(R u121 Z3039 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3665,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,Z2168⟩,⟨⟨Z894,Z2793,Z894,Z894⟩,⟨(R u96 Z1226 96),Z3210,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u100 Z1868 100) u108 108),Z3823,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u48 Z2332 48)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64) u176 176),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z956 27),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z3385,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨Z2011,Z4131,Z2011,Z2011⟩⟩,⟨⟨(R u1 Z421 1),Z2593,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u21 Z1050 21),(R u121 Z2939 121),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u96 Z1539 96),Z3598,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u121 Z2096 121)⟩,⟨⟨Z512,(R u100 Z2692 100),Z512,Z512⟩,⟨(R u21 Z1143 21),(R u63 (R u57 Z3118 57) 63),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u100 Z1753 100),Z3701,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z899,(R u63 Z2811 63),Z899,Z899⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3866,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,Z2346⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u78 Z2374 78),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z923,Z2838,Z923,Z923⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3319,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1911 37),(R (R Z3971 u15 15) u79 79),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z141,(R u121 Z2516 121),Z141,Z141⟩,⟨Z992,(R u57 Z2924 57),Z992,Z992⟩,⟨(R u21 Z1449 21),Z3488,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u48 (R u8 Z2031 8) 48)⟩,⟨⟨(R u12 Z474 12),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u21 Z1080 21),(R u121 Z2944 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3639,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u27 Z532 27),Z2767,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨Z1189,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1189,Z1189⟩,⟨(R (R Z1788 u33 33) u36 36),Z3769,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R Z2220 u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 (R u48 Z2388 48) 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z930 u81 81),Z2862,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1335,Z3325,Z1335,Z1335⟩,⟨(R u37 Z1959 37),(R (R Z3979 u15 15) u79 79),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u57 Z2928 57),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1500,Z3505,Z1500,Z1500⟩,(R u57 Z2067 57)⟩,⟨⟨(R u78 Z491 78),Z2645,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u85 Z1109 85),(R u121 Z2980 121),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1729,Z3651,Z1729,Z1729⟩,(R Z2165 u108 108)⟩,⟨⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R Z2778 u53 53),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u96 Z1213 96),Z3207,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u100 Z1801 100),Z3817,(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u37 Z2287 37)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u48 Z2437 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z945 27),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1340,Z3375,Z1340,Z1340⟩,⟨(R u37 Z1970 37),Z4125,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u136 136),Z2590,(R (R (R u8 Z374 8) u16 16) u136 136),(R (R (R u8 Z374 8) u16 16) u136 136)⟩,⟨Z1038,(R u121 Z2933 121),Z1038,Z1038⟩,⟨(R (R Z1524 u14 14) u32 32),Z3522,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,(R u57 Z2080 57)⟩,⟨⟨(R u78 Z503 78),(R u100 Z2683 100),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u21 Z1140 21),(R u63 (R u57 Z3106 57) 63),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u100 Z1749 100),Z3666,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2169 u108 108)⟩,⟨⟨Z896,Z2797,Z896,Z896⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u63 Z3231 63),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R u100 Z1870 100) u108 108),Z3824,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R u48 Z2340 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64) u176 176),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z959 u17 17),Z2907,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z3412,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u48 Z2019 48),Z4146,(R u48 Z2019 48),(R u48 Z2019 48)⟩⟩,⟨⟨Z459,Z2594,Z459,Z459⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2940 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3602,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,(R u121 Z2100 121)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z2753,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,⟨(R u21 Z1144 21),(R u121 Z3137 121),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u100 Z1754 100),Z3703,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z901,(R u63 Z2814 63),Z901,Z901⟩,⟨(R u121 Z1268 121),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u37 Z1906 37),Z3868,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R Z2354 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u78 Z2375 78),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z924,(R (R Z2853 u117 117) u127 127),Z924,Z924⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3321,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1913 37),(R (R Z3973 u15 15) u79 79),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u12 Z149 12),Z2541,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z995,(R u57 Z2925 57),Z995,Z995⟩,⟨(R u21 Z1452 21),Z3491,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u100 Z2043 100)⟩,⟨⟨(R u12 Z475 12),Z2641,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u21 Z1081 21),(R u121 Z2977 121),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3641,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z2770,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u8 Z1194 8),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u8 Z1194 8),(R u8 Z1194 8)⟩,⟨(R u100 Z1798 100),Z3810,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2222⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 (R u48 Z2390 48) 63),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z2863,Z936,Z936⟩,⟨Z1336,Z3327,Z1336,Z1336⟩,⟨(R u37 Z1960 37),Z4116,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1507,Z3517,Z1507,Z1507⟩,(R u57 Z2070 57)⟩,⟨⟨(R u78 Z492 78),Z2646,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u21 Z1130 21),(R u121 Z2981 121),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1732,Z3661,Z1732,Z1732⟩,(R Z2166 u108 108)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2790,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u96 Z1217 96),Z3208,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R u100 Z1865 100) u108 108),Z3818,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,Z2329⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z953 27),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u27 Z1355 27),Z3376,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u37 Z1972 37),Z4126,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u136 136),Z2591,(R (R (R u8 Z375 8) u16 16) u136 136),(R (R (R u8 Z375 8) u16 16) u136 136)⟩,⟨Z1040,(R u121 Z2934 121),Z1040,Z1040⟩,⟨(R (R Z1526 u14 14) u32 32),Z3524,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R Z2086 u33 33)⟩,⟨⟨(R u78 Z504 78),(R u100 Z2685 100),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u21 Z1141 21),(R u57 Z3111 57),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R u100 Z1750 100),Z3668,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2170⟩,⟨⟨Z897,(R Z2803 u117 117),Z897,Z897⟩,⟨(R u57 Z1242 57),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u37 Z1879 37),Z3825,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u48 Z2341 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2488,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z968,Z2910,Z968,Z968⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z3417,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u48 (R u8 Z2020 8) 48),Z4152,(R u48 (R u8 Z2020 8) 48),(R u48 (R u8 Z2020 8) 48)⟩⟩,⟨⟨(R u12 Z462 12),Z2613,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2941 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u78 Z1543 78),Z3604,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2117⟩,⟨⟨(R u12 Z516 12),Z2764,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1154 u151 151),(R u121 Z3138 121),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1758,Z3706,Z1758,Z1758⟩,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z903,(R u63 Z2823 63),Z903,Z903⟩,⟨(R u121 Z1271 121),(R u96 Z3305 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u37 Z1907 37),(R (R Z3963 u15 15) u79 79),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u78 Z2362 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2382,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R (R Z2856 u117 117) u127 127),Z927,Z927⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3322,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1914 37),(R (R Z3974 u15 15) u79 79),(R u37 Z1914 37),(R u37 Z1914 37)⟩⟩,⟨⟨(R u12 Z155 12),Z2560,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1001,(R u57 Z2926 57),Z1001,Z1001⟩,⟨(R u21 Z1456 21),Z3498,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u100 Z2049 100)⟩,⟨⟨Z479,Z2643,Z479,Z479⟩,⟨(R u21 Z1083 21),(R u121 Z2978 121),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u96 Z1654 96),Z3645,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z2776 u53 53),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1195,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1195,Z1195⟩,⟨(R u100 Z1799 100),Z3813,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u37 Z2278 37)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z2394 63),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z941 27),Z2869,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1337,Z3328,Z1337,Z1337⟩,⟨(R u37 Z1961 37),Z4117,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u121 Z2931 121),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1518,Z3519,Z1518,Z1518⟩,(R u57 Z2074 57)⟩,⟨⟨Z495,(R u100 Z2676 100),Z495,Z495⟩,⟨(R u21 Z1131 21),(R u121 Z2982 121),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3663,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,(R Z2167 u108 108)⟩,⟨⟨Z883,Z2791,Z883,Z883⟩,⟨(R u96 Z1223 96),Z3209,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u100 Z1867 100),Z3820,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u48 Z2330 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64) u176 176),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1358 27),Z3384,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u101 Z1987 101),Z4129,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R u1 Z408 1),Z2592,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1041,(R u121 Z2936 121),Z1041,Z1041⟩,⟨(R u96 (R u78 Z1538 78) 96),Z3525,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,(R u121 Z2093 121)⟩,⟨⟨Z505,(R u100 Z2689 100),Z505,Z505⟩,⟨(R u21 Z1142 21),(R u63 (R u57 Z3117 57) 63),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u100 Z1752 100),Z3670,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z898,Z2806,Z898,Z898⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3854,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,(R u48 Z2343 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u57 Z2490 57),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z972,Z2911,Z972,Z972⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z3445,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R u48 Z2025 48),Z4163,(R u48 Z2025 48),(R u48 Z2025 48)⟩⟩,⟨⟨(R u12 Z463 12),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u21 Z1077 21),(R u121 Z2942 121),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u78 Z1545 78),Z3613,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2135⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z2765,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,⟨(R u85 Z1168 85),Z3158,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1765,Z3742,Z1765,Z1765⟩,(R Z2217 u108 108)⟩,⟨⟨(R Z906 u17 17),(R u63 Z2824 63),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1288,Z3317,Z1288,Z1288⟩,⟨(R u37 Z1908 37),(R (R Z3964 u15 15) u79 79),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u78 Z2365 78)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2651029 ok2651029)
