import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2677737 : Store4 := (node (node (node (node (node (lf 548869) (lf 132503030833321) (lf 9076798001593970114710) (lf 3522857)) (node (lf 113810124972175) (lf 139101174472891) (lf 1585320401457348688) (lf 3539297)) (node (lf 8191075032088930599054) (lf 125908377247941) (lf 13429788191944845393964) (lf 125354929586206)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 16846119099) (lf 14228676692))) (node (node (lf 4630814725) (lf 837768498751226002) (lf 53332555817045) (lf 3359031)) (node (lf 10403111059) (lf 4362592287) (lf 1859683) (lf 3309935)) (node (lf 1859747) (lf 127007486173319) (lf 132507192058063) (lf 15302156388)) (node (lf 3288703013) (lf 6510223437) (lf 139104060407996) (lf 16912449603))) (node (node (lf 10134560903) (lf 20804255794) (lf 123709890978005) (lf 3227975)) (node (lf 117110136283269) (lf 175926223028272) (lf 1062977070777794724) (lf 3416479)) (node (lf 125906229469349) (lf 1794253) (lf 1007715) (lf 126455112319016)) (node (lf 1433647) (lf 5704933395) (lf 3416479) (lf 16107880534))) (node (node (lf 92918464454791) (lf 4362575931) (lf 52232909938719) (lf 3391829)) (node (lf 120409073901723) (lf 581699) (lf 132506789388457) (lf 116557896908816)) (node (lf 96218610196615) (lf 14027432133) (lf 1728691) (lf 16107601972)) (node (lf 8781505959783715618958) (lf 990910679573217428) (lf 3522845) (lf 15772467302)))) (node (node (node (lf 1204357) (lf 106114751733905) (lf 15034163412) (lf 3309867)) (node (lf 927837190414786694) (lf 139101174472877) (lf 193520556818512) (lf 3506533)) (node (lf 123705863954577) (lf 1026937276495052932) (lf 139104396091597) (lf 16107421726)) (node (lf 8560118009301034123400) (lf 14966989007) (lf 1711436586065690716) (lf 15033983072))) (node (node (lf 11074084997) (lf 1387141674136125460) (lf 6241869909) (lf 3506487)) (node (lf 1220629) (lf 4228243487) (lf 1603340847750594628) (lf 3391859)) (node (lf 29139809902597) (lf 4765294601) (lf 1076488969238724782) (lf 1966243)) (node (lf 7315234853) (lf 12396644407632502292496) (lf 210014909087806) (lf 125358553464916))) (node (node (lf 11208417415) (lf 12416614568) (lf 139103322218709) (lf 3490121)) (node (lf 118208171532423) (lf 106115557171377) (lf 1612349146651181094) (lf 3359103)) (node (lf 6641602578041397330052) (lf 1925327) (lf 811059) (lf 11275272232)) (node (lf 4228243495) (lf 14698586323) (lf 3547567) (lf 126458870415456))) (node (node (lf 1155085) (lf 8389107771) (lf 6376054815) (lf 3539285)) (node (lf 6241624091) (lf 1630403) (lf 1925227) (lf 15771762704)) (node (lf 783718705347707014) (lf 15906480325) (lf 3080313) (lf 13087801408)) (node (lf 26941055115281) (lf 1761367) (lf 3227941) (lf 1966187)))) (node (node (node (lf 1335431) (lf 8855234388183685070992) (lf 14967087323) (lf 3211569)) (node (lf 44533509398541) (lf 1135011022429913260) (lf 123709890896033) (lf 3457383)) (node (lf 123156108132496) (lf 6912925767) (lf 139104127393965) (lf 12080930868)) (node (lf 1417379) (lf 16040714439) (lf 14020088513050138345532) (lf 15436636262))) (node (node (lf 13221666949) (lf 103916265447589) (lf 6510321749) (lf 3408193)) (node (lf 172037) (lf 106115691405471) (lf 130307766132963) (lf 3424633)) (node (lf 55528357404677) (lf 180324605132808) (lf 132507057856721) (lf 98967321215016)) (node (lf 11879686309) (lf 132506252353741) (lf 3162371) (lf 16107864148))) (node (node (lf 2751537159) (lf 4094124083) (lf 1826911) (lf 3244363)) (node (lf 18790645768) (lf 7121298999747529801888) (lf 9076870068535266394278) (lf 3539327)) (node (lf 3154452519) (lf 1679437) (lf 2023651) (lf 13087703092)) (node (lf 12819243183) (lf 1744981) (lf 3244301) (lf 15033368672))) (node (node (lf 95117487743109) (lf 4362575917) (lf 123710025195679) (lf 3490135)) (node (lf 1279072875734843412) (lf 5704884293) (lf 1007723) (lf 92369580261406)) (node (lf 22542605918217) (lf 15906480269) (lf 2056315) (lf 125357211287616)) (node (lf 106114751783081) (lf 188022327492678) (lf 3227943) (lf 16912449643)))) (node (node (node (lf 873787397950718084) (lf 483379) (lf 14698569883) (lf 3391797)) (node (lf 7674638256168252850312) (lf 4362592303) (lf 1013431976714764448) (lf 3309933)) (node (lf 417827) (lf 56630687883271) (lf 1957999) (lf 1597603)) (node (lf 1925295) (lf 16040714383) (lf 139105000063196) (lf 1966147))) (node (node (lf 4764803079) (lf 828761849185206420) (lf 68725718556749) (lf 3522881)) (node (lf 5704425477) (lf 1581121) (lf 1062977070778040516) (lf 3539321)) (node (lf 88255274414894044026257412) (lf 647235) (lf 8892402629997261095088) (lf 116559507521576)) (node (lf 12684992653) (lf 1008921229322190992) (lf 3252619) (lf 125358687682646))) (node (node (lf 2751602697) (lf 12550824091) (lf 53332690001951) (lf 3359055)) (node (lf 18790645768) (lf 869299194036617376) (lf 9076870067985174806694) (lf 98965710602256)) (node (lf 56627600613383) (lf 6241755205) (lf 2056403) (lf 125356405981236)) (node (lf 11745419407) (lf 1531274456545656852) (lf 3424537) (lf 15772450916))) (node (node (lf 87420906365063) (lf 68723570810925) (lf 122610245099679) (lf 3408225)) (node (lf 1288081174635470862) (lf 6778560517) (lf 1941613) (lf 13087522846)) (node (lf 1333091880732491784) (lf 7449747535) (lf 1007707) (lf 16107700288)) (node (lf 132504104607919) (lf 8191327264458147414166) (lf 3408169) (lf 16912449656))))) (node (node (node (node (lf 155655) (lf 106114751766673) (lf 123709622509781) (lf 3162411)) (node (lf 96217938911367) (lf 139100906021045) (lf 1585320401457348688) (lf 3375461)) (node (lf 8191210140627843104910) (lf 125908377182341) (lf 139104396091621) (lf 126454441230366)) (node (lf 8560118009301034123428) (lf 7449731087) (lf 1135045110511911098) (lf 14362001475))) (node (node (lf 78582687194285503361908741) (lf 1482805) (lf 68725987057755) (lf 3408183)) (node (lf 12013756563) (lf 4228341791) (lf 6913040483) (lf 3342703)) (node (lf 1351717) (lf 127008023044231) (lf 132507192058031) (lf 15436374118)) (node (lf 4094042157) (lf 5436448785) (lf 8255168575) (lf 16913031292))) (node (node (lf 11208302727) (lf 20804157478) (lf 139103322218715) (lf 3408201)) (node (lf 98966046916740) (lf 175926223011888) (lf 1892455) (lf 3441021)) (node (lf 125905424130181) (lf 1925325) (lf 1007699) (lf 11275165736)) (node (lf 3288719399) (lf 6107619411) (lf 3449251) (lf 14362280022))) (node (node (lf 92918464454789) (lf 68723839311931) (lf 6376087583) (lf 3424597)) (node (lf 102265185853586) (lf 680003) (lf 131957033582820) (lf 117657408552976)) (node (lf 127005338443943) (lf 14832771277) (lf 1126035161941164210) (lf 12080578612)) (node (lf 1450033) (lf 972894631594852500) (lf 3359007) (lf 16108011622)))) (node (node (node (lf 1335429) (lf 132504104607913) (lf 1794139) (lf 3326251)) (node (lf 927837191354310790) (lf 139100905971885) (lf 193520556802128) (lf 3539301)) (node (lf 123708011454623) (lf 1630279) (lf 139104396091565) (lf 10604183582)) (node (lf 8560118009301034107016) (lf 16040730831) (lf 1711436586065690684) (lf 15301640259))) (node (node (lf 13221568645) (lf 1387137825643986964) (lf 8389369947) (lf 3522871)) (node (lf 172051) (lf 516143) (lf 1603340847750594596) (lf 3252619)) (node (lf 55528894308389) (lf 5436399625) (lf 132507192107217) (lf 983075)) (node (lf 7315365933) (lf 132506252353743) (lf 210014908956734) (lf 126458065109076))) (node (node (lf 13355901063) (lf 12886417576) (lf 139103322218701) (lf 3539273)) (node (lf 86871553228934) (lf 106115557171361) (lf 1612345298024710182) (lf 3383707)) (node (lf 8412490009117514285188) (lf 1794243) (lf 679987) (lf 138549740404776)) (node (lf 7449468967) (lf 14295916691) (lf 3383707) (lf 15033262176))) (node (node (lf 3020038157) (lf 35738221977645) (lf 6375989279) (lf 3359063)) (node (lf 6241624085) (lf 1728707) (lf 893035) (lf 16107307024)) (node (lf 1035923583015338118) (lf 13758931085) (lf 3080313) (lf 116561118134336)) (node (lf 35737416572945) (lf 52232641470535) (lf 3309861) (lf 1966315)))) (node (node (node (lf 1597575) (lf 1466419) (lf 16846135515) (lf 3309873)) (node (lf 7674566190327676371080) (lf 1564735) (lf 123709622460577) (lf 3506535)) (node (lf 123158188531856) (lf 5839052807) (lf 8855504637150434525356) (lf 12886237248)) (node (lf 1532077) (lf 13893165199) (lf 1711436585126035516) (lf 876611))) (node (node (lf 13221798021) (lf 103915996881045) (lf 68725987057741) (lf 3440961)) (node (lf 434197) (lf 106115691307167) (lf 130307766132933) (lf 3449251)) (node (lf 55528894275589) (lf 180325276237832) (lf 132507057660081) (lf 105564391079976)) (node (lf 15906250925) (lf 123709085556881) (lf 3187075) (lf 14228062292))) (node (node (lf 73735) (lf 12819341499) (lf 53332690034775) (lf 3293515)) (node (lf 2293780) (lf 869299194305118384) (lf 8781695141208057757862) (lf 86871082516496)) (node (lf 56628003282983) (lf 5436448837) (lf 2023635) (lf 116560312827956)) (node (lf 11879702671) (lf 1531274456545771588) (lf 3293455) (lf 138553498501216))) (node (node (lf 112161729912964) (lf 68723839311917) (lf 123710025162959) (lf 3211615)) (node (lf 1279072875734843404) (lf 6778626117) (lf 1941739) (lf 98966650126366)) (node (lf 1333091880732508196) (lf 1695823) (lf 1024123) (lf 126456722931776)) (node (lf 97318524493969) (lf 188022797295686) (lf 3309863) (lf 16913358972)))) (node (node (node (lf 2483101701) (lf 417811) (lf 16846119067) (lf 3424565)) (node (lf 7674638256168252833928) (lf 4362592287) (lf 1013431976714698912) (lf 3342701)) (node (lf 1351843) (lf 98531217821735768159698950) (lf 7449927759) (lf 14228414548)) (node (lf 1532067) (lf 8781650092566125265038) (lf 139105000063164) (lf 1966275))) (node (node (lf 2617368583) (lf 846776247694688404) (lf 6241820749) (lf 3547567)) (node (lf 5704687637) (lf 1441187619047702576) (lf 1062977070778040484) (lf 3187075)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 1085498367919390896) (lf 117659019165736)) (node (lf 15906349229) (lf 1080978823360118928) (lf 3293443) (lf 126458199326806))) (node (node (lf 139273) (lf 16845856923) (lf 6510338127) (lf 3178833)) (node (lf 1269787) (lf 869298094524989600) (lf 132506789404901) (lf 105562780467216)) (node (lf 6912598055) (lf 7315497029) (lf 2056371) (lf 126455917625396)) (node (lf 16040452263) (lf 121510599237781) (lf 3473689) (lf 16107995236))) (node (node (lf 96216999387271) (lf 8389107765) (lf 122609976598687) (lf 3440993)) (node (lf 88521357615255) (lf 55531042086981) (lf 68726792429645) (lf 116558836432926)) (node (lf 101716168319113) (lf 6375989319) (lf 1007675) (lf 12885884992)) (node (lf 132503030849681) (lf 9076798002144061571222) (lf 3424553) (lf 132503030849681))))) (node (node (node (node (lf 9518817198302440767492) (lf 132504104607917) (lf 14564376788) (lf 3195179)) (node (lf 113810124955783) (lf 106115557138605) (lf 193520556818524) (lf 3391845)) (node (lf 8191210140627843072142) (lf 954875284410613892) (lf 132507057823949) (lf 10604077086)) (node (lf 8560081976655523119240) (lf 100949364644900102929432590) (lf 2072701) (lf 14362894422))) (node (node (lf 9463472261) (lf 33538661720085) (lf 6510321755) (lf 3424567)) (node (lf 14161240211) (lf 516155) (lf 15504023779) (lf 3482023)) (node (lf 29140078370853) (lf 963883583311200390) (lf 132507191861423) (lf 1335403)) (node (lf 7315267629) (lf 53331750395921) (lf 7449862207) (lf 117661971955796))) (node (node (lf 13355786375) (lf 20804255782) (lf 139103053766869) (lf 3424585)) (node (lf 116558232961156) (lf 106115691421857) (lf 61029808136231) (lf 3506557)) (node (lf 125906229502117) (lf 1695939) (lf 1007667) (lf 15771959336)) (node (lf 4228259887) (lf 5839151123) (lf 3457285) (lf 138552827412566))) (node (node (lf 79174032212100) (lf 4094124085) (lf 6376054863) (lf 3473749)) (node (lf 119857371898002) (lf 811075) (lf 128108541542568) (lf 123154966773776)) (node (lf 127004935774343) (lf 15906513101) (lf 16577781975) (lf 138550545711156)) (node (lf 35737416622121) (lf 990909030104334484) (lf 3490079) (lf 15436021862)))) (node (node (node (lf 1597573) (lf 132503030800529) (lf 6376104027) (lf 3391789)) (node (lf 1187857) (lf 864795044787683500) (lf 123710025212121) (lf 3359079)) (node (lf 123708011454609) (lf 5839118407) (lf 139104127590605) (lf 138549069316126)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 1711436586065559612) (lf 15302418532))) (node (node (lf 13221601413) (lf 1387141674136010772) (lf 53332555767885) (lf 3350935)) (node (lf 3556941843) (lf 516127) (lf 1603336999258325028) (lf 3375481)) (node (lf 55528088969221) (lf 180325276237892) (lf 132507192107185) (lf 1335416)) (node (lf 7315234829) (lf 123709085573265) (lf 210014103650366) (lf 14227955796))) (node (node (lf 13356032135) (lf 1531963) (lf 139103053717709) (lf 3162443)) (node (lf 117657878806662) (lf 106115557105825) (lf 131407277777095) (lf 3441023)) (node (lf 8412526040113556504708) (lf 1925339) (lf 1666398938913718322) (lf 105565196386356)) (node (lf 7449600047) (lf 14698602707) (lf 3490055) (lf 15772418144))) (node (node (lf 5167521805) (lf 4362575925) (lf 105784551419033653416149022) (lf 3424599)) (node (lf 1279055281267048460) (lf 1859779) (lf 909419) (lf 9664659472)) (node (lf 1384489) (lf 15906611405) (lf 3080313) (lf 117660629778496)) (node (lf 11215841098488869093392) (lf 1540282755446358086) (lf 3326245) (lf 983147)))) (node (node (node (lf 1335443) (lf 434227) (lf 14832853147) (lf 3326257)) (node (lf 7674638247921714299016) (lf 4362592315) (lf 1013431976714764496) (lf 3539303)) (node (lf 303139) (lf 6912794631) (lf 9298240007368015970476) (lf 548899)) (node (lf 1433763) (lf 16040845519) (lf 139105067180253) (lf 1925187))) (node (node (lf 1105927) (lf 846777897163571364) (lf 6510321741) (lf 3473729)) (node (lf 696341) (lf 105565935583406) (lf 128108474179749) (lf 3473785)) (node (lf 88253503491431971867082756) (lf 180325276221448) (lf 1085498367919587536) (lf 11274838056)) (node (lf 12684992677) (lf 132505178579089) (lf 3195139) (lf 138552693194836))) (node (node (lf 2751537157) (lf 12685107355) (lf 6510338139) (lf 3342667)) (node (lf 18790645768) (lf 869299194305118368) (lf 9076843046387410583718) (lf 10939924496)) (node (lf 2751782919) (lf 6241787981) (lf 2023603) (lf 117659824472116)) (node (lf 16040468655) (lf 1531274456545771540) (lf 3375385) (lf 126459138850916))) (node (node (lf 17043571204103) (lf 8389140541) (lf 123710025162911) (lf 3318163)) (node (lf 1302559) (lf 6778691653) (lf 1958123) (lf 105563719991326)) (node (lf 1333088032240467976) (lf 5436465223) (lf 8389615707) (lf 12885778496)) (node (lf 132503030849705) (lf 135804250415255) (lf 3326247) (lf 1966200)))) (node (node (node (lf 4630585349) (lf 12550840499) (lf 9224371956933029675162) (lf 3506485)) (node (lf 10134659219) (lf 532543) (lf 1013431976446263456) (lf 3211631)) (node (lf 1368227) (lf 127008023109831) (lf 7449927727) (lf 14362632278)) (node (lf 1053944579064430754) (lf 1712209) (lf 139104999932092) (lf 983107))) (node (node (lf 4765048839) (lf 846777897163456660) (lf 8389369941) (lf 3178821)) (node (lf 5704687637) (lf 1441187619047702576) (lf 1044961022799544484) (lf 3219847)) (node (lf 125905692598437) (lf 1695949) (lf 1085498367650955440) (lf 123156577386536)) (node (lf 15906218125) (lf 5839167571) (lf 3326211) (lf 14362173526))) (node (node (lf 2751602697) (lf 9224227824150620029082) (lf 6510338079) (lf 3293521)) (node (lf 102815008776339) (lf 1597507) (lf 128108608659625) (lf 9664225296)) (node (lf 6912532487) (lf 7315628109) (lf 1859795) (lf 12080472116)) (node (lf 12819226767) (lf 121510330671253) (lf 3490073) (lf 15301804132))) (node (node (lf 113809185431687) (lf 8389107757) (lf 1843297) (lf 3490145)) (node (lf 88521357615247) (lf 55531042021381) (lf 68726792429613) (lf 117658348077086)) (node (lf 128105521225897) (lf 7449731143) (lf 16980599003) (lf 138551351017536)) (node (lf 106114751766697) (lf 9076770979996205891734) (lf 3457321) (lf 106114751766697))))) (node (node (node (node (lf 1106053) (lf 132503030833297) (lf 15034163414) (lf 3244331)) (node (lf 113811198828687) (lf 139101174472885) (lf 1585320401457348688) (lf 3457381)) (node (lf 106113677910161) (lf 1026932878448541828) (lf 132507057823917) (lf 15771877406)) (node (lf 8560118005452542083208) (lf 14027448519) (lf 68726792364093) (lf 15033172035))) (node (node (lf 10000343173) (lf 1387141674136125476) (lf 68725718605909) (lf 3473719)) (node (lf 7748434236364146507923) (lf 4228341791) (lf 1876069) (lf 3359091)) (node (lf 55528357437477) (lf 1035941177349128326) (lf 131407143362735) (lf 1925283)) (node (lf 4094009381) (lf 6510223377) (lf 210014909087838) (lf 123159530176596))) (node (node (lf 13355835527) (lf 106115288703145) (lf 123709890928845) (lf 3457353)) (node (lf 118208171532435) (lf 106115691389105) (lf 1612349146651181126) (lf 3539325)) (node (lf 125906229436549) (lf 1794255) (lf 811091) (lf 16107503656)) (node (lf 7449485359) (lf 14430150867) (lf 3514795) (lf 125359358771296))) (node (node (lf 92368171745412) (lf 68723570860085) (lf 52232641437727) (lf 3490133)) (node (lf 119859250946194) (lf 1614019) (lf 131957033566376) (lf 126453501706256)) (node (lf 127005338427527) (lf 14832738501) (lf 3080313) (lf 12885450816)) (node (lf 35737416605737) (lf 990910679573102740) (lf 3178789) (lf 138553901154406)))) (node (node (node (lf 1204359) (lf 132504104607889) (lf 8255152219) (lf 3178801)) (node (lf 44531361882121) (lf 1135012671898730668) (lf 123709890961569) (lf 3424615)) (node (lf 105563922088080) (lf 6912860231) (lf 139104127590573) (lf 11275624488)) (node (lf 1433773) (lf 14966972615) (lf 14020088513050138345532) (lf 15435874371))) (node (node (lf 11074183301) (lf 103915996995749) (lf 68725987057749) (lf 3375425)) (node (lf 5704425491) (lf 4228243487) (lf 1603340847750348836) (lf 3408249)) (node (lf 55528894341157) (lf 1477224662940811272) (lf 132507191877809) (lf 16912769148)) (node (lf 90673421238059478307602444) (lf 132505178595473) (lf 1720442135247568958) (lf 15772319828))) (node (node (lf 1122313) (lf 4228358203) (lf 1008927827197329612) (lf 3195211)) (node (lf 18790645768) (lf 106115288670369) (lf 9076870068535266394310) (lf 3506559)) (node (lf 1368103) (lf 1053962173398220994) (lf 2056439) (lf 12080144436)) (node (lf 11879702695) (lf 14430134419) (lf 3178765) (lf 16107962464))) (node (node (lf 9887797121270329483268) (lf 68723839311925) (lf 123710025195735) (lf 3473751)) (node (lf 1279072873453092876) (lf 1613893) (lf 876643) (lf 10940039198)) (node (lf 26940786663461) (lf 14832738445) (lf 3080313) (lf 123158187999296)) (node (lf 11215908654132681342992) (lf 188022797295698) (lf 3211559) (lf 1925240)))) (node (node (node (lf 1597587) (lf 3959857203) (lf 14967070875) (lf 3375413)) (node (lf 7674638256168252850316) (lf 4362592315) (lf 8302034753247350751392) (lf 3178861)) (node (lf 319523) (lf 56630687948871) (lf 9298226494919463764140) (lf 1335363)) (node (lf 1532079) (lf 14966972559) (lf 139104127525053) (lf 1597547))) (node (node (lf 2617319431) (lf 846777897163571348) (lf 8389402717) (lf 3506497)) (node (lf 3556941829) (lf 105015844126878) (lf 130307497435301) (lf 3506553)) (node (lf 88255274378863047984037892) (lf 630851) (lf 1085498367919587504) (lf 13087604776)) (node (lf 15906218149) (lf 132506252353681) (lf 3227907) (lf 123159664394326))) (node (node (lf 73733) (lf 12819325083) (lf 6510338135) (lf 3391821)) (node (lf 2293768) (lf 869299194305052832) (lf 9076870068535266164902) (lf 92368640737296)) (node (lf 6912548903) (lf 7315529805) (lf 2056419) (lf 123157382692916)) (node (lf 12819226791) (lf 1531270608053633044) (lf 3408153) (lf 15301697636))) (node (node (lf 9961593105863934074886) (lf 4094074925) (lf 123710025097375) (lf 3375457)) (node (lf 1288081174635470874) (lf 5704818693) (lf 2056427) (lf 10603749406)) (node (lf 1333091880732508168) (lf 6376005711) (lf 8389615675) (lf 15772155968)) (node (lf 106114751783057) (lf 9076798002144061571270) (lf 3375401) (lf 16913399932)))) (node (node (node (lf 2483200005) (lf 12148170899) (lf 1810525) (lf 3522869)) (node (lf 10403094675) (lf 4362592303) (lf 1013430876934635680) (lf 3244399)) (node (lf 1466531) (lf 118211393151111) (lf 13503516619794991923246) (lf 15033720928)) (node (lf 1417261) (lf 6510223439) (lf 1139548160517701820) (lf 1597560))) (node (node (lf 9666409167489381498887) (lf 170428463464486) (lf 8389369933) (lf 3227973)) (node (lf 117110136283283) (lf 175926223028284) (lf 1062975421309026468) (lf 3391869)) (node (lf 99517145063557) (lf 1679555) (lf 1085497268139327664) (lf 125355600674856)) (node (lf 8707709976289488437388) (lf 6107603027) (lf 3350935) (lf 15772336214))) (node (node (lf 335881) (lf 1548349) (lf 6376087639) (lf 3375445)) (node (lf 120407194820755) (lf 565315) (lf 132506789404841) (lf 13087408144)) (node (lf 88859811084653856798556166) (lf 100344827939109294114897932) (lf 1859763) (lf 15772057652)) (node (lf 16040583343) (lf 990910679573217476) (lf 3522841) (lf 138553766936676))) (node (node (lf 96217938927759) (lf 106115557187765) (lf 53332690051153) (lf 3514795)) (node (lf 105014166282395) (lf 97926681115943859833552900) (lf 13429720636300764741676) (lf 123155906297886)) (node (lf 128105521160329) (lf 5302181903) (lf 16980598971) (lf 14227767363)) (node (lf 97318390276241) (lf 9076798002144061472918) (lf 3506473) (lf 97318390276241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfb23fdc29b057d 0x1acc33d47fd8622 0x200624287ff8bb2 0xab4401c5730b55) (w 0x201e1de83ee900b 0x20262c4854307a5 0x1a12405c5430b55 0x19ac1f9480d8d82)) (q (w 0x35c407c5d50b96 0x204e05d82289023 0x1b2c3354815842a 0x20663658620902f) (w 0x34c120881b8baa 0x207e05d881d842a 0x1afa410c45d1009 0x209633c88238d82))) (q (q (w 0x20a624288278b12 0x12415c4fb0866 0x8fa416c05100aa 0x4dc0c682ab02a2) (w 0x16cc2dc85e70c0e 0x20be00285b10b6e 0x20c62aa855f09a1 0xd3c039807d0129)) (q (w 0x140c018830680fb 0x15f42cc83df07c2 0x27c07148338792 0x20de40b85d4906b) (w 0x16c06b883987de 0x16ac2a282409077 0x171c3668629107b 0x171e33686710b86)))) (q (q (q (w 0x90241fc54b07dd 0x1b2c3644841842a 0xfe42a983fe9087 0xffe05a80ce87f3) (w 0x9b4422c0b30451 0x140c3ac48478a96 0x1662424c7610eca 0x42c386484b8a9e)) (q (w 0x672426c7d30efa 0x131a427c2b10566 0x1b2c35648518946 0x15b2429c56b0d92) (w 0x19ec42ac5c30d62 0x19ac365865e90af 0x1c2c085877a90b3 0x1b04318485b8fa2))) (q (q (w 0x217e35e864e90bb 0x218636486cb0ced 0x1a9c2a648638912 0x1b242d546a78b96) (w 0x219e31788658b96 0x19ba30dc6b30c35 0x185a337c6910d4a 0x151c25648699032)) (q (w 0x21b6360866090d7 0x19fc33e486f8cf2 0x21c642e86188cfb 0x198a439c5730b4d) (w 0x150c2d346638d66 0x122a43bc3ed10eb 0x21e633085c10cf2 0x170443dc6af0ad9))))) (q (q (q (q (w 0xf5c43fc66110fb 0x220e2b985a89103 0x15cc442c29d0b55 0x2226365862e910f) (w 0xb04445c8550c65 0x223e40c862e911b 0x672243c457090d 0x21f430c489183fa)) (q (w 0x224e10a822b10fb 0x222c44ac29d0581 0x226610582da912f 0x16a244dc2150455) (w 0x140c2d0489d8a8a 0x22862ad859a913f 0xcec30486750ca5 0x87c11b48a3831a))) (q (q (w 0xe0c43b48a5817e 0xa1c2ce437f86fe 0x21de12f859c8707 0x3b607780ed083e) (w 0x182e0c685bf0c15 0x229e30c86c10d5d 0x672454c5490959 0x1b0430c48ab8afe)) (q (w 0x1cb43cf8018915b 0x1a1c35286648f3f 0x1b22332c4ad07ae 0x21e41ec46c99112) (w 0x199e33f866690f3 0x222608d811d030d 0x1ac2457c4f90b41 0x1aba458c6330d66)))) (q (q (q (w 0x1b2c34648b390da 0x15e62bc85aa8d1b 0x16aa45ac5030a69 0x15f420e48b78a8a) (w 0x22ee22584949173 0x63245ec54b07ad 0x202c1f746098c12 0x1bbc37c8018917f)) (q (w 0x230644782be8df3 0x8a430dc61b0d85 0x2cc21b827b0b1a 0x1acc36148c38ae6) (w 0x231e30d858c918b 0x1632464c29d057d 0x15cc2c548cb8ae6 0x8fa467c4f9119b))) (q (q (w 0x18bc15f48d1853a 0xa74460823e91a7 0x217642e86be9183 0x1acc31948d5857e) (w 0x1aec30148d78bf6 0x173e037818d0b9e 0xfb246cc5810ac5 0x172c33588db88ae)) (q (w 0x237e2a5822891bb 0x147c19d885f0d39 0x19b2471c29f11c3 0x2396366866d8d66) (w 0x1912473c2a10581 0x23ae33d88e98d66 0x189636686b30c49 0x16da476c5ab047e)))))) (q (q (q (q (q (w 0xa2c0ce48ef8d56 0x17ee35985fa91e3 0x1942478c28311e1 0x23be19d800511de) (w 0x122c412c8250b19 0x23d610a822691e7 0x12aa47bc6bf0b15 0x152411f48f98a82)) (q (w 0x23f610a823e91f7 0x16aa47fc12b0959 0x95c15a490190c2 0x16f2080c1050202) (w 0x151c25442b58b7e 0x198434283d30b7b 0x19fc33845bf8b82 0x1212342c6290ce3))) (q (q (w 0x19ae33585cb0cee 0xf5a481c5730b11 0x15f42b149058a8e 0x242609584ae920f) (w 0xafa46ac8d50b19 0x1212438c22910e2 0x6cc29a4825904a 0x242e29a85170a7a)) (q (w 0x90a42ec85d0b15 0x10dc24246858d0a 0x23da487c677121b 0x19fc32448f78b82) (w 0x177e2e485de9223 0xf62489c05f0665 0xbd41e9491585ea 0x245605a8914922f)))) (q (q (q (w 0x1b0a48cc39d0915 0x16dc00246638cc6 0x152c1ea491b8b72 0x73c16b491d8456) (w 0x200406c491f83ae 0x248617a83309003 0x1632491c39d0a79 0xf3446c492584be)) (q (w 0x249e02f833091b3 0x1622494c4f90a71 0x9d415f492b86b6 0x24be05483d8925b) (w 0x18aa300c5c90c01 0x23ac197462b8b92 0x58c0ce49318916 0x170c33d848a9267))) (q (q (w 0x191619985c38c8a 0x187a33dc0bb1135 0x19a433d85c98b92 0x19ee27c85888c3f) (w 0x632498c3a71261 0x198c1ea46078c0e 0x150425449358b12 0x1946328833a926f)) (q (w 0x163249cc27f0339 0x1afc1e9893b8a86 0x36249ec5c10cc2 0x1b042eb493f809e) (w 0x203432149418c32 0x250e488832c8c87 0x191a4a2c2ad103d 0x251e2ed86478d4a))))) (q (q (q (q (w 0x362110c0a30441 0x15144424947928e 0x17c02d86d69293 0x3643ff848a9297) (w 0x253e28784ba929b 0x90a4a8c4310909 0x172e2ea85cb0c42 0x1886122881b01ad)) (q (w 0x175a4a9c14f0489 0x16c4002495590da 0x10c41ec45b18b66 0x255e15682448b67) (w 0x175c2e0866107a9 0x17f635285fc8cc3 0x20dc1f849598bb6 0xfc24adc3bd01a6))) (q (q (w 0x255406946858d0a 0x232a4afc3d512bb 0x232431885c10d7e 0x16dc41680d69197) (w 0x41c16845b78b72 0x176635985d88b73 0xb04069882d8c66 0x258e14d824492c3)) (q (w 0xc924b2c54b0485 0x2cc06c432585d2 0x25a602b80d892cf 0x1340b4c11d02d1) (w 0x25964b283f092d7 0x35a4b6c3030979 0x17c06b482d905a 0x232a4b8c5d512df)))) (q (q (q (w 0x5d24b9c275086e 0x15142c649758256 0x170430c86bf0452 0x186602f80d88b83) (w 0x163a35fc4570e75 0x20922c7c4f90ae6 0x25de2b9843704f6 0x158a4bcc3c707f5)) (q (w 0x19ca12dc25b04b2 0xb0a339c33b10be 0xa1449c485f83d6 0x21a643482289273) (w 0x25ee160888f0489 0x12ea4bec81b01a5 0x256a4bfc4bd06d2 0xf1c1f14981816a))) (q (q (w 0x261613a82c29307 0x261e11585490955 0x18824c4c6630b19 0x256406c498b853a) (w 0x263e02f8176931b 0x2646188846907e5 0x264e1f88547098d 0xb6416a81f71271)) (q (w 0x156c0d88234932b 0x3420d8c1b30b36 0x26664c88997906e 0xf524cdc0a901a1) (w 0x26262b9843d1312 0xf524cec07f0131 0x2554068499f887a 0x268e35986cc9343))))))) (q (q (q (q (q (q (w 0x269605a89a107ad 0x260a4d3c47307ed 0x11bc1fb49a98806 0x15042c449ab879a) (w 0x2d44c449ad8952 0x201c42c83d49313 0xa1c3f9893890b3 0x8740a58234935f)) (q (w 0x251c19949b18326 0x146c28e88a29367 0x26de2a384ca936b 0x1a224dcc4691009) (w 0x268c34749bb8cfe 0xb6c102884e9347 0x1a9434849bd85aa 0x26fe23a849c8d23))) (q (q (w 0x27061d584730939 0x270e3e284690e19 0xb62343c6a50d0d 0x24e442789c5839e) (w 0x80c42749c7850a 0x7824e4c2d505b6 0x271c42781f700fe 0x271e4e482851272)) (q (w 0x1ac24e5c55b046d 0x159c2c686b1918a 0x1ab24e6c573118b 0x159c1f989cf902e) (w 0x10f44e649d18622 0x159c4e783ee93a7 0x2396472880693ab 0x25e24ebc8531005)))) (q (q (q (w 0xa411e49798806 0x22cc1ea49d9804e 0x140c2cd48b38ace 0x277618887c093b7) (w 0x26e623488e51371 0x4124efc04509a9 0x1adc2b349e18106 0x1926324867f13c7)) (q (w 0x273c2b349e58666 0x198e3318588939f 0x8e24f3c55f0469 0xd9424f49e98abe) (w 0x27b61b8807293d7 0xcd215ac2b50009 0x1ac42b349ef80ba 0x1e603c80988d63))) (q (q (w 0x14ea4f8c1470471 0x128c26449f389f2 0x27de356856693eb 0x132a31cc63b0c71) (w 0x27ee18889f98946 0x12b24e9c25f13a5 0x3442a385dd1376 0x213c16c49a5934a)) (q (w 0x1acc34749bb8216 0x1ace22483e08d1f 0x27f614482810339 0xa460c781970521) (w 0x21624ffc4a5099d 0xa844464859877a 0xa1410282da9403 0x28162ab84be9407))))) (q (q (q (q (w 0x11a44014a078b32 0x160e27b85829413 0xc9a294c4f50a51 0xb9c182432785d2) (w 0xc1e1738306860b 0x5aa184c2e70611 0x13cc289416b823a 0x145627985148a27)) (q (w 0x52a28bc4f30a2d 0x46c0a4414b8236 0x53608d814c8293 0x1402110c2590441) (w 0x13ac27f450189d6 0x57e08b815e89ff 0xc6a17fc2df05fd 0x45409a431b85c2))) (q (q (w 0x147e276851e826b 0x4e209bc115026d 0xa2c0d84139822a 0x26c60cd89b08363) (w 0x20ca4e4c1071391 0x11941bf48338696 0x26d627689b486ff 0x1f24e3c107138d)) (q (w 0x2d44d2407d8026 0x45608a882e934b 0x122ddc5bb0009 0x171401140058b6a) (w 0xfe2e6803e8047 0x6322dac6030319 0x18340d7418d8c0a 0x1716326833a835f)))) (q (q (q (w 0xcea2e6c64f0675 0x195419d46038ca6 0xd7e32b835e8677 0x15321c2c6590709) (w 0x1b2c2f1454d8d52 0xe1636583848bc7 0xd7a0d7c6c1035d 0x1b042a6435f8d82)) (q (w 0x8e35280228a9b 0x17922eec67f0bb9 0x19fc01f45e58cfe 0x178631d85e0807f) (w 0x17122dac6bb0b69 0x1af400245c58d76 0x63635e818c800b 0x17a22e6c6bd0b99))) (q (q (w 0x1aac2f845e98d56 0x1816355863e8be3 0x174a306c6ab0c81 0x19d432e45d38cea) (w 0x16ee33a85ba8c77 0x17b2301c6750c05 0x18b42fa45ed8c5a 0x185631686148beb)) (q (w 0x621a2c3450031 0xb9c00c42eb85d6 0x18b63cb801885cf 0x6216ec2dd0031) (w 0xbb400c42e985d2 0xcfe19f801885db 0x621a5c34b0031 0x1e3400c463f8e6e)))))) (q (q (q (q (q (w 0x19363c080188c83 0x62327c7690031 0x1e6c00c46538f46 0x195e3c280188cab) (w 0x6232cc7910031 0x1d4400c465d8f12 0x6636f80188ceb 0xd3a00bc017069d)) (q (w 0x341a7467f8e32 0x4e009834e801b 0x8821a7c7270cfd 0x1c943164221823e) (w 0xb7638b82dc8c5b 0x18fa176c12105d9 0x1c84320463f8e1e 0x193638d864c8c83))) (q (q (w 0x194a327c7130c9d 0x1ca432a46538e5e 0x195e38e86568cab 0x197232cc7230cb1) (w 0x1c4433a465d8e3e 0x6636a80188ceb 0x1f233fc3411065 0x4ac4c3407d800e)) (q (w 0x1aa644582c28d4b 0x1aae09588a9044d 0x1e7a35dc8ad101a 0x1fbc0068013002e) (w 0x1b4431582408d7b 0x144c0dd859c8d83 0x1b5615688408d97 0x1b7e2b488a70451)))) (q (q (q (w 0x22c415f4719842a 0x1c9e15087258ad6 0x13ac0d2835b1145 0x1d6a39bc4ab095a) (w 0xc4c48d47518622 0x1da61f783f3078a 0xbcc03683a306bd 0x180a036c4fb087e)) (q (w 0x16621d1c46708c2 0xeac24a44678d96 0x1e0613a87268d97 0xf923c2c41f0909) (w 0x14642d4478985de 0x1e4612f82c28f1b 0x8743cbc02f0469 0xefc477479b9362))) (q (q (w 0x2d443c47a38782 0x251c19a482f8862 0x3644aa83d89067 0x10c4454c0b5114f) (w 0x170e2e183349163 0x151c11e81230959 0x23be1ec83d30152 0x23ba4a3c1b70a25)) (q (w 0x251a477c86d101a 0x166c2ce823506da 0x8a24a3c54f0aaa 0x22f6456886d117a) (w 0x16842ce81b31155 0xbc0db814a9157 0x16742ad8235046e 0x1e6c11b41b78b42))))) (q (q (q (q (w 0x7dc0ce479b843a 0xa4c16842038406 0x15e622a857892ab 0x3624c3c55907f9) (w 0x55c4fa49b18162 0x283601880c49417 0x20f2227c36d089d 0x31c0534a0f855a)) (q (w 0x35a508c3cf014f 0x2d41eb4a138bbe 0x15402882b4942b 0x28664308484942f) (w 0x182c50dc2190481 0x5e40bb812702a2 0x287e10d8240943b 0x285e50f8a171439))) (q (q (w 0xf4a50ec5fd0d69 0x11542424a218842 0xf52512c4211447 0x19dc43688431016) (w 0x902513c4850cf2 0x20641ea8a298a96 0x34c2eb85d510da 0x28b62bf859c9457)) (q (w 0x1ca511c4251445 0x2ac0694a2f86d6 0x28ce0ab84ca9463 0x28d605f80c105b9) (w 0x5e251bca170675 0x180450b4a3980be 0x3041f04a3b8c56 0x11ec23c86bc947b)))) (q (q (q (w 0x290605585ba947f 0x3400980170c9d 0x29162a2823e9487 0x291e02f82f50669) (w 0x1752524c05101ad 0x20f2525c5ab1086 0x1a0433b862b1086 0x293605483e0907b)) (q (w 0x9a42bbc5770b19 0x29464118902949f 0x294e06380c90f3d 0x29560e281c70b51) (w 0x295e17182df07a5 0x8f252cc5710f19 0x1a5c2804a5b8496 0x6941ab8a5d8b8a))) (q (q (w 0x13ac52e4a5f89d6 0x70c5228a5494bb 0x16d43074a61838a 0x14ea532c1ef14c7) (w 0x196a52cc59b14b2 0xa9411f465b8b8a 0x177c4b74a678432 0x249a534c56f0d72)) (q (w 0x132a535c2e105be 0x70c1224a6d8a92 0x68c2c94a6f838a 0x13ec17d85be8b27) (w 0x15de131857694e3 0x26b627d83531359 0x27d2539c12314b5 0x1ad253ac1c70386)))))))) (q (q (q (q (q (q (q (w 0xe0426346878d0e 0x177c35c4a7786f6 0x29ee2b680d714f3 0x194253ec4a30951) (w 0x2ac48d4a7f873e 0x156c2ce4a818ca2 0x2a161438a838476 0x2a1e27884ed0b4d)) (q (w 0xa5c544c57b0b55 0x2a361ae84a89517 0xf92547ca790add 0xde42d34a91878e) (w 0x162a549c45b0912 0xafa54ac4fd0346 0x24dc2c54a97852e 0x2a6601982e6926f))) (q (q (w 0x2a5254dc3a70669 0x52a47cc4fd11f2 0x11742424a958a16 0x15bc35b867d153b) (w 0x164e0d28592953f 0xb02550c1271471 0x17740694aa3853e 0x2a9e0608652954b)) (q (w 0x2a4554ca8f01a5 0x15bc50e81789557 0x3644ac8178943b 0x2ab648886b692b3) (w 0x26ba557c56f066a 0x1e24d7c2870e5e 0x2a45394079820e 0x2a62539c0d902f2)))) (q (q (q (w 0x18045394a998236 0x290a539c16d0bbe 0x48c2574a438eee 0x2ace12f89cc9563) (w 0x2ad61a983570b7d 0x12a234fc69f0a3d 0x16a255bc4eb09de 0x1a4435a4ab98af6)) (q (w 0x25a55dc56d0d6b 0xe6a55ec081075e 0x2041d78521063a 0xd5c4044abf88f6) (w 0x1a6427f480986a6 0x2b0e0d58ac18c06 0x2a5a351c6a30a3d 0x79c3044a9784c6))) (q (q (w 0x4c32b4ac583ca 0x2b1e3df8017001a 0x2b2624488eb0669 0x235e16088d702ed) (w 0x29ca565c639057d 0x18223c8c6390f22 0xb0c14b829f04e2 0x219c15f4a738582)) (q (w 0xa5c2bd826110cf 0x266c5484acd9146 0x2b2434082ef0bbe 0x20b45394a918912) (w 0x228a416c05f0c06 0xefc1e94a739516 0x176431982be959f 0x228c06b826115a3))))) (q (q (q (q (w 0x7940f3843515a7 0x1dec3ce87ed0e56 0xd644164ad580be 0x2b543c8864b066a) (w 0x1e743f6872b08fe 0x116c3bd829d00be 0x287c2db464b88aa 0xbcc31585df0ca2)) (q (w 0x17c24585c30d02 0x7940f38ad28b6f 0x1e743f6805f0e56 0x20642fd8a16905b) (w 0x20b4160862f0c66 0x192c2db83a10676 0x1fb4395845b08aa 0x1dec14e87dd0f3a))) (q (q (w 0x2a4417a87b28c97 0x794566482d9592 0x1fb4395842503ce 0x17ec51b4a918f3a) (w 0x18bc31985791032 0x2a443c882c10da2 0x107c4168355073e 0x1f743ce87ed0e56)) (q (w 0x192c3bd829d00be 0x2b1405885ba905b 0x292406c88850af6 0x177c3c88843143e) (w 0x121434086770c56 0x17c14e864b105a 0x1f0c3ce87ed0e56 0xffa325ca690ef6)))) (q (q (q (w 0x2d451343ff8bbe 0x210c4a482408f23 0xb04317882d9032 0x12ac2a085909293) (w 0x20340d281a10346 0xcec30585919046 0xbcc33c82a50556 0x17c2e1848b0b6e)) (q (w 0x28de17c8330944f 0x164440c8a6f03dd 0x185406b85d70baa 0x289c1d383a10676) (w 0x284c340459180be 0x284e02f848b0c2b 0x13f415282ab0c15 0x20642fe8589142e))) (q (q (w 0x175c2ea85db1046 0xe8419d80d70ae6 0x115421b85911426 0x1e743f6872b08b6) (w 0x17c3ee864b0572 0x1854242459194d2 0x164602f8591086e 0x7a412182191145)) (q (w 0x176c40c85fd02ee 0x1bb421a80d70baa 0xb5c0f08107029e 0x7040fc80870a4a) (w 0x15f4427819d0d7a 0x1674284850b0afe 0x1cac396841f0b42 0x17c3ce87ef0fda)))))) (q (q (q (q (q (w 0x1834524831a942f 0x19442ef868d1416 0xbcc34086770b4a 0x19142e1848b0b6e) (w 0x1cac22a845b00be 0x1c2c50b879d0fda 0xa1c22d845508ba 0x1fd432585910ff2)) (q (w 0x102218dca690fba 0x133435e83f7089a 0x15642be84e50a42 0x168429f853b0a9e) (w 0xb5c427850b0b36 0xe741d386ed020e 0x5b423e81e30636 0xa1c3e187ef0e5a))) (q (q (w 0x1fd432585910ff2 0x29a422e870b08a2 0x142c3688a588637 0xb5c149884f1476) (w 0x1bb419d820f020e 0x284c1ce83a70742 0x11743858a170636 0x1cac396845b08aa)) (q (w 0x1f743ce87ef0fda 0x192c2c887f9050e 0x285a18dca690fea 0x142435e8373084a) (w 0x107c2ce85a10afa 0xab452580d68b6f 0x16742b885b70e16 0x5d22dbc05f083e)))) (q (q (q (w 0x185424145c382ae 0x1a8428f460d80be 0x151403b85af0ba6 0x90401d815702a2) (w 0x206442180f912ae 0xab406b85d50bc6 0x1ecc17a88b08077 0x139429086bd089a)) (q (w 0x168429f853b0afa 0xb5c427850b0b36 0x83c01d870b020e 0xe741d3839f0dda) (w 0xa1c18d85b70c1a 0x5b402f85910ff2 0x1fd43ee87ef0e5a 0x282a01dc64b14d2))) (q (q (w 0xb5a03bc2450b4a 0x1fe207cc20f020e 0x206c4ab431b886e 0x1894410459181ae) (w 0xf8c1b383068b5f 0x2405f85b787c2 0x178e2bf859a8ba7 0x166a306ca191005)) (q (w 0x18560ce88f10a16 0xfec1fb804b0195 0x192e00683068c8b 0x206e1f083e306ce) (w 0x22c621b827511a9 0x180a42ec85d057d 0x22c246ac45b08aa 0x115432848b18ae6))))) (q (q (q (q (w 0x10c43c84a1388b6 0x285e1df8a208f23 0x286623c847b1485 0x24e2510c0b51455) (w 0x27244e3899503be 0x10bc2424995820e 0xe961d2848a938f 0x81610281f90339)) (q (w 0x289e08f811b0469 0x28ee06c87ff0911 0x23be477825f1279 0x29663f589950dd5) (w 0x1fac00b80130ca9 0x2b2640c82409523 0x2fc1744acd8c5e 0xa6c22e882c95a7))) (q (q (w 0x20b614e882c95ab 0xf524a4c29d1291 0x1e5c11b4ad790de 0x2b661e782ea8f2f) (w 0x218624288610b4d 0x2b6e0fd807f012d 0x8ea4c5c1571315 0x2a5411a4add87ba)) (q (w 0x153c2aa859b0f2e 0x2a6e02d8a9a8f2f 0xb0256fc0b5133d 0x13ec2544a7594ea) (w 0x295c3bf4ae185e6 0xa6e14d824095c7 0x1222572c369060d 0x298c0f64a7794ee)))) (q (q (q (w 0x16ec0ae824294c7 0xdd42634ae78c12 0x29de53b8ae986f2 0x2bae17082df0659) (w 0x2bb604c8025012d 0x295a577c1a90269 0x2e41ec4af190fe 0x215c2424af385fa)) (q (w 0x13341c8832695eb 0x2be633e86b695ef 0x1ca57dc3a70911 0x9604b8099004a) (w 0x166242cc46910b1 0x23bc43d4afd8a06 0x954073487b85ea 0x277e02189de91df))) (q (q (w 0xfba57fc5050a7d 0xfba580c677102e 0x2c042424b038a86 0x2c1627c84a89603) (w 0x251a583c43715e9 0x12d40a547978f2e 0x150c580414b8066 0x26dc3fe4b09904a)) (q (w 0x141c0a284ba8ffb 0x2c2e25284ba936f 0x18fa1fec3c707f9 0x1212586c0c1017e) (w 0x1da432849019202 0xdfe1bf8384961f 0xb421c2c66f0995 0x264a337c1070406))))))) (q (q (q (q (q (q (w 0x16824c9c8170d1a 0x268c2d44b118892 0x2c4e25184aa9347 0xb0a58ac3c31601) (w 0x16a22c9c2730b26 0x2c662b98b1790a6 0xb8c17089cf07e1 0x2c7634385669637)) (q (w 0xb8c21e887f07a5 0x2ec4404b1f85be 0x2262590c2df05c6 0x21b450a4899848e) (w 0xb8c50ac56b0d5e 0x15cc3d04b2385be 0x2c9e40c86ac964b 0x2cae1208b298ad6))) (q (q (w 0x8a2596c4a50ac5 0xa741204b2f842a 0x8a4552861c9663 0x9b459ac0b31667) (w 0x15cc2a64b37842a 0x2cee4ae83d69673 0x2cf61ef803107c1 0x1a4631386910995)) (q (w 0x2cfe13a843d1195 0x34a5a0c42f14ad 0xe741974b438166 0xb7c1708330865f) (w 0x16ce05a85b2968b 0x2d1e22b829d0b8d 0x295a4a8c45712a1 0x23743564a57887a)))) (q (q (q (w 0x2c843a748dd8ad6 0x21fc5a04b498efe 0x15ac59c86ae90ff 0x2d0617282e31673) (w 0x27da5a5c4371399 0x2c6c3c14b4d8d4e 0xf845a8c403169f 0x1064591877f146a)) (q (w 0x177c5a14b53882a 0x1d3c5aac56b0d72 0x1e825a9c79d16a6 0x97c4224b419682) (w 0x15cc5abc7a10b3a 0x1abc2e4854d16b3 0xb8c10a856b0d72 0x1e7420a841b05ca))) (q (q (w 0x10dc492823a96b7 0x1bda492c0df1532 0x1a9c10989251042 0x15cc42182e505c6) (w 0x1ab451a882307ca 0x21fc2b5877f0d5e 0x16ca20cc4150832 0x24962b586af10da)) (q (w 0x1d3c20c83830f41 0x1e1c20a841b16b6 0x232220cc79d16a6 0x23225adc63904da) (w 0x1e2a5aec59f04be 0x13e42818b5f8952 0x2d725b0c2e505be 0x20345b04b639116))))) (q (q (q (q (w 0x2d7a5b2c56b0d5e 0x1abc27c8503101a 0xb7c3cc856b16c6 0x1e8420a841b05ca) (w 0x1ae431c88c896bf 0x1a1c2544b638ad6 0x2da612f8b6296cf 0x105420d8b6b8b3a)) (q (w 0x2d9e5b3856896db 0x2baa5b7c2e505be 0xedc24d4b71873a 0x1d9c5af879c96e7) (w 0x2442e74b5f8832 0x164c15f82c30532 0x9d424580f30aee 0x1784411867d086e))) (q (q (w 0x1ae435786b70c72 0x2d7c5a987870ad6 0x1c543ce84190ece 0x36c19b80010f26) (w 0x3ce04381048123 0x39a20cc4ad0f15 0x23722e7c21d043e 0x125a46ec2e305c2)) (q (w 0x1e2a5a9caeb073a 0x2ab41984b5f96de 0x3416e4b6f8ad6 0x2dde1d58b75802e) (w 0x2732578c41f15e1 0x1dfc22487a104ea 0x1a9a578c41f15e2 0x1a1c2564b798ae6)))) (q (q (q (w 0x2dee3c586878ada 0x2df617282df11fd 0x2dfe17282e11465 0x8f25bbc3b116ed) (w 0x2d125c0c141048e 0x2e0e02f8b458c92 0x8ea5c2c4b707c9 0x173e14380910b9e)) (q (w 0x1a1e17282df0d0d 0x3ca5c3c78b0246 0x2e0c39a40f388ee 0x173c5c38b811713) (w 0x96c2c145cf850e 0x1e3c25285650ac6 0x15b4356868d16fe 0x2d3c2c1c7350122))) (q (q (w 0x50416e80a50146 0x1e1a052c5cf028e 0x1a1c3c54b4b9696 0x48c0528b7a8d0f) (w 0x29aa052c2e505be 0x91c5c44b7b9222 0x53c4fc878e9703 0x91c0c5818109be)) (q (w 0x1e6439a804f0416 0x1a344888a6b0662 0xb842b686ad0d6e 0x8ea4fcc78b05be) (w 0x2e1e2b083cf11de 0x23bc11d82131671 0x2943d082e505c6 0x160a59cc0910b9e)))))) (q (q (q (q (q (w 0x2ce40518239048e 0x173c05289f9170e 0x1dfa052cb4f0122 0x2940548a351102) (w 0x144a052c2df05c6 0x16742cd844d16ca 0x3ba2c1cb210efe 0x7f40df841f00d2)) (q (w 0x226c09185830b3e 0x1c6412f827b0f42 0x1ae42f085c90166 0xb8c10a854d0ae2) (w 0x12a427c8b7d0e6a 0xb942b486af101a 0x1d3c06d878b05be 0x140c3cc40ef814a))) (q (q (w 0x15c45a641bf8b32 0x4da2c1c2e505c6 0x23f42e881710bd2 0x9dc04785a300de) (w 0x8a407684850916 0x17842a6867d01b2 0x1adc31585df0b92 0x15ac44986b90d5e)) (q (w 0x6fc20f84490f0e 0xcdc172800105c6 0x160c05984a701b6 0x2d0410a8b210efe) (w 0x2943a7821501de 0x23e05986de80df 0x1d9c052c27516c5 0x1a1a076c7a100de)))) (q (q (q (w 0x8ec12581230282 0x28543bf40ef846e 0x4de16f82e30806 0x1d9c15f825f01dd) (w 0x15ac35c8639053a 0x27c03780ef8ece 0x2d6c35c409f8146 0x1d3c0b8c56b0147)) (q (w 0x1bc3b3809f037f 0x15365a88b3c813f 0x11242a683c7169d 0x4fc125454d85ba) (w 0x1dfa2c1c2370476 0x27c076854d1646 0x153616f892481db 0x6fc2c1ca350b05))) (q (q (w 0x244073825904aa 0x1e1c2a6877f0ece 0x1bc04f82dd01da 0x236c22b85c680df) (w 0x2b22048c2e305c2 0x23bc2ce409f842a 0xb8402d893081db 0xeb424e41bf85be)) (q (w 0x15362e4868a84b3 0x16ca2d1c83d0909 0x1e1c3bf848510de 0xb7c20f844b089a) (w 0xf841b383e28b9f 0x1a1e56682be8ba3 0x20f63c78519098d 0x1e72437c79516ed))))) (q (q (q (q (w 0x12c1fd406f80de 0x11d4072488187ee 0x32418f83f89137 0x3c22580e50026) (w 0x10660a08418924b 0x6122f2c5e50c51 0x1002498c04f041a 0x140c25d49f98192)) (q (w 0x1c00780c2942b 0x140c28483069593 0x2c8602d80d6959b 0x1e3a048c29d0121) (w 0x151459544cb8996 0x213c4f0819c9657 0x39a4f0c7950e2e 0x2d3220dc57f0836))) (q (q (w 0x2ce617282e3042a 0x2baa46ec8dd0f05 0x23ae1d38afb11d6 0x38c12a825705a5) (w 0x23ac36e8b41932a 0x1cd43cc82470416 0x3c3ca87171706 0x19f43c28b5891d7)) (q (w 0x15c435c86b70b92 0x1d3c10a8b390ad6 0x23bc2cd478591d6 0x1e645ab8b61082a) (w 0x172440685730f42 0x15ac2b886b90d5e 0x23ae00782151672 0x41c477c1bf0db9)))) (q (q (q (w 0x4c12b8085020a 0x107c20a844d01ce 0x3c3ca841b0706 0x114422e86f70192) (w 0x91c1058b40969b 0x6fc39a87990dba 0x10dc3ca87171706 0x23ac3a78b4d0f42)) (q (w 0x115c3c148eb801e 0x113a3c2c78511d6 0x97c2ce859b082a 0x2d433485e101e2) (w 0xb7c20d85b30862 0x1e8423e800f01b6 0x36e3c2877f10fe 0x1bc06d89730ecd))) (q (q (w 0x106a078c7a10f3a 0x173c2ce444f801e 0x39c23d82550026 0x1e54228841701ca) (w 0xebc03e45cf801e 0x1cd43cc8061041a 0x21408281131706 0x4c064819304ae)) (q (w 0x10541b680e501ce 0x3c3ca859d0b36 0x113c2e78b6908fa 0x1e7406d876701e2) (w 0x36e3ce88dd00de 0x226a078cb1b0f39 0x9542ce4113882e 0x3b620d80ec889f))))))))) (q (q (q (q (q (q (q (q (w 0x3844f082890b39 0x38a2e7c0c90216 0x106c07685cf089e 0x412076c00f0226) (w 0x4c0648257010a 0x123c22580e501ce 0x3b4042c415124a 0x3b600787950226)) (q (w 0x21600781130109 0x13e4009850d16bd 0x4dc1fc859f063e 0x39407380c904aa) (w 0x21400781130836 0x3b43b38b6d0f2a 0x153c2ac8880810b 0x3c4042878281db))) (q (q (w 0x1bc3ce80db0f0e 0x3dc2f28240810b 0x3de4f585a081e3 0x15ac35c86391259) (w 0x1e7405287a084af 0x111c009441b810a 0x173e15689d6889f 0xc7c3bf8415089d)) (q (w 0x24441fc8a5716a6 0x1adc064811310da 0x2c6c2b587830d5e 0x44e085800f0f2a) (w 0x125c227c64916e1 0x29ea20ac415082e 0x43436e841780b6 0x44c07284150bc3)))) (q (q (q (w 0x1e8420d8767001e 0x1bc06d8787010a 0x4dc202406f8f3a 0x1e74042cb510f3a) (w 0x1be06d878700de 0xf8206dc20b0a7d 0x1ae41e385df1336 0x16c58d856b0f06)) (q (w 0x192072c1090dba 0x91c0c581830086 0x1e043b3820b021a 0x1dfc4b680e50dee) (w 0x12ec28187a1163e 0x2145c187350282 0x44e009886e81cb 0x214072844f093d))) (q (q (w 0x4de55583e081cb 0x3942ae8b230efe 0x2dec34940e5810a 0x13843c7873516fe) (w 0x2dfa072c0e509b6 0x1e3c39a84159576 0x18ec02d83a88837 0x11f419b83390bd6)) (q (w 0xcdc5358134866f 0x12a457583310352 0x1adc4068911095a 0x3943c585670d5e) (w 0xb9416f800105c2 0x78c50040018446 0xcde578800081cb 0xcde19b85e10ecd))))) (q (q (q (q (w 0x106a19cc01316e9 0x178a20dc4db09c2 0x1e54089444f8a06 0xce2089c3630756) (w 0x11441f687831382 0x11042238113093a 0x1ab4436881715c6 0xb8419b85690d5e)) (q (w 0x107c04282e30f2a 0x1e5419c40018002 0x44e25284bc810b 0x1e6219bc46f1171) (w 0xce65a480018002 0x17242b8821516b1 0x1d3c2b58b390d72 0x112459245e18002))) (q (q (w 0x1d3c19c8b390bc2 0x15642cc40018002 0xd841b283df0673 0x178e10a8b308bc3) (w 0x26222f2c1bb0a29 0x43ce463b84ea 0x192643185ac8003 0x14ea334cb230f39)) (q (w 0x13e439a85190416 0xb842548415098e 0x10563ce82e505be 0x14fa349cabf11dd) (w 0x106c281844f040a 0x1a4c3c784150f16 0x12141ce845d0dee 0x113422280850916)))) (q (q (q (w 0x1e0c3ca8717083e 0x1a34357880d1636 0x15ac35b867d0d5a 0x43c386690efe) (w 0x2c143c540858f3a 0x2034042889f0b42 0xb9416f856b0d5e 0xe2c29b40858f3a)) (q (w 0x85404744158a7e 0x97c143874f0d27 0x1d9c3ce87a1010a 0x1e740008b4a810b) (w 0x97c5c082368e2f 0x1a9c10987670e2e 0x15ac35682e505c6 0x2142b98b390e9e))) (q (q (w 0x2a406940858f3a 0x1ae42ef80850e2f 0x160a042c79d0ad6 0x1dfc15c821316d2) (w 0x160e3ce80850cd2 0x1e0617282e316f1 0x21451a82b901dd 0x3be3ce86690efe)) (q (w 0x298a3c2c56b0f39 0x98453087930e2a 0xa7415f82c10346 0x2d7420f81bf010a) (w 0x1e1c0428b8316c2 0x6fe2ad879d0002 0x20340df87810f41 0x1e1435c86af0c72)))))) (q (q (q (q (q (w 0x210c40c858301de 0x1e72077c79d13ee 0x29c37b8ad513ee 0x28d407782dd043e) (w 0x43c3808500de 0x1be334877f078e 0x48c17282df0831 0x1abc406879d1712)) (q (w 0x14ec26f883c814f 0xe7436e820d0a7e 0x12a45758a9b09f2 0xb9416f82e10f16) (w 0x1abc40680010f0e 0x132a077c6b71222 0x8340c2814f02ca 0x2d1454d804f0dba))) (q (q (w 0xb7c17080ef0836 0x43c3879d05ca 0x1adc488868d00de 0x15ac3ce8b89014e) (w 0x1be3ce89f70f3a 0x21403780910f05 0x212000c0010f0e 0x1e74000874f02e2)) (q (w 0x149429b40018f32 0x2160b684e480df 0xfea048c32707ed 0x11241ef40a7879a) (w 0x5c641f824281df 0x4c00680170c99 0xc8c56c41bf8f5e 0xb962b283f907f6)))) (q (q (q (w 0x10660a0821d0469 0xcea20dc1f11121 0x228a265c35d081a 0x5222c1c2a50556) (w 0x12e40da86698066 0x110c1e683368dbb 0x206441f8240866f 0x3454846f7902e)) (q (w 0x9c0c047158fd6 0x9e42c64781805e 0xfbc429880a8f0b 0x11a4150878f939e) (w 0x205c33b89508f27 0x34a41ec457100e 0x2d4554486395a2 0x15a435a84c890df))) (q (q (w 0x1abc43689148d6b 0x36243fc43d0ace 0x1c9a448c56b14f2 0x13e4255489b84be) (w 0x21d643a83ee9173 0x90a46ec5610471 0x45c475c56d164e 0x144c2cd41178232)) (q (w 0xd6c19641198896 0x189631285a886b7 0x169a477c3690609 0x122a492c57308ae) (w 0x210c4024989886e 0x45e08b872a939f 0x1062395c857138d 0x22ba20cc24704fe))))) (q (q (q (q (w 0x15641f2485784be 0x21f643e8226915f 0x127a4f0c1f31339 0x150c46d49eb8712) (w 0xc1251aca9306ea 0xec429f4a578066 0x112c07b4a638a12 0x29ae1db849c81ef)) (q (w 0x29e61e384030d65 0x132a2f0c3630bc1 0x111433f44cb89d6 0x29c621c8a708cff) (w 0x23e252cc72914b1 0x154426b48f98342 0xf2c2e944d389a6 0x174e1aa8ab489af))) (q (q (w 0x20224d6c3551359 0x10b419d48098872 0x128c47f44218842 0x45c0588a4091ff) (w 0x2a0c2ac8b849483 0x8aa548c59d0b42 0xda42d04ab58266 0xcca56ac30715a3)) (q (w 0x205c0b84ad9873a 0x146449141719032 0x295e1b38a569247 0x2b8e18883c507e1) (w 0x1536115854d0959 0x201a575c4050931 0x132241bc0d3106e 0x71c0e288fb91f6)))) (q (q (q (w 0xcc25a830695e3 0x2c6e18884c6896b 0xa2c2d04b1f8946 0x151c4594b238a16) (w 0x159c57c848a9167 0x2c9618883f095f3 0x90a569c0c115a5 0x24ac1e94b398436)) (q (w 0x2d06411886d0872 0x1ab209cc1a10271 0x2be25a2c56902e2 0x22fa5a4c437074e) (w 0x210c5a5c469055a 0x2d362b386ad102e 0x14025a7c4690b9d 0x151c25684a90352))) (q (q (w 0x3400b801896a3 0x12625a9c6e90026 0x100c07749eb93d6 0x12402683f896af) (w 0x10402283f88093 0x2d6e234887496b3 0x16a2230c46107dd 0x11944514b5d9656)) (q (w 0x1ada5afc11708be 0x16625b0c56b1286 0xf925b2c4670a1e 0xd54242455d8aba) (w 0x16fc3574b6d8912 0x26d608b89b496e3 0x16c239bc1170e6d 0x45c00245b1822e))))))) (q (q (q (q (q (q (w 0x1e8e08b87a2800b 0x246a15ac1170569 0x45c2dd491b822e 0x182608b86088b77) (w 0x181a305c1170c15 0x45c2da4607822e 0x63608b818c8b6b 0x29ca3b4c1170ed1)) (q (w 0x45c4514a73822e 0x2b1608b8ac49147 0x2a02532c11714c9 0x45c5734a81822e) (w 0x2c3e08b8b0e95cf 0x1f8a08bc1170b05 0x17cc0af45838a36 0x16ec30445f38b76))) (q (q (w 0x2b2e56586d096eb 0x20da5bbc4570b59 0x4c32e4b79816a 0x2dee3e68017001a) (w 0x2b125bec2b50675 0x2b1615f82c3052a 0x2dfe1cf830d0659 0x1a3412185490991)) (q (w 0x2e0635c86ad0c56 0x1474155862511f9 0xd9c568462582b6 0x2b46095822a91fb) (w 0xa60c480290305 0xfe2499c11d1265 0xb5a5c3c2e5064e 0xfb20d9c1bb0366)))) (q (q (q (w 0x21f21f6c465061a 0x223c3fd487d825e 0x204e1368812911f 0xf925c4c2f116f9) (w 0x11a41f74b8b8182 0x1724436891c971b 0x166a48ec6b90d5e 0x210227bc4f309ee)) (q (w 0x1141924b8f8526 0x8d410982409723 0x2e5602f88909727 0x362191c32313f1) (w 0x55c12249f980b6 0x2e660ab8176972f 0x13da5a2c1571689 0x6660cc87f3135e))) (q (q (w 0x2d124d7c5a50489 0x18ac346815700ee 0x1de2b686b90d5a 0x246a5a2c5dd1685) (w 0x43424f4b9b807a 0x2e7e18584d2973b 0x2e8608180a101cd 0xd0c1078b2116a5)) (q (w 0x177c3f5834d0692 0xd363f7856d0d72 0xc125a9c60b0d45 0x19a425c4ba38062) (w 0x78c44b46698976 0x115c4a448978eee 0x115c5a383f29293 0x210c45b823e974b))))) (q (q (q (q (w 0x2e9e35c86ad0c56 0x18ac5d4ca2907e1 0x2eae35688170d72 0x2d5a1a6c34d112d) (w 0xf1c59e4897878e 0x8941ec4b578892 0x2ebe00f8134975b 0x2ec60d381ab0955)) (q (w 0x23425d9c1cd1145 0x1ae4315815714da 0x1ff2536c6ad0d1a 0x17a430347fd8622) (w 0x109c2c445e9826a 0xd343f74bb58aea 0x2ede2aa8234869b 0x15aa5dccb290489))) (q (q (w 0x18ac1224bbb9756 0x15bc0ab829d0d72 0x205c34687fc977b 0x13602683268ffb) (w 0x16b25dfc5d501a5 0xa745a3883f0d82 0x2cc43845ad88ae 0x20fc26288ec90e3)) (q (w 0x16b422b8b47174a 0x177430c45ad853a 0x2e96091822c91db 0x190e25486430659) (w 0x171c360c83f0d81 0x2f0e14e88871783 0xc9a5e2c12b044d 0x97c0474bc7808e)))) (q (q (q (w 0xbd41eb408f8fde 0x23e04784f69793 0xe743e6843715f1 0x1fba0ccc1990fde) (w 0x2f2e02f84f794f6 0x14dc26f8bcd8e8a 0xd3427987eb09ea 0x2dc0568ae6979f)) (q (w 0xb5c12f86df10fa 0x41c4208293054a 0x15cc41086250e0e 0x1d7c10a808f0fe6) (w 0x13a427087d90332 0x1ab4421862b0f2a 0x1fbc2b386b90772 0xd2429b87e10f9a))) (q (q (w 0xd3427984f50a76 0x287c002408f8686 0x845328611054a 0xc540d08af103de) (w 0x244c0bb8175066a 0x23c3a2815700be 0xd241a183b9011a 0x14ec1ce879509d2)) (q (w 0x1ae4300862b0fc2 0x1adc48886ad0d1a 0x13cc27a834d0ace 0x2363f787eb0eee) (w 0xedc374805b09ed 0x13cc27a834d0a76 0x5260178148811f 0x2320ccc25f0451)))))) (q (q (q (q (q (w 0x2363f58bcf011e 0x2742047c45707e5 0xc2c4f2434388ae 0x12b457784a88693) (w 0x85e10b82268773 0x169a113ca6714c9 0x121227bc45b0a36 0xbd445e46258846)) (q (w 0x23e45ba47078176 0x2c644468a1f0a3a 0x18ac3ca84e9053a 0x2a5c3578823101a) (w 0x1fbc2b586b90c72 0x177c06b805700a6 0x1d7e3f7856b0d72 0x1dde17a8427159d))) (q (q (w 0x5e243ec5b50d2d 0xea245ec12703ce 0xbf425643a98cb6 0x1d7c3f0465b825a) (w 0x1d1427087d909be 0x13d41a685371796 0x1d1604687eb09e6 0x17c2b783ff0d71)) (q (w 0x246c0558aa887ff 0x284c06b805700a6 0x1d7e3f7879509d2 0xe841798a8d0915) (w 0x210c207888493cb 0x2a04069440f890a 0x103c06b805700a6 0x128c53b89e50ebe)))) (q (q (q (w 0x1ae42ef879509d2 0x1ab434686af101a 0x1fbc2b786b70cfa 0x14c0028610881f) (w 0x1efa002c1ed00ae 0xbd418887af112e 0x16c19a833305de 0x13a61ce83b70dd2)) (q (w 0x2444274840f0f99 0x1f843ec856d0d6e 0x14dc29d84df09c2 0x2343a287f3179a) (w 0xd3427984f50fd6 0xa5c55c408d8fde 0x103e02f8334869b 0x13a630381551235))) (q (q (w 0x2592279c2a51571 0x17ba27ac039006e 0x1822374c15f031a 0x228a3a2c29f052e) (w 0xedc29d475f89fa 0x1ebe2a084c88f2b 0xe923dfc1570ff9 0x73426443a58866)) (q (w 0x297c25444c98392 0x1f6617a886a8f9b 0x1f861bd837d10e5 0x3523f5c4fd0b15) (w 0xa4c58c405180a2 0x1fce14e85a88fdf 0x4e60ba813902ed 0xf5c1f8832901a9))))) (q (q (q (q (w 0x13141224175877a 0x1ae42ef86188ffb 0x1fae13987ea90d7 0x2df24f2c2190c11) (w 0xb6a52fc2f7061a 0x13e45584a67850e 0x1a9a546c5a11506 0x1362353c4f109de)) (q (w 0xa945444ab18a46 0x85409281149513 0x49628784be822b 0x16aa08ac12b0229) (w 0x22255cc57b049e 0xeac1db83b10026 0x226046849b020a 0x162210bc267042d))) (q (q (w 0x2e9450342678a8a 0x2b3e281889f04be 0x297e178831314bd 0x12e2577c1a902f1) (w 0x136c25c4af18aae 0x3ae07582be974b 0x1d845d2c4a51749 0x2f2e3ac875b1092)) (q (w 0x1f20cec08d0339 0x234427407d811a 0x24e60468938909f 0x26f2485c08d1215) (w 0x2344e449bd811a 0x26ee04689ba9393 0x23c24fec08d13f9 0x23400648f1811a)))) (q (q (q (w 0x22ae04688aa801b 0x4a101c08d0405 0x23400b4013811a 0x18560468614802f) (w 0x192a40dc08d1035 0x2344ca464b811a 0x8160468204932b 0x106a337c08d0cdd)) (q (w 0x234499441b811a 0x19d60068674811b 0x3400b80130cb1 0x29ae0868a6a9267) (w 0x2f361058a031375 0x19d600b80130ce9 0x18fe00680170c7d 0x22ac20c857f0231))) (q (q (w 0x22640f881b10836 0x44a08cc28714ce 0xc4c1f8411389ba 0x226625184ac8363) (w 0x44a533c2630e49 0x8040ce41138282 0xe7419a4bcf83ea 0x18fe009863e97a3)) (q (w 0x2ce450f81c902bd 0xa1c4e583829673 0x2f4e0fe884e9397 0xa24140841b1375) (w 0x2f5e513811897ab 0x6040c484e10299 0x2e2617b8b8897b3 0x2f6e0d381a10d51)))))))) (q (q (q (q (q (q (q (w 0x2f7623884770ce9 0x126a5efc52b09a5 0x140c5784be18756 0xcb2578cafd09c2) (w 0x81416b435586aa 0x25442188ad697c7 0x253e09e894e92a3 0x2c0231dc3bd0c75)) (q (w 0x2b5e1de8457085e 0x1fd25f2c52309a1 0x2f9e396810b179a 0x1dec5f38ad70fa1) (w 0x21bc4dc870b0c76 0xeb41d986bc8c77 0x2b5e1de8b3a9373 0x267a1c2c38507e1))) (q (q (w 0x25761de80b512ba 0x2f8259dc4770d79 0xd9424d4be788ee 0x287c5cd824497d3) (w 0x17543288819053a 0x2b5c069837b05fa 0x10a405a898116f2 0x142435e49818876)) (q (w 0x26025cdc5a10afa 0x149429d49818002 0x23c42cb81f517d7 0x2fbe05a895e97db) (w 0x218a5f8c3bd1302 0x16aa5f9c25f016a 0x15c4156846911ca 0x107c42c48e58706)))) (q (q (q (w 0x46442d80b511ca 0x20f43bd872d0fa2 0x21bc31d8bf10ff2 0x18ee021879e8233) (w 0x21b42ee867102e9 0x28320bac6230c52 0x279c11a84bf043e 0x163427c825f047a)) (q (w 0x1b142b983d1126a 0x2d421e899f0cce 0x21bc3ee8141077a 0x138425d46718232) (w 0x2fcc5c9483d8a06 0x216605a8175053a 0x143c3c081d70339 0x156c10f859b018a))) (q (q (w 0x106c11e823505a6 0x21643bd82870832 0x1f740a0872d07a2 0x464338886f0ff2) (w 0x19c614e88628233 0x12f425d803111dd 0x87409d819c8063 0x5323c0c237047a)) (q (w 0x13f45af414d800e 0x21bc08c876290b3 0x91c4c0877a8233 0x2fbc08c886f0fba) (w 0x297c4ad48e5877a 0x134c3f248ef95ae 0x5fc0be8098926b 0x5d450f88ee82fb))))) (q (q (q (q (w 0x5fe44f87f482eb 0x107c43787f917e6 0x257414e83bd17de 0x464123877b11ca) (w 0x466437876310de 0x2f92472c3ab17d9 0x155c2bf819d011a 0x110c225867491df)) (q (w 0x260602980d492b7 0x207a4cfc51909a5 0xc4c5be4a0d853a 0x2836506811894bf) (w 0x13fa4fac9a313e9 0xec424f487d90fa 0x2ec1de895e95af 0x2fb64a088149727))) (q (q (w 0xc6618c831716f9 0x1af24cfc30b133d 0x1af25bec4430896 0x7c44554bef8716) (w 0xec4202849e97e3 0x2fd613b881497e7 0x11441f483d115d5 0x257a5fbc7d10216)) (q (w 0x2ec1de8bf7083e 0x22b45fa860897ef 0x175c1d182a30552 0x2e4c5a1843b103e) (w 0x20dc3ce8bf70e16 0x28343bd81190176 0xef405d895110de 0xe9c19941198232)))) (q (q (q (w 0x46c41e87288547 0xb6c5e982d48553 0x4521d1c10b17aa 0x74445541158252) (w 0x7461d389ee8253 0x2e22403c997100d 0x215c35242df85be 0x17c4d046a5845a)) (q (w 0x45608a822a903f 0x166c169850b109d 0x215e08586f0906f 0x2226444841b0311) (w 0x2f8a08cc1190e91 0x2fc416b4951909e 0x268620f8ace932f 0x27be29b852313f9))) (q (q (w 0x201e02f80b5100d 0x126406a841f0cc1 0x115c3e8885b016a 0xef4403845108d2) (w 0x17c1f483d1080a 0x19862278204877b 0x462403c1e312b1 0x46643787ed077a)) (q (w 0x13421dec5090a7d 0x290c0ce808d0a4e 0x1c4c2a7857d0afe 0x2836285819c92b3) (w 0x14d24cec1fb1339 0x1b2445b4acf8a4a 0x1b2614e88c1057e 0x2c2a460c14f133d)))))) (q (q (q (q (q (w 0x15c443b499f89b6 0x6d60da84be90ef 0x2d5a517c02d145d 0x4841544b0b8806) (w 0x1e8e17187a28553 0x2f2a230c3c308c1 0x91c5eb4b578b0a 0x1e0651387809713)) (q (w 0xc625c9c2471799 0xc59c42e185c2 0xc662ab89588007 0x2e4a4acc2871711) (w 0x15fc5064b398216 0x2cea506c59d0b42 0x18643a44b3b88e2 0x2de422f81749713))) (q (q (w 0x46414e879d0fda 0x15243424119816a 0xeb424d4175870a 0x2de613882ba870b) (w 0x205c2ec84f501ad 0x2e4e31786331032 0x4625e5c3610609 0x1b744cf411990de)) (q (w 0x28b40ce46dd894a 0x155c2ce4a2d91e2 0x20e641c80d2979b 0x202c2d38a9311c5) (w 0x1a043688b6d150e 0x1a92171c2e30a86 0x1a9609588ad101a 0x34a41cc3c51071)))) (q (q (q (w 0x113431f480f901e 0x1ffc06948e3888a 0x2f56291853c97a7 0x22aa017c02f07cd) (w 0x236a1f3c2d703ee 0xe7c1958b0f0786 0x28d424448ab80ae 0x2ece1be8bb297af)) (q (w 0x2fc6221844b037d 0x2fd62868301097d 0x4a616a812905b5 0x2fde222844d0d79) (w 0x25b25fcc25f0ff5 0x6125fdc4a50286 0x9c43044bfd927e 0x9dc304426184c2))) (q (q (w 0xd84183427784ca 0x14645cf8baa97ff 0x254c4218b5d0ad6 0x2e7e4fb89539032) (w 0x632600c3c50be5 0x17cc2f783c50d4e 0x13d40d3824f02be 0x35459781c90036)) (q (w 0x172440b88410486 0x1ae4356862b0bbe 0x410a88930ad6 0x72646088748037) (w 0x6fa2f7c08f02e2 0xaac60046a7875a 0x205c37b817107de 0x6841614c018002))))) (q (q (q (q (w 0x178a135c26b045a 0x300e06985d51032 0x115c40b88430bdd 0x300e601877a8bdf) (w 0x6644cb4c059552 0x21045a5829310b6 0x22b440c88171086 0x85406985d70baa)) (q (w 0x1124396847d0572 0x30020ccc1190f66 0x137401e87dd156a 0x205c2f78171011e) (w 0x34c2eb85d5115a 0x5b426187d108ae 0x2aa46028199042a 0x18a20cccaa90ec6))) (q (q (w 0x1fd2476c74911da 0x4a416c8281040a 0x210414982ad10b6 0x112423e82b911da) (w 0x23b639681190f66 0xa941f783c50229 0x90c0aa800108ae 0x206440b8841042a)) (q (w 0x1fb42eb85d5115a 0x92447687d101a6 0x30140cc8aa90e92 0xfca08acaa90ec6) (w 0x2e442694199807a 0x2f84299852b030a 0xc92476c4df0936 0x2f7c5f088ed029a)))) (q (q (q (w 0x2dca0a6c4df0936 0x192c1f243258212 0xb9a325c5590afa 0xc041a78013002e) (w 0xbcc52f48ed8606 0x1a7a52fc3350666 0xfcc43a876906fa 0x14c18988108d3f)) (q (w 0x2ad605981148ed3 0x21d41f781cd1015 0x137c5cf469f8d3e 0x22f40c64b73853a) (w 0x1d6428f805f0d3a 0x119426d821902a2 0x254c120824516ba 0x18ac3008843105a))) (q (q (w 0x1cc42b586b90d5a 0x1d3414e876116e6 0x130c05987630eba 0xf4047418d822a) (w 0x115c40b81711802 0x9140d885f28d3b 0x18ac40b86f707d6 0x435c86ad1756)) (q (w 0x5c40cc8c008363 0x2bf40a64199902e 0xa042be808d0b32 0x2f9c4cb86750512) (w 0x114414986f30216 0x210c0cc89531696 0x1c4426183e9102e 0x4643a9844902da))))))) (q (q (q (q (q (q (w 0x2c426f820b14c6 0x15ac35685ef0eae 0x1cc20a6c76109be 0x15ac35c85df12de) (w 0x63455a8763029a 0x210c34f4115822a 0x175406b414d902e 0x19d20ccc14d031b)) (q (w 0xa321f5c445089a 0xac049428d84aa 0x1a7e1838093805a 0x117c4cbc3c307dd) (w 0x2dce1e283ee956b 0x2db42448a2314fd 0x1aec054878894ff 0x142c4a84b918d4a))) (q (q (w 0x25462ce85a10afe 0x1c2a5efc30701dd 0x2504597495192a2 0x55c4754c0181a6) (w 0x85459a48eb842a 0x205c41f8228966b 0x2d0c2eb85d5115a 0x136c36e4b438166)) (q (w 0x109452f46dd8a06 0xccc24182f9061a 0x17602e83a703a2 0x7464208b450c51) (w 0x91c1694b45855a 0x153c5584c058416 0xe0c5918bcd145a 0x2e042b64ab1850e)))) (q (q (q (w 0x91c09d82349703 0x2b7656e84be980f 0x20dc427855b180d 0xa1c1058247180a) (w 0x302602d86ec906f 0x116415686f712e1 0xe0a4b8c70b0e92 0x2e6e1438bf71736)) (q (w 0x302e0c78193056d 0x53c241841f1561 0x17542ef81710d02 0xe741c3805f01ae) (w 0x1a041e2805c8907 0x176c2ef883b0c8e 0x17c07c80d70dda 0x140c28587dd109e))) (q (q (w 0x1cb43f6879d0a76 0xbac06183e480bb 0xd3c00b800d0026 0x1bc2606c50d11da) (w 0x155c4ed4c0f968a 0x2efe0b88bbe9823 0x2bf4578857d11d9 0x90c2a3869095e3)) (q (w 0x5d60ba854b0d0a 0x13e41f282ef1211 0x22e42cc46858ab2 0x2e445e285590a92) (w 0x1a46095880d0892 0x97c58886850b39 0x112435280a90d22 0x248c4894685901a))))) (q (q (q (q (w 0x13943ad8751163e 0xf7a348c7590e62 0x11a45a146a58ab2 0x8144dd86f10ea3) (w 0x1c3c12f82890502 0x4a40858c0e9173 0x4a6224870f1172 0x1ae435785c90d09)) (q (w 0x1c0245cc56d0d0b 0x8144dd88b90ea2 0x2426140828904be 0x74245cc8b90e41) (w 0x15fc10282d30526 0x112445c89090b3a 0x18742ee8b8883a3 0x22e6059825f045a))) (q (q (w 0xb4c2ea8293013d 0x16742bf82051712 0x1f7409580b31172 0x112409481d10e5a) (w 0x2f841ca853a813f 0x5241f241298756 0x8145f54149897e 0x27ea0e8c28113fa)) (q (w 0x52c1f248b982ae 0x52e1c18559150a 0x156414387891519 0x216c4a847898706) (w 0x1cda484c72d0572 0xaec2a4821902de 0x18dc120846508be 0x177440688190dee)))) (q (q (q (w 0x35c31085d70baa 0x5be14e879d00be 0xbe609682f90959 0x67239bc9fd1419) (w 0x15fc4a78bcf00de 0x1be27085030aae 0x244e12f80b3165d 0x47c14382470469)) (q (w 0x17cc12149238236 0xbbc25485490946 0x2c405584f507ca 0x18ac55480d70152) (w 0x1abc40686b90bbe 0x25462b686ad102e 0x97c23887510de9 0x10724fdc57d0b3a))) (q (q (w 0x167428589fb051a 0x11242be83c90b32 0x2c7c3b9428d8e9a 0x298c29d84df0a32) (w 0xec42cc857f179e 0x1a341468a430a12 0x1c4c224856d0d5a 0x13e44a8428d8ee2)) (q (w 0x5b42be83c90b32 0x1c4c51681c10ece 0x25463b884491646 0x14643b98abb163d) (w 0xec4531853b09be 0x1dc44a88a430a12 0x2c8c3898a2d03ea 0x2f7a146c449051a)))))) (q (q (q (q (q (w 0x2bc24a8c449167a 0xa4c3c749fb80de 0x2a360ab8174941b 0x2aee0ab831102e9) (w 0x5d2578cba10209 0x5d61f4815713ba 0x149c0b3832109b1 0x5042ad823493bb)) (q (w 0x2c7e14382470706 0x2c425a1c09d0185 0x156c1438c070a26 0x21025c4c44908ce) (w 0x1bdc0c6486990d2 0x2e462ac8950831b 0x1674259855901dd 0x3ba259c4491622))) (q (q (w 0x11244768c0d0672 0xce61a782ea81df 0x2ea25d0c4690319 0x134c40c88170616) (w 0x188406b814f0baa 0x2f7e5918a2c978b 0x4525f5c1f913f9 0x72c4514c0d8446)) (q (w 0x304e05880d2981f 0x1ab42ef83430d3a 0x921a1c56b0d72 0xd0a0c7c18f03f6) (w 0x25bc39e434394d2 0xd0c2b386b90bbe 0x2b140e082608d3b 0x10943018b23145a)))) (q (q (q (w 0x12145b6839f083e 0x10d42454ac58912 0x7941604c158742 0x20401242998532) (w 0x171c36088be982f 0xe744a145c7855a 0x15ac0e886b70622 0x5243a082ef11da)) (q (w 0x15f414482870dba 0x2bf444f85570ab2 0x92360c70f0a06 0x19a2012c0970372) (w 0x227c2ab8289050e 0xf92334c50315fa 0x672119ca070466 0xc4449346dd83f6))) (q (q (w 0x22fe0588a808e83 0x12e20d9c1b30a25 0x1a942ce451389f2 0x249e51387108d4b) (w 0x15f458689dd0c7d 0x16745488a2d0a9e 0x1e224a1c4a50e1e 0x11a42e347898e2e)) (q (w 0x22ac4d88b0e8b8f 0x288c5b68489146a 0x1d0c39a83e90d7e 0x210c40b86b90bbe) (w 0x15ac35b867d0d5a 0x15602a89b09157 0x26c6421881717ad 0xb0a0c7c07f031d))))) (q (q (q (q (w 0x27da138c27103ce 0x16c431e49dd8bde 0x281e13b822893ef 0xccc196801d05fd) (w 0x289e04381e0803b 0xd861b283610971 0x3400982ed0971 0x17841c5801711da)) (q (w 0x82c06d85370cfe 0x7d45ea4a358a06 0x27c3484b0d97be 0x1a34224873703f2) (w 0x15bc35b89110d5a 0x1d3204fc2490d3a 0x27c39987710d0a 0x192a04fc69d0ade))) (q (q (w 0x34c29e80a90a4a 0x15644a884490926 0x24ca325c1f914c6 0x14f41d5863f172e) (w 0x192c16b829303be 0xe0c0fc857d14c6 0x1dca342c449050e 0x1a14348c7331576)) (q (w 0x18ac2ef809f17be 0x1a74224856f0d72 0x1d6c45c8758813f 0x1ab434680a30e62) (w 0x2ef439e40a38ad2 0x6da342c3430f92 0xae445cc24b16d2 0x27c05186850892)))) (q (q (q (w 0x1c8403b8722813f 0x1de272809f0e1e 0x1c0a04fc6c10e65 0x23ac3a640a39576) (w 0x2f9c47646858ee6 0xa2408581490d83 0x2d2c04f80a30d0a 0x15bc35688171086)) (q (w 0x15642be85571622 0x1dc22485030b32 0xa1c348409f8d3a 0x1dc2818b11013e) (w 0x2da4588409f8d3a 0x27c34e80770a06 0x27e2dd826080ef 0x1cca051c1b50291))) (q (q (w 0x5d43a3414990ae 0x2904130417580ee 0x1dc0ba87e2836b 0x5d6491871080ef) (w 0x28da342ca291649 0x27ec57e469180ae 0xfca390c2a90892 0x205c4c988578b4a)) (q (w 0x15bc3568bab1267 0x2cc00d49fb8622 0x1e243ad4a3782da 0x1f242248077146e) (w 0x203435c85df0686 0x27ec3ea85670d5e 0xedc08489e08f13 0x2c8406b86e7009e)))))))))) (q (q (q (q (q (w 0x1f8c224872317be 0x1e4c3818b550eb6 0x1ae42ef87890ee6 0x27ec3e480770ace) (w 0x1c843f146e78686 0x27ec3e480770dce 0xe5408140778686 0x53c14984d90732)) (q (w 0x874121824101ce 0x1554109855f043e 0x9041098c068733 0x16e2373c293109e) (w 0x2c8437247898412 0x1bfc373878913c3 0x1ae431585df169a 0x4542b38287048e))) (q (q (w 0x1c7c03b876f0d3a 0x45403b43438686 0x2c453081b08dcf 0xa7450f80d30582) (w 0x18e40b680770986 0x210c35c85df0c56 0x15a434e83430d5a 0xd0e14e89528363)) (q (w 0x25bc399469d8d5a 0x7e432582d68e3f 0x1c7c22482870706 0x1ab403b89530526) (w 0x2f7c2b786b90bbe 0x192e37381b10892 0x177c325814b0e3d 0x1124591856f0d72)))) (q (q (q (w 0x1c4a0a5c6e70362 0x11240a5811b150a 0x22e20a5c1b10dce 0xae437381b10892) (w 0x16ea0a5caab0296 0x1d1a325ca4112d2 0x1ab20a5c14b14d2 0x65c5ef471f90ca)) (q (w 0xeac58647898336 0x1b9c2248713051a 0x6c403b814b09be 0xa40228064851b) (w 0x82c4448ab1021a 0xa340ba824712b2 0x137c5918789011a 0x88c0d8844900ee))) (q (q (w 0x2eea014c14b0dce 0xa4c0ef84d90616 0x23420d8a2d05a6 0x2f344a3857f0a22) (w 0x91c1c18b890b42 0x112403b8175050e 0x52c37382230362 0x1c4a014c0290ef2)) (q (w 0x1a742b741759246 0x6141188188851b 0x57c2fa86a28463 0x2d74232803d0396) (w 0xa744168bbb048a 0x52c0b680770986 0x1ab442186b90c56 0x1822014c0290ade))))) (q (q (q (q (w 0x2e142cf414b8c96 0x8ea0afc55b0ac2 0x1cca25bc59f096e 0x1124548828714d2) (w 0x144601481b10dce 0x57e52d815f046d 0x250a2facb950e65 0x1434287856f10d6)) (q (w 0x2a42fa82870b42 0x6c437384490a22 0x12fa288c0770052 0x2d8c28845f58606) (w 0x1124125815f04be 0x6c428882b90dce 0x51c2fa415f8052 0x57e555815e8a23))) (q (q (w 0x8c404b804f17a1 0x1b6c0f9810900fe 0x23c40468a2f1642 0x6120f9c2ef0506) (w 0x6744ef883103aa 0x87c10e864f011a 0x7cc37a408d8aaa 0x205c42189111696)) (q (w 0x1ae435686b70bbe 0x13744a784b70ace 0x5d458f8113094a 0x5d418c808d1556) (w 0x112458f894f17f6 0x1374252814117ea 0xa40d8815f0dce 0x1374146408d80ee)))) (q (w 0x1dc014815f011a 0x7b42da860e8053 0x23601487f480ef 0xc440148a8d0e91) (w 0x44c01487e48227 0x227 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1396277519539568659),(2,163422896224259110650398244873),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,4464571480832016187412),(14,99143871148965503710101574),(17,128450877253388956818538501),(18,62871669742819887916654734),(20,139102516093015),(23,8117540287062857785477),(24,8560320698774942154901),(29,1026920227353051177),(31,15827621688108371738631),(36,999917878961823879),(38,126457663250599),(40,153934379515911),(42,18790817797),(46,23112682204074702485778718659352567584074330988585),(54,1878069770868858897),(55,76473819441643715665666210),(59,32038674262801896899411984),(60,62871263855894124295159943),(62,539804728798110070748749037703),(66,128108541542441),(68,40047557464893288703496418217119965334),(70,139104328786007),(71,188022998622278),(72,609136020754362200886062203014),(73,7674732831760427630725),(79,262463238002875734109483745284),(81,39216871107069651019518920144669016232),(82,8389599297),(83,9076798003793396162710),(109,8892393620597372362921),(114,97314899763231),(117,1441203012411834389),(118,1130525566757953671),(119,626466879183592093268825456820),(120,423372453188984858),(121,68009715161149554038136982),(123,9335065929974206136480),(124,8892199942722308792465),(128,67102467322050530428240014),(137,1139537163857494103),(138,139103724535895),(139,32039854985043497655459884),(140,712789),(146,9335083949869669654692),(148,72846488508415075014803616),(154,10773132750418941878276),(155,990910679573217401),(156,732948758531360015135107252228),(164,8301791526421677801502),(165,693278460969264193416407957510),(166,15237470023728966942724),(180,95668787273862),(181,126455515504774),(183,36271501222590670306656297),(184,227055460081702),(186,1139510222869782592),(190,70427603671345663134802062),(191,1139536614571606136),(198,51682885484552),(199,72845455396146612939251857),(204,3763559177234906415108),(206,102266259734690),(215,126034501461787381667758092),(217,72544293960501566989910176),(218,32038969482772916761436166),(219,76472970796818191319736488),(223,981901280825409620),(228,945889561731937214215408377895),(232,626470506366834265832541364386),(257,869296994543485073),(258,1085473625552068770),(267,1387177408666705956),(272,12081062043),(275,767554863252559501218871033872),(281,5132034006641536016460541922353333),(299,68727597441086),(300,8302034751047723122833),(301,1108009767241474203),(304,1819512527936528430),(307,1711436585126035507),(309,11807303351597028188180),(312,175926222889001),(315,1819512527668027438),(328,138551150149807),(332,175926222905385),(333,170428664791071),(337,1477234008789229576),(340,139103590228131),(346,1842008532686258180),(366,80273342496835),(367,32039855016569794759639046),(368,262474421489161483201370275844),(369,130567752091071834558718017),(370,69823657410009289765077124),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(380,1603336999258103813),(383,11953940565911115702276),(386,116561924366468),(387,125358017388676),(388,125358554259588),(397,138546518958173),(401,74357461301979076927676551),(402,8892344075504718176401),(403,126457663250566),(407,1477295581440802824),(411,1139534415481462938),(412,65894242622850078675615876),(413,15053020595190753755202),(415,923326993851793540),(417,15238055566999353483329),(418,932334193106534532),(420,109409527791624),(421,986377388634980484),(422,210014103412795),(423,119860593524899),(426,1477231810236170308),(429,1477240606530576454),(431,126034501605920164077404172),(432,1044961022799651021),(447,8377581055865370199753447348756550),(449,1139548159443738805),(450,8302034753246746378385),(460,6288118971324262689966701105381535),(465,76472859994754359093379231),(466,1585335794821341201),(468,262472305868950137102397882384),(476,881501563282706316697627066372),(478,9335137996364538552496),(499,626464157919780223449618972817),(501,9335047913926496256052),(502,188022327492687),(508,999917878962077846),(510,9076770979996407218326),(511,8120868905),(519,180325276221481),(522,1085497268139319472),(523,991249),(524,1031430430090764457),(525,869296994543542434),(528,123314344747336099095494722),(551,1139543212245352635),(560,188022595969055),(563,9335178533160573698252),(577,2821372338201533526545169697222446617207693353),(579,1585320401323090000),(601,76473155304811668174446780),(602,128106796458149),(612,1612345298024652847),(613,15053034108739421585474),(617,1071984270166769830),(619,1026939476591943827),(628,2150098843603384418182525842767876),(633,25636487227),(634,1540401502701559815),(635,1720442134777831503),(639,1639370194458083372),(640,1639378441399271468),(648,8707894651364685815941),(649,1044961022799544429),(650,1135039063399170220),(651,1135037413527748780),(655,1648378493358686254),(660,131407076245678),(678,30528992813381748808515604),(686,1022438075987951764),(699,1711436584052072507),(700,210013231210558),(705,131956831281231),(711,1711498158918041660),(712,2550390792),(713,14020966716625669070893),(721,53332622934078),(726,549495785898303553),(727,170982447521823),(728,1751936540138848260),(729,186923486978116),(730,1751958533056086060),(731,8412688192243149996164),(732,58337681405931764137058449),(733,1823994134176776196),(734,1603340847750471748),(735,15385071001765033975876),(736,15385147558008749203476),(737,1333122117302255624),(738,14352044320389790793794),(739,712735),(740,3547445),(741,18858000422),(742,14499618272979467206722),(743,68727597678623),(744,972894631594926228),(745,1878056575655616589),(748,3449113),(750,3514649),(751,3547417),(752,1139529467276435661),(753,20804280373),(754,1135039063399170237),(756,262460819671553603842240454660),(758,3350821),(759,1860114204955779159),(760,3252519),(761,252559716987521837668862312452),(765,3449129),(766,3481897),(768,3547433),(769,14942340130748496445506),(770,3252549),(771,1783483730447679532),(772,1819512527466643500),(773,1842030525603495980),(774,563003286044246078),(778,76473782548131927001776290),(780,18790817812),(781,3121461),(783,187472437223460),(784,4161060872),(786,1585335794821480539),(789,3547447),(790,80273342496875),(796,3547457),(797,752181411314696312),(799,981897982156013608),(800,1026900988382969956),(801,3984951637365066612804),(802,74357129233564152391516306),(803,3481929),(804,495449291633590334),(805,1824111785142272006),(806,954843394345042004),(807,864771401797632064),(808,14610298737421724516418),(809,1134987379439861884),(810,131951194325124),(811,963850593599782998),(812,1035908187637710950),(813,13134536697925339521029),(814,1008886589873487968),(816,76473450452699253461885090),(817,1535796200598241372),(818,30528992889958886600376340),(819,3514709),(820,76473450466229845700911272),(821,188572754493532),(822,3449175),(823,477902286077402023408285507729),(824,4362567700),(825,12950091770787864870978),(826,981897982156111924),(829,1711498158918287452),(830,3514721),(831,1139543211574493397),(834,1540401503775940670),(835,35738289143858),(838,3383655),(839,3449191),(840,180326685523973),(841,8120664117),(847,68916446482411162749247630),(850,9335043411976606220476),(851,68010121088617062100770900),(852,66524816048176),(853,107605761594952351419375657),(856,3121273),(857,9335065929974743187604),(858,544996034964373542),(861,15385039458423552778281),(862,119860593524856),(863,963862685744357416),(864,4888627759028240178954344615641247),(868,51681409073190),(869,8892344075504718643407),(874,20804182047),(878,8892168410377017901201),(879,544968543817842708),(884,262474118076930293647676858374),(891,227055460081726),(892,711649014467035166),(899,1878056575655444533),(906,131956026753228),(907,2293909),(908,66524480446484),(911,207266129887294),(912,9335137994716412027049),(914,66524816064572),(915,66524816048159),(917,563016480385122389),(923,9335137989766461898914),(928,1477237308465381417),(930,1819512527936544812),(936,47832782774303),(943,20771398479259925572409339057071931438),(948,6308945927),(955,1531292599561445461),(960,6936804533563708219540),(962,14020088513049064284205),(964,1139543211641364661),(966,210022760923198),(967,66526762426430),(968,53332622876734),(969,66526292484127),(970,8892402629996791070865),(971,76473671809121789301661864),(973,8412562077158187901096),(975,80273342496888),(977,32039670540121858879045636),(983,1612356293946564646),(991,1860043277261791273),(998,59153161081313119090358125309091921969),(1004,1603336998386032676),(1008,210015110160455),(1013,14020088513049668362285),(1015,105011750051950),(1017,210014909087809),(1021,175926223011871),(1022,1396176914292990014),(1023,2892057),(1024,436900847075622920),(1025,210015110283326),(1026,210015110283295),(1027,797159676449030152),(1028,14021056788617746849869),(1029,210013029818430),(1030,3416421),(1031,51682885550100),(1032,51682885550088),(1033,1387155418836803634),(1034,169330495422517),(1035,3383639),(1036,3383607),(1037,68916815471344631917691028),(1038,4161183764),(1039,22884458516),(1040,210015110307871),(1041,3416445),(1042,4612235510914550038588),(1043,1589839396126687324),(1044,4612235516962065334364),(1045,4612235513113774637133),(1046,27716730945),(1047,53332018856004),(1049,43985028677640),(1050,102265185853589),(1051,76473450290563068531589279),(1052,51682885140499),(1053,51682885648401),(1054,9335137994716478775460),(1055,188022797295667),(1056,20804255797),(1057,3383679),(1058,169328817643570),(1059,169330361245749),(1060,1067452076055625780),(1061,139104798736604),(1062,9297884160865784561694),(1063,869299742987010207),(1064,1612349146651205702),(1065,3137657),(1066,3448953),(1067,1540292101295095871),(1068,20771398479259925756917312190813782062),(1069,725145517147291678),(1070,4612235516959917588540),(1071,1441187618913329169),(1072,549499634189058140),(1073,35738289143828),(1075,549490835948290108),(1076,279256165802983444),(1078,3416405),(1079,991317),(1080,292768064666509362),(1081,210015110414430),(1082,1720563081526624343),(1083,139102985871421),(1084,3579082728199984545812),(1085,55617265986644105547710549),(1086,32947139744644019507281964),(1087,68727597736021),(1088,9076798002144061571207),(1089,210015110414398),(1090,210014908956737),(1091,210015110283329),(1093,2629753),(1094,66524816064560),(1095,170978420686879),(1096,8120336392),(1097,66524010545172),(1098,21475369008),(1099,1139534415213011140),(1100,1603338098971279396),(1101,103911969529887),(1102,210014103388211),(1103,1139543212245614780),(1104,139104060145843),(1105,262470492037476332793191841836),(1106,959370087072440467),(1107,414377899525832712),(1108,50583239688200),(1109,756671264361996328),(1110,3416373),(1111,1130524467044843668),(1112,68725986828350),(1113,544989986912116756),(1114,9335137999664684245200),(1115,210013029646387),(1117,9335065933273479381197),(1118,10920927390935567114248),(1119,32039854985043497655115782),(1120,1044962114592628775),(1121,68725986730034),(1122,563017031751532604),(1123,1391681012522254396),(1124,21475369020),(1125,68725651284028),(1126,208915598770236),(1127,208923115102268),(1128,170428664791078),(1129,226503757905980),(1130,14942340134597927993410),(1131,2398355979150169522184),(1132,9076816018191838306482),(1133,1540284404713799750),(1134,950360688592978068),(1135,1387154318989631508),(1136,274854729019115366590001463342),(1137,9335047913926496157736),(1138,5132046384833039917103665514881186),(1139,175926222913567),(1140,3449161),(1141,66527366127657),(1142,1031444175731146949),(1143,5132071149981424160061994871103650),(1144,1139514621721690274),(1145,4612235510914415722556),(1146,169328817643556),(1147,1878069772278399036),(1148,14021128846212858257453),(1149,13209264933140576059430),(1150,139101979844796),(1151,13134545706772720951337),(1152,549492487162134590),(1153,208915598770268),(1154,1531278304836354068),(1155,9335160511064878760114),(1156,626470505776470891029164982302),(1157,76171219038349435975893196),(1158,193522435891294),(1159,226507784724574),(1160,3514697),(1161,20671078453),(1162,186923755470933),(1163,1531279404817883218),(1164,193528073035868),(1165,1787965337157812228),(1166,13909259409475521249300),(1167,869298093920936096),(1168,1477236208819552264),(1170,1720443784515035223),(1171,103366442377268),(1172,8892402627796626964589),(1173,14020088513049064480837),(1174,175930249584702),(1175,1531305793096949828),(1176,72846340682231216505757705),(1177,1860043276791889983),(1178,8781695123062088728678),(1179,114861087508179586625601596),(1180,869298644079460514),(1181,1711436584052219964),(1182,15385147558010427047996),(1183,18791604244),(1184,2531609),(1186,5704687647),(1188,53332152950832),(1189,11275468809),(1190,436899746758688776),(1192,76472970819351584565772492),(1193,15238055566999353483326),(1194,7121289990348714803263),(1195,20804059167),(1196,9335065917328211648672),(1197,9335065932723052249140),(1198,8389320789),(1199,50583239802900),(1200,35738289045524),(1201,170428664692767),(1202,1540401502702059558),(1203,18790916104),(1205,109413085282471),(1206,8560320698775009263749),(1207,2293801),(1208,756691606870696023),(1209,8389402689),(1210,10920927384338228887560),(1211,68725987065909),(1212,9076811516241478590614),(1213,35738289045542),(1214,2547732),(1215,1044961022799618212),(1216,18790645767),(1217,972895731307806868),(1218,175930249584688),(1219,9261373529272213880982),(1220,193522435891280),(1221,56629211242504),(1222,19931496456),(1223,162730942472230),(1224,188023401275423),(1225,1860047126156468294),(1226,7121271974299998347409),(1227,188022797328471),(1228,463918592455507976),(1229,18791702536),(1230,72845455265533977341075592),(1231,1085497268072390820),(1232,762647537650246950234213490708),(1233,197370525368382),(1234,454910296172298248),(1235,74357239914028594649227462),(1236,1013428127954141332),(1237,9076811514592278274246),(1238,14021128846212858519629),(1239,170431752167462),(1240,15238595925285546942543),(1241,43985162895368),(1242,33551491928950896100589612),(1243,8892375604550803300525),(1244,1013429776952729720),(1245,68009198625294442967613599),(1246,72844901921771755551326367),(1247,8302007728900270194847),(1248,8892344072205848141984),(1249,1135024764445753439),(1250,7121298997547902492832),(1251,1585335794821480533),(1252,7121289990347775271057),(1253,9335043399330276221076),(1254,68727597662268),(1255,227057540513823),(1256,66527366463575),(1257,103912238424149),(1258,66526762426450),(1259,68727597678654),(1260,846777897163235461),(1261,1139548160853319868),(1262,1044962115263930455),(1263,9076843046387410083975),(1264,153946661453920),(1265,3506297),(1266,1819512526996881452),(1267,1022420481855627428),(1268,1022418282630906004),(1269,1013430876934627488),(1270,130303671771268),(1271,5132046388157991857502107972534434),(1272,8449437547608159715461),(1273,1085498366040080493),(1274,4501501006575768682534),(1275,1463706163987136516),(1276,18790645777),(1277,8121016407),(1278,1139516821281816738),(1279,9076870068535266418886),(1280,66524815949855),(1281,8892199939423304261792),(1282,1130533264211607716),(1283,122112871452837652644347924),(1284,1720443782971244575),(1285,1612349146651205673),(1286,105011481395287),(1287,210027525423135),(1288,7932901679850289528979),(1289,14610298741271156064322),(1290,9335137996365948010660),(1291,1531277205727518788),(1292,8228216242957416915008),(1293,20804255803),(1294,544961945942654984),(1295,20804255763),(1296,6174711870),(1297,23623114843),(1298,193520556793941),(1299,71938724074897649618436255),(1300,20804427838),(1301,50583239639060),(1304,2293779),(1305,1612345298024710185),(1306,626470506219354893784184266921),(1308,162730942472228),(1309,436900846270316552),(1310,8117540287063797440645),(1311,1004420928095117432),(1312,222655533981702),(1313,981897982156210240),(1314,170432557203494),(1315,1477236208819634217),(1316,18790817799),(1317,154489571754046),(1318,990910679573217301),(1319,208915598639163),(1320,229256563884124),(1321,968361341193584760),(1322,210014908588079),(1323,121510263562405),(1324,8855306451275885043728),(1326,37480722203628425615786028),(1327,446468079719961639672241948649216935002116),(1328,210027525054511),(1329,9335137996365679403184),(1330,32038895664264827462058000),(1331,563016478237376571),(1332,991273),(1333,8892344075504450019473),(1334,1697913689065660457),(1335,20804149295),(1336,1878069770868924493),(1337,63472786966907651102848931733105393708),(1338,108210667235642776568184879),(1339,13209454080476299665487),(1340,1139534415213011092),(1341,991240),(1342,1603340847884836932),(1343,14611406631727425896514),(1344,262470492037476332790708486148),(1345,9335043396581295685780),(1347,25636462686),(1348,25636356155),(1349,210013029670971),(1350,56630687875113),(1351,2302073),(1353,1720568579890094159),(1354,76473450488747290592059524),(1355,175930249584699),(1356,108312969494662),(1357,180326417072145),(1358,193520556802079),(1359,66526963793951),(1360,1333121018260463657),(1361,175926222913583),(1362,3514388),(1363,76170185763930494244798588),(1364,991252),(1365,1220729),(1366,3088713),(1367,66525822746632),(1369,103912238424156),(1370,22951977047),(1371,195720251220036),(1372,210013029638203),(1373,6912925737),(1374,72845418376549429549342860),(1375,8892371093253319286929),(1376,269902968788186869195566759980),(1377,269902968788186869195566759997),(1378,3925366758412772349739223696787390324103716905),(1379,981902380337037398),(1380,12080816263),(1381,210560839303228),(1382,1139543212782297220),(1383,8892393620597372477615),(1384,11363649242107862130708),(1385,7859209291242790887558),(1386,9335079442971574632580),(1387,8892344074404938490016),(1388,180333933281288),(1389,72845455265533977341075596),(1390,4787215711312250152694669966196900),(1391,186925366026322),(1392,1603350193599430733),(1393,188023401275411),(1394,130307430326404),(1395,51509735027119074660946957828498800644),(1396,1612345298024800335),(1397,8302034753247216566432),(1398,7674638256168252850309),(1399,10920963410386737242120),(1400,67103426624814251081195662),(1401,1531279404817883141),(1402,66526963810396),(1403,131407277514886),(1404,66526963794000),(1405,193520556818449),(1406,1139548160853319900),(1407,8892375604549595537584),(1408,436900847076171858),(1409,188024743510103),(1410,1603411766250586180),(1411,68727597703262),(1412,4612122919274464075836),(1413,1139534415213011077),(1415,6936846556150277352341345514569732),(1416,1139540463198052540),(1417,1603340847884836900),(1418,436900847076204631),(1419,67078330368062),(1420,68727597809726),(1421,1612349146651181143),(1422,2924665),(1423,9335083946570933510313),(1424,2293777),(1426,188023401275474),(1427,3088695),(1428,2547833),(1429,8255381566),(1430,9224480049372071608498),(1431,169328817643540),(1432,20804280370),(1433,32988906012692),(1434,491573),(1435,532533),(1436,72846082535908822301819039),(1437,1013432525396369528),(1438,990910679573217413),(1439,8389304385),(1440,15385147574503101579341),(1441,98966181159044),(1442,434207),(1443,188572754436161),(1444,68727597703185),(1445,210029672849439),(1446,8120885279),(1447,68727597621279),(1448,110025384225213620800815172),(1449,33551602663459632861003820),(1450,991285),(1451,9334935305786890158132),(1452,999917878961578119),(1453,1720563081526566943),(1454,210014841978942),(1455,262472003526792244406432153644),(1456,66525822763076),(1457,8120705084),(1458,9335178533160036696237),(1459,544994935318528068),(1461,1139548159443148865),(1462,193520556818509),(1463,66525151657992),(1464,13909331475868269846596),(1465,188022797295635),(1466,262463237744553761983627837444),(1467,1720435537305329726),(1468,1441187619047604269),(1469,1008926177124515936),(1470,1139534415615606904),(1471,1477234009930588228),(1472,66527836299302),(1473,8120721449),(1475,549710667369995814319500083332),(1477,8117526774614708363397),(1478,188022327492639),(1479,20805312565),(1480,76473819383094722090934476),(1481,21542658055),(1482,8120508436),(1484,1333122117772058632),(1485,76473450380648806585114744),(1486,8302025743848535761041),(1487,1044962115263848510),(1488,47832916811784),(1489,116561924366485),(1490,1085497268072390852),(1491,207264250576934),(1492,1540401502702059582),(1493,207263780880446),(1494,102762089250996398223433765),(1495,10773132750418941878293),(1496,1603336999258267693),(1497,2251609936497299083896645445173292),(1498,1711436585126027349),(1499,1112492474403037348),(1500,8120680486),(1503,51682885287956),(1504,210562785665086),(1505,68725785681985),(1506,8781695141198728511496),(1507,126457663250575),(1508,1531279404348096532),(1509,116562259910788),(1510,139103456428220),(1511,1085469776657326242),(1513,2891796),(1516,4888516330822665503396764843049092),(1517,66524815925285),(1518,8302039248048468779060),(1519,9335137989765656592546),(1520,8892344075504718569632),(1521,72844901930781155439952032),(1522,74357830281905344559308966),(1523,8892344074404334141599),(1524,8744770122915042140320),(1525,9335137974922786513058),(1526,154487088447541),(1527,1076480171736399992),(1528,9335065932723455115348),(1529,72846082657524157068714144),(1531,1139532216055480440),(1532,175934544551967),(1534,84633367455000697752551444),(1535,125358352932996),(1536,4026966036),(1537,105561169764372),(1538,8892199942722308972713),(1540,9664659465),(1541,12819210398),(1542,139103723774005),(1543,2251609936497372893390938084573223),(1544,1139543212245672124),(1545,2293765),(1546,23623114829),(1547,515045625780947561594479698065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677737,get4 s2677737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c2d68b471605 0x6c655d87e482bf 0x201a0eac1150225 0x66402e812d0162) (w 0x115c4b8805f0906 0x130c1438b9b0a42 0x1d243ee872d0f3a 0x21dc442405d8052)) (q (w 0x19dc31c8843057e 0x22f2096c29d0d02 0x17ec46d8a730656 0xb8c1cf88171086) (w 0x2db431786330c72 0x4b45628a230912 0x4b622b8bdf0382 0xa74096841f0b45))) (q (q (w 0xa439687ed0f3a 0x130c02e877b08ae 0x75401487490fba 0xa43e8808d0226) (w 0x4b613082be80bb 0x7043a4816f0fb9 0x1dec224872d17be 0x6da0b7c1150052)) (q (w 0x4540b7825f0496 0x23402e84490226 0xa1c2e3890882df 0x44c046811502de) (w 0xa402e844908fa 0x15342a5866480bb 0x1ad2046c12b05ea 0x2ada089c4ef09da)))) (q (q (q (w 0x14844ff416f85ea 0x6de42988728333 0x25da0eac8df07a9 0x54427441f388ae) (w 0x11c422084968463 0xaac0ad89f4851b 0x13444b584ce85c7 0x26ec13f82048633)) (q (w 0x2712241ca03137a 0x954071449783ae 0xeea25bc0fb0142 0x13a61a083470cfe) (w 0x13e432144ef8f66 0x16643f282f50946 0x2bf42b2830b0fba 0x3ec1dd80a707f2))) (q (q (w 0x13bc08c87c3066e 0xe742be8341068e 0x110c24c8109092a 0xccc1868a5e89df) (w 0x1adc05580b11222 0x16c3d4856b1122 0x1b843bf83bb15fa 0xd1c08c80290f5a)) (q (w 0x110c2be83410816 0xd241fc440b873a 0x1e9402d833701f6 0x102c1ce84e90dc2) (w 0x125424c810909de 0x16c44843498886 0x440ce45a3816a 0x1594026832703c2))))) (q (q (q (q (w 0x1361a380a707f2 0x1342d1c5a30dc5 0x3f41dd85330a56 0xd1c07080fb01fe) (w 0xd24277840b0682 0x6ec24a84990212 0x15f422185990b3a 0x13419b85a2809b)) (q (w 0x4241a484ef0816 0x13622184950932 0x38c1fc800f064d 0x3e2ce8255096e) (w 0x29c44080a10195 0xf3419b800f0aca 0x1342be8347001f 0x20ca050c4430932))) (q (q (w 0x1b8c3dc805b05ea 0x2bf41db80b50142 0x110c24a839d0afa 0x2fe42ce40a78232) (w 0x1bf42b386b90c72 0x43400781190eda 0xd041a380a70776 0x110c24c84950afa)) (q (w 0x2843e1400f809a 0x1b82007c00f0232 0x38e27480a7882e 0x3ee3b580290ed9) (w 0x1d5420e82831069 0x15f401483c90d66 0x1e4c3d240fd8886 0x15f42ce80fd0df6)))) (q (q (q (w 0x134071810d01f6 0x2842218499092a 0x20d2050cb55001e 0xf24359841d04aa) (w 0x16743d984430afa 0x134221857d0142 0x97c38c400f801e 0x1d54059859d009b)) (q (w 0x1d4a050c4430afa 0x28401480e396aa 0x15f42218b6a8143 0x110c050838301f6) (w 0x1c9c37e40a18afa 0x1dac1c180e281fb 0x15f4050840316d6 0x2242050c00f0886))) (q (q (w 0x16639d86e300b2 0x38e08f81210ac5 0x3fe28582890b41 0x6ee3a981190ea9) (w 0x193212ac05b0dc1 0x1621a4c0290232 0x30c3594059816a 0x1c6c1e384031616)) (q (w 0x5e2205c0150e3a 0x4ac02f89750386 0x13a61c8853a896f 0x16f2277ca5502ed) (w 0x20342d083d709f2 0x4c193452b90da 0xab45dc4533870e 0x96623982588ac7)))))) (q (q (q (q (q (w 0x32a007c46f001d 0x153c4c345a388ea 0x32a2dec5990b5b 0x4c425545f5800e) (w 0x183e08680988263 0x842144c289109d 0x23ba0c9c193032e 0x27a44b6464389be)) (q (w 0x2c9c5374665828e 0x2dd234ec88d0ad6 0x304c06b8219006e 0x177c34e8241048a) (w 0x15ac35c862b143e 0x1a8e4298a608d3b 0x15862aa856107ed 0x1ad617482eb07ed))) (q (q (w 0x21543618b1d126d 0x1b8643780fa8d87 0x35a050c4710141 0x211c59246e784aa) (w 0x20c610a8868900f 0x17544568817100d 0x201e05980d30bae 0x20ce08c80290f4d)) (q (w 0x1e0612389390f01 0x82c20d841909c5 0x61e1238181030e 0x23604685471791) (w 0x6ee3aa80290375 0x49c58981a502e5 0x1abc40686b90c02 0x138e281899e82e7)))) (q (q (q (w 0xd52071c3c701c5 0x19cc236435586b2 0x19ce14e8b5c88db 0x20d6090811b0975) (w 0x211e574830f0659 0x48408d8503097d 0x215628d846c90a7 0xf521bdc37b1145)) (q (w 0xe1c19348658782 0x48408d897e90d3 0x21ae46a87448243 0x23243bc4371205) (w 0x2944357408d8176 0x187c04648858ade 0x42c4df408d8256 0x22261b184988c3f))) (q (q (w 0x66c0c8828f124d 0x66e22084988323 0x13e4481428f88de 0x22f615682409173) (w 0x236e2238441069d 0x2be05780b90b75 0xf7a46fca7b0f3d 0x88c06148ef8806)) (q (w 0x242623988808187 0x2e72491c46f1101 0x2bbc2c54927876e 0x29d249bc27d03d2) (w 0xf8a4a1c4a30992 0xf4a25ac5d1096a 0x1f66436880d0fb2 0x251e1d084330915))))) (q (q (q (q (w 0xba0ccc31d0331 0x172c06b402f8066 0xfe2019c05302ba 0x170a4a7c391072a) (w 0x14c06b45c380be 0x159418e89a692d3 0x25c62238ad692d7 0x25d60d581a50d51)) (q (w 0x132a4bbc05314f5 0xd4c17f497f8c16 0xf5417789a085ff 0x11e4476498787ae) (w 0x91c10581829343 0xf2c05f83e0934f 0x27a614385e4938b 0x9d414e821510e1))) (q (q (w 0x10bc4048af890e3 0xa6446a86089013 0x27fe448876293eb 0xada4d1c9a31415) (w 0x19f4344425384a6 0x55c52289a2856f 0x1a2650586950c56 0x1ad21dec3b50779)) (q (w 0x1a5617280c9018e 0x1a3e315868f11f5 0x19d247dcb511791 0x28aa4d1c3ab0762) (w 0x282e05a8a03855a 0xcc21c9c393178d 0x19ac0474a2d862a 0x28be10c82308cd7)))) (q (q (q (w 0x16a4368868f0d99 0x115c5e088028d1f 0x7e44fe86608d9b 0x6662b281988cc3) (w 0x28de47685051749 0x292a522cbd30915 0x294615680d71656 0x19ca52dc2750e99)) (q (w 0x8341d785390a32 0x210c4888a9b0db2 0x1d5c2b786ad0d6e 0x297e27082ef0e42) (w 0x29d602b80531235 0x2a1620f839d15f1 0x1104548c86f0ea5 0x1d5a4d1c7611346))) (q (q (w 0x268e3b189a3150a 0x1c7a00ec6050039 0x1816156856b1656 0x7dc083807f0049) (w 0x7de22e8604804b 0x662302c0b513fd 0xdf4196419989b6 0x169e22d839f0b4e)) (q (w 0x1c7e22d839f0901 0x1d344ba8bdb095d 0x27fe2b386af101a 0xf4a039c1b900e5) (w 0x1d3205cc0b90f46 0x21242708a5f146a 0x83c3ca41b98ec2 0x19d622386748f2b))))))) (q (q (q (q (q (q (w 0xfaa0d3c1a7095d 0x6e625387650372 0x1d8410684e10a7d 0x1b640dc890309f2) (w 0x1d8c5348a9b0e62 0x1d5c4d1841f05de 0x1bcc0838a5a8373 0x121251ac48508ba)) (q (w 0x1d34398824d13ea 0x81c107820d033a 0x28d434f809b03a6 0xc1c36c802b005a) (w 0x1c443ae874f1536 0x6ac27d89cd05de 0x1d644e689030ec2 0x29f44ff8a5c849b))) (q (q (w 0x2afc049875b020e 0x1d8422e86f30102 0x2be451183a1090a 0x1b64126876507d6) (w 0x1d6454d871f060e 0x1d3c20f89a30372 0x208c40686b90c72 0x1adc33e89110d5e)) (q (w 0xbbc3b187570ade 0x303a049c3c707c2 0x2c6412082450432 0x6e62428455022e) (w 0x24e1e3809307c5 0x2c6452081cb0c11 0xab44bb8aa912ae 0x1ae4315875d0e9e)))) (q (q (q (w 0xf1c35987650ace 0x1d3430f86f30ec6 0x273413a826904fa 0xf1c3b186b30eca) (w 0xf84049841f1346 0x24e1e385d1078e 0x6e63ae874f0371 0x2a4126caa90ec5)) (q (w 0x68c16040938126 0x18e414e869d16c6 0x29fa160c56f0d72 0x305448d83e39426) (w 0x304c06b80530156 0x1ae42ef875d0e9e 0x9342b786b70cfa 0x24c3b184030eae))) (q (q (w 0x93606f8a108127 0xf8c1f5c9691235 0x110433a43e38162 0xb41b583048ba3) (w 0x19d622b89b0805b 0x1dfa34fc0b30ea9 0x1daa3adc7a10052 0x21bc3d349b184ea)) (q (w 0x27fe02f8b6e93eb 0x8ea483c3cd120d 0x1fba145c1450516 0x51409247ef8a32) (w 0x12e647684b8824b 0x28463d981190f85 0x28d617a8b710add 0x296e22084470c7d))))) (q (q (q (q (w 0x205c35c862b09e9 0x1d6c16044f58d5a 0x46401487ad0b0a 0x114450682d694bf) (w 0xfa45ef8aeb03f2 0xa408c871b050e 0x2d3423b86fa941b 0x2fc41d58405093a)) (q (w 0x46408a83e9141a 0x171c37d4a0d8052 0x4640148a0d0216 0x283452f876a941b) (w 0x962506c0290232 0x74c5784259821a 0x246a0c9c1930422 0x138a0e9c0551492))) (q (q (w 0x8462818ba514ae 0x16c405783c11791 0x14c02b85e70bd6 0x2e605c83d89493) (w 0x9cc15e81a50b15 0x240c1ab835a857b 0x2444357882306aa 0x21ca1aac5670d6e)) (q (w 0x295e401835b839a 0x297e22084470d79 0x2fc2429c8530e51 0x3043324a858892) (w 0xf361e689228ccb 0x190a037c2a900dd 0x159434a42a98a9e 0x1a562768b528c87)))) (q (q (q (w 0x16823ecc2f50fb1 0xd1c1cc42338466 0x13440e783188733 0x24f435741cf8a72) (w 0x240c3c284fe8633 0x23340d488f48a73 0x208c35c85c904f2 0x10bc46242798d5e)) (q (w 0x15d4206858c8f0b 0x1ee408c87a891eb 0x1dec437876a9247 0x211613d8844927b) (w 0x946128824f0481 0x2ac62818a0513b5 0x2ade14e8acb0fe5 0x51c0a08bcb039d))) (q (q (w 0x2e944cf84a50aca 0x22244df41cf89b6 0xa43d5488988ea 0x29d430349bf8232) (w 0xcf40768090957f 0x21ca048c5590a9e 0x1ce21bbc37906ee 0xcc21bcc74b0052)) (q (w 0x66a17fc33305fe 0x1464485419b88e2 0x27de4fb82fe9217 0x50420c841b0305) (w 0x19d220cc4e1048e 0x19d62ea85df0d02 0x1fe2562c39f0911 0x11c0f04acb90de)))))) (q (q (q (q (q (w 0x11e26d816709a6 0xb7a0b3c56f0ff1 0xf641ea83bf0782 0x2ba65208aa895af) (w 0x2d9a575c0010581 0x17c4004aef8946 0x6f41b885169003 0x13f45d888cc86e3)) (q (w 0x1892578c823101a 0x2be622b86b70cfa 0x6ea581c45714ad 0x240a586c7630126) (w 0x151c17c4b13883e 0xbcc4d68aae963b 0x26b622b8bc285e7 0x2abe13182190d0d))) (q (q (w 0x2c8e40c88171751 0x2ed2103c2070db9 0x1b7634d833b09fe 0x1d32592c9751199) (w 0x2ae434a4b27925a 0xee255cc71f139a 0x2f2402b8a490a8e 0x21bc3b14a4981b2)) (q (w 0x1d9415c8b26969b 0x2c9e04987630376 0x10cc24083570b11 0x1b7630586dc96a3) (w 0x1cc43a9805f0c09 0x208c43688088c0b 0x116c0dc876296a7 0x1d8c3a9842f15ea)))) (q (q (q (w 0x2bd63f088e08373 0x45c470815702e5 0x121e21b848682e7 0x2d9e470830d07e5) (w 0x249457c8b510f7e 0x15cc3aa84571606 0x205c421867d0126 0x1abc35686b71046)) (q (w 0x1d5c3a7875d0ad6 0x1d9430287310ec6 0x1d8a302c605161a 0x202408b472b8e56) (w 0x6ac436874f0eba 0x15ac35788231206 0x1d8c2b98785085e 0x1cae395845b08aa))) (q (q (w 0x19f435c862b0371 0x208c48181ab0d6e 0x2314049856b0d5e 0x1d4c5a987630ae6) (w 0x1d5c049856b0d5e 0x86c16f41b98ec6 0x2d5c122824102ba 0x1d7448b83d305de)) (q (w 0x18ac51487650ea6 0x1c7c357886d0d72 0x210c2bc86b70cfa 0x1d5c049856b0d5a) (w 0x36a0dcc1b90ec6 0x1d6442484e11232 0x36e30287610eae 0x1f6457981a90bd1))))) (q (q (q (q (w 0x5b43ae80db146a 0xa9443687630c0a 0x1cac14e874d0556 0x1adc33e81b90eae) (w 0x24c3a9856b0d5e 0x24c3a984310ec6 0x19f424340db8eae 0x6ec3b285670d6e)) (q (w 0x1d8c3ab80db0eaa 0x24944e888e1073e 0x208c421867d16a2 0x1ab435b8af90556) (w 0x1d742b389d70d5e 0x1d942b984570e9e 0x36c3aa87630376 0x6f44f640db8eae))) (q (q (w 0x18e414e8b268373 0x1d8c3a6856b0d72 0x5aa0dec7631522 0x2d343a944878086) (w 0xf0c57a45e98126 0x21cc4e88a5706a2 0x11445ee83ef07e6 0x210c379810b0936)) (q (w 0x1d943568b4f102e 0x17a43aa81bb0ad2 0x36c0de874f0eba 0x177c59041bb8ec6) (w 0x105c36c45e98d72 0x1d8c06d81bb076e 0xb7c0ae88e08377 0x11ac23183d305e2)))) (q (q (q (w 0x16ac2d481cb0a96 0x210c4ab8a1f0482 0x1abc356862b10da 0xab4595856b0d72) (w 0x6ec20f874f0eba 0x2b5a16fc7630ea6 0x1abc2ef886d1302 0xdcc05a856d0d72)) (q (w 0x107c06d875d12b6 0xf4e3b187530376 0x82c29d87ef05ad 0x26f4481824909f2) (w 0x2314357825f1046 0xf4c3b285730ad6 0x1c4416f86f30216 0x268c20f80db037a))) (q (q (w 0x14fa16fc7630376 0x924106808102fa 0x240c4de86d909f2 0x177c411810b1642) (w 0x1ae4357825f0de6 0x15cc2b588c50b8e 0x11242e887550eca 0x107c4d182df0126)) (q (w 0x6f43b187110376 0x26bc0b8409381b6 0x36e35c862b0d5a 0x812049c0930ec1) (w 0x82c14386610f36 0x6f60e8859a8377 0x1a7a0e8c9390125 0xb7e12f87190446)))))))) (q (q (q (q (q (q (q (w 0x13921e9cb290da9 0x2f8429e838f09b2 0x2f8c56381df0756 0x153c2be81f9123e) (w 0x2f345ef87890a12 0x11245888383113e 0x77e4ac82870e3a 0x6ba26cc43d1441)) (q (w 0x2ec409381e900d6 0x2b1a035c80d09fa 0x24a093c4430896 0x7a616f81af850e) (w 0x2cba16fc3591255 0x1c7449c80930d3e 0x27ec3f3435984be 0x2ce43fb45d18052))) (q (q (w 0xfa44e184570fa6 0x1e02302c0290e5e 0x1a7e014872f1556 0x2dcc01e8c130be5) (w 0x5b43d083f302e2 0x70430288170986 0x1ae435685df0d3e 0x2e0201ec0290ada)) (q (w 0x174206dc56d01b6 0x2fc553403d807a 0x17ce534874a8ba3 0x18161e689090025) (w 0x1a7e25284db136d 0x1ea2147c403051d 0x20fc34346d990de 0x28ba379cb4708ae)))) (q (q (q (w 0x2cf4327421b8436 0x2b2c3da4711938a 0xa1c0dd82da8e33 0x1cc6262808e8e57) (w 0x2b421eac42f07a9 0x25044b3474d8166 0x22b4422474f908a 0x5ae0eb816a8ea7)) (q (w 0x257a2d7c5af0da9 0x1d4c2eb47558a96 0x150c4804753842a 0x1ec23abc4571602) (w 0x13623acc0290232 0x1d643fb44d9855a 0xdb61b685168eb3 0x247202cc0590f49))) (q (q (w 0x107c44245178176 0x1d86107860e8ebb 0x24a3a8c27b0ea1 0x198429f46158c2a) (w 0x17ca3b1c4db0a06 0xf63e28719007a 0x17ce29d8519162d 0x1eda3b2c9bf0f75)) (q (w 0x2dcc0e947819066 0x175c20f852a8f13 0x182a295c0d9114e 0x10f4454427384e6) (w 0xee01d80928f37 0x17c3cd47bf811a 0x1aae13786aa8f37 0x1fbe10f80bf0475))))) (q (q (q (q (w 0x2aba404c453132d 0x41c0824295852a 0x90410d8244907f 0x171c37a421b8002) (w 0x11741568900908b 0x2cb4117859e9093 0x8be2be84450792 0x22a622b85ef121d)) (q (w 0x1d5a19cc00d0671 0x9d43a54901853a 0x2f1428c8ab69213 0x243e2b9829d04ea) (w 0x237248cc5df1335 0xbe51e80c1005e 0x23763b581190ed9 0x247617a80b51491))) (q (q (w 0x2c5219cc0130671 0x34a229c453084a 0x3ae31785d501d6 0x1b5248fc10b1111) (w 0x186c597492b92fa 0x162e059827b0b16 0x32606380c90c9d 0xa8a30dc20715d9)) (q (w 0xf7a151c6d71296 0x4cc2a6493991da 0x144c481413385fa 0xb645f582d48a27) (w 0x2c44b48a8085ab 0x2bb403349419552 0x140c272494b8132 0x24343a5853b0a7a)))) (q (q (q (w 0x252c08386f108ba 0xe4c18f8391070e 0xed42994391841e 0x41c082809908f2) (w 0x11402581f70de2 0xa8c1078391064e 0x19f4488830b0726 0xde2025c56f0d6e)) (q (w 0x1cec35f886f121a 0x1afe2b786b70cfa 0x177c244839f1281 0x19f460a8a230d72) (w 0x2b62244c56f0d6e 0x41c50f809914ea 0x122422e8a130de2 0xe441498327008a))) (q (q (w 0x1cd435f8c150096 0x19f435c862b0e86 0x2444151820f0726 0x1d24185856f0d6e) (w 0x21bc39c404b8e8e 0x1e145618884864f 0x11542b9842f06aa 0x844334439188b6)) (q (w 0x1cfc26d83910e96 0xf443a487430e6a 0x11fc05c43918e8e 0x248419680530742) (w 0x1d0c22d839105ea 0x1adc48886af10da 0x2f2205cc7490ade 0xe7c1d087a31502)))))) (q (q (q (q (q (w 0x248450b832d00a6 0x24a21c8c2f50d22 0x1d2c43988850a32 0x10c4240839d0ec6) (w 0x2e41c8873f09b6 0x1d0c39a8747041e 0x210c357886d0e1e 0x12c151867d0d5a)) (q (w 0xc2c2b786b71222 0x73455c40b98e92 0xe4622a857910e6 0xe4e3a18735022d) (w 0x2c6447081cb0489 0xe4435c862b0726 0x1d0c35688430986 0x22144e681ab0e6a))) (q (q (w 0x1adc33e871f06aa 0x12c3a4830b0ade 0xb5414382488723 0x65c1c9c2b317c6) (w 0xc7447187470e6e 0xe443a583790e76 0x1c3c54e86f1020e 0x244402582a30cfa)) (q (w 0x1d24185856f0d6e 0xe4a025c0b90e72 0x1bc205cc197020e 0x1d1c39b80b903ee) (w 0x244420f82a30e1e 0x1d2c3a4856f0d6e 0x12c21b804b0616 0x2e659287448097)))) (q (q (q (w 0x1b2a151c86f06f1 0xec445d437988e6 0x140c4768ba48723 0x11fe23d863e8727) (w 0x209210fc21f0125 0x1eb2240c5750846 0xe62244c7f10052 0x11dc11d849d070e)) (q (w 0x287405487150246 0x186450680f703c6 0xa1c20282d700be 0x1e0408a80a10216) (w 0x1ae42ef862b07d2 0x205c4218b4b0df6 0x21bc014856f0d5a 0x53417c87a8850f))) (q (q (w 0x134c3d884c309b6 0x151c1858519029e 0x27541f9887502e2 0x21bc2c2875b0052) (w 0xa1c4218457102e 0x15bc35686af101a 0x5441f68694850f 0x2ddc5448ba71016)) (q (w 0x67c14984c308ae 0x2d2c37d8287109e 0x15bc35688171086 0x67e43780290e36) (w 0x2a427382130515 0x18645068b9f0482 0x213c0cf8781022a 0x2d2c37d82870526))))) (q (q (q (q (w 0xa438d83e902da 0x1ae42ef862b10de 0x15bc3568843102e 0x45441b87b0833f) (w 0x67c1518b4b0df6 0x21bc014871b0b0a 0x15bc3568843102e 0x36e0ab80da822b)) (q (w 0x1a9a0cfc0b304d5 0x4ec049426b8766 0x8d611a80928277 0x24a11cc2390125) (w 0x9fc0494237846e 0xa16142809284ff 0x24a11dc23b0125 0x2fc049423d847a))) (q (q (w 0x3060608092817f 0x24a123c2470125 0x874049413f827e 0xa0e1418092843b) (w 0x24a0a0c1410125 0x51c0494145828a 0x9261118248828f 0x24a110c2230441)) (q (w 0x23c4049428793b2 0xbe64f880928517 0xa421ccc9e70125 0x135c04942918446) (w 0x134e541809287db 0x24a26bc9950125 0x296404944e78f2e 0xe0e1c180928cd3)))) (q (q (q (w 0x24a348c87b0125 0x2e2c04946a795a6 0x1b2e5db80928d7f 0x24a39fc22317b1) (w 0x2ce4049475b92b2 0x1e5e4e580928ec7 0x24a3d1c8e50125 0x2b74049480b963e)) (q (w 0x22ee602809290f7 0x28a41bc8370125 0x8cc04940a38446 0x3be11180ee8467) (w 0x24a0bac1750125 0x2f7c04945118a22 0x1996332809291c7 0x24a0c3c1870125))) (q (q (w 0x88c20544838906 0x23961118b428817 0x24a478c9c50125 0x269c049492193d2) (w 0x229645280929253 0x24a111c2231591 0x73c0494125824a 0x1cae3958092839f)) (q (w 0x24a388c7110125 0x1fbc049403d807a 0x17462e880928fdf 0x24a0ddc1bb0125) (w 0x1a7c04941df83be 0x106620c80928d3f 0x24a117c22f0125 0x1a8c096402f805e))))))) (q (q (q (q (q (q (w 0x1f0a049c29d112a 0x1e9405a812d9552 0x200c1c0846c8d47 0xcca4a0c5730b52) (w 0x2332199c3770fc2 0x252e12f82c913e6 0x1b8a4acc05b12cd 0x1ee24adc10d082e)) (q (w 0x118c10c835d0ebe 0x9042c6841908d6 0x15cc36a88cd100a 0x70415981d70dfa) (w 0x1724411884306b2 0x1ae435786ad0c56 0x97c0f487c50ad6 0x256c16c82db0526))) (q (q (w 0x82c3c1871d0f7a 0x2cc09641e98f82 0x1cec0f4824706b3 0x3dc4f5871483d3) (w 0xa408c86fa81ef 0x1bec08c86fc8833 0x100c1e389388ebf 0x256e01281d09273)) (q (w 0x297a131c26304e5 0xd8c35e427388e6 0x17643c443638822 0x10463178633102e) (w 0x1a045118b6d14e5 0x17542ef86751086 0x20e233ac29904e2 0x19d40e947898156)))) (q (q (q (w 0x1e243ce87ed0822 0x1bec3b1876a8823 0x19d638d82ad053a 0x18e415c89b1057d) (w 0x21523b1c56b0d72 0x137c4ee48398856 0x1ce43d289fb0f56 0xdf45b688e090ab)) (q (w 0xfcc43a815702a2 0x210c0b8867d1012 0x1eb435686b7102e 0x21543d284570efe) (w 0x7241f948098ad6 0x726421881702e2 0x15ac3568b9f0b4a 0xb7c189832e90ab))) (q (q (w 0x45c374849d14ea 0x2b408582430c0e 0x1dac10a801b04f2 0xa94228846508be) (w 0x7241a186750556 0x27ec3d584df173e 0x29a43d38739080a 0x208c48887b11012)) (q (w 0x1abc35686b70c56 0x171c2b586fb0d72 0x15cc3d2877f0f5a 0x1ecc08a87aa8037) (w 0x2e8c11d42798f4a 0x276c55883670ab6 0x1d8a197c1af113e 0x2b3444b4405853a))))) (q (q (q (q (w 0x1dea24ecb111616 0x111c09b467596aa 0x100c4b5846f1486 0x290a09bc77b078e) (w 0x1c4239cc4470882 0x4dc44087390cea 0x15941e3840312d6 0x19d62aa8238826f)) (q (w 0x23ac06a80a90471 0x21b40ea47118ac2 0x151455b41d5915a 0x26f239cc29d0d0e) (w 0x8e2144c2d50512 0xa7434742d58426 0x29a43e1468f82ae 0x120a3d5c73b0ec7))) (q (q (w 0x10dc2e044838216 0x7cc3fc45c184f6 0xf2c1e4833883e7 0x1f8426288e08673) (w 0x5c40478a8710ea 0x10cc21188171086 0x1b3444286ad0556 0xf2622b80010ad6)) (q (w 0xf2e411858f0981 0x163e0a781571269 0x1c2a366cacf0515 0x53c2e548098b8e) (w 0x230c3fc493581a6 0x74e51881d29187 0x210c40b845710e9 0x23344ba897e90eb)))) (q (q (q (w 0x1cd43a18909118a 0x1abc41185730b0a 0xafc14b829f0ad6 0x18e42c284651212) (w 0xa5e151856b0d72 0xafc35788230171 0x2e62b586b90c72 0x1d0c13a87690c96)) (q (w 0x2dcc35c85df0e6a 0xa8c2b586ad102e 0x257e59086d69213 0xedc16c894b05ad) (w 0xa4c4af820f021a 0x1ccc43988030a32 0x177c486873d1212 0x210c35788230d72))) (q (q (w 0x15ac35b867d0d5a 0x293406949098546 0x252e52d8403078e 0x164c06b81c5157d) (w 0x107c2bb8257130a 0x1b5c12c83e10e66 0x1cd43a18b210156 0x208c35c85df0c72)) (q (w 0x1acc3a5856f0d5e 0x34c20183c70152 0x252c2b786b90bbe 0x15de2b786b90bbe) (w 0x1cec3a382971211 0x1a5214bc7330aee 0xa4c58c82450396 0x257c13e846501f2)))))) (q (q (q (q (q (w 0x97c2ef87471212 0x15ac35c862b04a2 0x15dc39d89fb0546 0x9f40a54251852e) (w 0xa9c1e283f30626 0x28245c68469055e 0x1cd43a182510de2 0x210c40b86b90bbe)) (q (w 0x1cec151856b0d5a 0xabc5b3414b8aee 0x11844c88b5b08d2 0x265c47042519412) (w 0x126c1db895e854f 0x177c484841f08a2 0xd7412881490d72 0x1d0c39a8843119a))) (q (q (w 0x163435688170572 0x208c14b85730296 0x1cec151856b0d5e 0x1cf20a4c7470aee) (w 0x18920a5c1491156 0xd6c2bc425188aa 0x1a6456085b511aa 0x161c27f871f0d2e)) (q (w 0xa8e23c847e852f 0x2041d7804b0735 0xa8c0a4873d0c7e 0x2242025c14b0e76) (w 0x25dc53a891b0162 0x284c0d58117143e 0x305448188c50e3e 0x1d0c21b890d1446)))) (q (q (q (w 0x1ae431585730e6a 0x1cf42b586b70cfa 0x2ab454d414b8292 0x1ac40a542a38ade) (w 0x1d1c12482888297 0x256436b81070e1e 0x1e3402542af8de2 0x1854209844d0ae2)) (q (w 0xac442782b301fe 0x6bc38780f90526 0xabc4af814b0e96 0x210c0fb86f10e8e) (w 0x15ac35c86ad0bbe 0x52439e814b0e96 0x12c57587328097 0x1d2419387490e86))) (q (q (w 0x93c0d582968097 0x1e14217888516a2 0x24a0a4c5731006 0x210c27940938c96) (w 0xbc41d0832c8297 0x204c2a58986852f 0x24429940bd817a 0x2462ac83f7092a)) (q (w 0x2b0443e83810699 0x29540e187ae855f 0xac6497823a8387 0x16c2178c0a90475) (w 0xa5c2f383350072 0xf0452e81350ba6 0x1f6448b81ab003e 0x21b450b85bf0e3e))))) (q (q (q (q (w 0x17b45d784ae803f 0xe6216842114ba 0x15c42a08b050b3d 0x69e0d581a6826b) (w 0x171401c869711f5 0x107c21681350b4e 0x69c12f8a170b0a 0xe400f83d88073)) (q (w 0x7e406886d0b0a 0xe64368bad0fb1 0x12b452e85410b4d 0x29742544135895e) (w 0xf5c2a185470b4e 0xe42168135044a 0x20342c281a7003e 0x2d8200fc86d142e))) (q (q (w 0x1c5201cc7e106ee 0x112c2218ad706e6 0x28142cd4135883e 0x214c427850f028a) (w 0x2e5402541a7835e 0xf4408c86a2844b 0x2600485f4852f 0x163a193c25f1801)) (q (w 0x7840f8804b0ada 0x206435b8243029e 0x20742ea85dd0526 0x1ca4196c19d01a6) (w 0x12cc44f850f0afe 0xe3c1938b110b3a 0x112410a8397072a 0x143c2bf832c869b)))) (q (q (q (w 0x854588859d0966 0x782196c7290892 0xb1416689fd126a 0xe1c3948215065a) (w 0x12541d5838d0716 0x2a422489eb069a 0x1564193859c858b 0xcf405482c512a2)) (q (w 0x97c59a42c58892 0xb141f085590b3a 0xab442d42c58892 0x11f4059881d1552) (w 0x30244d943278572 0x2cec24d839d1372 0x1f941888b450e16 0xd1c19e87c3181a))) (q (q (w 0xc9c16284030892 0xc9e23b8384858b 0xb160598aa90589 0xb40bd81b90981) (w 0x25c307817d15da 0x5ee1d680810412 0xcc2eb886d0269 0x2ec3f6821512b2)) (q (w 0x140c03781bc8067 0x1cb412487f50756 0x216c14487f4826b 0x1ecc39689450e16) (w 0xb1415c847d026a 0x82c3fa41358fba 0x107c5f087f482fb 0x2ec311886d07b2))))))))) (q (q (q (q (q (q (q (q (w 0x2e3c16b41bd85ea 0x11f442d81bd13fa 0x12c396817d0572 0x28443d98473011a) (w 0x289a196c135058a 0xcb429381630566 0x234025870b02fa 0x5f609a82c50f66)) (q (w 0x3cc08180c701cd 0xb5c14089fd010e 0x1682043c473068e 0xb240d986ed0066) (w 0xcf4043820b0412 0x11f442d8a11094e 0x1cb438583a30572 0xb143d9808d0096))) (q (q (w 0xce0be87e5026a 0x2b5c28c814b0cbd 0x2f84285841f0a76 0x2b9c3fa83730756) (w 0x8fc50f815b02ba 0xcc149884f058e 0x128c2a68133025e 0xe8c0de817d0fca)) (q (w 0x11f4000870b10b6 0x1fb439682150572 0xbd405d8a1108e6 0xb143d9808d0096) (w 0xb143d98945026a 0x21c10587b08067 0x21e38d88410526 0x15b435c862b058a)))) (q (q (q (w 0x1a8a046c10b0066 0xcc162808d13f6 0x1ae43158086811b 0x9e408580330ada) (w 0x21e16286fb011a 0x854043874d0095 0xcc2b686b90b92 0x15b435c862b0daa)) (q (w 0xf4c01940878066 0x27240bd8248811b 0x9544b340e78216 0x1c6c36f825f01ce) (w 0x15b435c85df0166 0x21c3d4808d0df6 0x21e01982c5042a 0x21c046c0bb1551))) (q (q (w 0x88448340338066 0x4643d94087866e 0x15f447680a281cf 0x227c57e85570ab2) (w 0x2a14073805d0a06 0x28e01987c30232 0x20c411489330c2d 0x213c16b80b304be)) (q (w 0xc442e3870b10b6 0xae423e872d0fca 0x3fc051820b042a 0x30340198119150a) (w 0x11bc35e40a38f86 0x40e4a287b281e7 0x4ce12f8bed12b1 0x213c19282d70dda))))) (q (q (q (q (w 0x2df407f872d08ea 0x4d605187b30066 0x4d4144820b0491 0x11f4081870b10b6) (w 0x16f209ac72d0572 0x1424531853b15ee 0x1af411188e50bc2 0x1cdc00786b303f2)) (q (w 0x4d458583c70806 0x28c019872d16fa 0x5400880ca8147 0x133429185bd13fa) (w 0xb34531853b09ca 0x16841d8891f093e 0x168209ac44b0a12 0x172422585091226))) (q (q (w 0x52e051856d0d72 0x6fc05086d50df5 0x5be0b787d682b7 0x52c0ad808d0145) (w 0xcc2b686b90c56 0x5c061414b8146 0x100c14786b312e2 0x1cfa0bdcb0b078e)) (q (w 0x674032853b03b6 0x254409a8bff15ca 0xb2c16682230816 0x3c07789270502) (w 0x100c24e817b0d66 0xd6444b8b0b078e 0xf44224802901fe 0x28e01980a30296)))) (q (q (q (w 0x2a438a804d11f9 0xf1c20186b3001e 0xd640518033112e 0x28c3fa404d8052) (w 0x40c42d404d809a 0x1c2a077c2b908fa 0x612081c04d0206 0x18c043814f0962)) (q (w 0x294c1fa82430286 0x92430b81051032 0x213c4dd881500fe 0x2d942cc825f13fa) (w 0x12643d982150b3a 0x126c1dd82030afa 0x11d402680ef16fa 0xcc38a833701c2))) (q (q (w 0x119c05187290206 0x28c5be87150afa 0x4cc2d040878066 0x21c1d983650dda) (w 0x11d45be87b30936 0x13401980ef0206 0x112c5f485a0810f 0x23604680868147)) (q (w 0x11d4051825f0d25 0x56c36a86fb0216 0x15b435c862b011a 0xce0268033010e) (w 0x27ec5084087852e 0xcc04387a504f2 0x25bc0254033809a 0x1d6c08686e6809b)))))) (q (q (q (q (q (w 0xcc3d98a8f009a 0x21e02e87c0809b 0x100c3ad8b110a1e 0x15f40d7810b01ee) (w 0x23601984490706 0x11dc38a850d010d 0x213c16b83e70326 0x1ca407b8403011a)) (q (w 0xe0c2be81af1622 0xcc085875b0892 0x227c02e81de810f 0x42c3ad8087093a) (w 0x21e2248033035e 0x1f0a046c05d0f55 0x26643f240a383d2 0x28c014870b1812))) (q (q (w 0xaa408687970152 0x5b40ba875b048e 0x127407f889f011a 0x11241c181af0572) (w 0x23602680870066 0x302406884691495 0xa4c09680290e16 0x4343cb82d30152)) (q (w 0x6bc3ad82470836 0x11241c1857f0ae2 0x1ca402680870066 0xa440440d1811a) (w 0x21c068804b0ec6 0x18141734087809a 0x2c2c20188fd11e2 0x2343948087112e)))) (q (q (q (w 0x11241c1854f0ab2 0x13601981af009a 0x153c239896b0121 0xbd429540878ab2) (w 0x21bc3fa408d8fba 0x16b2068c04d0123 0xd3c17486b50b46 0x1424302800d002e)) (q (w 0x153c2ac808701a2 0xcc0d783830b42 0x21bc5be4087801e 0x346043804d08e6) (w 0x5c1a780cb170d 0x8ea077c013001a 0xd14062811f0236 0x14f44ed84e481ef))) (q (q (w 0x40e1fd894f0a9e 0x4b64ed8a950b35 0x153c2ca84e907ed 0x8ec12382cf025a) (w 0x87c1e781af046e 0x40c16784e68267 0x6bc1fd854f13b6 0x22ec1498a2a8207)) (q (w 0x4cc054809d0206 0xcc0d783cf12d6 0x27041d5841f009a 0x21c22580d101de) (w 0x91c096409d801e 0xc7c2b082370476 0x27406280f701da 0x1341e88033035e))))) (q (q (q (q (w 0x21c22580d101de 0xb3c0dd409d801e 0xa1c0b58186818b 0x139412388bb027e) (w 0x31429e853b0a06 0x241fc894f063a 0x270404e800b000e 0x6bc06880ef0756)) (q (w 0x21c225800f0066 0x12c1ff8b7c8013 0x24085875b1382 0x26043804d0066) (w 0x242043ca0b0e15 0x2692004c04d0012 0x2aa460487dd05ea 0x2a42ad82350246))) (q (q (w 0x123c3cb83831016 0x6bc3ad8247021a 0x246004804d0066 0x17c0d780b50119) (w 0x6bc0bf408d8096 0x294c043409d8066 0x165420084bf028e 0x21e20f85570ab2)) (q (w 0x21a062c9db0fe9 0x2ac2043c0c50a9e 0x1f942e187f50246 0xf641778087063a) (w 0x27420f848d16fa 0x175c2ed886d0bfa 0x17c00481af01b2 0x134048808d0096)))) (q (q (q (w 0x2602680b50066 0x2404880b50449 0x260268297009a 0x218c01a8a6f013d) (w 0x1afc054879f12c2 0x8417784d30fde 0x152425584a90246 0x15640008a1f0482)) (q (w 0x6d2019c7ed0b3a 0xafc44a8a5500a6 0x18bc36880d301ae 0x18a440c862b0bba) (w 0x6d2026c29d0002 0x2254069896914c2 0x18e42ef8843057e 0xa74000868b0d06))) (q (q (w 0x1f7414e804d0066 0x15c401487ed0ef6 0xb043e140338b3a 0x13e401987bd0eda) (w 0x2400084491622 0x448e87a48067 0x203443686b90bbe 0x24a026c56d0d5e)) (q (w 0x122406989770156 0x18ac2ef804d0232 0x28442b686b90c72 0x401988dd1246) (w 0xce0b680090b0a 0x424135899d0f61 0x29ec05380a1009e 0x1c6c393828b0ebe))))))) (q (q (q (q (q (q (w 0x97c004802901f6 0x119428f404d8232 0xa7441687390d0a 0x97c396828b0382) (w 0x290435088171032 0x18cc5c985d901a6 0x97c00088c90c5e 0x1343bd8033009a)) (q (w 0x1f0a026c0330012 0x24026876d16c6 0x2cdc019c03304be 0x1b82026c0090ef6) (w 0x1ae431580090bc6 0xce019804d0ada 0x1a942ce88fd1721 0x1743e1404d8892))) (q (q (w 0x12a029c0331422 0xcc029808794d2 0x46414e80fa8067 0x1bc542408d8012) (w 0x97c3d8889f13b6 0x1ae431c808d057e 0x3ec534804b0ade 0x46401980090052)) (q (w 0x18c030879e811b 0xea400e40918096 0x11941bf401d8ca2 0x210c40b83770a36) (w 0x2763aa8b308127 0x27e02f898d0b85 0x15aa050c04f01ad 0x222c42f40a78632)))) (q (q (q (w 0x1c9c37e81090dc6 0x316224889f04be 0x1bf45f38bf3158d 0x15c42be85ab0542) (w 0x15ac356884315fa 0x3463e180090eda 0x14ec05e85250515 0x1abc0f185c910da)) (q (w 0xeac2b586a90d72 0x243b6871d024e 0x3b63e1825f0a06 0x2f9c0f18a010df9) (w 0x1f0c004876d0252 0x114406840ef8a06 0x3bc56383b10936 0x1e940768afd0afa))) (q (q (w 0x1bf436088ae81a3 0x15f45ca87270152 0x11243908afd0096 0x1f0c004876d01a2) (w 0x7543d140d184be 0x2d42b580590d5e 0x107c12f871d0212 0x1f0c22487a5024e)) (q (w 0x1f0c004876d01fa 0x1db2076c0d104be 0x3be3e180091136 0x1db439080c50095) (w 0x2b1a062c7c30012 0x1bc2708bcf14c6 0x3bc37e810900b2 0x2bf42be857f018a))))) (q (q (q (q (w 0x1f0c38e80d101da 0x1f0c0848058818b 0x25c016812481a3 0x63c0408207033a) (w 0x172443680bd00b2 0x3442b586b90d5e 0x113c004876d0e3a 0x1bc1d585570896)) (q (w 0x1e944ed889f024e 0x1f0c28180c51622 0xa8407285f2805b 0x15c41d5802d0dfa) (w 0x31444f89db024e 0x1f0c004876d0a06 0x98c52a8aa2805b 0x944301833b0172))) (q (q (w 0x1ae431c8573074a 0x1adc33e86ad1086 0x62c02540598ad6 0x25e0d7823680df) (w 0x12a05ccb410db9 0x208437c40bd8282 0x34610f8238818b 0x21e2072cb490031)) (q (w 0x25ea076c2f5074e 0x151447b40ef82a2 0x3de15f86870c62 0x15cc38584371091) (w 0xc2c0a7896481fb 0x2dea081c4cf09a2 0x1a52092c47b08f2 0x22dc093c7f30702)))) (q (q (q (w 0x10dc47941298a8a 0x11bc239834e825b 0x32c30f824a8267 0xc0409983f90e22) (w 0x32e54c804b0806 0x4d6025805f11bd 0x29ac493839511b5 0x16c19a41418f2a)) (q (w 0x249c24a8019073a 0x233420f82750c9e 0x100c41a84f90b12 0xb9c1778133060a) (w 0x208c09086550ae6 0x15b435b89110d5e 0x2854329879f05ce 0x48654c82ed0caa))) (q (q (w 0x2444207839d0195 0x1ae435b830b0bbe 0x1964177856713fe 0x136c270804b00be) (w 0x19543cf82e70242 0xf5c1df83a88197 0xcc41ba80b513f2 0x177c4368911081e)) (q (w 0xd4435c86af0d6e 0x32c32683050ada 0x484270804b00be 0xb7431686550f3e) (w 0x2942065c47d05de 0x6437c845100b6 0x19540a0891f092a 0x1c4a090c4470806)))))) (q (q (q (q (q (w 0xb9c3cf8121014a 0x2ffc184830715ca 0x1c943cf41218196 0x2412f8713053a) (w 0x100c090872f009a 0x13617380cb0612 0x222029c02900a5 0x193c14984510216)) (q (w 0x137c1a18b9f0392 0x19544fd80cd0e46 0x1ab409a8657032a 0x1e7c5a785670dde) (w 0x14c32983670682 0xc04173804d0cae 0x196418889fe80a7 0x138426d879f0096))) (q (q (w 0x1d3a044c2ef0caa 0x24a40c28215009e 0x47454c81350416 0x194c044865505ce) (w 0xc1c02686570012 0x14c18340cb80a6 0x20d441188ce80a7 0x15ac13a80890d5e)) (q (w 0xb9c38983490ca6 0x32c02686570e5a 0x1cb2026c05305ce 0xb9c026864d10de) (w 0x14e47f803a809b 0x1a5c22a8a8b0b69 0x122a044c50114ba 0x29dc044835706ba)))) (q (q (q (w 0x12c5aa81751286 0x2bbc44c80530352 0xb7431686590946 0x203435c863905de) (w 0x1ab4421868d0d5e 0x19042b586b70cfa 0xb9c397804d0cba 0x137c35d804a8113)) (q (w 0x23f41de825f035e 0x2382065c2ef041e 0x22342d4857914aa 0x640658713053a) (w 0x15c415185a706a2 0x130c2b280e3060e 0xb7431686550112 0x1ab442186af05de))) (q (q (w 0x19042b586b71222 0x13432e86570612 0xcc2044c2e70e5e 0x27fc488804b1262) (w 0xa8c18586b70032 0xbb432a84d50ade 0xb9c08e8a9905de 0x2992065c04d0cba)) (q (w 0x85c25b86ab0356 0x203435d8a39095e 0x1abc09586010b92 0x15b401d82a30d72) (w 0x159406584df0096 0x195c177862d0caa 0x13432e80890c82 0x173447a8480819b))))) (q (q (q (q (w 0x9d435481ed0c22 0x208c35c86391286 0x159c356868d0d5e 0x26c0278a7a81c7) (w 0x38c32780c5020e 0x6a442182dd0c5a 0x203453e84fb1132 0x1a344238bff0d5e)) (q (w 0xc1c1b584a30d5a 0xbbc54d8019041a 0x19642b386b71222 0x12c026865d0c82) (w 0x1abc40680530caa 0x22406686590ace 0x1904026865d05de 0x29ca029c2e70e5a))) (q (q (w 0x15cc22b8a9304a2 0x2260d281c509f6 0x1c4c355824b0321 0x1abc40686b90b92) (w 0x22a062c16d0ad6 0x83c04d8095020e 0x1e7c1518019018a 0x19c19e836b0ca6)) (q (w 0x5b41838bff00ba 0xb9c0ca82ef0caa 0xc24320804d0cba 0x304c587408b80a6) (w 0x17ba062c45908c2 0xcc4188872309be 0x1bbc083809b009e 0xb9c16e862d018a)))) (q (q (q (w 0x1ab440b86b90bbe 0x1954045804b0416 0xdac1a88b7f17fe 0x24441778a9b0032) (w 0x13432e85670d6e 0x1b0a045c053060e 0x9d412b86a90112 0x210c33e808b0e26)) (q (w 0x194c2b386ad0d6e 0xbbc16e862d0052 0x1974184864105ce 0xb9c3968053009a) (w 0x15941e4865680a7 0x136c4cf80cb09f2 0x19740298a990caa 0xad2044c79f009a))) (q (q (w 0x2b405b8a75145a 0x97c19d86510476 0x240c46684330846 0x13e4054857309ee) (w 0x210c3578823023e 0x159c35b89110d5a 0x19743cf80890cb2 0xbbc54c82e7009a)) (q (w 0x1972045c62d05ba 0x97c4e6804d086e 0xb9c08f8a990476 0x15d429c40c58f3e) (w 0xad434d833b0846 0xe8406280ad016e 0x27fc207830f062a 0x22c41a84e10096)))))))) (q (q (q (q (q (q (w 0x195405480890cb2 0x208c17782dd0c5a 0x159c35b89110d5e 0x129c3cf804d0cba) (w 0x2ff2044c2e700a6 0x2e5402584e1041a 0x1e7c08e8a990caa 0x14c1738a9b0032)) (q (w 0x224026865d05de 0x1ae435b85df1222 0x21a026c79f0ace 0x1954026872f107a) (w 0x14c1738a9905da 0x18b4575404d8f3e 0x226396871300a7 0x5d4045cb550f3d))) (q (q (w 0x2b632980890572 0x3642ee89e30f3d 0xec025805f0166 0x12c026885300ba) (w 0x2b438d80090cba 0x1c1a02ec0890ca6 0x244433e82f5003e 0x1abc35686b71086)) (q (w 0x12c0ba879f0ad6 0x18b402e81190f7e 0x134429864105ba 0x224004865d0572) (w 0x22ec043401f8ca6 0x17632981af0caa 0x20dc0d3803b0095 0x21c0fb86f8810f)))) (q (q (q (w 0x13432a8b5500ba 0xa4004865d003e 0xd2c1a286bd0ca6 0x1e7a00fc01f067e) (w 0x7c029c64f00a6 0x17608c8488803f 0x492043c38906c5 0xedc3b0408988ea)) (q (w 0x2de19e8a36815b 0x11a062c109064d 0x2c30d40478a46 0x33628e82e28197) (w 0x2b02071c4ed11c1 0xa74379411d89d6 0x4860e381c2823f 0x24a092c5970d99))) (q (q (w 0x6945604093862e 0x4ce0fe804a8257 0x12a09ac1ff0095 0x4ec02541418402) (w 0x52e0f8804a8277 0x12a0adc20b0095 0x1374025416b89c2 0x5ee26f804a82eb)) (q (w 0x12a0bec2470095 0x7d4025417f841a 0x18e031804a830f 0x12a030c0610095) (w 0x584025413f827e 0x58e0b1804a82c3 0x12a0b2c1650095 0x50c025413d827a))))) (q (q (q (q (w 0x60e0c1804a8287 0x12a0c0c1810095 0x61402541898312 0x5a60b681688097) (w 0x922033c16d00cd 0x21bc326416d82da 0x1a7200fc79f003e 0x239c3fd81858346)) (q (w 0x158c37c418b853a 0x11440a480888323 0x35409182f08293 0x23ac02f85c313a6) (w 0x19f40c881490ac2 0x177c30088231086 0x1ae435786ad0d6e 0xb7431681570ada))) (q (q (w 0x196400f833f05d2 0x19640ab81908293 0x19540b584db0f3e 0x64e589849a8323) (w 0x12fc1db810909f2 0x11d40f581230032 0xbb4204898f0b86 0x6442538149009a)) (q (w 0x1abc41186b90c02 0x1e7c326801f0ada 0x5ac26d865902ae 0x14c40c941958caa) (w 0x42c09184bf09f2 0x193c20485c308ea 0x52402682ed032a 0x18040c884a702d6)))) (q (q (q (w 0x15b435788230d72 0x193400f84db0cb2 0x26a20a4c6550f3e 0x100c32e40c38186) (w 0x240c20f843707be 0x170c09184bf09f2 0x1ae435786011046 0x1e7c32c81490ada)) (q (w 0x134176816b09b6 0x526175801f0caa 0xbb42e181230979 0x15b435c8601009a) (w 0x76c0b441918292 0xbb42b284d5099e 0x19620b4c14905d2 0x12f20b4c1690322))) (q (q (w 0x144c00f4191817a 0x64e41182ed009a 0x13020cac1230a2d 0x1abc41181951172) (w 0x1340c8842f0ade 0x224a0cac01f05da 0x64c20f83e50152 0x1abc25e812305d6)) (q (w 0x193402681910ade 0x64e0a482ed032a 0x85405d827b0dbd 0x64c32e80c30c9a) (w 0x13417681690322 0x2ee3cf8149003e 0x642061c10701c9 0x295403b414982d6)))))) (q (q (q (q (q (w 0x26c1b7807280ef 0x5f4086849b05b6 0xedc027808b00a6 0x17c02d801902fe) (w 0x1be200cc65511be 0x6422884750b9e 0x4a200cc79f003e 0x90412282190396)) (q (w 0x7c06182da80e7 0x5f43cf80190cba 0x2acc32a815b0116 0x7c00c865d086e) (w 0x6e425f40c38f3e 0x46c10781070136 0xec05d80e500ce 0x13432a801f0186))) (q (q (w 0x6432e83e905da 0x122c1ce879f0116 0x10dc2b586b70cfa 0x1e7c00c865d003e) (w 0x2a7c3cf405380a6 0x7c00c865d086e 0x1e7a029c0530df2 0x5f416c406790de)) (q (w 0x1974327810b02b6 0x17bc1a182930df2 0x19540bd8b9f1696 0x1e7c02986570116) (w 0x2c8a05dc843102e 0x2c6c188881710ae 0x2ec32c84a30d1a 0x14c32b856d0d5a)))) (q (q (q (w 0xdc429d40bb8f3e 0x2d441be82a68187 0x115c5818925011e 0x1fac039408f8ae6) (w 0x1ce2b9829d0fe6 0x1524072cae101c5 0x904232845f0396 0xb743c78b5d048a)) (q (w 0x1abc40686b90c56 0x7c2b686ad1086 0x1e7c029865701b6 0xf0c07241298176) (w 0xfcc1f7830d0a8e 0x195c00f82dd0b4a 0x2212072c2ab00a6 0x2a820b4c4fb087e))) (q (q (w 0x6dc0b48b5f11f2 0x4a415582a501ca 0x208c40b80bb01b6 0x1abc3568601101a) (w 0x18b416e856d0d72 0x1e7c0298657003e 0x1d741f240bb8c82 0x13e425e811b05d6)) (q (w 0x19640548ba509b6 0x1ae42ef8abb0c32 0x193405d81490ada 0x1e7c029865700ce) (w 0x195402682ed0116 0x6c3da401f803e 0x1b8408a87648037 0x2db4170404d87d2))))) (q (q (q (w 0x4d4031809a80a7 0x160420e406380e2 0x2bc43285ba80cf 0x2be0be82d28117) (w 0x2ee0a081870339 0x1302072c47301e5 0x23ba079c5050602 0x5fc29f4115878e)) (q (w 0x18742ee89f90dda 0xec43bd826f045a 0x5ac29f411b8152 0x4a61d8850502b6) (w 0x4543e18abb0fea 0x4d63f284470602 0xc0408a81b10f85 0x844fb4141888e))) (w 0x2b8c4c7817902b2 0x17c188866d0bf6 0x10c8e90e82 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1396277519539568659),(2,163422896224259110650398244873),(4,16980385985),(6,119860593524869),(7,1139534415481471191),(9,119860593524871),(11,119860593524883),(12,1013428123457339524),(13,1135024768069607508),(14,446468079699694086255903641457631078924304),(15,9798992004),(16,1042376646607885942259720781865),(17,128450877253388956818538501),(18,62871669760841434258464913),(20,139102516093015),(22,9335137994716412035158),(23,8117540287062052216884),(24,8560320698774942154901),(25,139103523578070),(28,1720443785253085252),(29,1026874047126208553),(30,9298122889581065871412),(31,15827621688108371738631),(35,72846304058972241673969799),(36,999917878961823879),(37,8560081975006121230376),(38,1139477233024032832),(40,153934379515911),(41,58488182004999253497139698105057427460),(42,18790817797),(44,309521583738535046932978999313),(46,68177841971287),(48,79723788034088),(49,7674624745369370665000),(51,8191345281055680061594),(53,126035128835760960305438737),(54,1878069770868858897),(55,8560118009300698333224),(57,115466436694877716251189313),(59,945823066162499755558559875088),(60,62871263855894124295159943),(62,539804728798110070748749037703),(66,128108541542441),(67,122610379268216),(68,1004420928095117408),(69,122416283436329225825599492),(70,1139534415145148503),(71,63478344985992275992566107476788437058),(72,657605269384003624),(73,1860055372493676623),(75,9334921797192131969076),(78,1396166467724517396),(79,56627600588820),(80,2293897),(81,1013427576855248936),(82,8389599297),(83,4612231004565539422268),(86,8892344059556766269576),(87,7121298999746991915048),(91,8892371100950639321293),(92,38094623734685834461668411125522441311427760603180),(93,1085469776657268776),(94,125905154768936),(95,117107988783156),(96,117107988668468),(97,76171219038347235610198157),(98,1013430876330254481),(100,7932964730244871258176),(101,72845455315073572302602373),(102,67077122334767),(104,828752501322965044),(109,66527366406185),(113,33551455035463848864268334),(114,1013432526134935672),(115,14228062295),(117,226505636978750),(118,3726679202636423659537),(119,292768063861153833),(120,423372453188984858),(121,8892375604549931081892),(123,563009331411796028),(124,8892199942722308792465),(125,9335016377178527531072),(126,86869808185441),(127,1139543211641413805),(128,67102467322050530428240014),(129,846844687699090310327307092055),(137,66527634972710),(138,1013430876867567812),(139,32039854985043497655459884),(140,712789),(141,2687561061529489382001395461579500832480886820),(142,32946918338680239438708780),(143,53332152950844),(144,1720571877149515823),(146,5132046386948660105942762339450932),(147,945823066015092444952128765996),(148,8892362091551488745512),(149,269902968788186869195566759985),(150,563017030140821564),(152,13134568224772871004165),(153,106114751766568),(154,69521684250053964425863288),(155,8523409190181766955072),(156,732948758531360015135107252228),(157,95118829191208),(158,125905692565544),(159,90718635196456),(160,69521684250053964425265193),(161,125905155432488),(162,125905692565556),(163,125905155432500),(164,8892362092100639424552),(165,106114751782952),(166,15237470023728966942724),(173,132504104607784),(175,56631359103041),(176,96218475716648),(177,127005338427432),(178,127004801294376),(179,25234997372),(180,68727597736013),(181,132506789388328),(182,12415574057),(183,195728371441749),(184,227055460081702),(185,513164254505402227689227135798521025118249),(186,128108608659496),(189,132506789404712),(190,106115287646248),(191,132503030603816),(192,6789194543930004275240),(193,8560118009300832780328),(194,36573917050359472655409201),(195,132503030849576),(196,8560118009300832550952),(197,11806461201007570853919),(198,51682885484552),(199,72845455396146612939251857),(200,8560320698773867495464),(204,1085494519158989007),(205,8302021240249243664543),(206,102266259734690),(207,1441321209911746605),(215,139101174472756),(218,32038969482772916761436166),(219,68727597809758),(220,15905955972),(228,1860114204955754583),(231,596759038729724023150615363636),(232,869298643609600052),(233,218271849136169),(249,1134973083305304117),(251,8120967199),(257,869296994543485073),(258,1085473625552068770),(264,9335137995816192155860),(269,11437458741348236861444),(270,12550823988),(271,12013690932),(273,10000326709),(275,767554863252559501218871033872),(279,5132058767558347808823805551616052),(280,262463237744544753136515039236),(281,626468994951359377009343496244),(282,846777896962129972),(283,846777896961998900),(284,828760198978109492),(285,846774597487591476),(286,846777896022474804),(294,8080642276071874658451),(297,105016045453470),(300,8302007728900203356305),(301,1108009767241474203),(304,1819512527936528430),(307,1711436585126035507),(312,175926222889001),(313,8302039257396666867832),(315,1819512527668027438),(319,106115557187636),(321,139100906020916),(322,106115557072948),(324,76473450290564717329252511),(325,1139514621251829812),(326,68010158000121807321170079),(327,1013430327111753888),(328,138551150108725),(330,8389140539),(332,175926222905385),(333,170428664791071),(343,519969569536819576361047827610897152852012),(344,841856052795360005665344487476),(346,1842008532686258180),(347,2924897),(350,114859759342613973703311405),(352,66527567560769),(362,828752501322186803),(367,1711436586065436741),(370,69823657410009289765077124),(377,114861087508186733451255816),(380,8449437545956878884916),(383,99143871148965503038455812),(397,138546518958173),(401,74357461301979076927676551),(402,8892344075504718176401),(407,76473450452709699157786676),(409,1720555385951739912),(412,117112150016204),(413,15053020595190753755202),(417,15238055566999353483329),(426,68727597539398),(431,126034501605920164077404172),(432,1044961022799651021),(438,1135037413527888044),(444,8892344074404938571983),(445,2150170653798176453410861072367660),(449,1139548159443738676),(456,9335137992517187469517),(457,76473450461726245939486926),(460,1022420481855488052),(468,262472305868950137102397882384),(476,881501563282706316697627066372),(485,1032512118911036379212284657724),(486,9076811514592278274183),(490,12544348973407935283220),(497,871594416375427372147363979282),(501,1788082988123308036),(502,1026939476591665204),(508,999917878962077846),(510,9076770979996407218326),(511,8120868905),(514,954831848600141889),(520,119990315252230482622423081),(522,1085497268139319472),(523,991249),(524,1139497575264215070),(551,1139543212245352635),(553,6510305367),(566,2150173131189928875084353894891550),(577,72846082535910471099473972),(579,126455515504777),(587,869295894897680544),(590,9335137992516717682876),(602,8597155632980245651604),(604,71335183677961896652873934),(612,1612345298024652847),(613,15053034108739421585474),(619,7121271963854436442164),(620,8389304351),(625,1139543212379906212),(628,8892393607403165769904),(631,115463336795153718053224456),(633,25636487227),(634,207263780380679),(635,1720442134777831503),(640,1639378441399271468),(648,8707894651364685422644),(650,1135039063399170220),(660,131407076245678),(661,76471494521307306263740424),(686,1022438075987951764),(688,999917878962077875),(700,210013231210558),(705,131956831281231),(709,68727664902197),(711,8781695123059001073703),(712,2550390792),(727,68725986730015),(728,1751936540138848260),(729,186923486978116),(730,1751958533056086060),(731,8412688192243149996164),(732,58337681405931764137058449),(733,1823994134176776196),(736,1878069770600226836),(737,162734633459748),(738,14352044320389790793794),(739,712735),(741,18858000422),(743,68727597678623),(744,9298118361792853803060),(748,3449113),(750,3514649),(751,3547417),(752,1139529467276435661),(754,1135039063399170237),(756,3088401),(760,3252519),(766,3481897),(768,3547433),(769,14942340130748496445506),(771,1783483730447679532),(772,1819512527466643500),(773,1842030525603495980),(774,563003286044246078),(778,76473782548131926531915828),(780,18790817812),(784,4161060872),(789,3547447),(796,3547457),(797,752181411314696312),(801,69823657410009289765150852),(802,74357129233564152391516306),(803,3481929),(804,495449291633590334),(805,1824111785142272006),(808,14610298737421724516418),(813,13134536697925339521029),(816,9335137994714264248482),(817,1535796200598241372),(818,8560320691626237272116),(819,3514709),(820,8855306451274407772176),(821,436900847076171846),(823,477902286077402023408285507729),(824,4362567700),(825,210014841978945),(826,1112490274037334068),(829,1711498158918287452),(830,3514721),(831,1139543211574493397),(836,495452590638088233),(838,3383655),(839,549499634591473705),(840,55615199933282455848132660),(842,4095636594410358423596),(847,1085494519158644788),(850,9335043411976606220476),(851,7859209280796557885492),(862,119860593524856),(868,51681409073190),(869,1112492474402897972),(874,20804182047),(876,125358553636964),(884,262474118076930293647676858374),(891,227055460081726),(907,2293909),(908,16913170556),(917,76473450290564717329252404),(920,12618072902607330533415),(923,9335137989766461898914),(930,1819512527936544812),(935,68723033915400),(936,68725315641375),(937,18858614837),(938,50583239548948),(939,53332488675390),(940,131949717823575),(946,1139537163924217958),(948,6308945927),(955,1531292599561445461),(960,1139533865389334624),(964,6308945939),(968,53332622876734),(969,66526292484127),(973,68725181546537),(975,80273342496888),(998,59153161081313119090358125309091921969),(1008,210015110160455),(1015,959370085729984564),(1017,210014909087809),(1022,1396176914292990014),(1023,2892057),(1024,436900847075794964),(1025,210015110283326),(1026,210015110283295),(1027,56630687834165),(1028,10604183639),(1030,3416421),(1031,51682885550100),(1032,51682885550088),(1035,3383639),(1036,3383607),(1037,68916815471344631917691028),(1038,4161183764),(1039,22884458516),(1041,3416445),(1042,4612235510914550038588),(1043,1589839396126687324),(1044,4612235516962065334364),(1045,4612235513113774637133),(1046,27716730945),(1047,53332018856004),(1048,34088887427092),(1049,1139533859148005463),(1052,170159628649101210092318668321037805436958),(1053,51682885648401),(1055,67102504287595721525436558),(1057,3383679),(1058,105563720179776),(1059,13209345994085242626116),(1061,139104798736604),(1062,9297884160865784561694),(1063,869299742987010207),(1064,1612349146651205702),(1066,1044962115264045143),(1068,20771398479259925756917312190813782062),(1069,725145517147291678),(1070,4612235516959917588540),(1072,549499634189058140),(1075,549490835948290108),(1076,126457864577158),(1077,262472608284849956900842233900),(1078,3416405),(1079,991317),(1080,8389140533),(1081,210015110414430),(1082,227056533905495),(1083,208915598770273),(1085,4787215711312250152694669764755508),(1087,68727597736021),(1088,9076798002144061571207),(1089,210015110414398),(1090,68727597793372),(1091,210015110283329),(1092,8302007728900068868255),(1094,66524816064560),(1095,170978420686879),(1096,8120336392),(1098,21475369008),(1099,1139534415213011140),(1102,210014103388211),(1103,1139543212245614780),(1104,139104060145843),(1105,262470492037476332793191841836),(1106,959370087072161844),(1107,414377899525832712),(1108,1044962115532365911),(1110,3416373),(1112,68725986828350),(1113,544989986912116756),(1114,9335137999664684245200),(1118,20804157471),(1119,32039854985043497655115782),(1120,1044962114592628775),(1121,1134973083305025586),(1122,563017031751532604),(1123,1391681012522254396),(1125,68725651284028),(1126,208915598770236),(1128,170428664791078),(1129,226503757905980),(1130,14942340134597927993410),(1131,2398355979150169522184),(1132,9076816018191838306482),(1137,9335137989765186732084),(1138,83023128199221),(1142,1031444175731146949),(1152,53332488675393),(1153,208915598770268),(1154,1531278304836354068),(1157,76171219011325637846204527),(1158,193522435891294),(1159,8560329650440470274056),(1160,3514697),(1162,186923755470933),(1164,29059358728),(1165,1787965337157812228),(1168,8855504620655411175476),(1170,1720443784515035223),(1173,3557023764),(1174,175930249584702),(1179,940923894979775973805952999432),(1180,69219305198682468769243342),(1181,1711436584052219964),(1182,14228652096),(1183,18791604244),(1184,63473172362402495258932434535149191198),(1187,193522435891277),(1188,53332152950832),(1190,436899746758688776),(1192,76472970819351584565772492),(1193,15238055566999353483326),(1194,7121289990348714803263),(1195,20804059167),(1197,515044718680813022298518986804),(1198,8389320789),(1201,170428664692767),(1203,18790916104),(1205,8523409190731657134287),(1206,8560320698775009263749),(1207,2293801),(1208,8892344072205713907872),(1209,8389402689),(1211,991239),(1212,9076811516241478590614),(1216,18790645767),(1217,972895731307806868),(1220,193522435891280),(1221,56629211242504),(1225,1860047126156468294),(1231,1085497268072390820),(1232,69219231389185426411004063),(1237,9076811514592278274246),(1238,68725987008577),(1242,33551491928950896100589612),(1244,1013429776952729720),(1248,8892344072205848141984),(1251,1585335794821480533),(1254,68727597662268),(1255,227057540513823),(1256,66527366463575),(1258,66526762426450),(1263,9076843046387410083975),(1264,153946661453920),(1266,1819512526996881452),(1271,5132046388157991857502107972534434),(1274,123159530381408),(1277,8121016407),(1278,1139516821281816738),(1281,50583239385108),(1283,122112871452837652644347924),(1287,210027525423135),(1288,14363033720),(1290,9335137996365948010660),(1292,8228216242957416915008),(1293,20804255803),(1295,20804255763),(1297,23623114843),(1298,193520556793941),(1305,1612345298024710185),(1309,436900846270316552),(1311,1004420928095117432),(1312,222655533981702),(1314,53332488618004),(1315,1477236208819634217),(1319,208915598639163),(1321,968361341193584760),(1322,210014908588079),(1327,1013431426489106552),(1328,210027525054511),(1331,563016478237376571),(1332,991273),(1334,1697913689065660457),(1335,20804149295),(1336,1878069770868924493),(1338,218257487446025),(1340,1139534415213011092),(1341,991240),(1342,1603340847884836932),(1343,14611406631727425896514),(1348,25636356155),(1350,56630687875113),(1353,1720568579890094159),(1355,175930249584699),(1358,193520556802079),(1362,3514388),(1364,991252),(1370,22951977047),(1371,67077591801916),(1373,6912925737),(1374,72845418376549429549342860),(1378,193520556818511),(1386,9335079442971574632580),(1387,102762605791365006471888902),(1389,72845455265533977341075596),(1391,186925366026322),(1392,1603350193599430733),(1394,130307430326404),(1396,222659225337862),(1397,8121040961),(1400,1878069770869030957),(1405,193520556818449),(1406,1139548160853319900),(1407,8892375604549595537584),(1411,68727597703262),(1412,4612122919274464075836),(1413,1139534415213011077),(1420,68727597809726),(1422,1603336998251470853),(1424,2293777),(1425,227054990180414),(1431,169328817643540),(1432,20804280370),(1433,32988906012692),(1435,532533),(1438,990910679573217413),(1439,8389304385),(1444,68727597703185),(1452,999917878961578119),(1454,210014841978942),(1457,8120705084),(1468,1441187619047604269),(1473,8120721449),(1475,549710667369995814319500083332),(1482,8120508436),(1484,1333122117772058632),(1487,1044962115263848510),(1488,47832916811784),(1490,1085497268072390852),(1493,207263780880446),(1495,10773132750418941878293),(1497,2251609936497299083896645445173292),(1503,51682885287956),(1508,1531279404348096532),(1522,74357830281905344559308966),(1527,1076480171736399992),(1531,1139532216055480440),(1535,125358352932996),(1537,105561169764372),(1540,9664659465),(1541,12819210398),(1542,139103723774005),(1544,1139543212245672124),(1545,2293765),(1546,23623114829),(1547,515045625780947561594479698065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f42cc811b0ff1 0x13042ab855d0246 0xcf4282816b0972 0x4d422383010682) (w 0x255208dc7f50282 0x84c10e82410406 0xd0405b87f4826b 0x1d4c06b411b8236)) (q (w 0x6e437801a8283 0x1dca0acc43f1205 0x173c37f4137826e 0x12940a1896c82f3) (w 0x2cf4472414382ea 0x65618189828327 0x226228808902f1 0x18ac421889d0481))) (q (q (w 0x15a415686b90d5a 0x6960e586e882f3 0x18ac411884300e5 0x1ce35c86af0d5a) (w 0x106020804507f9 0x11614f851d1105 0x214443984c906f5 0x15cc25189b50b52)) (q (w 0x6c61c384e8834f 0x10c0ce813b00dd 0x84444f41b382c2 0x198426d850313de) (w 0xf6c02081808377 0x7c2ce861502c2 0x8d4060855b043a 0x5f43f786cb047a)))) (q (q (q (w 0x2f920dec15b035e 0x166a0dfc17b02c6 0x5c00c41c3835e 0x112c221800d0026) (w 0x716004876a8033 0x13020e3cc111429 0x126a0eac16b017a 0x58403241df86ce)) (q (w 0x4c006801e83d3 0xa44294400d802e 0x32009c2d70a76 0x2704006401792e2) (w 0x100c08588890336 0x7b61878a328337 0x100c4e0828f002d 0x4f4283899e802f))) (q (q (w 0xac0b28064827b 0x2f40a4806f0306 0xac2015c17b094a 0x130425d82ef0abe) (w 0xf520f8c4f902cb 0x10bc43688231276 0x1abc17783ca83eb 0x7c2053c56b014e)) (q (w 0x58c0c441f184be 0x8f20b1c17b030e 0x12f401883691242 0x12940ba80bd0976) (w 0xc48d403182fa 0x87446c40038be2 0x23140d585888313 0x1602d80048357))))) (q (q (q (q (w 0x12a0fcc4450019 0x7a025c0bd02d6 0x2e00a800b0022 0x2bfa008c97715d1) (w 0x13b43f9401582d6 0x146c32441fd89e2 0x320ffc45b073e 0x14dc2ab852506c2)) (q (w 0x5d425d42018a7e 0x66405b86bc8407 0x82623d89a0840f 0x32105c8431105) (w 0x8361c8800f06f2 0x8020c9c19307c1 0x5ac2be8afd0a06 0x2c39b815b15fa))) (q (q (w 0x22b407482288403 0x1b54156862301e2 0x28ea074c0b3042a 0x228c46a8c09073e) (w 0x97c132827701f2 0x18741158229025e 0x2cc3ce87ed154a 0x22b450340f1842a)) (q (w 0x259c1b985d70c06 0x15f42848c090d7a 0x1fb42ce85a101f2 0x1cdc0e080b30f3a) (w 0x3fe00580ff109e 0x2cc07f825f1665 0x1c2c22e80e881ff 0x1dec20f821501fe)))) (q (q (q (w 0x1f4459b8425086a 0x3fe3e8831b0fea 0x24e2097c5650645 0x1c2a0e0c46f08e6) (w 0x3a6228847501d2 0x2e1a108c46b1145 0x2cf41f081930446 0x100c1bc800b078e)) (q (w 0x1fe420f843d0f66 0x2cdc3bd80ff0012 0x3a607f80e90fea 0x27f401280150fb9) (w 0x1bb451180f901e2 0xe741d083a70d02 0x207452285df0556 0x24ac385815b01a6))) (q (q (w 0x207200ac00b0166 0x2cc07480150526 0x140c20a8bf6802b 0x960ad820102d6) (w 0x1f4410a80151185 0x231c59740158fea 0x30241d3894c81e3 0x2cc60140ff8dda)) (q (w 0x121460a886a8327 0x18dc340819f057e 0x175c2ee85df115a 0x540c9419f84da) (w 0x41c0b68288802b 0x2a740cf870b0ef6 0x177c2e086810ff2 0x3fc02f80d90bae)))))) (q (q (q (q (q (w 0x543ce87ed01d2 0x2c05987d10fea 0xd4c22d811c802b 0x16244e3848b144a) (w 0x21b4411868107b2 0x3fe2b985d70bbe 0x2cc074857301e1 0x5400487f904f6)) (q (w 0x297c4dc849e802b 0x4342018259051e 0x5600a877a81d3 0x213a08ec00b0339) (w 0x2c0e8416d8016 0x676005828a8327 0x19ba0cfc00b0409 0x2c17241d18016))) (q (q (w 0x81600586a68403 0x238a10bc00b0e6d 0x2c32142218016 0x89600586608447) (w 0x135a114c00b0e55 0x2c241422b8016 0x4960058124845b 0x4d2123c00b12b5)) (q (w 0x2c05d41358016 0x6ee00581ba8177 0x6ca0dec00b0379 0x2cdc00a400b8016) (w 0x11240e0820c802b 0x4840bb41b38806 0x17c0a0412182a6 0x60c243806e8283)))) (q (q (q (w 0x70617b88a682a7 0x1af2124cc09019d 0x1294101424b8236 0x1f0a128c4f90407) (w 0x2cc22b8015101e 0x543e180090fa2 0xc440f982558ef6 0x95e00a87c30fca)) (q (w 0x107c1db80c50025 0x3c427c8c090526 0x9ec2c5874f1062 0x8543fc85730166) (w 0x1f0c3f28abb02b6 0x1f4442d87f5002a 0x95407a877b04ae 0x543e187e50622))) (q (q (w 0x2c843ff8afa8027 0x1f0c60681f2818b 0x14fa078c013002a 0x162c60484f9076e) (w 0x15cc10a87f50e9e 0x1fe40bd87f502b6 0x543fa87c3181a 0x1f0c60687f90282)) (q (w 0x4c07887d1002a 0x16bc38540138ef6 0x1f0c60687f90026 0x1c2a078c257002a) (w 0x543e180130ea2 0x3c43e880090ff2 0x17845f740138ef6 0x3c633f85370a7e))))) (q (q (q (q (w 0x1f0c60688070fc9 0x21c43fc8013002a 0x38c43940138026 0x38e1d78c16802b) (w 0x1bc25d81330a29 0x8601086328267 0x205c43a873102e1 0x155c50a414188ae)) (q (w 0xed4006417195fa 0x2cc554801283e7 0x2ce3b287e68027 0x1ed210ac0090ed9) (w 0x8543e241c5838a 0x95649f806e842b 0x1f2a05bc0b70019 0x71a12bc4ed124a))) (q (q (w 0x112410641c782d6 0x1f4a12cc403041b 0x3ec3be42639066 0x2354562860284cb) (w 0x19a135cc151446 0x6641c9406784b6 0x7e622681f884b7 0x1e9a10ac2150f6d)) (q (w 0x1743de426d838a 0x21bc01481c484df 0x1db213bc781042a 0x29f213cc7b70146) (w 0x14f213dc2df09f6 0x109c4a0428182b6 0x20400c42878872 0x1ab442183328513)))) (q (q (q (w 0x622145c6b71222 0x23b408e81898026 0x1a7c0cc81bf0292 0x5260098565094a) (w 0x252414e8185023d 0x1fc43d082c0823f 0x1744068801e830b 0x19940c1806f0086)) (q (w 0x5f405e816b02b6 0x6143be87f70026 0x22944ef801e81a3 0x6441b485e50266) (w 0x12940ba82030286 0x4c0be80bd0aca 0x34653480d08267 0x4c2cf83dd0475))) (q (q (w 0x18f453a82fe82eb 0x10042e286510616 0x288c60a80b10156 0x2a9410480c9108e) (w 0x1bd434689110cfa 0x15bc0fb86ad0d6e 0x2d8c3ba87730ede 0x41e383d1094e)) (q (w 0x12842a881490366 0x6bc12f830305de 0x28542ab855f02ea 0x2f428181d502d6) (w 0x7f416041918026 0x15bc104c6ad1086 0x2a92148c001051f 0x6bc0be823d0152))))))) (q (q (q (q (q (q (w 0x1adc05e8779052f 0x3440c880130ade 0x1e0c16041918522 0xa5c07d429f8052) (w 0xf442b386b7053e 0x64413780bd01a2 0x8bc27140d18026 0x4c281856504b6)) (q (w 0x34653480d081f7 0x6f20c8cb830581 0x3443fc41bd8026 0x30541f58650845f) (w 0x210c2ec867d0af2 0x18cc31b80ab0162 0x97c15f86710c5e 0x155c2af81ff02ea))) (q (q (w 0x5240ea8a150fca 0x1fd414e850302d6 0x405e87ed0ef6 0x3040ca41758026) (w 0x3440ba822e832b 0x2f40de87f482eb 0x8bc06881750026 0x1f440d987f482eb)) (q (w 0x5d611780d102ea 0x1dec0d9c05f1315 0x34411780fb0fca 0x75606887f502ea) (w 0x16442008a530e15 0x149429d8157010e 0x144443d8145023a 0x7e42a785570362)))) (q (q (q (w 0x113c0e188a10fca 0x140c07d8225113e 0x4c02f81af078e 0x8bc0ba81d50fea) (w 0x138c3fa408781a2 0x4c05e815f0fca 0x2f40b5817081f7 0x11243fa81458026)) (q (w 0x21c3e180fb0fa2 0x3443bd80d10ff2 0x1d142bd886681f7 0x3643258607036a) (w 0x18e42ef82710532 0x10443c48a7f0d02 0x1e743f684570ed2 0x1dec04387c300be))) (q (q (w 0xb0a0afc0fb01a2 0x136c0f187e50042 0xeac29288b50a76 0x15642be823311da) (w 0x227c57e822104be 0x1e741e884a70a06 0x3ec3bd80870f86 0x1fe40af87d10892)) (q (w 0x3443fa801301a2 0x9601287f48043 0x21ec40080a90969 0x107c2ab855908ae) (w 0x227c0e188a101e2 0x1f440d78503044a 0x943fa80130012 0x1f0c0108009080e))))) (q (q (q (q (w 0x8604380d10ff2 0x960098283089d 0x21e14e88b10041 0x54c037810d03d1) (w 0x56c00b86650306 0x5f405e814902d6 0xe6425d40d18026 0x932078c25f09f2)) (q (w 0x11c405b40fb843e 0x52c0c940b788ee 0x2d6402486cb0302 0x25b2024c0131102) (w 0x27920a3c013028e 0x52e122824102a2 0xaf402c8a6700ed 0x18e4000829d111a))) (q (q (w 0x210c35788230d72 0x1662b9856b0d5a 0x1941ce8107031d 0x54c03781611312) (w 0x5f40ad86650306 0x25dc45f8aa480ef 0x19f40008a23128e 0x546010856b0d6e)) (q (w 0x210c0a881fd0ee9 0x8e20a8c56b0d5a 0x7c0afc21f017e 0x19940c1815302c2) (w 0x5ac0a8817d02b6 0x19a20a8c013017a 0x1643bc817d1692 0x13dc0a887e90e12)))) (q (q (q (w 0x15ac356884303ee 0x4c26180210ae6 0x4160876e82e3 0x31c08241758f96) (w 0x19400f86ff020e 0x5840ec81d712ae 0x60c0a9806f029e 0x5d40be815b0cca)) (q (w 0x1f3c0b580f30112 0x1ae431580bd02e2 0x4c26180210ad6 0x16403b876c8113) (w 0x13dc0b580f30dfa 0x1ef43db87c103ee 0x210c05e84c30112 0x15ac35b867d0d5a))) (q (q (w 0x16600980210ae6 0x210c0a48a9302a1 0x15ac35b867d0d5a 0x1de203bc0210ae6) (w 0x1fa43f18aeb0266 0x164010858500ee 0x1f240a487ce80ef 0x21da03bc05900ee)) (q (w 0x1edc3dd820309f2 0x208c05e805900ee 0x4c010856b0d5e 0x40a0808e80b3) (w 0x210c40b86af1046 0x15ac35b867d0d5a 0x97c2dc802a80ef 0x5b4466817d02b6)))))) (q (q (q (q (q (w 0xd0c09e84f90ede 0x5ac4fd87c90406 0x95c03b87cf0dfe 0x1abc41180bd0b8e) (w 0x842b586ad1086 0x2a416a402b8026 0x13c0a780d50486 0x5ac0ad806f0306)) (q (w 0x226009817d017a 0x82015c02b00b1 0xd5400e4059814a 0x105c2358463098a) (w 0x42e7817912ae 0x1adc48886b90c56 0x324080401d8ad6 0x2af404080e300e2))) (q (q (w 0x4240c7828d001a 0x2864201817f076e 0x3459086da801b 0x5ac079801d0dea) (w 0x9e43bc8775026e 0x2f41e884a700b2 0x15ac35c85df08fa 0x3600980210056)) (q (w 0x25e41fc82050ce9 0x65202cc0130806 0x164063801f0026 0x7438484750092) (w 0x100c3f481330fc6 0x5f405183c701a2 0x16141e884a7001a 0xac23e80bd0042)))) (q (q (q (w 0xc4c0d2400d8026 0xaf412284ed0432 0xa743f98b311646 0x18ac31c857313f6) (w 0x210c35788230d72 0x126010856b0d5a 0x16605d80470239 0x16410e87170475)) (q (w 0x233412f87ef003e 0x4f44a984f90526 0x27ec3b982030286 0x4c0b580bd0042) (w 0x18ac35680890092 0x1abc41186b90bbe 0x4d411a40598ad6 0x9443f140718026))) (q (q (w 0x2f401089fb119a 0x434038825f0026 0x1de40be8b210dd6 0x177c41180590092) (w 0x15ac35c86af0c56 0x4c01580bd001a 0xae09b876c801b 0x12600680870fa1)) (q (w 0x294c51f883f00c9 0x65c159800b03b2 0x60c332806f01fa 0x1dec0be815b02a6) (w 0x343e880210092 0x52405e816b01e6 0x223c4b1400b8026 0x30240bf804a8093))))) (q (q (q (q (w 0x1fd2025c013009e 0x8a005c00d0016 0xbbc05481a9035a 0xf8415782b50096) (w 0x132c0a7815d022a 0x91420f842b087e 0x210c50f88cb01ee 0x147431786351032)) (q (w 0x2adc15f88670a36 0x42538573053a 0x9d420183c70fda 0x2c01080d10ef6) (w 0x1f0c3fa81490fca 0x4c0af400b801a 0x1bc31d81828047 0x8c0b5815b0cca))) (q (q (w 0x8e00980bd02fa 0xc4413a8b2311a5 0x2e14e800b0042 0x80c27c827501ed) (w 0x8414e800b0fca 0x2e009800d017a 0x2c3bd80230fe9 0x49c443400b801a)) (q (w 0x362b98299152e 0x48408981a1044d 0x17c0ab85c31732 0x1a3435c86010c56) (w 0x8e2b686ad1086 0x1da025ca690015 0x1ab4421847d04ae 0x184c0f740598ad6)))) (q (q (q (w 0x122c13581a1074e 0x1a0409085c302ee 0x177c34688430bfa 0x17c00085d50bb6) (w 0x10dc02f80d702ae 0x12c3f6802112e6 0x3ec00f40718016 0x294c1918401040a)) (q (w 0x136c103814708f2 0x4c2b284a5078e 0x1f9401080fd0fea 0x1c602587c300e2) (w 0x10fc206812b10b9 0x232c36488d70702 0x413a829d0d1e 0xfa03bc57302ae))) (q (q (w 0x179c2d88075062a 0x33c05580b10272 0x189c31485fd0bba 0x3a438586ed12ae) (w 0x55c02f80010336 0x1dc3bd87f50026 0x84253805f0fda 0x1f0c03887d10016)) (q (w 0x8144d5403f8096 0x297c12583e1079a 0xfc3f2856512d6 0xf1c03887d10806) (w 0xfe009804b0f86 0x1e7c08e819f008d 0x1af420e80df01c2 0x129426d814714be)))))))) (q (q (q (q (q (q (q (w 0x153c34f816d016e 0x163a023c0130aa6 0x374121879f0642 0xb240cf826704ba) (w 0x14d429e841f09f2 0x11c1d585210936 0x12940a3854f0aaa 0x1f4405b822d10b6)) (q (w 0x171c385816d1152 0x136c487877b0d3e 0x17c01f8abb0fca 0x208c02580210016) (w 0x4c2ea88190bae 0xce403386bc808f 0x148c290811d14be 0x206440b80470206))) (q (q (w 0x2dc34f84a50baa 0x22a43e885c70e16 0x2c55d87e509b6 0x4c0258021007e) (w 0xedc12380f8808f 0x1f440238b210dda 0x171c385816d1152 0x136c487877b0d3e)) (q (w 0x17c01f8abb0fca 0x4c02580210016 0x136c45487d10236 0xfc0058abb0fca) (w 0x2e82005c04b0042 0x45c0a54021855a 0x1fd201fc0010c06 0x1942005c04b0016)))) (q (q (q (w 0x7c4481404783a6 0x2baa025c013014e 0x19e437800b0f5a 0x10dc4e680f11109) (w 0x5ac0be832f0f6a 0x29a4009800b017a 0x19c437800b0ed6 0x8e2f4802280e3)) (q (w 0x21bc038800b0f61 0x208c33d816480e3 0x27203ac01310da 0x1ecc2188aa50c52) (w 0x9f40fa40778016 0x20621885d701fe 0x48c05e809f0fc9 0x4c005832f0376))) (q (q (w 0x56c0be8254810f 0x186400980bd02d6 0x129c04387f90102 0x2d403b877b0fea) (w 0x1c4000800b0f66 0x34c3aa85ca80e3 0x206009823480ef 0x8da043c0130471)) (q (w 0x4c13f40898026 0x2760098284811f 0x2fa04fc0130479 0x4c06040a38026) (w 0x2de009821c814f 0x64a05dc013035d 0x4c0ce40bf8026 0x31e00982f88183))))) (q (q (q (q (w 0xea064c01307d9 0x4c1c1403b8026 0x376009869081a3 0x229206fc0130271) (w 0x4c1dc40e18026 0x3c600981ce81c7 0xf2079c0130451 0x4c34f403d8026)) (q (w 0x3ee009822a81ef 0x8b2017c013005d 0x4c09240ff8026 0x2f600980bc8203) (w 0x25a081c01302f9 0x4c09f40978026 0x46e009813a8227 0x2eba057c013015d))) (q (q (w 0x4c01841218026 0x152c10c80b88027 0x234402287e1057a 0x15cc0ab8a6d053a) (w 0x208c35c862b0c72 0x15a435688430d5e 0x3c4291811c8063 0x27d2022c00b01ee)) (q (w 0x1c43e8800b00e2 0x641d581008173 0x5ac05e8145038e 0x640c287f88033) (w 0xa1c02540f18172 0x208c42184ed0316 0x1ab458c863910da 0x10142b586b90d5e)))) (q (q (q (w 0xa7403880010016 0x40659f87b28097 0x2f41f4800b0096 0x1af2025c0f102d6) (w 0x267c08e85050312 0x3dc0cc8565037e 0x3c605e87e5094a 0x1fe428180250089)) (q (w 0x960d982910fca 0x13b415e80310019 0x2c6431c88231086 0x15ac35c86af0d5a) (w 0x400584a7080a 0x12c0128573053a 0x12c012800b0202 0x6c046802c801b))) (q (q (w 0x3405c801b8016 0x1c64073802c804b 0x2c080402d8016 0x2e40068025005a) (w 0x54c0ed8182801b 0x96081815b0502 0x40c0ad80a100dd 0x2f4005876b005b)) (q (w 0xb43be403182d6 0x1d2016c16b017a 0x1162b989cd04be 0x12e58c84ed1281) (w 0x11203ac10301fd 0x1abc0b580bd087a 0x1ae42ef802d0062 0x2e400680190ad6)))))) (q (q (q (q (q (w 0x158401380c68033 0xedc43480650926 0x3940128043092e 0x130c0c1806f02a6) (w 0x3c4081815b0252 0x2f40b580190ef6 0x1bd200cc0b9001a 0x62012c70d0012)) (q (w 0x77c5d2402794d2 0x152c40f8ade805b 0x37a018c157047e 0x14417b808b0bd6) (w 0x21b42fe85dd07b2 0x17c31186270c52 0x179c0e080de8087 0x170c0bb81a10b6a))) (q (q (w 0x2b5a022c15700be 0x2b7c028854703da 0x17fc436868d0bba 0xaac02285f90bee) (w 0x10f40218031054a 0x42538157016a 0x1dec00487f90fda 0x9c3d98019001a)) (q (w 0x1af200cc0b90016 0x624296852f005a 0x134405f811d05ae 0x136c07b84a517ca) (w 0xb63f285650332 0x5b4016814f00ed 0x280c385885b08ea 0x1f9407b80b5087a)))) (q (q (q (w 0x243fc80710032 0x9c3d9800d0ef6 0x1f0a006c0b90016 0x2c50840199576) (w 0x3605c800d0036 0x1fd200dc7e915d5 0x131a013c00d00ce 0x2b5c45987e10b06)) (q (w 0x1f8c05a843d1302 0x243fb87e90026 0x1abc43686b90bbe 0x15ac35688430d1a) (w 0x4e3fa800b0f62 0x10e4213846d0029 0x1fd41ff8012802b 0x1ec405c80270ef2))) (q (q (w 0x7ca005c00b001a 0x35a006c095075e 0x177c50f8a61000a 0xafc44a81a30c56) (w 0x4842554005853a 0x29842a08629154a 0x1a64130850114aa 0x1a2c1358c150bd6)) (q (w 0x22540d180050d02 0x982009c29d057e 0x18ac33e826b14de 0x1fb400986d10d9e) (w 0xafc44a89730fba 0xf8a009c00b053a 0x9e33e8aa5182a 0x18dc40c85d9143e))))) (q (q (q (q (w 0xa74009862f0c66 0xec00082910fda 0x2ac01340138016 0x177c3ba8027954a) (w 0x1dec2b586b70d72 0x12009c0010026 0x1f2c35688430322 0x1dbc2b586b90c72)) (q (w 0x1600080130fa2 0x4e05180a7003d 0xb60538113010d 0x21b43bb8a711281) (w 0x2ec0ad80ae8063 0x10c08d816c8087 0x44c04f4045837a 0x1962ef802680a3))) (q (q (w 0x19e2b586b90d6e 0x1be00081f70e0a 0x142038c7f100cd 0x9a00fc01f014e) (w 0x1ae435b85df0fd2 0x403880450ade 0x19a028c00500de 0x14602887ad0efe)) (q (w 0x1ae435b84eb00c9 0x10dc000856b110a 0x2a404b405180a2 0x19e45e8aa90426) (w 0x19c37f80450f9d 0x15ac35c862b0206 0x246c5708650808b 0x152406b80371826)))) (q (q (q (w 0x255c50f846b08c6 0x1e1c1568805117a 0x1ae42ef862b0f96 0x1ab442186af101a) (w 0xde00587c70ad6 0x46c0b681d113c1 0x40c044809f016e 0x19e2b586b90bbe)) (q (w 0x40c02d80fb0dc9 0x16e03380a91122 0x148c27981a70f91 0x10ac21f84fd0a32) (w 0xacc0b0808303c2 0x97c05f858d119a 0x1a34357882300b6 0x56c2b986ad1086))) (q (q (w 0x1f2c2b587870f9e 0x7a02dc00b0f8e 0x13c0b1401f81c2 0x45c0d3828b0f92) (w 0x10fc27e8941054a 0x2fc2c688cd0856 0x1f3c02d801f04be 0x1f4c2b980370dfe)) (q (w 0x208c3468843008a 0x1f2c2b586af0d5a 0x1443e387a70f0e 0xde00580050206) (w 0xda011c0230ad1 0x2284040403794d2 0x10c0b6811b0a16 0xda022c0bb0206))))))) (q (q (q (q (q (q (w 0x241432d403790de 0x1e0c013405185fa 0x1ae42ef87b70f7a 0x9e01b856b0d6e) (w 0x18240838a410491 0xaac27e85df05a2 0x2a2441486810526 0x1fb43ce890d1006)) (q (w 0x2c21b87dd0ae6 0x2b8415b8946806f 0x9f4134860a80cf 0x1b1c03286c480df) (w 0x19c19d806f0b1a 0x4bc3f284a3019a 0xdc228845508b6 0x1f742b987ed0f3a))) (q (q (w 0xd60058035086e 0xde27d8827128d 0x243433b88430069 0x1bb40488078806b) (w 0x1f92032c39d074e 0x114422a812f034e 0xdc3f6879d006a 0x2c3ee8573086e)) (q (w 0x9f4134868d1086 0x1944c4812d0cee 0x40c2b980e1003e 0x294c0824035878e) (w 0x1bb4083807f0196 0xacc1ce83a708a2 0x2fc047812d104a 0x56c2b9803504be)))) (q (q (q (w 0x1fe43e8843701fa 0x13ec33185b2806b 0x80201bc43705f6 0x26d403187e514a6) (w 0x45c168888302da 0x163422884fd04be 0x24345118a4f0b12 0x41c42186790d8a)) (q (w 0x21b4333839d073e 0x245441786ed0cbe 0xdc20482f501da 0x10dc01a87b3016a) (w 0x1e743fa815b01fa 0x1fe43ee85730fda 0xec00581030fa2 0x1401387c30fa2))) (q (q (w 0xebc03e40358016 0xde0fc844d088a 0x7742be81b90019 0xdc10b80d10b42) (w 0x7c605800700c2 0x10c0ad81030176 0x1e443d94037808a 0x1c2c088845d006e)) (q (w 0x10c02280f30526 0xd43fa81030fa2 0x1f4401d8027000a 0x992002c00b004e) (w 0x41f4805d023e 0x26b400240278232 0x240414e80ea806b 0x115c013877b105a))))) (q (q (q (q (w 0x1dec014877c804f 0x9e0138004806f 0x115c01a8b070ef5 0x1fe2013c027000a) (w 0x36c3f34035807a 0x2c4029403b8ff2 0x19dc3c48453177e 0x1f940ab8141151a)) (q (w 0x115c01d80290fda 0x107c56a86a48077 0x1c02182930eae 0x2ec014801f0fea) (w 0x2c1f48103006a 0x203458e814c800f 0x59c35786ad13aa 0x422b87f90fbe))) (q (q (w 0xa4c37b403d8016 0x25bc37685d501f2 0x2ec014870b018a 0x115c01d84c3007a) (w 0x1d643fa40298b8e 0x101c00380290077 0x1e002802707d2 0x19ac127827d1765)) (q (w 0x2c24415860d10c2 0x15cc22b843708a6 0x402c87ed0fba 0x2c00380050053) (w 0x7340008172800f 0xae44e8804c807b 0x115c08c87b30e32 0x1e0038005004e)))) (q (q (q (w 0x14003800b0051 0x1413187d0800f 0x1ff40394027800e 0x1f1c14e86731646) (w 0x1ab442186b90c56 0x14003876f0ad6 0x1c3e880270016 0x10e4fd80048053)) (q (w 0x2334022c43f10b1 0x1f2c3c387c7139a 0x1c2b586af1046 0x7a026c00b000a) (w 0xaac026825f00b6 0x21544a981c909e6 0x40c02187c902f6 0x1ab442180290f9e))) (q (q (w 0x171c37f80270ad6 0x29a400387d1000a 0x1c4fa80070fa2 0xa3a002c0070fa2) (w 0x243b880078f16 0x2c3ee800b000a 0x1dc200fc00b0fbe 0x7416087010336)) (q (w 0x1e2c002847d07a2 0x2c00f87db0fae 0x1e0058006803b 0x2c3dc801d0db1) (w 0x1c042288a0e803b 0x100c064819b0c8a 0x1b640058005078e 0x1f542b280070ee2)))))) (q (q (q (q (q (w 0x1ab43158843003a 0x1ee43ed856b0d72 0x7600587dd0016 0x1c0407f8a690205) (w 0x1c3b8801d0b8e 0x1e00587db000a 0x1f7200ec62f1259 0x228a003c00b000e)) (q (w 0x302c057401f84f6 0x3243224027813a 0x38a014c00b078e 0x16ec4c185eb05de) (w 0x287c2a480a900be 0x22f45548c1314f6 0x177c3158001055a 0x15a4357880d0d72))) (q (q (w 0x10e4bb80050806 0x9442684750419 0x9b420180170086 0xa44437800508fa) (w 0x7c34a4025800e 0x72c2a4821915e2 0x22f4276846b08c6 0x40bc85cf12ae)) (q (w 0x208c40686b90c56 0x15cc00385690d5e 0x43459086d2803f 0x1437a86fb002e) (w 0x10e2b486b90bbe 0x11f402582a5034d 0x210c3468001000a 0x208c2b9827b0d5a)))) (q (q (q (w 0x1abc2518af1101a 0x4008404d8ad2 0x18242158a4e8023 0x1dd4008804d00a7) (w 0xac25180cd15e2 0x1402180750ed6 0x15cc2b486af1046 0xf423681b68057)) (q (w 0x11f421f842b0096 0x1ab44218001000a 0x10e00f80070ad2 0x2ac304823109dd) (w 0x402a8b950022 0x210c35c86010bbe 0x293c02f85690d5a 0x208c021c0430356))) (q (q (w 0x17c14585730d5e 0x15a4148801f0056 0x1c12015c025000e 0xac3d687750336) (w 0x9400f8291000a 0xac43f80068057 0x1e0c1044025804a 0x943b680250ad6)) (q (w 0x208c14580428057 0x15a413c86af00be 0xac15c82150ae6 0x943de800508fa) (w 0x14a00dc01b004b 0x128c066804d15e2 0x15cc2b486af1046 0x2cf4220881a8057))))) (q (q (q (q (w 0x4bc111896b0026 0x2c20183c708ea 0x1f8c008802a8087 0x1c2400387e90086) (w 0x1400487f7003e 0x9400d87790f82 0x13401c80148023 0x1ddc17a80dd0556)) (q (w 0x40c00887b10062 0x21b43f4879908fa 0x15a435688430d5e 0x243fb801f000e) (w 0x94002801b0ef2 0x10c01187e28023 0x11b44394015800a 0xc43bb8a71007a))) (q (q (w 0x17c14580150f62 0x11f400f87090022 0x21b43f487990f82 0x15a435688430d5e) (w 0x1de400487f7000e 0x4601280050036 0x1ec42580410019 0xdac009810f030e)) (q (w 0x254433f80c115ca 0x225c53c8449002e 0xf1c201849d1616 0x152c14d40158016) (w 0x175443688191792 0x1ecc05a80d30bae 0x1fe400480f5002a 0xc941448098802b)))) (q (q (q (w 0x30241db817f0212 0x1f3200dc475009e 0xcd4198854706ea 0x191c31b82bb1792) (w 0x97c214886d101a 0x229c2eb85db0bba 0xbd400d80d90a56 0x11d412c87b3016a)) (q (w 0x43fc80150e16 0x1ec0fd800c802b 0x4c087884b0082 0x25440608ae506d6) (w 0x225c53c8449002e 0x3c1e3849d1616 0x2de2006c4030016 0x1440b7821b03ce))) (q (q (w 0x21b440688190c6e 0x34c2eb85d50bba 0x3d400687b3016a 0x1fe414e80150012) (w 0xea2006c00b000a 0x291c15d837503d6 0x97c214843b0662 0x14ac45386470c6e)) (q (w 0x17c17a85db0bba 0x1ecc3f680b50c32 0x34385847504b2 0x1fe4003829d002a) (w 0x4002847d0022 0x443fc80090ef6 0x3600887c3000a 0x10ac27e81cb0421))))))))) (q (q (q (q (q (q (w 0x12455b8867087e 0xa5413a88cb10ba 0x400385730e16 0xa7400680110fda) (w 0x1f9421f8838801f 0x10c4658ab710ce 0x3d459f87b304ea 0x15cc002847d001e)) (q (w 0x3400887ed0002 0x1464105400f853a 0x2ffc067853b0baa 0xf8401780a915ca) (w 0x1420183c7022a 0x246436840138016 0x146401688830b6e 0x1244014853b0aaa))) (q (q (w 0x1614009827306da 0x100c1e3870b055a 0x30240058005002e 0x56c013810301d2) (w 0x1eca009c00500ea 0x1d4385801309b2 0x11444e74013800a 0x2ffc06784950baa)) (q (w 0x4541f08b3d0152 0x2c0028403078e 0x2144858688802b 0x297c248896b0fca) (w 0x17c2c28015088e 0x5c20183c7055a 0x1c009800b000a 0x152c45e40158e16)))) (q (q (q (w 0x175443688191792 0x1ecc05a80d50bae 0x4c02f870b002a 0x1c006800f0ef6) (w 0xbd43cd40158022 0x4c00a819b0f66 0x1c002800f0ef6 0x1f0a006c00d0022)) (q (w 0x1fd2006c00d0022 0x1c32006c00d0022 0x21143c980a50832 0x5ec1a1400f801a) (w 0x9145d584c50166 0x18ac1f4829d16ba 0x29435688430d72 0x1ba2008c00d0ad6))) (q (q (w 0x16941218af11326 0xaac152854b0a8e 0x1abc5d583f107e6 0x1ab440b86b90c56) (w 0x4e00680070ad6 0x1a427d843f06bd 0x5fc084809b0ca2 0xcac36d8003076e)) (q (w 0x27ec59080570652 0x13c27a80130fc2 0x1dd401b8ab514f6 0x1abc0028011127a) (w 0x205c35c85df0c56 0x342b586ad1086 0x40c0078001000e 0x9dc01a8036802b))))) (q (q (q (q (w 0x21bc1f4847d038a 0x228c08b8a1a802f 0x1c2e380cd0e0a 0x9ec0498af1001a) (w 0x203435c862b0946 0x42b986af1046 0x15ac3568817156a 0xb4a000c00d000e)) (q (w 0x13c1498163017e 0x1c0c53d817b173e 0x34000815b0b8e 0x5a43284001801e) (w 0x1f844fd80570006 0x2ad453d84f50026 0x210c40b86b90c56 0x1c006856b0d5a))) (q (q (w 0x3fc00887750ece 0x4400b80050002 0x60068005002a 0x219a007c00b0065) (w 0xa54465885d008a 0x1e743f6800d04ea 0x460038573053a 0x560038573019a)) (q (w 0x2c8c12288c11105 0x5ec00e88191086 0x5614e80150fca 0x341f4800f0ff2) (w 0x4081877b000a 0x1401987f8802f 0x400a800b07d2 0x7741294015801a)))) (q (q (q (w 0x43405682d905b6 0x56c010804f1812 0x1dec00280750e16 0x340008017002a) (w 0x5627d81588003 0xa2c35c85df008d 0x2034411805f05e6 0x5e00385690d5e)) (q (w 0x3200dca690001 0x3ba00ec01b1012 0x1fe414e801103ca 0x41f48005001e) (w 0x32007c00d0036 0x46000805f031a 0xad42a484fd0261 0xcec50f8241007e))) (q (q (w 0x554406806d1032 0x2c8431085d70baa 0x1484061401f80be 0x83c1928a5f157a) (w 0x117c00f86ed076e 0x1c008845108ca 0x243fc879d0fda 0x7408580190fca)) (q (w 0x4002800f0ef6 0x2c00d800d07d2 0x1b403581168023 0x175c2a383c3061a) (w 0x34590883b1022 0x2b6a00fc05f000e 0x3e405f85230186 0x2c08583b7041e)))))) (q (q (q (w 0x17f449b88a28017 0x119422f882300da 0x2c8400f85d70bb6 0xaac152800b0dda) (w 0x17c3f280110526 0x1fb400083e90032 0x1fe42b9800d0f3a 0x1dec00e80070012)) (q (w 0x6002801b001e 0x1fe4000895d0f65 0x14007877b0012 0x1942000c01b001a) (w 0x15c00980030fc2 0x1e6400a8a7b09ea 0x208c35c862b0fd2 0x27ec01d88430d5e))) (q (w 0x159c3568817156a 0x3400087f5000e 0x1fa43cc8ab5002e 0x159c35688170076) (w 0x87f5001a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h56 h58 h59 h63 h64 h122 h124 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677737 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1221,Z2222,Z3515⟩,⟨Z335,Z1530,(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨Z772,Z1755,(R Z2777 u56 56),Z3973⟩,⟨Z1036,(R u37 Z1972 37),(R u121 Z3150 121),Z4082⟩⟩,⟨⟨(R u1 Z45 1),(R Z1282 u91 91),Z2330,Z3572⟩,⟨(R u65 Z443 65),(R u63 Z1563 63),Z2488,Z3824⟩,⟨(R u85 (R u65 Z875 65) 85),Z1810,Z2838,Z4002⟩,⟨(R u21 Z1077 21),(R u36 Z2022 36),(R (R Z3210 u122 122) u128 128),Z4099⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2356,Z3645⟩,⟨Z505,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2593 u122 122),Z3875⟩,⟨Z924,(R u101 Z1891 101),(R u57 Z2923 57),Z4027⟩,⟨Z1129,(R u57 Z2074 57),Z3331,(R Z4129 u56 56)⟩⟩,⟨⟨Z173,(R u14 Z1503 14),Z2395,Z3708⟩,⟨Z660,(R u37 (R u1 Z1672 1) 37),Z2686,Z3907⟩,⟨Z968,(R u101 Z1932 101),(R u121 Z2944 121),(R Z4046 u56 56)⟩,⟨Z1180,(R Z2166 u122 122),Z3458,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1225,(R (R (R Z2275 u76 76) u100 100) u124 124),Z3524⟩,⟨(R Z349 u69 69),Z1541,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3782⟩,⟨Z812,(R Z1762 u100 100),Z2793,(R Z3977 u56 56)⟩,⟨Z1040,(R u101 Z1986 101),(R (R Z3179 u58 58) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1311 u28 28) u58 58),(R u14 Z2336 14),Z3578⟩,⟨Z459,(R u27 Z1570 27),(R (R Z2562 u52 52) u58 58),Z3835⟩,⟨Z897,(R u36 Z1822 36),(R Z2858 u127 127),(R Z4010 u56 56)⟩,⟨(R u21 Z1083 21),(R Z2035 u56 56),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4116⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2367,Z3658⟩,⟨Z556,Z1643,(R (R Z2616 u52 52) u59 59),Z3880⟩,⟨Z930,(R u101 Z1896 101),(R u57 Z2927 57),(R Z4031 u124 124)⟩,⟨(R u21 Z1140 21),(R u121 Z2096 121),Z3339,Z4134⟩⟩,⟨⟨Z247,(R u14 Z1510 14),(R u63 Z2401 63),Z3715⟩,⟨(R u14 Z681 14),(R u101 (R u65 Z1698 65) 101),Z2700,Z3913⟩,⟨(R Z983 u91 91),(R u101 Z1937 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4066⟩,⟨Z1194,Z2170,Z3491,(R Z4154 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1231,(R u101 Z2304 101),Z3546⟩,⟨Z369,(R Z1551 u78 78),Z2476,Z3789⟩,⟨(R (R Z825 u76 76) u78 78),(R u36 Z1773 36),Z2799,Z3984⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),(R Z3183 u58 58),Z4090⟩⟩,⟨⟨(R u65 Z70 65),Z1325,(R u14 Z2342 14),Z3615⟩,⟨(R u14 (R u12 Z470 12) 14),Z1582,Z2568,Z3860⟩,⟨Z902,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2897,Z4017⟩,⟨(R u85 Z1103 85),Z2051,Z3317,(R Z4120 u56 56)⟩⟩,⟨⟨(R u12 Z149 12),(R u21 Z1452 21),Z2382,Z3665⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z1653,Z2642,Z3886⟩,⟨(R u27 Z941 27),Z1905,(R u121 Z2936 121),Z4037⟩,⟨(R u85 Z1157 85),Z2117,Z3375,(R Z4138 u124 124)⟩⟩,⟨⟨Z285,(R u14 Z1514 14),Z2412,Z3722⟩,⟨(R (R u14 Z694 14) u16 16),(R u36 Z1723 36),(R u37 (R u21 Z2720 21) 37),Z3963⟩,⟨Z992,(R u101 Z1941 101),Z3105,Z4071⟩,⟨Z1213,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3501,Z4158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 (R u27 Z1248 27) 57),(R u101 Z2320 101),Z3564⟩,⟨Z404,(R u27 Z1558 27),(R Z2484 u128 128),Z3816⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,Z2806,Z3992⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),(R (R Z3205 u122 122) u128 128),(R Z4095 u56 56)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1338 u122 122),Z2346,Z3619⟩,⟨(R u12 Z474 12),Z1606,(R Z2588 u122 122),Z3864⟩,⟨Z908,(R u37 Z1878 37),Z2908,Z4023⟩,⟨(R u85 Z1110 85),(R Z2059 u100 100),Z3322,Z4125⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1490 85),Z2389,Z3680⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z1657 u128 128),Z2646,Z3901⟩,⟨Z946,(R u37 Z1910 37),(R u121 Z2940 121),Z4042⟩,⟨(R u85 Z1167 85),(R (R Z2143 u44 44) u58 58),Z3434,Z4143⟩⟩,⟨⟨Z331,Z1518,Z2421,Z3759⟩,⟨(R (R Z749 u11 11) u16 16),(R u36 Z1728 36),Z2753,Z3968⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1961 37),(R u63 (R u57 Z3117 57) 63),(R Z4075 u56 56)⟩,⟨Z1217,Z2218,Z3509,(R Z4165 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1222,Z2250,Z3517⟩,⟨Z343,Z1533,(R (R Z2457 u16 16) u44 44),Z3775⟩,⟨Z774,Z1758,Z2790,Z3974⟩,⟨Z1037,(R u37 Z1974 37),(R Z3155 u127 127),Z4083⟩⟩,⟨⟨Z61,Z1288,Z2332,Z3574⟩,⟨(R u65 Z449 65),(R u27 Z1565 27),(R u57 Z2490 57),Z3825⟩,⟨Z883,Z1811,Z2839,Z4004⟩,⟨(R u21 Z1078 21),(R u36 Z2024 36),(R u63 Z3227 63),Z4100⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2358,Z3653⟩,⟨(R (R Z506 u76 76) u78 78),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2594,Z3876⟩,⟨Z925,(R u101 Z1892 101),(R u57 Z2924 57),Z4028⟩,⟨(R u21 Z1130 21),(R u57 Z2076 57),Z3333,(R Z4130 u124 124)⟩⟩,⟨⟨Z179,Z1504,(R u63 Z2398 63),Z3710⟩,⟨(R (R Z665 u69 69) u78 78),(R u37 (R u1 Z1677 1) 37),(R (R Z2694 u100 100) u124 124),Z3908⟩,⟨Z969,(R u101 Z1933 101),(R (R u121 Z2945 121) u122 122),(R Z4047 u124 124)⟩,⟨Z1182,(R Z2167 u122 122),Z3460,(R Z4150 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1226,Z2276,Z3525⟩,⟨(R Z352 u69 69),Z1544,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3783⟩,⟨Z813,Z1765,Z2794,(R Z3978 u124 124)⟩,⟨Z1041,(R u101 Z1987 101),(R (R Z3180 u58 58) u64 64),Z4087⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1312 u28 28) u58 58),(R u14 Z2339 14),Z3579⟩,⟨(R u14 (R u12 Z460 12) 14),(R u63 (R u27 Z1571 27) 63),(R (R Z2563 u52 52) u58 58),Z3854⟩,⟨Z898,(R u36 Z1825 36),Z2888,(R Z4011 u124 124)⟩,⟨(R u21 Z1085 21),Z2045,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4117⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2369,Z3660⟩,⟨(R (R Z559 u76 76) u91 91),Z1644,(R (R Z2618 u52 52) u59 59),Z3881⟩,⟨Z932,(R u101 Z1898 101),(R u57 Z2928 57),Z4032⟩,⟨(R u21 Z1142 21),(R u121 Z2100 121),Z3341,Z4135⟩⟩,⟨⟨(R u14 Z261 14),Z1511,(R u63 Z2402 63),Z3716⟩,⟨(R u14 Z690 14),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),(R Z3914 u56 56)⟩,⟨(R Z988 u91 91),(R u101 Z1938 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4068⟩,⟨Z1199,Z2181,Z3495,(R Z4155 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,(R u101 Z2310 101),Z3550⟩,⟨Z401,Z1553,Z2479,Z3791⟩,⟨(R (R Z829 u76 76) u78 78),(R u36 Z1774 36),Z2802,Z3988⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R (R Z3184 u58 58) u64 64),Z4091⟩⟩,⟨⟨(R u65 Z71 65),Z1331,Z2343,Z3616⟩,⟨(R u14 (R u12 Z471 12) 14),Z1587,Z2579,Z3861⟩,⟨Z903,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2901,Z4019⟩,⟨(R u85 Z1106 85),Z2052,Z3318,(R Z4121 u124 124)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1475 85),Z2383,Z3668⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R Z1654 u128 128),Z2643,Z3897⟩,⟨Z943,(R u37 Z1906 37),(R u121 Z2937 121),Z4039⟩,⟨(R u85 Z1158 85),(R (R Z2138 u44 44) u58 58),Z3388,Z4139⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1515,Z2413,Z3752⟩,⟨(R (R u14 Z695 14) u16 16),(R u36 Z1724 36),(R u101 (R u85 Z2736 85) 101),Z3964⟩,⟨(R (R Z1011 u28 28) u52 52),Z1958,(R u63 (R u57 Z3106 57) 63),Z4072⟩,⟨Z1214,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3505,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 (R u27 Z1251 27) 57),(R u101 Z2322 101),Z3566⟩,⟨Z405,(R u27 Z1559 27),(R Z2485 u128 128),Z3817⟩,⟨(R u85 (R u65 Z862 65) 85),Z1791,(R u63 Z2823 63),Z3996⟩,⟨(R u85 Z1069 85),Z2009,(R (R Z3206 u122 122) u128 128),(R Z4096 u56 56)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1339 u122 122),(R u14 Z2347 14),Z3620⟩,⟨(R u12 Z475 12),(R (R Z1627 u16 16) u28 28),(R Z2589 u122 122),Z3866⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),(R Z2909 u128 128),Z4024⟩,⟨(R u85 Z1111 85),(R Z2060 u100 100),Z3325,Z4126⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u85 Z1493 85),(R u63 Z2390 63),Z3689⟩,⟨Z618,(R Z1658 u128 128),Z2674,Z3903⟩,⟨(R u27 Z954 27),(R u37 Z1911 37),(R u121 Z2941 121),Z4043⟩,⟨(R u85 Z1168 85),Z2156,Z3436,(R Z4144 u56 56)⟩⟩,⟨⟨Z332,(R u14 Z1519 14),Z2426,Z3760⟩,⟨Z751,Z1729,Z2770,Z3970⟩,⟨Z1029,(R u37 Z1969 37),(R u63 (R u57 Z3118 57) 63),(R Z4076 u124 124)⟩,⟨Z1218,Z2219,Z3510,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1223,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3519⟩,⟨Z344,Z1537,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3776⟩,⟨Z775,(R Z1760 u100 100),Z2791,Z3975⟩,⟨Z1038,Z1983,Z3158,Z4084⟩⟩,⟨⟨(R u65 Z62 65),Z1305,(R u14 Z2333 14),Z3575⟩,⟨(R u65 Z450 65),(R u63 (R u27 Z1566 27) 63),(R u121 Z2516 121),Z3830⟩,⟨Z894,(R Z1813 u100 100),Z2842,Z4007⟩,⟨(R u21 Z1080 21),Z2026,(R u63 Z3231 63),Z4114⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2361,Z3654⟩,⟨(R (R Z507 u76 76) u78 78),Z1635,Z2613,Z3878⟩,⟨Z927,(R u101 Z1894 101),(R u57 Z2925 57),Z4029⟩,⟨(R u21 Z1131 21),(R u57 Z2080 57),Z3334,Z4131⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u14 Z1506 14),(R u63 Z2399 63),Z3712⟩,⟨(R (R Z666 u69 69) u78 78),(R u37 (R u1 Z1678 1) 37),(R (R Z2697 u100 100) u124 124),Z3909⟩,⟨Z972,(R u101 Z1934 101),(R u121 Z3039 121),Z4048⟩,⟨Z1187,(R Z2168 u122 122),Z3465,(R Z4151 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1227,(R u37 Z2278 37),Z3528⟩,⟨Z353,(R Z1547 u78 78),Z2462,Z3784⟩,⟨Z823,(R u36 Z1770 36),Z2796,Z3979⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R (R Z3181 u58 58) u64 64),Z4088⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1314 u28 28) u58 58),Z2340,Z3613⟩,⟨(R u12 Z462 12),(R u63 (R u27 Z1572 27) 63),(R (R Z2565 u52 52) u58 58),Z3858⟩,⟨Z899,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2889,(R Z4012 u124 124)⟩,⟨(R u21 Z1086 21),Z2046,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4118⟩⟩,⟨⟨(R u65 Z130 65),Z1447,Z2372,Z3661⟩,⟨(R (R Z562 u76 76) u91 91),Z1646,Z2626,Z3883⟩,⟨Z934,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4035⟩,⟨(R u21 Z1144 21),(R u121 Z2102 121),Z3347,Z4136⟩⟩,⟨⟨(R u14 Z262 14),(R u14 Z1512 14),Z2404,Z3719⟩,⟨(R (R u14 Z692 14) u16 16),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),(R Z3915 u124 124)⟩,⟨Z989,(R u101 Z1939 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4069⟩,⟨(R Z1205 u56 56),(R (R Z2191 u44 44) u59 59),Z3496,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u27 Z1239 27) 57),(R u101 Z2311 101),Z3551⟩,⟨Z402,(R u27 Z1554 27),(R Z2482 u128 128),Z3792⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1775 36),Z2803,Z3989⟩,⟨(R u85 Z1065 85),(R u101 Z1998 101),Z3192,Z4092⟩⟩,⟨⟨Z88,(R Z1336 u122 122),(R u14 Z2344 14),Z3617⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R Z1601 u91 91) u127 127),Z2583,Z3862⟩,⟨Z904,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2906 u128 128),Z4020⟩,⟨(R u85 Z1107 85),Z2053,Z3319,Z4122⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1481 85),(R u63 Z2385 63),Z3670⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R Z1655 u128 128),Z2644,Z3899⟩,⟨(R u27 Z944 27),(R u37 Z1907 37),(R u121 Z2938 121),Z4040⟩,⟨(R u85 Z1159 85),(R (R Z2140 u44 44) u58 58),Z3432,Z4141⟩⟩,⟨⟨Z305,(R u14 Z1516 14),Z2415,Z3756⟩,⟨Z724,(R u36 Z1726 36),(R u101 (R u85 Z2742 85) 101),Z3966⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1959 37),(R u57 Z3111 57),Z4073⟩,⟨Z1215,Z2206,Z3506,(R (R Z4162 u56 56) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1268 121),Z2325,Z3569⟩,⟨(R u65 Z434 65),(R u63 (R u27 Z1560 27) 63),(R Z2486 u128 128),Z3820⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,(R u63 Z2824 63),Z3998⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,(R (R Z3207 u122 122) u128 128),(R Z4097 u124 124)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1340 u122 122),(R u14 Z2348 14),Z3632⟩,⟨(R u14 Z478 14),(R (R Z1628 u28 28) u64 64),(R Z2591 u122 122),Z3868⟩,⟨Z922,(R u101 Z1889 101),(R Z2910 u128 128),Z4025⟩,⟨(R u85 Z1112 85),(R u57 Z2067 57),Z3327,Z4127⟩⟩,⟨⟨(R u36 Z160 36),Z1496,(R u63 Z2392 63),Z3694⟩,⟨Z656,Z1659,Z2677,Z3904⟩,⟨(R u27 Z956 27),(R u37 Z1913 37),(R u121 Z2942 121),Z4044⟩,⟨(R u85 Z1169 85),Z2161,Z3437,(R Z4145 u124 124)⟩⟩,⟨⟨Z333,(R u14 Z1520 14),Z2435,Z3762⟩,⟨Z752,Z1732,Z2771,Z3971⟩,⟨Z1033,(R u37 Z1970 37),(R u121 Z3137 121),Z4077⟩,⟨Z1219,Z2220,Z3512,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1224,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3521⟩,⟨Z346,Z1539,(R (R Z2459 u16 16) u64 64),Z3780⟩,⟨Z811,(R Z1761 u100 100),Z2792,Z3976⟩,⟨Z1039,(R u101 Z1985 101),Z3178,Z4085⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1310 u28 28) u58 58),Z2335,Z3577⟩,⟨Z455,(R u63 Z1569 63),Z2541,Z3833⟩,⟨Z896,(R Z1814 u100 100),Z2851,Z4008⟩,⟨(R u21 Z1081 21),(R u36 Z2029 36),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4115⟩⟩,⟨⟨(R u65 Z127 65),Z1431,Z2366,Z3656⟩,⟨Z551,Z1637,(R (R Z2615 u52 52) u59 59),Z3879⟩,⟨Z929,(R u101 Z1895 101),(R u57 Z2926 57),(R Z4030 u56 56)⟩,⟨(R u21 Z1133 21),(R u121 Z2093 121),Z3337,Z4133⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1507,Z2400,Z3713⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 (R u65 Z1692 65) 101),(R (R Z2699 u100 100) u124 124),Z3911⟩,⟨Z981,(R u101 Z1936 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4065⟩,⟨Z1193,(R Z2169 u122 122),Z3488,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1228,(R u37 Z2284 37),Z3545⟩,⟨Z366,(R Z1550 u78 78),Z2474,Z3787⟩,⟨(R (R Z824 u76 76) u78 78),(R u36 Z1771 36),Z2797,Z3982⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R Z3182 u64 64),Z4089⟩⟩,⟨⟨(R u65 Z69 65),Z1319,Z2341,Z3614⟩,⟨(R u12 Z463 12),(R u63 Z1573 63),(R (R Z2567 u52 52) u58 58),Z3859⟩,⟨Z901,(R (R u36 Z1840 36) u44 44),Z2895,Z4014⟩,⟨Z1102,Z2047,(R u63 (R Z3237 u59 59) 63),Z4119⟩⟩,⟨⟨Z141,(R u21 Z1449 21),(R Z2377 u78 78),Z3663⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z1649,Z2641,Z3885⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),Z4036⟩,⟨(R u85 Z1156 85),(R u121 Z2106 121),Z3372,(R Z4137 u56 56)⟩⟩,⟨⟨(R Z270 u5 5),Z1513,Z2409,Z3721⟩,⟨(R (R u14 Z693 14) u16 16),Z1712,(R u37 (R u21 Z2719 21) 37),Z3962⟩,⟨Z990,(R u101 Z1940 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4070⟩,⟨(R Z1206 u56 56),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3500,(R Z4157 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1242 57),(R u101 Z2317 101),Z3563⟩,⟨Z403,(R u63 Z1557 63),Z2483,Z3810⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,Z2804,Z3991⟩,⟨(R u85 Z1066 85),(R u101 Z1999 101),Z3204,Z4093⟩⟩,⟨⟨(R u1 Z91 1),(R Z1337 u122 122),(R u14 Z2345 14),Z3618⟩,⟨(R u12 Z473 12),(R (R Z1605 u91 91) u127 127),Z2586,Z3863⟩,⟨Z906,(R u37 Z1874 37),(R Z2907 u128 128),Z4021⟩,⟨(R u85 Z1109 85),Z2057,Z3321,Z4124⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1487 85),(R u63 Z2388 63),Z3672⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R Z1656 u128 128),Z2645,Z3900⟩,⟨(R u27 Z945 27),(R u37 Z1908 37),(R u121 Z2939 121),Z4041⟩,⟨(R u85 Z1166 85),(R (R Z2141 u44 44) u58 58),Z3433,Z4142⟩⟩,⟨⟨(R Z323 u5 5),(R u14 Z1517 14),Z2417,Z3758⟩,⟨(R (R Z747 u11 11) u16 16),(R u36 Z1727 36),(R u101 (R u85 Z2746 85) 101),Z3967⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1960 37),(R u57 Z3112 57),Z4074⟩,⟨Z1216,Z2217,Z3508,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1271 121),Z2329,Z3570⟩,⟨(R u65 Z437 65),(R u63 Z1562 63),(R Z2487 u128 128),Z3821⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,(R Z2829 u56 56),Z4000⟩,⟨Z1076,(R u36 Z2016 36),(R Z3209 u122 122),(R Z4098 u124 124)⟩⟩,⟨⟨(R Z113 u11 11),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u14 Z2349 14),Z3635⟩,⟨Z495,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2592 u122 122),Z3874⟩,⟨Z923,(R u101 Z1890 101),(R Z2911 u128 128),Z4026⟩,⟨Z1128,(R u57 Z2070 57),Z3328,Z4128⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1500,(R u63 Z2394 63),Z3707⟩,⟨Z657,(R u37 (R u1 Z1666 1) 37),Z2680,Z3905⟩,⟨Z959,Z1931,(R u121 Z2943 121),Z4045⟩,⟨(R u85 Z1170 85),(R Z2164 u122 122),Z3439,Z4146⟩⟩,⟨⟨Z334,Z1527,Z2437,Z3763⟩,⟨Z753,Z1737,(R Z2776 u56 56),Z3972⟩,⟨Z1035,(R u37 Z1971 37),(R u121 Z3138 121),Z4081⟩,⟨Z1220,Z2221,Z3514,Z1220⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
