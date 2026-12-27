import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2751832 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288719401) (lf 981902380739747986) (lf 1153060609606910172)) (node (lf 1155085) (lf 33539064504349) (lf 139103322218709) (lf 3260709)) (node (lf 14429642899) (lf 954875284611965060) (lf 1062975421309026468) (lf 116557896908816)) (node (lf 10847144907794660253702) (lf 6241755149) (lf 7449976913) (lf 139652204838996))) (node (node (lf 10000343173) (lf 434227) (lf 51682885648454) (lf 9445881521099734106302)) (node (lf 936845489248256140) (lf 139100906021021) (lf 69825498701911) (lf 3350935)) (node (lf 1286173) (lf 127007486189767) (lf 9076843046387410583718) (lf 126454307012636)) (node (lf 128104447385737) (lf 6375989319) (lf 2023635) (lf 136354877866086))) (node (node (lf 9597689991) (lf 846777897163571348) (lf 6376087579) (lf 3227907)) (node (lf 12013756563) (lf 8523341883) (lf 1144037465621479630) (lf 3293515)) (node (lf 158336117080080) (lf 44535120437257) (lf 1117020816129196200) (lf 109962437656616)) (node (lf 3020201997) (lf 5436465225) (lf 141303956185273) (lf 3020201997))) (node (node (lf 9740061023700435124228) (lf 136351858458792) (lf 68725987057749) (lf 3277077)) (node (lf 117108525670547) (lf 55531042086981) (lf 15504023779) (lf 3195245)) (node (lf 125906229469349) (lf 647245) (lf 138554371571884) (lf 138550545711156)) (node (lf 4228243495) (lf 123709085556881) (lf 17114816731) (lf 4228243495)))) (node (node (node (lf 1106053) (lf 3288703017) (lf 50583239802900) (lf 1153060608667254972)) (node (lf 112710479126669) (lf 4094074909) (lf 139103322218653) (lf 3227943)) (node (lf 12416376969) (lf 47834058006599) (lf 61029808136231) (lf 126453501706256)) (node (lf 127005338427527) (lf 15906513101) (lf 7382859824) (lf 136353804124246))) (node (node (lf 13221601413) (lf 417811) (lf 122609976533143) (lf 9408965512754617893054)) (node (lf 1543675923) (lf 139100905906333) (lf 12913153249393756520526) (lf 3293509)) (node (lf 6241361941) (lf 127007083520135) (lf 128108608659657) (lf 1376296)) (node (lf 8560118005452542083208) (lf 6375989263) (lf 2056371) (lf 139654889193596))) (node (node (lf 10134610055) (lf 4228276263) (lf 14967070931) (lf 3318163)) (node (lf 46731190509587) (lf 17047216302) (lf 53332690051153) (lf 3244381)) (node (lf 29139809902597) (lf 43985364631560) (lf 7315693645) (lf 125355600674856)) (node (lf 11879686309) (lf 5436448841) (lf 140754200363192) (lf 11879686309))) (node (node (lf 110510650499207) (lf 4228341787) (lf 68725718556749) (lf 3277079)) (node (lf 14295474325) (lf 11953940561512800755716) (lf 55531981545509) (lf 3285391)) (node (lf 125906229436549) (lf 1695949) (lf 7449927727) (lf 123158724870216)) (node (lf 7449600047) (lf 1728595) (lf 68727731888189) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 3288670225) (lf 121510330671253) (lf 69827176546398)) (node (lf 113809185431687) (lf 8389107741) (lf 139103053652125) (lf 3162411)) (node (lf 101165137297544) (lf 47833655336967) (lf 60480052314150) (lf 1277980)) (node (lf 26940786663461) (lf 13758931085) (lf 1007699) (lf 126458870415456))) (node (node (lf 7231862348606289805445) (lf 1482805) (lf 1108003719927611542) (lf 141304224751841)) (node (lf 3422740499) (lf 1135011022429847708) (lf 140202833862875) (lf 3227975)) (node (lf 990878240020267148) (lf 127008023044231) (lf 128108608430249) (lf 1753174)) (node (lf 1532077) (lf 14966972615) (lf 1126035161941164210) (lf 1532077))) (node (node (lf 13355901063) (lf 4161159206) (lf 9224371956933029675162) (lf 3211529)) (node (lf 46732801187861) (lf 499761) (lf 1153045214564942032) (lf 3277151)) (node (lf 55528894341157) (lf 128107132035271) (lf 68726792429645) (lf 139649252048936)) (node (lf 11611185293) (lf 5436416017) (lf 8389615675) (lf 11611185293))) (node (node (lf 92918464454789) (lf 12685107355) (lf 105181121517887267174711324) (lf 3326235)) (node (lf 99516339626117) (lf 112713432342661) (lf 55531914428452) (lf 3187075)) (node (lf 3154452519) (lf 1679437) (lf 69826438291503) (lf 138551887888456)) (node (lf 11879702671) (lf 6107619411) (lf 68727664771132) (lf 11879702671)))) (node (node (node (lf 2483200005) (lf 97318524493969) (lf 990909030104334484) (lf 572024230268092478)) (node (lf 97316510998665) (lf 68723570745373) (lf 1826911) (lf 3309867)) (node (lf 1270064576834273307) (lf 12027664488512367419398) (lf 131407143297191) (lf 116558702215196)) (node (lf 26391030841352) (lf 1695823) (lf 679987) (lf 126459138850916))) (node (node (lf 4764803079) (lf 32988906012692) (lf 6376104027) (lf 141304157634784)) (node (lf 10403094675) (lf 8523341883) (lf 140202699612375) (lf 3162443)) (node (lf 237585) (lf 1646665) (lf 136904835670185) (lf 2031736)) (node (lf 3288703013) (lf 16040714383) (lf 17114783975) (lf 3288703013))) (node (node (lf 40134925950983) (lf 12416622761) (lf 68725718605909) (lf 3244301)) (node (lf 10537312403) (lf 55530505183301) (lf 140752589668560) (lf 3162467)) (node (lf 10773348927599370608644) (lf 8560226109437932765320) (lf 139104127590573) (lf 123157382692916)) (node (lf 1433647) (lf 114912858284177) (lf 13946306041455445753914) (lf 1433647))) (node (node (lf 11342585993) (lf 1548349) (lf 139103053766869) (lf 3293473)) (node (lf 1237015) (lf 125908377247941) (lf 130307497435301) (lf 3342715)) (node (lf 6912548903) (lf 6241755205) (lf 131407143362735) (lf 125358553464916)) (node (lf 12819226767) (lf 14295916691) (lf 141304224653533) (lf 12819226767))))) (node (node (node (node (lf 155653) (lf 26941189333009) (lf 1744981) (lf 1153060609606910140)) (node (lf 9887797112474236461060) (lf 68723570860085) (lf 123709890928797) (lf 3309861)) (node (lf 14429642887) (lf 1026932878649892996) (lf 1062977070777794724) (lf 117657408552976)) (node (lf 96218610196615) (lf 3984911095072614285324) (lf 7449976881) (lf 123159664394326))) (node (node (lf 11074084997) (lf 3959857203) (lf 51682885648406) (lf 9445881521099733975230)) (node (lf 936845489248256136) (lf 103915996946589) (lf 69825498701903) (lf 3178821)) (node (lf 1946378261) (lf 113812943986823) (lf 9076870068535266164902) (lf 136349911810076)) (node (lf 128105521225897) (lf 7449731143) (lf 2023603) (lf 138553901154406))) (node (node (lf 10134560903) (lf 828761849185206420) (lf 14967087323) (lf 3252619)) (node (lf 14161240211) (lf 8523341871) (lf 1144037465621446862) (lf 3342667)) (node (lf 1351717) (lf 43985364631620) (lf 1117020815994978472) (lf 116559507521576)) (node (lf 7315234853) (lf 6510223439) (lf 140754200477928) (lf 7315234853))) (node (node (lf 9740205138888510980100) (lf 4228358203) (lf 53332555767837) (lf 3293461)) (node (lf 117110136283283) (lf 46734412128261) (lf 1876069) (lf 3309933)) (node (lf 125905424130181) (lf 745549) (lf 1957999) (lf 139650057355316)) (node (lf 3154436111) (lf 1008921229322191048) (lf 17114816699) (lf 3154436111)))) (node (node (node (lf 1204357) (lf 26941055115281) (lf 46734747664404) (lf 2089087)) (node (lf 112710479093893) (lf 8389107765) (lf 139103053717709) (lf 3260711)) (node (lf 101165137297544) (lf 56630151028807) (lf 60480052543558) (lf 136349106503696)) (node (lf 95668787273862) (lf 14027432077) (lf 7382630448) (lf 138552827412566))) (node (node (lf 11074183301) (lf 12550840499) (lf 1108007568553951430) (lf 141304359002361)) (node (lf 1812111379) (lf 851282596235411612) (lf 12913288357932669026382) (lf 3342661)) (node (lf 4093878285) (lf 127008023109831) (lf 128108608659625) (lf 1474612)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 1859795) (lf 8560118009301034107016))) (node (node (lf 11208351879) (lf 4228276247) (lf 16846151899) (lf 3326211)) (node (lf 46732801122323) (lf 4228358193) (lf 6510338141) (lf 3277149)) (node (lf 55528894308389) (lf 43985364615176) (lf 7315693613) (lf 126455112319016)) (node (lf 12685025453) (lf 6510223437) (lf 2056315) (lf 12685025453))) (node (node (lf 11342520455) (lf 8254906427) (lf 51132995575837) (lf 3293463)) (node (lf 12147925125) (lf 11953940565911115702276) (lf 59930162274341) (lf 3309935)) (node (lf 810742502202318980) (lf 1794253) (lf 8523735119) (lf 125357748158536)) (node (lf 4058562945784431820814) (lf 5839167571) (lf 68726792364093) (lf 4058562945784431820814)))) (node (node (node (lf 1409359877) (lf 401449) (lf 120960574963908) (lf 69827176546366)) (node (lf 113261375774854) (lf 33538661785629) (lf 9298167940976811344076) (lf 3195179)) (node (lf 12349259912) (lf 56630687948871) (lf 131407277777095) (lf 92369446043676)) (node (lf 22542605918217) (lf 15906611405) (lf 1007667) (lf 136354475212896))) (node (node (lf 1105927) (lf 33538661834789) (lf 1108007568553853078) (lf 141304291885304)) (node (lf 5570224147) (lf 1135011022027194524) (lf 123710025162959) (lf 3260743)) (node (lf 990895282651873428) (lf 963883583378350214) (lf 136904835899593) (lf 1835104)) (node (lf 1532079) (lf 16040714439) (lf 17114800375) (lf 1532079))) (node (node (lf 13356032135) (lf 4161159190) (lf 1810525) (lf 3227913)) (node (lf 46732801122309) (lf 4161241136) (lf 123709958095056) (lf 3293535)) (node (lf 55528894275589) (lf 128106595131529) (lf 68726792429613) (lf 109963242962996)) (node (lf 15906218149) (lf 6510223377) (lf 8523833435) (lf 15906218149))) (node (node (lf 110510650499205) (lf 12819325083) (lf 123709890978005) (lf 3178785)) (node (lf 117108525670533) (lf 125908377215173) (lf 59380406452260) (lf 3219847)) (node (lf 25841275035655) (lf 5436448837) (lf 13503584176538181550126) (lf 139651399532616)) (node (lf 12819226791) (lf 5839151123) (lf 563017030879117372) (lf 12819226791)))) (node (node (node (lf 4630683653) (lf 97318390276241) (lf 120960574849172) (lf 141304358985967)) (node (lf 792713258540826760) (lf 95509714816837451367415836) (lf 53332690034775) (lf 3326251)) (node (lf 120407060603027) (lf 12027736546106405347334) (lf 9076870068535266394310) (lf 117658213859356)) (node (lf 26391030824968) (lf 5436465223) (lf 67076786634802) (lf 136354743648356))) (node (node (lf 2617434119) (lf 29140413874196) (lf 8255152219) (lf 3162371)) (node (lf 12013707411) (lf 516143) (lf 140202699579599) (lf 3195211)) (node (lf 6509797393) (lf 44535120453701) (lf 1117020816129425608) (lf 2064508)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 17114783959) (lf 4094042157))) (node (node (lf 40133315338245) (lf 136901614280873) (lf 51133398294557) (lf 3178773)) (node (lf 12147925139) (lf 55531042054213) (lf 140752589652176) (lf 3228003)) (node (lf 99517413531813) (lf 1044945627757707400) (lf 130307497500845) (lf 125356405981236)) (node (lf 3288719399) (lf 123709085573265) (lf 17114833147) (lf 3288719399))) (node (node (lf 13490069641) (lf 4094124085) (lf 121510733455517) (lf 3178789)) (node (lf 5838659603) (lf 117111747289221) (lf 1062977070778040516) (lf 85771570872336)) (node (lf 56627600613383) (lf 7315497029) (lf 139654017630414) (lf 126458065109076)) (node (lf 16040583343) (lf 14698602707) (lf 141304224653501) (lf 16040583343))))) (node (node (node (node (lf 155655) (lf 3288719401) (lf 51132995510293) (lf 1153060609606779068)) (node (lf 86321394720901) (lf 68723570860061) (lf 139103322218701) (lf 3326245)) (node (lf 117657878806662) (lf 1026937276964839556) (lf 1892455) (lf 123154966773776)) (node (lf 127005338443943) (lf 14027432133) (lf 7315529777) (lf 125358687682646))) (node (node (lf 13221568645) (lf 3557187603) (lf 47834259308566) (lf 9445881521099197104318)) (node (lf 936845489248239752) (lf 139100905971885) (lf 69825364451415) (lf 3227973)) (node (lf 51131384569883) (lf 127008023060679) (lf 9076870067985174806694) (lf 138548935098396)) (node (lf 6789194545579406164104) (lf 5302181903) (lf 2056419) (lf 139653412798566))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 16846135515) (lf 3260675)) (node (lf 1220629) (lf 12819316910) (lf 1144036915530088654) (lf 3211601)) (node (lf 29140078370853) (lf 360328107062231048) (lf 1941613) (lf 117659019165736)) (node (lf 7315365933) (lf 5436465169) (lf 140754200477880) (lf 7315365933))) (node (node (lf 9740205152082650513412) (lf 4094124083) (lf 68725987057741) (lf 3326229)) (node (lf 10537312389) (lf 55531042021381) (lf 59930162520133) (lf 3342701)) (node (lf 125906229502117) (lf 745551) (lf 8523735143) (lf 116561655005256)) (node (lf 7449468967) (lf 941365585509941392) (lf 2072701) (lf 7449468967)))) (node (node (node (lf 1204359) (lf 3288703017) (lf 414377900465750036) (lf 69827243532351)) (node (lf 918828891648401540) (lf 4094009373) (lf 121510330736797) (lf 3309863)) (node (lf 10067542152) (lf 43435608825863) (lf 60480052543526) (lf 138548129792016)) (node (lf 126455515504774) (lf 14832738501) (lf 7248412720) (lf 139652339056726))) (node (node (lf 13221666949) (lf 12148170899) (lf 999917328870719638) (lf 141304359002337)) (node (lf 3422724115) (lf 1135011022429913260) (lf 12913288357382577635406) (lf 3162439)) (node (lf 6241624093) (lf 118211393151111) (lf 136904835915977) (lf 1638472)) (node (lf 163831125229612) (lf 14966989007) (lf 1859763) (lf 163831125229612))) (node (node (lf 13355835527) (lf 3422871575) (lf 14967070875) (lf 3350935)) (node (lf 29139004465157) (lf 516157) (lf 6510338129) (lf 3342685)) (node (lf 55528088969221) (lf 114912455614661) (lf 8389501005) (lf 136350717116456)) (node (lf 15906250925) (lf 5436448785) (lf 8523849851) (lf 15906250925))) (node (node (lf 13490004103) (lf 4501284810151336230938) (lf 68725718556701) (lf 3326231)) (node (lf 14295408773) (lf 117111747322053) (lf 59380406698052) (lf 3342703)) (node (lf 1026915284316102788) (lf 1794255) (lf 8523735087) (lf 126457259802696)) (node (lf 11879702695) (lf 6107603027) (lf 68727664902236) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 3288670225) (lf 120960574963860) (lf 69827176415294)) (node (lf 5435957257) (lf 68723570810925) (lf 8265136760400524181660) (lf 3244331)) (node (lf 12349243528) (lf 56630151012359) (lf 128108608413863) (lf 98966515908636)) (node (lf 26391030841380) (lf 15906480269) (lf 811091) (lf 138553498501216))) (node (node (lf 1543577607) (lf 33538661720085) (lf 9076798001593970114710) (lf 141304291885280)) (node (lf 3025491222364862709779) (lf 1564735) (lf 140202833862871) (lf 3293511)) (node (lf 8117414155484147122316) (lf 1035941177416278150) (lf 136904835899561) (lf 1867876)) (node (lf 12483674284) (lf 13893165199) (lf 16712130791) (lf 12483674284))) (node (node (lf 7305658333200028598407) (lf 3355754518) (lf 53332555817045) (lf 3293449)) (node (lf 10182836931262867980292) (lf 1613893) (lf 140752589668572) (lf 3318163)) (node (lf 10773132750418941878276) (lf 1044949476249747652) (lf 13429788191944442740780) (lf 116560312827956)) (node (lf 15906349229) (lf 101553310987325458780586000) (lf 8523833403) (lf 15906349229))) (node (node (lf 11342520453) (lf 12550824091) (lf 139103322218715) (lf 3211553)) (node (lf 117110136348821) (lf 117111478853765) (lf 130307766132933) (lf 3277179)) (node (lf 56628003282983) (lf 6241787981) (lf 140203773452495) (lf 117661971955796)) (node (lf 11745419407) (lf 14430150867) (lf 68726725247036) (lf 11745419407)))) (node (node (node (lf 4630814725) (lf 97318457409704) (lf 1761367) (lf 141304358887647)) (node (lf 936828446616682632) (lf 103916399665309) (lf 69825498701915) (lf 3277117)) (node (lf 102265051635858) (lf 12027736550504854511622) (lf 9076870068535266394278) (lf 123155772080156)) (node (lf 128104447402149) (lf 6376005711) (lf 2056439) (lf 138553766936676))) (node (node (lf 4764917767) (lf 32988905898004) (lf 6376087635) (lf 3187075)) (node (lf 10403111059) (lf 1040447) (lf 1008928926708973774) (lf 3244363)) (node (lf 794653) (lf 40136939708425) (lf 1117020816129425576) (lf 2080894)) (node (lf 7315267629) (lf 1712209) (lf 16577781975) (lf 7315267629))) (node (node (lf 40134925950981) (lf 16711622837) (lf 68725718605853) (lf 3195157)) (node (lf 14295408787) (lf 46734143692805) (lf 6913040483) (lf 3309923)) (node (lf 125905692598437) (lf 1044949476249747592) (lf 139104127393965) (lf 126455917625396)) (node (lf 4228259887) (lf 123709085556937) (lf 16980599003) (lf 4228259887))) (node (node (lf 110512261177481) (lf 4094124061) (lf 139103053766813) (lf 3195173)) (node (lf 5838659591) (lf 125907840311429) (lf 1062977070778040484) (lf 1179664)) (node (lf 6912598055) (lf 5167947789) (lf 131407076245678) (lf 136353669906516)) (node (lf 16040452239) (lf 14430134419) (lf 141304224522429) (lf 16040452239))))) (node (node (node (node (lf 141838207991812) (lf 401455) (lf 50583239802948) (lf 1139548160517701820)) (node (lf 95118293082253) (lf 4094074925) (lf 123709890863261) (lf 3211559)) (node (lf 12416376981) (lf 1630279) (lf 56631493189671) (lf 125353990062096)) (node (lf 127004935774343) (lf 14832771277) (lf 7382859856) (lf 126458199326806))) (node (node (lf 11074117765) (lf 483379) (lf 51682885550102) (lf 9445881518900173848766)) (node (lf 1204243) (lf 139100905971869) (lf 69825364418639) (lf 3260741)) (node (lf 4093878293) (lf 118210990497927) (lf 136904835916005) (lf 139648446742556)) (node (lf 8560081976655523119240) (lf 7449862223) (lf 2056403) (lf 139654620758136))) (node (node (lf 13355786375) (lf 846777897163456660) (lf 14832853147) (lf 3293443)) (node (lf 29139004465171) (lf 17047216314) (lf 1843297) (lf 3178845)) (node (lf 55528357437477) (lf 40136872591368) (lf 8389501029) (lf 123156577386536)) (node (lf 3984766962290204639244) (lf 53331750395977) (lf 136905708339384) (lf 3984766962290204639244))) (node (node (lf 9731907719) (lf 8254890043) (lf 68725987057693) (lf 3211543)) (node (lf 12147990677) (lf 11953868503918762827780) (lf 59930162520101) (lf 3211631)) (node (lf 125905692565637) (lf 181425459019852) (lf 7449927759) (lf 117661166649416)) (node (lf 4228243471) (lf 1008921229322190992) (lf 68727732019293) (lf 4228243471)))) (node (node (node (lf 9798992004) (lf 401453) (lf 50583239688212) (lf 69826438225983)) (node (lf 918828892453707908) (lf 8389107757) (lf 139103053717661) (lf 3326247)) (node (lf 12349259924) (lf 56630687899719) (lf 56631426072614) (lf 139647641436176)) (node (lf 1384489) (lf 15906480325) (lf 1007715) (lf 125359358771296))) (node (node (lf 13221798021) (lf 102266662445202) (lf 1108007568553951382) (lf 141304358969569)) (node (lf 5570207763) (lf 1135011022429913244) (lf 123710025195735) (lf 3211591)) (node (lf 846763051944411276) (lf 127007486173319) (lf 136904835915945) (lf 1736788)) (node (lf 1433773) (lf 16040730831) (lf 1728691) (lf 1433773))) (node (node (lf 11208417415) (lf 4228177943) (lf 14698569883) (lf 3178761)) (node (lf 46731190509573) (lf 516145) (lf 53332622934096) (lf 3211615)) (node (lf 29140078338053) (lf 110514274869385) (lf 8389500973) (lf 138549740404776)) (node (lf 12684992677) (lf 6510223433) (lf 8389615707) (lf 12684992677))) (node (node (lf 9731907717) (lf 12819341499) (lf 105181121531399715726917660) (lf 3195163)) (node (lf 14295670933) (lf 125907840344261) (lf 59380406698020) (lf 3252619)) (node (lf 1368103) (lf 14631420108) (lf 69826438291535) (lf 136352864600136)) (node (lf 12819243183) (lf 5704933395) (lf 68727664902204) (lf 12819243183)))) (node (node (node (lf 4630585349) (lf 401425) (lf 117112082825364) (lf 69826371108926)) (node (lf 2951695233922430500872) (lf 68723570810909) (lf 9298167940976811278492) (lf 3260715)) (node (lf 1270064574820999186) (lf 56630687883271) (lf 127008828350631) (lf 109961632350236)) (node (lf 22542538801160) (lf 8707854109071898083468) (lf 811059) (lf 139653010145376))) (node (node (lf 2617319431) (lf 32988906012708) (lf 1794139) (lf 141304291852512)) (node (lf 10134659219) (lf 516155) (lf 140202833862863) (lf 3342663)) (node (lf 990895282651824268) (lf 1035945575865442438) (lf 128108474212521) (lf 1884262)) (node (lf 1417261) (lf 16040845519) (lf 16712130775) (lf 1417261))) (node (node (lf 1122313) (lf 4161060886) (lf 68725987057755) (lf 3326217)) (node (lf 10182981046450943836164) (lf 46734412161093) (lf 1153045214564942032) (lf 3342687)) (node (lf 10773348923201055662084) (lf 936859236700815496) (lf 139104127590605) (lf 117659824472116)) (node (lf 15906218125) (lf 123709085573321) (lf 8255135803) (lf 15906218125))) (node (node (lf 13490004101) (lf 9224227824150620029082) (lf 123709890977949) (lf 3244321)) (node (lf 117110136283269) (lf 125907571875973) (lf 128108474179749) (lf 3309947)) (node (lf 2751782919) (lf 7315529805) (lf 140203773452463) (lf 123159530176596)) (node (lf 16040452263) (lf 14698586323) (lf 141304224768221) (lf 16040452263)))) (node (node (node (lf 9463472261) (lf 1466419) (lf 52232641372183) (lf 9445881521099734106334)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 53332690001999) (lf 3309885)) (node (lf 119859250946194) (lf 118211393167559) (lf 8781695141208057757862) (lf 125354795368476)) (node (lf 101716705222823) (lf 7449747535) (lf 2023651) (lf 139653278580836))) (node (node (lf 4765048839) (lf 846777897163571364) (lf 8255168603) (lf 3195139)) (node (lf 12013723795) (lf 8523341871) (lf 1144037465621479638) (lf 3260747)) (node (lf 794641) (lf 44535120453641) (lf 1049465172316979368) (lf 98967321215016)) (node (lf 4094009381) (lf 53331750412361) (lf 2039929) (lf 4094009381))) (node (node (lf 40134926016521) (lf 16711622825) (lf 53332555767885) (lf 3227925)) (node (lf 99516339626131) (lf 55530236715013) (lf 194620404039779) (lf 3342691)) (node (lf 99517145063557) (lf 1044949476249731208) (lf 130307430383788) (lf 136351522422836)) (node (lf 7449485359) (lf 114912724066449) (lf 16980598971) (lf 7449485359))) (node (node (lf 13490266249) (lf 8389107771) (lf 123709890928845) (lf 3227941)) (node (lf 1252047976952643590) (lf 125908377182341) (lf 1044961022799544484) (lf 98965710602256)) (node (lf 6912532487) (lf 7315628109) (lf 139654017433774) (lf 138552693194836)) (node (lf 1450033) (lf 14698569875) (lf 139104127525053) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10823d5c30f0841 0x91a3d6c313093e 0x18523d7c0f102be 0xfac21147b18b9a) (w 0x17b42c884068f67 0x151c16d84f28f6b 0x1ee62c886148f6f 0x1eee0368077001d)) (q (w 0x1ef62dd84bb0855 0x1efe287859704a9 0x9423e0c30f084d 0x55c0d682c302e2) (w 0x18f4321867b0d2a 0x1f0e003863b0c82 0x187a3e2c5650c25 0x47a3e3c5a10b4e))) (q (q (w 0x1f26098813704e2 0x18543e5c59304a5 0x1f3e2cc84228f9b 0x105401680e1001d) (w 0x169c20a47d18826 0x94a3eac6010fa7 0x176c30047d78442 0x1f6e1f584088fb3)) (q (w 0x17c23eec5bb085d 0x168421947df8b9a 0x12cc18f842d885a 0x3dc17a84168867) (w 0x1a2e374868a8fc3 0x142a3f1c62b0fb1 0x3bc20a47e589ba 0x97c29c85c88fcf)))) (q (q (q (w 0x1fae37986ba8fd3 0x1d323f6c5db0c09 0x18123f7c25904ba 0x1fc631685db054a) (w 0x13c23f9c32700a9 0x14dc27d47f58b2a 0x1fe619284308fef 0x1d7a3fdc2ed0825)) (q (w 0x1fbe3f7873f04be 0x10b23fec5db0c05 0xaf430a47ff864e 0x200e31687ec9003) (w 0x1c62337c6f30cdd 0x902402c71501de 0x78c12848078b46 0xbb420d41e383ce))) (q (q (w 0x2026110823a83cf 0x202e3b280ef0ea5 0x1e02324c6490cd5 0x1b02335c76301de) (w 0x6b41b386990daa 0x203e2db85c4901b 0x3a408c22d0481 0x193434d4813864e)) (q (w 0x16dc2e3469b835a 0x205e1fa8414902b 0x181240cc59709e1 0x3a43aa481b854e) (w 0x10523aac80501ce 0x12341b74805891e 0xe141ae481d88f6 0x1934336481f86b6))))) (q (q (q (q (w 0x1d0412f876e8cdb 0x1234070841a9043 0x1ee4205482385da 0x209e2a28608904b) (w 0x18523ffc4af0ffd 0x177422848298ba6 0x20b62cc840a9057 0x171234cc6990359)) (q (w 0x122440d482f8b66 0x20ce1c6836e9063 0x46c22848358886 0x404007411b87fe) (w 0x20e639888378206 0x20ee19583210ecd 0x79a3e8c81d0fa1 0xe1c20d483d891a))) (q (q (w 0xdbc3dd82ed06be 0x18d241fc3f707f2 0x110c23c84450c52 0x105c20a82ed06de) (w 0x374007483f907e 0x20fe41f884181da 0x432421c13d0e35 0x151c2fa484580f6)) (q (w 0x212602b8114908f 0x1f4417d8445092d 0x16c43e8c417082a 0x41c0808837045e) (w 0x105c41a84149097 0xfd421788359082 0x41c3e88836909b 0x17dc2d847d187ea)))) (q (q (q (w 0x41c0808415045e 0x9422fbc3f5109a 0x364007484f857a 0xa2c3ef485181ca) (w 0x21560a5823690a7 0x20fa42bc0e50229 0x146428a80530642 0x216617984fe907f)) (q (w 0x128442785931001 0x21762ed861e90b7 0x1a5442fc6ef0c81 0x74c2b04861800e) (w 0x6d2431c4fb09fe 0x1af2432c29f054a 0x217e1b3800710be 0x218a433c01d032d))) (q (q (w 0x88411b486985fe 0x21b637786bc90d7 0x1082437c58f09dd 0x15c05148718942) (w 0x21d62ab84fa90e7 0x94243bc55709f9 0x88412848798b2e 0xa8415481b490f7)) (q (w 0x21fe0fa809290fb 0x192a440c14b09e1 0x1654276464b8c9a 0x2042441c4070c9b) (w 0x52c0ca481181be 0x221e1f58420910b 0x17b23dbc14b0f6d 0xaf443d48898b9a)))))) (q (q (q (q (q (w 0x22362ee85b09117 0x223e23180d10811 0x22460f6819f0315 0xd220cfc19f0439) (w 0x153c2f74893879e 0x17ba44bc28b112b 0xb6c20348998b06 0x190c32080069137)) (q (w 0x190e2a3876a8c83 0x17b244ec02f02d5 0x6140da489f86f6 0x218643081ac9143) (w 0xd0a451c5930471 0x1a540d648a5879e 0x10242c885ec8d2b 0x22a62c784ec914f))) (q (q (w 0x6d235ec6bd06cd 0x17c214ec2a3053a 0x22b620388ab8b22 0x1e7a457c2db0685) (w 0xb12458c79d0c56 0x156c27e48b38362 0x22de1098884916b 0x209245cc1cf0481)) (q (w 0x30411748258932 0x22ee1e788ae8183 0x13f245ec085026d 0x164c30a48bf8ab2) (w 0x101a461c84f1183 0x18ec00348c588be 0xb54203463b8c7a 0x1e142a2859109f6)))) (q (q (q (w 0x18f642385f50be2 0x952463c5db0c41 0x114c20a48c98442 0x166412a48cb818a) (w 0xbfc27f48cd884a 0x23462cc8424919f 0x10ba469c28b0bdd 0x164c2f848d58932)) (q (w 0x106a46cc23911af 0x12843a848db85fe 0x2241f148dd8e8a 0x1c5246fc09b0146) (w 0x1bfc46f88e1827a 0x1d4c449805700be 0x216c3ab83250656 0x62c31581f50ec6))) (q (q (w 0x97c3f788910ec2 0xc1c2df816f04ba 0x16d42e384c700a6 0x14542da85c30a2a) (w 0x1d5e037809c8dff 0x13ea3f7c05f1125 0x155c43b88e3913a 0x5ac18084fe91cb)) (q (w 0x17742d8822f0016 0xf8a473c8e506de 0x1c1c051809b0716 0x1dac449805700be) (w 0xfec1b748e9898e 0x239647288e711d7 0x1dca473c16f1115 0xc1c47488e71176))))) (q (q (q (q (w 0x23940fa862b1122 0x6bc0d985c30bee 0x171c12f80530316 0x222c3c048e78462) (w 0x17dc315816f11ce 0x14c0c581b30b86 0x239e11885c704be 0x1d0c41088bb0e91)) (q (w 0x6cc2fb88e511ce 0x170c12f818b035e 0x16d42df832b0b8e 0x145c28a8053060e) (w 0x216a2fbc6ff0462 0x17de2fb873102de 0x17dc2e1862b0e79 0x1cc22fbc5150b6a))) (q (q (w 0x18ac39e885b064a 0x17dc28a85b50b86 0x8e22fbc73b02de 0x208614b86ff81a2) (w 0x214a45dc5470bd9 0x23962fb885388c2 0x239e2fb85cd1001 0x2132474c3f5085d)) (q (w 0x16d4398884d8656 0x239c250872f00a6 0x128440048e591ca 0x23b639888e78b9a) (w 0x23b419583f51095 0x171c12f818b0366 0x145c28a80530b6a 0x8c42fb85e5098e)))) (q (q (q (w 0x214c397484b91ca 0x212e39e85f71096 0x1b3a429c0570215 0x12b43f5c3670fd6) (w 0x1d5e0428756895b 0x18f6230828b0c79 0x72c472c2710559 0x23b605081370262)) (q (w 0x7b404c819f0229 0x1cd43db87288133 0x13ec04c80a300f2 0xc0447680870ac2) (w 0x8c42f288510eae 0x4f438883390806 0xeac1da84930dfa 0xce4199836906da))) (q (q (w 0x100c2f284c700a6 0x1fc08a4099827e 0x1bf21dac25f033f 0x21440994493827e) (w 0x18a4221844d0e22 0x28c1ef836f0bc2 0x7b40fa81f3055a 0xab603d81af0366)) (q (w 0x10221dac3b50315 0xc8415683b5018a 0x179428c80530b6a 0x1cb42fb84610462) (w 0x18f41f580990926 0x17dc28a85171096 0x3e42124099827a 0x224c43986fc855b))))))) (q (q (q (q (q (q (w 0xce419983ab0fde 0x20fc39643b5860e 0x62c0f98729076a 0x14c2da825f1122) (w 0x26604c872f098e 0x97c04c81f50315 0x145402985b50b8e 0x7d62c884208133)) (q (w 0x7cc31485cb0be1 0xa2c2e3825f0316 0x151c39a43b588c2 0x133c1e7872c889b) (w 0x14c23083b50932 0x20d43e88628876b 0x97c0c581f3109a 0x14c2da85c707ea))) (q (q (w 0x179426385190a2a 0x1cba28bc32b0bee 0x2641928517076a 0x146428a85b51096) (w 0x9742e340998bee 0x16d428bc72b076b 0x1c6204cc0990a2a 0x4f43934519827a)) (q (w 0xabc0d882b28bef 0x145404c85c2855f 0x16d42e140998b6a 0x106a28ac5150567) (w 0x264399463d85aa 0x145628a873d0c5e 0x17c23dbc3f5082d 0x1fbe14b87d188da)))) (q (q (q (w 0x20d611d859709dd 0x1866285858f0c31 0x8fa41fc5950a15 0x73430185a90392) (w 0x21361e883489097 0x1022439c5650c21 0x1384290489188da 0x6d2476c5b50a4e)) (q (w 0x12cc21548ef8aee 0xfec257842a91e3 0xb6c3fa840a91e7 0x23de16a850091eb) (w 0x91a47cc4dd0a19 0xecc2bf48fb8286 0x23fe0e8813691fb 0x24062b785711019))) (q (q (w 0x171a481c5950a1d 0x163c28549058a5a 0x24262a28602920f 0x215a485c5cd0c21) (w 0x151c2f7485780ee 0x243e1838524921b 0x151c27949118ac6 0x16d429385c69227)) (q (w 0x245e0738246922b 0x109248cc3d10695 0x8c123491b9206 0x31447d491d8042) (w 0x7cc027818a923f 0x2486187842483e7 0x105a491c0470a41 0x16b411f492581de))))) (q (q (q (q (w 0x24a62d68242924f 0x136a495c3f51249 0x192c003492d8712 0x24be02f834a8c97) (w 0x90a498c32906b9 0x12d43ee48b99172 0x2c00481048fbb 0x24d62b285889267)) (q (w 0x18a247dc27911f5 0xf442c649378ac6 0x24ee01381369273 0xc3c49ec4dd0a1d) (w 0x114025809a927f 0x250e24084149283 0x22424a2c49909a9 0x9420b494781a2))) (q (q (w 0x17343094949822a 0x1e8c14887209297 0x1dc41488716929b 0xd9c43686a4929f) (w 0x151c2a6886d85d2 0x254e2d2850092a3 0x1896312859d0c4d 0x189e3b882db0f39)) (q (w 0x302025c04b10fd 0x16d448240c184ea 0x212e152884a84eb 0x1a323c647000d) (w 0x1914003463f8c7e 0x191634881ac800f 0x6b2348c6930359 0x1ae41b341ad8d2e)))) (q (q (q (w 0x1a5e35d83668d27 0xd9a35cc6bf06cd 0x1b0c1b346bb8d82 0x1afe36d84de86cf) (w 0x137a360c6df09bd 0x1b6426f46c38dba 0x1b6637a85d889bf 0x176236dc6f90bb1)) (q (w 0x1bc435645d98dee 0x191637886448d5b 0x137a349c6f10d25 0x1bcc32e44df8de2) (w 0x19f6379867c8cbb 0x18fa36ec6f30dc1 0x1bcc348463f8de6 0x1a5e37986968d23))) (q (q (w 0x197a329c6ef0ca5 0x1bbc33f465f8dde 0x1a2637786888cff 0x1ac2352c6ef0d49) (w 0x1bbc35f46b18dde 0x1a0637486808d7f 0x1aca353c6e90d4d 0x1ba400346b38dd2)) (q (w 0x6b637481ac800f 0x195235cc6e90d71 0x1b5433146558daa 0x19e636a86788cc7) (w 0x1ad2354c6d50d51 0x1b5436946b58daa 0x191e36a86468da7 0x1a1235dc6d50d75)))))) (q (q (q (q (q (w 0x1a8433846858d42 0x1a3e350868e8ce3 0x199232bc6a10cad 0x52c41a46658d42) (w 0x17d42a285008d43 0x106c20b84530b56 0x1b7e0a584f28dab 0x1b860a58819046d)) (q (w 0x1ba61fc82f5001d 0x1bbe24084150836 0x1bc6144828b0e49 0x1bce112822310c1) (w 0x1bd611e82390292 0x90c45c802302d9 0x12c425b836e8def 0x20d60ea86048df3))) (q (q (w 0xe3c2d3887f8abe 0x1f5420a841b120b 0x88411c49558902 0x85c2a3893892af) (w 0x188c0fd82c492b3 0x1d724adc5db10ba 0x57c121495d8aca 0x21fe43f860092bf)) (q (w 0x10624b0c3f9001d 0x164c42a496385aa 0x17544004965921a 0x7bc0fc809a92cf) (w 0x13bc2c785ec83df 0xfbc1f6885e83f3 0x25ae1e7834a92d3 0x1654123814309e1)))) (q (q (q (w 0x25b62078407018a 0x8e24b7c1d30abd 0x5ec4304971905a 0x176c311497382ea) (w 0x15940bc850c92eb 0x1274414497789ba 0xf0c1e5836692f3 0x25f60bc88f892f7)) (q (w 0x15524bfc24f0331 0x94a371c6bb0dc6 0x16ec4ba49818452 0x26161c9855e9307) (w 0x94a4c3c4b906dd 0x13942cd49898b32 0xa6c0d6869c9317 0x263601783028d3b))) (q (q (w 0x143a4c7c4990c29 0x264e26e899182f2 0x10524cac32306ad 0x2666247899781ea) (w 0x1ef24cdc3930c09 0x122c3fd499d863e 0x13742b2850a933f 0x66c275858c9343)) (q (w 0x26962c982509347 0x2924d3c17704a9 0x161a4d4c08500e6 0xf6405249ab8a8a) (w 0x26b6042807306de 0x24324d7c3a70b0d 0xa418149b18b9a 0x3d409b84190722))))) (q (q (q (q (w 0x26d62e885f09367 0x16ec31449b7850a 0x7740ef86129373 0x7740ed89a51377) (w 0x26f600d84f2934b 0x26fe2de83250855 0x6c173864b0d55 0x27062cb850e85cf)) (q (w 0x220a4e1c4dd0b35 0x26d24e2c55105c2 0xf428749b584fe 0x77c0ed88f8938f) (w 0x272e26e84ee9393 0x102420782e112d1 0x273e1d3850a939b 0x9424e3c03b138d))) (q (q (w 0x137427649d1856a 0x26f60a689bc93a7 0x27561bc837f09e5 0x146a4ebc37f09d9) (w 0x151430049d9864a 0x27762a984f293b7 0x166a4cbc3f5132d 0x17ba273c5e709ce)) (q (w 0xbc00745e79152 0x45e337811693bf 0x188a337c019032d 0xfd43fc49e18c72) (w 0xc1c24c842c93c7 0x279e27585f493cb 0x1c424f4c5d50c25 0xddc3da49eb891e)))) (q (q (q (w 0x82434c49ed86e6 0xfb420342018402 0x177e2ef860693df 0x13744be83a30a1d) (w 0xfd44df49f182f2 0x3e4183842c937f 0x27d6192835c93e7 0x105420b838d0605)) (q (w 0xd1a4fbc00b01c6 0x51c4ee49f985aa 0x1054419841693bb 0x128c24e86ba9067) (w 0x27f62b1861693f7 0x16323fec62b0ff9 0x16a412149ff8a8e 0x3e418384349403))) (q (q (w 0x10d42d585209407 0x25b413c88ac940b 0x11842a38882940f 0x282e18f836e9413) (w 0x1f82071c0e3001d 0x173c2f647e187ea 0x207c182835a941b 0x1f3615e87cc941f)) (q (w 0x148428d81f70315 0xd7440f83e68317 0x28441d6835c9423 0xd7401283549427) (w 0x285e0fd857c942b 0x1ff24c1c98310ba 0xf7c1ab499b9336 0x2422039c07305e2)))))))) (q (q (q (q (q (q (q (w 0xff4007490984f2 0x286e04481369433 0x273a50ec3af0afd 0xe3c18149cf8616) (w 0x288601f8318943f 0x288e15d817d04a1 0x142a512c17f04a9 0x17d2513c39f0736)) (q (w 0x12e42154a298a8a 0x28b60e181549457 0x182c28d85150a39 0xecc19a45158b66) (w 0x28c6179816c945f 0x902519c0fd0301 0xf5c26c4a3581ce 0x28e62b28586946f))) (q (q (w 0x171251dc5651215 0x6cc1644a3d8c62 0x18bc41742c7858e 0x20be2a385888593) (w 0x28fe03b80eb0229 0x21fa520c4810835 0xb6c5034a4389ea 0x1bde37b8114940f)) (q (w 0xd1a522c5470bcd 0x11c19a4a4785b6 0x248e02289229493 0x211a522c28b1489) (w 0x1bc08a48478516 0x2936036800e9497 0xcd2527c5330b8d 0xff4218842f0762)))) (q (q (q (w 0xc2c2854a518b6e 0x159430b4a538ace 0xbc27b816c94ab 0x43c021811494af) (w 0x28c617a8a3094b3 0xba252dc92909fd 0x5b252ec63b0d46 0x240c3d54a5f9172)) (q (w 0x214e06288529207 0x26628d80990a39 0x298629384e109f5 0x262518ca310835) (w 0x298e2da852709c2 0x104a532c56b0c21 0xfd42094a6785aa 0x29ae2d9897494d3))) (q (q (w 0x13c245cc8b914ad 0xbcc2094a6d85b6 0x1fbe2e687ee94df 0x29c621c843d0811) (w 0x2592539c4e10b61 0xb420a4a758516 0x8b44ef4a778826 0x184a53cc2470482)) (q (w 0x8842cd48999132 0x3cc17a841a94f7 0x15d4190851a94fb 0x5841234a7f8b72) (w 0xef42694a8184b2 0x22e04587c89507 0x5aa542c5bd0861 0x1fc0884a8783a6))))) (q (q (q (q (w 0x1fe62de87f89513 0x181a545c2f3082d 0xec42184a8d891e 0x16dc2174a8f885e) (w 0x2a4e12e82409523 0x29aa54ac98f085d 0x14b41594a6b8c56 0x10541c68416952f)) (q (w 0x2a6e19587bc9533 0x243254ec5630a15 0xaf43094a9f8516 0xace29382b29543) (w 0x106a551c2bd0f89 0x1442174aa588fe 0x15c0864aa78856 0xcb6196842c9553))) (q (q (w 0x2aae2db83f5154d 0x10c421683ad11d5 0x13c2db835d103e 0x15dc16248eb808a) (w 0x2abe15e8252955b 0x17345514ab18442 0x168427a85c29567 0x188a55ac7d51482)) (q (w 0x216a50bc61f142e 0x31411c485b82f2 0x2ae61448238956f 0xfd44cf4abb8442) (w 0x2afe0748804957b 0x111c20a4ac187ea 0xca41ad4ac3889e 0x16742d38aa6958b)))) (q (q (q (w 0x2b2624484d4958f 0x134a565c92d0c11 0xbcc20d4acd87ba 0x134a568c0ef159f) (w 0x1ffc1b74ad38762 0xfe420a47ff8866 0xcb6081832c95ab 0x2a2a56bc1d70ac1)) (q (w 0x138427f4ad987f2 0x2b7615e82d295b7 0x2b7e25885e108a1 0xe2420985a70c01) (w 0x1dc1ab4ae1870a 0x2086110882095c7 0x162a44ac28f1129 0x1712572c21707a2))) (q (q (w 0x7542b04ae784ba 0x2bae1fd8aa695d3 0x162a297c52f0b8d 0xa2c2fa4aed8426) (w 0x2bc6145823695df 0x14823fcc3fd0ff1 0xc942db818b11d6 0x2bce27088eb8a5a)) (q (w 0x140a57ac0e9102d 0xc841ae4af78286 0x1b41d683568643 0x10aa57cc103085a) (w 0x11842034afb866a 0x2bfe07c825495fb 0x10ba580c0ef102d 0x2a1c27d4b0387f6)))))) (q (q (q (q (q (w 0x2b62543c5ab09fe 0x1b40894ad981ba 0x2c1e07c810e960b 0x181c584c5450b19) (w 0x2c3631585c49617 0x1f62587c4810825 0x90a588c4810c5a 0xdac2604b1381de)) (q (w 0x2c5e24c84d2962b 0x2c660b080db0485 0x5aa58dc07f0225 0xcc450c4b1d83a2) (w 0x28662de842d085e 0xadc58fc0a910c1 0x2c861288a2304aa 0x17343ef84cb0c29))) (q (q (w 0x8ac11f4b23857a 0xfac2124b2582c2 0x2ca62dc851a964f 0x2cae1bf843906cd) (w 0x20324f1c5bd13c5 0x2272596c2c10586 0x227627e84fb039e 0x177e0da887d0bbd)) (q (w 0x2cbe06580d30c95 0xdba598c4611159 0x2cd61eb8b3387ba 0x18040ea826f0369) (w 0x1bcc11c4b378c0a 0x16ec1fd8a2a8de7 0x2ce620289569457 0x55a3fdc47f0ff5)))) (q (q (q (w 0x191c33f80fd134e 0x17d259dc6990d2a 0xee42be4b3d8386 0x2cf411b4b3f83fa) (w 0xfc2124b3d852a 0xc6a5a0c0fd04aa 0x1aec2ec4b438736 0x2d1e22987de968b)) (q (w 0x203a4afc0f712bd 0x12045804b498c62 0x2d362d782429697 0x181a5a7c25d0b91) (w 0x27625a8c54504f2 0x97440749d989c2 0x2d561c7830096a7 0x2c4a40ac25d1029))) (q (q (w 0x1f6a5abc5c70b46 0xcec2674b5988c2 0x2d761d9833296b7 0x2d7e0c383290a41) (w 0x209a5b0c38909f5 0x75c2af4b6384f2 0x31431e4b65872a 0x2d9e03f810c8c7b)) (q (w 0x13525b4c3ad09b5 0x4043fc4b6b896a 0x2b2e2428aca8ff3 0x10525b6c3f51285) (w 0xe5456b4b6f8906 0x2a461fa8a9095af 0x262586c5b31619 0xe1c57040998b6a))))) (q (q (q (q (w 0x29ce2da8a7295c3 0x2d5a58cc2591631 0x11a44e24b5784ba 0x29460068a50938b) (w 0x260a4cdc5db1335 0x16e44f049838b76 0x12fc1b684c293c3 0x147c2cf8522897f)) (q (w 0x147e1168b188987 0x266a291c3f913ed 0x11a44f6499b8c56 0xd6c0168a0e93db) (w 0x283e0a5880893ef 0x2c6622a845f06cd 0x206a440c4dd1101 0x1f4e24780f50fa6))) (q (q (w 0x18245b2cb65026d 0x27264e4819496e3 0x21725b9c1530475 0x11f440d4b758c5a) (w 0x22e4589481b8bba 0x17142d085a3124a 0x2c6245cc25d01de 0x226c5bbc40b165e)) (q (w 0x98c132825096f3 0x21e643c850c96f7 0xc0a0efc1df03ba 0x142a27bc02f09ee) (w 0x2dfe26e8b7d861e 0x10841a183e912c5 0x28d612c8a3492c7 0x12aa5c0c3890abd)))) (q (q (q (w 0x13b25c1c6970d9e 0x2e162ca82d90a92 0x952071c0f701c5 0x101a07bc0fb0452) (w 0x15ca5c3c469113e 0x196c06a4b8983ca 0x9640874b8b8c76 0x221c1ce8348971b)) (q (w 0x6e40ac48878612 0x2e4633d8158971f 0x43a525c0eb1495 0x2c4a5c9c10101b6) (w 0x1cf252fc0ef14be 0x2e5e3988b958942 0x1c42437c86f1219 0x14925ccc6fd0276))) (q (q (w 0x2c8a477c5b911de 0x2da426a4b238516 0x2e6e315885c96d3 0x2e7607d80fd1715) (w 0x162a5cfc4890c0d 0x29925d0c1db03ca 0x6f43714a658b22 0x17c25d1c5870b16)) (q (w 0xec07f4ba5851e 0x10b25d3c25304a2 0x10b25d4c04f00a6 0x23ca021c043008e) (w 0x18425d5c5bd064a 0x184a5d6c5d3094a 0x1adc18d4baf8f96 0x1294253880c9763))))))) (q (q (q (q (q (q (w 0xf841ed836e9767 0x2ed607c842287c3 0x2ede323868d0301 0x13025dcc6b90d95) (w 0x2eee21883b10886 0x193a4ecc52913b1 0x191c3414bbd8c76 0x16cc5cd4bbf82ae)) (q (w 0x2f0625386169737 0x2d125e1c3cf0b15 0x27362cd89cd0876 0x2d161df83090685) (w 0x4da5e2c14b0475 0x4325e3c1d703aa 0x1fca5e4c1030086 0x1fce0818ba90086))) (q (q (w 0x8dc11c8019177d 0x252c0f2887a9753 0x11a422c8b2d101a 0x161a5e5c2950506) (w 0x18462b58611073a 0xb6c205823509e5 0xc4459786c0979b 0x6cc1554bcf861e)) (q (w 0x54411b4bd1835e 0x2f560548b8a97a7 0x2f5e24f849b0d79 0x217a37fc2890dfd) (w 0x3b420d4bd985ae 0x5bc4874bdb85ea 0x1474029851a921f 0x1af4358831a8a37)))) (q (q (q (w 0x44c05b811497bb 0x2f860bc887a97bf 0x20325f1c0fd10bd 0x5e40cc4be58a9e) (w 0x2fa6076811497cf 0x67a5f5c30f0685 0x192c5d84bed81de 0x238e47184fc9763)) (q (w 0x3a5f7c0fb0845 0x43205cc02d0172 0x6fc348485190a2 0xaec4064bf18d0e) (w 0x2fd620f825697e7 0x7142774bf7927a 0xa1c34d4bf9837e 0x2ff658c8bfb84f6))) (q (q (w 0x213a5ffc07b06b9 0x22024e0c1791382 0xc3c4814c0185b6 0x2ef65de80629207) (w 0x246e18b80fd1235 0x17b2601c67f0d29 0x255a602c5cf08b2 0x301e1458115018a)) (q (w 0x230a604c28b12ad 0x29240864c0b8932 0x2fd44614a498862 0x2fd60bc82bd1382) (w 0x452606c69b0dd9 0x15a44064c0f818a 0x304e0a589ca9823 0x17342f74c158a8e))))) (q (q (q (q (w 0x306625084ce982f 0x264a5bfc56516fd 0x15244064993861e 0xf242c64c1b8a96) (w 0x307e10982d2983b 0x1402610c2db0815 0xac0b54c238286 0x309e22b84ce984b)) (q (w 0x13b2503c461140d 0x942516c4f1145a 0x11644f74c29844e 0x2c7e00c8b1e9857) (w 0x8260a382090335 0x13c60a682e509e1 0x30b60bd83171279 0x1082617c2b913d1))) (q (q (w 0x1902532c39b14ca 0x1632618c69502ee 0x10e42f64c338426 0xa0c2f74c358b9e) (w 0xad43124c378ba2 0x30ee10782d29873 0x9a408c4c3d851e 0x9a634886868233)) (q (w 0x161a61fc3750b19 0x9a40c04c418a8e 0x310e31c861e84d3 0x311615f82b90d31) (w 0x2e1a483c9070f89 0xe8c1b34b8787d6 0x236e07988da988f 0x1432624c0e71719)))) (q (q (q (w 0x5e407b4c4b8b1e 0x313e07e8640989b 0x21ea628c2b70d29 0x246a629c2d30322) (w 0x1c334491b82fe 0x15c4fc4c55974e 0x315e16e840e93f3 0x133a62cc1c50b19)) (q (w 0xb6c3fa4c5b879e 0x1bfc2cc888e8feb 0x31760698640911f 0xc6c01c803f0331) (w 0xe9c1ce858a98bf 0x318e01e8bd498c3 0x31961f587b30842 0x35462f80a9164d))) (q (q (w 0xd9c35e86650d62 0x31a600e819a98cf 0x1f42093c12705a5 0x3f432547d18522) (w 0x31b6316897498d7 0x27ba637ca5d080d 0x1aac1b382e90872 0x66401a8b2698e3)) (q (w 0x101a18bc17b062e 0x166a4ebc2e113ae 0x1b2c2374c738876 0xd942374c758d72) (w 0x31e62e785f098ef 0x3dc42f4c7b88b2 0xfc0cb4c7d82f2 0x3206363846e98ff)))))) (q (q (q (q (q (w 0x101a641c5d10bdd 0x17642cd4c8586f6 0xd9c16b8bb0990f 0xaf45fa825702ee) (w 0xfac21283a1094a 0x2f9c5c781969913 0x191c5d8868302f2 0x65c5c781989917)) (q (w 0x5c19e8a5c991b 0x17345c38366991f 0x8f2648c4a5094e 0x311a649c28702a2) (w 0x311430a86170876 0x10ec4004c478c8e 0xb4c1048c44992b 0x80409c812d00c6))) (q (q (w 0x259c1b386bb0cae 0x652104c6931902 0xaf45e04c81828e 0xf41bc82090746) (w 0xb943d983eb0842 0x270c18d420985b6 0x1af432586b10162 0x242c2e683a306ce)) (q (w 0xde464a8209007a 0xb943d984210812 0x8261f5840b05b6 0x6540a3829b05a5) (w 0x166c12582270402 0x2ec434f84dd02f2 0x108401e80fb0c8e 0xd9421d845b08b2)))) (q (q (q (w 0xb6c17287b307d6 0x272c0c888f88537 0x9f41358c1e8d3f 0x11bc26e859b139a) (w 0x1ac436380b10636 0xd9c35e86930c96 0xb9401e840906f2 0x2c61f5840b05b6)) (q (w 0x18b42ed89ab0c01 0xe6c229873b0e7a 0x102c14d80b10746 0x10843d982090812) (w 0x3102058c73307d6 0x192c1b3839b0746 0x108401e837901f6 0xa6c17287b307d6))) (q (q (w 0xfac20584090162 0x82611386988163 0xa6e2cd824d1919 0xf41bc80fb14b9) (w 0x270e4fe84c29357 0x1b04341843b0535 0x192c32383670537 0xc2419e830f01f6)) (q (w 0xf41bc83eb1356 0x74109819a9357 0x1ecc4d589cd802e 0x320a4d5c3eb0842) (w 0x219c52e49fd84fe 0x219e647830f02f2 0x2f0616e830910bd 0xfac20489ab0815))))) (q (q (q (q (w 0x191c14d40b18162 0xfac16e8bc10c96 0xf407d8867191e 0x192c623429b86f2) (w 0xc4c0ba880c9357 0x18e09f80629883 0x166a623cc810d29 0xe8c5764c8184ce)) (q (w 0x192c58c8c838736 0xfac210803d01f6 0x31a2647c2e50f66 0x320c5ee4c69802e) (w 0xf41bc80fb10ce 0x1084647829b08aa 0x102c05887b307d6 0x217a058c3eb0812))) (q (q (w 0xa6e067845b08d6 0x66a337c0130cdd 0x84c641c0130032 0x4a464acc65191f) (w 0xe8c2c34c978162 0x8c464b4c998736 0xaf410081269937 0xb5c1b34c9d92ce)) (q (w 0x2a43238c9c993f 0x326c203801b17aa 0x1ecc1f58421007a 0x1a5264dc2310162) (w 0xa1c11e42038406 0xb2c4604c9d828a 0x7411d823d0336 0x32741bc89ab002e)))) (q (q (q (w 0xa1c56e42cb8816 0x190432386950402 0x26ae64d872a9183 0x18541d185d306cd) (w 0xb044144c9b8c2e 0x51452e87c31782 0x88407d88090296 0xde43d98421007a)) (q (w 0x20a61f584090816 0x102441480030595 0x1ecc1f58421007a 0x222c0b888c08597) (w 0xfac210803d12ce 0x26ac06580d30f66 0x185a165c9ab0596 0x5143e148298ada))) (q (q (w 0xba23e1c14b0442 0x1b2c34986a70612 0x1a9e1bc846f0d8e 0xc2418786bb0d85) (w 0x1a8c18984de9183 0x166c46082e910da 0x137e1bc86a70bd2 0xc2446086bb190d)) (q (w 0x32861bf85549357 0x328e23484590d79 0x1c5a101c20b0405 0x65a105c7690912) (w 0x1a5410181db177a 0xa142f942038c82 0xd8463b42858ba2 0x25cc101819498ef))))))))) (q (q (q (q (q (q (q (q (w 0x2f043618c7292e7 0x1024205814b06f2 0xc3c1f582211012 0x21ec0c9834a98e7) (w 0x1b6c23782b706ea 0x52c5e7859b0876 0x1014366822107d6 0x6540b88694994b)) (q (w 0x102c1bc8a5c994f 0x5e45904ca98812 0xd8463b8c6e9957 0x10ec13386da98df) (w 0x1cec244871084cf 0x34c0a488088877 0x283c6398ca8995b 0x32be656864707d6))) (q (q (w 0x101c169833d12fd 0xfac11a8ca50426 0x32bc0688cad0c96 0x329a4bfc0fb01fa) (w 0x8dc143827b0402 0x32141b34ca58442 0x25fc63d8ca30bea 0x192c1f58ca5046a)) (q (w 0x32bc65686470c82 0x25fe18480fb01fa 0x101a642c19310f5 0x1b346374c9f993e) (w 0x5146554c6f8c96 0x3446378bb10442 0x2dec1014cb187d6 0x32c40ca82370376)))) (q (q (q (w 0x8846378bb102f2 0x3292658c0d107d6 0x191c6588cb38296 0xaec34a4cb18c82) (w 0x8442cd82d304d6 0x51465581410d86 0x19dc1108ca50516 0x32de1bd85f4996b)) (q (w 0x190432383eb1969 0x25fc6588cb301a2 0x32b43208647195e 0x101a4bfc0fd01f6) (w 0x32c60cd833d0536 0xd8464581391779 0xfac094840714ba 0x166a645c0fd01f6))) (q (q (w 0xb4a659c25104d6 0xcf46468cb9849e 0x5640df829b080e 0x32c632386831962) (w 0x166c10085d71781 0xcf416b8c8d049a 0x32c43418c97080e 0xc24323830f0d86)) (q (w 0xb2c4bf80b118ca 0x1ecc07d80fd0842 0x322c2104cb187d6 0x32c43d98c6507d6) (w 0xfac210897f0162 0x311a645c2cb0f66 0x49c12782bb056e 0x2c46328c8b0c82))))) (q (q (q (q (w 0xfac21082cb12fe 0x84c3d980fb01fa 0x322e2c985ec988f 0x2c462380cf1929) (w 0xb2c3d9842112fe 0x9ec4d5497f87d6 0x133c22a8b390466 0xcf419d82d70336)) (q (w 0x101a119c3eb0842 0x1ecc01e823316ee 0x8ce1f584210612 0x8e25adcb5b080d) (w 0x2f0411289ab1902 0x102c460c3eb1182 0x115422f8b19165e 0x8ca5bbc30907d6))) (q (q (w 0x11845ad42338426 0x8ce1f584210466 0x1ecc01e80fb195d 0x2d6e20283eb0842) (w 0x32940cc82351971 0x191c320813f177a 0x108401e80a901a6 0x8cc10987b307d6)) (q (w 0x2d6e1f58b5b0816 0x34c52e8373099d 0x2d6c20484070152 0x1ecc1f58421007a) (w 0x8ce165897f0466 0x4f463242cb992e 0x2d6e1f584070036 0x101c210801b18c5)))) (q (q (q (w 0x2d6a623c3eb0f66 0x25fc11980b10596 0x22145a18ba08467 0x25cc34c82030d6e) (w 0x894111864b0c8e 0x8f417282db038a 0x52c20586a10476 0x191c3208ca4838b)) (q (w 0xfac210803d0597 0x71406980cb0f66 0x52c21087b3007a 0x325c0e2c23307d6) (w 0x8cc5ad897e8467 0x802058c1c50162 0xc4446041c58446 0xb5c1888bc08467))) (q (q (w 0x25ce2ee836e9183 0x65a4bfc03918fd 0x25fc212803b006a 0x1bfc0e282d292ff) (w 0x3114365846f0512 0x5020e2c6bb0d72 0x8d462282d30422 0x7142554211828a)) (q (w 0x1a5c2c686cf0992 0x29c464e83790dc6 0x84c63084090816 0x8d61bd858c838b) (w 0x1ae663a837f187d 0x1ae2013c0271639 0xd9a35ccc610872 0x1b8a11ac97b046a)))))) (q (q (q (q (q (w 0x514266858d06f6 0x318411a8b2f12fe 0x126c1f581c50426 0x7142658406838b) (w 0xa4c11e41c587d6 0x3ec31d46cb828a 0x11bc35386c7084a 0x3ec05a446f86f2)) (q (w 0xe9c28886c2816b 0x31cc1b381710b36 0x192c3e18b3b0db2 0x2d400386471952) (w 0x2d046568281024a 0xde4110823914e2 0x5141f584090816 0x3ec21246a79012))) (q (q (w 0x21b432082330db3 0x11bc24f84a117ae 0x102c53883790d4e 0x8845a08cad0812) (w 0x32141a4423387d6 0xe841ce8c6f056e 0x10fc36b84ab0db6 0x32ac360859b0422)) (q (w 0x2cbc0688ca5028a 0x18ec33986410c8e 0x8845a082330196 0x1b6a108ccad07d6) (w 0x1444360859b04d6 0x2c2119c22110f6 0x71605881c50422 0x52c40480cb0595)))) (q (q (q (w 0x8846568b41038a 0x31841b341c587d6 0x12ac48085108423 0x203435f86cf02ea) (w 0xd22135c6bd0d2e 0x1b0417485110326 0xdec10842cb8d56 0x26d41008c7b0bea)) (q (w 0x10fc2cd42118516 0x1a6433c814088df 0xe9c32582ca8d4f 0x109413580fb073a) (w 0xa0c2f484df0b36 0x8e42308469028a 0x1024205880914e2 0x8845a08cad128e))) (q (q (w 0x5e4288426b87d6 0x251c2308cb48597 0x9ac06586410c8e 0x32b41f582211682) (w 0x137c108840689bf 0x9ac0658b2f0c8e 0x2d0465681c50162 0x21ea108c3eb0442)) (q (w 0x9ae0b8888503ba 0xa0c14a86470d32 0x52c40482370196 0x8846568b410422) (w 0x1a0a0e2c3eb038a 0xd2464682e90d52 0xe7421280350076 0x1092108c0010742))))) (q (q (q (q (w 0xc4402c8c8d0076 0x84435d886d0d06 0xad409342118002 0x17a623586b889bf) (w 0x166a14dc0c90535 0x84c63046ab8c1a 0x26025a1cb83163b 0x2734325498181f6)) (q (w 0x2604253821106ce 0x26024e6cb43057a 0x1092355c2290d56 0x5c0cb831b049a) (w 0x166c325801d05ba 0x129c1f586c30d56 0x7400b8196849b 0x27320cbc0f70c96))) (q (q (w 0x1024205837914e2 0x49c5c549cd87d6 0xd2a61fc2131906 0xe46464c658026) (w 0x1092639c17718df 0x18fc07e817718de 0x15640b54c6f8cfa 0x32060e2872a98ff)) (q (w 0x65c35681790635 0xba434286a318e6 0x30fa638c36318e2 0x19ec2cd8c8d0492) (w 0x6c325863b0d82 0x92406487108493 0xc442ed862d1062 0x92619e83eb1242)))) (q (q (q (w 0x16340cd85451845 0x1e943cf84e10426 0x308c12487329847 0x31c419d8921067a) (w 0x6c16a83eb083e 0x92c61f4249887e 0x92e05486c10b36 0x158c2cb89d10c49)) (q (w 0x308e0bc82cb0a1e 0x32ac2c681c30329 0x32342cb83410426 0x92c00d81790a1e) (w 0x18ec33d81c50c96 0xfac21280fd0152 0x2a407e8a5d0036 0xd8c21f8249084a))) (q (q (w 0x6c0e280b107d6 0x2e0c16b831a8493 0x3ec07b842502f2 0x1b4463786b3000a) (w 0xfac12484ab0d9e 0x92600d81c50162 0x92e242847506dd 0x7144e68b1d0491)) (q (w 0x2e0a124cc810162 0x101c21c82130bd2 0x2c41248b1d07d6 0x95c0bb864a8493) (w 0xd0615e89811912 0xd042f4c0fd187d 0x1ace15e89810036 0xaf412b8177187d))))))) (q (q (q (q (q (q (w 0xaf44c085e9163b 0x92439d45e9939a 0x92605881c50bd2 0x32ca2f4c2270b35) (w 0x19bc06a49cd844e 0x4f45c54c3f81ee 0x1a040ac4c718036 0x70c0ac4c738cc2)) (q (w 0x320618d842482b3 0x89c641820d1765 0x5c4355859b1716 0x199461f86bf02ee) (w 0x173423684691946 0x2c40e283eb1922 0x17a62e885e88d57 0x199449080a901a9))) (q (q (w 0x321600d836710da 0x25fc18b8681171d 0xfac06a8b8b0cc2 0x5e41264317838a) (w 0x2f72126c1970d62 0xfac10888c110ce 0x932330c1c50162 0x324465186bb0422)) (q (w 0x129c25281c507d6 0x93623485cd0162 0x31c218bcc4d062d 0x1a064c0825702ee) (w 0xa3c0cd81590be9 0x203433f8201067a 0x127c5eb86bb10da 0x17d219ec9b50936)))) (q (q (q (w 0xaec19e837b059a 0x4f45ce84250d02 0xfac2308afd0036 0x35219ec1c50162) (w 0x219e002897f18e6 0x2e3e21283a11705 0x49c626c24f0329 0x109433d820102b2)) (q (w 0x2d041d0863b0c8e 0x17d436785930956 0xa446378c7b0be2 0x324067846d136e) (w 0xcf40e280b107d6 0x1afc23784aa98df 0x5c40d686950da2 0x219c5c580ad01ee))) (q (q (w 0x6b65ce84250742 0x31ec2fa837b1705 0x26d419e81ad051e 0x2e7421283a1062e) (w 0x31bc0e284070036 0x2e3a0d6c0b107d6 0xcf40e283eb173a 0x11a4058843918de)) (q (w 0x101a0d6cc8f035a 0x129c3598bf50d56 0x71405883eb035a 0xc5e15d8698835b) (w 0x29c4205824d1685 0xfac204846916b2 0x9220d6c0b1035a 0x26aa126c1ad027a))))) (q (q (q (q (w 0x12844368661015a 0x2e7434082b7084a 0x1024203824d0036 0x2c424d849f07d6) (w 0xcf60d681c50492 0xcf41b9837b1865 0x2e8a19ec3eb080e 0x1aec37581791712)) (q (w 0x102c108819688df 0x2c64332846f187e 0x93419e84c908be 0x92424f84a10936) (w 0x71405883eb035a 0x66401a8424832f 0x7e447d85f4835b 0x203462089c883f3))) (q (q (w 0x2f5421283a117ba 0x1744275855312fe 0x2c463d85f10bea 0xb9444d89c5038a) (w 0x8460cb83eb080e 0x25fc2cd80ad1715 0x10fc61a84eb09ca 0xec01a81988493)) (q (w 0x5d40318198849b 0x354633869b000a 0x194c32f8201051e 0x226c4da82e50422) (w 0x2d645eb83670d76 0x127c24d846115fa 0x27140e280b107d6 0x2a45c7433d832e)))) (q (q (q (w 0xe840b981ac88df 0x198c34986450402 0x5ce06a8b8b0cb6 0x11bc2e6898b1111) (w 0xa3c1248173015a 0x101c4da821105ca 0x71405883eb0fb6 0x6b619e8197138a)) (q (w 0xb6c4ee8b2d1705 0x10940bc83a117ba 0x1407d80f71302 0x11840cb89c507d6) (w 0x329a108c0b10872 0x154c2f482038406 0x80a124c64109ca 0xa642f942038c82))) (q (q (w 0xa1427782030b1e 0xa444f3897f0492 0x101c0d680c9019e 0x65c1f584091136) (w 0x13ac4bf8248835b 0x9fc14782028493 0x25fc277858f0bde 0x5c415d81ea8407)) (q (w 0x1a5410083a9074e 0x80632086471946 0x80407e8341171d 0x80c0a384e90bd2) (w 0xfac17282db0492 0x10e42308197138a 0x8060d682110162 0x5ca101c547032d)))))) (q (q (q (q (q (w 0x179c4de827f051e 0x844100840b0406 0xfac0d6843908da 0x65c4e281c50162) (w 0x3ec63e8c8082e7 0x77434c41ad800a 0x89c12b814718be 0x5dc4bf8c2d084a)) (q (w 0x6b432080fd1682 0x126c5eb86bb0d62 0xa6c20541ad893e 0x275c2788c7c83bb) (w 0xfac26e89f1185a 0x2f1c2af4201832e 0x80e09b8607072a 0x101c17282e10359))) (q (q (w 0x65c05883eb1136 0x137a0d6c0b10996 0x159457642118426 0xa1631684d48493) (w 0x1cca19ec1730e75 0x176c10143a9835a 0x20c43884203854e 0x1cf4395862d0bb6)) (q (w 0x11be1d4833d038a 0x5e42b18c3917ed 0x25d226fc49912fa 0x137c39b85b90422) (w 0x2c439e84990c5a 0x11bc1d48197067a 0x256a108c3eb0812 0x200c14f87370b72)))) (q (q (q (w 0x6b4399873d0c5a 0x84422984390402 0x1cac0588499067a 0x2f8c1a04201838a) (w 0x12940cb82e505c2 0xaf44c080b1094e 0x644ea42118402 0x2c740948c75173a)) (q (w 0x260410884070816 0x80425284a7057a 0x71405883eb035a 0x7e2058c173032e) (w 0x8845a041738a8e 0x2e0c1ce89ae832f 0x2cba0d6c547186a 0x6e411a41c5832e))) (q (q (w 0x65c11b8b2f1752 0x32c05883eb0442 0x5f42b4851083f3 0x12aa100cbcf0d86) (w 0x256a108c36106c6 0x71219ec5a30456 0x154c2fa41c587d6 0x1a64642859b0bb2)) (q (w 0xadc16681810a0e 0x8a44c080f70576 0x197c34480d5000a 0x126c24f8bd70d76) (w 0x55a1a0c13d0036 0x8dc59e867f09d6 0x17c41bd859317ae 0x10921b1c28b0bea))))) (q (q (q (q (w 0x7141a0cb9d0682 0x17d416687ca8753 0x1d845ce846f970e 0xfac203837b0036) (w 0x137c577873a89bf 0xd0609e834089bf 0x2e743e544ef8036 0x2e1c2fa813d059a)) (q (w 0x9643a784ef06f6 0xfac203801b0462 0xd9c09e83a889df 0x1f6c00d849b093e) (w 0xea605883eb080e 0x137e1bd813d09bd 0xd02288c0b10e51 0xfac203801b0162))) (q (q (w 0x11ba1a0c2310fb6 0x11be1f5840706f6 0x1dc40b0853714b5 0x3e423785e98f3a) (w 0xd0417082d7171a 0x101c16a87db018a 0x8da1a0c51107d6 0xd8c39d45f38b26)) (q (w 0x6c05883410e56 0xd063ed83eb080e 0x13ba1b1cb9d08dd 0x7e2237c7db0162) (w 0x7e60e2823505a2 0x101c23784df0751 0x8d61a087db07d6 0x14421a0c13f0e1d)))) (q (q (q (w 0xe8421280f9171a 0xea63ed83eb018a 0xfc32282bb04ad 0x11be06a8b8b0cb6) (w 0x1394283869b0d81 0x260407b859b0576 0x2e74212846f015a 0x30d463d8ba50522)) (q (w 0x26d41d48b83087e 0x101c00d8231046a 0x1cec1d4c7db07d6 0x17d4148836288df) (w 0xfac203837b0036 0x31411885e906c7 0x101c16b82e105aa 0xd8c3a744df87d6))) (q (q (w 0x2c4237823109be 0xd8c1d4446f8fb6 0x2b6a1b1c7db0462 0x9643a743a98a56) (w 0xd8e058846f06c6 0x2cf411b84eb1751 0x65c1108aef0516 0xfac20384090196)) (q (w 0xd8c058872b08df 0x2ea40dc82d289bf 0x5f436144ef846e 0xa1c2ec86950b36) (w 0x8cc12784ef04f6 0x3e45b3862709c6 0x2e0c1d083a7084a 0x1904058874f07d6)))))))) (q (q (q (q (q (q (q (w 0x1b5c11082110c8e 0x176628381808467 0x107c12982550576 0x70c49c81408bd3) (w 0x88411b8ba90372 0x9ec14386988ca7 0x1b0c51186530cc3 0x2d9c313877109c6)) (q (w 0x166c2f4842501f2 0x19dc3468233087e 0x65c11086410c8e 0x1d8406880cb038a) (w 0x8d405884df0e9e 0x1024203801b018a 0x17c2119c3eb06c6 0xadc64342358be6))) (q (q (w 0x2b44c084250bd2 0x2b606a8b9d000a 0x1cb206ac2a71501 0x14440628259033e) (w 0xfac20387db05b6 0xcf619e824286c7 0x17ec28044df82c2 0x58454084df1252)) (q (w 0x144439e873504b2 0x101c16a80c50932 0x8cc1f583630812 0x21c044855e86c7) (w 0x28a26fc1370c0e 0x71405645e987b2 0x1aec1b3865f0d12 0x126c24f83eb17ae)))) (q (q (q (w 0x17cc17087348be7 0x6c2f280b10242 0x8cc1f58409080e 0xb8409e85f28c4f) (w 0x6c11985e50162 0x197e1f58409080e 0x197c3ad888f0e3d 0x2e2a313c3630c4e)) (q (w 0xb3c4c08257007e 0x7e45ce84250b1a 0x4842f9837306f6 0x101c00d85e50162) (w 0x126c24f83eb0812 0x17ce31384e30466 0x138c2f981f911c1 0x101c24f849b0c4e))) (q (q (w 0x7e61f583630812 0x1d642f9c62d1591 0x17ce2f987468c4f 0x13940c089cd0d29) (w 0x161c3f28207041e 0xe841ce83a718c2 0x21ec0f285888b0f 0xa1c34a82bb040e)) (q (w 0x1394274823704f6 0x161c5c1843f0b36 0x84432080b10442 0x191c34681c50dae) (w 0x32c203801b032e 0x1cd40fc83eb0812 0x8cc1b184990c4e 0x344388423383f2))))) (q (q (q (q (w 0xd8c20482330e56 0x85c030423387d6 0x13960588c61110e 0x1a521b1c3630e55) (w 0x804329827b050e 0x13945c1843f0b36 0x84432080d10162 0x193c11081c50dae)) (q (w 0x65c323863b0ce6 0x84452e80cb07d6 0x7140cb80cb0dae 0x7e411984e306c6) (w 0xfac20484070036 0x17cc38941f98e7a 0x84626581f88403 0x1d3c3b88259033d))) (q (q (w 0x1c4406a82028467 0x4c1a582330402 0x1a2c20580c5015a 0x1b3c36886d30cba) (w 0x12ac234837506f2 0x126405883eb1706 0x8440fc843908a6 0x15c443872c815b)) (q (w 0x35612c819f0216 0x2c9c07c80e70a22 0x2b605687110742 0x109407c80d50e51) (w 0x35605883eb0742 0x256c1b785a115bd 0x135c1c4829f023a 0x176c31686010c0a)))) (q (q (q (w 0x1ccc06a80db0e76 0x11b42358b830732 0x114c24c80ad0242 0x1cac10881f90872) (w 0x35616e840a815b 0x4760fc84610e65 0x19044c081190169 0x71411d840b003a)) (q (w 0x19c41f581970442 0x1b5c597840a8233 0x10e45c184ab06f2 0x1b3408c86c8833f) (w 0x65c21c819f18ee 0x88437f811987d6 0x2b40fc811d0422 0x67e33d8156823b))) (q (q (w 0x6b4630820f1751 0x139c2f341ad8516 0x109407d81ac8403 0x2c42348b830742) (w 0x47426381f90872 0x2b411083eb032e 0x8462ec859a835b 0x131c0fc81ad0231)) (q (w 0x55a08cc0ad023a 0x1b6c33d859b09d2 0xa4c05a864b0c76 0x102c00e8281024a) (w 0x34423688090472 0x2b40cb82210232 0x7e421c80b107d6 0x181c1ca808c815b)))))) (q (q (q (q (q (w 0x91c2d4815b09be 0x1ebc51a8a81026e 0x2b6056873c816b 0x102208cc2db16ed) (w 0x12f208ec3eb16b6 0x4964ba88c7076e 0x192c27482670b35 0x7e600e8ca9035b)) (q (w 0x2ddc184811916f1 0x202208cc46107d6 0x8844ab840b03f2 0x8e45b981ac83f3) (w 0x71a0d6c40b0476 0xa1c2a58151041e 0x20c2cd85d70d2a 0x88432c8a2309ba))) (q (q (w 0x190452e8bb106ce 0x2cbc1b9839b0676 0x4f409f80a90036 0x1f6c2678407023a) (w 0x1ecc1f58421007a 0x1ca4624872a8107 0x2c405687b301f2 0x2b404184630e22)) (q (w 0xb3c0c0887a823b 0x21f20e3c58b040e 0x22405281370432 0xe8c0e3423387be) (w 0x2c644bd86870f5a 0x7e40698b2f0c7e 0x118422a80b101f6 0x10843d9803d0232)))) (q (q (q (w 0x2b4041811d07d6 0x49c0ed82508107 0x29742a986950576 0xdec2c985cf1782) (w 0xa4432085f50be2 0x26d40548c47019e 0x108401e8409080e 0x3a08cc7b307d6)) (q (w 0x1e403a87070a3e 0x2464396411d80d6 0x2f5400c8913023a 0x2a24236803d080a) (w 0x47607c810b00ae 0x4742058bc10e59 0xf407c83eb1512 0x47607d845908d2))) (q (q (w 0x144408e80e70e21 0x964394411d88da 0xfac21080b1023a 0x46639581190f66) (w 0x476494852b09fd 0x71e396889b0e69 0xc3c0b0811d0e6d 0x2a241f5872d038e)) (q (w 0x31416a872904b2 0x3e420484070842 0x2b405883eb0f66 0x2f040ee411d8e56) (w 0x1cb4235845b0612 0x9641f58a890e22 0x71e31685db1062 0x1c44396845b1181))))) (q (q (q (q (w 0xd5c29b8b8083b7 0xb540ed807f06b6 0x20c40e380c50816 0x176c31687f10c02) (w 0x108418387290e76 0x1ecc07c80fb01fa 0x46405883eb0e66 0x47422980ad0106)) (q (w 0xc2446081dc8233 0x1caa08ec45b07d6 0x13ac65441198232 0x89400e88c10bde) (w 0x8e411e840b0b26 0x5020e3cc7b07d6 0x7040dc8097812e 0x76e1438bd28383))) (q (q (w 0x7765d4827b0d31 0x101a0fcc0830e65 0xfac18488c11946 0xe940e08ba884cf) (w 0x2ce465182010736 0x194110846f046e 0x1904328867504ce 0x71c06580d30c7e)) (q (w 0xfac4a3828b18f6 0x21f20e0c03d0162 0x13844018521030a 0x71e2dc84890a56) (w 0x21ea100c87d16e1 0x99e0c08699056e 0x76c13381d90401 0x88439b81c70e6a)))) (q (q (q (w 0x1cb418784890c5a 0x1a1c32383070e76 0x32c01e80d30c7e 0x2c40e0872916ce) (w 0xfac21080c501f2 0x46405687b303f2 0x46406887110106 0x741438bbe838f)) (q (w 0x3ec4048239035a 0x71c204840b0442 0x1ecc210803d0382 0x2c41f580830232) (w 0x15a42c54083815a 0x20e041873c815b 0x84208cc1e10301 0x94c12a860d0586))) (q (q (w 0xa6c3258c9e835b 0x13ca0e0c0cf0192 0x83c35c41c78a8a 0xb8c18d8407023a) (w 0x18fc34886b51922 0x1a1c346868f0d2e 0x794113803f0302 0x2ebc12982570a12)) (q (w 0xd1a08ec3eb084a 0x7e616e840b0026 0x3192100c2dd17b1 0xb8c18d840b0792) (w 0x1a3434b863f0d6a 0x14240f281810d0e 0x185c46185d30746 0x2c415e880101f6))))))) (q (q (q (q (q (q (w 0x1ecc1f58421007a 0x2c408e42118106 0x260425384a50942 0x184a08ec083057a) (w 0x7045ce42678ada 0xfac10081f90816 0x3f404182bd1302 0x70458d872c8383)) (q (w 0x96408e80f9083e 0x144404184a5094e 0x70626e89d6823b 0x476395811d0421) (w 0x1622140c1c3046d 0x70c0dc82d30c1e 0x2c4144823d02ae 0xd9c3428405023a))) (q (q (w 0x20c25384a506f2 0xb4a149c2db05ba 0x324c6228bb31376 0xa7e2b685888537) (w 0x88c00e829b05d1 0xa2437f823d0b26 0x1aec202811d0526 0x129c1bc86930d46)) (q (w 0xde463a8083094a 0x20c25384a50942 0x34c3208ca28527 0xa6e20584070196) (w 0xb8e06580d310c1 0x2f4a19dc1c30b19 0x2cac2cd86c1179a 0x78430682c10d22)))) (q (q (q (w 0x95412986870d1e 0xfac20f830f035a 0xd0a1b1c4a70442 0x8041b383a586ea) (w 0x10940fc80fb0c96 0xfac0cb80b106c6 0x20c25384a5023a 0x166c283831a83f3)) (q (w 0x94c346860d0d6a 0x129c20f81ad04aa 0x26940f18096835b 0x13bc14381dc812f) (w 0x25c0c081c103bb 0x19dc327868700ca 0x18fc32383750702 0x34c63a86410c76))) (q (q (w 0xaf4445840b0536 0x2ce20e0c2210dfe 0x12940e082931796 0x6b421280fb094e) (w 0x20c110819703f2 0x12841f5811d0162 0x7720d6c2110106 0xdcc11082bd012e)) (q (w 0xd9c03282e106fa 0x128425284a70402 0x34420380830162 0x190433b8647038a) (w 0x65c069863b0c9e 0xfac0d684090196 0x1472032c211023a 0x2b5c018408391fa))))) (q (q (q (q (w 0x6c4b540978a06 0xbc41ab40b18026 0x4f43c9411d87ba 0xde463a41978e46) (w 0x70624c8936835b 0x22fa0e2c62b0fd9 0xb6c45441dd82ba 0x1c8a0fcc547121a)) (q (w 0xa9c48b4211827a 0x249c45f81b48527 0x6ac0f68865164a 0x253c2fa429b8352) (w 0xc6e1c7856085e3 0x91a1b1c4610811 0x1c821b9c0e7053a 0x4f438b4375827a))) (q (q (w 0xe2426284d086fb 0x21fc300836906d6 0xf761ba87908703 0x10fe2b282bd0c2d) (w 0x157c3fe445b8942 0x158c28e446f9336 0x58414d44ab8c26 0x12f64dd829e8537)) (q (w 0xc6a26fc5b50a5d 0xb45aa41d583aa 0x1432016c4ff09fa 0x2f9218dc56902fa) (w 0x121c1b744e58a9a 0x2e845db447788ee 0x16341cf858889cf 0x16cc31785c289df)))) (q (q (q (w 0x15d42dc8b748a0f 0x147e242836e8a23 0x291457784050471 0x8842a3828b0a5f) (w 0xd7c1d583368aa7 0x158c261455f86b6 0x175e2a68aee8b0f 0x2bba2ecc01d12e1)) (q (w 0xa2c598823709d6 0x2fca2f9c22108c2 0x7b40c6460d856e 0x7b60ff858a831b) (w 0x183e23484591019 0x2182313c25f0591 0xc1c2c3465382fe 0x19661e9858a8b0f))) (q (q (w 0x86e10d82190369 0x194232ecc0302ad 0x6b4204465f8cfa 0xaec43041ad8816) (w 0x12441194665856e 0xc5e15b83168467 0x1812338c3c918e9 0x344393467390fa)) (q (w 0x19de5f881808ceb 0x2f8233ec1490f85 0xedc4ba4681857a 0x62a310c5db0c42) (w 0x2d8c350468b96ba 0x14cc2e146ab847a 0x1ace0e7816a8d63 0x1ae627d8c7f09fd)))))) (q (q (q (q (q (w 0x148235fc5770a39 0x228435f40838106 0x21d235fc5b9036a 0x88437f46c385de) (w 0x1b3e0a5886a8d93 0x13f2368c00902d5 0x181a0e4c8e30392 0x161a369c5dd08fa)) (q (w 0x1224401458782de 0x1b6e34087908daf 0x231a37fc13d0e3d 0x24b443f457d8afa) (w 0x1c3e2ed87078c02 0x29404e81f10439 0x1ebe32386608ec3 0x18023d9c5b30b85))) (q (q (w 0x1eca3e1c5570922 0x169447147b38c56 0x1ec37e47cb8c02 0xddc37147db821a) (w 0x1fc60b8888a8fdb 0x2bb2418c6470cc2 0xe2443f48678ac6 0x1640bd819890db)) (q (w 0x15f6310857c90eb 0xaaa443c6c90e41 0x21b430048a184de 0x22a618086b890db) (w 0x172c40048bf8016 0x23061098bc29003 0xe5a463c5671821 0xbbc24883df0112)))) (q (q (q (w 0x51411b43978aae 0x22f607288bc91f7 0x30e061844f0801 0x2762200c0590331) (w 0x9645f6444f8b7a 0x245e2de8a0491fb 0x2d20efc17d03bd 0x1f411940b5854e)) (q (w 0x8ce1ce8a6480fb 0x105248cc2a71021 0x3d424782410b5e 0x290c2e4492d854e) (w 0x18042d08413071e 0x18c42e2859d0902 0x251e3188a96926f 0x1c4a4adc25d04e9))) (q (q (w 0x4f43884975827a 0x25fe42d878e92fb 0x137a42fc05d10bd 0x11d41c044df84be) (w 0x1b41ae498b8bba 0x26be60685729357 0x4324dec4b7146d 0x15d428a49c980de)) (q (w 0x1c7a4ebc4e10a4e 0xb124ecc75b01a2 0x27765e8857d04de 0x279e10782070d35) (w 0x161e46185870c2d 0x2ac2438c4a110e2 0x52c3554a0581f2 0x8f40a986f28d57))))) (q (q (q (q (w 0x18c42e14a359926 0x296e2ee887e948b 0x74c2fc802b1461 0x21642e184fb0d72) (w 0xfe440246b985e6 0xac20d4a3181c2 0x2a0617f88cf14cb 0x1f62544c0650e5d)) (q (w 0x99a41ac5db106a 0x5243234ac9857e 0x1384294885895b7 0x155c17c850095fb) (w 0x11e4245836e9637 0x12042448718963b 0x28d63308a34964b 0x152416c83c90705))) (q (q (w 0x2dcc16f8818964f 0xb44585415382a6 0x88c11c481984f2 0x2cae14389569617) (w 0x21c625087b910e1 0x3f412a803f084d 0x2ac4519888a965f 0x19ce24786729467)) (q (w 0xe141d583e107c9 0x16942e584aa87cb 0x24143ea44ab8b3a 0x201624788050836) (w 0xbaa482c2f906dd 0x51459d4b398d46 0xacc4aa4b3b8296 0xca43744b438c62)))) (q (q (q (w 0x14b41ae835f082a 0xfe4491800e8dd3 0x105420d80250b56 0x1ba62da852d0dd2) (w 0xaaa59dc2211675 0x81c5db427184e2 0x2b7444580fd0426 0xfc421142ab9562)) (q (w 0x1a543448a3296ab 0x26940c881808d13 0x35c1448127046e 0x18ec31f865b0d0e) (w 0x28ce44582bd0442 0x2d6631d865b01ad 0x224a5adc3f317dd 0x2d625aec31100b2))) (q (q (w 0x320c07e80a9027a 0x30ca5b1c2131562 0x180426d8545077a 0x2de602c864696ef) (w 0x3140748abb0e21 0x2e1e03a810c9703 0x2e1c007806b0219 0x9845c0894307f2)) (q (w 0x2e1c5c0810e970f 0x10740824b878e56 0x4165c0894307f2 0x2e2e1c283af06dd) (w 0x14945c58b170845 0xfdc0828051009e 0x29042d083e90b56 0x3e42408b811286)))))))))) (q (q (q (w 0x1c72082c72b170e 0x31407489570512 0x255c06682aa9703 0x2e1e55880fb0512) (w 0x255c11b80190555 0xaae55880fb0442 0x169c25584f50831 0x9e4302860916e2)) (q (w 0x2e1c38e848f0556 0xaf431b816f1702 0xaae3cb85051116 0x1d62255c0fd134d) (w 0x8f2082c1050556 0xaae0a586e10c7a 0x255c11b80191465 0xc0c58744f58442))) (w 0xe0457085a70c7b 0x251c076852709b6 0x2d0c52284810c62 0x9a78b6a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(19,98967322140813),(22,70126147164364328548991125),(33,122060220211335),(37,13825794191),(49,9740317759665520820228),(50,712789),(57,923348437818286213),(62,76472122161011960587649169),(65,76775866388575340004229286),(69,66498963782544987180384389),(75,623991905946860888497117528197),(76,9187550532977523703905),(86,56630217932847),(88,53331213066245),(90,76472675486779576084045972),(92,108312298430598),(96,12081062043),(97,117661972979867),(106,382851053202341893),(113,117110136283270),(123,5838782483),(130,628950013665689314127984197719),(139,1769964133459124242),(140,10847144917140509089798),(141,9224371956933029240979),(142,8301958181607116439685),(146,633902378470275643323539177662),(147,34088081924117),(169,454903698095767557),(172,10773389486384832880644),(185,6789217052029918945372),(197,74357498236005667501834374),(198,126455716831366),(203,136354475507832),(207,14315123785353289572356),(214,307038147283241843596432998420),(224,9408965512751395758175),(226,1148557009912299708),(227,130298906443812),(228,71335183677961894102442152),(234,138554371514557),(237,55528894382125),(238,9335097462319832473769),(239,6912614447),(241,3355828239),(243,990909029768831124),(246,11879170128),(247,860283745827127432),(249,105014636109975),(250,67626274054214),(252,563005484463366204),(256,27203967239142594794635270),(257,77078356079875580388155540),(260,222104771739692),(261,9335047906772287815708),(264,136349911810145),(269,102266461036689),(281,69824827498575),(282,563000534983155748),(292,69825901232169),(293,139103322218702),(294,26391030718471),(307,69827176153135),(308,30829748429675369062522886),(309,55528894357545),(312,851279297163526299),(314,136904701452472),(320,490925348289396781),(322,1148557008301703388),(329,1139511872942538909),(333,76473118411300978417803400),(334,103915996954781),(335,69826236514351),(341,8117526714682196795433),(342,83018967040070),(343,138551150149788),(345,140754200355045),(355,2080959),(356,140204444491960),(357,60480052314153),(369,25691813727839492241530886),(371,25390246441303524251942918),(376,76169706035981390422179912),(395,27112497196),(397,6913015855),(400,8560329696078257004680),(406,122060220784775),(413,43983686705189),(414,633902378470167534939766292628),(416,139647641436257),(433,563003285440184340),(435,224306412503116),(441,828761848916770973),(442,126454307012705),(446,109961632555080),(448,633902076238838756264248049878),(459,9335083938325132976273),(466,418877101442646084),(468,1040457421158686884),(474,136905708339381),(494,126458870857830),(496,123709689569425),(498,8302016732800453501125),(512,328789163828887559),(534,122060220711062),(537,1013428127551529110),(541,123709890199580),(543,8523669598),(550,15301845101),(551,1071983720276877513),(557,69825901371479),(567,9408979025202096079020),(571,123709890871453),(585,1179745),(597,47832111587335),(598,4649007398023202455628),(606,69827176529967),(607,139653010940118),(609,1071984270166769830),(623,16711999657),(626,4612176960270029504558),(627,30830560059390264262836228),(631,7248404528),(632,454917444138770437),(634,38387158286890870650322950),(635,1049450876786745509),(643,140204444549345),(648,9408979015306290381007),(650,9408961004756541432034),(651,136905708339252),(652,116558702321748),(653,9076870068535266394247),(655,1139534415615705294),(657,1026937826452086931),(663,37782916814587378608283698),(681,68726255427637),(687,70126184003803232857030790),(702,77380661434359820144066734),(707,8560329651540451713086),(747,68725651382325),(748,3136216737647807332357),(751,9335115471767049961629),(755,563009333827764284),(756,7637857366807611031688),(761,563005485268770869),(763,139648446742625),(774,405366852517617708),(775,37782363340203724858834988),(776,69827176529999),(780,4685968447312394502206),(784,9445881522749001294014),(786,1153061708313116862),(787,140204444491945),(797,213856219611140),(798,626466576952114668314256015492),(799,216055242866692),(800,218254266122244),(801,1026930674592751688),(802,213858904293420),(803,222652312633348),(804,3318039),(805,224851335888900),(806,59380406575172),(809,31131979884579026288918532),(810,3318025),(811,3350793),(812,60479649480721),(814,30225285519868054475153412),(815,2400521),(816,222105442885678),(817,3318037),(818,283750966988161028),(821,1143996227424780340),(822,3350807),(823,22542538678277),(824,307038147393944825487071715356),(825,9445872513898264248477),(826,9371648620261259255829),(827,252558206272996199300352745478),(828,3318049),(830,38385534833790349327089670),(831,3252517),(832,69825901010985),(834,3350821),(836,314467600796881469612327534632),(837,4990064567963310287404148496597126),(839,3350823),(840,216057927548972),(841,213861052039244),(842,217707194990636),(843,216060075294796),(844,222105241501740),(845,224854020571180),(846,37478951172067865758367772),(847,4058770141607484596265),(848,486444288650321940),(850,3252549),(851,3542036096222341857296),(852,3318085),(853,77380587498685011130130452),(854,3187015),(856,1153058410315161801),(857,851279296895164548),(858,3318087),(860,42041886295825899222089921275677278376),(861,222657145061452),(862,217709342736460),(863,77077581330138582339649705),(864,224307217989731),(865,9335097462319832735945),(868,5704687645),(869,238715522013962260),(871,55529364168745),(872,810742502202318983),(873,1139540462795194525),(874,69218862368708617372147772),(875,1148557008301424797),(876,47834259308563),(877,8486511150048355983401),(878,3219821),(879,486444289657053225),(880,454900949786730537),(881,37480722248671019093557292),(884,75264155657681749908463764),(887,9335065928324669931654),(888,138548934582325),(889,18135842856281024290144260),(890,18135842856281025699545094),(891,8412544059460740776084),(892,140202833862860),(895,125354795368545),(899,9445872513899271299292),(903,9445881522747793481948),(938,81919253839900),(939,936835043887792261),(944,7674620246167789863048),(981,463922444504809545),(982,463924093772251215),(983,2250741493062791380996),(984,69827377741886),(985,140204713124072),(986,563009333223923780),(987,118211795779732),(988,69825297276990),(989,13490077833),(990,1148536116574019782),(991,56629546762262),(992,463922444504735766),(993,9445872513899338244253),(994,69827176489022),(995,1153061708313116883),(996,8117549263472565567628),(997,5192923327529889708908190853595304),(998,8523595798),(999,51682885394454),(1000,68727664713757),(1001,1153060607123431581),(1002,9445872506202152935572),(1003,4161183766),(1004,1153061709319864540),(1005,110510986133520),(1006,1148541614467727510),(1007,69827377725500),(1008,968391031363379333),(1009,1148557009912430812),(1010,60480052568134),(1011,120960574963893),(1012,140754200109225),(1013,192970331111500),(1014,37480722248671019294900268),(1015,572025877857476637),(1016,69822545518633),(1017,999917328266281095),(1018,454910297179234340),(1019,8707894651363880632489),(1020,127008023060627),(1021,1013427028241260745),(1022,1148557009912430780),(1023,8302003219252859027591),(1024,16845365342),(1025,1148557008301686972),(1026,9445872501803636203668),(1027,1112492474403037332),(1028,3557064724),(1029,900801844728102964),(1030,3320765255823988736044),(1031,140754200223928),(1032,846777897163399315),(1033,968384434159108228),(1034,136904768676021),(1035,120960709206164),(1036,1139548159442812989),(1037,1153060607526084765),(1038,121510330744989),(1039,1044947826982305928),(1040,68725181423645),(1041,959379434061930643),(1042,8227819860760944164884),(1043,1153060607593250925),(1044,69825297104943),(1045,9335052421375286984858),(1046,46733808001044),(1047,68726859538480),(1048,38385645514254790309232644),(1049,981901830849675412),(1050,1153061709319733421),(1051,14429642884),(1052,10134519894),(1053,1040445326731427912),(1054,959379434061930644),(1055,60480052420678),(1056,14295408774),(1057,117658213949526),(1058,110510986133649),(1059,68726255484981),(1060,12349243401),(1061,9445872477612233072813),(1062,40136872173576),(1063,8523235366),(1064,86321730224262),(1065,101165136257033),(1066,454896551270432809),(1067,110513267908741),(1068,8560320698775009566884),(1069,572013784035156009),(1070,9445881522749001547998),(1071,222852783929084819268595425286),(1072,2140029502323630850052),(1073,9298203974172413624516),(1074,139100905971886),(1075,16039673897),(1076,76170886956420413016080517),(1077,4026966052),(1078,9445872513899271258321),(1079,563009333827698724),(1080,8560329651540653170750),(1081,69827176489054),(1082,463910897015136263),(1083,9335097462319832735908),(1084,60480052248614),(1085,4161183782),(1086,139100905914525),(1087,9445872513899271258316),(1088,463926291520200745),(1089,486444291267928132),(1090,454892702644117542),(1091,1035913683047981109),(1092,69827377856604),(1093,8523259942),(1094,9335160511064878760114),(1095,53332018634781),(1096,562996688168656916),(1097,53331213467656),(1098,8389607469),(1099,68727664451629),(1100,4686036011750017957937),(1101,454914145604223049),(1102,71335183677961894706446504),(1103,563017029805252677),(1104,860291444757594268),(1105,67623992074260),(1106,53331213467716),(1107,563009333223923732),(1108,42041541452770861791971978035911262340),(1109,68725651431484),(1110,563000536661000252),(1111,454910296977907782),(1112,9482747975546707083364),(1113,12819218605),(1114,8560320698774472466596),(1115,55528894308390),(1116,9445854490153905987752),(1117,68727664844892),(1118,990895282651799685),(1119,42041541452770861791971978035911262355),(1120,60479649685545),(1121,69825297104934),(1122,436895898602676292),(1123,4095641104608263618604),(1124,3557081110),(1125,117112081981461),(1126,47833453740054),(1127,8560320698775009263749),(1128,47833453846550),(1129,68727664902197),(1130,1108003719927218271),(1131,68725651243059),(1132,563000534983155732),(1133,1031445275242373253),(1134,9371909852130196578344),(1135,554659404659050865896937603208),(1136,98966516277300),(1137,71335183677961894102401192),(1138,1135011022027194523),(1139,69827377766487),(1140,1108007568553975958),(1141,9187519004480523280552),(1142,1121523316177813670),(1143,77077544414117043620905126),(1144,9076811512392852299974),(1145,1108009218089869510),(1146,454910296507842580),(1147,1062975421308764229),(1148,60480052568102),(1149,270245118056177705),(1150,117111478722729),(1151,8117414164280978415764),(1152,38387490413869084560539692),(1153,463922444504735782),(1154,1031444175731146949),(1155,572017632728367166),(1156,1153060609605869629),(1157,69827377872990),(1158,68727664844860),(1159,9076870067985173766183),(1160,9076838540034976899143),(1161,68726255288356),(1162,136904701681848),(1163,70126220933327874010955926),(1164,1139511872942481555),(1165,6912925703),(1166,846777897163235461),(1167,846777897162416149),(1168,463918595878494230),(1169,9076843046387410083975),(1170,117112082825397),(1171,1022420481855627428),(1172,1022418282630906004),(1173,118211795779765),(1174,1139527816062607517),(1175,360328106927792145),(1176,8560329696077853819015),(1177,14362534021),(1178,69826236964912),(1179,1139547610023633080),(1180,59378527240209),(1181,8117414159882394960005),(1182,56631627399206),(1183,463926292795432998),(1184,792725353370058887),(1185,1139534415078768788),(1186,140752589652063),(1187,1139547610426384585),(1188,959382181700075653),(1189,69827377872958),(1190,1135033560404377661),(1191,1135017067729715261),(1192,37782953658532082641051652),(1193,1130533264211607716),(1194,9445872501804441968788),(1195,4026966036),(1196,68726255329297),(1197,136904701452469),(1198,1035926878865449012),(1199,7859141737249454235781),(1200,117112149426308),(1201,544757998046121431976292982854),(1202,563005482785480745),(1203,8523595835),(1204,3136320334185749331972),(1205,53331213451272),(1206,56826302738913760392159300),(1207,130307430383781),(1208,382843355748802580),(1209,139105066926284),(1210,92369446510632),(1211,69825901404201),(1212,69825498669118),(1213,224306882363473),(1214,1278049),(1215,68917036431392669073858601),(1216,5838979091),(1217,77380661434351023514378446),(1218,130307430523052),(1219,1148540514956067020),(1220,5570543638),(1221,77380624540861776785006806),(1222,1026932878649893029),(1223,122604070322238),(1224,56631426072617),(1225,463926292795433001),(1226,7674777890300112208007),(1227,990910129817165981),(1228,1139527817807437981),(1229,1148557009912176828),(1230,1148536116574019785),(1231,1139527817807634633),(1232,69825901404230),(1233,3726602628795891785736),(1234,8523227183),(1235,76776124719553565536469205),(1236,7674750854955835465861),(1237,1044949476249747591),(1238,65893984345899656180539525),(1239,38085258954455229361668140),(1240,69827377799228),(1241,564567156693471051244407005341),(1242,8389361723),(1243,68725651234845),(1244,9408965508355497582782),(1245,69827176046639),(1246,1153061707440578761),(1247,1040453574143418569),(1248,69825901150249),(1249,70126220825214540153864254),(1250,68726255427661),(1251,56631425687559),(1252,82473305383045),(1253,59380540940324),(1254,53881573171238),(1255,463924644064911433),(1256,12818202662),(1257,59380540940356),(1258,55531578957860),(1259,1148554809681158351),(1260,8412526031313100775445),(1261,1153060609606778989),(1262,633902378470275646620127625372),(1263,108312969494662),(1264,631425591586668718407550746814),(1265,1040449725718405270),(1266,118207567093831),(1267,27448000561),(1268,69826370846779),(1269,139103053717532),(1270,68725181653069),(1271,50583642480708),(1272,56631627472937),(1273,122060219670551),(1274,8560329699926614810760),(1275,70126110207819738898407560),(1276,108311089848390),(1277,1824027674583752780),(1278,8389492795),(1279,68726255386672),(1280,1130504673687797908),(1281,9076798001593969074199),(1282,10134478901),(1283,55617265986633110162939977),(1284,563005485268770884),(1285,981902929958609095),(1286,68726725247067),(1287,55528894308372),(1288,70125962606845551457730696),(1289,70125962683406745123029128),(1290,1044949476249747589),(1291,77380661420849021262217422),(1292,1040453574142902404),(1293,8117490733720443977873),(1294,139654017458350),(1295,1067478469435760772),(1296,12027664488512367419431),(1297,6912622639),(1298,56628204453895),(1299,56631426162767),(1300,130300517253180),(1301,140202431144134),(1302,88255311515560969450618884),(1303,1076486768202145926),(1304,139102516387987),(1306,14905424104259827433478),(1307,1153045214564835529),(1308,69826236964944),(1309,69827377815646),(1310,1139547611433017528),(1311,110513268105349),(1312,1139534415078654100),(1313,633901773896644844117984641221),(1314,1139547611433074913),(1315,454910296508121096),(1316,609136020496080757307890385044),(1317,101167217647749),(1318,110510717608068),(1319,1121531562515046584),(1320,9187514494832574906515),(1321,56631426146377),(1322,69825901346878),(1323,1049447026616762533),(1324,12349243527),(1325,9445872501804106473676),(1326,30225949719762040749342724),(1327,68916630859771112412479620),(1328,1121526065091354820),(1329,1121527164602982497),(1330,990909029164556421),(1331,120960574963781),(1332,120960709206212),(1333,1148557009912316094),(1334,454917444139032612),(1335,1031445275242807497),(1336,52232909922324),(1337,9224493560170953719986),(1338,68726255165481),(1339,120960574963845),(1340,7268863942938726662278),(1341,67076786634805),(1342,990909029500035205),(1343,9408884439714182586569),(1344,8560320698775479427205),(1345,123709958094929),(1346,1040449725517054102),(1347,70126147096801536703266948),(1348,1736791),(1349,1031441426750709908),(1350,9335178530960543547549),(1351,1108003719927685270),(1352,1121518367436087446),(1353,1121499673456427156),(1354,74356870952089782995337278),(1355,140754200355017),(1356,117112082899092),(1357,1148544913002610895),(1358,131398552535110),(1359,68727664844853),(1360,8523825262),(1361,8523825255),(1362,1013427027905642644),(1363,1108007568553951367),(1364,10067542025),(1365,1121518367436087431),(1366,1148549312122708154),(1367,8523235350),(1368,8523259926),(1369,8523849831),(1370,5192923331458787924176897119510676),(1371,81917643235378),(1372,29140413816852),(1373,3557007380),(1374,1139528917520589001),(1375,139102516822173),(1376,139102651064477),(1377,120410818699412),(1378,8560329692229227577479),(1379,138003609215111),(1380,8523825199),(1381,1153060607928934588),(1382,1013431976714674377),(1383,1031445275242733716),(1384,1031445275242733749),(1385,1013430876397756615),(1386,120960574455955),(1387,16913375373),(1388,125908377215123),(1389,14942101413027458990086),(1390,8523317296),(1391,9408852908469007302810),(1392,1153060607123661005),(1393,936859236700815493),(1394,7382573073),(1395,140754200477877),(1396,138554371571901),(1397,1108007568822427783),(1398,7382630441),(1399,68726725247029),(1400,68723033915428),(1401,9187519006129790722216),(1402,120960709206173),(1403,1062977070777794597),(1404,7933032307332180639879),(1405,609136020754357694537387278470),(1406,1040457422299799716),(1407,10133848102),(1408,120960709206197),(1409,1108007568822427798),(1410,110513267851399),(1411,12349243415),(1412,15905456176),(1413,32989308690452),(1414,140204713124024),(1415,1139534415078768836),(1416,1148557009039925461),(1417,959367887847833764),(1418,1144037465621381325),(1419,123709823778911),(1420,1837521980522930254),(1421,9335083949870810767524),(1422,139103053717710),(1423,17531121683045630425079814),(1424,31131684727663347938410500),(1425,69827377766453),(1426,1139534415614607388),(1427,454914145067278348),(1428,9408911461862038323398),(1429,3557138452),(1430,4685878361574743728172),(1431,51682885386247),(1432,563003285440069692),(1433,1013429776953229513),(1434,123709689569481),(1435,9445872513898734149806),(1436,14315123807345938309124),(1437,215419098215602639894023913476),(1438,563000534513369133),(1439,16040902799),(1440,47834259144711),(1442,436896997912944708),(1443,121504558719036),(1444,1139547610023649464),(1445,1139534415213011125),(1446,950360688592978068),(1447,140754200363189),(1448,1139548159443050557),(1449,140754200223925),(1450,51683154124822),(1451,1121523864859746468),(1452,3099179116718851145732),(1453,6308945939),(1454,436896997510029319),(1455,74357498236005667703169159),(1456,8560320698774741164228),(1457,38386973832974126576640021),(1458,8744783632612264747156),(1459,110512261218452),(1460,140752589652175),(1461,1153061707440685271),(1462,1139534415213011092),(1463,1013427028240867476),(1464,77380587534779238151594132),(1465,454892702778163205),(1466,9408979023553500029150),(1467,9445872513899069931561),(1468,14942191485018731257860),(1469,4094124070),(1470,495452590436966473),(1471,572013784303591497),(1473,4649011904371877331020),(1474,55530907869257),(1476,13503584176538181550119),(1480,14315123789751604518916),(1481,118209849499795),(1482,139644487065687),(1483,139652338819167),(1484,10470162529),(1485,1148557009912447198),(1487,9335178530961348853917),(1488,5369094183),(1489,37480759142159166646894668),(1491,1252047979570151442),(1492,247606143699950350403966746630),(1493,1040455223679312073),(1494,69826371084375),(1495,69826370846742),(1497,38386900045993434027507756),(1498,83019436843090),(1499,30829305680793252013326340),(1500,191870819483724),(1501,628947897160025248592247275670),(1502,2656412220204165152772),(1505,60479649685552),(1506,454892702778335252),(1507,1067474069576982676),(1508,122060220301447),(1512,103915929854108),(1514,1918587497101152796676),(1515,1783478785128718412),(1517,120960574890117),(1519,12349235336),(1520,56629010014249),(1523,56628070391816),(1524,117110337503365),(1525,463918595744276548),(1530,69825901289513),(1532,55531914371117),(1533,224854221955118),(1534,29319882602901320837275694),(1535,1044949476249747601),(1536,3800484189480675614761),(1537,161082346160172),(1538,68726725238869),(1539,101164197584949),(1540,8389042196),(1541,122604069830694),(1543,12349145109),(1545,486445391383273513),(1546,563006585048571945),(1547,69827377856572),(1548,572010485164728400),(1549,4021845121114304888878),(1550,59378795880496),(1551,4161241129),(1552,454910297112125460),(1553,9445881505696973373481),(1554,810742502202318997),(1555,563003286044237904),(1556,4161232934),(1557,68725584339012),(1559,8523726907),(1560,17531121683047830522052612),(1561,7248412713),(1563,68726724976693),(1565,4161241133),(1566,8389115949),(1568,2089311044680134223620899460161575),(1569,631425591586668726654827495646),(1573,67627347927078),(1574,283753167555166231),(1575,1787976882365546500),(1576,217707530534956),(1577,279256165802909733),(1578,3173119231343938551812),(1579,414377899861377029),(1580,43984559145005),(1581,53332622934089),(1582,14647097629632178044934),(1583,98531217785703672605704233),(1584,6375989296),(1585,2619671861042086060036),(1588,37936372719621),(1589,1842020077893992452),(1590,9408979023552627589310),(1596,68725651497020),(1597,68725584339004),(1601,26391030702085),(1605,68726725247027),(1612,7248404551),(1613,15053115172981817532478),(1614,29140078370836),(1616,13429788191944442880044),(1617,1783494178157273166),(1627,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751832,get4 s2751832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b4033804f0219 0x2f1c5b2832f011a 0xe44546800f06de 0x106c56185a70052) (w 0x4cc09b8abf1462 0xa2438e80e9091e 0x84c56e808d84f2 0x1d643cb84df0e8e)) (q (w 0x41620e8105134e 0x23da099c0650e5e 0x2da41b748f78a8a 0x9e41448acb164a) (w 0x3a42478b709467 0x201607488049587 0xb9a45cc8b90b91 0x104a173c23d044a))) (q (q (w 0x240a5a1c47907ee 0x1f4c108490382f2 0xfdc2d84b818ebe 0x22ce0d788b2970f) (w 0x104a237c8a108dd 0x287e3008a77143e 0x884609890910a9 0x16742d08a1e9213)) (q (w 0x22e612e88b8943f 0x1f6443f838f0835 0x309420c47d98bb6 0x257c18144198a02) (w 0x3bc12c8a410b5e 0x18f24afc4810fce 0x9c231ec48114ee 0xfdc56f87e7157e)))) (q (q (q (w 0x1492138c4811006 0xcbe2bc8189065e 0x188457388b308dd 0x1c3c4d345798b66) (w 0x169c31e46218902 0x1c3e240886d15c2 0x200e2408ab51285 0xdba288c4b70a21)) (q (w 0xfe452649a78aae 0x2ad65ed8415021a 0x1a7e49a85650d3d 0x1c9a56fc7d30e21) (w 0x2d6c5ac4ac39586 0x276e2e589da9717 0x1eaa5c6c3e91769 0xdba5c7c8730b22))) (q (q (w 0x2b6c11b4b9d865e 0xc5c5ad8221165e 0x2b6c11088fa95b7 0x2b6e395821305a6) (w 0x2bb42b186250e79 0xad456d8499099a 0x2b7c13c821305a6 0x1ca41098add027a)) (q (w 0x176c39e4adb84f2 0x2b6c09e89eb0c0a 0x1284400860495bf 0x2b6c56f813d13d6) (w 0x276c49a4adb8e66 0xbcc20c487390e6 0x1f2c2d285a70a82 0x141449a85450c02))))) (q (q (q (q (w 0x5ec32544198b7e 0x1b2c0ca80c7019a 0xddc1b386e3028a 0x159449a8bad0b16) (w 0x5ee2f28873094e 0x169624780f50405 0x2ad2300cbb908e1 0x1b823e5c415171a)) (q (w 0xb9e0a5885505ce 0x25aa111c22310a9 0x2a324edc05d05be 0x31aa55ac48f16ca) (w 0x1f3c5974adf96b6 0x1f3e5ad864b15be 0x1f962b383130fc9 0xc3c2b987cf0dd9))) (q (q (w 0x1bb60f4842113b6 0x80c3e7c7cb0e2d 0xb9c101c7550e56 0x206457682d30dda) (w 0x1084211803d0426 0x1942f2860107e2 0x133c22985db0c16 0xf41bf8c32807b)) (q (w 0x2ad43e7403d899e 0x151406286a08ddb 0xb9c13c86070dda 0x22dc0a5819b006e) (w 0x194101821300ca 0xf3c4f582038bb6 0x2b6c2df8637007a 0xf2c394813d098e)))) (q (q (q (w 0x18dc09e8729007a 0xf62638adb0b7e 0x276c21083f30c95 0x2bb410183a316ba) (w 0x133c22984710d9a 0xd941b080650bca 0x4f431b803d0786 0x1ca42638adb0b7e)) (q (w 0x306c3308222807b 0x80e61988b71742 0x80c38885a50e55 0x18dc24d849f0d76) (w 0x2b6c01e813d0b7e 0x30ca101c729098e 0x133439482030a92 0x2ad201ec735007a))) (q (q (w 0x14a41af420381d2 0xb9e074841a8447 0x140428184e10a81 0x66c16a85450286) (w 0x85402f892f0b1a 0x299c1a3405f8672 0xd1e3d5830f07d2 0xdba2d2c0e90f95)) (q (w 0x1a861ef864b87b2 0x18ea366c5ab0a01 0xd2400b83f300b2 0xc245a286c70842) (w 0x3132238c60108e2 0x1b9c36e8ca10386 0x7a421187ab0ae6 0x11c4169836507e2)))))) (q (q (q (q (q (w 0x30cc229837f1032 0x17941e78bc3099e 0xd96109813d00ca 0x11c60748acf0e59) (w 0xd9409e85738e22 0x16fc31b860b0bb6 0x138c39484c715b6 0xd9609e89eb007a)) (q (w 0xaa4153854111c5 0x18a4546859f0b72 0xb4c2b18545056a 0x84c5768c331032) (w 0xce4388848f0e52 0x133431b85db0932 0x16fc01e813d06ca 0x15ca1b2c4c715b6))) (q (q (w 0xf41b28711091e 0x794344403d827a 0x222c15e82870c2e 0x1c421b2c96709ea) (w 0x123c27ac72d0b4a 0x2d622b9c13d0e22 0x18dc56140b18162 0xd9413c88190bb6)) (q (w 0x131c2df806512ae 0x114c5ad803d031e 0x2d43884365899e 0x2c41b2872b04b2) (w 0x1944b1830f0622 0xf3c267845316b6 0x28d2188c03d027a 0x54c1b286471446)))) (q (q (q (w 0x3c38f82210066 0x3b406e80e90eaa 0x4f41e78311018a 0x54e2b9806516b6) (w 0x176c2a286370c11 0x9e416888190b1a 0x2c4267895708a6 0x1941108b2f079e)) (q (w 0x4f45ad84c70b7e 0x2d612c80b48163 0x1e412c852b0535 0xa6e37d87150e42) (w 0xc3c14d80b50e55 0xf3c267845312c6 0x4f409f80b10eaa 0x2c60a9803d00ca))) (q (q (w 0xbcc03f853706bd 0x133c38b83bd016b 0x192a14dc453091e 0xbcc05a83df1686) (w 0x13d2188c7170df6 0x54c058813d0536 0x3ec62740b1807a 0xd0c00b82ea82a7)) (q (w 0x2e2412a429b8692 0x2e8c14d841f061e 0x2f5c34b86a50dce 0xf3c24d849f0942) (w 0xd9615b869085d7 0x13d614d86a517ad 0x24fc29d816f034d 0x2d6229dc3390a0a))))) (q (q (q (q (w 0xad4129898101fa 0x1cdc2dc85770c52 0x86400c81430a76 0x206443e8957046e) (w 0x1e424780e9156a 0x1cd409e84930e22 0x126401e85bf00ca 0x8842ed80b1099a)) (q (w 0x4f433987208a77 0x96449687108ae7 0xf42d2c72b027a 0xfcc36c453b8a76) (w 0xc3c48d8b590c03 0xa8404081368c77 0xb542a286bf0706 0x14ac1d484fd03ba))) (q (q (w 0x50c31d873709c2 0x20644ab82370032 0x1c4424780e905d6 0xf403285e5027a) (w 0x176c05884cb099a 0x206110853b09c6 0x18432886010c7d 0x246c1a18349002e)) (q (w 0x2042d241dd861e 0x2060588b95007a 0x1b0a175c3d90641 0x17a41b743218b56) (w 0x3c1fb82190092 0x43455f8bdb10fa 0x3a4518807d0406 0x124c388807f091e)))) (q (q (q (w 0x1f62ed813d0e5a 0x1f4188848f08e1 0x20401e813d027e 0xf6058841d172e) (w 0x13ca03ec53710b1 0x13ea00bc015002e 0x2061f18389070a 0xeac1b78321133d)) (q (w 0x1fc05a8b4306b6 0xf439940b185e6 0x120438784da8407 0x2552190c2030623) (w 0x9c41b7438381de 0x20d42ab827196d2 0x2e3a1d4c4811622 0x12041d48751128a))) (q (q (w 0x11c62ed8b768753 0x136c5bb8ae112e5 0x1fb2266c48116d2 0x13341d444f3836e) (w 0x2eb425384f28753 0x21cc20c893515da 0x84c23887730aca 0x12042f283a90e82)) (q (w 0xea6190820309c6 0x29041fb8b691209 0xea424080ef0fce 0x1d42190c2030642) (w 0x2f121d4c7491342 0x264c3cf4419818a 0x18b418783a9094f 0xea45fa82030642))))))) (q (q (q (q (q (q (w 0x80c190862d061e 0x13ce6178c408753 0x15244d0850d175a 0x13742b2869f0a96) (w 0xea43a0876b0ee6 0xea610183210c5a 0x15945be858f1545 0x1eaa2d2c7510a77)) (q (w 0x2bb42ca83bd162e 0x16ac58745e996fa 0xd0c2a282d509f6 0x271c42f46019866) (w 0xd1c2ca83f107e6 0x134c24c87ab0f82 0x159c30083bd0792 0xd1e18784810bd2))) (q (q (w 0x16921f9c0ed150d 0x66a1a3c62d068e 0x1b140e183d5012a 0xddc11986970dc6) (w 0x84c5d6893515da 0xd1c3a087730aca 0xc8431683a909c6 0x16fc2a0803d0bca)) (q (w 0x1c1a04ac7370406 0x1204119c5db0c5a 0xc1c59a89aa8643 0x3744c589a1001e) (w 0x19420e8bdb0cd6 0x1aac23889550902 0xd1e2408955018a 0x1d6c3cf817b0e3d)))) (q (q (q (w 0xd1c1c1832101d2 0x14f424089550426 0x25439482030b7e 0x2d0c59a835e82f7) (w 0x22040cd82d500ae 0x152427943478296 0x268447c8bad0a96 0x84c3b1895d126a)) (q (w 0x23e45d68c408753 0x1cf42b289a10572 0x1524303827905a6 0xb544e985450a96) (w 0x3bc3f38a410b4e 0xea4109862d0902 0x80c3168095068e 0x1e7a15cc7290426))) (q (q (w 0x5ec31682b917ea 0x16fc29e82030e52 0x2c6c359860682f7 0xd5c191836f0aae) (w 0x2b44007806d166a 0x169c1798b4317b6 0x120453783f90b56 0x1cdc04a820302f6)) (q (w 0x5ee4c48920812b 0x2e0a15cc41f175d 0x1f0449083f1170a 0x1dcc3f2893f049e) (w 0x107c52a424f857a 0x1cf415e8ab11342 0x3e44fc8110868f 0xc3c0bd82591482))))) (q (q (q (q (w 0x1943b987630cd6 0x268415c8a5482f7 0x93c0bd85650573 0xaf439e417b807a) (w 0xea647e8762849f 0xea447e895d0571 0xc841a3817b049e 0x142a0bdc203012a)) (q (w 0x184c30b858f083e 0x159415e8baf0573 0x80c0bd83210f3e 0xd1e29b80b082f7) (w 0x155c240862d04e1 0x1cf4138cb110ab2 0xae21d4c17b0406 0xae615e8ab10aca))) (q (q (w 0x9645a643a98752 0x1d8c4a1816107ab 0xf543f343f18cd6 0x14ec3a9880b02c2) (w 0x1941a3827107e2 0x5ec10184810752 0x41204ac737012a 0x254240803d0466)) (q (w 0x2d4436f417b8406 0x14c45af42338dc2 0x1cf21a3c5ab0b42 0x80c0bd83830c5a) (w 0xdbc1f28ad28753 0x168400482fb0316 0x150c3f383f70b56 0x161c21043d58b7e)))) (q (q (q (w 0xe1415e84d30932 0x2541d483d50606 0x1f9c1f480ef1482 0x150c101817b0902) (w 0x25bc12243a98b7e 0x2e7443243d58c0e 0xea417683d50dde 0x169c2d785ab07ee)) (q (w 0x3bc3f38a410b42 0x80c0bd8481012a 0xf962d38ab48753 0xbec1f8ca59001d) (w 0x9644af85231482 0x3bc1d4817b0406 0xd1c377441f82f6 0xea420f80ef1286))) (q (q (w 0x5ee101809502f6 0x2d621a3c5fb1139 0x13e412243a98152 0xbfc280441f8c0e) (w 0xf4138810488e3 0x219201ec17b012a 0x241420f800f065e 0x16bc1fc83f705fe)) (q (w 0x1f9c52085a10b4e 0x9c624084e101de 0xf2197c16908e1 0x80c0bd809504e2) (w 0x1e84609875e807b 0x1d1a04ac74d0f36 0x304c3cf417b92ea 0x304c4bf42038f4a)))))) (q (q (q (q (q (w 0x80e0bd820307ba 0x1cfc138c85b0ec5 0x2afc101875d0eb2 0x2543d985c30b42) (w 0x264c3d04095807a 0x80e3b7879b0e9a 0x216c3cf43dd807a 0x1e4220fc9930f1e)) (q (w 0x16740bd841f0ae6 0x1d04484875282f7 0x2f440bd876d0ed6 0x16742d08603157e) (w 0x15141ee87b30b86 0x2e3c3a84095812a 0x10743a3874b11ba 0x216c45b878e82f7))) (q (q (w 0x20c21eec179094e 0x255c20fc19b00ba 0x2d8c10980fd01f6 0x1e643d2814b1562) (w 0x1d621eec3dd0f22 0x5ec1ee875d04e2 0x1d4c340877282f7 0x18ac0bd876d0e82)) (q (w 0xf403280950406 0x5ee01e8738812b 0x2e3a04ac53f0129 0xda426242038942) (w 0xe0426885a70c7a 0x9c6240870f1316 0x1e6c1c0cb7f0f4d 0x107419082710c62)))) (q (q (q (w 0x2912138c095007a 0xf763188a1f0a7e 0x120401e82710f42 0xf743b74271812a) (w 0x254240803d04e2 0x8c401e8b80812b 0x22e401e80950f26 0x264c3a64271812a)) (q (w 0x10521eec03d0f36 0xed42d088070bfa 0xf74238c0ef04ba 0xf7604a82710a7e) (w 0xf43d088b90129 0x14fc23844a787ba 0xf743d084a708e3 0x9c21eec095007a))) (q (q (w 0xf41ee876f08e2 0x2541c18271812a 0x1e6c1c087a0812b 0x254318862d0ede) (w 0x25aa04ac03d04e2 0x9c61e782131346 0xdac074846f0249 0x107441a887f0fb2)) (q (w 0x2540bd85b51172 0x15e458e41258bb6 0x4960bd8125091e 0x1e5c09e88050e4d) (w 0x3ec20f4125824a 0x2ac4110885501fa 0x4f40a582130e2e 0x20144ba86ff11c2))))) (q (q (q (q (w 0x4960bd88b9024a 0x22e43ac82890d9d 0x1d1c3c788050e3a 0x2632092c17b024a) (w 0x2a4c2d789251532 0x2c4a1c0c0ef048e 0x1f9c20d85af14ae 0x3bc1c082a50bfa)) (q (w 0x2542da85c7020a 0x4160bd81250c56 0x1d64110808d10a9 0x1e3c04a810504ba) (w 0xf52046c17b0e8e 0x169c2d78a8d071e 0x3d415389990836 0x12842114105891e))) (q (q (w 0x219c04c42a5960e 0xfa41e782a50b82 0xa960748abf0b56 0xa9445882330ec5) (w 0x2afc20d85a705aa 0x179424780e9020a 0x254394897d0c56 0x1cb40bd8125011a)) (q (w 0x10743188620811b 0xf439c808d012a 0x25616d8a08811b 0x29b2092c4b50855) (w 0x11842f842338296 0xe061fa842a854b 0x1caa1c1c3e90869 0x5c461843d584ba)))) (q (q (q (w 0x328c22e8b5887bb 0x307a20fc6410d7a 0x1f7a211c3d50de2 0x1d4421ac9570252) (w 0x1d3c38987470c5e 0xf54378825f0846 0x170428387328847 0x106c1f9841288bb)) (q (w 0xaf422e873c87e7 0x11764be84238846 0x260a237c59f10c5 0x11d426a44718c5a) (w 0x131618f842a894f 0x238a279c2db13a5 0x131227cc4fd03a2 0x12cc51b44c58966))) (q (q (w 0x150e2d585248a77 0x10aa2b9c5bd0856 0x16ec5ba45798b56 0x167e1d5836e8b0f) (w 0x4922d2c4af094d 0x112426041258b76 0x185a224c42d0862 0x2ca2260c4a30ad6)) (q (w 0x31b22f4c5750656 0x18da300c5bb096a 0x188630486070bb6 0x2a5231dc29511f5) (w 0x18f62ce85a70b96 0x17a339c45706cd 0x1b942aa405f87a2 0x149c27f43d18d36)))))))) (q (q (q (q (q (q (q (w 0x17442e784e48aab 0x1a7e14582d28d13 0x1a96032803d0eed 0x8ce11985951841) (w 0x1aae35789cd0d21 0x21aa35fc9cf0f55 0xde41d246c58516 0x12a63f584a8874b)) (q (w 0x2eba2c3c4b50b0d 0x84c41746c7857a 0x106c22985f48db3 0x1b7e17c85608dbb) (w 0x13ae16a84eb0db9 0xc2e513830b0685 0x2b32181ca990605 0x155c5b246dd890e))) (q (q (w 0x3152370c4910c0e 0x1b9611080cb01a6 0x1b9e0878b6704c1 0x1022376c0cb18b9) (w 0x15343da46ef87de 0x2884285470f85ae 0x115c50647158a1a 0x1d2e241841a8e7f)) (q (w 0x22423a6c4b511d1 0x265a3a8c46d1156 0x226456e47538906 0x1c3a3acc5cd057a) (w 0x1184267470f88d2 0x16d4296818a8eb7 0x1d7e2e688ba8ebb 0x133a3b1c1cf11fd)))) (q (q (q (w 0x1eae1e7876f8936 0x10923e0c4af154d 0x17845c347cb8b22 0x129e31684a68f9f) (w 0xd561aa8b6110c5 0xe240b5802306b1 0xd6643184fb03a6 0x1f66630856b1215)) (q (w 0x2cca3f5c0ed082d 0x13545b484db0962 0x13dc20b47ed8c5e 0x235c42a44f79532) (w 0x202e23087a8900b 0x170a418c80312a9 0x16842d3838f1486 0x1f5620a841b0faa))) (q (q (w 0x6523fac7f5080d 0x249241ac1790426 0x5e446443038606 0xbe0178a6490b3) (w 0x45242fc2f3150d 0x21ce07688678046 0x1a7a42fc85f1515 0x151c4e5469f8426)) (q (w 0x22662c9890c9123 0x10c422183b11209 0xec62de83f51432 0x22762de832b11e1) (w 0x11fc45cc47306dd 0x7f42bf402f805e 0x2dc05e812e9177 0x47e223811e817b))))) (q (q (q (q (w 0xa6614c854f0be9 0x4c609888e5026d 0x1552338c3c10ce1 0xbd43f5455589c2) (w 0x235e23d84148fd7 0x134a3a5c0e90e95 0x88c19b48dd8906 0x1e02111c00900ee)) (q (w 0x944b048e18592 0x1d2c52c8115082a 0x13dc58948e58906 0x4540078353017e) (w 0xd4e492810f14b2 0xd4e1a983f907e1 0xd4c4398b4d1291 0xfe6049875686a7))) (q (q (w 0x125a439c1010861 0x1052478c36906da 0x100c22984670eaa 0x23ee17c8aa491f3) (w 0x22e1b584870115 0x24a243c0e50219 0xa3c30741fd83fa 0x20bc4d8856b04fe)) (q (w 0x132c30b48fd8426 0x2426318831091ff 0x274a490cb4709ad 0x89c1ee492d8a8e) (w 0x836106858c925f 0x2ec217844b0b61 0x2fc2d840bb816e 0x105420b84450762)))) (q (q (q (w 0x13842de83f50176 0x2bac19a40bb8016 0xee40fe40bf9456 0xec62de838083fb) (w 0xeac225c7c70f79 0x159448347c7875e 0x24d64e38a24920f 0x138429481f70a41)) (q (w 0x15ec2bf85bd064a 0x15ee03683568a43 0x11c249fc3250859 0xda458a4471896a) (w 0x231616b88c49287 0xd0c1a580390639 0x128c1df84ce9293 0x25761988a8492ab))) (q (q (w 0x3a4afc5bd085d 0x2de5558a91016e 0x2e620980b908a1 0x2172228c5e1142d) (w 0x176c3118b3703f6 0x29dc05b881692c3 0x39404540b787ea 0xe44180400b8016)) (q (w 0x193461040298052 0x1d3a045c2db0a8e 0x164c31d464d84be 0xa4438c496f912a) (w 0x22361fd888c92e7 0x1d3c389846d0bd9 0x25fe24586068bdb 0x1f3e2ba87cf06dd)))))) (q (q (q (q (q (w 0x37e06f80f1001d 0xe461ca839114c1 0x234c16985830c25 0xdba1cac28b0b9a) (w 0x88c0b5458388fe 0xe401b88cc8447 0x23362c9884e806f 0x9523a6c5bb0e99)) (q (w 0x258208cc2530232 0x18a24c1c4890c5a 0x26262e5858f153a 0xa3c16981bd0bdd) (w 0x129e25884a6837b 0x1f02401c6311005 0x18c441843fb87f6 0x20c61fe88728f83))) (q (q (w 0x112a3e3c4bb0f8d 0x176c370444b8976 0xc0e07783028dc3 0x29223fac2db0fe9) (w 0x34c06a4873951e 0x262e4ee82ae81ab 0x24a02fc18f00bd 0x24e052809d03e2)) (q (w 0x2bda04ecadd0f19 0x101457782350a8a 0x4da4c6c28b05aa 0x265e0138131039e) (w 0x266656b8bc70261 0x1e144d0c0650ef1 0x122415381369347 0x14a417b84fe9357)))) (q (q (q (w 0x2736081800e938f 0x98e132826304a5 0x296408a8023001d 0x12d41424023848e) (w 0x16ec25a8aa684cb 0x276e3198b68850b 0x1d7a070c0e115a9 0xf43bd48fd91fa)) (q (w 0x12cc26949dd80ca 0xe7448543db87b6 0x2b9c395439d873e 0x13663e384d8873f) (w 0x1eda243c077090d 0x5e43df490b85fe 0xfdc2398a6e93d7 0x2826135866093f3))) (q (q (w 0x213a0c5c3330315 0xd401b433387ba 0x2836033800e806f 0x138457e82f306b1) (w 0xc0c2d78a5e86b3 0x1f9a181c275122a 0x80250fc3f708e6 0x103c20483ed07de)) (q (w 0x28860818b048403 0x1f7608083fd0fb9 0x1c36392813b0e19 0x103c610837f12d1) (w 0x19b45d3437f85b6 0xfb41f78367165a 0x7042c5466d8b32 0x5d428641c1899e))))) (q (q (q (q (w 0x1cfc4bd41758ad2 0x2344129450d8a8e 0xbee17d841a91a3 0xd540e983890445) (w 0x88e2aa8a6110c6 0x30606180c10b61 0x2722061c5db0c71 0x280c287435581ca)) (q (w 0x16641f4859504aa 0x16c615d86448a1f 0xd62106c54f0419 0x164446243598a52) (w 0x3084183838292d3 0x27cc12b4383915e 0x270615e81791382 0x2182228c36d08a1))) (q (q (w 0xe8428548618192 0xde61bc889e8743 0xaf40bc88cd0c25 0x5c1e78062913f) (w 0x6540cd8c3302ee 0x215433086550296 0x272613582130442 0x2f0c2b589791835)) (q (w 0x198432a827b00c6 0x9ac15e822110aa 0x84c0ca81770336 0xc5d346558296) (w 0x215433086490caa 0x272413582bd0442 0x16d412e8a3c8cab 0x27ce19888ee9393)))) (q (q (q (w 0x280e2dc85e10c45 0x175411382c104d9 0x9b6231877e844f 0x434087807904c1) (w 0x260415d8c508583 0x1a0c33f866301ae 0x2e2a331c01902ae 0xf44d0467f965e)) (q (w 0x2686629886a8d07 0x162a512c4bb130d 0xbea488c3431222 0x40c4ae4a2788fe) (w 0x24be114892e946f 0x29063c580650efd 0x7aa521c4b908a1 0x78c2b8817d03be))) (q (q (w 0x26940f5417d8586 0x12e408d881283bf 0x15ec007411b8bc2 0x194a0f5c7f9064a) (w 0x8843eb825503c2 0x121c526810c8ae3 0x16ec25c8b028af7 0x3bc23f81e68ca7)) (q (w 0x2916510800e83cf 0x1eda51fca3f1726 0x12cc1dd4a4994f2 0x1943c043bb863e) (w 0x1c6252bc78d149b 0x1dea52fc71b00ca 0x299e3c38a6580ca 0x1c6253ccc371019))))))) (q (q (q (q (q (q (w 0x3a542c46108ce 0x27743c340218042 0x1a963528782950f 0x13f2341c6830f09) (w 0x149c27085550dbe 0x6bc47146df82d6 0xe4c5304a918afe 0x1384540886905fe)) (q (w 0x158447143938a4e 0xf8e1d783e290d3 0xdba2d2c6310b49 0xe2c1f142fd85fa) (w 0x15d4195844a8717 0x10c40848a1287c7 0x23ac19285ab0856 0x3bc1a9444b8b6a))) (q (q (w 0x238e07488e486a7 0x1bda472c28f0d35 0x114c40246f781ce 0x15143fe42ab8556) (w 0x151c43747fd84f2 0x21be08f812e900b 0x7dc0228a1d06b9 0x7de27088ed0eba)) (q (w 0x2832475c9ed1019 0x2d521aac10d06aa 0x227441949ed8936 0x20dc4ae800e941b) (w 0x287606e80ed1427 0xbee1b7881d05f5 0x29e2540c13f0e01 0x4f452f4a79912e)))) (q (q (q (w 0x1b9601d86e49527 0xaf4558888b0476 0x1943984a958442 0x94c3728250953b) (w 0x5bc48b46e58442 0x245e558888b01f2 0x2a9631185cb1219 0x2ad615e82bb135d)) (q (w 0x84c417856d11f9 0x94c4978256905f 0x194046872e91fb 0x29d439d8947125f) (w 0x12d439a87290e62 0xa2c55287349587 0x1cac5618a6b0e76 0x16d431782b315ce))) (q (q (w 0x137c1278733056a 0xd1618e8344849f 0x2fe44068c1b1839 0x163c2e9856d0ad6) (w 0x29ae4b386150c2e 0x9ac5e2817705c5 0x88413d8287110a 0x283c395426b8426)) (q (w 0x1264400886c85c7 0x2aea26ac4d509b6 0x10ea400c71f13b2 0x122440088550512) (w 0x135611085e509aa 0x28cc5658b2514b5 0x1de442a82790512 0x1cf4188872909aa))))) (q (q (q (q (w 0x88415989c9128e 0x13562da8631073e 0x18c4159851f0e0d 0x135425385db0a22) (w 0x147e4e68a1889ab 0x8a400c82f0e69 0xa444b988110eaa 0x20043bc89b104f2)) (q (w 0x9e44d840238462 0x454116800f123a 0x17b407386f714b2 0x8c3a487430a8e) (w 0x17342da83b506a6 0x245426f84d50e76 0xa2c4d840238e66 0xd4c34f874886a7))) (q (q (w 0x1cec48a80230e56 0x137c127873309aa 0x13f44cb84228047 0x1d2427085270566) (w 0x17c44d8854508a6 0x1cac14585cd11a6 0x31434f873b04ba 0x974395828b12ae)) (q (w 0x1ccc26a873b0046 0x2c7a011c4df049e 0x8dc11c82070076 0xb4c61e887b04a6) (w 0x2a7c2e8828b0442 0x2b9c39582b30e92 0x1cac34f85b50c5e 0x8c39e862f15ce)))) (q (q (q (w 0x93c2da84d50e76 0x284a011c73309be 0xfd440b8a7701ba 0x88420c8414849f) (w 0x1356524872a8833 0x16d429683b50445 0x275c179822389c2 0x1bde0d8822e8bdb)) (q (w 0x62c1da855b0da1 0x275c530855510c6 0x1b462da84e10a4e 0x147e28f81011431) (w 0x1d84052855b0391 0x257402285428ab7 0x2e4c089800f0662 0x235a022c41d1072))) (q (q (w 0x13ac402454387ee 0x722275c5470bce 0xaf434f41c9839a 0xed456b84f8839b) (w 0x13e629384e10b6a 0x1b7c2f3c6f70f9d 0xc045ab85c30c6a 0x131c26f85b50aaa)) (q (w 0x8c531852709c2 0x1b143954301801a 0x5aa0b2c14302ca 0x16d41808165076a) (w 0x59629385e509be 0x1452180c9231261 0xc0a28ac5b50d16 0x1992181c25d1496)))))) (q (q (q (q (q (w 0x155611089a10956 0xca447689411421 0x149c27085b51246 0xd3c04f84928def) (w 0x1bdc3ae81fd069a 0x88c17788690392 0x13e41da863513ae 0x131c26f85b5152e)) (q (w 0x298c29384e10bca 0x156c249409f8046 0xda4040839109be 0x13842938023098e) (w 0x244918165076a 0x137c2da809f0d16 0x8c531852709c2 0xc5c129409f8e6a))) (q (q (w 0x72653a872882cb 0x1cb418180950e5d 0x1cac12e82750926 0x137c011809f0392) (w 0x39c52583f0813f 0xfe20e4c25d1726 0x1874040851f0012 0xacc31a89d70aee)) (q (w 0x13842938a6315e6 0x7243958a750e6a 0x137c39487110926 0x4f404f85e5098e) (w 0x230432640818046 0x24543d985630ee2 0x1cd42938a6315e6 0x27e040802309be)))) (q (q (q (w 0x1b7c17c800d0bcd 0x17b41c986d10a2a 0x16d41da87b31482 0x149c270808109be) (w 0x1de2111c02314c6 0x19454b8275811a 0x88c3ce87851162 0x182c04084df013e)) (q (w 0x158c4608022813f 0x88e26f87290e5a 0x1cd213ac06504e9 0x88e011822314c6) (w 0x13842da83b51521 0x1b0c31a42ef8a4e 0xacc0fb83b306de 0x131c26f84e114c6))) (q (q (w 0x88c39a852d0046 0x1ae44314223813e 0x20aa181c36b05e6 0x177406084c7097e) (w 0x2a5c1b682ef0bf2 0x149c1da83031482 0x2042da822309c2 0x1cd453184df013e)) (q (w 0x4d4549434d8046 0x3c4e3802b004e 0x3042fc834d07fe 0x29042ee82ef068e) (w 0x7dc1da83290606 0x20426f85b5152e 0x1384111836d013e 0x8c39a8a630a4e))))) (q (q (q (q (w 0x6cc1178a72804f 0x1774454857f07ee 0x149c270836b06da 0x27c04083b50e76) (w 0x24006802314c6 0x138429380270316 0x137c111836d0e6a 0x22fc117400d8b6a)) (q (w 0x15fc2fc81b3049e 0x27c2da82ef111a 0x1384111836b06da 0x137c579802314c6) (w 0x341598527102a 0x1cd415986350e6a 0x3601184c7013e 0x43a013c0810e75))) (q (q (w 0x624477402b84ba 0x266c43e82a90542 0xcc44ae836f0b56 0x2de4504409f8ca6) (w 0x21540cd80cb01a6 0x306110814b0466 0xac1498867106d 0x1f22015c02704ba)) (q (w 0x30439541358922 0x1ca4397872d0056 0x1ca2015c00d09be 0xae26f802b0426) (w 0x6263a082db0e85 0x1caa0c5c62b12c1 0x212413841b38392 0x34011872b04ba)))) (q (q (q (w 0x7de06087188393 0x8c10981c9027a 0x137c4ba800d0056 0xac1be80230056) (w 0x2afc4be402b8046 0x8c01581c987ea 0x292c022402b804e 0x158c060872b04ba)) (q (w 0x2e6438b87190c2e 0x3401185b5027a 0x1c5a022c2bd0426 0x3ac395813d03ee) (w 0xac02284990a3e 0x116109800d0046 0x31402280e705c5 0x3a022c00d0056))) (q (q (w 0x41c06c80e5013e 0x27e31583e3161a 0x27c38b82330e31 0x1cf4315839f027a) (w 0x9c00685b5008a 0x116011802b018a 0x40c4ae83e90815 0x1c4c06c80e5001e)) (q (w 0x1143a18189027a 0xac062800d09be 0xfd450e40458046 0x24ba015c02b008a) (w 0x137c013800d09c6 0x1c6a015c02b0e62 0x19543a24045891e 0xdbc1fb8418813f))))))))) (q (q (q (q (q (q (q (q (w 0xed4395800d163a 0x3062da802b0a5a 0x30417683df06bd 0x8c5cc807b05d6) (w 0xf92060c02b0a5a 0x9e40608abf01d2 0x88400684e310aa 0xac29683b50e56)) (q (w 0xebc04c40c18b6a 0x16ac17686e906de 0x2afc17380e90a86 0xac2968023091e) (w 0x137c01180c112ea 0x2a02040c0810e76 0x131c225809f00ca 0x171c040800d0046))) (q (q (w 0x1ecc39e84df0b6a 0x266013802b0a5a 0x1ecc39e8a050219 0x14b4013809900f6) (w 0xca442840278056 0x9c03d810713ee 0x264040800d09c6 0xac29685b50b8e)) (q (w 0x1caa006c02312fa 0x36015800d12b6 0x247a011c2910e35 0x7e4045891304f2) (w 0x12ec42e402785b6 0x126c613402b8aea 0x22e5bd869c8103 0x94c47e854f1915)))) (q (q (q (w 0x27e2b584e48133 0xdba060c269109d 0x20a0c4c47d0922 0x14140b7826903b2) (w 0x7de3498b388107 0x7e614a82810bdd 0x18bc3f689bd08ed 0x8be12d872a8447)) (q (w 0x34119cab30e6d 0x189c39e873b049f 0x976148843484b7 0xa063b280650ecd) (w 0x96c12f89371692 0x96e12d86310fd2 0x1cda150cab30e75 0x226429742b3801a))) (q (q (w 0xadc2d842e38a8e 0x157c004885e85d7 0x105c2d087bb076a 0x2b641798533001a) (w 0xc0e2db88f285df 0x177423c80b90829 0xcc61b58a5a8173 0x342d984b108a1)) (q (w 0xcc623c8330868f 0x2c741a6c90514d1 0xe46537887e869f 0x12ec3de83b310b9) (w 0x154435e43938b76 0x3345a086411752 0x17d42c885cf018e 0xa5c59e85f112ae))))) (q (q (q (q (w 0x127c26743b58442 0xe6c0fa43e38786 0x7d614b83b50be2 0x26a1f8c0e91079) (w 0x169c20b41fd83fa 0xe7425184ce87f3 0xffe18f8af8873b 0x1caa1f9c2f307e5)) (q (w 0x3d439544198ea6 0x10d63178ae681eb 0x2362073c0e70e55 0x12e405f444b8516) (w 0x8b439540bf86da 0x11e60768a26845b 0x11f62b689bb0b15 0x278a248c4a50e61))) (q (q (w 0xa8c39544b18206 0x56e0ad872a8547 0x1caa11fc23f0e55 0x90439542438486) (w 0x3be077872a8483 0x1caa122c2450e55 0x3c43954247848e 0x36e06d872a81e3)) (q (w 0x1caa075c0eb0e55 0x57c395425984b2 0x8ae115872a82bf 0x1caa0b0c1610e55) (w 0x8c4130416982d2 0x5ae118816a84c3 0x1caa157c231055d 0x1f9c39542a7854e)))) (q (q (q (w 0xa7614e872a897f 0x1caa26fc9250e55 0x212c39544f99256 0x149e432872a8a2b) (w 0x1caa296c9270e55 0x25b4395452f9252 0x157e4d9872a8ab7 0x1caa291c5230e55)) (q (w 0x2d4c395457f95a2 0x16d65a5872a8b63 0x1caa2eecb130e55 0x2c0439545e78fc2) (w 0x17be40d872a8bdb 0x1caa2fccb570e55 0x1f4c39546279726 0x38e071872a8c9b))) (q (q (w 0x1caa345c23117a1 0x5cc39546b9940e 0x1b46403872a82e7 0x1caa1b9c3730e55) (w 0xa4c395433d867a 0x1b7e48c872a8527 0x262a374cb4f0e55 0x8c445046f78462)) (q (w 0x4ce11881328e33 0x1caa197c32f0e55 0x8c43734105820a 0x1d0640a872a8dcf) (w 0x1aca098c2310261 0x37c39546b38462 0x1d0e118899881bf 0x1caa3a4ca1f0e55)))))) (q (q (q (q (q (w 0x280439547539356 0xd6611883588eab 0x1caa3aecb4d0e55 0x8c41604761947e) (w 0x79e0f3872a8583 0xfca013c0270e55 0x10d439542318462 0xb944168b7287e7)) (q (w 0x1df4006877a85cb 0x301425e8a78886b 0x27142e685470c22 0x18461d384a8897b) (w 0x1cae2e686130f62 0x3fa3decc6912a1 0x8f2003c0070cd2 0x17a2ecc0d30bb2))) (q (q (w 0x243c1a446698b7e 0x30c31247c98332 0x2a22061c5b90c52 0x119c1da47cf807a) (w 0x127c0fa84ce876b 0x1cba0fac467076a 0x1943c343b5953a 0x9fc47247d3886a)) (q (w 0xc9457181ea8fc3 0x15cc0f9862883d7 0x10b453f85750a62 0x16f421585ab0b4e) (w 0x100432341f3864a 0x300c0ac43dd87ba 0x22420acc5470a9e 0xfd44ce457382a2)))) (q (q (q (w 0x3b435985008fcf 0x1ace209841b0b56 0x1ea23f4c3f50ff5 0x40c3ff47a9925a) (w 0x1fa45ed80dd001e 0x255a3f4c3f5082a 0x40421947ed8de2 0x1fa423f847306de)) (q (w 0x1e943af87988ff7 0x1ea43cf47ff8f46 0xd5c02180208f53 0xfd41798a8b0043) (w 0x8620880208087 0x10c3f386c70f51 0x1ffc1fa841705aa 0x3c02483bb0ac6))) (q (q (w 0x10c010841705ea 0x10cc259889d01f2 0xdbc59a8a0b0fce 0x11cc240845307ea) (w 0x863fd87e908fe 0x10e23a84851415 0x90a024c521089d 0x12d426c42f58b46)) (q (w 0x95449a80068777 0x4da003c59907de 0x40c086441190de 0xdec336441780da) (w 0x1e2a219c409081e 0x1161458289008a 0x11d61ea82f5073d 0x1854242c4531289))))) (q (q (q (q (w 0x1c0a26cc5cd0fbe 0x168427b45a3827e 0xbac0cf44f788ea 0x34c372886b0f53) (w 0xa2c4c68b308fd3 0x9023fdc4610896 0x21ea3ffc2a701ce 0x19720f4c1e503d2)) (q (w 0x2cf42fa85d10a8e 0x7a42c5465d8be2 0x17fc2b04801840a 0x201611682408bff) (w 0x2a2a403c0e70229 0x984088481181d2 0x75c01848159266 0x3a0b3c1670a02))) (q (q (w 0x14cc1918841102a 0x2d4179835706be 0x75e1fa8ad90f76 0x5a419785ff0489) (w 0x3c567816703ae 0x16bc1b483231082 0x2b643dd83570b56 0x3bc086416785e6)) (q (w 0xfd40b3833700a2 0xbcc1ab835f0a52 0x44a0ebcad90f76 0x75c19b805104c2) (w 0xd5c299852902ce 0xfd417980b506be 0x125a028cad90f76 0x14cc0cb4167870e)))) (q (q (q (w 0x2cd40b3823103af 0x1582197c3f700a2 0x1f43fb815d0712 0x1f602885ab05e6) (w 0xf6419bc13f0e15 0x20f4177836f0f26 0x14459a832f01d2 0x1f603e83f507ee)) (q (w 0x162c2b28c430e79 0x1d1c3c88705042a 0xeac1d683590926 0xe1c1b783af07b2) (w 0x2cd41de85a70b42 0x1f42df83f700a2 0x1bd42cb817480fb 0x1c7414b86cb0472))) (q (q (w 0x1bca197c7470f22 0x5140a4859702ea 0x2b20bac23d0472 0x1dbc27240ad840a) (w 0xdc4325423d8bd6 0x20410a880d0df6 0x1eb4056823d0b1a 0xa5c14182950e36)) (q (w 0xd661de83e902ea 0xda614b846711b1 0xda439083590e25 0x1bc40ba4359865e) (w 0xcc1ac874f0f46 0xb9c00780c50a52 0x1f45ed8acf0462 0x14459a83f505e6))))))) (q (q (q (q (q (q (w 0x167a03ecad907ee 0x14dc3fb835b0712 0x1eec1fb85ab05e6 0x167a118c05115b2) (w 0xb9e2d5835b0d86 0x2c741c486b312fd 0xd661fb85a706de 0x1c0a24bc6b30c0d)) (q (w 0xf4352871b0276 0x1c2c09d87228a03 0x123c1fa85010f26 0x163209dc5a7092e) (w 0xf43a28703042a 0xcde19b8792892f 0xf6409d8545092e 0x1f4173853306b2))) (q (q (w 0xef43dd83f505e6 0x2b641fb8051166a 0x9243cb407d8462 0xd0209dc7470f22) (w 0x114c1de813b1832 0xb9e2b2889e8277 0x4ec3a287870f1a 0xf42d186a48277)) (q (w 0xcdc09d861f0c72 0xeac1d6835b0a52 0xbbc1b783af07b2 0x1f42bf80ef070e) (w 0x1eec0288b350462 0x16842d383f707ea 0x5d2028cad905e6 0xf45438745008a)))) (q (q (q (w 0x1161c383e711e2 0x1e0c38d83690f15 0x2b411e858c80fb 0x1bec1f183d3042a) (w 0xda414187210e26 0x1e5209dc70d11b2 0x2c7403e813b065e 0x114c02283570646)) (q (w 0x26541b740338066 0xbcc4fc847f166a 0x2b64007806d14de 0x2652022c0510fd6) (w 0x112c39d407d87b2 0x314019807d163a 0x2b12019c06d08a6 0x110c0b3407d8a52))) (q (q (w 0xffc2168357163a 0xcc0368103064e 0x26c0ae808e8067 0xb1c13b821b034e) (w 0x16b431c82af08a2 0x218c2218447088a 0x14c02683e708de 0xd6c478838702ce)) (q (w 0xcc29b80b1016a 0x1f454584df0b7e 0x2b64007804500da 0x1444088a6f0fd6) (w 0x1ac40cb403385e6 0x13422e8196809b 0x293c31c804c80a7 0xeac58e846f00a6))))) (q (q (q (q (w 0xbcc408804506a2 0x14453783870066 0x1340eb835a809b 0x3c022803300da) (w 0x14440887eb15b2 0x75c1af404d85e6 0x1b40228033009a 0x20441798ad9001e)) (q (w 0x1a92019c0510fd6 0x28a4281404d8902 0xc4c41f842080a3 0xd3a029c49f0ace) (w 0x40c547406d8726 0x23e59a84d080fb 0x136a058c5b30315 0x162205ac331166a))) (q (q (w 0xa1c10782370386 0x5d613d8b0a8277 0x62e406860f18f1 0x1d6a0cbc2bf1051) (w 0x6e443541d7879e 0x19c081810a8373 0x856541858a841f 0x16dc18183fb0669)) (q (w 0xb5c1e383428437 0x163c35787148463 0x8f64f486130d22 0x86e006836d0435) (w 0x9de43d803b0fad 0x112c1108b3d0fd1 0x81c63042af8516 0x191434983bf099e)))) (q (q (q (w 0x8d446281570cf6 0xa942c885cf0ba2 0x112c069828b09c6 0x81c2c98b3c840f) (w 0x141a103c28b054a 0xbdc57142358a66 0xf3c33842bf801e 0x194409f8060858f)) (q (w 0xb92177c0cb0c7e 0xe417742e581a6 0xbbe1e7896b0686 0x400a831d148d) (w 0x1a5c34286af145a 0x165453683ed06ce 0xd2c1cd8a468607 0x18b4253808e8627))) (q (q (w 0xf7434c408f896a 0x1ce411789368647 0x8be39887cf076a 0x1e82197c3391211) (w 0x18b43d3813316fe 0x1e6c19c84c70622 0x24243c4432f865e 0xed41178339065e)) (q (w 0x71e0e38606845f 0x2eda197c27704d1 0xaec1b2433184ee 0x2a408c87d70d0e) (w 0x1052002c221000a 0x46624480e907ca 0x8bc398803d0769 0x9d44c98434845f)))))) (q (q (q (q (q (w 0xce43988065011a 0x1b3a046c22f0e52 0xadc191426b84d6 0x2c9c25442758576) (w 0x318438d812d0256 0xaf453581190922 0x18b404e878d04f2 0xed401e82130622)) (q (w 0x1ca43418339098e 0x1812046c08d045e 0x2762ed857d0d16 0x46630189850c09) (w 0x142a095c8cb0be1 0x163c62586ed007e 0x26d42f888d90d2a 0x1184453403f8516))) (q (q (w 0xbac2ec819e845f 0x67e110828b15e2 0x2f5219ac2bd0729 0x102c203803b0252) (w 0x2a842c98591109e 0x9b439243378d8e 0x158c09d426d950a 0x94c15a819f0c52)) (q (w 0x194381419f8442 0x6ac39443418e02 0xe3c1c483568357 0xd462d68240869f) (w 0x9020b0c1610e51 0x8b412143598b5e 0xe74336435b81b6 0x36e06d880486bf)))) (q (q (q (w 0x10c21b2ca2f0c51 0x40c088804706b2 0xa644db8860808f 0x9062d4824086b3) (w 0x2942035c06b0e51 0x255a1b4c00d0202 0x2594394412b8256 0x6a4394425b84b6)) (q (w 0xdb63fc800e8353 0x282a19fc33f0331 0xc9c1fa8abd0172 0xc9e2a68a388173) (w 0x9dc1c3c0190751 0x2f420843898fae 0x21e0d882a3010e 0x1cca05ec0df026d))) (q (q (w 0x124c39940df92fa 0x4e403786fc8547 0x252a09cc711001e 0x114c16688890b02) (w 0xe561de84d71242 0x80209ac36b0269 0x13ca1b5c6e504ee 0x88457f437f86fe)) (q (w 0x18bc1a3439b82f2 0xe7654387d2868f 0xbea1d4c5bb1485 0x16e401540f381e6) (w 0x2fe2dd80be8057 0x27820f9c4bb03e5 0x3406142fb801a 0x27e2b6809e8187))))) (q (q (q (q (w 0x1ca21d5c1491675 0xeb62e4825f84be 0x1ca20adc15b0e51 0x14e439443bf8a6a) (w 0xf76295872887a7 0x1ca21f2c5370e51 0x86439443e78a62 0x68e0d187288433)) (q (w 0x1ca203cc0790e51 0x1d4394407f80fe 0x1c6038872880eb 0x1ca20afc15f0e51) (w 0x61439441838306 0x61e0c38728830b 0x1ca20aec15d0e51 0x684394416382c6))) (q (q (w 0x6760ce87288343 0x1ca212cc2590e51 0x69c39441a5834a 0x5b60c7816c834f) (w 0x8720b5c18f02d5 0x63c2a0421d831e 0xfee0c7853e87ef 0x982208c18f0a79)) (q (w 0x58427f418f831e 0x13fc0e9816a84c3 0x97c2e341d389f6 0xaaa218c5b70843) (w 0x119c5ac42ab8516 0x2032057c0af1156 0x119425184c908fa 0xb4411c44458b9a)))) (q (q (q (w 0x89418e83a31786 0x1944327863f0d5a 0xf3c1a5803900c2 0x19ec0018156844b) (w 0xa1c324864501fe 0x8e411d866104f6 0x944372825302fe 0x118457740038442)) (q (w 0x58c17b809681ff 0x29402080a0812f 0x28601e87648083 0x3a052c2871875) (w 0x14841d78301142a 0x16f4227852909c2 0x207453e4157864a 0x28ac23d811a8603))) (q (q (w 0xa8a08dc7e70602 0xfec12f431d8eae 0xebe00685c50b86 0x106a218c3bf0861) (w 0x1b217cc48d05f2 0x1ecc211406d87ea 0x16cc2998a4f0d62 0x165c4e889b88847)) (q (w 0x5e416589910ac6 0xefc2d984208597 0x31445180ee888f 0x130a228c4eb121a) (w 0x4520c3c329030e 0x119e007845d80ea 0x11be4ab80c509d5 0xf742708163119d)))))))) (q (q (q (q (q (q (q (w 0x29544f2890688f7 0x11fe3fc815688fb 0x3aa246c2ff09f1 0x12460868113031e) (w 0x172224bcc0b1381 0xf541cf80ef09ee 0x130e0b085f88947 0x1326075815f048d)) (q (w 0x74a268c3d30b8d 0x58412141d38b56 0x8b612c8523045a 0x6a2261c3bf0985) (w 0x1b6a0c6c1ab031a 0x202226bc797001a 0x3a00dc01d0036 0x1ac03a81a106b6))) (q (q (w 0x6865548198803b 0x13ce148827f0d4d 0x14cc17981d30825 0x22cc137811883a7) (w 0x5e443c4119858a 0xff43f982be84df 0xac1258960857f 0x7f2015c4b50b76)) (q (w 0x462038c00900e2 0x1f1c0fd85db057e 0x161c12583b90726 0x18040478043096a) (w 0x12d41428afa8087 0x57445a408f8b76 0x178c1b78577036a 0x13843118a030c4a)))) (q (q (q (w 0x105454c88b88233 0xe2c04d41fb81c6 0x2cfc2c581ff0146 0x57427e409b8ac6) (w 0x1d4007415d8ab2 0x1e12125c06b03fb 0x11842f98767040e 0x279c1b3420780ca)) (q (w 0xc28488ae857f 0xb441668bc310f6 0xbce1108a23079e 0xb3c0e0840505dd) (w 0x255c2ec86e5056a 0x1cb439b83cf05e6 0xd9e2ed85bb083a 0xb6c172830b06fd))) (q (q (w 0x884511800309ba 0xd9c39742e58dca 0x6ee0dd8c588617 0xabe2f98461055d) (w 0xc2c397841d0e76 0xfb4163834a8617 0x2024207840b002a 0x1cca163c0d30036)) (q (w 0xcec2b8430b8616 0x32c07c82b7059e 0x21ac4ab82c10dca 0x4fc1798ab70682) (w 0x1e1c3b382c7079e 0x16fc0328207111e 0x4fc0ee42078442 0x1dec3ba82f3879e))))) (q (q (q (q (w 0xc2c39982070eca 0x18841538710840f 0x7042a284530617 0x16fc15a82cf0b1a) (w 0x4f41e785db0b76 0x83c264800e859f 0x1bf407382a70dbe 0x4fc09e82590e22)) (q (w 0x1d5430f420f8e76 0x1e404d81610677 0x1c4437e873501ce 0x75c24c813d04b2) (w 0x96435c85bb079e 0x83c2f28639027e 0x1cb403287310b7e 0x26e39982070e5e))) (q (q (w 0xb3431185cb0549 0x28bc2154207856a 0x188c31285a7158e 0xeec238420f8b76) (w 0x1f0c37c43418c5a 0xd9e2ed862d1306 0x19439883410e75 0x172c0cf437f8136)) (q (w 0xadc2b881db112e 0x16ec08680f90fae 0x302406580c50442 0x12d43ee824b0e6e) (w 0x107a1c5c28b0bb2 0x4ec2c78567126a 0x32c00187a9112e 0x1b146048a230cba)))) (q (q (q (w 0x299c171870f0442 0x19414585d90716 0x1972171c37f0136 0x7840bf8399083e) (w 0x2c46487d706de 0x2f24086800f01f2 0x21ac4ab80c50196 0x5fe110824b0bb2)) (q (w 0x131c13286c90415 0x78603287670ee2 0x5fc51184690cb9 0x1f7405f82210d8a) (w 0x1c5c0328767096a 0xa2c3b685d91042 0x82e18a850a82ff 0xfe01f854d118d))) (q (q (w 0x26c171817f03c1 0x39c5e4846682ff 0x12d43ee871104b2 0x43c03a883883c3) (w 0x7843a880c5022a 0x44a0f0c25900ca 0x996007810300d6 0x9640f082790992)) (q (w 0x26c1bf817f0fba 0x224048836e8137 0xd62020c0410146 0x164c2c78a23126a) (w 0xf042c54091819e 0x1c3c63d88c70316 0x162428482548147 0x22542a785931312)))))) (q (q (q (q (q (w 0xaec15b82b50146 0x26e04d8a9c8147 0x1cba0bfc5091311 0x4c404409b8136) (w 0x4e00d896b002a 0x62e42b8bdf1489 0xdbc0c4834f0c41 0x204c13c842d0976)) (q (w 0x36407289570ca6 0x7862df80c5020e 0xef42b181ed00e1 0xc7c21480931372) (w 0xf640d18bfe80e3 0x1c4515836f135a 0x176c03f8085026a 0xad41518101082e))) (q (q (w 0x1b9c07c88390fae 0x16fc157873b03c2 0x26c03f818b083a 0x1962038c73312fa) (w 0x18b40214135842e 0x10c604873a8087 0x786021873a8347 0x15c444b817f0275)) (q (w 0x1f5c46482b5056e 0x16ec2df86e701f2 0x25c007413b8442 0x154c3cc841707ca) (w 0x32c06981e10276 0x12d402181a3018a 0x26c03887dd00fe 0x2cf2021ca9d0e5e)))) (q (q (q (w 0x154457740718996 0x10e021872e812f 0x88433180710cfd 0x1c660486c50032) (w 0x10c04d82590ec1 0x2443a84043953a 0x24623687d10522 0x301427788eb0b19)) (q (w 0x22b416a80508137 0x10e021872e80a3 0x163c52e85670415 0x17d42f8854d12a2) (w 0x4ee2308b3118f6 0xb6c45782ef0449 0x1cb439a82c7079e 0x1994372417f827e))) (q (q (w 0xe0c4b580390196 0x107400982db115e 0xabc0bf41a383b6 0x1074282817f911e) (w 0x69a0f0c73307ba 0x1e446f81430096 0x62440c849310d6 0x1cb438885db079e)) (q (w 0x12e36487fb0e76 0x124c2a282190bbd 0x5741e781890b1a 0x1fec39d872d0e22) (w 0x17a402581ff0d92 0x12e02181e109c2 0x5761e782210345 0x1074282804b02fd))))) (q (q (q (q (w 0x12e54e87330086 0x5fe32982fd09fd 0x67a015c62d0055 0x147408c873b0c36) (w 0x23243eb816f056a 0x58c0bf80f90056 0x138c25a85b90a3e 0x10c27083dd0bd2)) (q (w 0x58e13b8ba88233 0x1cea08cc1190095 0x46401587350aa6 0x58a08cc04b0086) (w 0x4c40db81638f52 0x114c3a185030052 0x176455b80510196 0x1b141458c090286))) (q (q (w 0x138c1ee83671482 0x297c11080430b72 0xa608c804b0d92 0x1e1404685531481) (w 0x19408c87670052 0x92c08940298096 0x7cc40f836e8097 0xc941f3807f1456)) (q (w 0x2a74021802900a3 0x4c1e784e68053 0x6744f9800e8233 0x13241a8822b02b6) (w 0x39c3ff86df0526 0x91a098c259054e 0x58427e802d0bf6 0x15dc28d417f89c2)))) (q (q (q (w 0x8ac0ad800f036a 0x1b7c14984c906a2 0x16e415380e70ffe 0x2ba4123415b84b2) (w 0x13f427f802d071e 0x67627083dd02c2 0x13fc2a282d50f69 0x67e270816109fa)) (q (w 0xb443b89870679 0xf740b0817f0bd2 0x8ac11f417f89c2 0x1cec098897c8347) (w 0x1fd20f0c0430052 0x30820f6c8f50252 0x11ac16d83030252 0x55432f80608417))) (q (q (w 0xc341d1854b15ca 0xf0400a88af1932 0xc0a030c2db0626 0x184105889b170a) (w 0x1e3c38e82db03da 0x4c40f080618ed2 0x1cec0bf841d0a0a 0x10c014825900a2)) (q (w 0xa40ad897c8263 0x4c40ad80610086 0x964028873b02fe 0x107401480430a0a) (w 0x4c61ee819e80c3 0x96407381730e69 0x1ae42a382f082b7 0x179412c815b0dfe))))))) (q (q (q (q (q (w 0x10c098805108c2 0x4c603084610052 0x6c425c82c51405 0xe3c2b0836f035e) (w 0x58427e82610bd2 0xa402184e107ba 0x16fc03085e50c72 0x1e3c12c802682b7)) (q (w 0x184014876902b6 0x2a7402180510262 0x147c075845c804f 0xa402184b504b2) (w 0x9e3978a9d004e 0x35c1c482eb0cb5 0xa60a880050032 0x1b8c35e86ed1939))) (q (q (w 0x7042b3845508be 0x30045e188750b1a 0x1cd2028c213079e 0x1cdc39d8c150ff6) (w 0x2f8415a805080c3 0x176c2f287370e5a 0xf441b089ae80a3 0x1462dd805081af)) (q (w 0x1c445f380570315 0x1b242df818f0e6e 0x144098c0270426 0x14639983b5004e) (w 0x16fc030813107ed 0xfa030c02700a2 0x31ec07f8a23136a 0x1e1c230828b0c76)))) (q (q (q (w 0x88403280611482 0x2f9a01fc051004e 0x84c60480f910a6 0xfc3c8879510b2) (w 0x9c2df818f00a2 0x1cec0eb872c807f 0xc1c16540518932 0x16ec217842d0b4e)) (q (w 0x3fe06586ee80c3 0x12d442c80f900c1 0x4c639b8027007e 0x302413c86d71481) (w 0x540a28b210de6 0x2f9c41a8a5f006a 0x5e442c8a230d92 0x4c453382130442))) (q (q (w 0x188201fc027007e 0x2f0c39941318a8a 0x307c15a80c30ac6 0x21f441341518426) (w 0x158c2bb861d0b12 0xf3c0988c3282b7 0x30ca098c7330b7e 0xa1c13d880101ae)) (q (w 0x5740a883cf1786 0xfc2dc85050c16 0x24fc39680270426 0x22f437e40d7807e) (w 0x15dc09a818910fa 0xad406185630aea 0x3e441b87d70e22 0x1cec364803f01ae))))) (q (q (q (q (w 0x81c39940c38e66 0x30c2f2869f0c72 0x9c01f85b90b7e 0xadc0a283d08187) (w 0x9e460f8855046e 0xf3c09888011866 0x1cb206bc3710442 0x6240ad80d7089e)) (q (w 0xfc39d87110e6a 0x12ec1b786c90426 0x1ccc013826b0972 0x1ccc1748b3081af) (w 0x34c18b82750d52 0x18ec145869f0196 0xdc413580d71812 0x30c25d84b906de))) (q (q (w 0x30e11080270426 0x35e14185d10549 0xadc15d83230e59 0x255c4d088570196) (w 0x84c145896f0e22 0x4439d818f1042 0xfc2df802b0a3e 0x2a7401380c3096a)) (q (w 0x70c0458c1e807f 0x2b461982cf027a 0x1cb441a8179079e 0xfc39d80270e6e) (w 0x9541148bbc8117 0x18416580f90072 0xe5c38840c382f2 0x12ec25c813d06de)))) (w 0x20d45f380150186 0x84c2ed87370dfa 0x9c09f808b0672 0xc38e76))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,255045874411501523093374222376),(2,3763374506008939503635),(3,31133455804271451089190916),(5,123708816728197),(6,2040039),(9,53331213328389),(11,59380405968901),(13,4630945797),(14,1049439877441421352),(16,123709488275657),(17,963856090553565245),(19,140201960611880),(20,252570296490454562622253793301),(21,1148557008704381143),(22,70126147164364328548991125),(23,1013427027972497541),(25,15369674953),(27,5838544903),(30,139102516093015),(31,1148534461332889653),(32,65894131807251809006846087),(33,1148544363044741160),(34,125909182619849),(35,74356870853029284300251188),(36,9371986446866886279369),(37,101165137281064),(38,9335047914476721348704),(40,1135029715066429525),(41,56631359103055),(47,1117018606568546321),(48,9408839394916714733609),(49,9740317759665520820228),(50,712789),(53,9195020328),(54,77380661434350473490129109),(56,309515236545895644104428421148),(57,923348437818286213),(58,9195003944),(60,9731907624),(62,1108003719927685255),(63,13490004008),(64,563003285842878544),(65,42207978913407579308308911862795526150),(67,6383280597668063223860),(69,42373807874515158517981282743345750101),(70,1139536065151549513),(71,77077507516134644034158792),(72,68726389645341),(73,7674773355910401163398),(74,563005485268770889),(75,563005484933161013),(76,4612100383680718094340),(77,37782916742514940358017068),(78,5192928284428498097129128608366645),(79,4686036005705858367546),(80,9334953287748799856712),(81,347128892523232067049202201199165076537366),(82,4161183789),(86,56630217924649),(87,309514329371897559621302272004),(88,1148557009912316124),(90,77380587534781989078606025),(91,1121518367771648213),(92,9335052418626105188551),(93,8523427206779434082451),(94,8117414155483207483444),(95,1148544363515273416),(96,314467599726934280691729629190),(97,42373807886897279104663726045765836885),(106,382851053202612229),(107,563003285439995957),(109,103366442246196),(111,1835164),(112,120960574529683),(113,117107988676660),(115,10537312308),(117,10000310324),(119,14295408692),(120,86321663090740),(121,981901830580838533),(122,117108525670452),(123,5838782483),(127,50583239565331),(130,1139536064345776180),(139,1769964133459124242),(140,252569087158806578371603087366),(141,9408825884122061283485),(142,8301958181607116439685),(143,121508518387858),(146,1148541614467727558),(147,34088081924117),(149,7859258800049681301557),(153,9372085527150213128245),(156,85771705983110),(157,2535556246331276132891619422781444),(169,218258896773124),(171,9371986446866886238354),(172,37782953514402599168942084),(175,90718635196456),(176,125905154768936),(177,2028389529189993270509296863559684),(178,222104704614422),(179,9298167940976811319452),(180,125905155432500),(181,774709854475821097),(182,1026915284114505769),(185,6789068420596221313076),(186,3959857172),(189,139104865656919),(190,69825900986415),(193,96218475716648),(194,127005338427432),(195,8781695141206379520040),(196,139103053660317),(198,70126183868674899044253736),(199,136351857418281),(203,8523595823),(206,623991603715478062227486310440),(208,675621311187591206),(209,846779546632224820),(210,6789194543930004275240),(211,8560081975006121230376),(212,8560118003803140194344),(213,8560118009300698333224),(214,307038147283241843596432998420),(217,1121514515252518964),(220,32988906004525),(221,5369208877),(222,68727664525357),(226,1148557009912299708),(227,76473782453557428969046052),(228,139102651064417),(230,69827377405993),(233,616563358684819084082625814569),(234,138554371514557),(235,563003286044188745),(237,55528894382125),(238,3800421136337113251856),(239,4685968424769251753998),(241,3355828239),(243,1013427027905683508),(244,7449518127),(245,1040449725382860996),(247,860283745827127432),(249,1148544913002586313),(250,4612122915423555747869),(251,30226466282644251840389124),(252,563017027187785773),(253,8301994215352474583092),(254,80273543839784),(256,3394583758416736583686),(257,572013784035156041),(259,633902378211913085466601758783),(260,222104771739692),(262,68724845813801),(263,77380661330763833568460990),(264,136349911810145),(266,1013431976713895984),(269,1121520016971981000),(270,97318457409577),(273,1148554809278275741),(275,69823015378970),(277,12550823988),(278,7859213776699468972072),(279,563009333559468052),(280,436895898267099206),(281,15436079229),(282,1148554809546907849),(286,2576138397605417973879515526840364),(288,1130506872912248884),(289,828760198978109492),(290,846774597487591476),(291,846777896022474804),(292,69825901232169),(293,9799016488),(294,26391030718471),(295,16711147645),(300,12415565864),(301,75263933868849319014531125),(302,69827377405981),(303,16711622696),(305,4094124054),(306,968375084753387560),(307,69827176153135),(308,30829748429675369062522886),(310,1135023664799686749),(311,60480052248617),(312,454916893577650184),(314,22065220713917243963097092),(315,4161183751),(320,117661972889672),(322,1148541614467727495),(329,1139511871801630772),(332,68725651120157),(333,97926681115946059326627910),(334,103915527053364),(335,69826236514351),(336,16912474215),(337,1835152),(339,139100905775156),(341,959335446885081129),(342,83018967040070),(345,2039910),(348,69825901289525),(351,405366852517576753),(352,1116975180893265973),(356,140204444491960),(359,5172640914298832903885463050772532),(370,255041643134185340548315152390),(371,8523669545),(373,26105864236),(377,463924093772177448),(378,1112490274037334068),(380,1031441426414805140),(381,77078319285472674971369662),(384,959379983817744517),(389,76473708738658527363891228),(392,9445872501804441968840),(395,27112497196),(397,6913015855),(398,1008920676277534853),(400,1148557008503054549),(401,180756776931144553109288796164),(403,572025879065657421),(406,122060220784775),(407,252558508504482631453908467751),(408,252558508319983662220550750212),(409,38385534820281199980855300),(410,8523849781),(411,4685968437415044874244),(413,5192928282312582728849758226645044),(415,2988701341749629755430),(416,1148557008637272279),(418,6612318096553315727870111797805062),(419,140204444491995),(422,8449599697538193727694),(423,1067465825119158408),(425,69827377799221),(426,707147614802559121),(429,101166076813364),(431,2576175533993429202830648507203628),(433,563003285440184340),(434,5172633493308243056726681073467526),(436,136903627702419),(437,27808467073966003240550453),(438,1040449724912550020),(441,828757999954927668),(442,126454307012705),(444,68727664648261),(446,109961632555080),(448,1108007568553976006),(451,3099219652964123844614),(452,3099332256699643035669),(456,633901773896568271928531976393),(458,9445746397709763321937),(461,83020040544297),(462,1139537163924963430),(463,140754200477748),(464,495452590437032015),(466,51132458672198),(468,1153061707776221399),(469,26296276637646806627688466),(470,140754200363048),(471,1153058410315153608),(472,1040453574143418566),(474,1753300),(479,136904835899432),(489,136904835670056),(490,16711622708),(493,1013430876867518609),(494,128108608659496),(496,123709689569425),(497,53332488675407),(499,128108608430120),(504,117111747322013),(505,1148554810687758388),(508,138003005079700),(509,1049465172316979241),(511,968387732828618887),(512,328789163828887559),(520,1117020816129425449),(523,118210990080135),(524,1013428127953821748),(527,309513120224685469469543284740),(528,136905708339240),(529,9408960999806658117728),(534,122060220711062),(536,136904567349288),(537,314469716601659354334378688532),(538,116556286443604),(541,123709890199580),(543,8523669598),(546,314474552489445790383671296044),(547,140204444524584),(548,76775866352537745550262422),(549,68725651185684),(550,15301845101),(551,1071983720276877513),(552,117106377793596),(557,69825901371479),(563,828743705095618600),(567,959335446885138485),(570,1153058404811571252),(571,123709890871453),(572,123709353992325),(573,1040457422299242536),(574,968356391780409406),(575,1144041314314805449),(578,140752588628061),(579,110511455912069),(582,1031442526463107124),(584,1116975180087861289),(587,7932671965476793163814),(593,1153058408100331572),(595,140204712927451),(596,3542202753600629358668),(597,47832111587335),(598,4649007398023202455628),(600,1040449725718405255),(606,572025878931480629),(607,120960574963764),(608,69825498570814),(609,1121522215591247912),(610,9076811512392852299977),(612,846777893941313576),(614,1153060607928999977),(616,1121531560635858984),(618,64987621964039613358063668),(619,9372067508903412670505),(620,9445746345482826268732),(623,117112082825268),(626,4612176960270029504558),(629,959348092879806524),(631,7248404528),(632,454917444138770437),(633,4612118397529807486992),(634,2028481149447986733830678185058374),(636,118211795779636),(643,140204444549345),(646,1837537374222688337),(647,9076798001586788524070),(648,1148557008704381135),(650,9445872477611964604468),(651,136905708339252),(652,116558702321748),(655,127008492937348),(659,139100905914420),(662,1022420481855488052),(663,1022418281489924148),(669,1153045214095073481),(673,120410818715796),(682,26296350424622001954111492),(685,56826302378620841930293300),(687,564567156693471051244406808628),(697,563006585048571949),(700,1108010317802823878),(701,905309846831792274),(705,1013431426824708302),(722,1139547610023682263),(728,140754200223796),(730,1139534415213010996),(747,68725651382325),(750,959367887646392372),(755,968391031362986036),(758,120960709206068),(759,1153060607525888052),(763,139648446742625),(768,1148557008301646014),(774,405366852517617708),(776,4095609582160590848076),(780,4685968447312394502206),(787,118209849221172),(797,562979093835259945),(798,1130521714037350462),(799,216055242866692),(800,218254266122244),(801,1026930674592751688),(802,213858904293420),(803,222652312633348),(806,1153060607123234868),(810,4685927911616676274217),(811,3350793),(814,2535528999559530187260511503294468),(816,222105442885678),(817,247614305092903857923899490325),(820,1031390840020606993),(821,1143996227424780340),(823,22542538678277),(825,15053106167432971141196),(826,9371648620261259255829),(827,252558206272996199300352745478),(828,3318049),(830,38385534833790349327089670),(831,28412966872742469436612612),(832,69825901010985),(836,563017580701925422),(839,3350823),(841,213861052039244),(842,217707194990636),(844,222105241501740),(845,224854020571180),(846,37478951172067865758367772),(847,68723637919785),(848,119860794826897),(852,3318085),(853,12064612022052593172518),(856,1153058410315161801),(858,3318087),(861,222657145061452),(862,217709342736460),(863,3800470679781909323849),(864,224307217989731),(866,8389042212),(867,8523726870),(868,5704687645),(870,1062975420302393508),(872,1112492474402766900),(873,1139540462795194525),(874,69218862368708617372147772),(876,68726859538473),(878,1013431975708008605),(880,9408979001010155659412),(881,37480722248671019093557292),(882,387356301359226901),(883,1117003218574016565),(884,140754200363060),(886,1787975784867209222),(887,50583239294995),(888,138548934582325),(889,18135842856281024290144260),(891,77380661402825823907708981),(899,9445872513899271299292),(903,68725181620297),(908,860291444220592181),(917,38388006891177951707627582),(927,68726725288027),(928,136904768675892),(929,9298226487218117181493),(932,123709756710964),(933,123709353918621),(934,1148541614467752086),(936,562996686692261908),(937,9335065897534787518516),(939,936835043887792261),(940,8523849788),(942,950360687451996212),(943,69827377799260),(944,118210990374964),(945,990887036851560596),(981,436899747497435209),(983,2250741493062791380996),(984,69827377741886),(985,140204713124072),(987,118211795779732),(988,69825297276990),(990,309517956370694820995495493673),(991,56629546762262),(992,1139547610023633044),(993,9445872513899338244253),(994,69827176489022),(995,1153061706769506511),(996,4990062091780815136696132941717512),(997,67625804152854),(998,8523595798),(999,16979533911),(1000,68727664713757),(1002,9445872513348978516116),(1003,4161183766),(1004,69827377618992),(1005,110510986133520),(1006,140202833797267),(1007,69827377725500),(1008,224858516987950),(1009,1148557009912430812),(1010,56631627538511),(1011,1148536116775346377),(1013,117112082866309),(1014,138548934516756),(1015,572025877857476637),(1016,69822545518633),(1018,454914145604149284),(1020,127008023060627),(1022,1148557009911390269),(1025,9335174023513430990996),(1027,101165606961204),(1028,3557064724),(1029,9372080965826292457557),(1030,3320765255823988736044),(1031,140754200223928),(1033,968384434159108228),(1035,120960709206164),(1036,1139548159442812989),(1038,121510330744989),(1041,959379434061930643),(1042,8227819860760944164884),(1048,135254360244371),(1049,981901830849675412),(1050,6912548900),(1051,14429642884),(1052,10134519894),(1053,1040445326731427912),(1057,117658213949526),(1058,110510986133649),(1059,68726255484981),(1062,40136872173576),(1063,8523235366),(1066,454896551270432809),(1068,56628405936150),(1069,572013784035156009),(1077,4026966052),(1080,8560329651540653170750),(1081,74357424376962982666748052),(1085,4161183782),(1088,463926291520200745),(1089,486444291267928132),(1091,1035913683047981109),(1092,69827377856604),(1093,8523259942),(1097,53331213467656),(1102,1040455223410835663),(1106,53331213467716),(1115,55528894308390),(1117,139654017433743),(1118,990895282651799685),(1121,69825297104934),(1124,3557081110),(1126,8523833382),(1128,47833453936662),(1130,1108003719927218271),(1133,1031445275242373253),(1134,1013431976244936861),(1136,9187491975184096673876),(1137,123709353820317),(1139,69827377766487),(1140,1108007568553975958),(1147,1031448570488528965),(1148,7859258800048003850292),(1149,1031448024021835924),(1150,279247368904425476),(1151,572017632325902398),(1152,38387490413869084560539692),(1153,463922444504735785),(1154,1031444175731146949),(1157,1031442526463230085),(1160,609136323133165802925433847856),(1161,68726255288356),(1163,70126220933327874010636341),(1165,6912925703),(1174,68726389776452),(1179,1139547610023633080),(1180,59378527240209),(1181,8117414159882394960005),(1182,56631627399206),(1185,139653010940109),(1188,98531217821736868141146180),(1189,69827377872958),(1190,1135033560404377661),(1191,1135017067729715261),(1193,1130533264211607716),(1194,572010485164662857),(1195,4026966036),(1196,68726255329297),(1199,1040453574143393942),(1201,544757998046121431976292982854),(1203,8523595835),(1204,553996086185402441),(1205,53331213451272),(1207,68723033874473),(1208,382843355748802580),(1211,69825901404201),(1212,69825498669118),(1213,224306882363473),(1214,1278049),(1215,9335178530960543686844),(1216,5838979091),(1223,122604070322238),(1224,56631426072617),(1225,463926292795433001),(1229,1148557009912176828),(1231,1139527817807634633),(1232,34088887427113),(1233,125358688600164),(1234,8523227183),(1235,1139541013222342862),(1236,7674750854955835465861),(1239,38085258954455229361668140),(1240,69827377799228),(1242,8389361723),(1244,9408965508355497582782),(1247,1040453574143418569),(1248,999917323299905577),(1249,70126220825214540153864254),(1253,59380540940324),(1255,463924644064911433),(1257,59380540940356),(1258,55531578957860),(1261,9372081032905092726991),(1262,1139537157682937943),(1263,108312969494662),(1269,56629546786838),(1270,53332421566486),(1271,50583642480708),(1272,56631627472937),(1274,8560329699926614810760),(1277,1824027674583752780),(1278,8389492795),(1279,68726255386672),(1281,9445881510652762874046),(1282,10134478901),(1285,981902929958609095),(1286,69823768099480934700171412),(1287,55528894308372),(1291,77380661420849021262217422),(1292,1040453574142902404),(1293,8117490733720443977873),(1296,118210990375047),(1297,6912622639),(1298,140202699579596),(1301,140202431144134),(1304,139102516387987),(1306,14905424104259827433478),(1307,127008023134343),(1309,69827377815646),(1310,1139547611433017528),(1312,138552828133500),(1318,139652204838999),(1321,56631426146377),(1322,69825901346878),(1323,139652339761278),(1324,12349243527),(1327,117661972529180),(1330,126458065109079),(1332,120960709206212),(1336,52232909922324),(1338,68726255165481),(1339,120960574963845),(1341,67076786634805),(1342,990909029500035205),(1346,954848891298914397),(1347,1139537163924217958),(1348,1736791),(1350,9335178530960543547549),(1354,572004437380735012),(1356,117112082899092),(1357,1148544913002610895),(1358,1753173),(1360,8523825262),(1361,8523825255),(1363,1108007568553951367),(1365,1121518367436087431),(1366,1148549312122708154),(1367,8523235350),(1368,8523259926),(1369,8523849831),(1370,4095636594410694066220),(1372,29140413816852),(1374,1139528917520589001),(1376,139102651064477),(1380,8523825199),(1381,1153060607928934588),(1387,16913375373),(1390,8523317296),(1397,1108007568822427783),(1398,7382630441),(1399,68726725247029),(1400,68723033915428),(1402,120960709206173),(1407,10133848102),(1412,15905456176),(1414,140204713124024),(1416,1148557009039925461),(1420,1837521980522930254),(1422,139103053717710),(1425,69827377766453),(1429,3557138452),(1434,123709689569481),(1438,563000534513369133),(1439,16040902799),(1442,436896997912944708),(1444,1139547610023649464),(1452,3099179116718851145732),(1453,6308945939),(1458,8744783632612264747156),(1460,140752589652175),(1461,1153061707440685271),(1462,1139534415213011092),(1463,1013427028240867476),(1464,77380587534779238151594132),(1466,9408979023553500029150),(1469,4094124070),(1472,77380587624847377844412468),(1476,13503584176538181550119),(1480,14315123789751604518916),(1483,139652338819167),(1485,1148557009912447198),(1487,9335178530961348853917),(1488,5369094183),(1489,37480759142159166646894668),(1491,1252047979570151442),(1493,1040455223679312073),(1497,38386900045993434027507756),(1501,628947897160025248592247275670),(1502,2656412220204165152772),(1505,60479649685552),(1508,122060220301447),(1514,1918587497101152796676),(1515,1783478785128718412),(1523,56628070391816),(1524,117110337503365),(1525,463918595744276548),(1530,69825901289513),(1533,224854221955118),(1534,29319882602901320837275694),(1538,68726725238869),(1539,101164197584949),(1540,8389042196),(1543,12349145109),(1545,486445391383273513),(1547,69827377856572),(1551,4161241129),(1552,454910297112125460),(1553,9445881505696973373481),(1555,563003286044237904),(1556,4161232934),(1557,68725584339012),(1559,8523726907),(1561,7248412713),(1566,8389115949),(1578,3173119231343938551812),(1579,414377899861377029),(1581,53332622934089),(1583,98531217785703672605704233),(1584,6375989296),(1585,2619671861042086060036),(1588,37936372719621),(1601,26391030702085),(1605,68726725247027),(1613,15053115172981817532478),(1614,29140078370836),(1627,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c01c86ab0631 0x27c449e814d0636 0x2f9c0bc814709ba 0x84c39b8735106a) (w 0x30c0458339000f 0x22e3998027083a 0x16412b8bd50401 0x14943e4816f00ba)) (q (w 0xe6425d832b0af2 0x1b4c303836f08a6 0x151415380e70dc2 0x158c09e897d059e) (w 0x16ec1e78bc31866 0x16639d82130bb6 0x7ac1c6813d0615 0x28ac1b7834f07be))) (q (q (w 0x1cb419281f300f6 0x4fc2df86fd00b2 0xfc04580270e76 0x2f541b140598e66) (w 0x143c12b80150072 0x20d40bc8be71846 0x81c09e82130e6e 0x56404d40398b76)) (q (w 0x20d45f38569002a 0x22e61e821304de 0x17942df86390071 0xe6013803f00b2) (w 0x1ec07384170125 0xa8c4be808907be 0xe425d8a2500a2 0xe602c85e5007e)))) (q (q (q (w 0x8bc20785850f79 0x2f5203dc3cf08c2 0x19bc0cc8257006a 0x1534256817114e2) (w 0x30cc26783a7135e 0xd6109846115da 0xf0c1b183ed00f5 0x2641268bd480f7)) (q (w 0x30f401a807b1906 0x84c09e89b5040e 0x11842dd841d0c16 0x30ac47b8c04806b) (w 0x16fc31c80348113 0x1642f28027007e 0xdb201ac0390a0a 0x144192841700e6))) (q (q (w 0x133c03d80c50546 0x289424c84610bca 0x1640138039006a 0x307c13f808a806b) (w 0x3c449d82448073 0xd601a873280a3 0x8ac17d8aad0c3d 0xac1a040598b52)) (q (w 0x178c13989b88057 0x4bc23b811f0aea 0x21400484b5017a 0x178444e836e80e7) (w 0x7bc4dc407b8b4e 0x214039829d0aee 0x3ac3ee84b500de 0xdba037c00b00f6))))) (q (q (q (q (w 0x872039cbab03e6 0x4741b7408583e2 0xc945d581f300ee 0x15c426408b8a3e) (w 0x4343b68709060e 0x24e030842d06aa 0x84c01c82cd0145 0x24c07c87370e5a)) (q (w 0xac39d80270b76 0x1f7425a803f01ce 0x19a439a4039806a 0x1cb403786fd12b2) (w 0xac39d80270072 0xfc0738bc9001e 0xe601a87dd096a 0xc1c56b86cd0249))) (q (q (w 0xbdc0b487bf0062 0x107439b800702f2 0x3e403980078672 0xe436e857b00ee) (w 0x9c0738bc9001e 0xd401587dd096a 0x18439b4031807e 0x24439b4039896a)) (q (w 0x4e424840618e22 0x1be00487dd0b7e 0x1d4404c80c904e9 0x1cb423682910532) (w 0x1cec03780f90e22 0x18428f82130022 0x9c015873b0062 0x1a018c035096a)))) (q (q (q (w 0x3e441b8109020e 0xc43b0808b0072 0x12d401f80270056 0x14b40164007806a) (w 0x1e0038a9c804f 0x166a015cc8318ad 0x1cba016c22907de 0xdec5eb4007800e)) (q (w 0xf3c4818beb1866 0x3dc00a8bbd0c82 0x5e448d883517ce 0x2e42018c13f0426) (w 0x322c128403585d6 0x17f402384d48073 0xd9201fc5ed01de 0xfd42dd8381154e))) (q (q (w 0x255c13c897e808f 0x2a6420980c5071e 0xad43eb40618916 0x10bc023806f81f2) (w 0xfd42dd8061144a 0xfa023c5db000e 0x16fc31c804704b2 0x10ba039c0070b76)) (q (w 0xfd42dd820f00de 0xbe439a406f800e 0x30244be846f018a 0x2894023873b0516) (w 0x1de399800700de 0x1da045c3890d89 0x277c19d407780e6 0xdbc1c08aa70766)))))) (q (q (q (q (q (w 0x9641c6822d144a 0x1dc27c85ed01de 0xfd42dd80bf00e6 0x2e41c04073800e) (w 0x1de2dd8abd144a 0xfe2049c28b08a1 0x285c080800f01da 0xfd42dd88e9154e)) (q (w 0x1f9c1d4836f05da 0x10a4373409b800e 0x31420d816706ae 0x13e403f85bf12ae) (w 0xfc437883f105da 0xdbc17684f90136 0x1f9c03b86390752 0x1ce00385bf00e6))) (q (q (w 0x1bca03bc08b1811 0x172c095408b8cc2 0xa2c3eb82b51372 0xecc3a680f907ea) (w 0x1cec00385bb0702 0x1c1c083b316ea 0x1c1fa808f0b76 0xbfc3ee800e8137)) (q (w 0x1edc16a892d0e6a 0x1c1fa828501de 0x2dd404d873b0e6e 0x1cc04783810766) (w 0x23e00383f50b76 0x23c003802100e5 0x2a6c58e8a7680e7 0x1cc047c3f50a3e)))) (q (q (q (w 0xfe417d409b800e 0x1f5c45282b505aa 0x1e3a051c72d000e 0x3e405187950126) (w 0x10bc18380ed08f6 0xfd42dd83810a3e 0x26c0038073137e 0x69c0ff82148147)) (q (w 0x5bc31485630a26 0x11cc3eb88c9056a 0x11e4017807b06de 0xe043ee851f0496) (w 0x1cc1fa889d0b76 0x1c051874d01f2 0x147c0af85dc805f 0x1cc2dd805904b2))) (q (q (w 0xbc2df8639000e 0x22740fd40598136 0xbc02c83f5050a 0x282a017c00700e6) (w 0xc0408d88131046 0x1cea02cc0df0fce 0x18e40374047808e 0x16402385e50b7e)) (q (w 0x11e00385bb0702 0x1f5c15a8a031065 0x23c00385bf0c72 0xfd421780f91536) (w 0x11c28f80ed0b76 0x20743884047800e 0x27ac39b813d0656 0x17b4217830701f2))))) (q (q (q (q (w 0x1c1fa85bb0702 0x11e399802f008e 0x1f5c15a86010e75 0x1c023874d01f2) (w 0x242c155873480b3 0xbc3ee800f01da 0x1c02383f5050a 0x24b439b402f80b2)) (q (w 0x1f74007848d0e6a 0xdbc44e87b705aa 0x38c20a84731532 0x1c1fa8047050a) (w 0xa140718b6d0e76 0x1c023802f07ea 0x1c2ed8060805f 0xdbc00383f50e76))) (q (q (w 0x11e01784bb0972 0x12e41b7848b0bd9 0x1cec003802f0976 0x3cc41b4047808e) (w 0x31437e87110582 0x16fc09e8c09027e 0x1c01784b90976 0x11c01784b50e66)) (q (w 0xfd40778a98808f 0x12e41b7804700b3 0xbe003802f0976 0xdaa023c1c90e75) (w 0xbc39e4061857a 0xb44584860880df 0x19dc4ab407384f2 0x185c37282e503d2)))) (q (q (q (w 0x2a5444582bd0076 0x132c4b38221155e 0x1074030403b883a 0xee037803b12aa) (w 0x18616181e90c2d 0x199c207801b0c7d 0x88413b8ba70dca 0xec396401b81fe)) (q (w 0x1b0427489488077 0x1a3c2cd823b0d6a 0x60405980a90d1a 0x175461785650232) (w 0x1cba03dcba10442 0xf3c124403b8076 0x268413b87ae811f 0x2f0a04dc7f1057a))) (q (q (w 0x2fea051c56d040a 0xafc30b82d30ada 0x117c22a84c11632 0x97c40740a98996) (w 0x2ce39c873d0c56 0xaf426589670151 0xf4c21040a98166 0x2b04054872e8167)) (q (w 0x2742ae87188153 0x2c40e2862b144a 0x2762db800d0fc6 0x13f2054c0a912f9) (w 0x2bd44be40b987ba 0x118439740bd88a6 0x2a439d80bd817a 0x30e154816a8153))))))) (q (q (q (q (q (q (w 0x2c431587c31449 0xacc39c40c98bb6 0x2b0457a877e81c7 0x2f44be872f08a6) (w 0x3ce202888081e3 0x32639a80c90e79 0x1a0439d845301e6 0x274340867481e7)) (q (w 0x100c22980f304da 0x32439d40f3941e 0x326340845301e6 0x9b404e86810e4d) (w 0x3c420184630192 0x1ce405e80a908a6 0x22043cf40a981c6 0x3263178b6a817b))) (q (q (w 0x3c615e8a0508f9 0x2a439940f38f2e 0x2b2c061895281ef 0x2c2ab87c3070a) (w 0x2da459a836f075e 0x18c42d285b709b6 0x114c07b8b4904be 0x93c064873c8017)) (q (w 0x3dc005873b08a6 0x8448283108017 0x18c45b485a514d2 0x30c34084348187) (w 0x12bc48287988187 0x2dc5348a750966 0x30c39d86810ef6 0x2f2061c733001a)))) (q (q (q (w 0x12cc25782d5120a 0x1e043d280b714d2 0x1ccc064800d0186 0x29dc06e8264816f) (w 0x2f612f83f5102e 0x2f421a8ab30f01 0x2dc12f8b490e76 0x25c205bc7330192)) (q (w 0x1e3c1e9876905b6 0x135c12f84310b8e 0x11b4144873b013a 0x16dc229871d01a2) (w 0x343408886813b 0x2f43648726817b 0x2f6229809d0192 0x137451d8a530951))) (q (q (w 0x1c84393871f04b6 0x1bc4236845908d2 0x97c2188b490e76 0x2dc04e80c9017a) (w 0x114c20e800d0016 0x2892005c7390152 0x2763f180b10aae 0xd32054c80b0f01)) (q (w 0x77a058c4af0966 0x2de16181e31742 0x315205ec0ed1215 0x30e11080c7019a) (w 0x44c08780d90495 0x21cc1fe83548193 0x3760c78a2081a3 0x2c2036c62b00d9))))) (q (q (q (q (w 0x1c42058c4b30b06 0x454089883701ca 0x92c12f80ed827a 0x1e4207bc73906d2) (w 0x1ce400680f701e6 0x40c5f4800e81e7 0xda412f824b0226 0x1e74607844a81ef)) (q (w 0x1cbc04a873a81ff 0xda4125843101fe 0x25607b825f161a 0x2543c788470e75) (w 0x10c400580f3161a 0x1e7a04ac73904be 0x10c414587df108e 0x16dc12f8a3d0e76))) (q (q (w 0x97c00580950592 0x3b43b440958e72 0x1dcc3af8771147a 0xda4125825f0b6e) (w 0x2bba076c4310ed6 0x3b458687710c86 0x2c218825f012a 0x1f400740958e72)) (q (w 0xacc340873c80fb 0x3ce39c809501db 0x3424a86f71335 0x2cfc18e40f78c56) (w 0x1f1c1968b9b001e 0x3dc3e18189144a 0x18ac1d7809d00da 0x2fc1b485b70bb6)))) (q (q (q (w 0x2bfc068406d801a 0x112c37e8711018a 0x88439d813f027a 0x1b439b873302f2) (w 0x1cea036c00d0b6e 0x83c15a83410d3e 0x3403684b50c5e 0x25439c800b01e6)) (q (w 0x27ec4bd83268017 0x16dc059406d893a 0x211204ec0ed012b 0xa8c4ab80c50736) (w 0x1cdc11a873b0516 0x16dc358809d0c56 0x1ce4005800d012a 0x5e445b879e813b))) (q (q (w 0x25415980bf8d02 0x34639c800b013a 0x304c42a87fd0e75 0xacc110873514ea) (w 0x2c04e80d1012a 0x138405c400b8e72 0x2e60a988fc813b 0x16742d0899f0721)) (q (w 0xcc3ce40d18b86 0x1b8c102829e81db 0x3de019879881e7 0xeb207fc3d30759) (w 0x41e318808d077e 0x41c39786310999 0x1cc439c873b00ca 0xb2439e41078016)))))) (q (q (q (q (q (w 0x466127825f0213 0x8e406380cd0aa9 0x46414482210c76 0x1cc406f8739020e) (w 0x3fa066c72d0016 0x2d2083c7390c62 0x18c424080d10a66 0x295c21189a2816b)) (q (w 0xe74110868110aa 0x340058107016a 0x1ce406f84c70e76 0x1e7a05ac0cd0512) (w 0x3dc02280d19566 0xce4006850704b6 0x1ce41e9829701be 0x1cc2083c0b5019a))) (q (q (w 0x1fbc3d241198016 0x343bd825f0592 0x141c559873c8237 0x1ce4083811b07a6) (w 0x41e05a80cd01be 0x37c0228a750e69 0x11608380b5019a 0x1e0208dc1cd0f49)) (q (w 0x46e08d8ab30d92 0x18bc35886c90ef1 0x3453a811b0b66 0x37c06680450e72) (w 0x1163888107016a 0x97c074824b0229 0x1ce40228a31016b 0x29f40e940cd8e76)))) (q (q (q (w 0x33434080e281bf 0x3a431587d4820f 0x47624787730237 0x123c06f811b017d) (w 0x38c0228107023a 0x22a083c739019a 0x15a45ac8647193a 0x2f9c07d8bc300ba)) (q (w 0x2164045c21301fa 0x48407181070237 0x3343988065008a 0x1e8a083c00b0e66) (w 0x484045800d10b2 0x22e00687a300ca 0x1dc4076814b1069 0x1ccc08387a30116))) (q (q (w 0x1cc4022800d019a 0xed2045c00b0e72 0x1f02045c08b0016 0x1d92066c73b01d2) (w 0xeb407f83bf011a 0x1f0c1d740ed8c62 0xd1c11185db06de 0x3b43408a570b66)) (q (w 0x1cdc31880cd16d2 0x194045873b0912 0x1ce4006800b0e62 0x132c577408b808a) (w 0x111c3b540cd8a8e 0x175c27a41078ee6 0x47618783cf0996 0x100c06684a1020e))))) (q (q (q (q (w 0x1cc439987390566 0x2d2066c08b0016 0x1cb462d845301c2 0x33439980450e72) (w 0x171c2d9873c816b 0x1ccc25080cd84be 0x2c05a873107a6 0xf4c06640e18e72)) (q (w 0x2d415980e11476 0x46a05ac08b0e72 0x1ce439882b30242 0x100c0058733016a) (w 0x1cd2066c72d008a 0x22c53a80e18066 0x238a05ac0cd016a 0x11439c80cd84be))) (q (q (w 0x1d8c0b5411b816a 0x24145b485c109fa 0x10542d5854311b6 0x18bc1d7411f8906) (w 0x168408f8799017e 0x1d2c47184150e86 0x29d424185e501d2 0x1ce4045811b001a)) (q (w 0x34205fc045016a 0x3dc08d80df0446 0x2fc19c828b04b6 0x120c39c808b001a) (w 0x1a4a05ac045016a 0x119414d86a300a6 0xc3c08e8c5b184e 0x22c3968065079e)))) (q (q (q (w 0x38c00587310e66 0x54c2b98164817f 0xb6435e86bb0442 0x1f94276808105be) (w 0x22c26e8547079e 0x1ccc07180bf0e5a 0x1cba05fc00b0e62 0x211c39a40d1816a)) (q (w 0x179407f8635088e 0x34439c808b08c2 0x4ea06fc0bf0e66 0x112c06580d30516) (w 0x118415980df14ea 0x2fc19c873301a2 0x238205fc08b0e72 0x343bd825f1566))) (q (q (w 0x22c05f80b50e72 0x1ce4127808a81a3 0x97c15680c881a7 0x344159830f07d6) (w 0x11639c80450232 0x34c022825b020d 0x22c14580bf0e72 0x97c03f8c06808b)) (q (w 0x1160458739008a 0x35407d896f0aa9 0x1cb414583eb10b2 0x2c39880e30e5e) (w 0x32604580b5008a 0x3463bc82350f01 0x30240a480cb0aa9 0x344110863b046e)))))))) (q (q (q (q (q (q (q (w 0x29d40648731039a 0x1ce4005828b008a 0x2e05f80b50116 0x11612989ed0c19) (w 0x2da045c07f0229 0x28ea05ac22103d2 0x2a1c3d1406d80da 0x2fe22b87aa816f)) (q (w 0x2032064c3090535 0xf2425440cb81e6 0x2d40308c610ba6 0x45a030c9a51592) (w 0x255c09180ab0882 0x9ec11389670d0e 0x9dc03082690302 0x88442782bd014a))) (q (q (w 0x1ddc01d877480c3 0xbc3c340a58016 0x12bc1b740ab8f4a 0x34e037873081a3) (w 0x3563c1802f0f2d 0x2b7206fc2bd0dc9 0xe1a071c2870372 0x3024435827701be)) (q (w 0xa2c15e8ab104ba 0x164435f841e81bf 0x7e40a783a50b1e 0x2cac43580fb167a) (w 0xa5418782211236 0x119465b834281e7 0x1f2c0fc40f7878e 0x3ce187822101e6)))) (q (q (q (w 0x222a07dc33110f5 0x27d207fc2bd065e 0xbc3c24107966a 0x12644e141178f3e) (w 0xaf4445891702de 0x46e0038a568233 0x8f430b858f0741 0x1d9a08ec2bd1542)) (q (w 0x843c040a18142 0x8601787730f2e 0x26a400780690081 0x27c22288888083) (w 0x1a64a587b112f2 0x47e3b3802f0ee5 0x48e393802f0e35 0x19ca092c0070f01))) (q (q (w 0x1a84020412b88ca 0xf9c19281188083 0x4be071811c8233 0x1240ab83fd0989) (w 0x158c61740498b7a 0x9dc0b780830a3a 0x20e15e80e31116 0x4c641d83d706b9)) (q (w 0xca40c388bb00a9 0x121c37380d9001e 0x222c558816f01f2 0x15603f800b0b7e) (w 0x9dc11080c31571 0x1bc00540c3857a 0x1fc1f38106826b 0x1560988054820f))))) (q (q (q (q (w 0x1d9c38d807f07ce 0xd4c3c5808d0186 0x4c63c287330c16 0x18b42ed804d0e0d) (w 0x1c3c280930f16 0x1ccc00581310f1a 0x2eac083404d8f0e 0x41c030872c820f)) (q (w 0x13409a804d0e6e 0x18408c87688263 0x4c406a8791009a 0x1fc02a404d8016) (w 0x1d9a02ac60b0672 0x30c38d805500c2 0x156026878707ba 0x15840db800502c5))) (q (q (w 0x21ac0a18019013a 0xa2c4ab80c511f6 0x1611084e30bca 0x2c4428884a7134d) (w 0x1e3400380050f16 0x134005878700aa 0x2c017808280ab 0x13427085bd07ba)) (q (w 0x15409a873700aa 0xcd439d404d8e66 0x156026800b007a 0x18619a81331481) (w 0x154305804d083a 0x1cd44ac872c80ab 0x1fb203fc6fd0e76 0x1cea041c0c501d2)))) (q (q (q (w 0x49401e87350126 0x134005806500aa 0xf439d8733000a 0x1e02002c04d0016) (w 0x194002800700c2 0x1cdc026841d0016 0xa40fa8070800b 0x1436281f51812)) (q (w 0x141401e873b0053 0x2c069800b0806 0x8dc1c3823880ab 0x24e1fa895e80c3) (w 0x79430b8499172e 0x9dc030827b01fe 0x3e409e80e3109e 0x100c28280050fae))) (q (q (w 0x15415e860b0442 0x88407e806080ab 0x8dc00c867e80c3 0x3ea062c2210472) (w 0x12844c08013032e 0x2032009c2bd000a 0x130403d845f016a 0x4c052801b079e)) (q (w 0x2ac4427827712f2 0xa0452b82bd01c6 0x142638221000e 0x4e00580550a0a) (w 0x5d407f81e511fd 0x21c43ba86e50036 0x295c15e80e3109e 0x1414002801307ce)))))) (q (q (q (q (q (w 0x2c1108055000e 0x1ee005806f0027 0x15400981190075 0x1ec0058505000a) (w 0x1aec09580968027 0xc5c24f849b0d36 0xa2c03b80c5056e 0x884511807103b6)) (q (w 0xa6201802903ea 0xa405b82f30ee1 0xa6005803d0026 0x11bc32e81290cc5) (w 0x884511840301e6 0x1b1460480190516 0xf439d80050e5a 0x1639880290016))) (q (q (w 0xcc00cc4510e69 0xf439d80050516 0x182002c7310016 0x194558825d0516) (w 0x4c0028043149a 0x10c52640298016 0x1560058013000a 0x4c01482b9016d)) (q (w 0x1caa014c0550016 0x17342f8846908b2 0x1e3415e828b1646 0x1dd400580130086) (w 0x186202ac029000a 0x2fec48089fb1936 0x255c0ba8a3508be 0x25e437280030036)))) (q (q (q (w 0x8840be80e30eea 0x1e3415e82770f0e 0x4c00280430052 0x1bb40d640038016) (w 0x16442e989cf0d2a 0x2954617811d0b1e 0x15400185650f8a 0x1e1c110817d01c6)) (q (w 0x10c3c682bd04ee 0x1dd400586c90026 0x1bc001c0050052 0x4f409140058016) (w 0x107406f80048053 0x2b0438840438006 0x107400280c30e76 0x132002c0430006))) (q (q (w 0x2ff44ab404381e2 0x15bc39786e50036 0xec19c817d025e 0xc15e841d0442) (w 0x4c00287370016 0x2c001841d01a6 0x34c001841d0086 0xe001841d0016)) (q (w 0x34a002c0e916dd 0x63c08780f91562 0x2c20e80030b7e 0xc2df80dc8027) (w 0x1bf201dc00f0016 0x52c396873500be 0x15c03382130336 0x40c2df818f0226))))) (q (q (q (q (w 0x2c001800f0076 0x4e00980d901ca 0x4c20e80c30e21 0x4e005841d01a6) (w 0xedc1ff844f0609 0x12c450c84491286 0xc942de80090206 0x1cc401e873a8013)) (q (w 0x10e009800b0077 0x34c005404d9646 0x317c1bd834a80ab 0x64c2128aef06ee) (w 0x2bc09580450322 0x1ad424f88591192 0x3141c381490d36 0x4f415d82b7062e))) (q (q (w 0x1a7c1458c0915e2 0xc11084ab12de 0x10c201804d00aa 0x2c06f80d2808b) (w 0x1d2c36a871e809b 0x296408a800f004a 0x50c1d580a7018e 0xaac15d82b710d6)) (q (w 0x1a7c1458c090106 0x13439985e50006 0x10c00185bf031e 0x1cb2012c0450016) (w 0x117c065404381c2 0x25e4260801b04f6 0x38c15e86551342 0x1e343ba87330006)))) (q (q (q (w 0x4c0058025000e 0x15341af8a7a8037 0x1a6c444806d0d82 0x118406b84bd0d32) (w 0x1fc400d896f0b9a 0x1c00187750f1a 0x2c00980250e66 0x26c64188088037)) (q (w 0x259c5ad83ab0426 0x1943c087f10942 0x1c00187330036 0x32a00dc00b004a) (w 0x174c40c83cd078a 0x1b0401681410b96 0x1bb44048a0f0cfa 0x198424486950cf2))) (q (q (w 0x268452f827b17f6 0xaf40618a4102ee 0x37c07186811116 0x295c3f884c70eea) (w 0x4c01280070036 0x94544800b0006 0x2e27180428007 0x125a009c4991381)) (q (w 0x1c8400dc2bd02f2 0xa439d8ac1027a 0x9639d8ac1083a 0x96411682f500f9) (w 0xfd401980ef02c2 0x3a014c003091a 0x16f451b832b1062 0x1e5c1738790805b))))))) (q (q (q (q (q (q (w 0xb401485b5004a 0x123439d85ed163a 0x96001802f07ea 0x16c41ea85b7007d) (w 0x2b04108403f8006 0xc01f85b50f26 0x210a012c73b004a 0x131c30586370c9a)) (q (w 0xa9c546403f8006 0x1e342ed88430006 0xf3c6198545007e 0x100c01e80a10b7e) (w 0xee012803a807f 0x842022c0030985 0xc12c81610526 0x1e4c24084be809b))) (q (q (w 0x9643ae8045009a 0x11600180ef02c2 0x182c26386371701 0x216c39b404d8006) (w 0x116022804d001a 0x1ce41ea8b0d0e79 0x1160018731008a 0x11439988030e71)) (q (w 0x9401d800301de 0x3e423e40258e76 0xee2b282bd0d8e 0xdbc007844315d5) (w 0x17b424682f506b6 0x58407782590052 0xa600180590006 0x239c01240458e62)))) (q (q (q (w 0x442022c045009b 0x3c03581a5009e 0x8ac15882ff0396 0x90c471835b09be) (w 0x3bc12c82470eba 0xc0b080250bca 0x1160228733009f 0x1f7c24e827f013d)) (q (w 0xaf43d8894b1112 0xc01283f511f2 0x10644a640558e62 0x1f7c24c89c10f22) (w 0xc15e85e50f62 0x2ec016890480c3 0x13e41fa8a37001e 0x114c0308003091a))) (q (q (w 0xb600180250bda 0x1d64011848313b5 0x1e0c3a488fb06de 0x182c01285e5005a) (w 0xc02a80ef008a 0x9fc272858c805b 0x15b41098add072a 0x1ec44a58499094a)) (q (w 0xe6430585e50c66 0x3bc47d874906de 0xaf4012804d0e66 0xb6022802d0006) (w 0xf7404e81d509fd 0xc0b080250bca 0xd2402d81f6808b 0x14c5f581dd01ee))))) (q (q (q (q (w 0x2fc39b83cf061e 0x1cc420184e30016 0xa4027873304f2 0x14bc1238025008a) (w 0xc12c80ef02c2 0x56401a8c288053 0x20d40568be7002a 0x56001821302f2)) (q (w 0x17c42fa82bb0d11 0xc5c05c4035983e 0x25ac35e86bb00ba 0x114c4b14045968a) (w 0x7dc24f83e30612 0x30cc2a6804518d2 0x84c1e780bf041a 0x2c077840309c6))) (q (q (w 0x94016802901a6 0xa4401a404d8006 0x2374269871108a6 0x68201ac6fd07c2) (w 0x234427980f902e2 0x13e1098c3d183e 0x1cf425b805f0069 0x3bc47d836f0732)) (q (w 0x1ccc00580250e92 0xc0168029009a 0x163c1bc400b8e72 0x240c5f5899109ea) (w 0x322016c3cf061e 0xc5c55a854d0d52 0xadc1068aed1866 0x94c0b88208806b)))) (q (q (q (w 0x1394619404d84ae 0xc31a839e80a7 0x3c5128aaa80ab 0x154001836900b2) (w 0x16dc05e80250bca 0x3a02ac00b0066 0x86c0588aab06d2 0x1cc405e803300aa)) (q (w 0x2acc01240338016 0x96005800d0e6e 0x224a02ac30f13d5 0x3bc1ea811100ae) (w 0x15407c8003061e 0x2c01984e30086 0xf5408440298052 0xa439980030016))) (q (q (w 0x2c0068737004a 0x9600182588017 0xa600780750319 0x6d2019c0030ec1) (w 0x14540c185270346 0xc03581ab0352 0x6a40c285268087 0x3c01480750992)) (q (w 0xa6001835b0086 0x15943e289691745 0xdd4021c3cf0982 0x146415e897906fa) (w 0xf742fb800b09c6 0x1cec14980330052 0x18dc398802502c2 0x1c9a02ac003098e)))))) (q (q (q (q (q (w 0x273a02cc0ab0122 0x17d462d84e50b1e 0x2ac04489b50be2 0x1d643c080a9023e) (w 0x14bc12381d904f2 0x179400580e706e6 0x2a8c4a6405b8006 0x17e2f285cd0fbe)) (q (w 0x2a1402f80590f01 0x1e8202cc00b00b6 0x67402c87a71566 0x58400580550bca) (w 0xc39880250066 0x166003873880ab 0x1ec202ac0550016 0x1cda009c2bd0026))) (q (q (w 0x1c23f801b8036 0x16e02a80d30016 0x22244a589b5013d 0x16c398405f88c2) (w 0x6f413f806880b7 0x1cec15e85cd0eb2 0x2642008bd480c3 0x29c44d78ab502e2)) (q (w 0x30cc10684ad002a 0x75c387802b074e 0x84c5e189b5079e 0x1843c080a9023e) (w 0x1c271873b027a 0x1cba00ac0030016 0x5bc48840618016 0x13842de82d716f6)))) (q (q (q (w 0x6ec39b86e30d3a 0x84c60f84c11866 0x1cb41e780a30086 0xc15e897909c6) (w 0xac63184328087 0x1a74229823104c6 0x30cc0dd80730dc6 0x84c2f283cf0146)) (q (w 0x48402140678006 0x16c00a80610bca 0x1304033404380aa 0xdf409e8067983e) (w 0x18dc27180610086 0xaf44bc8015098e 0x2c003805500b6 0x25e4033404381a6))) (q (q (w 0xa043ba82bd027a 0x16c00a80430236 0x1c31b805509c6 0x5639c84c70016) (w 0xaf45fa887113b9 0x19414985188087 0x58420e800b1482 0x2934473800304b2)) (q (w 0x1a7202ac00b000e 0x2b744b383cf0376 0x5c4294813d0502 0x84c4ee88c30086) (w 0x239c15e8a41087e 0xc250841d0016 0x1c00a8055149a 0x91a00ac7390016))))) (q (q (q (q (w 0x9e001800b004e 0x131c4be81b30545 0x5454e80438006 0xc122401580c2) (w 0x16e001824680ab 0x3aa033c00301e9 0xc0aa40698006 0x1b600182a680d7)) (q (w 0x145a037c003097d 0xc27c40718006 0x1d6001855a80e7 0x179a03bc0030abd) (w 0xc2f6407b8006 0x20e00185ee80fb 0x5ca044c0030c4d 0xc36840918006))) (q (q (w 0x2660018292812f 0x19aa04dc0030dd1 0xc08240a38006 0x29e0018740814b) (w 0x1d72054c0030ea5 0xc0f340ab8006 0x2be00185b4815b 0xe7a058c0030e91)) (q (w 0xc1f940b58006 0x2e600183d4816f 0x3ba05dc00301cd 0xc23a40bd8006) (w 0x31600181608187 0x21a063c00301b5 0xc19b40878006 0x32e00182408193)))) (q (q (q (w 0x7206ac0030945 0xc264401d8006 0x366001880681af 0x14206dc0030339) (w 0x4b456e40038006 0x37605c8b4880a3 0x9a05bc5b3016d 0x2741ee80290bf6)) (q (w 0x147a013c0c5004a 0x2ec45e8a1b01a2 0x9406d402987b6 0x10e430a409d8016) (w 0x5439940d18ba6 0x1bbc2cc833281b7 0xa3413e802b0812 0x1ee2015c051024e))) (q (q (w 0x1dea06fc3e911aa 0x9a071c00b0076 0xec39b40278092 0x1cec305802701cb) (w 0x2ec02d402781b6 0x1f443ac872104f2 0x173406280e31566 0x272062c027004a)) (q (w 0x9c2f280c50092 0x6c013c0db0c16 0x126024872c8037 0xa04ec0db0c16) (w 0x40c557800f043e 0x122408680f90202 0x10ec01440c58176 0x307c13c802b0e22))))))))) (q (q (q (q (q (q (q (w 0x2c39786690dfa 0x84c15e80db0036 0xa600d809d004e 0xaf40b888cd04cd) (w 0x3401487388057 0x209428f40298036 0x27600880cf05ba 0x253429d86dd06dd)) (q (w 0x126431980490eda 0x17463483448093 0x8a402483230002 0x27c21b843d0b36) (w 0xe5435b86c11866 0x307c61e827f0fc2 0x1ec43ec856d0932 0x138c2df894b0c66))) (q (q (w 0x179406d841d0c16 0x9c5518213057a 0x1ce2013c0290b9a 0x6e013801b001a) (w 0x6e00d8a9d00c1 0x17411481bf0645 0x664427819516f6 0xa6092877c804f)) (q (w 0x19439c801b01a5 0x2e00d800b0052 0x1ccc05b801b0e79 0x1cda005c00b002a) (w 0x40423340138026 0x9405e810f0206 0x4e0098046802b 0xfd42de8bbb0125)))) (q (q (q (w 0x182c009801b80fa 0x1ec3964013802a 0x4c0818101001e 0x12641d887368027) (w 0x229462d808f060e 0x5422982d50026 0x1cc4397807d00e6 0x1f3424c83b08027)) (q (w 0x6c58e80f90656 0xec3af87910e76 0x1e3c305807d08a6 0x4c3bb87830016) (w 0x56036897c8027 0x32c0a18453038d 0x2ec036809900ea 0x1ee43088aa08037))) (q (q (w 0x3440948c210b22 0x392023c2bd08d6 0x1c42004c60b0012 0x1cb409e82db0036) (w 0x35c063800f0012 0x1cd402f873b002a 0x2c01282bd12f2 0x10404287568013)) (q (w 0x1fe4350800f010e 0x5605d8417108a 0x9c401381930fe9 0x2dc422980150e5a) (w 0x25f439b80bb0106 0x9e409f87350dfa 0x2c15e8213183e 0xac173805f0e76))))) (q (q (q (q (w 0x25e430586370012 0x1cc43998013057a 0xb842a488828013 0x3c03481148027) (w 0x240218730801f 0xcc1fd40098e66 0x5600680a70172 0x1ba00dc8e70011)) (q (w 0x26c2d080970bfa 0x22013c4d107a6 0x194397873b02f6 0x5b200dc01b0012) (w 0xae2d081cf0fd6 0x2c006843f0f31 0x2f412f80268067 0x1064bb8374804f))) (q (q (w 0xdf2019c4a10065 0x80c00580a5004e 0x29400683750012 0x9e00d873b0016) (w 0x1cec05280410065 0x9c00d800d0012 0xf4c06a40278016 0x25a019c25f0b92)) (q (w 0x35405a80c30056 0x2c01980b9017a 0x9c2f286350036 0x116c21a40278c16) (w 0x107400d85bf153a 0x2639980270012 0xfd405e80b11419 0x9e00587348037)))) (q (q (q (w 0x263a015c02511c5 0x44278851f0b1e 0x2f2404481fc8023 0xce01280bb01b2) (w 0x1cea020c0bd0229 0x7440b640438f9e 0x132001c00300aa 0xc09b40498d76)) (q (w 0x1dc2d7800b00ce 0x136005808c8007 0x18f202ac0bd0115 0x2d9400f8b9f1072) (w 0x1b405d80c50152 0x24398843b0e22 0x103200fc00b057a 0x23f416a80f901be))) (q (q (w 0x144093828d03d6 0x84c60f8011166a 0xaf400481071756 0x12a43dc40118b7a) (w 0x4c4f784070ad6 0xb6c023809d0192 0x1cdc00f80110e5a 0x2bc15e872f0076)) (q (w 0x2426387350e62 0x22008c00b0e76 0x12143d8401389b2 0x7e3c285471112) (w 0xcc06b851f1299 0x30ca019c279004a 0x12640198395089a 0x179455980130f62)))))) (q (q (q (q (q (w 0x18cc0058009057a 0xaf400f860b0bca 0x442f286330012 0x26c2008c00b0c16) (w 0x7e1738013929a 0x3406e82330e75 0x4600480110e62 0x1aa019c2e70869)) (q (w 0x4201dc6450cf6 0x406040438086 0x2754276803b0b2e 0xa3c2b68bb306f2) (w 0x305c4a587b104fe 0x173400885471112 0x9c15e80431566 0x9fc1ca80528003))) (q (q (w 0x15b424c84a5183e 0x84c4a587b10fb2 0x4400482bd0002 0x16fc02185e50c66) (w 0x24dc39c40018c16 0xee0048001004a 0x33400940438542 0x4e004873b001a)) (q (w 0x4a023c0010e71 0xec01380470086 0xb540a189128027 0x19c002841b0156) (w 0x1cec00f80090906 0x11c00680b9126e 0x1601380130012 0x19439d80ed0ef9)))) (q (q (q (w 0x4008841d0012 0x445598a648013 0x14023800d0012 0x2403280328013) (w 0x60008011000a 0x9402a400581a6 0x46000873c8013 0x260088009000d)) (q (w 0x3e424f8309084d 0x27fc232810b057e 0x2fc04889fd00f2 0x1cd42a3807f079e) (w 0x1cec00580250e5a 0x1401e80bd0012 0x1c42004c011000e 0x1c00487330056))) (q (q (w 0xa4400c40098022 0x2c003803d0e76 0x1ce400880050012 0x2541b4804a800f) (w 0x26003825f0e62 0x97c39780bd0221 0x97c0204013800e 0x1940044019800e)) (q (w 0x6439740098026 0xda4081800e8027 0x442d980b304be 0x4c54e8009000e) (w 0x2400e85c68013 0x1c12f80110b66 0x9e40a1805a800f 0x262a384eb1396))))) (q (q (q (q (w 0xa007c0670fb5 0xa2001c0070016 0x170a009c001016e 0x342d9862f07f6) (w 0x12200cc0070016 0x1cfc27783cb156a 0x1b64147827f01f2 0x1144007854713fe)) (q (w 0x1c10987110e6a 0xc409f813d0016 0x1c399803d0e76 0xdc00b8062801f) (w 0x195c3758b890332 0x13bc1e5850d0d76 0x190c4ff86d90e7e 0x84c018800f0ed6))) (q (q (w 0x1ccc002803d0e76 0x160058001000e 0x1cdc00580090e69 0x2d405c862b0e76) (w 0x2f439c800d0b66 0x163978011000a 0xd74183893d01c1 0x84c0bc8be700ae)) (q (w 0x2cd42df85050822 0x2600580070162 0x253c4e982d50e95 0x2f439d84eb0c86) (w 0x131c010876b0142 0x24000800b000a 0x2c1904009800a 0x5c42298038801f)))) (q (q (q (w 0x9fc55a89af09a6 0x11442a386d9051e 0xdbc1cc84b7004e 0x1c05880ad166a) (w 0x14007873b0002 0x2639680110012 0x2400880b70e71 0x4c3c04009800a)) (q (w 0x1600080050012 0x400581170f35 0x1c017803e8013 0x3c0e48788801f) (w 0x1ccc008817b0e76 0x3e39d80050672 0x341fd87b30021 0x1419c873b001e))) (q (q (w 0x22007c0070016 0x1ccc1e7821313fe 0xf8c0fb4013800e 0x11460f8c690bd6) (w 0x1634016854d006a 0x84c040820d13fe 0x4c0038005079e 0x3e0028733001e)) (q (w 0x44009c5b300e1 0xce4007800d07f6 0x3e0058007000a 0x341fd80130f01) (w 0x1419c800f0052 0x36000800b000e 0x3e39d80af0099 0x6c16a89d30f49))))))) (q (q (q (w 0xa4051878d0f6e 0xa009c0010012 0x13ac13c80230906 0x4c39c802f017a) (w 0x3c19c80090a8e 0x4002800d0052 0x13c0b8833e8007 0x13ac1478ab5135e)) (q (w 0x27f449c84c7017a 0x151c277858d0db2 0x400389930426 0x140018027001e) (w 0x60008029001a 0x1419c80190021 0x100c000c001001a 0xc02c80108007))) (q (w 0x2a740058007002a 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h16 h27 h28 h32 h44 h52 h58 h59 h64 h76 h79 h91 h108 h120 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751832 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1187 32),(R Z2112 u97 97),(R Z3205 u122 122)⟩,⟨Z247,Z1506,Z2367,Z3493⟩,⟨(R u76 Z542 76),(R Z1760 u97 97),(R Z2592 u122 122),Z3907⟩,⟨(R Z959 u17 17),(R u37 Z1914 37),(R u56 Z2862 56),Z4123⟩⟩,⟨⟨(R u65 Z63 65),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3259⟩,⟨(R Z403 u80 80),Z1536,Z2388,Z3613⟩,⟨Z671,Z1797,Z2644,Z3954⟩,⟨Z1031,(R u37 Z1969 37),(R u121 Z2937 121),Z4151⟩⟩,⟨⟨(R u65 Z115 65),(R Z1337 u122 122),(R u37 Z2291 37),Z3321⟩,⟨(R u65 Z449 65),(R u27 Z1566 27),(R Z2432 u79 79),Z3668⟩,⟨(R u16 (R (R Z799 u12 12) u15 15) 16),Z1831,(R Z2698 u120 120),Z4022⟩,⟨(R u21 Z1082 21),(R u56 Z2017 56),Z3096,(R u21 Z1082 21)⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z1442 u91 91) u96 96),Z2341,Z3417⟩,⟨Z492,Z1729,(R u121 Z2516 121),Z3811⟩,⟨Z924,(R u37 Z1873 37),(R (R Z2803 u117 117) u120 120),Z4048⟩,⟨(R u21 Z1140 21),Z2052,(R u121 Z3143 121),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1193 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3210 u122 122)⟩,⟨Z288,(R u32 Z1512 32),Z2371,Z3501⟩,⟨(R u76 Z599 76),Z1770,Z2613,Z3911⟩,⟨Z981,(R u101 Z1934 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4130⟩⟩,⟨⟨(R u65 Z68 65),(R u57 (R u27 Z1251 27) 57),Z2214,Z3263⟩,⟨(R u1 Z408 1),Z1546,(R Z2404 u15 15),Z3639⟩,⟨(R u16 Z684 16),Z1801,Z2676,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1039,(R u37 Z1973 37),(R u121 Z2941 121),Z4167⟩⟩,⟨⟨(R u65 Z125 65),(R u27 Z1352 27),(R u101 Z2313 101),Z3326⟩,⟨Z466,(R (R (R Z1604 u79 79) u91 91) u96 96),Z2437,Z3745⟩,⟨Z897,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2765 56),Z4026⟩,⟨(R u85 Z1103 85),(R u56 Z2023 56),(R (R Z3104 u108 108) u122 122),(R u85 Z1103 85)⟩⟩,⟨⟨Z174,(R u21 Z1461 21),Z2346,Z3427⟩,⟨(R u76 Z498 76),(R Z1735 u33 33),Z2551,Z3823⟩,⟨Z929,(R u101 Z1889 101),(R u56 Z2813 56),Z4105⟩,⟨(R u21 Z1144 21),Z2064,Z3168,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1199 32),Z2161,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z333,(R u32 Z1516 32),Z2375,Z3517⟩,⟨(R (R u76 Z615 76) u108 108),Z1774,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3940 u15 15) u79 79)⟩,⟨Z990,(R u101 Z1938 101),(R u57 Z2924 57),Z4134⟩⟩,⟨⟨Z87,Z1288,(R Z2220 u108 108),Z3302⟩,⟨(R u1 Z420 1),(R Z1550 u96 96),Z2411,Z3645⟩,⟨(R Z719 u80 80),Z1811,Z2683,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2325,Z3352⟩,⟨Z478,(R u32 (R u16 Z1620 16) 32),(R Z2482 u108 108),Z3754⟩,⟨Z901,Z1850,Z2770,Z4033⟩,⟨(R u85 Z1108 85),(R u56 Z2030 56),(R u57 Z3112 57),(R u85 Z1108 85)⟩⟩,⟨⟨Z179,(R u85 Z1481 85),Z2354,Z3449⟩,⟨Z502,Z1751,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3866⟩,⟨(R u27 Z941 27),Z1905,Z2824,Z4112⟩,⟨(R u85 Z1158 85),(R u57 Z2076 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1214,(R Z2168 u122 122),(R (R Z3237 u59 59) u191 191)⟩,⟨Z391,Z1520,Z2382,Z3524⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1787 u33 33),Z2639,Z3950⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1958,(R u57 Z2928 57),Z4141⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u65 Z437 65),(R u32 Z1557 32),Z2420,Z3661⟩,⟨(R u32 (R u16 Z791 16) 32),Z1818,Z2693,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),(R u121 Z3036 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z151,(R u76 Z1434 76),Z2335,Z3375⟩,⟨(R u76 Z486 76),Z1724,(R (R Z2486 u80 80) u108 108),Z3765⟩,⟨(R Z908 u17 17),Z1867,Z2797,Z4041⟩,⟨Z1129,Z2044,(R Z3129 u53 53),Z1129⟩⟩,⟨⟨(R u76 Z184 76),Z1500,Z2361,Z3473⟩,⟨Z512,Z1755,Z2586,Z3872⟩,⟨(R u27 Z945 27),(R u37 Z1910 37),Z2851,Z4116⟩,⟨(R u85 Z1169 85),(R u121 Z2100 121),Z3198,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1188,Z2117,(R Z3206 u122 122)⟩,⟨(R Z269 u5 5),Z1507,Z2368,Z3495⟩,⟨(R u76 Z547 76),(R Z1761 u97 97),(R Z2593 u122 122),Z3908⟩,⟨Z968,(R Z1931 u166 166),(R u56 Z2863 56),Z4124⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3260⟩,⟨(R Z404 u80 80),Z1543,Z2390,Z3632⟩,⟨(R u16 Z672 16),Z1798,Z2645,Z3958⟩,⟨Z1033,(R u37 Z1970 37),(R u121 Z2938 121),Z4152⟩⟩,⟨⟨(R u65 Z116 65),(R Z1338 u122 122),(R u101 Z2304 101),Z3322⟩,⟨(R u65 Z450 65),(R u27 Z1571 27),(R Z2433 u79 79),Z3670⟩,⟨Z883,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2699 u120 120),Z4023⟩,⟨(R u21 Z1083 21),(R u56 Z2019 56),(R (R Z3099 u108 108) u122 122),(R u21 Z1083 21)⟩⟩,⟨⟨(R Z163 u12 12),(R u21 Z1449 21),Z2342,Z3418⟩,⟨Z495,Z1730,Z2541,Z3816⟩,⟨Z925,(R u37 Z1875 37),Z2806,Z4049⟩,⟨(R u21 Z1141 21),(R Z2058 u120 120),(R u121 Z3144 121),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1194,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211⟩,⟨Z291,(R u32 Z1513 32),Z2372,Z3503⟩,⟨(R (R u76 Z612 76) u80 80),Z1771,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3915⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1935 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4131⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1268 121),(R Z2217 u108 108),Z3291⟩,⟨(R u1 Z411 1),(R Z1547 u96 96),(R Z2406 u15 15),Z3641⟩,⟨(R u16 Z685 16),Z1808,Z2677,(R (R Z3964 u15 15) u79 79)⟩,⟨Z1041,(R u101 Z1985 101),(R u121 Z2942 121),Z1041⟩⟩,⟨⟨(R u65 Z126 65),(R u27 Z1353 27),(R u101 Z2316 101),Z3327⟩,⟨Z469,(R u32 Z1608 32),(R u16 Z2439 16),Z3746⟩,⟨Z898,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2766 56),Z4027⟩,⟨(R u85 Z1104 85),(R u56 Z2025 56),Z3105,(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1462 21),Z2347,Z3428⟩,⟨(R u76 Z499 76),(R Z1737 u33 33),Z2560,Z3824⟩,⟨(R Z930 u81 81),(R u101 Z1891 101),(R u56 Z2814 56),Z4106⟩,⟨(R Z1154 u151 151),(R u57 Z2067 57),Z3178,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 (R u32 Z1200 32) 56),(R (R Z2164 u108 108) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z352 u69 69) u79 79),Z1517,Z2376,Z3519⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1782,Z2626,Z3943⟩,⟨Z992,(R u101 Z1939 101),(R u57 Z2925 57),Z4138⟩⟩,⟨⟨Z88,Z1293,(R Z2221 u108 108),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u1 Z421 1),(R Z1552 u96 96),Z2413,Z3647⟩,⟨(R Z720 u80 80),(R Z1813 u97 97),Z2687,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R u121 Z3026 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2329,Z3353⟩,⟨Z479,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2483 u80 80) u108 108),Z3755⟩,⟨Z903,Z1860,Z2771,Z4038⟩,⟨(R u85 Z1109 85),(R u56 Z2031 56),(R u57 Z3117 57),(R u85 Z1109 85)⟩⟩,⟨⟨Z180,(R u85 Z1487 85),Z2356,Z3469⟩,⟨Z503,Z1752,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3868⟩,⟨Z942,(R u37 Z1906 37),(R Z2832 u53 53),Z4113⟩,⟨(R u85 Z1166 85),(R u57 Z2080 57),(R (R Z3183 u58 58) u190 190),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1220,(R (R Z2169 u108 108) u122 122),Z3239⟩,⟨(R Z400 u80 80),Z1525,Z2383,Z3525⟩,⟨Z651,(R Z1788 u33 33),Z2641,Z3951⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4145⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3317⟩,⟨(R u65 Z440 65),(R u32 (R u27 Z1558 27) 32),Z2425,Z3663⟩,⟨(R u16 Z792 16),Z1819,(R Z2694 u120 120),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u21 Z1078 21),Z2009,(R u121 Z3037 121),(R u21 Z1078 21)⟩⟩,⟨⟨Z154,Z1435,Z2336,Z3412⟩,⟨(R u76 Z488 76),Z1726,(R (R Z2487 u80 80) u108 108),Z3769⟩,⟨Z920,(R Z1868 u108 108),Z2798,Z4042⟩,⟨(R u21 Z1130 21),Z2046,(R u121 Z3132 121),(R u21 Z1130 21)⟩⟩,⟨⟨(R u76 Z185 76),(R u32 Z1501 32),Z2362,Z3488⟩,⟨(R u27 Z528 27),Z1756,(R Z2588 u122 122),Z3896⟩,⟨Z946,(R u37 Z1911 37),(R (R Z2853 u117 117) u120 120),Z4117⟩,⟨(R u85 Z1170 85),(R u121 Z2102 121),Z3199,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z1189 56),Z2135,(R Z3207 u122 122)⟩,⟨Z284,Z1510,Z2369,Z3496⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1763 u97 97),Z2594,Z3909⟩,⟨Z969,(R u101 Z1932 101),(R u56 Z2875 56),Z4125⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3261⟩,⟨(R Z405 u80 80),Z1544,Z2394,Z3635⟩,⟨Z681,Z1799,Z2646,Z3959⟩,⟨Z1036,(R u37 Z1971 37),(R u121 Z2939 121),Z4153⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),(R u101 Z2310 101),Z3323⟩,⟨Z459,(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z2434 u79 79),Z3690⟩,⟨Z894,(R (R Z1841 u52 52) u164 164),Z2753,Z4024⟩,⟨(R u21 Z1085 21),(R u56 Z2021 56),(R (R Z3101 u108 108) u122 122),(R u21 Z1085 21)⟩⟩,⟨⟨(R Z165 u12 12),(R u21 Z1452 21),Z2343,Z3420⟩,⟨(R u76 Z496 76),Z1732,Z2547,Z3817⟩,⟨Z927,(R u37 Z1879 37),(R u56 Z2811 56),Z4103⟩,⟨(R u21 Z1142 21),(R Z2060 u120 120),Z3158,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z1195 56),(R (R Z2142 u58 58) u170 170),Z3227⟩,⟨(R Z296 u69 69),(R u32 Z1514 32),Z2373,Z3505⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1772,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3916⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1936 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4132⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1271 121),(R Z2218 u108 108),Z3293⟩,⟨(R u1 Z414 1),(R Z1548 u96 96),(R Z2408 u15 15),Z3642⟩,⟨(R u16 Z687 16),Z1809,Z2681,(R (R Z3969 u15 15) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),(R u121 Z2943 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z127 65),(R u27 Z1355 27),(R u101 Z2317 101),Z3328⟩,⟨Z476,(R u32 (R u16 Z1609 16) 32),(R u16 Z2444 16),Z3749⟩,⟨Z899,Z1845,(R u56 Z2767 56),Z4031⟩,⟨(R u85 Z1106 85),(R u56 Z2027 56),(R u57 Z3106 57),(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z176 76),(R Z1470 u157 157),Z2348,Z3430⟩,⟨(R u76 Z500 76),Z1749,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3825⟩,⟨(R Z932 u81 81),(R u101 Z1895 101),(R u56 Z2815 56),Z4107⟩,⟨(R u85 Z1156 85),(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z1201 56),(R (R Z2166 u108 108) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u16 Z371 16),Z1518,Z2377,Z3521⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1784,Z2630,Z3944⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u57 Z2926 57),Z4139⟩⟩,⟨⟨(R u1 Z90 1),Z1305,Z2222,(R (R Z3314 u96 96) u120 120)⟩,⟨(R Z429 u137 137),Z1553,Z2414,Z3649⟩,⟨Z722,(R Z1814 u97 97),Z2688,(R (R Z3973 u15 15) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1997 101),(R u121 Z3027 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z139,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2330,Z3357⟩,⟨(R Z480 u12 12),Z1712,(R (R Z2484 u80 80) u108 108),Z3756⟩,⟨(R Z904 u17 17),(R Z1865 u108 108),(R Z2778 u53 53),Z4039⟩,⟨(R u85 Z1111 85),Z2033,(R u57 Z3118 57),(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1490 85),Z2358,Z3470⟩,⟨Z504,Z1753,Z2579,Z3870⟩,⟨Z943,(R u37 Z1907 37),Z2849,Z4114⟩,⟨(R u85 Z1167 85),(R u121 Z2093 121),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1230 u96 96) u120 120),Z2170,Z3245⟩,⟨(R Z401 u80 80),Z1532,Z2385,Z3602⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1791 u33 33),Z2642,Z3952⟩,⟨Z1019,(R u37 Z1960 37),(R u121 Z2935 121),Z4146⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3318⟩,⟨(R u65 Z443 65),(R u32 (R u27 Z1560 27) 32),(R Z2430 u79 79),Z3665⟩,⟨(R u32 (R u16 Z793 16) 32),Z1822,(R Z2695 u120 120),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u21 Z1080 21),Z2011,(R u121 Z3039 121),(R u21 Z1080 21)⟩⟩,⟨⟨Z157,(R u76 Z1436 76),Z2339,Z3413⟩,⟨(R u76 Z489 76),Z1727,(R u57 Z2490 57),Z3773⟩,⟨Z922,(R Z1869 u108 108),Z2799,Z4043⟩,⟨(R u21 Z1131 21),Z2048,(R u121 Z3137 121),(R u21 Z1131 21)⟩⟩,⟨⟨Z186,(R u32 Z1503 32),Z2365,Z3489⟩,⟨(R u27 Z532 27),Z1757,(R Z2589 u122 122),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u27 Z954 27),(R u37 Z1912 37),(R (R Z2855 u117 117) u120 120),Z4121⟩,⟨(R u85 Z1171 85),(R u121 Z2106 121),Z3200,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u56 (R u32 Z1191 32) 56),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3209 u122 122)⟩,⟨Z287,(R u32 Z1511 32),Z2370,Z3500⟩,⟨(R u76 Z594 76),Z1765,Z2610,Z3910⟩,⟨Z972,(R u101 Z1933 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4126⟩⟩,⟨⟨(R u65 Z67 65),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3262⟩,⟨Z406,Z1545,Z2399,Z3637⟩,⟨(R u16 Z683 16),Z1800,Z2675,Z3960⟩,⟨Z1038,(R u37 Z1972 37),(R u121 Z2940 121),Z4166⟩⟩,⟨⟨(R u65 Z118 65),(R Z1340 u122 122),(R u101 Z2311 101),Z3325⟩,⟨Z465,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2435,Z3742⟩,⟨Z896,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2764 56),Z4025⟩,⟨(R Z1102 u150 150),Z2022,(R (R Z3102 u108 108) u122 122),(R Z1102 u150 150)⟩⟩,⟨⟨(R u76 Z172 76),(R u21 Z1456 21),Z2345,Z3424⟩,⟨(R u76 Z497 76),(R Z1734 u33 33),Z2548,Z3820⟩,⟨Z928,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2812 56),Z4104⟩,⟨(R u21 Z1143 21),(R Z2061 u120 120),Z3166,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u56 (R u32 Z1197 32) 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3231⟩,⟨(R Z298 u69 69),(R u32 Z1515 32),Z2374,Z3506⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1773,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3917⟩,⟨Z989,(R u101 Z1937 101),(R u57 Z2923 57),Z4133⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1282 u81 81) u91 91),(R Z2219 u108 108),Z3296⟩,⟨(R u1 Z415 1),(R Z1549 u96 96),Z2409,Z3644⟩,⟨(R Z718 u80 80),Z1810,Z2682,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R u121 Z2944 121),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1358 27),(R u101 Z2320 101),Z3351⟩,⟨Z477,(R u32 (R u16 Z1614 16) 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩,⟨Z900,Z1848,(R u56 Z2768 56),Z4032⟩,⟨(R u85 Z1107 85),(R u56 Z2028 56),(R u57 Z3111 57),(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1475 85),Z2353,Z3443⟩,⟨(R u76 Z501 76),Z1750,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3854⟩,⟨Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2823,Z4111⟩,⟨(R u85 Z1157 85),(R u57 Z2074 57),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 (R u32 Z1202 32) 56),(R (R Z2167 u108 108) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z376 u136 136),Z1519,Z2379,Z3522⟩,⟨(R (R Z640 u5 5) u15 15),Z1785,Z2636,Z3949⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1957,(R u57 Z2927 57),Z4140⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,(R (R Z3315 u96 96) u120 120)⟩,⟨(R u65 Z434 65),(R u32 (R u27 Z1554 27) 32),Z2416,Z3651⟩,⟨(R Z723 u80 80),(R Z1817 u97 97),Z2689,(R (R Z3974 u15 15) u79 79)⟩,⟨Z1076,(R u101 Z1998 101),(R u121 Z3028 121),Z1076⟩⟩,⟨⟨Z141,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2332,Z3359⟩,⟨(R Z481 u12 12),Z1723,(R Z2485 u80 80),Z3757⟩,⟨(R Z906 u17 17),(R Z1866 u108 108),Z2796,Z4040⟩,⟨(R u85 Z1112 85),Z2042,(R u57 Z3124 57),(R u85 Z1112 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1496,Z2359,Z3471⟩,⟨Z505,Z1754,Z2583,Z3871⟩,⟨(R u27 Z944 27),(R u37 Z1908 37),Z2850,Z4115⟩,⟨(R u85 Z1168 85),(R u121 Z2096 121),Z3187,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1235,Z2188,Z3258⟩,⟨Z402,Z1533,Z2387,Z3603⟩,⟨(R (R Z670 u69 69) u79 79),Z1796,Z2643,Z3953⟩,⟨Z1020,(R u37 Z1961 37),(R u121 Z2936 121),Z4147⟩⟩,⟨⟨(R u1 Z104 1),(R Z1336 u122 122),(R u37 Z2290 37),Z3319⟩,⟨(R u65 Z446 65),(R u32 Z1562 32),(R Z2431 u79 79),Z3666⟩,⟨(R u32 (R u16 Z797 16) 32),Z1825,(R Z2696 u120 120),Z4017⟩,⟨(R u21 Z1081 21),Z2016,Z3052,(R u21 Z1081 21)⟩⟩,⟨⟨Z160,(R u76 Z1440 76),Z2340,Z3415⟩,⟨Z491,Z1728,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3774⟩,⟨Z923,(R Z1870 u108 108),(R (R Z2802 u117 117) u120 120),Z4047⟩,⟨(R u21 Z1133 21),Z2050,(R u121 Z3138 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z187 76),(R u32 Z1504 32),Z2366,Z3491⟩,⟨(R (R Z534 u12 12) u15 15),Z1758,(R Z2591 u122 122),Z3901⟩,⟨(R u27 Z956 27),(R u37 Z1913 37),(R (R Z2856 u117 117) u120 120),Z4122⟩,⟨Z1182,(R u121 Z2109 121),Z3204,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
