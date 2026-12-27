import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2748104 : Store4 := (node (node (node (node (node (lf 57349) (lf 103915996881045) (lf 13429734148748914294828) (lf 57349)) (node (lf 7674638256168252850312) (lf 55531042021381) (lf 141304157569248) (lf 7674638256168252850312)) (node (lf 8117288054694580748428) (lf 132506252353741) (lf 3244363) (lf 8117288054694580748428)) (node (lf 8560081976655523119240) (lf 139103053717709) (lf 3506557) (lf 8560081976655523119240))) (node (node (lf 13221601413) (lf 12819325083) (lf 16175194319) (lf 13221601413)) (node (lf 10537312403) (lf 745551) (lf 3490067) (lf 10537312403)) (node (lf 53328528777233) (lf 1531270608053633044) (lf 3277149) (lf 53328528777233)) (node (lf 7315234829) (lf 15101321423) (lf 7315234829) (lf 7315234829))) (node (node (lf 11342520455) (lf 68723570745373) (lf 9445818464106941382832) (lf 11342520455)) (node (lf 188423) (lf 14027432077) (lf 3506473) (lf 188423)) (node (lf 55528894308389) (lf 8255168603) (lf 3506533) (lf 55528894308389)) (node (lf 16040452239) (lf 8302034753247350751392) (lf 16040452239) (lf 16040452239))) (node (node (lf 112711552966797) (lf 1564859) (lf 1711436586065559612) (lf 112711552966797)) (node (lf 14698111123) (lf 8781650092566125265038) (lf 3375425) (lf 14698111123)) (node (lf 2751782919) (lf 68725718556701) (lf 3457393) (lf 2751782919)) (node (lf 97318390276241) (lf 1062977070777794724) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 9798992004) (lf 103366241058964) (lf 132507057823917) (lf 9798992004)) (node (lf 82814444134824463330082835) (lf 125907840311429) (lf 3227907) (lf 82814444134824463330082835)) (node (lf 10403111055) (lf 1080987069898670284) (lf 3391821) (lf 10403111055)) (node (lf 483373) (lf 9298167940976811344076) (lf 123155772080156) (lf 483373))) (node (node (lf 1105927) (lf 4094124061) (lf 131957436039342) (lf 1105927)) (node (lf 10537312389) (lf 1794255) (lf 3277083) (lf 10537312389)) (node (lf 1319069) (lf 118761551593620) (lf 3342687) (lf 1319069)) (node (lf 15906349229) (lf 1843297) (lf 15906349229) (lf 15906349229))) (node (node (lf 11342585993) (lf 103915996946589) (lf 1007667) (lf 11342585993)) (node (lf 14563860617) (lf 14832738445) (lf 3309867) (lf 14563860617)) (node (lf 10773348923201055662084) (lf 1810525) (lf 3424615) (lf 10773348923201055662084)) (node (lf 7583703087) (lf 9445746396616225063072) (lf 7583703087) (lf 7583703087))) (node (node (lf 113809185431687) (lf 175926021685296) (lf 140754468831452) (lf 113809185431687)) (node (lf 33537319477269) (lf 62128917192783) (lf 3506497) (lf 33537319477269)) (node (lf 319495) (lf 123709890978005) (lf 3359091) (lf 319495)) (node (lf 434227) (lf 24025874470) (lf 434227) (lf 434227)))) (node (node (node (lf 4630585349) (lf 170428463464470) (lf 139104127590573) (lf 4630585349)) (node (lf 46731190509587) (lf 1687751) (lf 3350935) (lf 46731190509587)) (node (lf 855771900466610318) (lf 696403) (lf 3473749) (lf 855771900466610318)) (node (lf 12483674284) (lf 9298167940976408625308) (lf 1736788) (lf 12483674284))) (node (node (lf 1122313) (lf 4094074909) (lf 1657386792662171696) (lf 1122313)) (node (lf 14295408773) (lf 7315529805) (lf 3522845) (lf 14295408773)) (node (lf 1843361) (lf 188022797254678) (lf 3473761) (lf 1843361)) (node (lf 3288719399) (lf 1585320401457250336) (lf 3288719399) (lf 3288719399))) (node (node (lf 86321394720901) (lf 851282596235411612) (lf 1666398938913718322) (lf 86321394720901)) (node (lf 118757994446984) (lf 6376005711) (lf 3424565) (lf 118757994446984)) (node (lf 125905692598437) (lf 68725718605909) (lf 3178861) (lf 125905692598437)) (node (lf 7583703085) (lf 59930162274341) (lf 7583703085) (lf 7583703085))) (node (node (lf 13892706439) (lf 175925887369248) (lf 1153060608667254972) (lf 13892706439)) (node (lf 85837127663781805736280076) (lf 62128917192781) (lf 3375433) (lf 85837127663781805736280076)) (node (lf 26940786663461) (lf 121510733455517) (lf 3187075) (lf 26940786663461)) (node (lf 417811) (lf 16108036264) (lf 417811) (lf 417811)))) (node (node (node (lf 4630814725) (lf 8254890043) (lf 1957999) (lf 4630814725)) (node (lf 46732801187861) (lf 22012264456) (lf 3547567) (lf 46732801187861)) (node (lf 999903581619536014) (lf 51132995510293) (lf 3408215) (lf 999903581619536014)) (node (lf 7315267629) (lf 1576312652513886286) (lf 2064508) (lf 7315267629))) (node (node (lf 2751602697) (lf 8389107741) (lf 141303419314353) (lf 2751602697)) (node (lf 117110136348821) (lf 100344827939109294114897932) (lf 3309861) (lf 117110136348821)) (node (lf 1351717) (lf 15034163412) (lf 3375461) (lf 1351717)) (node (lf 11879702695) (lf 141302345474265) (lf 11879702695) (lf 11879702695))) (node (node (lf 112710479126669) (lf 1135011022027194524) (lf 2072701) (lf 112710479126669)) (node (lf 10537361555) (lf 16040730831) (lf 3359031) (lf 10537361555)) (node (lf 125906229502117) (lf 68725987057741) (lf 3342703) (lf 125906229502117)) (node (lf 7583703057) (lf 129757943210180) (lf 7583703057) (lf 7583703057))) (node (node (lf 79724190736521) (lf 6778691653) (lf 17249050865) (lf 79724190736521)) (node (lf 121506572230805) (lf 62128917192721) (lf 3490121) (lf 121506572230805)) (node (lf 1333091880732508168) (lf 123709890928797) (lf 3391869) (lf 1333091880732508168)) (node (lf 1387141674136125476) (lf 68727060930637) (lf 1387141674136125476) (lf 1387141674136125476))))) (node (node (node (node (lf 141838207991812) (lf 12617949348) (lf 13429788193594314162220) (lf 141838207991812)) (node (lf 7674638256168252833928) (lf 11953940565911115702276) (lf 3162371) (lf 7674638256168252833928)) (node (lf 8117414157133615939732) (lf 123709085556881) (lf 3260747) (lf 8117414157133615939732)) (node (lf 1044928033423917192) (lf 121510330736797) (lf 3539325) (lf 1044928033423917192))) (node (node (lf 11074183301) (lf 104466222637210) (lf 16175194287) (lf 11074183301)) (node (lf 12147925139) (lf 181425459019852) (lf 3178773) (lf 12147925139)) (node (lf 6509830173) (lf 1531274456545656852) (lf 3342685) (lf 6509830173)) (node (lf 12685025453) (lf 1843423) (lf 12685025453) (lf 12685025453))) (node (node (lf 9731907717) (lf 103916399665309) (lf 9445818463007429755056) (lf 9731907717)) (node (lf 1237139) (lf 14832738501) (lf 3522857) (lf 1237139)) (node (lf 55528894341157) (lf 8255135771) (lf 3539301) (lf 55528894341157)) (node (lf 1450033) (lf 9445746397716005191840) (lf 1450033) (lf 1450033))) (node (node (lf 918828891648401540) (lf 1564847) (lf 14020088513050138345532) (lf 918828891648401540)) (node (lf 14698373275) (lf 1712209) (lf 3408193) (lf 14698373275)) (node (lf 335911) (lf 68725718491165) (lf 3482023) (lf 335911)) (node (lf 132503030833321) (lf 24025874530) (lf 132503030833321) (lf 132503030833321)))) (node (node (node (lf 1089541) (lf 103366241058964) (lf 139104396091597) (lf 1089541)) (node (lf 84672462880915) (lf 125908377182341) (lf 3252619) (lf 84672462880915)) (node (lf 14966546575) (lf 1080978823360118928) (lf 3375445) (lf 14966546575)) (node (lf 163831125229612) (lf 9298167940976811344028) (lf 1277980) (lf 163831125229612))) (node (node (lf 2617319431) (lf 8389107771) (lf 1974385) (lf 2617319431)) (node (lf 12147990677) (lf 14631420108) (lf 3293467) (lf 12147990677)) (node (lf 10805813393) (lf 120960574849172) (lf 3375457) (lf 10805813393)) (node (lf 15906218125) (lf 53332690051105) (lf 15906218125) (lf 15906218125))) (node (node (lf 1155085) (lf 139100905971885) (lf 811091) (lf 1155085)) (node (lf 87970997764232) (lf 15906480269) (lf 3326251) (lf 87970997764232)) (node (lf 10773348927599370608644) (lf 53332555817045) (lf 3457383) (lf 10773348927599370608644)) (node (lf 3288703017) (lf 827491) (lf 3288703017) (lf 3288703017))) (node (node (lf 11745239183) (lf 175926021685280) (lf 140754468831420) (lf 11745239183)) (node (lf 51129237020685) (lf 6510223437) (lf 3522881) (lf 51129237020685)) (node (lf 96218610196615) (lf 139103322218715) (lf 3391859) (lf 96218610196615)) (node (lf 3959857203) (lf 132506789388457) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 2483134469) (lf 170427658059798) (lf 130307497500845) (lf 2483134469)) (node (lf 46732801122323) (lf 1630342) (lf 3416479) (lf 46732801122323)) (node (lf 999887088542466190) (lf 745555) (lf 3490133) (lf 999887088542466190)) (node (lf 1417261) (lf 1826911) (lf 1835104) (lf 1417261))) (node (node (lf 1140924423) (lf 8389107765) (lf 13577312605488510795824) (lf 1140924423)) (node (lf 14295670933) (lf 6241755205) (lf 3244321) (lf 14295670933)) (node (lf 10805813393) (lf 22951903254) (lf 3490145) (lf 10805813393)) (node (lf 4228259887) (lf 1585320401323032608) (lf 4228259887) (lf 4228259887))) (node (node (lf 95117487743109) (lf 1135011022429913260) (lf 8389615707) (lf 95117487743109)) (node (lf 118757994430600) (lf 7449747535) (lf 3473717) (lf 118757994430600)) (node (lf 99517145063557) (lf 53332555767885) (lf 3309933) (lf 99517145063557)) (node (lf 3288670225) (lf 1603340847750594628) (lf 3288670225) (lf 3288670225))) (node (node (lf 13892968591) (lf 1613893) (lf 2105535) (lf 13892968591)) (node (lf 85837127663781805736230924) (lf 7584096337) (lf 3408201) (lf 85837127663781805736230924)) (node (lf 22542605918217) (lf 139103053766813) (lf 3219847) (lf 22542605918217)) (node (lf 1482805) (lf 1941613) (lf 1482805) (lf 1482805)))) (node (node (node (lf 9463472261) (lf 8254873627) (lf 7584211023) (lf 9463472261)) (node (lf 46732801122309) (lf 22012362760) (lf 3383707) (lf 46732801122309)) (node (lf 999903581216882830) (lf 1531274456545771588) (lf 3473751) (lf 999903581216882830)) (node (lf 4094009381) (lf 15101321435) (lf 4094009381) (lf 4094009381))) (node (node (lf 9740061023700435124228) (lf 33538661785629) (lf 9445818464107210014928) (lf 9740061023700435124228)) (node (lf 117110136283269) (lf 14027432133) (lf 3375401) (lf 117110136283269)) (node (lf 29140078370853) (lf 1794139) (lf 3391845) (lf 29140078370853)) (node (lf 12819243183) (lf 141302345474257) (lf 12819243183) (lf 12819243183))) (node (node (lf 112711552868493) (lf 1564735) (lf 68727732019293) (lf 112711552868493)) (node (lf 12550643867) (lf 14027448463) (lf 3408183) (lf 12550643867)) (node (lf 125906229436549) (lf 53332555702301) (lf 3375473) (lf 125906229436549)) (node (lf 97318524493969) (lf 129757943210148) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 6493974569610265067656) (lf 5704818693) (lf 17249050849) (lf 6493974569610265067656)) (node (lf 121508719730843) (lf 132506252353743) (lf 3539273) (lf 121508719730843)) (node (lf 1333091880732491784) (lf 139103322218701) (lf 3416479) (lf 1333091880732491784)) (node (lf 1387141674136125460) (lf 68727060930605) (lf 1387141674136125460) (lf 1387141674136125460))))) (node (node (node (node (lf 1106053) (lf 12617949332) (lf 13429788191944442740780) (lf 1106053)) (node (lf 1204243) (lf 125908377247941) (lf 3187075) (lf 1204243)) (node (lf 8117414157133615939724) (lf 132505178579089) (lf 3293515) (lf 8117414157133615939724)) (node (lf 1044931881915941000) (lf 139103053717661) (lf 3383707) (lf 1044931881915941000))) (node (node (lf 13221666949) (lf 1548349) (lf 132507191861423) (lf 13221666949)) (node (lf 14295408787) (lf 1695949) (lf 3227925) (lf 14295408787)) (node (lf 6509830161) (lf 120960776315076) (lf 3211615) (lf 6509830161)) (node (lf 12684992677) (lf 1827035) (lf 12684992677) (lf 12684992677))) (node (node (lf 92918464454789) (lf 139100906021045) (lf 1007715) (lf 92918464454789)) (node (lf 1237127) (lf 15906480325) (lf 3162411) (lf 1237127)) (node (lf 55528894275589) (lf 14832853147) (lf 3359079) (lf 55528894275589)) (node (lf 3288719401) (lf 9445746397716005126304) (lf 3288719401) (lf 3288719401))) (node (node (lf 918828892453707908) (lf 4228358177) (lf 1711436585126035516) (lf 918828892453707908)) (node (lf 981886983818403986) (lf 6510223439) (lf 3440961) (lf 981886983818403986)) (node (lf 2751782919) (lf 105181121531399715726917660) (lf 3506545) (lf 2751782919)) (node (lf 132503030833297) (lf 196819964149798) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 1409359877) (lf 4228177943) (lf 139104396091565) (lf 1409359877)) (node (lf 1220629) (lf 116561924366468) (lf 3293443) (lf 1220629)) (node (lf 12819030159) (lf 1080987069898670224) (lf 3391829) (lf 12819030159)) (node (lf 1433773) (lf 9298167940976811278492) (lf 1376296) (lf 1433773))) (node (node (lf 2617434119) (lf 68723570860061) (lf 62129856946257) (lf 2617434119)) (node (lf 14295474325) (lf 1679437) (lf 3391773) (lf 14295474325)) (node (lf 15100813469) (lf 990910679573102740) (lf 3408225) (lf 15100813469)) (node (lf 8707709976289488437388) (lf 1585320401457348688) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 42333143965709) (lf 139100905971869) (lf 811059) (lf 42333143965709)) (node (lf 972865490509791368) (lf 8707854109071898083468) (lf 3375413) (lf 972865490509791368)) (node (lf 99517413531813) (lf 68725987057755) (lf 3506535) (lf 99517413531813)) (node (lf 62125695672361) (lf 1876069) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 13892722831) (lf 1441185969645944864) (lf 140754468700348) (lf 13892722831)) (node (lf 85835946946058649289785356) (lf 7583965261) (lf 3547567) (lf 85835946946058649289785356)) (node (lf 11678310534) (lf 123709890977949) (lf 3252619) (lf 11678310534)) (node (lf 3557187603) (lf 16108036324) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 2483200005) (lf 170428463366166) (lf 1080994217999302828) (lf 2483200005)) (node (lf 29139004465157) (lf 22012362820) (lf 3449251) (lf 29139004465157)) (node (lf 999903581619568790) (lf 679955) (lf 3539285) (lf 999903581619568790)) (node (lf 3288703013) (lf 6510338139) (lf 1867876) (lf 3288703013))) (node (node (lf 2751537159) (lf 4094009373) (lf 1657386792661942320) (lf 2751537159)) (node (lf 99516339626117) (lf 7315497029) (lf 3178789) (lf 99516339626117)) (node (lf 15100813469) (lf 22952001558) (lf 3514795) (lf 15100813469)) (node (lf 7449485359) (lf 141302345490649) (lf 7449485359) (lf 7449485359))) (node (node (lf 112709673787525) (lf 1135011022429913244) (lf 8389615675) (lf 112709673787525)) (node (lf 1269787) (lf 7449862223) (lf 3506485) (lf 1269787)) (node (lf 125906229469349) (lf 68725987057749) (lf 3211631) (lf 125906229469349)) (node (lf 7583703081) (lf 1603340847750594596) (lf 7583703081) (lf 7583703081))) (node (node (lf 927837190414786694) (lf 5704884293) (lf 17248805055) (lf 927837190414786694)) (node (lf 88521223397525) (lf 6510223377) (lf 3424585) (lf 88521223397525)) (node (lf 1333091880732508196) (lf 123709890928845) (lf 3342715) (lf 1333091880732508196)) (node (lf 29140480991253) (lf 68727060930661) (lf 29140480991253) (lf 29140480991253)))) (node (node (node (lf 13221568645) (lf 12819341499) (lf 7584210991) (lf 13221568645)) (node (lf 10182836931262867980292) (lf 180325276221448) (lf 3211529) (lf 10182836931262867980292)) (node (lf 1318945) (lf 12544200348022960848916) (lf 3490135) (lf 1318945)) (node (lf 7315234853) (lf 15101321435) (lf 7315234853) (lf 7315234853))) (node (node (lf 9731907719) (lf 68723570810925) (lf 9445818464107210014896) (lf 9731907719)) (node (lf 1237015) (lf 14832771277) (lf 3424553) (lf 1237015)) (node (lf 55528357437477) (lf 6376104027) (lf 3424613) (lf 55528357437477)) (node (lf 16040468655) (lf 141302345441489) (lf 16040468655) (lf 16040468655))) (node (node (lf 95118293049477) (lf 516155) (lf 1711436586065690716) (lf 95118293049477)) (node (lf 14698127515) (lf 14966972615) (lf 3506487) (lf 14698127515)) (node (lf 1368103) (lf 68725987057693) (lf 3408241) (lf 1368103)) (node (lf 132503030849705) (lf 127558718357668) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 7674566190327676371080) (lf 6778560517) (lf 17248952545) (lf 7674566190327676371080)) (node (lf 121508719730837) (lf 123709085573265) (lf 3162443) (lf 121508719730837)) (node (lf 128104447385737) (lf 123709890863261) (lf 3441021) (lf 128104447385737)) (node (lf 1387137825643986964) (lf 68726792429645) (lf 1387137825643986964) (lf 1387137825643986964))))) (node (node (node (node (lf 1204359) (lf 12148048020) (lf 139104396091621) (lf 1204359)) (node (lf 1543675923) (lf 117111747289221) (lf 3195139) (lf 1543675923)) (node (lf 8117414157133615890572) (lf 132506252353681) (lf 3342667) (lf 8117414157133615890572)) (node (lf 385069) (lf 139103053652125) (lf 1179664) (lf 385069))) (node (node (lf 7231862348606289805445) (lf 4094124085) (lf 16040714415) (lf 7231862348606289805445)) (node (lf 99516339626131) (lf 1794253) (lf 3293461) (lf 99516339626131)) (node (lf 1297089471455658000) (lf 120960776315028) (lf 3318163) (lf 1297089471455658000)) (node (lf 12684992653) (lf 1827023) (lf 12684992653) (lf 12684992653))) (node (node (lf 11342520453) (lf 139100906021021) (lf 1007699) (lf 11342520453)) (node (lf 14563860629) (lf 13758931085) (lf 3244331) (lf 14563860629)) (node (lf 10773132750418941878276) (lf 122060556427418) (lf 3408231) (lf 10773132750418941878276)) (node (lf 3288719377) (lf 9445746397715736690848) (lf 3288719377) (lf 3288719377))) (node (node (lf 9731956871) (lf 1441185969645944864) (lf 139104127525053) (lf 9731956871)) (node (lf 1286173) (lf 7583965263) (lf 3473729) (lf 1286173)) (node (lf 385063) (lf 105181121517887267174711324) (lf 3539313) (lf 385063)) (node (lf 132503030800529) (lf 24025776166) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 2483101701) (lf 170428463464486) (lf 139104127590605) (lf 2483101701)) (node (lf 29139004465171) (lf 125358017388676) (lf 3326211) (lf 29139004465171)) (node (lf 14966513807) (lf 1080987069898653840) (lf 3424597) (lf 14966513807)) (node (lf 1532077) (lf 9298154428528259072156) (lf 1474612) (lf 1532077))) (node (node (lf 7305658333200028598407) (lf 4094074925) (lf 1657386792662171728) (lf 7305658333200028598407)) (node (lf 12147925125) (lf 6241787981) (lf 3440925) (lf 12147925125)) (node (lf 1319057) (lf 22952001618) (lf 3440993) (lf 1319057)) (node (lf 1433647) (lf 1585320401457348640) (lf 1433647) (lf 1433647))) (node (node (lf 24740957888517) (lf 139100905906333) (lf 679987) (lf 24740957888517)) (node (lf 118757994446996) (lf 1695823) (lf 3391797) (lf 118757994446996)) (node (lf 95119098552453) (lf 53332555816989) (lf 3539303) (lf 95119098552453)) (node (lf 3288702993) (lf 55531981545509) (lf 3288702993) (lf 3288702993))) (node (node (lf 11745222791) (lf 175926021586976) (lf 139104060407996) (lf 11745222791)) (node (lf 85837127663781805736280084) (lf 5436448785) (lf 3227973) (lf 85837127663781805736280084)) (node (lf 1384489) (lf 139103053766869) (lf 3449251) (lf 1384489)) (node (lf 483379) (lf 15638233256) (lf 483379) (lf 483379)))) (node (node (node (lf 4630683653) (lf 1396149972701069334) (lf 1135039063399170220) (lf 4630683653)) (node (lf 46731190509573) (lf 180325276221448) (lf 3514795) (lf 46731190509573)) (node (lf 999903581619568782) (lf 1744981) (lf 3359063) (lf 999903581619568782)) (node (lf 4094042157) (lf 6510338127) (lf 1966192) (lf 4094042157))) (node (node (lf 2751537157) (lf 8389107757) (lf 1657386792527724592) (lf 2751537157)) (node (lf 117108525670533) (lf 7315496973) (lf 3227941) (lf 117108525670533)) (node (lf 123705863938193) (lf 15101272277) (lf 3539297) (lf 123705863938193)) (node (lf 7449468967) (lf 123709890961617) (lf 7449468967) (lf 7449468967))) (node (node (lf 95118293082253) (lf 1135011022429847708) (lf 1702428837122097210) (lf 95118293082253)) (node (lf 1270064576834265106) (lf 14966989007) (lf 3522869) (lf 1270064576834265106)) (node (lf 125905424130181) (lf 53332555767837) (lf 3285391) (lf 125905424130181)) (node (lf 62125695639569) (lf 1603336999258325028) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 82209907429036952849055752) (lf 6778626117) (lf 140753462083774) (lf 82209907429036952849055752)) (node (lf 86322065875085) (lf 7583965201) (lf 3457353) (lf 86322065875085)) (node (lf 1333088032240467976) (lf 139103322218709) (lf 3375485) (lf 1333088032240467976)) (node (lf 11363464594523139899412) (lf 62129722662989) (lf 11363464594523139899412) (lf 11363464594523139899412)))) (node (node (node (lf 11074117765) (lf 12685107355) (lf 1648379043718479918) (lf 11074117765)) (node (lf 10182981046450943836164) (lf 647245) (lf 3457297) (lf 10182981046450943836164)) (node (lf 2214830097) (lf 1531274456545771540) (lf 3539287) (lf 2214830097)) (node (lf 7315365933) (lf 15101321423) (lf 7315365933) (lf 7315365933))) (node (node (lf 92918464454791) (lf 68723570810909) (lf 9445818464107209818288) (lf 92918464454791)) (node (lf 188435) (lf 15906513101) (lf 3457321) (lf 188435)) (node (lf 29139809902597) (lf 8255152219) (lf 3457381) (lf 29139809902597)) (node (lf 12819226767) (lf 9445746397716005191888) (lf 12819226767) (lf 12819226767))) (node (node (lf 112710479093893) (lf 516143) (lf 1711436586065690684) (lf 112710479093893)) (node (lf 12550627475) (lf 16040714383) (lf 3522871) (lf 12550627475)) (node (lf 3154452519) (lf 68725718556749) (lf 3441009) (lf 3154452519)) (node (lf 132503030849681) (lf 129757741613220) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 7674638256168252850316) (lf 55531042086981) (lf 141304224686305) (lf 7674638256168252850316)) (node (lf 6936696433977169445004) (lf 132505178595473) (lf 3195211) (lf 6936696433977169445004)) (node (lf 792726454291169416) (lf 139103322218653) (lf 3473789) (lf 792726454291169416)) (node (lf 1387141674136010772) (lf 68726792429613) (lf 1387141674136010772) (lf 1387141674136010772))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162a2cdc397065d 0x894118846f070a 0x2d40a9820a8b3b 0x167e1888330816b) (w 0x145a2d0c57b0a75 0x169627885a38b0a 0x15e22d3c58509b1 0x16ae29685a98af6)) (q (w 0xa3a2d6c1c100e9 0xc941938407004a 0xc4418f45af88d2 0x36405380fe8b63) (w 0x16d609880d08b67 0x12b22dbc3cb07c5 0x16ee29685b98af6 0x142a2dec0b3064d))) (q (q (w 0x12ba2dfc5170b0a 0x7dc07984d10ade 0x15ec27141f78476 0x11a2256c4ad0477) (w 0x161429544af880e 0x170e2df83208b83 0x15a624d856908a1 0x17162a585630a35)) (q (w 0xa8c25485570a05 0x171e2bd850c8953 0x170428b45c98a5a 0x14ca2e5c32f0b83) (w 0x173e27485cd8a6a 0x8ec26745d18762 0xd0c10d80d68ba7 0xd0e2b7850e8437)))) (q (q (q (w 0x11b218ec3110639 0x169c27045d588f6 0x176609481108baf 0x83a2edc1290225) (w 0xfcc23745dd89b2 0x16142ad45df8692 0x2cc2c845e18a8a 0x149c28245e38b1e)) (q (w 0x17960c582a30992 0x132e0c584910995 0x133a2f3c1290199 0x102c23845e98af6) (w 0x144c29a84d488e3 0x17b619081fd0bd7 0x158c28845ef83d2 0xf5c19085f18a7e))) (q (q (w 0x17d62e483b28be7 0x144a2fbc5d304e1 0x17ac19045f98a6a 0x17f62c285448bf7) (w 0x62a2ffc44f0641 0xddc2ea44c98992 0x4c41d183c68c03 0x18161ae80f28c07)) (q (w 0x7ea2ebc5d704d5 0x8ec2bc46078ba6 0x34a304c26b0477 0x181c138460b8152) (w 0x183e2b784f48c1b 0x15b424446118a5e 0x642309c003098e 0x15bc25e46158496))))) (q (q (q (q (w 0x9161228614897b 0xecc30ac5ab08c1 0x18660f481f88c2f 0x13ca30dc44507a9) (w 0x187614a850d0af6 0x83a24dc49b0bb9 0x93c0c845dd83d2 0x5041eb461f848e)) (q (w 0x123e248848e8c43 0x14ec18d844b07a5 0x1472248c4930a1a 0x188e26e853b8a6a) (w 0xc7a312c14102e9 0xeca313c3570132 0x173c13545ab8b56 0x172c1d74629875e))) (q (q (w 0x18b611981fa8c57 0x1182317c311065d 0x174c13546098c12 0xeca319c1fb0c63) (w 0x18541d7463585e6 0x13040ea81788c6f 0xbcc14d84f9092e 0x18ee31182128c73)) (q (w 0x13e231ec3fb08bd 0x130626084f98a6a 0xc6a31fc1790536 0xd0c2be464184f2) (w 0x1184223831e8c87 0x125424b857d0a26 0xa24bc4d109aa 0xc7a244c48b0912)))) (q (q (q (w 0x15f422784950a1e 0x122e24b846103f6 0x130a24ac0db0229 0x126426f44c38932) (w 0x135e24c84d689a3 0x7ea26fc6130315 0x143e2248497892e 0xf4a263c4c70315)) (q (w 0x14041514513888a 0x92412181908a03 0x184e11d84648487 0x15e418d844708c1) (w 0x1582322c4930a1a 0x10dc29885618ac6 0x3741a346478766 0x13ca325c3a50c93))) (q (q (w 0x754312464d8b42 0x10dc24c85668c4b 0x158c27b449989d6 0x42e085807a89ef) (w 0x88a327c051020d 0x9cc190465181b6 0x121424180028ca7 0x12162b184be8907)) (q (w 0x18d225fc63b0665 0x9cc18d46358a5a 0x1956119845e8c77 0x11822ebc5d70bb9) (w 0x133c2bc81fb0892 0x8cc2eb44938926 0xcd42e083b0899f 0x175e0f2807e8af3)))))) (q (q (q (q (q (w 0x22a32bc28b0659 0x10c03e408b81b2 0x12ea32dc0210cb3 0x136626c865d8b0a) (w 0x44232fc0490101 0xb7408c466181b2 0x8fc04c849685bb 0x18c631881f8892f)) (q (w 0xeca331c3f508b9 0x13a429a82f50a66 0xeb2332c1d304e2 0x14432c46678b82) (w 0x94e10f82528cd3 0x14cc29a84e904e1 0x74c13845338766 0x85c31183328cd7))) (q (q (w 0x188e0f3865e842f 0x63e12a818f04b1 0xd241e982730659 0x190c18d4255888a) (w 0x5d212cc27908ca 0xd8424b465f8986 0x16162c28538892f 0x1182336c44d07a9)) (q (w 0x2641b085b10c86 0x112c1f1423f847e 0xd842d8466f8666 0x19ce03580808ce3) (w 0xc7a33ac361063d 0xcca33bc59f0b7e 0x19ee1f486798b8a 0xa6233ec57b0a8d)))) (q (q (q (w 0x112c1f3464d8c9a 0x1a062d282988cff 0x10c42afc56f0abd 0xcca2a4c3e50a92) (w 0xc442d886838b7e 0x14d42a683e68b63 0xccc10b851d089a 0x14762b7853c842f)) (q (w 0x11aa29ec5f107a5 0x158c2a5456f87e6 0x143633e850c8a97 0x117a2a2c65d0a89) (w 0x158c29f465d87ea 0x19f6055820a8a7f 0xa7421b855f09e9 0xcca27ac03905ee))) (q (q (w 0x36c081455f8cfe 0x1a1e203846a8d0b 0xccc1eb85850a2d 0x162a28bc3cb04f2) (w 0x161604680ab0cea 0xa344c2f70539 0xe414e448f891e 0x1a361b084608d17)) (q (w 0xf92347c15b040d 0x13b427543e58796 0x1a4617b843689d7 0xc9a349c3cb07cd) (w 0x26433a469586ee 0x19de18886768ceb 0x16b200ec01d0651 0x4cc33445ad85be))))) (q (q (q (q (w 0x13d60eb84f48cd3 0xa246c48d0005 0x12840444003890e 0x62e262818a8113) (w 0xa8a243c4fd0545 0x140c15144a189fe 0x13f628282a2898b 0xae2151c5070545)) (q (w 0x15ac22842b98a12 0x115e2ba845688a3 0x114215cc57b0571 0x158c24f44518af6) (w 0x22629a8088893f 0x62a258c4ed0961 0x15c4243418b8ae2 0xe2b98002890f))) (q (q (w 0x1292250c5730941 0x15b425b44a58ada 0x13b62b684ee896f 0x129a262c5570989) (w 0x149c25544a78a4e 0x1236293848c8957 0x16ba277c52709f9 0xfcc1ef44fd854e)) (q (w 0x7b40f584de89ff 0x140e0ff81fb027e 0x135c28e866d03f1 0xfd422f85830afa) (w 0x134410845058282 0x14260aa82068a0f 0x14761cd839f0555 0x1054293c1a908d9)))) (q (q (q (w 0x7641fa86908a6b 0x13417782b88aaf 0x1361fe836304ee 0xb1415cc53508d1) (w 0xbbe1bb8469064a 0x16a423282550cb9 0x155c1fa855d0b42 0x134c29f83d484ab)) (q (w 0x50428281f9088a 0x17dc0fc436387ea 0x141422483628a6b 0x1416179829c86c7) (w 0x112c105813907ad 0x1684191831b011a 0x17fc0fd45638b8e 0x122a2b5c5e90b8e))) (q (q (w 0x59426f448b8a1e 0xbc4151415f82be 0x177c21b416585d2 0x75413844df8766) (w 0x13bc2a984048a1f 0x15b60f88210880b 0x4621e7c3cf08a1 0xb1c032457180ce)) (q (w 0x15d60b183e68ae7 0xf4421b457b8796 0x58410945af82f6 0x17fe17883b28bef) (w 0x8b4336c45508c1 0x121c2a884028d23 0x121e22683e68807 0x19b20cbc19708c9))))))) (q (q (q (q (q (q (w 0x6c41f245518456 0xb541f141b1836a 0xf961e583d2836b 0x65a336c51308bd) (w 0x103423541978332 0x1fa34bc24b081b 0x11b234cc06d05fe 0x72c264469b88f2)) (q (w 0x11e434b469d838a 0xec4308829c8d2f 0x18462e683b2853b 0xa3a2a2c54502f1) (w 0x1a7e19383290586 0xbfc1c6812b00f9 0x153a1c6c2a900da 0x8e430446a189a2))) (q (q (w 0x173c1d7460986ba 0x58c2a283e68d47 0xfd421b45458796 0x1a9e1aa83ae8d4b) (w 0xa72354c35d075d 0x894322429d85ea 0xfd424845638ac6 0x169c108449186aa)) (q (w 0x184c13846ab89c2 0xc7a309c23707f6 0x15ba2e4c3af0b92 0x164083456f844a) (w 0x102c1c084688d5b 0x77c035807e8d5f 0x1ace033807a8d63 0x9de13b83fd07a5)))) (q (q (q (w 0x1ad612f8167041d 0x107a35bc1690425 0x6c03f46b98aaa 0xa9c1c546bb8102) (w 0xbd41d842a78722 0x20400d80648717 0x2ac102401b80fe 0x44c0df807480cb)) (q (w 0x1d6154839d022a 0xcc21c8c4470661 0x34a2e0c3af0b82 0xbe421b46bd8086) (w 0x76417c86468d7f 0x4bc06280d08d83 0x106c1f146c3807a 0x18dc22385c08d8b))) (q (q (w 0x16ae2d584648d8f 0xfa2364c0570105 0x19fc19745e18bc2 0x118422283e68cff) (w 0x146428d85a90a96 0x1b2e1aa8311065e 0x1b3605480430195 0x1b3e1e582790be5)) (q (w 0x19be2d185fd0cdd 0xc820dec1bd08ed 0xc4c2e046d18a7a 0x1b561a683950da7) (w 0x65e11b819704e1 0x182a1b1c23306c5 0x4c41e1460b808e 0x1b662f581fa8daf))))) (q (q (q (q (w 0x46236dc42308ed 0x16f236ec4770382 0xc1c1e245bd866e 0x462370c47f0dbf) (w 0xb8c14a46e380e6 0xe7c23b46e5878a 0x11f430146e78842 0x1bae04c81fa8dd3)) (q (w 0x11da371c3a10dc5 0xe9c23b46ed8746 0xe1423746ef8842 0x141e283851e8de3) (w 0x32a2a1c65f0a85 0x1bce097865f8092 0x8cc37ac6ab04d5 0x1be60e9826e8def))) (q (q (w 0x105237dc4f70531 0x4d41e146fd858a 0x1c060d584168dff 0x11da36cc6d90641) (w 0xc9216cc2d705b2 0x8c431943258576 0x18f611b863c8e07 0x1c160ec82f70869)) (q (w 0x1604383c23308c9 0xc1402c80828e13 0x1c3609c83e08e17 0xfba21ec4250879) (w 0x48c13543ef82de 0x1c4609a80ce8e1f 0xf12389c25b04d1 0x11a238ac39305c6)))) (q (q (q (w 0x114238bc40708f2 0x11ec23441f583ea 0x28c103445186ee 0x4d4065471982aa) (w 0x1c76119826a8e37 0x64412182610ca1 0x1c7e0f281df0ca3 0xa62390c1550405)) (q (w 0x123a0b9c69302e6 0x1912391c0930136 0x884072472586aa 0x88610e819081cb) (w 0x1c9e23684690352 0x44a2f3c0c50bcd 0xce406740e581ca 0x3042fb81488e53))) (q (q (w 0x1324263848d096e 0x1cb60ce84648e57 0x7060e082df0851 0x17a411e872d03f1) (w 0x9e41eb472d8b52 0x145e18885168e5f 0x1cc61ae82390c6d 0x10d2399c67907cd)) (q (w 0xb14146473585e6 0x1cde17a83b2858b 0x1ce616581ab0829 0x19ca39dc3530bfd) (w 0xb5c1e4473d83b6 0x1d062f5831e8e7f 0x102e20583010885 0xc92380c2cb0e01)))))) (q (q (q (q (q (w 0xdbc27e4325857a 0xbbe23d82ee89fb 0xe32304c1230c11 0x744309438d854a) (w 0xc3c152830c8c27 0xd2c1a982a2861b 0x18861e58620861f 0x1d0e126838508d9)) (q (w 0x41a3a2c1f50641 0x5140fe47398e72 0x1b7e23e86de8e8f 0x89418f85eb03fd) (w 0x1d26234846b0692 0xf5a286c50d0d25 0x17f427b853f02e6 0xc44320850b0a22))) (q (q (w 0x1c8c187474b8796 0x16aa3a6c6410642 0xe623a7c2f307ea 0x84a292c4a10a4a) (w 0x2723a8c0bf03e2 0xa6a04ec4830946 0x52a3a9c62f05a2 0x12d40a54755832a)) (q (w 0x1af605786bc8eaf 0x19723acc16b02fd 0x1cfc1e1465d8c36 0xc041be83c48e7f) (w 0x1aae35582688eb7 0x40c0df81a70441 0x6fe08a85db0202 0x22110c41108d1)))) (q (q (q (w 0x2a4004475d8142 0x1314290475f8142 0xfac1798596898b 0x52424684b88a43) (w 0x4cc02480d08ec3 0x17223b1c58b0b0e 0xa8a2e4c3950696 0x97434e4765891e)) (q (w 0xa523b3c26b04e2 0x48c354476985ca 0x8fc22484968d53 0x6ac0d48106847f) (w 0x193632683d28357 0x7e40fd80150ec1 0xe5c1ca85008ec3 0x1db6057868e8ed7))) (q (q (w 0x1d92375c2310dd5 0x13640bc476f84ea 0x1dc60b185dc89b3 0x1d2a2a1c54307a9) (w 0x2a4065474b84f2 0x1dd605f83308ee7 0x17923bbc0a5019d 0x54c0c1477984be)) (q (w 0x9e4310477b808e 0x157e060855e8c43 0x1df605080c30de5 0x3dc08884750bb5) (w 0x19c062807d0196 0x114c1a8845c81ef 0x17f4243820e8223 0x168c199447589a2))))) (q (q (q (q (w 0x168c2fe867e890f 0x1dfe20e85e48cff 0xc6a3c0c0b30409 0x2b406747838622) (w 0x1a8e35182708f0b 0x7e2321c6430c81 0x9e419047878282 0x1e2e0af83e68f13)) (q (w 0x10da3c6c2f30759 0x754134478f83aa 0x10d40cc842e8f23 0x10be0e484c88333) (w 0x179a3c9c25b04d5 0x2ac39445e7807a 0x1dce02387728f2b 0x1e5e1ac82eb0765))) (q (q (w 0x131a3ccc0c10911 0x5c42ee479b84ba 0x5a42af417184d2 0x57409c817e8abf) (w 0x1be609286f88f3b 0x10d23cfc09b0911 0x9a2168c2d505a2 0x8e434640e981d2)) (q (w 0xa861508364886b 0x1b7a1b2c3110f11 0x171c3c4468d8746 0x117e22a845e8f43) (w 0x1d560bb875502f1 0x117a3d1c2d90615 0x540bd422b8456 0x4c4346445f801a)))) (q (q (q (w 0x4ec11781fe8d1b 0xd7c1a885008f4b 0x115411684628f4f 0xa7e14f82a0845b) (w 0x86619f821908ad 0x1192150c46707bd 0xad421b433f856a 0x2220b2c1650546)) (q (w 0x2fc1994089817e 0x118e01a829888af 0x15b226fc22509bd 0x7bc2b4456d817e) (w 0x5d40ce814a8f53 0x1eb606180088f57 0x5d23d4c4550f51 0x13223d7c1390386))) (q (q (w 0x6ac20a47b184be 0x41c34d846f0596 0xb2e0558129049a 0xf8220ac72d0ec1) (w 0x1ece1f581510812 0x11141a081b50a49 0xd0613186da836b 0x1ed610286db848a)) (q (w 0x4623dbc2630321 0x396062807101ca 0x7e23dcc051004d 0x65413447bb8892) (w 0x13223dec1f90ec2 0x1182113c227045e 0x11e43da47bb8f76 0x1f0606083328f7f)))))))) (q (q (q (q (q (q (q (w 0x4621ebc3cb07ad 0x64413084770382 0x1b7613186dc8f87 0x1f0c3e2c41108d5) (w 0x11ec09886dd048a 0x1f2636d86868f8f 0x16223e1c6dd0f85 0x11b22c4c1290262)) (q (w 0x4a439447cb8c3e 0x11e436d869a8f9b 0x187c0ed807a8db7 0x14408081070212) (w 0x1f4619c860a8f9f 0x1f2a3e9c06b00f5 0x78c0c847d588f6 0x36c0c847d783ba))) (q (q (w 0x187c083810300ae 0x14a439183208fb3 0xcf429283990566 0xe6625a8148867b) (w 0x99a294c61d0641 0x93403242678386 0x1e56094879480cb 0xba2ecc06b0bb1)) (q (w 0x6fa017c16b00de 0x6c413647db81b2 0x11ec1d187b48363 0x8bc0a181f884db) (w 0xdfc36e87d48fbb 0x6423efc47b0746 0xf52342c61f0d0a 0x31406545f18be2)))) (q (q (q (w 0x30c3ed47e18082 0x1dbe13d876e8fb7 0x1f8e12281bb02fd 0x23404c85890195) (w 0x1f9e17d83c48fcb 0x12243d347e988fe 0xc8418d80930136 0x7ec0cd81488fd7)) (q (w 0x1714349419b83fa 0x8043f145c58666 0x19361e5864c8fc7 0x2231ac5c70c69) (w 0x223f6c0c3018a 0x1f8406580470116 0xfb23f7c12d0156 0x5743bd817f03ba))) (q (q (w 0x2d402382430b8a 0x2f41e687ed02a6 0xbf418182aa8ef7 0xc0e188877a85fb) (w 0x1dee2ab80490b0d 0x1cda3f7c3030fdd 0xc0c3b18737824a 0xce413c85630a5a)) (q (w 0x164c1aa80e7062e 0x6d431743038fde 0x14642a3858108c2 0x9642b185f907fa) (w 0xea418882790c82 0xc0c2c5823906c2 0x179412f81b08ec7 0x1da43548691072a))))) (q (q (q (q (w 0x13cc29685470b02 0x17e41ff83fd09c6 0x9e432082590ac6 0x8e409183610622) (w 0xc0c2c587630b26 0xaac12284708363 0x188c1d0839d00d6 0x966370847f060e)) (q (w 0xc4428b879d0b89 0x4e428b430383ba 0x10400480a3040e 0xc0e1228303008e) (w 0x11b2183c3a10fd1 0xf12181c47f0606 0xe8c15c8469057e 0x4c418182b988f6))) (q (q (w 0x16641e685930692 0x4c412c82b88607 0x8043ac800888e3 0x80606580a3015e) (w 0x102a03ac0e100e9 0x1d410382ab02fa 0x11c02080090146 0x4c412281dd0402)) (q (w 0xc1c236859908fe 0x1d6098859908fe 0x2f409884710572 0x16641e683490606) (w 0x1a0c320417d8b26 0x96403a43038622 0x10fa03ac1310b32 0x91423381dd084a)))) (q (q (q (w 0x2bc072800884b3 0x96410283078146 0xdec15583a105f6 0x19423f807506d6) (w 0xae203ac5990262 0xc434442598262 0xc1c37980cb0b0e 0xdac1bd82ab0742)) (q (w 0x19403a859704b2 0x144427b8303017a 0xc4409882790c82 0x5f42c98599079a) (w 0x1e5405a87ec80cb 0x2342d84075849a 0xe4c23c87b5016b 0x162c1ab83110b82))) (q (q (w 0x5f618b83a900ea 0x9662cb86350c81 0x48c1ab831102fa 0xc5c1d480750b16) (w 0x2bc020800882fb 0x80639482010146 0xc1e32082f50be9 0x161a1bdc3a50555)) (q (w 0x774100812f060e 0x48c1ab8311048a 0xc5c1d480750b16 0xc7c1e585f08403) (w 0x814101808d0272 0x11e4100846b07e6 0x5f405e83570622 0xc5c1d480750b16)))))) (q (q (q (q (q (w 0x162c1ab812304b2 0xea4188831700ea 0x1960d8859900ca 0x16540aa80ab040d) (w 0x142203ac3610b16 0x1d42ca80b5816a 0x32c023800880eb 0xac414a417d8fc2)) (q (w 0xf8c16a81b50ede 0x1184232844508a6 0x13dc2c0832f0472 0x17e41b085a30bfa) (w 0x16142c5850b0a22 0x4c438c817d0156 0x1d405e80bf0182 0x1d62ca83110b26))) (q (q (w 0x4a40d8c7d10fd9 0x97c13341b58f2a 0x68429085e5030a 0xecc3488465056e) (w 0x12c429685810c0a 0x171c2fc804109d6 0x2bc2c280090a2a 0x17041cb8509011a)) (q (w 0x162c11c81230daa 0x55418b8719036a 0x68618883550752 0xadc10d83970951) (w 0x3bc354846108ca 0x12c429685810c0a 0x172428a85c70bf2 0x48c284808d0b0a)))) (q (q (q (w 0x2fc3ca858b0472 0xea41aa81a1017a 0x1654188831700ea 0x93433e407580ca) (w 0x68623f84ae81df 0x6d620383eb07b5 0x14740bf87e30379 0x11a4122840f02d6)) (q (w 0x6f623d81550baa 0x1040de83490b61 0x142404680af0012 0x6f62ca87190b32) (w 0x3bc2c583570169 0x16540de859302aa 0xb7414840b58b32 0x5ac037802f0fc6))) (q (q (w 0x240208203048a 0x1c64098817d015e 0x171c31d402f82aa 0xecc1f9852d07be) (w 0x161c2cb82f90d82 0x48c1ab86f3036a 0x6d60aa80ef0b16 0x60c0b582450e41)) (q (w 0x10429683b30a42 0x2bc18f80090b8e 0xc4409181b5011a 0xbc2c983570e32) (w 0x554077858b017a 0x165403a8599016a 0x2fc3b7402f80ca 0x1d6321846080cb))))) (q (q (q (q (w 0x160405ac5130cc5 0xfd428885f90a7e 0x90c10540ef8c82 0xe54032416b8156) (w 0xcbc2cd8333052a 0x159a0dac3110f82 0x9416241bd89d6 0x9610383dd07b6)) (q (w 0xaaa100c0d9022d 0x163a101c36d06fa 0x14f418d402f805e 0x3be13c80ee8417) (w 0x86e21b82d30861 0xc4432085bf0f81 0x11142c0845c84b3 0x9fc18d820b0bf2))) (q (q (w 0x192c155426787fa 0x7260e4826e8523 0xc0a15bc6810f81 0x165409882b90692) (w 0xb4e1d3837a858b 0x1d1216ec2790415 0xccc28b85190b8e 0xc1e1e582790622)) (q (w 0x14e21bdc1450bdd 0xc1c22283d3090e 0xbc1fa831104f2 0xd842fc870886fb) (w 0x23432f43e38cea 0x9e42ab83210b0e 0x15f41a18311026a 0xd0e05e857f0ac2)))) (q (q (q (w 0x2342ae877b0195 0x9e41e986d10b42 0x11141fa8311026a 0xdf405e83430caa) (w 0xbc18883e30b16 0x5f21a1c59707ea 0xac33d437d8fb6 0xa64173842d0fd6)) (q (w 0x19542308319052a 0x14642d485c70466 0xc44199851b09ee 0x102e362876e87c7) (w 0x1f6a212c0d90011 0x33c0be83b9076a 0x1b143f5417d825a 0x11140b485c70a96))) (q (q (w 0xf8c25f85190a36 0xed60f483110666 0x114c0b4854b0815 0xed425f851b088a) (w 0x7a4188833307c6 0x17a420a43b58126 0xed61da802e87c7 0x7ec205c4870999)) (q (w 0x8cc1da84158622 0x2f41dac02f03d2 0x5f6046817c885b 0xb5424e87050075) (w 0x1dbc001862f0ea6 0x15842fc832104f6 0x2fc218c5a309ee 0x133426984d50182))))))) (q (q (q (q (q (q (w 0x122c0fd841506a2 0x11f42cb842d02fa 0x7a424b858b0622 0x5f60b7802f0466) (w 0x7e42a8825f0e55 0x135c2d4872d0422 0x8cc28f851909a2 0x135c3de445d83d2)) (q (w 0x744168446789d6 0x168c2b287610c5e 0x13ec27884f909ae 0xc6415182e7052a) (w 0xbc0f4816f0e46 0x134c21884d485a3 0xd4416881fb099a 0x8cc0b7831106be))) (q (q (w 0x1662218c02f03d2 0x1da4151417d82fa 0x1c94229872309e6 0x99c13c807504b2) (w 0x1c1a03ac31106aa 0x16a439281f907a2 0x7a41aa82330bd2 0x165403a848a84b3)) (q (w 0xbc2cc83550466 0xcca133c17d0b26 0x24c04d845d88ba 0x8cc18880bd0916) (w 0x1f32235c3cd06aa 0x11c6046858b062e 0x11ac0f4848b092e 0x164c119835504ce)))) (q (q (q (w 0x5f60be802f0b32 0x12fa133c2790da1 0x167a15bc2b70056 0xc3c3b587690b4a) (w 0x24c04d87230912 0x9743bc446b86a6 0x134427b82110ed2 0x17bc28a85110286)) (q (w 0xd4c1a5846b0642 0xc440f48279056e 0x12a62f586ea88d7 0xcba284c1e90c4e) (w 0x144e18882790b86 0xc4413c82f30a51 0x105405f84308a43 0xa402087e50916))) (q (q (w 0x1056017823303d2 0x6140c181b902d9 0x168c27b81b48373 0x14a626684d3036b) (w 0x6d628581b50a21 0x14f61af83510bc9 0x158e1798667065d 0xc1c181845b07a5)) (q (w 0x14642d083cb04f2 0xc1e2cc83110666 0x16541f581570371 0x1fb40628047060e) (w 0x10b42cb41b9817a 0x6e62cc802f0372 0xc1e0f484a90ce9 0x14421e9c2610929))))) (q (q (q (q (w 0xc41a486410df6 0x1b6404687e506fa 0xa343d9859504f2 0x1d6c18883170ee6) (w 0xaaa1bec593026a 0xdf40c8442d85f6 0x4d41d186dd07a6 0x764389437d8b26)) (q (w 0xf8c2c3811509c6 0x3043be80d90862 0x10541da8009017e 0x8cc0b787730686) (w 0xc1c2c5813503d2 0x164c01783a30622 0x8cc0be837d0b2e 0x1664183858b03d2))) (q (q (w 0x5f60dc8311005e 0x122c049807508b9 0xc4405e87ed0016 0x1d61aa802f0466) (w 0xc4428484710915 0xd541d4802f0466 0x1d62cc817d00ea 0x1b620bec3010791)) (q (w 0xe8c37f41b984f2 0xd0e06e8100860f 0xa721bec35501dd 0x1043ae429d824a) (w 0x182c3f680d10e52 0xce4284858b0252 0xae015829a81a3 0xc5c23d80d10b25)))) (q (q (q (w 0x34603a802f0622 0xed609281d904dd 0x161a1f1c40f0555 0xa760188049053a) (w 0x146c25f84f70055 0xd2c168402b8f82 0xec41d6826506a6 0x168c268852b0422)) (q (w 0xc442cf802b0a3e 0xbc04982f303d2 0x9fc1e5820a84cb 0x82e18782a307ee) (w 0x1c8c247828106f5 0x7840ed81908503 0xdee283859e85a3 0xbe409285d10769))) (q (q (w 0x167c3d08518876b 0xa7c19e43f78622 0x116401783110c82 0x148c188868300ea) (w 0xb8c0f4802b0e46 0x162c1bf8135078a 0x1d401783110132 0xae2c9839301a2)) (q (w 0x9e414fc6830641 0x8c40dc433d8622 0xac19e41b98b16 0x162c09a87de8057) (w 0x1b9219ec0bd0132 0x8c427b858b06fe 0x164c19086d90a22 0x4c40f48279082b)))))) (q (q (q (q (q (w 0xc442c9802b067a 0xe4c0688075005e 0xbc23583028057 0x5a60b484be8863) (w 0x82c2db86b5083d 0x145428584d10bfa 0xc3c151827f0636 0x2fc14081e90ab2)) (q (w 0xe5c1ca84310182 0xae01783110056 0xdec24481430f35 0x6bc0f482b70a2e) (w 0xac18882790faa 0x1d41bf809b0126 0x164c01780990b16 0x1f7a0d7c02b07ee))) (q (q (w 0xba105c135017a 0x6bc2c98075067a 0x7a410581b88503 0x164c03a802f0622) (w 0x1afa0d7c281035e 0x5a424641b983b2 0x7a418880930136 0xc8410c83ce8417)) (q (w 0x82c33b81fb03fa 0x171c3ee84c90996 0x146412e825f09ae 0x7a42cf837b0a3e) (w 0x1d422c802f0622 0xa7406641fd8056 0xea418b833904f2 0x86612e87b08417)))) (q (q (q (w 0x4a404680bd0415 0x144c01780990b16 0xae01581af03fa 0x1fb413187cf0f45) (w 0x12bc3ea8469081e 0xdfc1e183c50192 0x4d43ef81350726 0xbc04680990b16)) (q (w 0xac2ca80d100ea 0x98c3d141af8b26 0x11a43ea87cf081e 0xdfc05483c5095e) (w 0x102c37541fd808e 0x1fb40fe820b8b16 0x7a41c985930622 0xa062c985950262))) (q (q (w 0x1b74105837f0fa9 0xc4414081e90262 0x1d401580d1005e 0x1f0a105c3930b26) (w 0xc7c1a484af0442 0x12e40cd84d50bf2 0x6bc20a827b091a 0x7a406080bf0262)) (q (w 0xc441c9820b017a 0x1654068802f02de 0x66e2c980750056 0xe8c3f681fd0b15) (w 0x147c26b86eb0262 0x6be0f480bd0b3e 0x162c04c87410dd5 0x1f0a0fec34906fe))))) (q (q (q (q (w 0xe8c2ea84690352 0x6bc09881fd0342 0xbc188819b03d2 0x1d4015859501a2) (w 0x109c148419b8b26 0x103c30f826308ee 0x6c20d0c46908da 0x162c09483a9062e)) (q (w 0xc44017819b0a12 0x187c3e28190835f 0x6bc0d8c6dd07a6 0xe4c284858b0252) (w 0x34403a802f0622 0x6be0cd802b0b2a 0x91c30f87d70879 0x82e1f584070d0e))) (q (q (w 0x684234840f05a5 0x165c13286768343 0xaac0d8820b017a 0xd241c3837305a6) (w 0x14242c581290342 0x1d40178311035e 0x66c015859501a2 0x1d600781fe8057)) (q (w 0x15ea068c0050519 0x3040b4419b8bfa 0x50413c85ec82d3 0x5860b084be835f) (w 0x14e20d8c2f50d15 0xf2c0a083d50336 0x7a429481fa8417 0x6bc22685f28443)))) (q (q (q (w 0x6420d7c14104f2 0xd5c2c5406f80de 0x9961308190848f 0x1e2a140c1df0ce5) (w 0xa4622681ed03d6 0x175214ec2610f6d 0x118c3a642b786fe 0xc4427c85f90ed2)) (q (w 0x1504310430f84f2 0x1c5414a430f861e 0x15042d184f9065e 0xdfc09a86210a72) (w 0x162c187859308fe 0xc4413c81af0132 0xc3c3438594861f 0x68407e80ce867b))) (q (q (w 0x12fc2c580bd0252 0xcf40f481630a12 0x163418785950622 0xc5c19c85930b1e) (w 0xdfc25740fd88f2 0x3f423f830f0b2a 0x1e2a19ec58f0b1a 0x142c09d813f0bfa)) (q (w 0x11340f681eb0e92 0xc441a481fd063e 0x11fc1878595080e 0x11fc1878595095e) (w 0xcf42c7858b0132 0x1e9207ec58d01fa 0xd2c28f840509ae 0x158c197841b06a6))))))))) (q (q (q (q (q (q (q (q (w 0x7ae18881af08b2 0x5a425f80650641 0xc440f48163036a 0x1bac13d829083db) (w 0x135c2b5854b0f4a 0x8c428f85190a36 0x94610e82508523 0x158439a81eb086d)) (q (w 0x754188832f0a36 0x130428241eb85e6 0x1dfa006c00d08be 0x1744138430f8836) (w 0x7e21a5c125067b 0x2a432743538276 0xade15b859286e7 0x7b20d0c37f0341))) (q (q (w 0xbcc0f58397072a 0x8c42c582b70b2e 0xbcc11041eb844a 0x6842ca41ed8b2e) (w 0x68623d8311035e 0x11a409884110f85 0x2f41c981e903fa 0x162c1488333065e)) (q (w 0x7b42c9847b0342 0x6bc2ca80fd03d6 0x686188858f0b1a 0x5820d7c03d0011) (w 0x1f7c39441618182 0x58c25f80bd0252 0x1634188831703d2 0x68404c858b011a)))) (q (q (q (w 0x842b940998b1e 0x2260f8808883d7 0x6fa003c00701c9 0x4ac07b40e58252) (w 0x6fe1d187c681ef 0x2e612680b90409 0x1a044c3150111 0x2843ed40078552)) (q (w 0x3de01e80f68143 0x1e220f6c3490e95 0x100a0fec3110a1a 0x6741cb839505d6) (w 0x148428981b504ce 0xc443c483cb0d9e 0xbb401b8764833b 0x8161a087ca836b))) (q (q (w 0x142a0d0c02b0341 0xf9a110c51508ea 0x6d414c42678d42 0xe8c36d41b5852a) (w 0xc7c1a487168523 0x152c34985c70b2a 0x58c19785190a36 0x1f242ca42b78622)) (q (w 0xadc1c9816303fa 0x7f60d0859708f2 0x7f60fe802b0b19 0xbcc18885cb0761) (w 0x1e416985da856f 0x242d980d900b2 0x2ac066803d0086 0x4942c58587049a))))) (q (q (q (q (w 0x9c203cc11d0246 0x13ac2b2853109be 0x6d427d84f909ee 0xadc1cb83950ede) (w 0xea4179833900f2 0x2fc05e81d5062e 0x7b42ca41b58182 0x164c09881bf0572)) (q (w 0x10ac0d080bd036a 0x9342ef42ed83fa 0x14ac2c5878f075a 0x146c2d181230ac2) (w 0xbcc1888331056e 0x97412f84ca856f 0x9bc18e8165033e 0x13ac2e3856104e2))) (q (q (w 0x191c29b852d0a62 0x121c2ad41658766 0x93423783f3086e 0xbcc1888349048e) (w 0x56c0ce8594833f 0x1fb412680ab0412 0x59409180790b16 0xadc1cb8395033e)) (q (w 0x11641d482f30672 0x7f40ea81a1062e 0x1fb203cc58d05da 0x59616281bf0eda) (w 0x163417680790b26 0xac0fe842b0342 0x67606e811480f3 0x14dc32384c30f55)))) (q (q (q (w 0x3a4137419f8972 0x16540f682ca81d3 0x1d2a0d0c58d0132 0x3a20fec58b06ae) (w 0x14dc11a84eb0432 0x12343b583af0d46 0x7f2074c1230912 0x6862c685950342)) (q (w 0x12ec15087af087d 0xb4c33f82c3057a 0x58c13184770726 0x1a1c25782450846) (w 0x3320fec479080e 0x7c404e42478086 0x18e425f8035006e 0x7cc03c8311036a))) (q (q (w 0x7f42cb80e702c6 0x27604c858d0342 0x123439d82f1033d 0x24404b81d501d2) (w 0x1cca048c3570246 0x2440608169089a 0x165c04e858b02c6 0x16340d083cd03fa)) (q (w 0x1e4188809903e6 0x7b414840918b26 0x2642ca858d0122 0x4c40f682b8813b) (w 0x2742ca858d0122 0x23413680fc813b 0x59203cc09100f2 0x27404881bf017a)))))) (q (q (q (q (q (w 0xae01580790132 0x46203cc52708d1 0xe04155409180da 0x6ec0c8409986de) (w 0x8a411a84c8813b 0x3f615d828e81d3 0x8bc0ff819504e1 0x67e179878e82cb)) (q (w 0x19220d0c2850555 0x4ec39541b5870a 0x27a0a0c1e90282 0x1dd20ddc4830946) (w 0x4ac3ec41bf862a 0x3600b800c83fb 0xcf200bc35b0bc9 0x5e2136c2f303aa))) (q (q (w 0x19c03e41798072 0xa3e06085f6850b 0x1cfc27e83010555 0x11fc19b83770792) (w 0x4c0a442918262 0x64413086ee8543 0xb4c36d83410132 0x1e1a130c6af0d2e)) (q (w 0x82e0f4820b0ade 0x12fc109844b04cd 0xade1d3834084cf 0x16f2149c29305c1) (w 0xadc13242b986ee 0xbac25042658dde 0xb2e0748766858b 0xbac170c35b0765)))) (q (q (q (w 0x97c0e2826e85db 0x69c00d41c58596 0x77c0c8401b80fe 0x67e1f9819e834f) (w 0x9c413581d10431 0xb2e17882e083bf 0x32a170c4c506cd 0x1ce437842f1807a)) (q (w 0xb941d84301870a 0x8d40e58270863b 0xfcc09c83de863f 0x1a2c21b817b04e6) (w 0x6ea0bdc1d70072 0x97c0e441d7802a 0x13bc074c1df01d2 0xcf605f87988393))) (q (q (w 0x1a4c25081b70d71 0x4414141b78b6e 0x115a141c29b052a 0xec24e8003062a) (w 0x157c14a829b0022 0x13bc11381de8007 0xee16581c88023 0x1ada102c4790409)) (q (w 0x864263848d067a 0x8341f4422784ba 0x6ea14dc5fd0cde 0xa2c1ef4087810e) (w 0x135c10541bb82b6 0x16342c7857b0a9e 0x18942cb420b8b2a 0x58c2a784790986))))) (q (q (q (q (w 0x16542c6858f0af6 0xcdc177420b8416 0x98410542918522 0x7143a8848c84c3) (w 0xdc01a84eb09a2 0x58c2bd85450a9e 0x16342ca81d50246 0x164c3a1858b0b2e)) (q (w 0x98623c820b04c2 0x5d414a83d10f1d 0x17f426184f90ab6 0x58c2bd854f0a9a) (w 0x16342cb82f303aa 0xae413085930b2a 0x16bc282420b8416 0x13dc24282f303aa))) (q (q (w 0x174c3c342618ac2 0xae6091823104e2 0xe22165c2790921 0x57c10742ef868a) (w 0x135c0a081f8868b 0xae20a0c1e909a2 0xd743a742b983aa 0x4fc13d85ec86af)) (q (w 0xdae1b586d686cf 0x192a1b7c27907c9 0x864355437b86e2 0x8f611e835286ff) (w 0x3ee07d821f04ad 0x9a20bdc2f702f5 0x178439a42578466 0xcb41a4846486a7)))) (q (q (q (w 0x1a1a196c27307a2 0x103c39c438188f2 0xe1e1c3869b08de 0xf0a1c4c0930f3d) (w 0xd4423043cf86d2 0xf560f486f687a3 0x3fa1f2c3550759 0x4c400343e780ae)) (q (w 0x187418d43a18742 0x11ec1b543e98622 0x111c22282dc86d7 0xfde055871a85bb) (w 0x135c201c5a90f75 0x19aa20ac5370a5a 0x17a42014423824a 0x58c1e585428807))) (q (q (w 0x20c16d807a8863 0x10f60ea817485b7 0x99a22bc2330c61 0x75412b426782c6) (w 0x118e0e7821888bb 0xb961cb82e50af1 0x11920bec37502f9 0x402120c24107f6)) (q (w 0x4a4050446981b2 0x40412981068143 0x8e408f827084a7 0x11b614587b888d7) (w 0x1bb2238c379064d 0x17342a044758832 0x120e30a83ac88ff 0x10da0f7c1ef02bd))))))) (q (q (q (q (q (q (w 0x36c07f41cd839a 0x17e02f82cc890b 0x72142c03d0509 0xdc41a144878162) (w 0x1fe033807e8687 0xf02248c4790d5d 0x19b224ac2c10592 0xa3224ec5a10b52)) (q (w 0x272010c021058e 0x1cc204ec21d0346 0x6a4104421d8246 0x16420d4c15907b6) (w 0x2c4004428d8056 0xac42f242c7814a 0x9c413584650366 0xbc20d9c1970aa2))) (q (q (w 0x9f414a42b1818a 0xda41ba82aa85e3 0xdd606d811686d3 0xdca1b5c39b06d5) (w 0x11e420643738266 0x2de05b846c8737 0x19921b3c09b06cd 0x48c01d440d824a)) (q (w 0x100c1f9870c8077 0x16a413983190e0e 0x6ac12943198466 0x374155446d8e02) (w 0x41c0d280268943 0x69615e82bb04a6 0x672251c61f0de1 0xf3a0cec3a50252)))) (q (q (q (w 0xaf41e3439d873a 0xc4414f43cf8786 0x13442758170853f 0x89e35a822682e3) (w 0x11aa158c12f0561 0x7940d3446b83b2 0x48c11c8356834f 0x8e41ae853286af)) (q (w 0x19e42ba44a98246 0x113e133844d089e 0x18aa25fc3550f05 0x175a189c3950626) (w 0x2a412344c180ae 0xe2e092838a848f 0xd7411c81b30765 0x131612f818a8367))) (q (q (w 0xcca0e6c3fb0399 0xcf42478315862a 0x1aa41ca81b28993 0x48c0d944cb8246) (w 0xc2416b80068367 0xf4040807b0582 0xe7c3f3400780ce 0x15b412f879a873f)) (q (w 0x12e425b84a7013e 0x18620a4c0150292 0x121a0b8c4d702e2 0x7c40f744878192) (w 0x7c620a83ae83df 0x19521d7c2890555 0x4b412944158892 0x137e188837c894f))))) (q (q (q (q (w 0x197220ac41503f5 0x13e61fa85a10b52 0x3fa27dc1e90c59 0x16a405a42ef85de) (w 0x1bd205ac3f50b42 0x1eb406744fd8432 0xd2e0ec834a8a0b 0x120a283c0c10669)) (q (w 0x1232241c34d08a6 0x8640608509802a 0x1d440fc81fb0fba 0x134426b85dd0426) (w 0x7bc10a421383d2 0x6f42ab41ef8422 0x9e424e41bd88d6 0xcb427c421587ea))) (q (q (w 0xcb62d483f5093a 0x1412142c12f0509 0x127609786c30d7a 0x45a27cc61b0ca9) (w 0xf9a282c06b04c6 0x36428286510486 0x15c32843e7814e 0xa5207fc50501fe)) (q (w 0xc2a286c4f305ce 0x144e250810100a2 0x145e1ca834f0da5 0x13e2290c4eb0f25) (w 0x134c26b853f0b06 0xe3a0fcc23303f2 0xa941df83c7026a 0x58c21e42a58552)))) (q (q (q (w 0xe3e12e84c48553 0xf1e01586710b31 0xba617483970759 0xc4a1d6c3a70121) (w 0xe5c18e443d869a 0x2ae055858e863b 0x462262c2330915 0x18da07ac11b01ea)) (q (w 0x1ea08dc453069a 0x52204ec117013a 0x100c383819707fa 0x13ac26885a90926) (w 0x45e1d985370a5a 0x182409184490c65 0x9242c741498462 0x5360a6858e832f))) (q (q (w 0x163a103c2070b1d 0x8242c740b38166 0x9262d9858e8413 0x163a053c0a70b1d) (w 0x2bc2c740a38146 0x2ee05d858e815f 0x163a0a9c1530b1d 0x5642c7415582aa)) (q (w 0x56e0ad858e82b3 0x163a0c7c1f3031d 0x92c2c7424d849a 0x90e121858e8497) (w 0x163a122c2450b1d 0x1a3c2c7434d8b0a 0x13e634b858e87fb 0x163a291c5bd0b1d)))))) (q (q (q (q (q (w 0x1b6c2c745278e3e 0x14ce3df858e8a53 0x163a29cc6510b1d 0x942c7416b82d6) (w 0x2e605c858e804b 0x163a128c1f304a1 0xfdc2c741bb8376 0x15063c0858e87ef)) (q (w 0x163a129c1f304a5 0x7cc0d241a98352 0x11b60f9846c834b 0x163a0f9c1f3094d) (w 0xf9c2c7449d893a 0x3fe07f858e87cf 0x1ee2253c3050105 0xe0c15545438152))) (q (q (w 0x138c235437186e2 0x179413f80b48a8b 0xfd42d481110a7a 0x4460968200816b) (w 0x90a100c33708e1 0xa07fc0ff0a0a 0x112c2ba82b50372 0xbcc0e48333052a)) (q (w 0x145c2fe85a30b2e 0x14ac2c9812305ca 0x14bc307853709d6 0xbcc1d985310ac2) (w 0x164c1a481230b2e 0xaac12882d88007 0xdac1df8079081e 0x6e623d860108a2)))) (q (q (q (w 0x872128c0b10cad 0x16a420a427f888e 0x4b43ad42b58bd2 0x83c2268574877f) (w 0xac2cc420f8bfa 0xe661c78398882b 0x5e627284bd02f1 0x131411983190e49)) (q (w 0xd3c00b431986aa 0x3b400981fe802f 0x1b9a009c5b90bd2 0x56410440ed88fa) (w 0x149c028869882b3 0x16402181a48897 0x11361c186ac834b 0x10521f2c2f307c9))) (q (q (w 0xb0c177423f847e 0xa32153c2a70042 0x1cfc1f142918522 0xddc23d845106d6) (w 0x14740dc85228587 0x1144161840f026a 0xcdc36141b986ee 0x48c08f85930b0e)) (q (w 0x2b42c580a50012 0xa42161c28d0162 0x6e614683370372 0x181a148c1e90e05) (w 0x7da177c1e90462 0x13c0ca87170692 0xa8c2f285970992 0x1734176803b0ed6))))) (q (q (q (q (w 0xe5c1ca81fb09aa 0xa4412e825f03d2 0x168c11882ef04e2 0xcd4106867e8077) (w 0xee14885a30076 0xc742f2834f0625 0x1334295816505da 0x97c12e82ef0076)) (q (w 0x4bc003403b8522 0x70c0ec8587000f 0x23401d404f8b2e 0x2c405280090052) (w 0x2b42c5802b0bc6 0x6e42c982c3051a 0xaac19d81b68077 0x10ac23c86ef0922))) (q (q (w 0xbb418e8271009e 0x17a42fe85cd09c6 0x7ec12d84cd09aa 0x164c01d85950c66) (w 0x2340f482c30372 0x8c405880a50012 0x178c14680ad0b16 0xcdc34a403b8056)) (q (w 0x14407e832a809f 0x1240ed873d00f6 0xe140fe806b0416 0x2840044165851a) (w 0x594145832a83ef 0x1fb401d828d070a 0x101c1ef4165825e 0x196c32c820b003e)))) (q (q (q (w 0xc03682ff0c46 0x4bc0dc828d0132 0x14c0f5832a8007 0x101c21c83d883d7) (w 0x79c10584af0516 0xc141a382aa8523 0x20c34c8109021e 0xa4614881eb00f6)) (q (w 0x2720f5c1eb0fd9 0x78437e846f043e 0xcac145820b05a2 0x1b432c807b05ae) (w 0x276021812f051a 0x1964084810f068d 0xcac14382ab0612 0xa440f5809d025e))) (q (q (w 0x6e40b2858b0006 0xec146812f0086 0x82a001c7ed017a 0x114c1e8403b8092) (w 0x43e1538106813b 0x48617c81210765 0x1632048c12f0121 0x5542c64165830a)) (q (w 0x616051820682ab 0x14e20f5c4bf0829 0x82e14085270d92 0xa0600487ed0ae1) (w 0x18fa020c0410b19 0x2b4100429182c6 0xa9e204843e8403 0x10920c1c1830b19)))))))) (q (q (q (q (q (q (q (w 0x5404342c380ce 0xaee15d8026810f 0x29e06c80a70205 0x91a081c1330d99) (w 0x11f41cf42478266 0xb5e021854285a3 0xad2177c6a70829 0x25400942b58466)) (q (w 0xc4e1a685e28027 0xd2a19dc6cb0829 0x4ac07f42f985f2 0xd2e0f4837e81ff) (w 0xc0c1b7845b03e9 0x5cc2c6802f0796 0xa7c28d854b09ee 0xccc28c85a107ae))) (q (q (w 0xbe13c84150622 0x16320b9c1e10b19 0x53c2c641e183c6 0x5360a6858c829f) (w 0x16320f1c3eb0b19 0x7742c641e783ce 0x76e0ed858c83bb 0x1632024c0490b19)) (q (w 0x1142c64047808e 0xfe01f858c808b 0x16320a9c1530b19 0x55c2c6415182a2) (w 0x5fe0bf858c82af 0xfc20c0c1810b19 0x5440c0416f82de 0x114041418183c2)))) (q (q (q (w 0x129a0fac05302e6 0x7740c8429f83ce 0x67c23741dd83c2 0x77a0cfc5930b2e) (w 0x16043dd43038c0e 0xd3628a85f909ae 0xdae277833d0695 0x119422983f90a02)) (q (w 0x11aa1bfc23308c2 0x70c0bf417982f2 0xf462fd84fa873f 0x36406d806f0011) (w 0xa74037c1150232 0xabe157852481b7 0x1aca0c1c1570305 0xfbc0ee43d7807e))) (q (q (w 0x110a0eec43b087e 0x7860f1840903c2 0xfba152c2fb0549 0xbec2108441054e) (w 0x1040238008854f 0xf6600a839885f7 0xaaa0a6c14d02d5 0x234087416b8e16)) (q (w 0x843928323044a 0x43e1aa85c704e6 0x20402c80690555 0xaaa034c2fd00fe) (w 0x53429c407f80da 0x96c23a829a829b 0x14041fc84648647 0xe7a04ec7a7013a))))) (q (q (q (q (w 0xafc184439f82ba 0x15c04182db035a 0x30e06182fa857f 0x5cc04143df81a6) (w 0x1ab21f1c12b00ae 0x65c0ac43eb8266 0x65e1ac85fe82b3 0x3fe1d280dd01fd)) (q (w 0xcc21f7c0670011 0x1e3c10d8465055e 0x18f41fd844708a6 0x80a10dc1d5046e) (w 0x117c281423780da 0xe3c3ab40018002 0x8f60f4823c855f 0x5ae225804302d5))) (q (q (w 0x220b8c23302e1 0xfaa01fc03f008a 0x4cc3854045815a 0x4cc03f80808267) (w 0x1240f3807f8256 0xe3e17f82aa8663 0x79c03fc70b00fe 0x45406c82fa87d7)) (q (w 0x14402b80da87e3 0xfae09583ea81b7 0x161a203c1e30b29 0xcc617182f50662) (w 0x67a212c01309c5 0xec411285310ac2 0x165c17983a904da 0x2401182be833f)))) (q (q (q (w 0x4141eb80d9007e 0x93c0c6812b03fa 0x22011c05702e6 0x4dc16d806900a2) (w 0x1641554069807e 0x4dc17e80690106 0xefc155403f807e 0x1a609682d108fa)) (q (w 0xaaa082c1db0fa5 0x40c004412d8d32 0x12140c841038562 0x7da09bc1050c3e) (w 0xb6c18481a5057a 0x1d7c0b980db07c6 0x96418c8594831b 0x6662b08198834b))) (q (q (w 0x9aa0edc5a90139 0x13ac249840307b2 0x184c1d985370a5a 0x104c16641f78466) (w 0xfc2c3406180c2 0xfe2cb81c303b2 0x812127c49904e1 0x8161c2849105a6)) (q (w 0x16a42d1839108c1 0xaf63c6852d0a56 0x12400382c70195 0xb3617d80ca857f) (w 0x18e207841100c5 0x14b42c082e90139 0xd540f587250bf2 0x4fc20184f285a3)))))) (q (q (q (q (q (w 0x1dac276833d0506 0xba63f6806e8507 0xa0605083730501 0x46408a82470585) (w 0x1161b88044848f 0xb0e1c585cf0845 0xdc20d7c043035d 0x1c2c0964319871a)) (q (w 0x2b41a1825303ca 0x7f61c281fc825b 0x4b61d483190259 0x8c409181d90c19) (w 0x87c1a3431983d2 0x1e437781910556 0xd04248869b0e4e 0x148429b407988f2))) (q (q (w 0xd2404c87370dde 0x12221a1c47900f2 0x3ac3b580770066 0x127c2e6812105da) (w 0x23c04a84e709d2 0x165c0ec831904e2 0xe4c11881230686 0x2541cc403385ea)) (q (w 0x124c201804d0e3a 0x14b422a85e509d6 0x185c0e781c70a6e 0x16641ae84a90e6e) (w 0xe5411881230066 0xa72019c2f5072e 0x19c003811902e6 0x7d40c84007825e)))) (q (q (q (w 0xa1c155830901c6 0x46408a806b0656 0xc22026c12f0122 0x53c16d8027050e) (w 0x1de0b981f500a6 0xa7404880990099 0xb1c024812f00ee 0xcc2c38003000e)) (q (w 0x16441d480e70726 0x16c041404d847e 0xaac0d080fd02e6 0x37c070832b0322) (w 0x46408a809900d6 0x20e024812f0122 0x9cc04a8075052d 0xd243b5832b0912))) (q (q (w 0x183c2e683b305da 0x138c27284e90bd2 0x96c37a826b0182 0x13400480850106) (w 0x165c1798007058e 0x8c409180e70752 0x161c001839303d2 0x1e11f85910066)) (q (w 0x1b400dc01b0735 0x1e404c826505fe 0x1c0f384790922 0x161c097839301ce) (w 0x1e11f85910066 0x48c179835703ed 0x15414f404d86ba 0x6b41f985aa80ab))))) (q (q (q (q (w 0x7d4029814f05c6 0x1ac071819080a7 0x24408c81150556 0x16ec0784075825e) (w 0x1ec171804b0766 0x20e06a81090d76 0x20c28282230321 0x154029829d00ea)) (q (w 0x16641ae8049025e 0x12b4135405383ce 0x12c12d80d501e2 0x19c1eb81190226) (w 0xaac02d829e8097 0x1ac06f80e10322 0x4bc0488119022a 0x9dc3b040558092))) (q (q (w 0x12242f485a10ed6 0x111406084e3012a 0x1bd413581490326 0x15412d829d0c12) (w 0x1fb40258009010a 0x1342cb81e700a6 0x1c2cc818f06ba 0xe4c0198587025e)) (q (w 0x7a4118812301ce 0x3ca003c23f0b22 0x7fc15080d7069e 0x2543a38013096e) (w 0x9740e8848d098e 0x6fc28384ab04be 0x168c0ef870f04e2 0x14ac27584d70962)))) (q (q (q (w 0xbcc1d885370a5a 0x4e0f482310246 0x264314825b0ddd 0x124416980790692) (w 0x84c3b0403388f2 0x304106819509ae 0x1a8c0f88537017e 0xd7435486c70c52)) (q (w 0x4c2cb80330b32 0x7a41188123000e 0xaa2003c23f0b22 0x173417684050276) (w 0x13a4254824f097a 0x143c15c81d509ca 0x7a4118812305e6 0x1b40f2801a8027))) (q (q (w 0x264097826505fe 0x12441a180790b0e 0x99a00dc59108f2 0x10940e2404b83d2) (w 0xab43b584ef067a 0x32c0d780e10556 0x45403380d5058e 0x8c409180910232)) (q (w 0x4bc1cb83950726 0x4fc0af404d817a 0x115c267819308aa 0x13412d829d0c12) (w 0x10342c3804b017e 0x165c00d859906ba 0xe4c1ca83970026 0x7a4118812301ce))))))) (q (q (q (q (q (q (w 0x4e003823f0b22 0x2fc12f813f0281 0x18a40f884550a6e 0xd7410e86a90d8e) (w 0x9b42cb80330b32 0x8fc2c880070026 0x18aa003c2310246 0x4e091835d04fe)) (q (w 0x161c15580030759 0x9c427781d9055a 0xa5200dc12903be 0x17341d982e10566) (w 0xbcc27284e90c1e 0xce1cb83950b2e 0x1403984270525 0x18c155830d0d0a))) (q (q (w 0xc041c382810356 0x6c112859d020e 0xe5409483a90066 0xe140158459072e) (w 0x2b42cb8393036a 0x16003858b051a 0xa7413181ab0945 0xa341c280ad000a)) (q (w 0x16003858b0252 0x138429581970021 0x2f437a866f04be 0x4a40f481c10232) (w 0xe4c003858b0b2e 0x10641198397072a 0xea4240839308ee 0xb2c3b0401b8b32)))) (q (q (q (w 0xb405f80870bd2 0xf54319819309c6 0xa7438e84cf08ae 0x1664119801b04b6) (w 0x165c0f48007000a 0x2b406d8136800b 0xa341c280030046 0x642016c0490252)) (q (w 0x1fb403b8051020a 0x12409483750232 0x120423b81c1015a 0x14643e083888067) (w 0xb5c139810f05a2 0x91c2ca87ed02ae 0xce4188837d098a 0x8cc09480330b22))) (q (q (w 0x162c2cb802d0b32 0x632025c3a9000e 0x5cc1eb807b021a 0x12c026c29d00ae) (w 0xeac2c38049005a 0xea41c98005024a 0x16003858b0252 0xc04246800b00c5)) (q (w 0x8bc2ce8219020e 0x161c17c83b5044a 0x141c0df85970252 0x162c14680ad070a) (w 0x16409b4053800e 0xb4011805585a6 0xe1405680530092 0x162c09483a9051a))))) (q (q (q (q (w 0x77a029c005000e 0x8cc27d86190a12 0x6fc28380530b32 0x14ac27584d70b46) (w 0x165c17983b10a6e 0x2b402a4053800a 0xa341c2802d0046 0x1642011c0490252)) (q (w 0x1664019804b06aa 0x14c09285870046 0x1341d480070b16 0x161c01180490252) (w 0x1c2c58053024a 0x68c085402d8752 0xe0c022810104a6 0xce02c8129015a))) (q (q (w 0x24c26b80c10ec1 0x14dc29682bd0e5a 0xf941be8355098a 0xe9c01985910622) (w 0x1664119802d05a6 0x4942c380490046 0xea40f4800500a6 0x162cb80070b16)) (q (w 0x4432382b309e9 0x1be42ce825f07e6 0x165c0ea82f30846 0xe140cf8397072a) (w 0x14003858b051a 0x9840bd85948023 0x139c30784bd0ac2 0x1401c801109ca)))) (q (q (q (w 0xc08140118b2e 0xe4c05080110b0e 0xa340568385033e 0x4600280070b16) (w 0x40c131806b0cc1 0x4942c3800303fa 0xa3405681290022 0x7ba008c0070b16)) (q (w 0x140412d85a7067a 0x13841fc83fb027e 0x14d41ca83970036 0xbcc136850f049e) (w 0x8cc2cb800503aa 0x6e0f480110b32 0x1cb412f800106fd 0x130c26b81710b52))) (q (q (w 0x8cc0ea85670aba 0xa0c1a5400183d2 0x1e3c0e683f909de 0xe541cb83ab0002) (w 0xd8c11981d505e6 0x6fc006848c8003 0xa3c11e84fb0432 0x134426b81710b46)) (q (w 0x7a40ea85670ab6 0x13ec0438618801b 0x141c2d385e90422 0x117428f84e109c6) (w 0x8e0f4823302e2 0xfe4011825d061d 0x343c78735039a 0x1c18b80010906)))))) (q (q (q (q (q (w 0x166411981d505e6 0x6c2cb80050022 0x1602187ec8003 0x1314046872901a6) (w 0x164419c800d86aa 0x6c09285870002 0x1c2c583a90252 0xa32000c0110b32)) (q (w 0x118c1384011840a 0x27a00dc2330e3a 0x186400a833d062a 0x138c2d185e909f6) (w 0x13bc252801b09c2 0xe5c1ca82330ed6 0x8cc1ac8116802b 0x8e02483ea8037))) (q (q (w 0x18640df850703ad 0x14ac26b85a309f6 0x161c00a83b10a6e 0xdec198801b0046) (w 0x4003858b062e 0x96420340158466 0xbba00dc001034a 0x1f043cb83890ed6)) (q (w 0x131400d85190a5a 0x542c8831106aa 0x4fc1b5876a802b 0x103429a83590276) (w 0xe5411981e903a6 0x21c27e401b872e 0xa3c11e84fb0c32 0x138427185a70bd2)))) (q (q (q (w 0x8e11981e90ece 0x19a4260825b05d1 0x14dc17f806d02e2 0x13bc15687970556) (w 0xe541cb801b0b0e 0x8c1bd81290726 0x442cc8015062e 0x6e003858b0002)) (q (w 0x2f402c84690205 0xb3c17282ab06e2 0x124a016c0ad0252 0x7c429680c1010e) (w 0x13bc1ac87970d8e 0xb0c08d8587005a 0xc5c1bd80230036 0x442cc80150466))) (q (q (w 0x6e003858b0002 0x161c0698005019d 0xd54262840d011a 0x5400d85910672) (w 0x442cc82330252 0x4003858b0752 0x69c34c8370800b 0x36c08183d30142)) (q (w 0x1440964011815a 0x4942c3811d0086 0x1c2c58001040a 0x1641c18100802b) (w 0x2400880d905a6 0x2b415880150fda 0x47400080070b16 0x600281250b0e))))) (q (q (w 0x164419c800d0829 0x47409285870002 0xdfa000c3a9000a 0x1611982710476) (w 0x1cfc19282fd0615 0x12003c3770792 0x96c3198613012a 0xb3c16c811f03b2)) (q (w 0xaac1a485990b0e 0xf0c301800705fa 0x165c0f4839d079e 0xcdc1d181310462) (w 0x42c9823f0b22 0xb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,794677),(1,16979779729),(2,140753594916893),(9,68725987065885),(11,29319882571365127322697757),(14,972894627433619589),(16,14228693133),(18,1044961021859758132),(21,2072661),(23,6778691606),(29,1139536064345677961),(31,72543851193581960008441896),(32,9195020328),(35,9195003944),(36,9731907624),(39,139103322153108),(47,71334740861516989099909253),(48,69219120677191388044304541),(50,3320796782121629966342),(52,8892344075504718659741),(55,67102393526067036201074820),(63,72845824204919051025260680),(68,235846989152275),(69,86321730322579),(76,139103053717710),(78,119697676230356389088313404),(80,122060555919507),(81,10000425012),(83,8117414157133615882292),(85,10537312308),(87,10000310324),(89,14295408692),(90,8458074323888448941119745254866988),(91,69218862224589580804358277),(92,139102516387892),(93,117107988668468),(97,10134560808),(104,116561924366471),(109,8191075030989150494861),(114,8191345246967061201044),(116,1819630178901688349),(118,132506252337342),(119,4612194980716792684626),(122,8191210138977971642510),(123,1157539463980785799),(125,1135028614817218715),(127,986374639990218804),(130,6457081081462711713832),(136,8302034736750716412046),(141,4612122919274396745760),(153,8892253978219175354504),(160,1072074210048494566122339844100),(166,95668048134184),(168,125905692565544),(169,90718635196456),(170,125905154768936),(171,125905155432488),(172,1031419432960950324),(173,125905155432500),(176,45083332517895),(178,1044931881580167208),(180,5503336455),(181,596752991886696865998935466036),(183,16108036137),(188,37783101043313144720760849),(190,77380144799408472895103136),(191,792724804889280552),(192,72846340952451042572828712),(193,8560320665784492793896),(194,11007057972),(197,213858904293420),(204,1914091971422060589),(205,27716788265),(206,120409275211926),(207,76473413518625926528966688),(212,1044961019242381364),(215,9799082121),(216,1477234008655208465),(217,940940827135494306750597283869),(219,13208373215465682092108),(220,2072801),(221,1062975420436095028),(222,563012082606514193),(228,96718234938697844852523037),(237,126045127079143550961172540),(238,77380144857966264173854906),(240,9445818459157528158248),(241,132506789388328),(245,186923486978116),(246,121502813560873),(249,623989789994527079329942306869),(252,4612172462716038299684),(256,15101239453),(257,123709890871453),(259,11007066164),(260,103365100077108),(261,72845455197978332723478580),(263,1860157074567405606),(266,15385147569556373020732),(267,45084137799702),(268,27112497196),(269,7708226876624318573011040540631062),(272,22884630566),(275,11437265079967189975044),(277,208915598770235),(278,14020088505352482938909),(283,1013431422730510479),(287,5704687645),(288,14020088508101261893661),(289,103915527053364),(290,139100905914420),(292,6936696433976699617332),(293,139100905906228),(294,139100905775156),(295,4169450593402606714912),(296,1031445275444158597),(297,623988277066311086771828523061),(298,534854477731978015660608815121),(299,1441220604396478512),(306,140753663287468),(307,3355779094),(315,1603350193599430733),(322,114358941220999),(326,2072788),(328,43983686672392),(333,27716862015),(334,1564844),(337,224306412503116),(338,633901471333094497890808266959),(339,77380144799403522609487913),(340,162735304548388),(343,3689632570108690079748),(346,1878069771338424340),(347,140753663287471),(349,63173937978606307440132229),(351,4868332966395794621165156785332264),(354,1769967985911013454),(355,14295408774),(358,720658413684670504),(361,1827020),(363,882795697455374469),(364,140751515803838),(366,554002134573219925),(376,180326685605893),(381,9799016488),(382,123709689569425),(385,122105677015483323060060180),(387,1153045214430691485),(393,1531305795311517748),(398,193520556695584),(399,1441176622521909277),(401,227066332848191),(406,1032507282617245916113484423228),(413,436900846606188582),(414,26642407428),(415,14020088496555383365692),(416,140753663410351),(418,767541564847187313913348898820),(421,14905239456675239657494),(422,12581242458804897357860),(425,508967237542346790),(427,563012082607071261),(434,186923755413524),(435,3136315816840482070533),(436,123709890928846),(439,195720318328917),(442,8191210155471317213326),(445,14698586269),(448,139104396026044),(452,1787975784867209222),(455,1085487370991141009),(460,3689632565710375133188),(462,9445746396066469290144),(463,738665108968112167),(464,123708950937735),(471,1031444175261311109),(479,9445818456959444689053),(483,186922681212948),(488,4612068869480254971924),(489,999901932352151702),(495,972865490576900136),(499,8191075030988949168180),(500,50583239786564),(503,80274080784516),(504,67102393472022190935318568),(507,1013396237888585780),(510,125904014581812),(517,20737310742),(522,1015893),(534,1085491219885859020),(535,1819516375757365292),(536,486444288314777636),(538,1711436586065502237),(542,68725987041312),(550,64382863906313925882445969),(551,335894),(563,8782530965129594421658007711662086),(565,1441220607818833937),(566,623994324093756107127457480757),(575,2924897),(579,117108122919045),(581,4612100396326377136148),(582,222652312633348),(583,224851335888900),(584,139104395894989),(586,8302034751047588905101),(587,562996686222671901),(589,227053312294950),(590,118757189099572),(592,113263389155483),(596,563003285104361501),(609,3547433),(610,563000536660877332),(611,217707194990636),(613,114860940812438269866917917),(616,3547447),(619,3547445),(620,1400645875143065608),(623,563012082607071317),(629,3547457),(635,3481929),(636,139104395567156),(637,169333179719700),(639,125907236061293),(646,228706002526276),(649,4868323061667661521313334088073349),(658,432397797070323788),(659,1085464827512627252),(660,1139543211775852596),(665,1139543211775262772),(668,95669055627316),(669,3514711),(670,37782363340203724858834988),(671,3481957),(672,14295728180),(674,1873566172046401553),(676,4169459615997574381606),(688,3481969),(689,508960090515800146),(692,1860053722890649650),(694,20804255763),(698,24025776169),(701,24025800745),(708,10805313564),(721,3383639),(723,3383607),(724,3416445),(726,131401304367238),(728,50583239311380),(730,123709554868360),(739,3416405),(742,3514721),(748,7010550964266418225297),(750,170428463489062),(753,9999908916),(754,3320765255823988736044),(755,972863841108107399),(756,3416373),(757,2793781),(764,3514709),(766,3383655),(772,563017030140674077),(775,3449161),(776,1932097572630560800),(779,37783433305410893599178784),(797,1531332181376016466),(800,1531279404817883218),(802,15385147558010427047996),(803,34156139337732942207516704),(806,59380406452232),(809,1531332180906229780),(838,132506252443793),(840,1711436584052023325),(841,24025800742),(846,222105241526313),(847,1026939476591673476),(850,13577366650332836921392),(856,8892267488468502978700),(878,1153043562142892182),(879,8892344075504718184593),(881,8301967182757513920662),(884,132506252411088),(886,140753462108350),(899,1711436585126035509),(903,1441205211233746973),(904,1013428673951482004),(907,139104396026076),(919,1603336999258464292),(933,55531511914537),(938,732948758531360015135107252228),(943,10537312390),(944,6247229764068414440926157362839558),(948,180326417162308),(949,217709812637772),(951,3320796782121629925382),(952,170428463489065),(955,972894628239032467),(962,972894628239089814),(968,1441214007326769193),(971,1585335794821341216),(979,1783494178157273166),(980,1860055372158091323),(990,53175367061161308051770947012514693126),(992,22951903239),(993,9445813951707194065046),(1014,1237124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2748104,get4 s2748104 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2748104 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x161c03384730231 0x13ec2f484e308d6 0x1664066808d058e 0x1fb409883a308f6) (w 0x42c9833704a2 0x1fb41458328800f 0x8ac217400d819a 0x2242c18437091a)) (q (w 0xa426a84d70aba 0x23416384fb056a 0xbf41a380d5064e 0xe8c09883c105c6) (w 0x7e40a28143066e 0x89a008c1e907ea 0x70c27d8269011e 0x20427584d109ae))) (q (q (w 0xeec383806d0b06 0x124008834906d2 0x7e42c38143028a 0x7a42ca83f5037a) (w 0x164409882310b2e 0x1423d8599047e 0x4600085930b16 0x1c3f6877705f5)) (q (w 0x164c19b813104a2 0x30c06740078002 0xda41d082c7001a 0xcdc0028011000e) (w 0x4c42cb823f0b22 0x1e00085930b16 0x342c382550b29 0x166417d82fd0466)))) (q (q (q (w 0xe8c23d80a10782 0x4d42cb837b060e 0x42c98379066e 0xcca006c007015a) (w 0x97c12e84c7067a 0xe7c12b40118622 0xc8413d80110bba 0x169c2d185f909c6)) (q (w 0x13542f4819302a2 0x31c27d87c3099a 0x4620a8311011a 0x17a42b687c10ec1) (w 0x138427185a70b46 0x5611981e904ae 0x96c37682d90851 0x64c06e803f002a))) (q (q (w 0xc4436e87c301ca 0x10541d183c50142 0x1c09a800d0b22 0x6e1e680010b26) (w 0x7ec3e080930f79 0x169c2f4853b09c2 0x7a410884db09ba 0x8e20a82330622)) (q (w 0xb6428982c10575 0x1fb40ab802304b6 0xf34008801b017a 0x28417d8135078a) (w 0x164400085930746 0xa52008c007001a 0x165413c821509e6 0x165c1e282e30022))))) (q (q (q (q (w 0x164c1d18007026a 0x164420a82330002 0x160c04e4011801a 0x8c060833d08ce) (w 0x6e20a823303d2 0xfc24681930695 0x4440b48191017a 0x109c16f83750232)) (q (w 0x26c00d825b0dda 0x122c07782cf0126 0x441a4820306da 0x1c09a859703d2) (w 0x42c983a30622 0x342c884150466 0x138c0ec82568023 0x13ec07b85e90b0e))) (q (q (w 0x164c1de808d0ebe 0x17c250402d8002 0x644010806f0dc6 0x540c981f3053a) (w 0x11b407280dd007e 0x8c05e83d3005a 0xc4414681350b2e 0x441dc80a1077a)) (q (w 0x105400085930746 0x56003800d0b22 0xaac2fc865300c1 0x1bc0ce807109aa) (w 0x1d7c06380f509f6 0xc4409a808d0152 0x42c983a3082a 0x14f41a6863a8047)))) (q (q (q (w 0x1740c98399004e 0x240c8800b02ae 0x8cc16780710dc6 0x97412f825b079a) (w 0x17c030806e804f 0x131c1c483d0805b 0x94c00481930052 0xb41398021075e)) (q (w 0x67408c80270556 0x28417d831107a6 0x11b412e825f0746 0xf3400a825b0046) (w 0x4d42c88415077a 0x42c980110772 0x46006828d000e 0xd442d185250669))) (q (q (w 0x13ec26284cd06be 0x76c28c4021882a 0x7a40b483330712 0x84011c4150622) (w 0x8cc0008597059e 0x860068591082a 0x1054188840b09f5 0x106c0cc84c6804f)) (q (w 0x8c1c4851b05ce 0x2f401381690666 0x5412f825d0022 0xc442cb81e9079a) (w 0x342c884150466 0xe2419e80268023 0x7e43d387c1028a 0xfd407785190a1a)))))) (q (q (q (q (q (w 0x7a42ca8279042a 0x105411983110b2e 0x95c1fd8218802b 0x49c16a81d90866) (w 0x1dbc2598303065e 0x9c05f833d091a 0x17e4271832104f6 0x17a41a885a30ac2)) (q (w 0xa426684d309aa 0x2343af84fb098a 0xc4407381e90002 0xaea014c4150466) (w 0x55c0108513092a 0xa406680bd0fda 0x2841e082fb05c6 0xe8c00381350b2e))) (q (q (w 0x5400880010b26 0x332010c00d0b22 0x2f4011402d87e2 0x26c00d825b005a) (w 0x122c167808d0126 0x4401083490406 0x8cc1d18015079a 0x165c0068591082a)) (q (w 0x42c98007026a 0x5f41ce842c800f 0x4c419b847d0dd2 0x42c98007001b) (w 0x5b406883e08023 0x78c0c081510812 0x13ec2f58364802b 0x374072401b882a)))) (q (q (q (w 0x15a2010c3a300d2 0x77428583f305ba 0x80c1db86410842 0x6c04680210692) (w 0x64400a85950796 0xd042c4831107a6 0x1c23e83a3077e 0x125c2c580010b26)) (q (w 0x442c8841503d2 0x16540f18182802b 0x1fb4062802f02da 0xe8c1a08015017a) (w 0x1644000859308fa 0x193200ac0070022 0x7742ca83f304f2 0xedc0c885ad03c2))) (q (q (w 0x36405083d30226 0xbec02080490192 0x162c2c480150062 0xe8c1a081e9092e) (w 0x442c8841508fa 0x5600380010b26 0x5418382a50405 0x125c2c5847d0746)) (q (w 0x442c8828d082a 0x1c0f480010b26 0x3e40388112800f 0x17a42a285868023) (w 0x23405284fb035e 0x4c42da8599019e 0xcdc2cb800508f6 0x1e12002c0010b26))))) (q (q (q (q (w 0xcdc002858b026a 0x1e9a002c0010b26 0x131401382e7067a 0xc441b3808d0052) (w 0x7a400384970b16 0xbdc1484015882a 0xc40ea85870037 0x4d42cb80150196)) (q (w 0x7a400384970b16 0x164c0028591082a 0x8dc08940218002 0x840d780d90142) (w 0x4d41d180150196 0x164420a84970b16 0x7a40008593000a 0x7406940058b2e))) (q (q (w 0x1409887ed0162 0x560008593066e 0x147c2b385830435 0xd2c0c481870282) (w 0x5840138093091a 0xc4420a83670466 0x2f40ea80150b22 0x40038597000a)) (q (w 0x342c9400583d2 0xa4200ac0050002 0xb8c00ec03903a6 0x11f434683c50b0e) (w 0x443af40218746 0x7a413380068023 0x58c26c87708047 0xa9a013c25b000e)))) (q (q (q (w 0x32c01880270386 0xd041e981910022 0x80c076847d0746 0x125c2c581350042) (w 0x164420a81e9000e 0x140008593002a 0x405e80228003 0x1605e802e8003)) (q (w 0xa52003c3950235 0x461758359067e 0x1c5c12282b70131 0x81a00ac4790702) (w 0x8e00080b302aa 0x36a00ac0010029 0x1134083800305a6 0x4bc0598385049a))) (q (q (w 0x8a400b40038002 0x48c1278647046a 0x4640dd87ec802f 0x92c122829d00d6) (w 0x4bc0cf839308de 0x4001858b0246 0xc7c15782a8804f 0x14dc27584c304de)) (q (w 0xfcc01383490766 0xc2c58123002e 0xe420d841d0b0e 0x58c1488353006e) (w 0x8c17981d5079a 0xe00080150b2e 0x2cc001804f0b25 0x2da001c5990002))))))) (q (q (q (q (q (q (w 0xe3a00ac00102b6 0x2401e820b0266 0x149c0b587ed0116 0x41bd81290166) (w 0x7617a801c802f 0x1384013c5a7041d 0x185a014c1630e1e 0x107c2228555058a)) (q (w 0x10f42fe829b0aea 0xc7c00885e4805b 0xb4270857709e2 0xe5c014825f04ba) (w 0x48c1ae8013087a 0x161c00b858b0472 0xc008c42b003a 0x1fb406540178b26))) (q (q (w 0xa442c38031002a 0x162c09480b3003a 0xc2c982f30952 0x5c000859703aa) (w 0x5e0ea8178802b 0x58c00b849d0b0d 0x342cb83370006 0x405982010b16)) (q (w 0xa62001c023002a 0x12ec01b81770032 0x112424d401589e2 0x8e4304826b09c2) (w 0x78c01240178246 0x66000800302aa 0x56429c829d0bb1 0x5ac00487ed01b2)))) (q (q (q (w 0x2ac29380ff0bce 0x7aa011c0010252 0xe5c3b7802d0a16 0x113c19d80c1017e) (w 0x97c20a800706aa 0x162c0918239002e 0xce400e85870046 0xea4215801902c6)) (q (w 0x1e0018591082a 0xcf42d8808d040d 0x158c13d82750ed6 0xc440aa82f307d2) (w 0x165c2c8841506aa 0x19200bc0010006 0xfa41cb8395006a 0xc442b18291089e))) (q (q (w 0x754179841506aa 0x16440038597002e 0xc2c840078006 0x760008206802f) (w 0x922011c0010411 0x405140258002 0xb600080ae8053 0x51a018c0010175)) (q (w 0x40a540338002 0xde000815a806b 0x90a01ec0010bc5 0x4122403f8002) (w 0x11600083128087 0x13e2025c00107f9 0x4293404d8002 0x1460008754809f))))) (q (q (q (q (w 0x14ca029c0010a51 0x429c40558002 0x16e00080b880af 0x150202ec00107ed) (w 0x40d4405f8002 0x18e00080b280c3 0xf9a032c0010155 0x40aa40698002)) (q (w 0x1c6000815280df 0x612039c001014d 0x40a640758002 0x1e6000815880ef) (w 0x5a000c00101fd 0x1c2c9407b882a 0xd0403c80568103 0x15e032847d0746))) (q (q (w 0x8b2013c163004d 0x154c0e5869d0802 0x3ec14e811480f3 0x4e401a80230326) (w 0x161c36f807902ea 0x15dc25d80510072 0x9d424684b9004e 0xf1c18d8045012e)) (q (w 0x58c22c83cd0442 0x30405e83610622 0x113c1d18131017e 0x4e410f8022804f) (w 0x1a740c981750322 0x54022848d0432 0xc8c08a84bb0a16 0xd04013825b04ba)))) (q (q (q (w 0x30405f81310746 0x162c23e844f017a 0x204188816300ae 0x165c00b807b0032) (w 0x1bc032801c802b 0x119413984fe802f 0xd8427185a90c8a 0x2f402280ca8033)) (q (w 0x5fc0ae82170442 0xfba011c2690386 0x9e0658119005a 0x9c3f6802d0095) (w 0x161c024802304b6 0xe8c098801908d6 0x1d400b858b0472 0x1054188806f002a))) (q (q (w 0xc00385910b26 0x6601c801a802f 0x1b401b83af05ad 0x6bc142807d0012) (w 0x403482fd01b6 0x2f41d180190b0e 0x4d403281d5089e 0x1c2c98015002e)) (q (w 0x9ec22483448037 0x15b421a86910482 0x138c2d385a90c8a 0x8e41b0879109c2) (w 0x1840c84023882a 0x64c20b402781be 0xf741ed84c70512 0x10ac0058037067a)))))) (q (q (q (q (q (w 0xa4013400b802a 0x19c035800b0012 0x2f42c381150232 0xac227801902de) (w 0x96c09883a303aa 0x162c011825d04be 0x5c2c8842b0036 0xc0038593002a)) (q (w 0xc4038801c8007 0x9dc23f8796800f 0x5600185948017 0x1c4200bc3df019d) (w 0x18c00b401980ca 0x1a7a00dc131066e 0x4c406980cf090e 0x76001833700c6))) (q (q (w 0x8e0c584b50065 0x9e02a849105a5 0x4140b2801f0fd9 0x161c097803b057e) (w 0x16c00e81c303b2 0xc18b803d004e 0x9cc1a4832a803f 0x183c2e682950766)) (q (w 0x9c417984e509d2 0x17c1128043003e 0x48c013859707da 0x7402d85930b16) (w 0xc2cc8317007a 0x7420a8590803b 0xaac1d28052803b 0x11e402682650132)))) (q (q (q (w 0x6c2c9401f8922 0x6400285908037 0xe5c00940058402 0x19404582cc8033) (w 0x1c3f640278252 0x4a400b8339004e 0x282003c0650752 0x1dc00486dd0772)) (q (w 0x17402380410746 0x142c8802f017a 0x1c2c98201026a 0x17340d94005802a) (w 0x151c2a684eb0b52 0xe5400581b70a9e 0x4c091801906ae 0x142c5801b0796))) (q (q (w 0x8a003c015003a 0xdbc0b3800f07fe 0x14fc34982990e5e 0x14442fe87a909ee) (w 0x9e41b0831b0a16 0x162c00385910622 0x5400e83cb000a 0x14bc3078768800b)) (q (w 0x724246831d04fa 0x2fc060812301d2 0x123a003c34f06b6 0x173418e82a305e2) (w 0x1c27284e90c1e 0x48c179835b069e 0x1fa003c0bf0182 0x164a004c12b009e))))) (q (q (q (q (w 0x1400f85990022 0x1642005c5970b22 0x2e2cb800b001a 0x113c2a680070c21) (w 0x48c00282f30af6 0x164c00a805b0b16 0x156a003c5990016 0x7542ca86a50336)) (q (w 0x2c2c982f3000e 0x1e2c88003000a 0x15ea006c1b90b31 0x8e4196800f8a8e) (w 0x18c19b82010b16 0x1c005800d002a 0x1ca003c0050b22 0x22005c0250592))) (q (q (w 0x60328001035e 0x16400586b1007d 0x403482d3060a 0x132c20a4001825e) (w 0x42c54009800e 0x1da40d885870012 0x13ac27b852d0b02 0x14442e385f90b2e)) (q (w 0x10540f584df0a2a 0x142c9859504f2 0x3a000c003000e 0x106c218813d016a) (w 0xf2c0b18549083a 0x26003800507ea 0x2411587a90aed 0xfd40ea83110796)))) (q (q (w 0x82004c007000a 0x42ca813503da 0x60018007000a 0x1c2ca80090829) (w 0x600085970006 0x42c583610e95 0x140038595082a 0x6)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h58 h59 h64 h76 h79 h92 h100 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u27 := (R (R (R Z4062 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have good : Claims4 f s2748104 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1331,(R Z2776 u53 53),(R u1 Z3 1)⟩,⟨Z404,Z1732,(R (R Z3316 u96 96) u124 124),Z404⟩,⟨Z719,Z2051,Z3665,Z719⟩,⟨Z1038,Z2372,Z3878,Z1038⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1487 85),(R u127 Z2840 127),(R u65 Z68 65)⟩,⟨(R u76 Z486 76),(R u37 Z1879 37),Z3408,(R u76 Z486 76)⟩,⟨Z792,(R (R Z2141 u44 44) u58 58),Z3746,Z792⟩,⟨(R u21 Z1086 21),(R u79 Z2417 79),(R u21 Z1086 21),(R u21 Z1086 21)⟩⟩,⟨⟨(R u76 Z175 76),Z1520,Z2910,(R u76 Z175 76)⟩,⟨(R u43 (R u27 Z532 27) 43),(R u101 Z1935 101),Z3514,(R u43 (R u27 Z532 27) 43)⟩,⟨Z898,(R u37 Z2290 37),Z3782,Z898⟩,⟨(R u85 Z1171 85),Z2483,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z293,(R u127 (R u79 Z1595 79) 127),(R (R Z3181 u58 58) u64 64),Z293⟩,⟨(R u79 Z657 79),Z2009,Z3614,(R u79 Z657 79)⟩,⟨(R u27 Z944 27),Z2348,Z3829,(R u27 Z944 27)⟩,⟨Z1220,(R Z2593 u122 122),Z1220,Z1220⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1339 u89 89) u122 122),Z2792,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z429,Z1757,Z3321,Z429⟩,⟨(R u79 Z761 79),(R Z2058 u100 100),Z3672,(R u79 Z761 79)⟩,⟨(R u21 Z1046 21),Z2376,Z3952,(R u21 Z1046 21)⟩⟩,⟨⟨Z88,(R u32 Z1503 32),(R (R Z2855 u115 115) u117 117),Z88⟩,⟨(R u76 Z496 76),(R u101 Z1895 101),Z3446,(R u76 Z496 76)⟩,⟨(R u79 (R u76 Z804 76) 79),(R (R Z2167 u105 105) u122 122),Z3757,(R u79 (R u76 Z804 76) 79)⟩,⟨(R u85 Z1111 85),Z2435,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1543,(R u57 Z2925 57),(R u76 Z184 76)⟩,⟨(R u76 Z600 76),(R u101 Z1940 101),Z3524,(R u76 Z600 76)⟩,⟨(R Z906 u17 17),Z2329,Z3787,(R Z906 u17 17)⟩,⟨(R u32 Z1191 32),Z2487,(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z333,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z3205 u122 122) u125 125),Z333⟩,⟨Z683,Z2019,Z3618,Z683⟩,⟨(R u51 (R u27 Z956 27) 51),Z2356,Z3833,(R u51 (R u27 Z956 27) 51)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R u51 (R Z2619 u35 35) 51) u52 52) u59 59),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2797,(R u1 Z39 1)⟩,⟨Z466,(R (R (R (R Z1812 u97 97) u100 100) u107 107) u115 115),Z3328,Z466⟩,⟨(R u79 Z771 79),(R u57 (R u43 Z2067 43) 57),Z3712,(R u79 Z771 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2381,(R (R Z4121 u60 60) u124 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z141,(R u32 Z1512 32),(R (R Z2881 u52 52) u64 64),Z141⟩,⟨(R u76 Z500 76),(R u37 Z1908 37),Z3458,(R u76 Z500 76)⟩,⟨(R u79 (R u76 Z810 76) 79),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3761,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1130 21),(R (R Z2460 u44 44) u64 64),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z284,(R Z1547 u96 96),(R (R (R u57 Z2929 57) u58 58) u59 59),Z284⟩,⟨(R (R u76 Z616 76) u92 92),(R u37 Z1960 37),Z3566,(R (R u76 Z616 76) u92 92)⟩,⟨Z922,Z2335,Z3810,Z922⟩,⟨(R u32 Z1197 32),Z2560,(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R u79 Z344 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z3210 u122 122),(R u79 Z344 79)⟩,⟨Z695,Z2025,Z3652,Z695⟩,⟨Z990,Z2362,Z3866,Z990⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R Z2698 u100 100) u115 115) u124 124),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1456 21),Z2806,(R u1 Z45 1)⟩,⟨Z478,(R (R (R u36 (R Z1842 u35 35) 36) u44 44) u52 52),Z3339,Z478⟩,⟨(R u79 Z775 79),Z2135,Z3718,(R u79 Z775 79)⟩,⟨(R u21 Z1080 21),(R (R Z2406 u15 15) u63 63),(R (R Z4165 u60 60) u124 124),(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1516 32),Z2903,(R u36 Z160 36)⟩,⟨Z504,Z1931,Z3495,Z504⟩,⟨Z883,(R (R (R Z2270 u100 100) u107 107) u124 124),Z3775,Z883⟩,⟨(R u85 Z1156 85),Z2473,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z288,(R Z1552 u96 96),Z3158,Z288⟩,⟨(R u79 Z645 79),(R u101 Z1987 101),Z3572,(R u79 Z645 79)⟩,⟨Z927,Z2343,Z3825,Z927⟩,⟨(R u32 Z1202 32),(R (R Z2588 u113 113) u122 122),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨Z380,(R u36 Z1726 36),(R u127 Z3292 127),Z380⟩,⟨Z704,Z2031,Z3658,Z704⟩,⟨(R (R Z1014 u28 28) u52 52),Z2368,Z3874,(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2767,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2777 u53 53),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z405,(R Z1737 u33 33),Z3317,Z405⟩,⟨Z720,Z2052,Z3666,Z720⟩,⟨(R Z1039 u92 92),Z2373,Z3879,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1496 u89 89) u125 125),(R u127 Z2841 127),(R u65 Z69 65)⟩,⟨(R u76 Z488 76),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3412,(R u76 Z488 76)⟩,⟨(R u32 Z793 32),(R (R Z2143 u44 44) u58 58),Z3749,(R u32 Z793 32)⟩,⟨(R u85 Z1104 85),(R u127 (R u79 Z2418 79) 127),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1532,Z2911,(R u76 Z178 76)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u101 Z1936 101),Z3515,(R u79 (R u76 Z539 76) 79)⟩,⟨Z901,(R u37 Z2296 37),Z3783,Z901⟩,⟨Z1182,Z2484,Z1182,Z1182⟩⟩,⟨⟨(R Z296 u69 69),(R u127 (R u79 Z1599 79) 127),(R Z3183 u58 58),(R Z296 u69 69)⟩,⟨(R u79 Z660 79),Z2011,Z3615,(R u79 Z660 79)⟩,⟨(R u51 (R u27 Z945 27) 51),Z2349,Z3830,(R u51 (R u27 Z945 27) 51)⟩,⟨Z1221,(R (R (R u51 (R Z2615 u35 35) 51) u52 52) u59 59),Z1221,Z1221⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1340 u92 92) u122 122),Z2793,Z35⟩,⟨(R (R Z455 u89 89) u105 105),Z1758,Z3322,(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z765 79),(R Z2060 u100 100),Z3707,(R u79 Z765 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2378,(R (R Z3958 u60 60) u124 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1504 32),Z2859,(R u1 Z91 1)⟩,⟨(R u76 Z497 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3447,(R u76 Z497 76)⟩,⟨(R u79 Z805 79),(R (R Z2168 u105 105) u122 122),Z3758,(R u79 Z805 79)⟩,⟨(R u85 Z1112 85),Z2439,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z247,Z1544,(R u57 Z2926 57),Z247⟩,⟨(R (R u76 Z612 76) u92 92),(R u101 Z1941 101),Z3525,(R (R u76 Z612 76) u92 92)⟩,⟨(R Z908 u17 17),Z2330,Z3789,(R Z908 u17 17)⟩,⟨(R u32 Z1193 32),(R u57 (R u51 Z2490 51) 57),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z334 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z3206 u122 122) u125 125),(R u79 Z334 79)⟩,⟨Z689,(R u36 Z2022 36),Z3619,Z689⟩,⟨Z968,Z2358,Z3835,Z968⟩,⟨(R u57 Z1242 57),Z2686,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2798,(R u1 Z41 1)⟩,⟨Z469,(R (R (R (R Z1815 u97 97) u100 100) u107 107) u115 115),Z3331,Z469⟩,⟨(R u79 Z772 79),(R u57 (R u43 Z2076 43) 57),Z3713,(R u79 Z772 79)⟩,⟨Z1076,Z2382,(R (R Z4138 u60 60) u124 124),Z1076⟩⟩,⟨⟨(R u36 Z148 36),(R u32 Z1513 32),(R Z2883 u64 64),(R u36 Z148 36)⟩,⟨(R u76 Z501 76),(R u37 Z1910 37),Z3471,(R u76 Z501 76)⟩,⟨(R u76 Z814 76),(R (R (R u43 (R Z2194 u35 35) 43) u44 44) u59 59),Z3762,(R u76 Z814 76)⟩,⟨(R u21 Z1131 21),(R (R Z2461 u44 44) u64 64),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z285,(R Z1548 u96 96),(R u57 Z3111 57),Z285⟩,⟨(R (R u76 Z617 76) u92 92),(R u37 Z1961 37),Z3568,(R (R u76 Z617 76) u92 92)⟩,⟨Z923,Z2340,Z3816,Z923⟩,⟨(R u32 Z1199 32),(R (R Z2562 u52 52) u58 58),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z346 79),Z1712,(R u127 (R u123 Z3244 123) 127),(R u79 Z346 79)⟩,⟨Z697,(R u36 Z2028 36),Z3653,Z697⟩,⟨Z992,Z2365,Z3868,Z992⟩,⟨Z1288,Z2753,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1467 21),(R u51 Z2812 51),(R u65 Z62 65)⟩,⟨Z479,(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52),Z3341,Z479⟩,⟨(R u79 Z776 79),(R (R Z2138 u44 44) u58 58),Z3721,(R u79 Z776 79)⟩,⟨(R u21 Z1081 21),(R u127 Z2411 127),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z162 u12 12),Z1517,Z2906,(R Z162 u12 12)⟩,⟨Z505,(R u101 Z1932 101),Z3508,Z505⟩,⟨Z894,Z2276,Z3776,Z894⟩,⟨(R u85 Z1157 85),Z2475,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z289,Z1553,Z3166,Z289⟩,⟨(R u79 Z647 79),(R u101 Z1988 101),Z3574,(R u79 Z647 79)⟩,⟨Z929,Z2344,Z3826,Z929⟩,⟨Z1214,(R (R Z2589 u113 113) u122 122),Z1214,Z1214⟩⟩,⟨⟨Z400,(R u36 Z1727 36),(R u127 Z3293 127),Z400⟩,⟨Z707,Z2045,Z3660,Z707⟩,⟨(R (R Z1015 u28 28) u52 52),Z2369,Z3875,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2768,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2778 u53 53),(R u65 Z19 65)⟩,⟨Z406,Z1755,Z3318,Z406⟩,⟨Z721,Z2053,Z3668,Z721⟩,⟨(R Z1041 u92 92),Z2374,Z3881,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1500,Z2842,(R u65 Z70 65)⟩,⟨(R u76 Z489 76),(R u101 Z1889 101),Z3415,(R u76 Z489 76)⟩,⟨(R u32 Z797 32),(R (R Z2164 u105 105) u122 122),Z3752,(R u32 Z797 32)⟩,⟨(R u85 Z1107 85),(R u127 (R u79 Z2424 79) 127),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z179,Z1533,(R u57 Z2923 57),Z179⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 Z1937 101),Z3517,(R u79 (R u76 Z543 76) 79)⟩,⟨Z903,(R u101 Z2311 101),Z3784,Z903⟩,⟨(R u32 Z1187 32),Z2485,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1609 32),(R (R Z3184 u58 58) u64 64),(R Z298 u69 69)⟩,⟨(R Z669 u69 69),(R u36 Z2016 36),Z3616,(R Z669 u69 69)⟩,⟨(R u51 Z946 51),Z2353,Z3831,(R u51 Z946 51)⟩,⟨Z1224,(R (R (R u51 Z2616 51) u52 52) u59 59),Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u27 Z1358 27),Z2794,(R u1 Z37 1)⟩,⟨Z459,(R (R Z1760 u97 97) u100 100),Z3325,Z459⟩,⟨(R u79 Z767 79),(R Z2062 u100 100),Z3708,(R u79 Z767 79)⟩,⟨(R u85 Z1060 85),Z2379,(R (R Z4031 u60 60) u124 124),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1510,Z2862,(R u1 Z102 1)⟩,⟨(R u76 Z498 76),Z1905,Z3452,(R u76 Z498 76)⟩,⟨(R u79 Z807 79),(R Z2169 u122 122),Z3759,(R u79 Z807 79)⟩,⟨Z1128,(R (R Z2456 u44 44) u64 64),Z1128,Z1128⟩⟩,⟨⟨Z262,Z1545,(R u57 Z2927 57),Z262⟩,⟨(R u76 Z613 76),Z1957,Z3563,(R u76 Z613 76)⟩,⟨Z920,Z2332,Z3791,Z920⟩,⟨Z1195,Z2541,Z1195,Z1195⟩⟩,⟨⟨(R u79 Z335 79),(R (R u32 Z1630 32) u64 64),(R (R Z3207 u122 122) u125 125),(R u79 Z335 79)⟩,⟨Z692,(R u36 Z2023 36),Z3620,Z692⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),Z2359,Z3854,(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨(R u57 Z1245 57),(R (R (R Z2694 u100 100) u115 115) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2802 u117 117),(R u1 Z43 1)⟩,⟨Z476,(R (R (R u36 (R Z1839 u35 35) 36) u44 44) u52 52),Z3333,Z476⟩,⟨(R u79 Z773 79),(R u57 (R u43 Z2080 43) 57),Z3715,(R u79 Z773 79)⟩,⟨(R u21 Z1077 21),(R u43 Z2383 43),(R (R Z4145 u60 60) u124 124),(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1514 32),(R (R Z2884 u52 52) u64 64),(R u36 Z151 36)⟩,⟨Z502,(R u37 Z1911 37),Z3488,Z502⟩,⟨(R u76 Z816 76),(R (R (R u43 (R Z2195 u35 35) 43) u44 44) u59 59),Z3763,(R u76 Z816 76)⟩,⟨(R u21 Z1133 21),Z2467,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z286,(R Z1549 u96 96),(R u57 Z3112 57),Z286⟩,⟨Z618,(R u37 Z1972 37),Z3569,Z618⟩,⟨Z924,Z2341,Z3820,Z924⟩,⟨(R u32 Z1200 32),(R (R Z2563 u52 52) u58 58),(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R Z349 u69 69),(R u36 Z1723 36),(R u127 Z3247 127),(R Z349 u69 69)⟩,⟨Z698,(R u36 Z2029 36),Z3654,Z698⟩,⟨(R (R Z1011 u28 28) u52 52),Z2366,Z3872,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1296,Z2764,Z1296,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1475 85),(R u51 Z2813 51),(R u65 Z65 65)⟩,⟨(R Z480 u12 12),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3352,(R Z480 u12 12)⟩,⟨Z777,(R Z2139 u44 44),Z3722,Z777⟩,⟨(R u21 Z1083 21),(R u79 Z2412 79),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1518,Z2907,(R u76 Z172 76)⟩,⟨Z512,(R u101 Z1933 101),Z3510,Z512⟩,⟨Z896,(R u37 Z2278 37),Z3778,Z896⟩,⟨(R u85 Z1159 85),Z2478,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z290,(R u32 (R u27 Z1554 27) 32),(R (R Z3179 u58 58) u64 64),Z290⟩,⟨(R u79 Z648 79),(R u101 Z1995 101),Z3578,(R u79 Z648 79)⟩,⟨Z936,Z2345,Z3827,Z936⟩,⟨Z1215,(R (R Z2591 u113 113) u122 122),Z1215,Z1215⟩⟩,⟨⟨Z401,(R u36 Z1728 36),(R u127 Z3298 127),Z401⟩,⟨Z716,Z2046,Z3661,Z716⟩,⟨Z1031,Z2370,Z3876,Z1031⟩,⟨(R (R Z1312 u28 28) u58 58),Z2770,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2790,(R u65 Z25 65)⟩,⟨(R u1 Z408 1),Z1756,Z3319,(R u1 Z408 1)⟩,⟨Z723,Z2057,Z3670,Z723⟩,⟨(R u21 Z1044 21),Z2375,(R (R Z3915 u60 60) u124 124),(R u21 Z1044 21)⟩⟩,⟨⟨Z87,(R u32 Z1501 32),(R u127 Z2852 127),Z87⟩,⟨Z491,(R u101 Z1891 101),Z3418,Z491⟩,⟨(R (R Z799 u12 12) u15 15),(R (R Z2166 u105 105) u122 122),Z3756,(R (R Z799 u12 12) u15 15)⟩,⟨(R u85 Z1110 85),(R u127 (R u79 Z2428 79) 127),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1536,(R u57 Z2924 57),(R u76 Z181 76)⟩,⟨(R u76 Z595 76),(R u101 Z1938 101),Z3521,(R u76 Z595 76)⟩,⟨(R Z904 u17 17),(R (R Z2325 u105 105) u125 125),Z3786,(R Z904 u17 17)⟩,⟨(R u32 Z1190 32),Z2486,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 (R Z1627 u28 28) 32),Z3204,(R u79 Z331 79)⟩,⟨Z671,(R u36 Z2017 36),Z3617,Z671⟩,⟨(R u51 (R u27 Z954 27) 51),Z2354,Z3832,(R u51 (R u27 Z954 27) 51)⟩,⟨Z1227,(R (R (R u51 (R Z2618 u35 35) 51) u52 52) u59 59),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2796,(R u1 Z38 1)⟩,⟨Z465,(R (R Z1761 u97 97) u100 100),Z3327,Z465⟩,⟨(R u79 Z768 79),(R Z2063 u100 100),Z3710,(R u79 Z768 79)⟩,⟨(R u85 Z1062 85),Z2380,(R (R Z4047 u60 60) u124 124),(R u85 Z1062 85)⟩⟩,⟨⟨Z139,(R u32 Z1511 32),(R (R Z2880 u52 52) u64 64),Z139⟩,⟨(R u76 Z499 76),(R u37 Z1907 37),Z3454,(R u76 Z499 76)⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R (R u43 (R Z2191 u35 35) 43) u44 44) u59 59),Z3760,(R u79 (R u76 Z808 76) 79)⟩,⟨Z1129,(R (R Z2458 u44 44) u64 64),Z1129,Z1129⟩⟩,⟨⟨Z264,Z1546,(R u57 Z2928 57),Z264⟩,⟨(R (R u76 Z614 76) u92 92),Z1958,Z3564,(R (R u76 Z614 76) u92 92)⟩,⟨Z921,Z2333,Z3792,Z921⟩,⟨(R u32 Z1196 32),Z2551,(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z343 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z3209 u122 122) u125 125),(R u79 Z343 79)⟩,⟨Z694,(R u36 Z2024 36),Z3635,Z694⟩,⟨Z989,Z2361,Z3861,Z989⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z2697 u100 100) u115 115) u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u27 Z1367 27) u59 59),(R Z2803 u117 117),(R u1 Z44 1)⟩,⟨Z477,(R (R u36 (R Z1840 u35 35) 36) u44 44),Z3337,Z477⟩,⟨(R u79 Z774 79),Z2117,Z3716,(R u79 Z774 79)⟩,⟨(R u21 Z1078 21),(R u43 Z2387 43),(R (R Z4162 u60 60) u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u32 Z1515 32),(R (R Z2885 u52 52) u64 64),(R u36 Z157 36)⟩,⟨Z503,(R u37 Z1915 37),Z3491,Z503⟩,⟨Z818,(R u76 Z2262 76),Z3764,Z818⟩,⟨(R u21 Z1142 21),Z2472,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z287,(R Z1550 u96 96),(R (R Z3129 u53 53) u63 63),Z287⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1986 101),Z3570,(R (R Z644 u5 5) u15 15)⟩,⟨Z925,Z2342,Z3823,Z925⟩,⟨Z1201,(R (R Z2565 u52 52) u58 58),Z1201,Z1201⟩⟩,⟨⟨Z379,(R u36 Z1724 36),(R u127 (R Z3261 u125 125) 127),Z379⟩,⟨Z702,(R u36 Z2030 36),Z3656,Z702⟩,⟨(R (R Z1013 u28 28) u52 52),Z2367,Z3873,(R (R Z1013 u28 28) u52 52)⟩,⟨(R Z1309 u28 28),Z2765,(R Z1309 u28 28),(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1481 85),(R (R Z2830 u53 53) u63 63),(R u65 Z67 65)⟩,⟨(R Z481 u12 12),(R u37 Z1873 37),Z3395,(R Z481 u12 12)⟩,⟨(R u32 Z791 32),(R (R Z2140 u44 44) u58 58),Z3724,(R u32 Z791 32)⟩,⟨(R u21 Z1085 21),(R u127 Z2416 127),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨Z173,Z1519,Z2909,Z173⟩,⟨(R u43 (R u27 Z528 27) 43),(R u101 Z1934 101),Z3512,(R u43 (R u27 Z528 27) 43)⟩,⟨Z897,(R u37 Z2284 37),Z3780,Z897⟩,⟨(R u85 Z1169 85),Z2482,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z291,(R u32 (R u27 Z1558 27) 32),(R (R Z3180 u58 58) u64 64),Z291⟩,⟨(R u79 Z656 79),(R u101 Z2000 101),Z3579,(R u79 Z656 79)⟩,⟨(R u51 Z943 51),Z2346,Z3828,(R u51 Z943 51)⟩,⟨Z1218,(R (R Z2592 u113 113) u122 122),Z1218,Z1218⟩⟩,⟨⟨Z403,Z1729,Z3304,Z403⟩,⟨Z718,Z2047,Z3663,Z718⟩,⟨(R Z1036 u92 92),Z2371,Z3877,(R Z1036 u92 92)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2771,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
