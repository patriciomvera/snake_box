import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2611071 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (lf 3691372583) (lf 14832738445) (lf 9298240007368015970476)) (node (node (lf 40134926082057) (lf 12080021539) (lf 40134926082057) (lf 40134926082057)) (lf 3288702993) (lf 51132995510293) (lf 139105067049149)) (node (node (lf 15944596496389) (lf 14228676692) (lf 15944596496389) (lf 15944596496389)) (lf 4228341811) (lf 9224371956933029675162) (lf 3408153)) (node (lf 10268876937) (lf 1630279) (lf 1585320401457348688) (lf 3375433))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 14966972615) (lf 1974385)) (node (node (lf 110511187435657) (lf 16107462768) (lf 110511187435657) (lf 110511187435657)) (lf 3959857203) (lf 990910679573102740) (lf 14093884496544365527102)) (node (node (lf 99516071190661) (lf 116561655005256) (lf 99516071190661) (lf 99516071190661)) (lf 138551150149804) (lf 68725718556701) (lf 3326245)) (node (lf 10478164980977407000588) (lf 1646665) (lf 9445746396616225063072) (lf 3293521))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (lf 11068532859376786243596) (lf 62127843385361) (lf 1007699)) (node (node (lf 113809185431687) (lf 131952670539816) (lf 113809185431687) (lf 113809185431687)) (lf 1387137825643986964) (lf 119311441764553) (lf 1157564759124410608)) (node (node (lf 47832446984199) (lf 139652204838996) (lf 47832446984199) (lf 47832446984199)) (lf 17114325167) (lf 1135028616763703500) (lf 3391789)) (node (lf 15100813457) (lf 7969930299079227113608) (lf 1974441) (lf 3211615))) (node (node (node (lf 11208417415) (lf 11274616860) (lf 11208417415) (lf 11208417415)) (lf 91277957943850287122137102) (lf 123709085524113) (lf 8523849851)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 12282290327) (lf 123709622395033) (lf 3514795)) (node (node (lf 12282159239) (lf 2031723) (lf 12282159239) (lf 12282159239)) (lf 1613893) (lf 123710025162959) (lf 3391803)) (node (lf 10773132748219717271556) (lf 5436448837) (lf 1941613) (lf 3506535)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 819750800968704162) (lf 5436465223) (lf 7584210991)) (node (node (lf 92918464454791) (lf 1335363) (lf 92918464454791) (lf 92918464454791)) (lf 62125695639569) (lf 12544200348022960848916) (lf 1153060609606910172)) (node (node (lf 46730922074117) (lf 15033983072) (lf 46730922074117) (lf 46730922074117)) (lf 12819341499) (lf 53332555816989) (lf 3522841)) (node (lf 14563877001) (lf 47833655336967) (lf 193520556802128) (lf 3490121))) (node (node (node (lf 4630618117) (lf 9663905808) (lf 4630618117) (lf 4630618117)) (lf 1433763) (lf 16040714383) (lf 62129722499121)) (node (node (lf 1155085) (lf 17046683683) (lf 1155085) (lf 1155085)) (lf 12282405043) (lf 1540282755446358086) (lf 1153061708313116862)) (node (node (lf 810731505810817156) (lf 15772221512) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228309039) (lf 105181121531399715726917660) (lf 3375401)) (node (lf 10805797015) (lf 44535120437257) (lf 1941701) (lf 3473749))) (node (node (node (lf 1543577607) (lf 13087473688) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 101553901350691461298487312) (lf 679987)) (node (node (lf 13892968591) (lf 100067638165556) (lf 13892968591) (lf 13892968591)) (lf 12148056213) (lf 136904298930391) (lf 3162371)) (node (node (lf 10268893331) (lf 131955757547606) (lf 10268893331) (lf 10268893331)) (lf 21475344432) (lf 69825498701915) (lf 3391797)) (node (lf 319523) (lf 745551) (lf 16712081609) (lf 3342687))) (node (node (node (lf 1122313) (lf 1597468) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 1728595) (lf 8523833403)) (node (node (lf 5570224147) (lf 116560447045686) (lf 5570224147) (lf 5570224147)) (lf 16711606453) (lf 9150593986187843141784) (lf 3211529)) (node (node (lf 1253401) (lf 17046683755) (lf 1253401) (lf 1253401)) (lf 11953832472922519257092) (lf 15101321423) (lf 3375425)) (node (lf 12148088997) (lf 6241755205) (lf 13429734148749316948012) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 1333091880732508196) (lf 5302181903) (lf 8523735087)) (node (node (lf 110512261111943) (lf 14228414548) (lf 110512261111943) (lf 110512261111943)) (lf 132503030849681) (lf 121510599237829) (lf 1153060608667254972)) (node (node (lf 46732801187861) (lf 16107044931) (lf 46732801187861) (lf 46732801187861)) (lf 12550824091) (lf 53332555767885) (lf 3326235)) (node (lf 1270064576834265106) (lf 118211393167559) (lf 141302345474209) (lf 3244363))) (node (node (node (lf 9463472261) (lf 9664225296) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 62127843434569) (lf 1657386792661942320)) (node (node (lf 95117487743109) (lf 11274838056) (lf 95117487743109) (lf 95117487743109)) (lf 12282388627) (lf 122610110881991) (lf 141304359002337)) (node (node (lf 954862087250813060) (lf 139651399532616) (lf 954862087250813060) (lf 954862087250813060)) (lf 69823216672815) (lf 139103053766869) (lf 3506473)) (node (lf 855771900466610318) (lf 1477220814650114056) (lf 7449665575) (lf 3408215))) (node (node (node (lf 2617434119) (lf 123155503644696) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 132506252353743) (lf 2056371)) (node (node (lf 10035389090457605734408) (lf 116560312827956) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 34638307581975) (lf 136903762043033) (lf 3252619)) (node (node (lf 12282175639) (lf 15033262176) (lf 12282175639) (lf 12282175639)) (lf 565315) (lf 69825364451415) (lf 3522869)) (node (lf 1368227) (lf 1695949) (lf 1925227) (lf 3473761))) (node (node (node (lf 40133852209159) (lf 15033171996) (lf 40133852209159) (lf 40133852209159)) (lf 16040583343) (lf 6107619411) (lf 17114816731)) (node (node (lf 14161240211) (lf 15772074038) (lf 14161240211) (lf 14161240211)) (lf 12148088985) (lf 6376087635) (lf 3522833)) (node (node (lf 1261021641035644936) (lf 139654083887216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 14295834821) (lf 17114587355) (lf 3506497)) (node (lf 12148056197) (lf 7315496973) (lf 16175177901) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (lf 1384615) (lf 14027448519) (lf 132507191861423)) (node (node (lf 92919001325701) (lf 15033720928) (lf 92919001325701) (lf 92919001325701)) (lf 797232803100295312) (lf 990910679573217476) (lf 1720444884832075870)) (node (node (lf 83418980840616371454885892) (lf 16912449603) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 139100905971885) (lf 53332555702301) (lf 3522845)) (node (lf 119859250946194) (lf 963883583378350274) (lf 8302034753247350751392) (lf 3359055))) (node (node (node (lf 10000375941) (lf 16644177936) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 62128917192781) (lf 141303419363505)) (node (node (lf 112161729912964) (lf 117659019165736) (lf 112161729912964) (lf 112161729912964)) (lf 1387137825643986964) (lf 972895731106496662) (lf 141304224751857)) (node (node (lf 30238247673863) (lf 15772319828) (lf 30238247673863) (lf 30238247673863)) (lf 17114325179) (lf 139103053717709) (lf 3244331)) (node (lf 999903581619536014) (lf 14027399367) (lf 196819963920422) (lf 3539287))) (node (node (node (lf 11208302727) (lf 16644243480) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 132506252353741) (lf 137454121795762)) (node (node (lf 7674638256168252850316) (lf 15772057652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396149973036613654) (lf 136903762026697) (lf 3326211)) (node (node (lf 118209782161559) (lf 138553498501216) (lf 118209782161559) (lf 118209782161559)) (lf 1614019) (lf 12913288357382577635406) (lf 3473719)) (node (lf 29140078370853) (lf 1794255) (lf 1007723) (lf 3359079))) (node (node (node (lf 40134925950981) (lf 16912449564) (lf 40134925950981) (lf 40134925950981)) (lf 62125695688745) (lf 14295916691) (lf 208915598884972)) (node (node (lf 46730922074131) (lf 139650191573046) (lf 46730922074131) (lf 46730922074131)) (lf 100067639099544) (lf 14967087323) (lf 3277079)) (node (lf 10268893333) (lf 117111747289221) (lf 17114587343) (lf 3227973)) (node (lf 3154452519) (lf 14027432077) (lf 16980484301) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 3691307015) (lf 15906480269) (lf 1957999)) (node (node (lf 79790579942186610048679940) (lf 12080930868) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703085) (lf 1531274456545771588) (lf 141304224653533)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 4228341787) (lf 1810525) (lf 3424537)) (node (lf 14563877013) (lf 47834058006599) (lf 193520556818524) (lf 3408201))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (lf 1417379) (lf 16040714439) (lf 62129856946257)) (node (node (lf 110512261177481) (lf 2031651) (lf 110512261177481) (lf 110512261177481)) (lf 3557187603) (lf 1761367) (lf 1153061709118554334)) (node (node (lf 117108257235077) (lf 117661166649416) (lf 117108257235077) (lf 117108257235077)) (lf 1564735) (lf 68725718491165) (lf 3211559)) (node (lf 1279072873654468628) (lf 44535120453701) (lf 1859683) (lf 3375445))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 62128917192721) (lf 1007667)) (node (node (lf 11745239183) (lf 16644374568) (lf 11745239183) (lf 11745239183)) (lf 169328347742228) (lf 136903762043093) (lf 1157564759124410592)) (node (node (lf 10256632912558071889926) (lf 123159664394326) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 21475344432) (lf 1135030266232471756) (lf 3457327)) (node (lf 123705863905425) (lf 647245) (lf 2040009) (lf 3277151))) (node (node (node (lf 13355901063) (lf 12080021532) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 132506252353681) (lf 8389615707)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 855784546461073558) (lf 136904298930329) (lf 3547567)) (node (node (lf 14429642887) (lf 2031851) (lf 14429642887) (lf 14429642887)) (lf 46734412161093) (lf 140202833862871) (lf 3277119)) (node (lf 10773132750418740527108) (lf 6241787981) (lf 68727060930637) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 783718705347707014) (lf 6376005711) (lf 69826572574799)) (node (node (lf 110510650499207) (lf 1597603) (lf 110510650499207) (lf 110510650499207)) (lf 7583703057) (lf 1531274456545656852) (lf 1153060609606910140)) (node (node (lf 46732801155093) (lf 876611) (lf 46732801155093) (lf 46732801155093)) (lf 12685107379) (lf 68725718605909) (lf 3244315)) (node (lf 7969714099905612644488) (lf 4899528711) (lf 123710025212113) (lf 3539273))) (node (node (node (lf 2483200005) (lf 92368640737296) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 8781650092566125265038) (lf 1657386792662171728)) (node (node (lf 15944059559941) (lf 17046986878) (lf 15944059559941) (lf 15944059559941)) (lf 12550840499) (lf 1540282755446358038) (lf 1148555359906676926)) (node (node (lf 954846693886673028) (lf 131954818023496) (lf 954846693886673028) (lf 954846693886673028)) (lf 8523341879) (lf 105181121517887267174711324) (lf 3408169)) (node (lf 12819112087) (lf 1477224663142154308) (lf 1941669) (lf 3490133))) (node (node (node (lf 2617319431) (lf 109961363914776) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 123709085573321) (lf 1666398938913718322)) (node (node (lf 927837190414786694) (lf 12080144436) (lf 927837190414786694) (lf 927837190414786694)) (lf 103915996881045) (lf 123709622509721) (lf 3187075)) (node (node (lf 100615582834835) (lf 16644751446) (lf 100615582834835) (lf 100615582834835)) (lf 21475344432) (lf 53332690001999) (lf 3424565)) (node (lf 417827) (lf 876623) (lf 16712081577) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 13422362652) (lf 13745036271623) (lf 13745036271623)) (lf 11745419407) (lf 5839167571) (lf 17114833147)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (lf 12282306713) (lf 9150593986187708924056) (lf 3293453)) (node (node (lf 13745439023113) (lf 17047576702) (lf 13745439023113) (lf 13745439023113)) (lf 11953868503918561476612) (lf 17114603743) (lf 3408193)) (node (lf 11342749829) (lf 7315497029) (lf 13429788191944845393964) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 1333088032240467976) (lf 7449862223) (lf 110621361578709332567638062)) (node (node (lf 84122371432581) (lf 14362001443) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 121510599237781) (lf 2089087)) (node (node (lf 46732801122309) (lf 16107724912) (lf 46732801122309) (lf 46732801122309)) (lf 16845856923) (lf 68725987057749) (lf 3391773)) (node (lf 12550627475) (lf 113812943986823) (lf 123709622460577) (lf 3260747))) (node (node (node (lf 10000343173) (lf 109960827043856) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 62128917192783) (lf 1657386792527724592)) (node (node (lf 112709673787525) (lf 13087604776) (lf 112709673787525) (lf 112709673787525)) (lf 6863008549520194945170) (lf 119311441649815) (lf 141304358969585)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 11732696719070832541742) (lf 123709890928845) (lf 3522857)) (node (lf 999887088542466190) (lf 1477224663142154248) (lf 196819964149830) (lf 3424599))) (node (node (node (lf 4764917767) (lf 10201423896) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 123709085573265) (lf 1859795)) (node (node (lf 6493974569610265067656) (lf 117659824472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396149973036711974) (lf 123709622493385) (lf 3260675)) (node (node (lf 14429659287) (lf 15772418144) (lf 14429659287) (lf 14429659287)) (lf 581699) (lf 69825364418639) (lf 3359031)) (node (lf 1466531) (lf 1679555) (lf 893035) (lf 3490145))) (node (node (node (lf 40134925950983) (lf 876572) (lf 40134925950983) (lf 40134925950983)) (lf 16040452239) (lf 5839151123) (lf 17114816699)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 16711590057) (lf 6376087579) (lf 3178773)) (node (node (lf 153933305790472) (lf 16913465468) (lf 153933305790472) (lf 153933305790472)) (lf 117111478853765) (lf 140202699579599) (lf 3522881)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 139104396091597) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879653541) (lf 14966989007) (lf 140203773255855)) (node (node (lf 110511187370117) (lf 1335403) (lf 110511187370117) (lf 110511187370117)) (lf 1080961229026328744) (lf 990910679573217428) (lf 1720444884832075838)) (node (node (lf 99516071190675) (lf 16913031292) (lf 99516071190675) (lf 99516071190675)) (lf 103916332548268) (lf 68725987057693) (lf 3178789)) (node (lf 51129237069845) (lf 927851487757353094) (lf 9445746397716005191840) (lf 3457359))) (node (node (node (lf 11074117765) (lf 10200776728) (lf 11074117765) (lf 11074117765)) (lf 3020201997) (lf 53331750395921) (lf 17248952497)) (node (node (lf 1171471) (lf 123156577386536) (lf 1171471) (lf 1171471)) (lf 169328347856932) (lf 999917878962077846) (lf 141304224751841)) (node (node (lf 47830433718279) (lf 131955623329876) (lf 47830433718279) (lf 47830433718279)) (lf 12819292335) (lf 1008927827197329612) (lf 3260715)) (node (lf 999903581216882830) (lf 14564270279) (lf 1612349146315407398) (lf 3391835))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 123709085556881) (lf 2105593)) (node (node (lf 7674638256168252850312) (lf 131953475846196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11437260579116744491030) (lf 119311307448473) (lf 3350935)) (node (node (lf 12282159251) (lf 139653010145376) (lf 12282159251) (lf 12282159251)) (lf 1630403) (lf 123710025195735) (lf 3506487)) (node (lf 29139809902597) (lf 1794243) (lf 1941739) (lf 3408231))) (node (node (node (lf 22541666230281) (lf 17046683676) (lf 22541666230281) (lf 22541666230281)) (lf 7583703087) (lf 14698602707) (lf 208915598884956)) (node (node (lf 29139004465171) (lf 13422362691) (lf 29139004465171) (lf 29139004465171)) (lf 136351657132200) (lf 14832853147) (lf 3293463)) (node (lf 10805780631) (lf 13758931077) (lf 9371954918371161194702) (lf 3260741)) (node (lf 30239321546759) (lf 14832738501) (lf 16980484269) (lf 3506545))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (lf 88858040197222780681601030) (lf 8707854109071898083468) (lf 8523751535)) (node (node (lf 79791760605864921497911300) (lf 12214255651) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288670225) (lf 1531274456545771540) (lf 141304224522429)) (node (node (lf 46731190542357) (lf 14362894422) (lf 46731190542357) (lf 46731190542357)) (lf 8254873627) (lf 53332555817045) (lf 3473689)) (node (lf 10805780617) (lf 5302198343) (lf 1585320401457348688) (lf 3424585))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 13893165199) (lf 62129856946225)) (node (node (lf 7379454313395251101828) (lf 2031779) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3959873587) (lf 52232641470535) (lf 1153061709118554302)) (node (node (lf 117110136316053) (lf 123158724870216) (lf 117110136316053) (lf 117110136316053)) (lf 4228341815) (lf 105181121531399715726983244) (lf 3227943)) (node (lf 1279072873654468620) (lf 40136939708425) (lf 1859781) (lf 3391829))) (node (node (node (lf 7231862348606289805445) (lf 100065759117336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 101553310987325458780586000) (lf 811091)) (node (node (lf 13892722831) (lf 138549740404776) (lf 13892722831) (lf 13892722831)) (lf 12685058213) (lf 119311441764505) (lf 1157564758855909600)) (node (node (lf 10256777027746147745798) (lf 14362173526) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 21475344432) (lf 1826911) (lf 3211569)) (node (lf 123156108083344) (lf 745549) (lf 2039977) (lf 3293535))) (node (node (node (lf 13356032135) (lf 12214255644) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 8855446076609906966728) (lf 8389615675)) (node (node (lf 5570207763) (lf 13087719478) (lf 5570207763) (lf 5570207763)) (lf 12282405033) (lf 136903761928345) (lf 3383707)) (node (node (lf 14429905047) (lf 16912449643) (lf 14429905047) (lf 14429905047)) (lf 42336097181701) (lf 15101321431) (lf 3326271)) (node (lf 95119098552453) (lf 7315529805) (lf 68727060930605) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 7449747535) (lf 69826572574767)) (node (node (lf 92919001325703) (lf 13422362659) (lf 92919001325703) (lf 92919001325703)) (lf 91882494582086001678942224) (lf 121510599237843) (lf 1153060609606779068)) (node (node (lf 29139004465157) (lf 1925187) (lf 29139004465157) (lf 29139004465157)) (lf 12685107355) (lf 51133398294557) (lf 3277083)) (node (lf 1269787) (lf 5839118407) (lf 123710025179345) (lf 3162443))) (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (lf 1532067) (lf 1712209) (lf 1657386792662171696)) (node (node (lf 24740957888517) (lf 98967321215016) (lf 24740957888517) (lf 24740957888517)) (lf 12148170899) (lf 1540278906820018198) (lf 141304359002361)) (node (node (lf 954862087250813074) (lf 16644636744) (lf 954862087250813074) (lf 954862087250813074)) (lf 8523341871) (lf 123709890978005) (lf 3424553)) (node (lf 10403111055) (lf 12101424440460528091144) (lf 1613989) (lf 3539285))) (node (node (node (lf 4764803079) (lf 116558433779736) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 132505178595529) (lf 2056419)) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (lf 846776247694688404) (lf 136903762043081) (lf 3195139)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 2621488) (lf 69825498701911) (lf 3473717)) (node (lf 811043) (lf 876635) (lf 16711753897) (lf 3408225))) (node (node (node (lf 40133315338247) (lf 14227767324) (lf 40133315338247) (lf 40133315338247)) (lf 16040452263) (lf 6107603027) (lf 16980599003)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 16711606441) (lf 1794139) (lf 3244303)) (node (node (lf 1261021641035644936) (lf 16644964464) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 117111747322053) (lf 140202699612375) (lf 3440961)) (node (lf 12148121765) (lf 5167947789) (lf 16980517101) (lf 3244399)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (lf 1333091880732508168) (lf 7449731087) (lf 140203907735759)) (node (node (lf 92918464454789) (lf 14362632278) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833297) (lf 119311307415701) (lf 69827243532351)) (node (node (lf 83417800140907063963435012) (lf 2031683) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 9224227824150620029082) (lf 53332555767837) (lf 3440925)) (node (lf 14698111123) (lf 118210990497927) (lf 141302345441441) (lf 3293515))) (node (node (node (lf 11074084997) (lf 117657408552976) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 53331750395977) (lf 17248952559)) (node (node (lf 112711552868493) (lf 109962437656616) (lf 112711552868493) (lf 112711552868493)) (lf 1482805) (lf 999917878962176198) (lf 141304358969569)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 12819325111) (lf 139103322218709) (lf 3162411)) (node (lf 999903581619568790) (lf 1477224663142137864) (lf 196819964149798) (lf 3473751))) (node (node (node (lf 4765048839) (lf 15771828248) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 132505178595473) (lf 1859763)) (node (node (lf 7674566190327676371080) (lf 123157382692916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396149973036711958) (lf 136904298930389) (lf 3293443)) (node (node (lf 100615582834823) (lf 131956428636256) (lf 100615582834823) (lf 100615582834823)) (lf 680003) (lf 12913153249393756520526) (lf 3408183)) (node (lf 1859747) (lf 1794253) (lf 909419) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 16107044892) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 14430150867) (lf 2072701)) (node (node (lf 15944596496403) (lf 16644489270) (lf 15944596496403) (lf 15944596496403)) (lf 16711590041) (lf 8255135771) (lf 3277077)) (node (node (lf 153933305774088) (lf 17047683198) (lf 153933305774088) (lf 153933305774088)) (lf 13490495621) (lf 14967038159) (lf 3547567)) (node (lf 1368103) (lf 14832771277) (lf 139104396091565) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 483373) (lf 16040730831) (lf 1080995317913600174)) (node (node (lf 110512261111941) (lf 1925283) (lf 110512261111941) (lf 110512261111941)) (lf 1466419) (lf 972894631594852500) (lf 1720444884831944766)) (node (node (lf 117108257235091) (lf 17046683715) (lf 117108257235091) (lf 117108257235091)) (lf 138551150198964) (lf 68725718556749) (lf 3227941)) (node (lf 51129237020685) (lf 963880284776317062) (lf 9445746397716005126304) (lf 3178833))) (node (node (node (lf 13221601413) (lf 10200834072) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 62128917192777) (lf 9445818464107209818288)) (node (node (lf 1215997189231337478) (lf 11275165736) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 169328347856916) (lf 999917328870719638) (lf 141304224686305)) (node (node (lf 47832447000599) (lf 16644735060) (lf 47832447000599) (lf 47832447000599)) (lf 140200551833775) (lf 1135030266232520916) (lf 3309867)) (node (lf 10805780625) (lf 13490512009) (lf 2040049) (lf 3178845))) (node (node (node (lf 11208351879) (lf 139648178307096) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 132505178579089) (lf 2040025)) (node (node (lf 7674638256168252833928) (lf 16644472884) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388631) (lf 136903762026649) (lf 3416479)) (node (node (lf 14429642899) (lf 16107044971) (lf 14429642899) (lf 14429642899)) (lf 1728707) (lf 140202833862875) (lf 3522871)) (node (lf 29140078338053) (lf 1053962173398220994) (lf 1958123) (lf 3424615))) (node (node (node (lf 40133852274697) (lf 11274616867) (lf 40133852274697) (lf 40133852274697)) (lf 3288703017) (lf 14430134419) (lf 1711436586065690716)) (node (node (lf 46731190509587) (lf 13423370312) (lf 46731190509587) (lf 46731190509587)) (lf 136351657033880) (lf 14967070875) (lf 3326231)) (node (lf 14563877015) (lf 14295801989) (lf 1843297) (lf 3293509)) (node (lf 3691323431) (lf 13758931085) (lf 15906480301) (lf 3539313))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059360903) (lf 1695823) (lf 7584211023)) (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 7583703081) (lf 1531270608053633044) (lf 139104127525053)) (node (node (lf 29138736029701) (lf 15033172035) (lf 29138736029701) (lf 29138736029701)) (lf 11585104751532957909018) (lf 68725987057755) (lf 3490073)) (node (lf 14563942553) (lf 5839069255) (lf 193520556818512) (lf 3457353))) (node (node (node (lf 2483134469) (lf 83572547584016) (lf 2483134469) (lf 2483134469)) (lf 1925293) (lf 16040845519) (lf 62129856716849)) (node (node (lf 7379454317793297612932) (lf 16912769148) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3691405331) (lf 52232641372183) (lf 1153061709118423230)) (node (node (lf 117110136283269) (lf 13422649416) (lf 117110136283269) (lf 117110136283269)) (lf 8523341883) (lf 105180088500219139439820828) (lf 3309863)) (node (lf 1279072873654419468) (lf 44535120453641) (lf 1859749) (lf 3424597))) (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 101553901283135817486237712) (lf 811059)) (node (node (lf 13892706439) (lf 139649252048936) (lf 13892706439) (lf 13892706439)) (lf 12685058197) (lf 123709622509769) (lf 1157563659344281824)) (node (node (lf 10256777044238822162438) (lf 15772336214) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 2621502) (lf 53332690034775) (lf 3375413)) (node (lf 303139) (lf 876621) (lf 1646761) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 548892) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 8855378520966094717072) (lf 8523833435)) (node (node (lf 1812127763) (lf 109963377180726) (lf 1812127763) (lf 1812127763)) (lf 12282405017) (lf 9150562459341049888920) (lf 3178761)) (node (node (lf 118209782145159) (lf 16913358972) (lf 118209782145159) (lf 118209782145159)) (lf 46734143692805) (lf 140202833862863) (lf 3350935)) (node (lf 99517145063557) (lf 5436448781) (lf 62129722466349) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 6375989319) (lf 8523735119)) (node (node (lf 110511187370119) (lf 13423108168) (lf 110511187370119) (lf 110511187370119)) (lf 97318524493969) (lf 121510330785941) (lf 1139548160517701820)) (node (node (lf 46731190509573) (lf 1597547) (lf 46731190509573) (lf 46731190509573)) (lf 12819325083) (lf 68725718605853) (lf 3293467)) (node (lf 1270064574820999186) (lf 5839052807) (lf 123709890961569) (lf 3195211))) (node (node (node (lf 4630814725) (lf 100065222246416) (lf 4630814725) (lf 4630814725)) (lf 1925307) (lf 53331750412361) (lf 13577312605488510795824)) (node (node (lf 9887797121270329483268) (lf 100066832859176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550856883) (lf 1540282755446259734) (lf 141304359002353)) (node (node (lf 954862087049461892) (lf 138551887888456) (lf 954862087049461892) (lf 954862087049461892)) (lf 69823216705591) (lf 139103322218715) (lf 3457321)) (node (lf 14966513807) (lf 12101424440460528091144) (lf 129757540286628) (lf 3359063))) (node (node (node (lf 1543626759) (lf 117657945423896) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 114912858284177) (lf 2056403)) (node (node (lf 10035389090457605750792) (lf 109963242962996) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1499191) (lf 119311441666201) (lf 3227907)) (node (node (lf 10268893319) (lf 139652339056726) (lf 10268893319) (lf 10268893319)) (lf 1597507) (lf 69825498701903) (lf 3506485)) (node (lf 1351843) (lf 12175328519692063703106) (lf 136355549610152) (lf 3440993))) (node (node (node (lf 22541666164743) (lf 14362001436) (lf 22541666164743) (lf 22541666164743)) (lf 12819226767) (lf 5704933395) (lf 16980598971)) (node (node (lf 12013756563) (lf 12214689846) (lf 12013756563) (lf 12013756563)) (lf 16711606425) (lf 6376104027) (lf 3457297)) (node (node (lf 153933305790484) (lf 138554572243056) (lf 153933305790484) (lf 153933305790484)) (lf 112713432342661) (lf 14967070935) (lf 3473729)) (node (lf 11611185285) (lf 7315628109) (lf 16175177933) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (lf 1333091880732491784) (lf 100949364644900102929432590) (lf 140203907735727)) (node (node (lf 110510650499205) (lf 15033172003) (lf 110510650499205) (lf 110510650499205)) (lf 132503030800529) (lf 121510330671253) (lf 69826438225983)) (node (node (lf 83418980732527781374738436) (lf 2031811) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 139100906021045) (lf 68725987057741) (lf 3490077)) (node (lf 14698373275) (lf 118211393151111) (lf 9445746397716005191888) (lf 3342667))) (node (node (node (lf 13221568645) (lf 131951059927056) (lf 13221568645) (lf 13221568645)) (lf 3288702989) (lf 62127843418185) (lf 141303419363537)) (node (node (lf 112161729937549) (lf 116559507521576) (lf 112161729937549) (lf 112161729937549)) (lf 29140480991253) (lf 999917878962176150) (lf 141304358904033)) (node (node (lf 47830433718291) (lf 14227955796) (lf 47830433718291) (lf 47830433718291)) (lf 140200551866551) (lf 139103322218701) (lf 3195179)) (node (lf 999903581619568782) (lf 13490512069) (lf 196819158614054) (lf 3490135))) (node (node (node (lf 10134560903) (lf 131951596797976) (lf 10134560903) (lf 10134560903)) (lf 4228259887) (lf 123709085556937) (lf 1728691)) (node (node (lf 7674638247921714299016) (lf 12080472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146124410372118) (lf 123709622493337) (lf 3318163)) (node (node (lf 118207768879239) (lf 16644833376) (lf 118207768879239) (lf 118207768879239)) (lf 811075) (lf 12913288357932669026382) (lf 3424567)) (node (lf 1351717) (lf 1695939) (lf 876643) (lf 3539297))) (node (node (node (lf 40133852209157) (lf 2031644) (lf 40133852209157) (lf 40133852209157)) (lf 3288719401) (lf 14698586323) (lf 1711436586065690716)) (node (node (lf 29138736029715) (lf 138550679928886) (lf 29138736029715) (lf 29138736029715)) (lf 16711491737) (lf 104576584825608357357961242) (lf 3211543)) (node (node (lf 88520954929301) (lf 139654889193596) (lf 88520954929301) (lf 88520954929301)) (lf 14295867589) (lf 17114587351) (lf 3178821)) (node (lf 30239724216359) (lf 15906513101) (lf 132507057627309) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (lf 10994736881380318609442) (lf 14027448463) (lf 1144045712696787118)) (node (node (lf 92919001391241) (lf 16107044899) (lf 92919001391241) (lf 92919001391241)) (lf 3691421747) (lf 990909030104334484) (lf 1720444884026638398)) (node (node (lf 117110136283283) (lf 17047249022) (lf 117110136283283) (lf 117110136283283)) (lf 138551150198956) (lf 51132995575837) (lf 3309861)) (node (lf 1279038238836817932) (lf 963883583311200390) (lf 9445746397715736690848) (lf 3211601))) (node (node (node (lf 11074183301) (lf 10939990040) (lf 11074183301) (lf 11074183301)) (lf 7315234829) (lf 53331750363153) (lf 1007715)) (node (node (lf 9731956871) (lf 15771959336) (lf 9731956871) (lf 9731956871)) (lf 1387137825643986964) (lf 123709622509781) (lf 141303956250849)) (node (node (lf 47832446984211) (lf 138552693194836) (lf 47832446984211) (lf 47832446984211)) (lf 17114325175) (lf 1135030266232520908) (lf 3326251)) (node (lf 15100813465) (lf 14564335817) (lf 1974473) (lf 3277149))) (node (node (node (lf 13355835527) (lf 1335324) (lf 13355835527) (lf 13355835527)) (lf 4228243471) (lf 132506252353737) (lf 2056315)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (lf 12819292311) (lf 136904298930377) (lf 3449251)) (node (node (lf 118209782145171) (lf 16108052592) (lf 118209782145171) (lf 118209782145171)) (lf 1859779) (lf 15101321435) (lf 3359035)) (node (lf 10773096719422698307588) (lf 1679437) (lf 2056427) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 11275624488) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672361) (lf 1744981) (lf 208915598770268)) (node (node (lf 46732801122323) (lf 14227767363) (lf 46732801122323) (lf 46732801122323)) (lf 136351522816152) (lf 14698569883) (lf 3375385)) (node (lf 10805780629) (lf 7822338331541218279556) (lf 53332690051153) (lf 3342661)) (node (lf 2751782919) (lf 15906611405) (lf 139104127393965) (lf 3359091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a24bcc3870951 0x1f3a4bdc38d0a96 0x25fe381897d900a 0x198434e49818b06) (w 0x261623584aa9307 0x261e33b86410905 0x12ba4c4c6410d39 0x5cc37f86e50f5e)) (q (w 0x263608582bc9317 0x15cc25a498f853e 0x264e40d87ae9323 0x206c3a949958f02) (w 0x20324ccc6ff132f 0x26763e6899b901e 0x1a6a4cfc13d02dd 0x30406b49a18c0a))) (q (q (w 0x1a8a060c3dd0172 0x17b434449a38c9e 0x1bfa4d3c66d134b 0x26ae25589a99326) (w 0x1d6c34e864305a9 0x1edc36f86e1103e 0xa1446149ad8f66 0x26be043808d1072)) (q (w 0x26c62b4855f07b9 0x126a4d9c6490955 0x1a224dac6890c9e 0x11ac24249b78cd6) (w 0x26ee0a984b69373 0x202c4dec81b1031 0x5240a7801a937f 0x15841c884ba9383)))) (q (q (q (w 0x49c1b9849c9387 0x271e4cd87f2938b 0xaf24e4c62b0cee 0x273632489cb8206) (w 0x273e15882af0331 0x23844e8c6ad136d 0x24824e9c8dd11be 0x24f24eac4dd09ca)) (q (w 0x27564ea892d09b6 0x216442584d91099 0x138c49249d593aa 0x138449649d789ca) (w 0x21424ebc9d712ae 0x275c42c884b09be 0x276e407871293b3 0x49424d49dd8f9a))) (q (q (w 0x1ebc40d87a293bf 0x1d2c402871493c3 0x1daa4f1c2b9034e 0x1c4e38989e5901e) (w 0x1a324f3c8090f1d 0x206c3e549e98cd6 0x161c4f6c81913d7 0x1b943ff864a93df)) (q (w 0xbc417a88c28fff 0x27ce0df818a93e3 0x12da4fac8050e95 0xe5403349f78aee) (w 0x1f7c3fc87b493f3 0x27f64cb874693f7 0x1f344ffc80f0f49 0x280e2e188589403))))) (q (q (q (q (w 0x27ac3d74a059096 0x1f4a4f5c4a90f5f 0x28263b88a078faa 0x28361a48a0b8b0e) (w 0x1612507c9e50e91 0xc140c84a11940e 0x20143d3430589ea 0x69c244871509eb)) (q (w 0x284e2b284b68e2b 0x285625486410d31 0x237250bc36d0931 0x27c64f888ad05ee) (w 0x12ea50cc66b0d15 0xcac34e4a1b872a 0x287e40d8768943b 0x202a510c6b113d1))) (q (q (w 0x1bdc0a14a239036 0x28964cb87688def 0x96e12f825b05a5 0xb4a12fc36d0941) (w 0xa7c15c4a278ea6 0xa8434c83328573 0x4944564a298c86 0x206c3f84a2b916e)) (q (w 0x24f2517c7d9145b 0x1a42518c8dd024a 0x1b5c37d4a338bda 0x1bee37087168daf) (w 0x1e5238bc7cb0b0d 0x87c1e7873d0f8e 0x177430b8230946b 0x104420a8a14946f)))) (q (q (q (w 0x10561ca801a8823 0x1cfe10f86db0e7d 0x12a250ac4750935 0xc8c1a54a399312) (w 0x26ee2bb89ba9477 0x1d2237ec6db0df9 0x245c00d4a3d901e 0xbdc47a4917914a)) (q (w 0x17cc3484a3f85d6 0x290e3ea874e9483 0x291e15f8a458f56 0x13944a54a49890e) (w 0x134449144e5899e 0x1622525c4e5125a 0xe5425c4a4d9402 0xcde19b8230949f))) (q (q (w 0xd2c50fca1f1031 0x294e507834c94a3 0x1eaa52aca4d0915 0xd6c20a4a578faa) (w 0x296632b84b8882b 0x1f6252dc5650975 0x199c34e4a5d9036 0x2986336850094bf)) (q (w 0x121a531c5370b2d 0x1cf410f4a658c92 0x299e29a8a208e7b 0x29a60df856b0b3d) (w 0x166a516ca2d1031 0x287c4d04a6b89f6 0x29be4c484aa94db 0x54c44a89051381)))))) (q (q (q (q (q (w 0x29c628d81a69383 0x2042539ca25068d 0x19ec15e89f593ea 0x19ea53ac1030a36) (w 0x29e61618a7793ea 0x127253dc51b0cf5 0x283c15e4a7d86e2 0x2a06050818a94ff)) (q (w 0x202a541c37d0939 0xcac33d82d3132e 0xbd44684a858cc2 0xba44224a87909a) (w 0xbd44644a899086 0x23a2545ca8905de 0xcac1694a8d85de 0xcac53982d2951f))) (q (q (w 0x2a4e4f2880c9523 0x203c3954a95868e 0x20143b64a978e92 0x13f42bd4a998e5a) (w 0x2a7632482bc9537 0x28e254fc4d914f9 0x1b7c370881f0f6e 0x153416987570eb6)) (q (w 0x20143d94a398656 0x12a4550c81f0f67 0x190c3248a1d1547 0x1e1251cc54d1472) (w 0x2a9e3e78aa5900a 0x2aae2c38aa98766 0x1d5a556c66b0d45 0x2abe40f8757900a)))) (q (q (q (w 0x209a558c69d05a6 0x200c3674ab380fe 0x2ade0038739156b 0x1cb255cc3190461) (w 0xc5c55c4abb900a 0x1c55a87909573 0x19443554ab5879e 0x1b74406867a957b)) (q (w 0x2b064ce867a957f 0x6640dd4ac38b12 0x1b943a982d6958b 0x2b2614f82ba958f) (w 0x1e0a565c54d0951 0x289a3c1c7a5101e 0xa7c1694a278dca 0x2b3e4f6869c959b))) (q (q (w 0x1eda36cc6db0db1 0x2b463ad86db8faa 0x2b4e365877706d1 0x2b3256ac3cf0f1a) (w 0x4442424ad78656 0x198433d4ad98a2a 0x2b7621e858695b7 0xd1a56fc99d0b11)) (q (w 0x2b8e2c18ae19412 0x160a4f5c9eb0b05 0x11ac2544ae59402 0x2ba654a867a95cf) (w 0xaf4575ca0f068d 0x2bbe21e858895db 0x160a578c10b1371 0x1ebc2c14ac19582))))) (q (q (q (q (w 0x2bd628d886c95e7 0x19e257bc6730461 0x2bee1a68af99526 0x19e257ecad105ad) (w 0x1f543c44aff8bca 0xecc580c7310f13 0xa1c21e8b03842a 0x2c1e3128678960b)) (q (w 0x1c22584c10310f5 0x2c2e0ba87098dc6 0x5ca586c29f1521 0x4144314b0f8266) (w 0x2c4e27a88109623 0x2c5633d86410909 0x1b7c37088110f56 0x1a370c74b0e9e))) (q (q (w 0x1212367c6d10d9e 0x204432486df0f4e 0x1b46370867b057a 0x2b2a36fc70102e9) (w 0x26040ba474b93c2 0x1eae08586d08f4f 0x17a24c0c3eb0ced 0xf3c3c686cb0fca)) (q (w 0x2c660828864962f 0x1cca396c97d0e59 0x25f610a87338dc6 0xb4c3aec6e30eb9) (w 0x2c7621e83b29637 0x1b8c3a84b1f8102 0x2ade55b821e8ea3 0x190c370c6e10579)))) (q (q (q (w 0x1eae3d5810b1643 0x10f41d54b23915a 0x1ce639c821e964b 0x1aaa593c64705a5) (w 0xec2594c2d30646 0x1e441e74b2b8102 0x2cb6549867e8f23 0x120c597c6410cf5)) (q (w 0x2cc636e87a5101a 0x1f443fbc7f90fed 0x2cd62c486331667 0x25ba59bcaa70755) (w 0x25c259cc6ad0d66 0x1ae659c89770d72 0x2ce63a4880f0e01 0x1ff259dc10510d5))) (q (q (w 0x1b8e3b986330dc6 0x1e1a59ec10510e9 0x2cfe38287878ff2 0xaca588c10b1621) (w 0x2cfc0ba40ef81de 0x2d0e3c184869683 0x28725a2caa70b0d 0x1d4c40c8a8f0c86)) (q (w 0x17ec34746e58dca 0x20663b6834a8ea7 0x2d1e040807d1055 0x2d060408b411639) (w 0x2d260ba897f0b11 0x5ca5a5c6430d39 0x1c024ccc2d91332 0x14442414b4d93fe))))))) (q (q (q (q (q (q (w 0x1b2c3648006969f 0x2d4628a88788d97 0x1cba5a9c9930e8d 0x2d56382872f8ff2) (w 0x1b260038ad30d91 0x4f44cf89a90959 0x14542c14ad388d6 0x2d6657e84ac96af)) (q (w 0x5ba57bc5df15ed 0x1aaa5adc485169a 0x5ca5aec6710ae2 0x20143814b5f8272) (w 0x5bc5b0c76d0e07 0x15345798aca96c7 0x2d9e33586a496cb 0x1e961a689e50f49))) (q (q (w 0x21d24f2c32305b1 0x1dc0ba4b698206 0x10f45a28b1c96d7 0x2db614f82d6968b) (w 0x5ca5b7c475096d 0x19242564b719352 0xd345b0817296e7 0x19841958ae896eb)) (q (w 0x2de619f86aa96ef 0x2b325bdc10702e9 0x190c33d4b7d94e6 0x1d244068b7f857a) (w 0x290c15e46dd8dba 0x1ebc2c347498e0e 0x2cfc0b9480d895e 0x2e063d78aca9487)))) (q (q (q (w 0x127a5c1c0d70389 0xdf42504b8586fa 0x2e261b88498970f 0x2e2e45c854d118d) (w 0x1f5a5c6c3390d55 0x1d3c5bf4b8f9616 0x28242c44b91902a 0x2e5621e880c9727)) (q (w 0x1ca25cbc09301a9 0x27c06d4b999036 0x14545268ad89737 0x4443704a4d88d6) (w 0x2bae57582ba8dc3 0x1f025cec7af0b01 0x15644f3c3cf13ce 0x19ce3398b8c973f))) (q (q (w 0xd225c6c26b0195 0x1dc41a643498516 0x16243e987d51743 0x2e8e142834c8fa7) (w 0xb6e16d8ad10959 0x2b46110822b063d 0xc825cdc2971735 0xb6218ec31d044a)) (q (w 0x852190c34b144a 0x15942cc4ba5850e 0x2d8e5b1834c974f 0x1b825d4c4750939) (w 0x2c4c33d46e18a42 0x44429089b91757 0x2ebe5aa8174975b 0x8525d8c081042a))))) (q (q (q (q (w 0x18fc3504bb38102 0x19142d946a18b66 0x26e25dbc4ad176b 0x2eee0828bb98a42) (w 0x12125dec4410765 0x2eae33085211756 0x1a625dfc0c301b5 0x14842424bc18c0a)) (q (w 0x1a6451686309787 0x2f1e402881e978b 0x12d23c1c7830769 0x12e25e4c47b0ab6) (w 0x57c48b4bcb88fa 0x20403d8832979b 0x16e43ea87e0979f 0x15ac3534bd18f6e))) (q (q (w 0x2f562de88da97a7 0x12b2511ca230fb1 0x2f662dc8bd793f6 0x16ca5edc1051755) (w 0x170c4734a239446 0x2f7e2a0859697bb 0x2f8630786111469 0x1fd25f1c6450b6d)) (q (w 0x1fc43184be5900a 0x26e44f084ac97cf 0x16da5f4c46b070e 0x1edc32387d50fc2) (w 0x18145e884a88f6f 0x2fae31f85b297a3 0xb6a5f6c5210cf5 0x24ba16dc4ad0f6e)))) (q (q (q (w 0x157c0cc47b78b86 0x170c4474bef8362 0x14dc22b85a097e3 0x2fd62e188ce97e7) (w 0x24c25fbc3a70c61 0x2f1c3ee4bf98b86 0x2f163308bc4978f 0x26c646688d91361)) (q (w 0x25ba3efc7f90fbd 0x11442cf4bfb8b7a 0x2ffe2b2859e97fb 0x300622885610b3d) (w 0x12723eccb990fb1 0x2f943c245ad8b5a 0x2e665f184ac8f0b 0x16ba5f2c4bf16dd))) (q (q (w 0x17b43454c038bc2 0x301e302893a980b 0x30264a483871255 0x302e0798bc310ed) (w 0x18ca606c1250939 0x30324e3c677138e 0x100c05c4c0f88ea 0x1b6636c80069823)) (q (w 0xb6a609c5630975 0xe1c2dc4c15870e 0xcde19e8336982f 0xeca60cca1f0d3d) (w 0x110430286310f0a 0x30762b184b69837 0x18b25a1cb430761 0xa1441b4c1f8c0a)))))) (q (q (q (q (q (w 0x1dd43b94c21850e 0x90e121829a8ee7 0x2f66302838717b1 0x2eae082846b1755) (w 0x4aa611c5bd11e5 0x1a7a612c0110012 0x20143ee4c27978e 0x201629a849a8fbb)) (q (w 0x1a22614c1111785 0x198434d4c2b8b52 0x1a9c30b8af6985b 0x19342d74c2f8d52) (w 0x1a9a619c6891863 0x30d657b82310672 0x8225c6c05d1719 0x74c159420983a2))) (q (q (w 0x187e2ee861e8567 0x18721cfc35b073d 0xd6c1cc461d8bba 0xe6e1ad839a8733) (w 0x270a1bfc35906fd 0x74410549c3898e 0xe761ad839c8417 0x7ca300c5db0c01)) (q (w 0xc4407741f3839e 0xc462628c0e81df 0x17a22f5c5d30bd5 0x72410245e98ba6) (w 0xdae1a8836a840b 0x184a1b4c35106d1 0x71c0ef46138baa 0x78e0e381e283bf)))) (q (q (q (w 0x10420f0c1c703c1 0x17545f044118aa6 0x30600a80c097c3 0x1a514c29f1451) (w 0x1b3400346d58daa 0x1e36980068d9b 0x87a369c735043d 0x1cec10f47358e6e)) (q (w 0x9063a08240843f 0xc1a130c74304c1 0x1d8418347378ebe 0x1cee3c683ce860f) (w 0xf3a3a0c78f079d 0x1e541e747438f26 0xf3e3cb83ce8ebf 0x105a3b0c799082d))) (q (q (w 0x1eec27b44178f36 0x192e400864a89ef 0x1d8239bc81b0e6d 0x203c12047619036) (w 0xc1e40783068483 0x192a27bc80f09ed 0x1fe4377464b901e 0x9863fc82608ddf)) (q (w 0x1c1a20bc7f9082d 0x1dd438c47078faa 0x1bc63ba86f08e33 0x1cea369c8070da5) (w 0x2024366473b900e 0x1cd640487348d9b 0x1c723a0c8090e81 0x200c392471d9006))))) (q (q (q (q (w 0x1dd640187788e4b 0x1a3bcc7ef0ef5 0x1fbc10f40078fde 0x1d0e3f78742843f) (w 0x1c3a375c7c70dd5 0x1f1c3be470f8f8e 0x1df63e387a08ef7 0x1b523c6c7c70f89)) (q (w 0x1f1c3af46d58f8e 0x1d963b387648ebf 0x1c42390c7670e41 0xf5c00d47118ece) (w 0xd761ae801a87af 0x6a1acc3590035 0xd3c00d4767921e 0xd6e1ad801a869f))) (q (q (w 0x6a1afc35f0035 0xf6c00d43d387a6 0x1e3e459801a87b7 0x6a3c9c8fd0035) (w 0x246c00d47959202 0x1e6648f801a8f2f 0x6a3cdc9130035 0x239400d47a1920a)) (q (w 0x1f16424801a8f77 0x6a3e3c9090035 0x21a400d47d5919a 0x6600c83dc8037) (w 0xf723f7c88b07b9 0x541ee400f801e 0xf7644e87ee802b 0x1d9a077c1d301dd)))) (q (q (q (w 0x22241a747679136 0x7560ea835e869f 0x1e4a1afc87f0f1d 0x22443ca478f911e) (w 0x1e5645387968f27 0x1e6a3cbc8ab0f31 0x22543d047999142 0x1e8644387ba8f37)) (q (w 0x1f1a3ddc83f0f89 0x220c3ea47c59132 0x6e42f801a8f8f 0x19fa060c0090181) (w 0x127428186531806 0xdcc1ae47d58942 0x14d424d84a108f2 0xa8c1508ab68fdf))) (q (q (w 0xb0c15e81db0ff3 0x5400c89169003 0x1daa401c963001e 0x14841a688078dba) (w 0x52c48b48098222 0x1d7416a414b82aa 0x159c00a480f904a 0x48c1af481b8aba)) (q (w 0xe1c4674849823a 0x11cc1c486ce90d3 0x236a445c4ab095e 0x11442cb489d8c0a) (w 0xd62466c5671167 0x239625089df08f2 0xaea47ec9ad1309 0x4cc25c490194a6)))))))) (q (q (q (q (q (q (q (w 0x99413780d2920b 0x11bc2368ab49213 0x244e21e83b4921f 0x5d448dcb4d0915) (w 0x145455ac105123f 0x303e2a284bc9807 0x28f44ff8a650579 0x1b4659086d0986f)) (q (w 0x2c860fc81ff156d 0x1b3a61cc66b0d4d 0x152452f4c3b826a 0x10cc21c83ce94bf) (w 0x63e073818e987b 0x85261fc10102e9 0x1a8a620c17305a2 0x161a621c6030a8a))) (q (q (w 0xd32622c6310d2e 0x17543164c47850e 0x71c1084c498ba6 0x1c243fe4c4b8392) (w 0x1ccc3848c40989b 0x1f5c3fe8c449883 0x51c00386f8988b 0x1d7c3f385ea828f)) (q (w 0x297c4f68582989f 0xb5252fc5050a92 0x314e09a8c51854e 0x160a62ac5050905) (w 0x31662828c578a92 0x1a3262dc56d1005 0x1c37a4c5d8cde 0x315e2848c568deb)))) (q (q (q (w 0x12d21fec3fd0171 0x7f42db4c5f8aee 0x318e1c983c098c3 0x2642632c3ff0d19) (w 0x14e450b4c678722 0x15d42b78802942f 0x31ae07a86d498d3 0x16ca636c1fb05ad)) (q (w 0x10e42c44c6f8c0a 0x174c2ea862a98e3 0x30ee09c8c3a98e7 0x286a63ac08102e5) (w 0x144c2c44a1b82c6 0x31e62ec867698ef 0x293a63dc6290b11 0x15d425d4a4f82c6))) (q (q (w 0x31fe332867a98fb 0x32060ae8163122d 0x1a6a5e6c1671799 0xbf2641c25704b2) (w 0x1e72642c2cd0552 0x130425b479d8e76 0x1abc5564c8788ea 0x322e19f8c389913)) (q (w 0x31e2646c6470b6d 0x71c1094c798ba6 0x1bd408c4c8f8392 0x1bd602985b68233) (w 0x324603a810902e9 0x324e20784130b65 0x1a9a37ac0510de9 0x3256335833f0aee))))) (q (q (q (q (w 0x1e4264bc57712ed 0x3d42954c99885e 0x1d0c36787bf01f2 0x175434c4c9b8f22) (w 0x19a434e4c9d8bb2 0x11d424f4c9f864e 0x328e04083b29943 0x153c2c3840d0d31)) (q (w 0x329e1938346994b 0x5d2654c0e10231 0x1bc5af4cab8102 0x32b6015821296bf) (w 0x3a607c80e90909 0x852657c2390cfd 0x85a658c7050e5e 0x3292659c17516aa))) (q (q (w 0x5941714cb58c7e 0xe042a284ba996f 0x1a6a65dc1331973 0xfec29f4cbd8cd2) (w 0x18545564cbf893a 0x330e2fa8a189983 0x115406c4cc58632 0x641ad4cc7818a)) (q (w 0xf841f289869993 0x9dc13e873c9997 0x333e3578cc4999b 0x6400780150f35) (w 0x2a9c1da4947928e 0x334e3b1833299a3 0xd2c66aca990429 0x336632686aa99af)))) (q (q (q (w 0x12e266dcbcd096d 0xd1a66ec39502ce 0x11d425e4cdf8ee6 0x2aa6554858899c3) (w 0x120a64fcc9f1469 0x2d840ba4ce388da 0x306660c834a99cb 0x1a72673c7d90429)) (q (w 0x7f41094ce9937a 0x33b61c084ba99d7 0x2b6a677c3d90a7d 0x19bc3454a95952a) (w 0x2ab41388c3499e3 0x1a2a662ccc51872 0x33ce1188ab90bea 0x1f8a67ac6611581))) (q (q (w 0xd046174cf78eba 0x2ba628d8ae899f3 0x1d7a57ccaf9068d 0x1e4267dc54f0a92) (w 0x121a67ec54f0a92 0x11b462a4cff93fe 0x11d4261849a98ab 0x24161c089049a03)) (q (w 0x160a681c5771261 0x1ab450c4d059412 0x2d565aa81729a0f 0x1ab461c4d09842a) (w 0x1dcc620834a9a17 0xa1c2c387d71a1b 0x344620c84649a1f 0x1622689c5130b05)))))) (q (q (q (q (q (w 0x146c2c1443b8876 0x177c351896a9a2b 0x25fc2c34d178bba 0x160268dc1751a33) (w 0xe546644cd199a2 0x265c16a4cc98722 0x47c1ad4d1d8ed2 0x348659985849a3f)) (q (w 0xd324e2c4751389 0x348e2f28b2d965a 0x12d2692ca930699 0x1622693c3910aea) (w 0x1c0c40c4d298fae 0x1cb639682149033 0x1272190c1fd0641 0x7f466b4d2b823e))) (q (q (w 0x280650084849a5b 0x34ac1ad4d2f8b06 0x271423a8395076e 0x34c6138861c876f) (w 0x341a699cc39155a 0x29b41a54c6598ca 0x1a6269ac66114db 0x1a624f6c58313da)) (q (w 0x14e44db4d378cc2 0xd043524d398be6 0x1c245874d3b8c2e 0x34f605f80d2961f) (w 0x5ca69fc7dd0ed9 0xedc25a4d4180e2 0x2f0a1dbc4750982 0xe9c0b94d43820a)))) (q (q (q (w 0x35161c084b4874f 0x1f9a649cc930b0d 0x351e2f483690ef6 0x3526194820105a5) (w 0x30ec6a5c20305ad 0x353639e87390daa 0x353e20684090b65 0xea40ba4c939926)) (q (w 0xd441d588fa9aa3 0xc406c4d5386a6 0x15b425a4d5581b6 0x3566211839a9aaf) (w 0x14b4075800f06b5 0x18c24c849d0a66 0x357621e85809ab7 0x14f62a183d50a79))) (q (q (w 0x36406d80310171 0x150e29088608063 0x15a46afc44b0b3d 0x181433089c89ac3) (w 0x6cc13780ca9393 0x32e1ec855f036a 0x91c01c84010171 0x1a22137c0d501b6)) (q (w 0x15142544d638d7a 0x359e29a84a09acb 0x306a6b4c8230d3d 0x16c1cd4c1b870e) (w 0x132c0a98a129ad7 0x35be4ce85849adb 0x12aa6b8c6410955 0x35ce2c187af8f5e))))) (q (q (q (q (w 0x1a2a6bac159096d 0x2afc40e4d778bf6 0x35e628d89830cc2 0x18ca6bdc6411581) (w 0x23c1ae4d7d8886 0xa2c2218b349aff 0x12dc210839a9b03 0x11f46c2c4b91b07)) (q (w 0x181c1c285b29b0f 0x362e302869e9b13 0x18c46c6cb330b11 0x2b043208d729b1f) (w 0x2b7e56f867e9b23 0x16e26c9c9ff15b1 0x2f8c4bc4d95945e 0x181436d8d6897c7))) (q (q (w 0x18fc2db4d6992f2 0x1ed44cd87df0cf6 0x144c23589790f62 0x5841af4d97870e) (w 0x11d425c4d9982b6 0x36761b884a09b37 0x367e093811f06bd 0x160a6d0c387095d)) (q (w 0x10443b04acf959e 0x26f44c9860b0706 0x1d864fd85b28823 0x14ea6d1c9fb0b6d) (w 0x11d424c4da587a2 0x2e262698b889b4f 0x36726d4c07d1835 0x29745db4dab89a6)))) (q (q (q (w 0x1e041d94bb79326 0x36be29a86909b5b 0x2f626d8c07d1779 0x11c46b94db388d6) (w 0x36de28385471b6b 0x178c577899d0cfd 0x32bc1a64db98a2e 0x13bc2788484995f)) (q (w 0x36ee09e84ac89e3 0x126a6dec29f0579 0x16da6dfc4990082 0x5ba6e0c7590fbe) (w 0xe6c25e491b9236 0x3716081816e9b87 0x371e08285150915 0x26b62a6832b1359))) (q (q (w 0x1a6a6e4c1bf0b35 0x202c1a28dcb960e 0x192c3ff876b103a 0x19841ab8355053e) (w 0x15345ab464b8656 0x373652282bc96af 0x6e230bc6170d51 0x219a6e7c6a904e6)) (q (w 0x135c4ef4dd18222 0x117c263859693bf 0x37560e085989ba7 0x1af46ebc4630b39) (w 0x11d426289ba9bb3 0x377614880d29bb7 0x1aa26efc42d0b31 0x29a26f0c6150ace))))))) (q (q (q (q (q (q (w 0xdd41e04de38d6e 0x167c20f81b89bcb 0x37a608882bc9bcf 0xd441aa8dd1090d) (w 0xd5c1a98c609ba3 0x37b62b586a89bd7 0x37be30a85790d51 0x24426f8c7510579)) (q (w 0x1dcc1a64df38b7a 0x37de3358d3a9beb 0x1aec335834117a5 0x37ee229859e9bf3) (w 0x12e26fec9a902dd 0x12da6ffc4b70842 0x37f42564e018986 0x2a060de8a809c07))) (q (q (w 0x22c2509c4c91425 0x169424e4e058b8a 0x382630185b29c0f 0x382e24d83fb0939) (w 0x380265fccbf0935 0x34741a34e0d8ae6 0x3846142834a9c1f 0xc4e189830f0d4d)) (q (w 0xc7a709c6611439 0x140c6e44e15861a 0x26845e385b29c2f 0x2f1e1ab83530c0a) (w 0x128270ccb2b1161 0x2046734e1b8a66 0x38760e0859e99cf 0x387e25a8063096d)))) (q (q (q (w 0x58c710c3970975 0x11d42618e1e9c47 0x389e1958bc69c4b 0x662714c0610971) (w 0x19847134e2b8022 0x1afc48e89191222 0x359a713c6b50d76 0x1a9a4dac9b50b52)) (q (w 0x2a3a716c6a31a62 0x190c717c7e30eba 0xd4c3028bc70b76 0x16ee19581fd06ae) (w 0x384a51cc1fd1471 0x2ec0dc4bc78a9a 0x130450b4e318646 0xe5c25e4e3388ea))) (q (q (w 0x35966b2859a872f 0x286a71ac64f1c3d 0xe5452d4e378aca 0x29aa71cc4e102ae) (w 0x15ac2ce44fd89fa 0x36760928d9c94d7 0x126a71dc5630b2d 0x17b46784e3d88f2)) (q (w 0x38860ab8e2099e3 0x180271fc0f30315 0x11e453e4e4184a2 0x39162ad8a609c87) (w 0x14026e6cdcd090d 0xaf2723c55d0ce2 0x10743544e49947a 0x193c3444e4b8836))))) (q (q (q (q (w 0xfcc1fb84991c9b 0x39460df85989c9f 0x238a729c5c505f1 0x38146f5ca5d1bd6) (w 0xcac16a4e55922a 0x4f472cc29f1caf 0x16ee2dd88b09cb7 0x20c472ec56b1c39)) (q (w 0x7f4143821500f6 0xbd417988471162 0x397e53482f89063 0x397a730c66b17a5) (w 0x39543948831041a 0x247470288e3122a 0x171448a4831922a 0x238c41885bb1cab))) (q (q (w 0xa2c22086308b77 0x24542dd8df29063 0x397e12786008b77 0x24544718e270b75) (w 0x389e23d8e1e8b77 0x37ae6f587811aa5 0x24542e185bb085a 0x16ec72a88b08b77)) (q (w 0x3956552876c8b77 0x1ed43c385c51c31 0x240c42388fb1b76 0x16ec26484e309be) (w 0xd441aa8353122a 0x10f46f544df91c6 0x137c48385c311f6 0xa1c31844df9c0a)))) (q (q (q (w 0x25e44ca8d528b77 0x238e1aa88fb087a 0x1a7a6a9c3230369 0x137c6f94deb93de) (w 0x37ce3578df689bf 0xf02662c6af1989 0x55c25d808f0836 0x3816047818a9bef)) (q (w 0x245270cc39b0969 0x136c6ce44df89be 0x4942628a149b3b 0x369e1b88da6942b) (w 0x398e23d856f096d 0x2452732c47b096d 0x4747214e6785de 0x39ae1438df49cd3))) (q (q (w 0xb8a736c6051831 0x28ec1714e6f867e 0x39ce216859c9ce3 0x1a2273ac6bd1465) (w 0x39de33585ed0d5e 0x39e6301866b16f1 0x26da73dc5350931 0x39f629a89b78d62)) (q (w 0x31ba660c5671981 0x7ca1abc35706a6 0x399c26f424b8496 0x180c55e8e6e98df) (w 0x2af62db85b303ea 0x267a733c0970781 0x26cc16b4e7f8216 0x3c00c87929d03)))))) (q (q (q (q (q (w 0x2ada49cc939002a 0x352416b832501c2 0x13bc1e74ab785a6 0xcc451a4e8387de) (w 0x9741024e85865e 0x27b2743c5b30b6e 0x44c36c4e898cc2 0x144c5984e8b81fe)) (q (w 0x5400c87ba9663 0x3912746c855001e 0x662722c52f08f6 0x1ac45e94e8f861e) (w 0x112c22b80149d23 0x3a5619b8b669d27 0x265c09e89b305a9 0xc241184e979326))) (q (q (w 0x3a663468689049e 0x355a3fcc7f90579 0x3a3c0d94d5788f6 0x29ee3308a7a9d37) (w 0x3a760ac84cb0975 0x77a74fc5fd0b5d 0x1b5438e814118da 0x1872750c73d0e72)) (q (w 0x312a139c2730852 0xe1c14385b70fb2 0x7340e485bd113e 0x71c0e582ba8fb3) (w 0x3a964c989789d47 0x171443e4ea78f96 0x3aae28d8ac09d53 0x323a5ebcbd70b6d)))) (q (q (q (w 0x170c446808116aa 0x323e21e8aa896ab 0x228a756c70702e9 0x13044e24eaf85d2) (w 0x3ac60b284bc938b 0x3ace23181c301b5 0x312a75ac07b02e9 0x172444f4eb7850e)) (q (w 0x2bf42554eb9911a 0x2d5465d8d0e95fb 0x227c040843d160a 0x2d562e185bd111a) (w 0x32ee23a84c114f9 0x16d275bceb710f9 0xe046094c27984e 0x2a3c2db81331152))) (q (q (w 0x7244cb8a5d05ae 0x3ae20e5c1cd0396 0x84c6258081050e 0x72426481cb0e52) (w 0x21f47578885038e 0x71e17a883d05e6 0x225c0e4865d16a9 0x21f417a883d038e)) (q (w 0x71e757888505e6 0x726355864f0979 0x72e0998381181d 0x22320e6c5451781) (w 0x71c44985c30fb2 0x153434c41c79d52 0x144c4dc47d98cc2 0x71e0e388a2907b))))) (q (q (q (q (w 0x162243ec4f90a7d 0x3a8c4404885887e 0x26920e3ca3d038e 0x144463848818d7a) (w 0x224e3578c04911b 0x168244bc64f093d 0x190456548a98836 0x12125aacca50812)) (q (w 0x171475b4c0f948a 0x16f444f81c70e56 0x227e67685b6838f 0x312e0e184630b3d) (w 0x31c623a84bf1009 0x211a0e3c1c71145 0x100c720484798de 0x31be23a8e009147))) (q (q (w 0x369a652c4c71c6d 0x136c7344ced8982 0x233635b88cc9b4f 0x393a700c4751c19) (w 0x174c7414e0d87ea 0x269e29889a69c6f 0x361a3f7c4d30fdd 0x19ac6324d878022)) (q (w 0x239609288e498cb 0x33ba627c5d3189d 0xa0c6914cef87a2 0x10462a984109a47) (w 0x4b6096800b0261 0x332a098c6ad18c9 0x10c42084c658a3a 0x230c05188388823)))) (q (q (q (w 0x230c04889168147 0x2f2e0758bca8123 0x332e2828511079d 0x31ae0e3810118d5) (w 0x2ace5e78ab31095 0x2f3e0ff806f0425 0x2ab2364c1c70d91 0x1adc6eb4e418d62)) (q (w 0x121452282c29baf 0x3a02727c6890a06 0x36ea734c9971326 0x2041c381711352) (w 0x4dc2564e83827a 0x1a9a751c38708e6 0x26a44c24ea9867e 0x4f45f449a982de))) (q (q (w 0x19ec5898bc29d5f 0x16d2589c6430c92 0x96412b8b27964e 0x3ade1c385b284b3) (w 0x1a4275cc66b0cb1 0x165a75dc5f50632 0x312a75ec45f09a6 0x12aa75fc5630996)) (q (w 0x240974ec1826e 0x1f042ab412f8022 0xe1c2564ec38e82 0x347e0938d1e9d8b) (w 0x120a763c47b0979 0x1b6436483cf0a16 0xa9c16b4ec9838e 0x26042414ecb827e))))))))) (q (q (q (q (q (q (q (q (w 0x26064cd89ff0a3a 0x71c36586f30229 0x3b3611a81e2822b 0x166a767c71b03c5) (w 0x1ab455648a99152 0x4fc0a081149da3 0x9743184ed3827a 0x12fc73d425584aa)) (q (w 0x18c411c8c4e84bb 0x27bc5e04ed58c56 0x347668e834493df 0xb5416980510289) (w 0x18403284ba828b 0x15c02d84ba80c3 0x399e1b98e669daf 0x3b6633385510d31))) (q (q (w 0x71c2a885531469 0x3b76150898c9db7 0x1a2276fc6b11915 0x194c24f4ee18bf6) (w 0x161c1f185829dc7 0x2f860e38be09dcb 0x2c82400c1c71001 0x71c3654b21838e)) (q (w 0x1e0e380068d97 0x243a366c1c70d99 0x71c36c490f838e 0x1b3e0e386ce8db3) (w 0x1cf236ac1c70da9 0x71c39f473d838e 0x1ce60e387388e7f 0x1cd2369c1c70da5)))) (q (q (q (w 0x71c10f4735838e 0x222e0e3888a843f 0x327a0a3c1c7028d 0x71c51a4c9f838e) (w 0x33360e38ccc946b 0x46264dc1c71935 0x71c6544119838e 0x30ee0e38c3a9953)) (q (w 0x2ada6a6c1c71a99 0x71c7424ab7838e 0x1fe60e387f89d0b 0x3a82745c1c71d15) (w 0x10bc51a41c7838e 0x2164262894a9d43 0x130c26e884e9dcf 0x13444264ee79dce))) (q (q (w 0x10f45064ee99266 0x215c26e893a941b 0x3bb63ba83689dd7 0x1cf2777c7430f7d) (w 0xe2c2db4ef18daa 0x3ba67738ee89de7 0xf3a77ac10b15d9 0x337c4124ef79d16)) (q (w 0x21436586e69df3 0x77c36a871e810b 0x1ce439282049df7 0x3bf621e86308e4b) (w 0x3bfe2a385051a5d 0x26a2780c54d0d3d 0x543e24f03827a 0x1f164a98019001e))))) (q (q (q (q (w 0x3332782c6d9079d 0x3c1e1a3834d064a 0x3c2621783830755 0xb5c785c6470b69) (w 0x3c3e3ae8f0d94ba 0x3c4623e815f096d 0xcc789c3f50781 0x3c561b68e0b1b7e)) (q (w 0x21b278bc6510d11 0x1b8278cc10b0206 0x66278dcbad0c86 0x62a078c0f109fe) (w 0x27e227fc1571dae 0x27e60ab80611dae 0x149a5b7c15916dd 0x3bea293c73b0f7a))) (q (q (w 0x3c7615d82bd0056 0xc6a37bc6cd0ded 0x334a78fc2210456 0x151c3c84cd3843e) (w 0x4445bf4f218a96 0x2dfe4cd8a3d0a42 0x3c12791c3370d55 0x136c2504f2586c6)) (q (w 0xa7c09e82d49e4f 0x176c2ef868a9e53 0x1a2e0fe8acc8bb7 0x257a795c6611341) (w 0x1c240b84f2d8b7a 0x389423a8e189e5f 0x3cce2f28a349e63 0xaf479ac6471d6d)))) (q (q (q (w 0x25e279bc75114ba 0xe1c1d54f3993f6 0x3cf654b82169e77 0x852734c13d1cd1) (w 0x1041bf4f3f80f6 0xb5c3248dba86ff 0x3d0e1be80449e83 0x35b27a2c13f0955)) (q (w 0x3b41ad4f4788ea 0x26b425740418082 0x11d412e4f498a9a 0x14d423a8dbe84bb) (w 0x3d362b586a29e97 0x25e27a7c6051df9 0x26264c989bd1312 0x283c1a24f518ed2))) (q (q (w 0x183c7458e369ea7 0xaf433c8adb0406 0x266c566869b143a 0x1dac4cb89bd147a) (w 0xcac14f83450ed2 0x144c3d54a1d8cc2 0x3d5e0408cd69eab 0x2e625f1c38717c5)) (q (w 0x2f4a5ccc38f0282 0x32341694f59867e 0x3d6e3ae8a5d191b 0x85a7aec1530975) (w 0x1947144f5f8102 0x264c52e8be29c53 0x3d8e3048a349ec3 0x3d362ee85df1e99)))))) (q (q (q (q (q (w 0x26b44d9880f0d3d 0x203e2a6813d0656 0xaf416a80e11e39 0x2bfc101829f0d16) (w 0x1d443ae866115ae 0x3cac40e899b104a 0x264c7624f658656 0x3a1c36a87269ecf)) (q (w 0x26cc2d88ab09ed3 0x203c2a689ad1e92 0x2f82407c13d0656 0x75c1614ab18a0e) (w 0x25e43228eb69e93 0x10f42a685809ed7 0x3dbe5178eb69edb 0xd327b8c53f0931))) (q (q (w 0x2edc37f4d059a0a 0x3dd6672834c9ee7 0x2f027a6c6b51e99 0x1f7475b4aa39546) (w 0x2f04551881f0c8a 0x24a27bbc3870c0a 0x22fc14385c3141a 0xc8c68b85450b8a)) (q (w 0x177c32d896b0d4a 0x254a2eecf2d0bba 0x17764b585dd1e9a 0x177e3b489970d15) (w 0xcac6964953868a 0x2e3e5c78aee92d7 0xc6c174896b11e1 0xa1c2e189290102)))) (q (q (q (w 0x89c2ed85c5117e 0x21542ee865b045e 0x3d9446c42279e5a 0x243417682f311e2) (w 0x89c4b38f2d0bba 0x34d43b98c44845f 0x38da2edc43d069a 0x2f0456d86310862)) (q (w 0x1cfc4de899b0fee 0x17943b4876b0ede 0x24342e88afb069a 0xcb419386050cc2) (w 0xa1c2e189291a6a 0x89c4b3822f117e 0xe6a113c5dd1e5a 0xa1c4a9422f80be))) (q (q (w 0xcac2de895f0ba3 0xbd447888bf11b2 0x177411382ef05ee 0x177607b8d4c844f) (w 0x5ba42acc3b0e71 0xa8415d48bf826a 0x23c615282d291b3 0x24362a7860f0d31)) (q (w 0x16da494c6d30fc9 0x1e74224495f9642 0xed41f485888893 0x1b343a2479d886a) (w 0xa36146807700e2 0x2e9a3a2c3271979 0x2041da4967898e 0x345e2308598974f))))) (q (q (q (q (w 0x38de39c81fb0d9d 0x1b3a796c2870689 0x141c61e4f4d88e6 0x1b627bcc5830b0e) (w 0xb627bdc1370276 0x199433c4f7d83fa 0x3e061f285ea9eff 0xd127c1c6611781)) (q (w 0x30f42c34f858506 0x3e2628885889f0f 0x4f4026804b1e81 0x166c23084e69e83) (w 0xc8c1a34f8b8b3a 0x3e3e0b28be49f1b 0x3e4619683270e79 0x26827c9c6050b71))) (q (q (w 0x3e5e3028f9597d6 0x16e24c0c46b1301 0x18fc2da4f9983ea 0x3e763028bc11f37) (w 0x19fa7cfc1fd1ec1 0x145c21d4fa187ca 0x3e8e0a086ce8877 0xaea5ccc2031731)) (q (w 0x1d441a28acd041e 0x1be2107c7730eba 0x122a37cc145000e 0x44c3674fa586ce) (w 0x89e11389629f4f 0x258e209840b0c61 0x30e276fc56b1dbd 0xe3c2564fa98d62)))) (q (q (q (w 0x338a7d5cf7b0db2 0x1efc2944ce389de 0x1ec10b47438e86 0x3ebe02a82129f5b) (w 0x8527d8c32b0d35 0x1b22766c2131d9a 0x2b527d9c025074a 0x5c42078025074a)) (q (w 0x940ba43a5895a 0x261427883a49f6b 0x11ac242848707d2 0x3ede0828860874b) (w 0x237c46a8edf11c1 0x1b241c183ce9f73 0xd4c09d81371ef6 0x239c76f89309f77))) (q (q (w 0xd9c1c18f049f7b 0x3f062708a809f7f 0x43c286851f1e09 0x32b60108cac9f87) (w 0x3f16010802b042d 0xb0a7e3c363079d 0x8e410b4fc983b2 0x1bde42386f69f97)) (q (w 0x44441d405380a6 0x1836306869e9f9b 0x19a7e7c5fb0b5d 0xe0c1b44fd1817e) (w 0x1ef43df873b0ef2 0x1e42294c3e90a52 0x19f23bcc51d0a16 0xfa4364467d8cca))))))) (q (q (q (q (q (q (w 0x120a3dfc485090e 0xfac33f4fc79f8e 0x17b47a48c329fa7 0xd8c1c48fbe9e93) (w 0x6e421486aa9f7f 0x3f5e08888789fab 0x84a7d7c04d1f5d 0x3ebc25680510092)) (q (w 0x3f661f586329f5f 0x92e2d7803b0495 0x3f6661e8fd9079d 0xa8c1508b210b69) (w 0x4fc2564fdb8c8e 0x1a2c34b85b89fbb 0x1cc1d84fdf83fa 0x7f42dc4fe18712))) (q (q (w 0x3f96057819e9fc7 0x31427e1c0fd1f85 0xa1c3194c51827e 0x8c611382309fcf) (w 0xcda060c2270181 0x89c55c4337844e 0x30d61138c349573 0x52007c227001d)) (q (w 0x89c00c4015844e 0x206e113881a8033 0x33ca662c2271989 0x89c6ad4cf3844e) (w 0x33261138cc89ab7 0x3a5274cc2271d31 0x89c7494e95844e 0x89e1138f229d27)))) (q (q (q (w 0x3c8e108823d03c5 0x1cf27f4c00f0f8d 0x3a147614feb8652 0x3fbe28f8ec29fdb) (w 0x3c7f8c0190f29 0x3fce22b844b1d26 0x21c23e1c21f0f85 0x21ea7fac851020a)) (q (w 0x210a7fbc85d020a 0x3fa2588cb111f9a 0x21827f4c019002a 0x44443a4ff98222) (w 0x3ff6088887a9ff7 0xd7a7ffc7f70c59 0x18aa800c00f0032 0x34ec61a500387d6))) (q (q (w 0x185e1a086169a77 0x8c2667cccf1a75 0xfdc3444d3b8682 0x401e74d81b8a00b) (w 0x2862804c14f018e 0x28dc355500b8bf6 0x3a1a155c6510556 0x1342564a378dea)) (q (w 0x403e32182baa01b 0x3fc600780151fe1 0x2352808cfd711bd 0x19ea809c8510216) (w 0xe24256500fa01e 0x405e13981b8a02b 0x236a6e7c3411b9d 0x34ea80cc8570216))))) (q (q (q (q (w 0x1aa280dc6ab0ce6 0x373c61a501d8c06 0x40560a09014a03f 0x20a2810c1bf10e1) (w 0x373c55c5023837a 0x409614181de9b9f 0x345a813c71b03bd 0x3b7c4574d1789c2)) (q (w 0xcd41185029918a 0x145443d43358676 0x40b601787bea057 0x3c00c80150035) (w 0x2c6658c8844a05f 0x1f1227bc66309ed 0xafa818c5710af2 0x3f32819c487205a))) (q (q (w 0x40b41614fcd8216 0x400600a9000a05b 0x3f1a81ac6090c61 0x43c07e8fc30db2) (w 0x38162708e049f87 0x1b62792c3671e49 0x2b527e3c0f90212 0x18fc4d0503786a2)) (q (w 0x199c3a150399d6e 0x3b5281dc38d1782 0x18941a2503d885a 0x19e457f8f910d36) (w 0x320c1a2503f8cc2 0x41061f183aa9907 0x245a821c1331cdd 0x21620adc16102b6)))) (q (q (q (w 0x3b120b0c877020a 0x171446e49fb93f6 0x2cce5998630a08b 0x2802823c3e90e85) (w 0x28062358b570a2a 0x27a2824c5c71259 0x208c7ce49e98d5a 0x412e3da86db0fbe)) (q (w 0xb9617682e511b9 0x41360a4814f122d 0x413e229845b1005 0x121c5a6cb4d133d) (w 0xe9c2c4505188d6 0x36ea1d3c13d1b76 0x2d345e14da39b46 0x21dc235816110b2))) (q (q (w 0x2f0e23185a0969b 0x2d6a829c5691005 0x9ba82ac85902c2 0x15c44015057817e) (w 0x15344d68984a0b3 0x1c1c36d83a4a0b7 0x41763aa875b13fe 0x3f0a82fc52110ed)) (q (w 0xe0c6d650618aa2 0x18145f54dad8822 0x418e28a887697d7 0xf3c832cb990db1) (w 0x1b3c790506792f6 0x41ae3b987fca0d3 0x1ee25c0cb811ed9 0x20644cf4f2f9e5e)))))) (q (q (q (q (q (w 0xe3c10182da9edb 0x41be10186cea0db 0x419e4c98a5d20cd 0x20327a0cf4102e5) (w 0x41c62a58433071a 0x3cca839c51316b5 0x41ac1a54f338bc6 0x40540388b70a0eb)) (q (w 0x41447df8ad296e3 0xbcc5a688f4a0a3 0x264c3e683a6969b 0x1eb43d189ff0e12) (w 0x120c5b88f24874f 0x11ac6b9854b074e 0x314c82843a7827a 0x13bc42c813d20ba))) (q (q (w 0x2dc642c81611e06 0x216409e846b20a9 0x19ac7484b7196e2 0x2dc4191832b12ea) (w 0xd2a5b8c95712e6 0x2dc48244e9184f6 0x151c07c83a696e3 0x216409e846b1ae6)) (q (w 0x414630d86aa874f 0x246c38483a31a51 0x418c1d3816f15a6 0x2dc48248859027a) (w 0x137c17988f5169a 0x411410689f105ca 0x2d363c383b2874f 0x1a825b8ccf91869)))) (q (q (q (w 0x1ed436d87df1046 0xe342a9860f0952 0x15742b388028d43 0x34a62bc905899f3) (w 0x1d743ef8f3505a9 0x3cd676287b90f6a 0x411629785371fd1 0xe0c7098aa115cd)) (q (w 0xcb46414aa18aa6 0x41667bd83ce9907 0x41760dc82730d55 0x216483bd05f0f55) (w 0x26ce4d982bca0f3 0xe9283dc5531e49 0x1d3c4c9870714ae 0x1b8443b43a58e8e))) (q (q (w 0x30dc3808170a0fb 0x3c1483fc02f0046 0x28f46f48878a103 0x420e19582d50eaa) (w 0x2802842c11110ed 0x29146f450878222 0x422e14f8ad92113 0x19fa4cac9950755)) (q (w 0x42362908de913ea 0x423e28e850b1469 0x25e2494c9290bd1 0x1d825cec43d173a) (w 0x3ddc1c389790c7e 0x4246302854d0ec3 0x2b92849c4430b11 0x20c2572cad90a2a))))) (q (q (q (q (w 0xa2c60d50958fee 0x425e17588589837 0xa7c614d0891851 0x42662288802a113) (w 0x21da84dc5f10c79 0x11ac84b88f52112 0x21da84bc3a712e6 0x427e47a909da116)) (q (w 0x428656d89bf178d 0x428e03e828b1ee9 0x116c4b690a59072 0x22a42af880308b2) (w 0xe8427385a10b36 0xcec17144e782d2 0x42a619f88f4a14f 0xe9c84b907712e5))) (q (q (w 0x425e22c85a0a0ef 0xd1a855c55d1005 0x4f45ad4ce599ca 0x42be51e8de8a15b) (w 0x3c1283bc5c520ed 0x38b2858c38f071a 0x421c43b50b3883a 0x1ec46c98876a16b)) (q (w 0x42de14f8dcc9b27 0x3c942a886671eed 0x3cd40a0813f216e 0xcac23586050d42) (w 0x21da85cd085216f 0x42bc3aa50bb9bd2 0x42f62218630a15f 0x40ce51e89ff2065)))) (q (q (q (w 0xd1285fc29f1c91 0x31406d50c18dc6 0x43163c2862aa187 0x4054792850d0909) (w 0x264c2088a5718a2 0x37343a3874f132e 0xcac43b81111bd2 0x1ac435e897512da)) (q (w 0x245483b846b12ae 0xe9c42c8a3f053e 0x28fc235909d125a 0x14a2863c3a710b2) (w 0x121c24284ad005e 0x27fc36d8de9057e 0xb543aa875b147a 0x431a294c29f08d6))) (q (q (w 0x30c11846db8b8e 0xa4c1478230a18f 0x1ec48068170a193 0x4202806c13b0e02) (w 0x415416182a30a3e 0x42c0b489151bd2 0x121c8238484a103 0xe948408876a08f)) (q (w 0x1b6c085891508d6 0x25d42a88553074e 0x420683b89570d62 0x24542358f251b99) (w 0x3732865c3a70216 0x3ed43df50cd8216 0x43344c6874f14ae 0x11ac86590330e02)))))))) (q (q (q (q (q (q (q (w 0x154c1d3810b122a 0x255c35889750aa2 0x1b6c840813720ee 0x10dc03b90589f6b) (w 0x1ea43c383ab0762 0x4dc2358f25090e 0x27fc8168486a0b3 0x1f8c3ed8751205b)) (q (w 0x191c82c86050b66 0x420409b84a71f6a 0x1b6c085891508d6 0x154c35e896d074e) (w 0x255c35889750aa2 0x40945b14fb5a0ee 0xfa41e787210586 0xe944ff8487090a))) (q (q (w 0x3ed4000813b201a 0x25d44b685530aa2 0x11ac4ab86b10d7a 0x41dc0858915041a) (w 0x41a2390c3a70db6 0x42fc47a4fb5911a 0x1fdc76a860316f2 0x1c0438285110afe)) (q (w 0x19d4235816f16b6 0xe9c2a2810b122a 0x19ac36d85470a96 0x15344ba86af12da) (w 0x4122806d0770e42 0x403409d84a720b2 0x151c4ba86af12da 0x41dc390854d0a96)))) (q (q (q (w 0xe9c36d810b122a 0x403608589a88e43 0x409636d898d074d 0x41a61f48b7b15a9) (w 0x3efc1f48fb3071a 0x295c2548487090a 0x1d1c3a789930e0e 0x3ece085891508d6)) (q (w 0x12143df802520d1 0x207438489ff090e 0x2a8c5e0838d104a 0x3ecc81286431eee) (w 0x11ac80681370276 0x1af44b683a70216 0x41dc4ab86b112ea 0x1b6e48a86db0e42))) (q (q (w 0x4122806c6671781 0x25b436d86671eee 0x255c35886bd12ea 0x21da36dc72120ee) (w 0x1c8436d8ae595ca 0x200a36dc3a708d6 0x200a390c52f0a6e 0x2fcc2cd8d610a5e)) (q (w 0x2d62812c92d13b2 0x3bc2834c203071e 0x2fca840c3250652 0x2fce4ab892d13b2) (w 0x42fe6b0855f1005 0x3faa6bec28b1af9 0x42141d34feb864a 0x15441958528a197))))) (q (q (q (q (w 0x12142078fee8a53 0x264c52b84ad09e2 0x21dc6f487470e9e 0x433651f88589fdf) (w 0x433414f85291fdd 0x19d41d3846b2196 0x40927f7d077122a 0x40964ab8859037e)) (q (w 0x407c867c66b1dc1 0x3c94281855312ea 0x1d3c52b84f1090a 0x432c6e69025057a) (w 0xa7c0a0813f037e 0x15147f78133147e 0x229448a83a708d6 0x255c83b88590db6))) (q (q (w 0x1ee43a890ba9fdf 0x42ee14f8133130a 0x27648128bf3217d 0x255c42c81bf125a) (w 0x170485c896ca04b 0xe9c8669025122a 0x37a285cd0770db6 0x140c43b8111181e)) (q (w 0x1a24127901e981f 0x25d4335856b1442 0x42ec0df8c0f2172 0x11ac7f790cd053e) (w 0x216436d88a5074e 0x4332127c95720ee 0x93c1d3846b213a 0x6ec5c682e2849f)))) (q (q (q (w 0x1a3418d82af061a 0x1ff2157c3350cda 0x3b141b44fef9bea 0x30dc4c9907f0eea) (w 0x1c0437f82c30f22 0x41540b783a50a3e 0x42c0b4891508d6 0x3b8415743a590ee)) (q (w 0x112c22b88030cda 0xabe4528f8b0b3a 0x1dac7c5ca3d2059 0x20e4145902d869a) (w 0x416449682af0382 0x128c23f85c112da 0x1b6c48a82b508d6 0x4cc2a2810b02d2))) (q (q (w 0xe94253813b026e 0x3b7c4ba85530aa2 0x93c47a895720ee 0x1b3c38542af874e) (w 0x69c0d1801f0322 0x1eb4384871902ea 0x140c60784850542 0xe9409b813b055e)) (q (w 0x245423585530aa2 0x93c43b83a70216 0x255c83b8edf12ea 0x70441c42af91ea) (w 0xb0a1d2c4e72146 0x3ecc3fc84e78046 0x5d4806832d0506 0x1c0440e8347069a)))))) (q (q (q (q (q (w 0x25b41d28f8b0ed6 0x11ac251847f0b82 0x4ec09b8975122a 0x42c4ab8edf1352) (w 0x8c11d8efa874b 0x1c640ba82c3034e 0x12143d687090ea2 0x4dc09d83a50a06)) (q (w 0x83423582af1352 0x42c36d891520ee 0x93c43b83a711ea 0x153464589748477) (w 0x8ec57282af8a8a 0x1b6c83b846b11ea 0x42c781423b874e 0x37a459c8e7e874b))) (q (q (w 0x1c2e43b86db853e 0x8ee1d3824f0476 0x93e21e8a4d10f5 0x1d0a1d3d08710e9) (w 0x1e041d58483086e 0x138c2cf47438f46 0x1d8630287609353 0x2b962358dfd1d89)) (q (w 0xe3c5db86ff02dd 0x3a645e94dfd8276 0x170c45a4e7f9bf2 0x3e2e0a090689df7) (w 0x264c52e8fdf0951 0x291c2424fb3932e 0x7ec1c48b58948f 0x40362e1886a9fbf)))) (q (q (q (w 0x30e282ac5c31095 0x41a633586a5084e 0x38b283bd09111b5 0x1a3429d83d909f2) (w 0x3f8a83fc66b0262 0x30e430185451e72 0x3ce61c3866b0d4a 0x261284ec7f71df9)) (q (w 0x3cbc76250b99e5e 0x42ee1a88f249e5f 0x42fe4648e83119d 0x1872865cfc91001) (w 0x402c61a50cd8b7a 0x402e61c83411572 0x2bf2868c24903e5 0x245a0fdc14103f6))) (q (q (w 0x16fc4964afd811e 0x43564128f9ca1a7 0x3e7652e89bd1f39 0x12143d68f0f0f45) (w 0x3c00a878e9e1f 0x2ce416150d78032 0x3d262818f48a1b3 0x8c26f3c5691bcd)) (q (w 0xa445df50db8672 0x2bf604d8afc977f 0xd1c5a5ca1f1695 0x322a86ec32b1522) (w 0xc940e350df9a52 0x1d743458d491d96 0x291c3d681d903b6 0x7f414f846b090a))))) (q (q (q (q (w 0x239c845886a948f 0x438e85a8974a1c3 0x434a872c15105c5 0x172445a50d38b7a) (w 0xa8c150895ea1cf 0x43ae15e90e98c8e 0x1a7434c832717c1 0x34ee19c8d3a8d33)) (q (w 0x41ea51cc3871471 0x11ac25684a90276 0xaf4151907b9f7e 0x1c0437f8a3d1326) (w 0x6e2876c50d02ea 0x364c4bc50ef866a 0x23744ab846b055e 0x11ac84f90d30b7a))) (q (q (w 0xabe2de895711ba 0x255c15786af21c5 0x3ada157c5bd11ba 0xd847f088010c22) (w 0x3f2416181d70b5e 0x1ea43a88a5d0f0e 0x44424287ad0f46 0x303c4ba864710ee)) (q (w 0x28cc50c864d0a06 0x24544b0846b180a 0x257a519c6bd0bda 0x7640ed8a5d070e) (w 0xa8c1508e4f0f46 0x303c34084850c8e 0x24544b0846b0a06 0x1a0651986bd0bda)))) (q (q (q (w 0x16dc5a180791641 0x1f6c32382a30542 0xd8461b8dcd070e 0xc6c11982491866) (w 0x11ac34089a50cde 0x1af42f6891512c2 0x237443b81111466 0x434c2de88c3055e)) (q (w 0x1ccc4c98fae855f 0x18745b346819d16 0x28ce2a28c8a92bf 0x37406a82670535) (w 0x364e2e1892a84cf 0xd341a88c370ed5 0x11ac09d8137205a 0x32447da4dcd96c6))) (q (q (w 0x4ec09b87090f9a 0x12145ad87ad13fe 0xa1c6e64e4f88d6 0x212c17790e09d17) (w 0x364c2358e8b0b86 0x3ebe36d900c9b27 0x3ebc2e18fbd1249 0x291c2818e7e9f5f)) (q (w 0x212c177866b11ce 0x249c44789251262 0x364c7d788470b86 0x1ab45fc488f855e) (w 0x15e486b488f911e 0x4448064d938ae2 0x4002447c88f1cff 0x223c77d4faf8ae2))))))) (q (q (q (q (q (q (w 0xd4c3a58dd0911f 0x18147ff474b88d6 0x3a2e745892a9ba3 0x4fc819876b0689) (w 0x416c7dec1411f6b 0x1d2c235829f0656 0x40b617788e68e97 0xa1c745884b0e96)) (q (w 0x1d2e2e188b51256 0x40ce09d806f2171 0xd147e4832d1001 0x3a2e2e18e8aa13f) (w 0x2f460ff838f17a1 0x11ac47e81fb1f69 0x14a20fdc32b053e 0xa7c19581fb1f7a))) (q (q (w 0x212c14382ef11ce 0x211c2e189271256 0x1d2c33a846b1d16 0x39fc77d82af111e) (w 0x14a62e1892483f7 0x18b43a5c3e5189d 0x7ec5fa488f8b76 0x39fe037817283f7)) (q (w 0x3a2e479908b10e9 0x3f24243836721d5 0x1ed43a889ff0fbe 0xe1c4bc87b90f62) (w 0x3ed6235895d1222 0x1fc27dec0811a35 0x3f22752c46b1d4a 0x1ee4627908b8ea2)))) (q (q (q (w 0x25e430385110a0a 0x211c2358675173a 0x18cc318843d1f7a 0x3ed421e82871d4a) (w 0x3ce4191868a9d4b 0x3ef617788f29f6b 0x25e43dc875d1f6a 0x3ed623589712032)) (q (w 0xe1c4bc84811329 0x3ed421e846b173a 0x28cc74549959d4a 0x16ea745c46b12e2) (w 0x342c301832320ea 0x10f42a2824f1da2 0x26564ca8e8b050e 0x230421e8a4d10c1))) (q (q (w 0x40cc4004995932a 0x12a43dc87511f92 0x23e2526c46b070e 0x293442e82ef1b7a) (w 0x11ac25487b90ea2 0x29361c38969123a 0x18240fc87df0b71 0x11ac2548a4d0f6a)) (q (w 0x28f48654a4d870e 0x5d409d81f90e02 0xa1c0408f2f1762 0x247470b8a469d17) (w 0xbbc47c4a4792d2 0x21742718a471c2f 0x11ac52685451d16 0x26544ad8969123a))))) (q (q (q (q (w 0x221a523cffd12e2 0xe9641f83a51dbe 0x3f246f4836721d1 0x1ed43a88c370fbe) (w 0x3a62526c7b90f62 0x9c41e883d90a76 0x15147688d0b1c5a 0x21c41c38a4d0952)) (q (w 0x11fc483889912a2 0x257a752c66b08d6 0x27844dc495fa0d2 0x3a641c385030952) (w 0xe96335846b074a 0x26e444385031d31 0x1ec43ae89ff0d16 0xbbc1c384a90f72))) (q (q (w 0x11ac4af8323074a 0x3a946fc8ea50cd6 0x1eb479b87a2874b 0xc2418d49e19372) (w 0x19ac5108ee10613 0x288428189e09443 0x15147688d0b0c06 0x1d0a1d2cea5074a)) (q (w 0x42cc76847439e4a 0x138c510c56b14d2 0x44458888711bf3 0x2654523866b074a) (w 0x19d436d9028874b 0x37e442046db9176 0x265445d88610db6 0xe961d288c70cd6)))) (q (q (q (w 0x21d236dc5e11fcd 0x265623590872122 0x223a3a5c74b0b75 0x1ea43a887f71f92) (w 0x2142447c2870f5a 0x42dc4768e8b05de 0x2554523c90712a2 0x265623583a5132a)) (q (w 0x26e2752c0811ee9 0x1c044ff8c3721da 0x21d442b808102ea 0x411a770c95d1222) (w 0x3ed62a98551111e 0x15447fec13b20b1 0x1dcc34b8344a053 0x1a5e14387ad111e))) (q (q (w 0x17542eb8f6f1891 0x4ec09b90ba9edf 0x11ac0408ae51686 0x3e641715033870e) (w 0x8c43f8830b14ba 0x3a642f085fb0c5a 0x16ba185c6890d1a 0x8c42fd86910492)) (q (w 0xc2e185864d0cde 0xb8c31681f51b29 0x1a3434886510bc2 0x4cc1858f1f0676) (w 0x21142438ec506c2 0x20ec85b888f149a 0x140c8198847107e 0x1d844f085530aa2)))))) (q (q (q (q (q (w 0xa1c7b783870c0a 0xc2e23586751dc2 0xa7c7d987471bd1 0x11ac43a88f3070e) (w 0x193614f8de88677 0x10443028ed9111d 0x211c33a87a3137a 0x15146e449e182d2)) (q (w 0x27844dc85030ec2 0xc2c27182ef0676 0xc2e1d2846b132a 0xcee23583871701) (w 0x11ac80c90912025 0x27862359090932b 0x3ecc3a1cf8b0e85 0x154417788ed053e))) (q (q (w 0x27841c387610aa6 0x26547fd82871ede 0x4441d2867508d6 0xc2c085884701fe) (w 0x154c2a88742932b 0xe1c3b0829f1f66 0x21d41438f6f10ca 0x26542be8b1105de)) (q (w 0x42c08880ff108e 0xe9433a846b0616 0x21047fe8ae48617 0x154485b88af05de) (w 0x11ac1c387610aa6 0xc2c46088b1117a 0xc2e1858ff9074a 0xeac3198363189d)))) (q (q (q (w 0x3bda1d2c7870fee 0x14442828fe11e12 0x1cc58e47438902 0x151c7928fbf00e7) (w 0x1d0c24185810a96 0x1fec4ff8aa5140e 0x10f423587f30fea 0x93c4ad499581fe)) (q (w 0x1ab435d86750d72 0x1aec1d38954849f 0x43021d3c30b049e 0x1ae63af8c4f1f22) (w 0x18c435c908b0ff9 0x278452346b9850e 0x278612786bb08d6 0x1e2c3c081d90d01))) (q (q (w 0x1d0c3058c4f079e 0x16ec31985110a0a 0x19d423589950676 0x10f40858847050e) (w 0x32745168c488677 0xcee143854d0676 0x10c4208860b17cd 0x1a0621b83aa8823)) (q (w 0x2784088833b10e1 0xc2c35d824f074e 0x22ec8438860849f 0xc2c35688c70d76) (w 0x1b6c4e9424f849e 0x2e743da85030fee 0xe84434843d0952 0x1fc452e8fe28617))))) (q (q (q (q (w 0x180c19f85bb1192 0xc2c2a28ed11a16 0x23841d0867510d2 0xcee235830b887a) (w 0xe9e1d08fb9217d 0x19d41d38df91085 0x235447086ad0cd6 0x22b446d846b0676)) (q (w 0xcee15781fb049e 0xc2e235830b11b5 0xc2c46a8df91621 0x238433586ad0676) (w 0x7ec157824f115a 0xcee23590768617 0x847e28b011225 0x26a429b89b0874f))) (q (q (w 0x6fc27186bb0b42 0x2047fe8f2e8db7 0x236c46588d708d6 0x16ea3a1c3a110d2) (w 0x23242168fe3145e 0x1d0a489c2ef0db6 0x154448988431622 0x235444e88690ec2)) (q (w 0xa1c18584110676 0xe8412788db115a 0x93e157846b03f6 0xc2e43b87a515b1) (w 0x230c157896d050e 0xcee127846b11ba 0x2de23a1c6071ec5 0x1e9619f8151202e)))) (q (q (q (w 0x409476f870b11e9 0x166a385c9570d62 0xcec3854913a156 0xcee127897511ba) (w 0xaea385ca0b0699 0x3d4c161499583b2 0xa1c6e6885893c3 0xabc46e88c312da)) (q (w 0x2d2c5764a2d849e 0x19d42358fb4945f 0x3b641c6888e948f 0x1e8c4c989bd0952) (w 0x40ec2544ae58c0a 0x427a58ec993137a 0xfa458e87690e8e 0x2f445728487090a))) (q (q (w 0xa1c33a846b148e 0x76c56a4a478c0a 0x432a56ac6a113c2 0x143456a832d14a6) (w 0x2b94243848507d2 0x258433a846b17a2 0x1ae2529c287122a 0x12141f485031bbe)) (q (w 0x154444781bf090e 0x291c52985450aa6 0x255c3028a2d13ae 0x258433a846b216a) (w 0xcec46e88c3122a 0x4214157824f12da 0xc2a19dc24f11ba 0xc2e4b6828708d6)))))))))) (q (q (q (q (q (q (w 0x1a240df85fb203d 0x3b7c47a829f181e 0x3b144bc81330a8a 0x21dc7458a4d10b2) (w 0xe1c18589570d62 0x24544b089750cd6 0x230c157896d114a 0x93c235833b11ba)) (q (w 0xcac7a982bc8617 0x313c7ff488f853e 0x27841a281d90ede 0x3cf47e449e1850e) (w 0xea44f08f9103b2 0x121c1b1875f0d72 0x18143b085510d2e 0x19d4235830b0822))) (q (q (w 0xa1c46e891512c2 0x93c4b688c30676 0x2374842830b855e 0x21c48b433b849e) (w 0x1a5e0a08fde8753 0x3b1a1fec03d07f9 0x13145b746b98ada 0x28b625f8f4a93c3)) (q (w 0x3afa523c6b11981 0x133c4fc4a4d8d6e 0x294e0e18d1693f3 0x3312487c355121d) (w 0x211c08a4ad58aee 0x1b261a886c8822b 0x2c4a572c4c31e61 0xd4c7df4b138a42)))) (q (q (q (w 0x2d2e0089008963b 0x42c25b7c5d31e65 0x5048364b8186a6 0x1d0e2ea874297a3) (w 0x3bfa12cc20104b1 0x10c46d64be788e2 0x32761a88fd8981f 0xaaa660c90f1d91)) (q (w 0xf645a542ab83a6 0x31266248c9c9697 0x32762358e4f1a5d 0x419a662c2e9049d) (w 0x84410a888d0046 0x1d7439987cd1d96 0x2f9c3d687a313fe 0x2f9e0fe846b090a))) (q (q (w 0x2fe474182f510b9 0x345e23588c711f2 0x1bfc61c899713c9 0x151480549e58a8a) (w 0x267c4f28f029b5b 0x2f74356813d03fa 0x331468b8efb20aa 0x279612782f5049e)) (q (w 0x308e1c38b411845 0x23b46e4c56b2015 0x2a2c44386ad1846 0x11ac7414887856a) (w 0x10f43e94c23910e 0x37e64508dcd850e 0x37e4727c3411571 0x145442f8e4e9bf3))))) (q (q (q (q (w 0x3ce42de907f1bf2 0x1ab4235847f0afa 0x20fc6e488509bf3 0x221c6118df905ea) (w 0x2102443cd170d5a 0xe1c5698c2385ea 0x33144f28887115e 0x265c7be4887849e)) (q (w 0xcac09e899f0dfe 0x6fc6b049e597ba 0x20943238b1a9a2f 0x2c6e3028d8b184e) (w 0x33144f282f51095 0x3bec2e1824f110e 0x1d848148f2e93cb 0x23bc4798c0f070e))) (q (q (w 0x11ac2de82e909be 0x303e2358e830102 0x331660782b51515 0x37e621b80791e09) (w 0x42ec1a58cff0ed5 0x35a45ec8551027e 0xa1c20881fd17a2 0xcac235885310ae)) (q (w 0x33fe85d848697b3 0x33142de82f517b1 0x16f44604bd9981e 0x331617488ae981f) (w 0x308c1c38ad317b2 0x93c44389e517b2 0x279603e8174910f 0x1a2a443c5c5110d)))) (q (q (q (w 0x258411d49fd93fa 0xb8a185c30b110e 0x157c82946518ca2 0x25d4500887697b3) (w 0x28064438957110e 0x2164611ccab1185 0x393e23589789ad3 0xe1c751907b0761)) (q (w 0x1e1c72785510102 0x35a437f87051326 0x25d448a89611186 0x221c42c85bf125a) (w 0x23d418585c105ce 0x946594d69910e 0x1eb424387bf005e 0x11ac09b82871cd6))) (q (q (w 0xa1c5b186051bfa 0x24541d090491186 0x21646b4896d12ea 0x7d47384cb3910e) (w 0xa1c3838ba09bfb 0x8ec4618c231743 0x21646b4896d12c2 0xb9c4438cb3125a)) (q (w 0x308e443830b11ea 0xcac46182871ed9 0x21644ba85bf12da 0x258411d8c23110e) (w 0x9945f74cb3910e 0x91c14d8a530456 0x2fc06d826f01aa 0x118408d8121122e)))))) (q (q (q (q (q (w 0x6fc27080a11502 0x9be1958e6c84cb 0x230c4b68a81850e 0xa46ef80d097df) (w 0x12143df80250a06 0x1dbc4ff86ef090e 0x99441c834b0ed6 0x11ac099813f0282)) (q (w 0x25b414383a1122a 0x9960df84e11186 0x147c3fb903d0b31 0xb6478787590a06) (w 0x154413281fd0c0a 0x11ac5f785450aa6 0x6fc270832b122a 0x280443b88c312da))) (q (q (w 0x19d465985c70b7e 0x221c4ba8c230616 0x1eb47ad87a284cb 0x121428690ba8f7f) (w 0xb6c3df813f090e 0xe1c0fe8bd10d42 0x11ac2e088c310ee 0x25d4611832b12c2)) (q (w 0x221c4b68265125a 0x1e1c34083ce9403 0x121c03c87a90db2 0x50425390bb1686) (w 0x154416d846b027e 0x11ac1c3876103fa 0x308c195891512c2 0x24b450082870822)))) (q (q (q (w 0x996443897504ca 0xb6e1d58df90761 0x2584132823b1185 0x16fc4b64265910e) (w 0x2806443892d0d03 0x12145a1c5031ced 0x11ac4bc87b113fe 0x15146674bef84ca)) (q (w 0x19ac4528a0117de 0xc2c132896d0d5e 0x418c4ab4a01910e 0x24544b08c9d1dbe) (w 0x255c18582e710b2 0x221c13288f51dbe 0x2fbe44388c31402 0x3842562c3411589))) (q (q (w 0xa1c5f34c238646 0x230c48a896120c6 0x1bfa500ca01110e 0x3a9c2c34ac7958e) (w 0x2fba5f3c43d08d6 0x22946e44a019402 0x28044ab8bef8d62 0x8ec443830b04ca)) (q (w 0x244a132c88712c2 0x159c6af430b9152 0x24b45f9830b0e42 0xd1a185c9570d62) (w 0xba40fd4887945e 0x3b4c82d49138742 0x42426f886510f6 0x2d62500c2b5020a))))) (q (q (q (q (w 0x28be09e8da30c8e 0x1f5c59a87331e45 0xa1c7364bf38e3e 0x2174195854d10ae) (w 0x17245008841108a 0x9940fd89131fea 0x1f2c7c341fb8742 0x12ac6b989930a0a)) (q (w 0x1c245af450588d6 0x12ac28287b91f8e 0x2112282c13d08d6 0x212c420885d1472) (w 0x93c7fa82e91402 0x161a0fdc26503f6 0xbbc0fd47af8f5e 0x1f442f383a49227))) (q (q (w 0x3c842a58547094e 0x1b3c5f38589166a 0x50443d810f0a2a 0x5a4423867501c2) (w 0xa1c21e88f912d2 0x3d9c3e543a5918e 0xe9443d85150b12 0x24c42de8971087a)) (q (w 0x2d5c43243a588d6 0xa1c77e87fb140e 0x179e47388f30c0a 0xcac49581fd1635) (w 0x179e2a685e71472 0x179c45a87611181 0x11ac1d2854d0b7a 0xe1c0fe8f92874b)))) (q (q (w 0xa1c1a5876914ba 0xcac2de89550bcf 0x249445d895b11da 0x7ec2e18913074a) (w 0x58413241fb84ca 0x2d940298d72874b 0x21dc08780fd0a2a 0x1534132846b059e)) (w 0x1454571405382d2 0x23d419588770a9a 0x255c4ba83a500a6 0x5383f6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(24,62871669684270893737582734),(32,7342691439533838475398),(41,9372085523306754269269),(48,999917878961823879),(57,99136086609449551411879943),(66,178283314408939000453610389508),(72,9150490364358582894632),(81,1117003217700716560),(96,539804728798110070748749037703),(101,68010157747887788702957702),(116,12544200348019135275027),(119,100067639189659),(120,14161494171),(138,15717068780756244143063044),(140,207993875794555023565875363844),(150,116560313385109),(151,116560313360519),(152,1148557009912176828),(162,767606847874518221259964350482),(163,25994340335139282386731012),(165,1116993323170717828),(173,136351724003460),(176,136349643087893),(199,1270064574820999191),(227,3456759799952514301659015063176339587286056964),(228,77077802650529023699435670),(229,968389374981496855),(230,1720497661725851761),(234,124804368744580),(239,1315075283132653572),(240,1315079681179164676),(241,1315079681447600132),(249,810742502202318980),(258,10846928735012546469894),(260,100067236446375),(261,95668787273862),(263,15975159621249495613481),(271,1806001728584532012),(275,77078245444448234050519202),(279,113263121064079),(280,102266259734690),(285,1116985623434682453),(288,15385070972624821321740),(289,1080961229026295973),(293,8707881124070914588813),(295,9335173996571569872981),(298,1657386790648406055),(300,1612459094592331823),(301,1396146124410445839),(302,1139534415213011140),(303,8117540287063462060180),(304,128452426897000134244352014),(306,139094060081172),(307,594274089346039146732810502280),(311,572019281391706160),(313,16108085391),(326,152458630924802334858062705820768063848457),(341,77077913330979720920457388),(343,9335137967774550909013),(345,837769598330101906),(348,1387138925356941332),(365,3657476037802967013552518815928230494878187526),(370,12282306612),(386,155039394127890),(387,15385134030717125541914),(388,105016045502636),(389,631425893744192491540676411416),(392,968391031027835033),(393,1153061707239088283),(398,16912982196),(400,279253416688295958),(410,105015642783906),(411,1148522920622260386),(413,1139509673046237269),(420,175929444253713),(423,80273342496835),(427,196821105123395),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,756685010740740136),(436,1459208065542299652),(437,1459212463857246212),(447,954875284611965077),(459,8191322758109539254407),(460,117661570236615),(461,113263121064070),(462,117661167575174),(463,117661570228358),(466,1139547055367839829),(467,279803768023152502811975131141),(468,9150274191577006022788),(475,8191322759758404296866),(487,15053020595190753755202),(489,923326993851793540),(491,932334193106534532),(493,986377388634980484),(494,119860593524899),(510,13221855373),(520,4685981949314176983088),(522,7933005284632488460420),(523,128452427041132916653998094),(541,1585335794821341201),(548,2271892347914856037619194541916176),(623,1491011),(626,119310501748822),(627,1387137823630499845),(632,1531276106215890964),(634,3449173),(635,126035128804232467466305562),(638,9445746396066468855963),(639,67103352950413652806238343),(642,153825244086834826199631800995802257760277),(659,2150173130585465956269840052797468),(660,136904230830152),(670,138553499295956),(673,756673463116800040),(726,972894631594598548),(733,1657386792661942313),(744,508940846444748841),(749,4686036006804564549680),(750,3456759796463128546018536984818365511252484100),(751,1445689568937812009),(755,38387564128778438572433449),(756,1639371844329504812),(757,1639378441399271468),(768,1135039063399170220),(774,14093884491595489198127),(777,13503584177088541343790),(779,1153061708514443439),(782,131957436039342),(783,139654017433774),(805,4686036006802551136309),(806,1387155418165714973),(808,1130507972356915350),(825,140203706269883),(830,1711436585126035515),(832,16644644976),(837,1396149973036736553),(843,26297162171439285639913479),(844,945824577910232236332455313452),(848,572004986935435326),(860,1148538315932745878),(868,2804229396311381688324),(869,1751936540138848260),(870,1769950938648330244),(871,1787965337157812228),(872,563000536660877332),(873,1751958533056086060),(874,1823994134176776196),(875,3318039),(876,1842008532686258180),(877,76473745582598280105369652),(878,1878069770264682516),(879,228700096462856),(880,562996686222671901),(881,1445717610041311280),(882,1860056471401062438),(885,3318029),(887,3481873),(888,3547409),(890,196819158228999),(891,1992356458997280194564),(892,51509329287318229683920247373133037572),(893,3514653),(894,3350807),(897,3449113),(899,3514649),(900,3547417),(901,53332622835760),(903,3318043),(904,3350811),(905,2629917),(906,27808430166961556428062732),(907,226505905651792),(908,3547421),(910,3252517),(912,1139547060267884750),(914,262460819745340580137078677510),(918,1589797059492626440),(919,3481897),(921,3547433),(922,1769972931565568044),(923,15237560078127449128986),(924,1783483730447679532),(925,14352044320389790793794),(926,1819512527466643500),(927,1842030525603495980),(928,14499618272979467206722),(929,34156249986663390040768556),(930,210015244632123),(932,154484940881940),(933,61147003104704681321038613582090436649),(936,3547445),(937,1139548159443697837),(939,3449143),(942,3547447),(943,14942340130748496445506),(944,4685981953163004624969),(946,3350847),(947,80273342496875),(953,3547457),(954,3252549),(956,119688268305299409180672066),(957,3318085),(958,3318097),(961,1535771458297954312),(962,3023177),(963,3481929),(964,3514697),(966,3318111),(967,900800198816596040),(968,14610298737421724516418),(969,954843394345042004),(970,1134987379439861884),(971,1143994578694602878),(972,1080944183911415920),(973,963850593599782998),(974,12987985061900783788040),(976,819735405523927094),(978,77078245453455433305161881),(979,3579091739243838603272),(981,563000536660877337),(983,3579091736498885230614),(985,3449175),(987,138555176222792),(989,684627416702812184),(991,1535765960001511462),(993,1580821747216007212),(994,1008926177124515936),(995,810728206269186100),(1001,53332488618032),(1002,114855922816204097899888765),(1004,14093884498193632993367),(1006,3449191),(1007,3481959),(1015,76472860084835697019748486),(1019,3481969),(1020,6247244621162274576897000062631940),(1023,1860053722890649650),(1024,6247244621162274576897001472032774),(1025,136354073264332),(1026,9335065929974743187604),(1027,1445724206037114900),(1028,562996686222655517),(1030,3579091736498750930966),(1031,4686022487208918179865),(1036,18858098736),(1037,1148541615004549255),(1048,1657386792661884945),(1054,12544348973408069525524),(1059,548888),(1060,7859069664260307075112),(1066,2150098843603716468584700197396484),(1076,900818887359651892),(1086,1135030266366763212),(1088,1139548160853287132),(1090,1585320401322975249),(1091,572008833883742228),(1093,983027757818548728225922727940),(1094,1585329197751640141),(1095,571987392802979860),(1097,1148557009979580604),(1099,1130524467044843668),(1102,1080962875139153972),(1103,108207052182773765256265766),(1105,138554573168781),(1108,9445746396616225054880),(1113,77380144799411771899838671),(1119,1261038133911388179),(1126,9408924968811891458255),(1132,169328750534692),(1137,7379206589574336405571),(1138,544758907138954726934582444164),(1144,1396149973305188390),(1150,38386863152510234679238678),(1152,29140413972516),(1154,972895731105456151),(1156,7047444454062500708488),(1158,1720444884831969359),(1159,32039670540121858879045636),(1163,136349240836228),(1165,3394583752915957235732),(1167,3394583752915957219336),(1172,33853944816841031409844268),(1180,981901280825409620),(1187,981902380337037398),(1193,279253417023897641),(1199,9445881522748598501550),(1201,1657386791655301168),(1203,8302025743298780012704),(1205,571987392467378184),(1212,1540282755446358089),(1213,1540284404713799759),(1214,1950085029682266120),(1215,2892057),(1216,15385147574503235821645),(1217,1720444885033271358),(1218,1540282755446382614),(1219,114860497212369227316109380),(1220,15237582613719651262526),(1221,3468379737509561810952),(1222,1387155418031472665),(1223,1387155418165714969),(1224,9408812373322977894598),(1225,3383639),(1226,1387137825644060713),(1227,3383607),(1228,2287643984011888607240),(1229,3416445),(1230,3121505),(1231,1261055728110739476),(1232,1720444884832100414),(1233,1153061708313116883),(1234,1153060609606951132),(1235,1153060609002791125),(1236,77380439947316950446899353),(1237,1265563178176757782),(1238,12655038445049581330454),(1239,1116976829422428209),(1240,1013432525396541492),(1241,103374521194786396806758420),(1242,77380587521268441148989588),(1243,1148557009039925468),(1244,1531274456680013844),(1245,1148536666665402521),(1246,3383679),(1247,3137917),(1248,84122774044758),(1249,1013428127551529110),(1250,968391031363379333),(1251,37783433377477284535599152),(1252,4686036006805302902864),(1253,1387137825643929625),(1254,1387154318519672857),(1255,119859049816219),(1256,1148557009912430812),(1257,8707854093673433104436),(1258,119302649348120),(1259,119307280056392),(1260,119303454654488),(1261,3416349),(1262,2892061),(1263,8302025742199402438809),(1264,999917329071923353),(1265,27807249431208058754859020),(1266,1261048029516038161),(1267,12950091770787864870978),(1268,1148557009912299708),(1269,3579091739247999860806),(1270,4686022494356415168604),(1271,4686022496005682610256),(1272,10268082216),(1273,8302007694811517321352),(1274,3121461),(1275,1148536666665402518),(1276,8191322753158112985223),(1277,1616840100485341206),(1278,1391646373409366057),(1279,3416405),(1281,13490126872),(1282,10201137176),(1283,3514721),(1284,2892097),(1285,176478126587984),(1286,4169401061504159563824),(1287,2629941),(1288,1932097572764876880),(1289,1121520016703504534),(1290,990910129817165977),(1291,9335025395928628043977),(1292,1153061709319864508),(1293,999917878962102407),(1294,38388006841625159586455600),(1295,3137857),(1296,5192928284428645756661108670398617),(1297,209464347869254),(1298,2629943),(1299,1860020734655873062),(1300,945882303675396962261567692846),(1301,6198795141428650868776),(1302,1139534415213011077),(1303,3210102802481504632857),(1304,1116976830227316788),(1305,1153061709319430239),(1306,262470492037476332793191841836),(1307,108209707982415902366040087),(1308,4685909891719736254505),(1309,21476401200),(1310,3416373),(1311,11342651446),(1312,9445872508950931939516),(1313,180871340670984),(1314,2793781),(1315,1148557009375469775),(1316,25692699239112873404039188),(1317,119307279974472),(1318,9408924968811555397777),(1319,972895731106521223),(1320,25703202864),(1321,8302034753246343667857),(1322,3579082728199984545812),(1323,3514709),(1324,972895730301034646),(1325,1013428677844189334),(1326,3383655),(1327,572010485097603134),(1328,9335052421375286984858),(1329,77380587521269540660576461),(1330,1531270607113969684),(1331,1148557008301629628),(1332,9445881507353825247385),(1333,9445881507354093682848),(1334,572024230469156912),(1335,115465033918152339079282710),(1336,10478313637148706897932),(1337,2547774),(1338,37783433305389451108917273),(1339,169882936098908),(1340,4612235508163019046932),(1341,1711437685778554909),(1342,972894631594893460),(1343,176475173437460),(1344,572019281391706153),(1345,972894631594459269),(1346,4686035995256873697318),(1347,1121512861085368344),(1348,1121479873723269144),(1349,136892821962776),(1350,1121512865716142134),(1351,1396185707164614694),(1352,69822679760934),(1353,3121473),(1354,69827377725502),(1355,2531625),(1356,2629929),(1357,9371954918370892693659),(1358,169330361147412),(1359,1121513419298119828),(1360,38388006850642805812437047),(1361,38387896287276902206029894),(1362,3449161),(1363,2892105),(1364,3579082725450735730696),(1365,3579091732649990471688),(1366,1153061709319880926),(1367,3137847),(1368,2576175538224854070442836162461740),(1369,900803498021822473),(1370,3394583752916225695752),(1371,51509734935508186912649946079026003972),(1372,1139514621721690274),(1373,3449129),(1374,886442145340542862709282848838),(1375,229256563998812),(1376,563017030140936284),(1377,563017030140919888),(1378,631416523462150734003139920014),(1379,1265541735216627734),(1380,169328482099236),(1381,12618144956902162448454),(1382,1396149973036736550),(1383,4686022487209388245054),(1384,16912982191),(1385,3210116313280386637844),(1386,9408979020803177095330),(1387,1396185707164639270),(1388,12544222866021097578525),(1389,208915733127260),(1390,1585329197751713865),(1391,563009333559525456),(1392,2891838),(1393,53332622934078),(1394,9187478466036428816584),(1395,1540282755446382662),(1396,563017030140674077),(1397,34088417640484),(1398,34088417640468),(1399,1585329197751697481),(1400,12544200349122673680409),(1401,188572754493532),(1402,954831846989602900),(1403,1148555905367113890),(1404,68727664902206),(1405,68727664902192),(1406,1117003218775326857),(1407,1711436586065731629),(1408,2695465),(1409,24181209932205710035435528),(1410,34155733401264832295256072),(1411,14020088513050474045489),(1412,1143983578141630485),(1413,238045945298952),(1414,69822679785510),(1415,238054401056776),(1416,98966247743509),(1417,562996686088282132),(1418,14021056788618216644628),(1419,277331515939624790701357154348),(1420,819738700769837077),(1422,262470492369558262365773406226),(1423,99136086609449551411879961),(1424,262463237744544753136515039236),(1425,54407860551667615931891737),(1426,12101573072442572193860),(1427,13209264933137824538662),(1428,767599902602380218662916603942),(1429,12101392913613734617113),(1430,68726725247024),(1431,208915598639187),(1432,1878069770600489028),(1433,1589832798251384880),(1434,4169450602750603296816),(1435,1589814653826416708),(1436,2531609),(1437,900766659550322709),(1438,1080925488924532757),(1439,2695449),(1440,34155733401264832295149588),(1441,140204713058397),(1442,4169401061504159629320),(1443,756683907134595081),(1444,3579082725447514095624),(1445,999912927468396679),(1446,1914073826997092360),(1447,12544222866021097775172),(1448,1134975282328608853),(1449,2810165),(1450,945892588104301574292467490895),(1452,26297162157928486757777430),(1453,3394583760612538630164),(1454,140203706245310),(1455,1261038134985170951),(1456,2629913),(1457,26389956968468),(1459,1153061709319880894),(1460,1080925486777049109),(1461,1261048029516038149),(1462,1396146124611698710),(1463,309519165997544756919495245870),(1464,9445881516150320627874),(1465,1540278906014556182),(1466,26389956968456),(1467,69827377725495),(1468,1148555359906676919),(1469,1261037034399662085),(1470,34088551882790),(1471,1878069769794920477),(1472,32039855025575894636969988),(1473,554660008236449400930075508872),(1474,990909030103941253),(1475,990910679572709509),(1476,1013430876733325513),(1477,9371909852130196578344),(1478,113260906021007),(1479,34155733486834873408847880),(1480,1927609366165757972),(1481,176478126571600),(1482,34155733495849772466618390),(1483,62870046267194771252543621),(1484,1612476688925908999),(1485,72845455238512379174199438),(1486,34155733495852522185310281),(1487,311992929939422362203222278210),(1488,18858516521),(1489,21475172369),(1490,1333127614860410888),(1491,12101424440460393652249),(1492,972895731307806868),(1493,4686035992510107721753),(1494,4612235505416387600413),(1495,163279154610184),(1496,2693440830086247030804),(1497,10920801280799883444249),(1498,196819964026950),(1499,1860047125082587158),(1500,12544348967910376710164),(1501,12544348967910376710169),(1502,12101573059248230899720),(1503,8892267488468502978696),(1504,1720444884832100446),(1505,77380144799410672119316625),(1506,38388006967750141026107440),(1507,14093884498192760496183),(1508,1013430327178879174),(1509,972895730300788883),(1510,1117010917370028164),(1511,1333088032106160135),(1512,391858251719172103),(1513,1153061709118447806),(1514,136901278171188),(1515,3615953696699328020502),(1516,136354543165644),(1517,4686035991410394767385),(1518,136901412061238),(1519,5192920848324896149784143857320140),(1520,38387490355314592152240172),(1521,13209409039531485241382),(1522,1013431976379195542),(1523,4169401061505099276361),(1524,3394592769464282038292),(1525,1612358493842317382),(1526,1711436586065502237),(1527,1148557009845231797),(1528,16711442504),(1529,549954959421703039758210932177478325944324),(1530,136901277843508),(1531,111225344864142638381924361),(1532,139654687866952),(1533,138555176222832),(1534,77380144799411771631329440),(1535,9445746394417134698656),(1536,77380144799408473029337248),(1537,3579051193653321211912),(1538,1153060609606951100),(1539,1080980467325198420),(1540,1080981571735781447),(1541,12544902944752088555602),(1542,7969952822025031950489),(1543,136900472864808),(1544,130303671771268),(1545,9408852906269715513494),(1546,26297162171443134266130454),(1547,1612349145577234470),(1548,572017632124321840),(1549,4685981949313773871112),(1550,9408852906269715611798),(1551,1657394489444892720),(1552,131951059410985),(1553,175934678573073),(1554,116558434312327),(1555,4685968444563615367206),(1556,4612068869479248314397),(1557,1153060609606779077),(1558,1720444885033402430),(1559,77380661380303427791585442),(1560,138004548583588),(1561,9445872506202152796324),(1562,9445881505701738938530),(1563,1878047778421514260),(1564,1153061709319749822),(1565,14647012062339038109700),(1566,123314603042287727034376258),(1567,1261023840260128773),(1568,130868544510761266101559304),(1569,1153061709117513823),(1570,130568674500334762670415920),(1571,21475762217),(1572,1010270297401675909507230244912),(1573,77380144799411771630887057),(1574,3023129),(1575,37480722203628425615786028),(1576,1396163717401862163),(1577,1396149973036507155),(1578,1531277205727518788),(1579,1585336894333083677),(1580,1585336894333083733),(1581,9408956492909435797708),(1582,1153060607593251003),(1583,1148536666665402566),(1584,1612342547366469673),(1585,65289669037080275546341511),(1586,14021056788617746849869),(1587,9408812373322977894601),(1588,136354408882380),(1589,14942159953224739758086),(1590,11437229051169969717255),(1591,1121518367436087446),(1592,1139534415213011092),(1593,202317723689040),(1594,1261048030589820950),(1595,1585335794821406800),(1596,208915598762076),(1597,12987016794579311231025),(1598,972895730905170070),(1599,208915598639163),(1600,136353871487108),(1601,1720550988039798831),(1602,74960337607122626161082516),(1603,999917329072070806),(1604,1148557009375576286),(1605,1153061709319749815),(1606,13209264911147591983142),(1607,4169401060404648001544),(1608,1261054627659587589),(1609,1612482187222589519),(1610,1153061709319692471),(1611,1135029716073300092),(1612,980480551227314684194674253890),(1613,168797668150216573936684183442075429158916),(1615,63473212927221098099327446318045315116),(1616,990910129817288852),(1617,12101424440460527869977),(1618,123709488177287),(1619,21475876923),(1620,207993875794555024665588318212),(1621,1261048030589820948),(1622,1333088032240345093),(1623,1711543788650594349),(1624,1265537886321950728),(1626,14094897809208564785231),(1627,968378385771675814),(1628,972895727079120967),(1629,118211795820692),(1630,1720444884026376251),(1631,76170591758970140204089492),(1632,462804790350056340991316879557594156417028),(1633,9445881522748665594029),(1634,1121495824292298792),(1635,8892262985418631422092),(1636,65894390187793823386845316),(1637,123314344747336099095494722),(1638,1819512527466668073),(1640,29319919527915765965029384),(1641,38085074311363111413989420),(1642,1445681871416770568),(1643,279249567927812104),(1644,1148548762098712766),(1645,74961592143371466979074180),(1646,7969961829224622252167),(1647,3547198),(1648,999917329072046230),(1649,1531276106215891012),(1650,34086538346504),(1651,13245091034087286947865),(1652,1860056473280430142),(1653,1333095729023189000),(1654,120960709206217),(1655,138553499295951),(1656,1153060609002537147),(1657,633901773896662832675353378978),(1658,572025878663118940),(1659,2941239),(1660,1148554259522642124),(1661,122408425186410819356295234),(1662,119688342092277903713206338),(1663,56494339979131811446129347815173931014),(1664,1121517267924459668),(1665,1004420927826411592),(1666,53332622934064),(1667,1148557009912430780),(1668,1771072099553237975048),(1669,1148557009912316094),(1670,15975128092203007811592),(1671,279803768797969800951595474952),(1672,8855446076609772716231),(1673,1585335794821480533),(1674,1585335794821480477),(1675,9445746394416597770393),(1676,154487894032464),(1677,3579091732646768836616),(1678,279253416822571030),(1679,7859209291242790887558),(1680,1661881595122647120),(1681,68727060791341),(1682,3121200),(1683,972895731106570441),(1684,140204377366732),(1685,7969952822025031950483),(1686,279253416688295944),(1687,3579091739247865643028),(1688,131957436039359),(1689,9445881522748598763726),(1690,572025879736598576),(1691,1720444885033402462),(1692,9445881522748665798861),(1693,140200551743650),(1694,6493974569610130817159),(1695,2941249),(1696,1261048029516054535),(1697,12544348966810663755801),(1698,999917878962176071),(1699,33853944681730844303654916),(1700,170427993702447),(1701,1396146124410241031),(1702,421967748591690496340042742049644080152580),(1703,196819158704207),(1704,10330541512983971045396),(1705,999887088542466111),(1706,7674638256168252850309),(1707,1148538315999994054),(1708,131405062922374),(1709,4564077015301645584507787325751447),(1710,12987016787982040137801),(1712,9445746394416597770400),(1713,9335178533710866424028),(1714,6937217977759180293271517852745798),(1715,9335065929974743072916),(1717,113263121064073),(1718,123709488251033),(1719,1715924790651093072),(1720,1540298698834763798),(1721,3579091739247999860758),(1722,8191327264458147291289),(1723,1153060609606516909),(1724,4686035998008270110749),(1725,563003286044246099),(1726,1657386792527863825),(1727,63778253305456582278062212),(1728,508966138031079441),(1729,65289927305007556807803014),(1730,7969961829224554872966),(1731,972895730435014803),(1732,1612350795582922825),(1733,1720444884227964990),(1734,202866405638224),(1735,4169459609949858037808),(1736,4612122919274464075798),(1737,1148540514217820232),(1738,202867277873190),(1739,37782510954693660796067878),(1740,824251100920053800),(1741,972895731307823254),(1742,990909029500231833),(1743,7859128219301800099880),(1744,1540282755446284310),(1746,1008927827197329615),(1747,117111478493331),(1748,38387564128778437632663569),(1749,1013430876733251732),(1750,9445881522744638849119),(1751,9445872506202488479932),(1752,12101573059248230965265),(1753,38387564128785036380258326),(1754,3579091739248268337174),(1755,563003285842878486),(1756,563012082338472009),(1757,12617964804669589348377),(1758,169328482099220),(1759,990910679573217413),(1760,170980635361318),(1761,67103316034432799171854470),(1762,1261037034668236822),(1763,12544222866020157857817),(1764,9445881522747591794850),(1765,945901042652929931547968520241),(1766,508960090381426729),(1767,5192928284427612468744563471941782),(1768,1914099668205010992),(1769,77380144799411771899830473),(1770,8302034753247350751377),(1771,77077913344508114605703313),(1772,76473450434700800018350225),(1773,140202162692249),(1774,72844237712862870622011528),(1776,9445881516150522241214),(1777,9408924968811622957209),(1778,7969930299079226622085),(1779,77379554463060768196919446),(1780,1387155418031472669),(1781,4685968444013859700798),(1782,1153061708313141438),(1783,1153061708514320574),(1784,238047824592916),(1785,140204713058479),(1786,3547184),(1787,534855084371945943980223701127),(1789,77379554490087314904318097),(1790,11806740463772523429927),(1791,972895731106570390),(1792,9408960992110882447510),(1793,3210102802479491235860),(1794,68009493665100585403318407),(1795,1022435876964810900),(1796,196828621193286),(1797,972894631594926228),(1798,9445872495206566863053),(1799,34088551858198),(1800,175926021529617),(1801,1720444885033271351),(1802,138551150084251),(1803,1144051204818452534),(1804,67103352950441144154128518),(1805,8302007727800557535380),(1806,9445746397715736690833),(1807,999917878962176135),(1808,8191327264457945718919),(1809,999917878962151559),(1810,1121518367436087431),(1811,999919528296767623),(1812,972895731106242695),(1813,119859250946183),(1814,9445881521099331322062),(1815,1616862088905768998),(1816,999887088273317903),(1817,1139528917520589001),(1818,1130525566757953671),(1819,17613609726801645310645872814238875652),(1820,1013428127148482695),(1821,77380661308244735987212496),(1822,990910679572709523),(1823,7969714099905612546069),(1824,1148557009174143198),(1825,972894630990479507),(1826,1139534415481462938),(1827,9408852908469007302810),(1828,229251731570708),(1829,1153061706366836926),(1830,1153060608667254995),(1832,8302034753247350751385),(1833,136901412946072),(1834,2695489),(1835,1396185707164614678),(1836,1396185707164639254),(1837,11437553330685045284889),(1838,9445881507353825247377),(1839,1135039063399170237),(1840,1153061709319774398),(1841,120411020517526),(1842,999919528296767638),(1843,65289853509024612403519621),(1844,15237433991081509568537),(1845,29059063849),(1847,1148518522240155798),(1849,9445746397716004733009),(1850,1139543211977179324),(1851,140204713058524),(1852,1148557008100057199),(1853,9335065929974743187652),(1854,1148557009039925461),(1855,1261030437330010119),(1856,103374594981762691779313686),(1858,2576128490155799620174094440783916),(1859,108209707982415902366040070),(1860,4686036005155297280092),(1862,981897982155882520),(1863,119859586490514),(1864,175929444253743),(1865,1013429776953188487),(1866,77380661434355418943291554),(1867,15237433991081979469849),(1868,77380587633858430155210914),(1869,67103426629303556386209934),(1870,8302034750497363517593),(1871,1017926228882333860),(1872,17614238560735380151456110419145769004),(1873,1540278906215669779),(1874,328789163828781076),(1876,1153061709118423223),(1877,563017030140936221),(1878,235846922043400),(1879,27808503967451400672321556),(1880,999917328870719671),(1881,72846082459332233862955144),(1882,1261030437329993745),(1883,1612349146315546697),(1884,1148557008368713906),(1885,9445872508950931742893),(1886,77380144799411771899814089),(1888,12617996332616565071891),(1889,311992929976338370547801489474),(1890,1540278906820042774),(1893,1396163716931960851),(1894,89471283784231328468238340),(1895,1747425245675167748),(1896,1148557009912447198),(1898,7464233777429770583498205906436162),(1899,999917878961578119),(1900,1720444884026613847),(1901,2576128491667288936085707345477676),(1902,1387155418434150425),(1903,140204712927415),(1905,1022438075987951764),(1906,193520556818509),(1907,119311306506264),(1908,1121515609998917656),(1909,9187559531922454118424),(1910,1787970838340345860),(1911,12876304794493026664514),(1912,262463237744553761983627837444),(1913,1612342547567656967),(1914,382840056744132633),(1916,3137598),(1917,136900472537128),(1918,13577312605487772540976),(1920,14093884489946423287870),(1922,262470492037476332790507159556),(1923,1819630178432114729),(1925,196819963764774),(1926,15238406781245405315094),(1928,999917878961954963),(1929,66801121450496542247518344),(1930,65289853518034010883276933),(1931,1153060608667254963),(1932,116551789518869),(1933,562997787881807901),(1934,762591013431397966705764483078),(1935,12685050031),(1936,119687567288493311217205314),(1939,8117526769666905809044),(1940,11437373172956055117849),(1941,1720444885033427006),(1942,175929444253737),(1946,33248670142206433546395670),(1947,130881457479332284917522452),(1949,1477228511902638148),(1951,10920688686960707051537),(1952,846844688952788766475218501639),(1953,7859051647112414560389),(1954,12617996332616565317651),(1955,123709488275609),(1956,762648444787387562170652205076),(1958,14647106653327127003140),(1959,13577375657531823169584),(1960,11843381704157093765182),(1962,563003285439946777),(1963,2693503884329522348057),(1964,1153061709118447799),(1966,999917878962077849),(1967,10920801280799883427865),(1968,1860038328989589542),(1970,4686036006802484027445),(1971,1860034480363347990),(1972,7261345295513635002997107725484036),(1973,13209409048328048140361),(1975,508965587604021296),(1976,623989487689483388551901577412),(1977,1265571974269681686),(1978,26389956952072),(1979,4686022496005481226313),(1980,1010265462141191375150966882370),(1981,15089828501747556081668),(1983,208915598770235),(1984,1639378441399312428),(1985,1720444885033427038),(1986,175929444253741),(1988,1585320400853270605),(1989,391858251249369095),(1990,2621631),(1991,1013431976379195575),(1992,1819524075560099884),(1994,115465624213973144688967742),(1995,14094924830807268311102),(1996,196823789453382),(1997,196820836663334),(1998,1860056472676450342),(1999,15237433991082717667369),(2000,1711436584052203597),(2001,119989097627488584571437060),(2002,12544200348022356475909),(2003,119989023840511190087385094),(2004,1148557008301703358),(2005,1012738318503120915942388940804),(2006,10920688686960572833809),(2007,9408843893572164190248),(2008,1720444884832075831),(2011,756651469326983189),(2013,2150158273491089234898787252756484),(2014,1121528258879160374),(2016,8301940140817106763921),(2017,462801633109047799366691617327194348625926),(2018,1333091880732368901),(2019,15089819494548301324294),(2020,1387137825308483604),(2021,10920963408737201324040),(2022,83568588398613),(2023,1139534963693428900),(2024,7305658333200229924999),(2025,1711436584052170821),(2026,77078245372382394145046678),(2027,1134975281522974741),(2029,7261375016954910224157817308520452),(2030,12617964804669589348371),(2033,1612349144436236329),(2034,5760867886269345381003490242985988),(2035,1657386792527724585),(2036,981897982156111924),(2037,1819512527802261548),(2038,17614218290707897049534109230584750124),(2039,3022896),(2040,1135026966690889852),(2041,9298172442926567202940),(2042,1008889885857849365),(2043,1143997876692230165),(2048,981897982156013608),(2049,13577312605486631723077),(2050,9445872513898734297293),(2051,8191336241416805433486),(2053,9445881522747390468258),(2054,16710696988),(2055,14020912673430140526628),(2056,1135006070466060309),(2057,8264952076524132671509),(2058,12617964804669790674951),(2061,9408965508355497230498),(2062,1153061707239112815),(2063,77380661294707545201705110),(2064,88520954478620),(2065,88520953921552),(2066,9445872512790900047896),(2067,1747420847360221188),(2069,1143983581094977621),(2070,1121506268646277174),(2071,119860593524764),(2072,1148541065248735328),(2074,1657386790648414255),(2075,32039854985043498058162180),(2076,945894393560868001293164683326),(2079,1000371018179327176932072497258),(2080,12101482989454908506180),(2081,1148518522240155671),(2082,9335065932723052249140),(2085,1544804498760515622),(2086,136349710737540),(2087,1117016417277452433),(2088,9408965499558397722799),(2090,136899398795288),(2091,66800826099900788803436679),(2094,77078245453455433774923926),(2095,136347831214165),(2096,31058326034897303628105754708024058103153859665926),(2097,136345952165973),(2098,1012743163614261370051109208068),(2099,562164084391951078835256411449327188328452),(2100,1153061709319626942),(2101,3023169),(2103,14647012062339977592836),(2104,508960090045931542),(2105,37782510914158511343714324),(2106,24763678768),(2108,1116976278860898357),(2110,1116961432769306674),(2112,262463237929061735117369688068),(2113,623960167769779789513877766166),(2115,4685909891720541544477),(2116,4612068869479382556701),(2118,4612172453919945277469),(2119,2535563671855448907461402672087084),(2121,1585329197751697425),(2122,1914091971422003217),(2123,77380144799410672119685280),(2124,9150670551779823460556),(2125,9445818464105330507949),(2126,15680241429890661425200),(2128,4686035998008136097847),(2129,508946891745165329),(2130,9150233641033585074196),(2131,824256600089084054),(2132,140204377104438),(2134,27808503967456348474646548),(2135,1400666216913584157),(2141,262470492295739760873408970758),(2142,13577312605487772336145),(2145,7674777876553801015432),(2146,1481746407194722384),(2147,837764099563724943),(2148,837766848812695697),(2149,762603103169222970812420751366),(2150,136905238364334),(2151,1153061709319733421),(2152,851279296895164548),(2154,15939599238178223669286),(2155,981897982156275784),(2156,154484940767252),(2157,1148522920018280610),(2158,69825297047590),(2159,9445881522749135487159),(2162,855784546461073561),(2163,1121528809641279528),(2167,67102135271651103980306574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611071,get4 s2611071 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611071 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc0fdc10510bd 0x280658c82649227 0x2c6e48986ad1b59 0x414439850510e9) (w 0x215c5f38a048a0b 0x137c5008b1b0a0a 0xcec13285bd05d2 0x1ab4805450580a6)) (q (w 0xcec17a85049403 0x2c6e7db88408a0b 0xcec17a850504ca 0x41425abc3a50a0b) (w 0xd2a5b2c5790682 0x3c846824be79fd6 0x37cc55c4c9d8d9e 0x229433586af180a))) (q (q (w 0x333e049818a9967 0x1b54446843917e5 0x3f40878287193a 0x191c5eb4bf38a2a) (w 0x2fcc0a08f8b071e 0xb9c47a887703fa 0x230c5ab8cb312da 0xad42828961122a)) (q (w 0x14c132846b0676 0xcec17a8ff480a7 0x14e029895704ca 0xb6a282cb3b1095) (w 0xba458c42dba176 0x2d5e229859c9677 0x170c28281fd1829 0x1416195846b027a)))) (q (q (q (w 0x137c235906111f9 0x179c42b48fd859e 0xcac28290550b7a 0x99459d8ff71636) (w 0x141612782f5049e 0xbd435d89131b91 0x14c132824f0a0a 0x1c845ec8bfc849f)) (q (w 0x11645ec45058a6e 0x6fc28285a10b36 0xe9612783a48a0b 0x15ac50c817d1b9d) (w 0x1f7c64645e7837e 0x244e3dc87b50eba 0x1efc489906112f1 0xcac0fe86a117a2))) (q (q (w 0x179c4ba82e711ea 0x17b42828877070e 0x2584132846b055e 0x409446188a5122a) (w 0x5a412780530afa 0x2fbc02942af874a 0x199c7e14505849e 0x154425382da8bcf)) (q (w 0x405447e85e70d3a 0x264c4de89ff154a 0xd2c3b4876b0eda 0x3f417388f50656) (w 0x14144ba841110ee 0xabc4b682870676 0x15f4132846b204a 0x230c48a896100a6))))) (q (q (q (q (w 0x3f61d28169049e 0x7f4132cf9b1341 0x1da452e89bd0c0a 0x23d419582af8696) (w 0x25d4461828705ce 0x3f435e896d0d62 0x93c1d2833b00a6 0x264c3818f4080a7)) (q (w 0x3f63b4876d132e 0x1cfa127c5c500a5 0x14a16dc28304f6 0x14e12789610476) (w 0x8ee297855f0b35 0x93e55c8c5d0461 0x3c7219dc33505c5 0x4cc72c421d843a))) (q (q (w 0x141659e8856874b 0x11cc09b89ab02dd 0x166c70689b08bcf 0x23f622985988d3b) (w 0x26ae29885392001 0x2bba599cb330b0d 0x25fc0b74b3b8a06 0x2fbe375873c97af)) (q (w 0x2fce040843d1a35 0x161a01fc03f0941 0x3140dc4b5596aa 0x6c262ec569182b) (w 0x106c06d49cf939e 0x16ba646c0c50372 0x200a64ec5f906ee 0x1c12659c5310a72)))) (q (q (q (w 0x1f42208b4d969a 0x15c47f44d5f93ca 0x368e1418f909ad3 0xd326d6c53510d9) (w 0xaf26d1c3471b46 0x114c49c4dcf8542 0xb0c11a834c9273 0x37ce8348cb29bbf)) (q (w 0x37626fcc97f15dd 0xa1410b4dd98382 0x5400c83589c9f 0x39b61be837707ba) (w 0x12a2738c0710da9 0x21da1a9c35306aa 0xe244c543558206 0x4ec73f4e8380e2))) (q (q (w 0x3a0e09d8e829cff 0x71a745c5351b55 0xa1c5ba41c783b2 0x26b45578a6e9d4f) (w 0x29be2a6832b1cb2 0xd341a383271999 0x3afe23b8e6c955f 0xb3c26f829f038d)) (q (w 0x3a9e0408ea6838f 0x1f5c58f84a70b0d 0xa1c7538df50f16 0x34640b94ea7887a) (w 0x3b1e2bc8ed09a33 0x14c4764c5391fd1 0xf401b80d49da7 0xfdc726849e807b)))))) (q (q (q (q (q (w 0x1bcc08b4ee187e6 0x3d1208bc8470d96 0x315c64c46f388e6 0xe9a64ccee50b0e) (w 0x7dc56643a7805a 0xa1c3854ef78662 0xa2c415470b887a 0x2fc06a4eff850e)) (q (w 0x31b60a08c6c9e07 0xf741ae83591cf5 0x116400a800f0032 0x14d42d088a9134e) (w 0x6fc784c6bd09ae 0x85c54b82c29e1f 0x14c423b8498952f 0x3c9601381de9e47))) (q (q (w 0x5bc59ccb391b79 0x3cc60798dbc9e5f 0x40c3a4c74902dd 0x3ce614f813d1e67) (w 0x1bfc51e89931365 0x40c4d9c16f0e02 0x3d0632284a89e7b 0x32340d88a9b0371)) (q (w 0x20e403e892c9537 0x17d4122863c991b 0x17d630a8ec6848b 0x3b1e19c833f0565) (w 0x541ae8129093d 0x39b41ee8019001e 0xd0474c4f458bf2 0x192456543418cd6)))) (q (q (q (w 0x2d365a681749e97 0x40c7a9d0d902e9 0x290e52183b29eb7 0x3702799c29f1e65) (w 0x2d665ac82d70c8a 0x18f2517ca2f0c92 0x15e430b4dc1884e 0x3bc61528ef09ec7)) (q (w 0x2182517c13d145d 0x7f45174f6d8206 0x7f41c38a2e9efb 0x2edc191901c9f0f) (w 0x3ece07581289f27 0x26d27dac64f1cf5 0x3c8a4dac4d50a6a 0x3ed2615c66d1856))) (q (q (w 0x14d46d7868d0b52 0x3d147268e7a9b5f 0xd72726c5351cda 0x13546d743dd87ba) (w 0x93e75d824e9b5f 0x3aee6f78f6321b5 0xc27a2c4350e81 0x16227dac2210522)) (q (w 0x3efe21a8fb98a32 0x393a7e1c2770695 0x3140184e4f80fe 0x21ec64588649fb3) (w 0x3f0e1968fc29fbf 0xc606c824d0061 0x36661982cb093d 0x1d82619c2910461))))) (q (q (q (q (w 0x12623b0cf770c82 0x3faa7bbc37109b6 0x3f861a683470506 0x4040ba801f033d) (w 0x3ee27fcc7190e12 0x3bbc2954fb98872 0x3fee03a8f7a8a57 0x2dea61fc075187d)) (q (w 0x264c5aa4b7b80ea 0x30c7da4b55937a 0x3ff613e834c9f6b 0x1dda7ffc3a10b9d) (w 0x194c2d750098d96 0x3c9e1b88f26a017 0x30f280ac5191935 0x405e2c385830a12))) (q (q (w 0x3a4280cc6051db1 0x1d7c7f0501d8652 0x3e8e09f8fa2a04b 0xecc1d5802506d5) (w 0x1b342398fdca053 0xecc01280830dd2 0x211c1c38b990756 0x3f767dc90248dd3)) (q (w 0x14aa6e2c13d1b89 0x3dc36c503388e2 0x113c861503b820e 0x191425285b2a07b) (w 0x2d0e5a18582894b 0x2caa823c00f06b9 0x3dec3bf4b2b870e 0x412661f817306d6)))) (q (q (q (w 0x3f82760c4731d81 0x3da2828c16f18d6 0x2eda7b4c3871d46 0xe3c5db50539702) (w 0xb442dc50558276 0x40e282cca5d176e 0x40e63028a5d137a 0xec210ec2a10439)) (q (w 0x1f04366836500ee 0x175420985571d86 0x137c5db84af08e2 0xb3c09e8b991b76) (w 0x264c751838714ba 0x1b346358b6a8aaf 0x3eb25ccc7230e4e 0x2dac36a4ec38512))) (q (q (w 0x3eb639e8b6b98d6 0x16ba82dc0e1022d 0x3da2830c1f106fa 0x1dc3e5899314ba) (w 0xe1c555858700e2 0x1bc1c7898a9ed3 0x33dc16a506d8276 0x4092252c649094a)) (q (w 0x26b46b84cf78ee2 0x203e2a6813d101e 0x2baa6b8c3271469 0x9f46668f910542) (w 0x231c19588aea0ef 0x1dc46fe8bb2a0f7 0xa1c38287070e5e 0x9b4211861c9bfb))))))) (q (q (q (q (q (q (w 0x1aa43278651097a 0x131c25a507f8d4e 0x130c54150858ac6 0x5944774a8388ea) (w 0x3c00c8766a117 0x3fbc6395091802a 0x249c4ae843d050e 0xbb445e85c30b7a)) (q (w 0x1d9a639c8ef12c2 0x3a6429b8015001e 0x19ac44d8f111cca 0x258284fc5631872) (w 0x427a855c9510992 0x1ac461c8423067a 0x427e60985631c82 0x19e2858c2e912c1))) (q (q (w 0xe0484f89651446 0x17642e990ab1826 0x23bc4a885d70baa 0x11d425f84b48baf) (w 0x31cc84585d69447 0x25822ebc969128a 0x2582639c8ef05de 0xa1c752508b8b7a)) (q (w 0x258417688bd213f 0x21cc29a8937020a 0x42ce0b289c2a157 0x18b425d8b0f0ff9) (w 0x165c04082870832 0x1aec17690ab117a 0x25842ea85d30992 0x422c4ae90b3124e)))) (q (q (q (w 0x23bc4a28c7310a6 0x1fcc4cd8678961f 0x174c45e82870c5a 0x25942e285d50bb2) (w 0x2f942a0508b92c2 0x114435f859702ca 0xf641e8908b12ba 0x251458789610992)) (q (w 0xdf43b34b0f91de 0x2f945118e251ab6 0x356e264889b08ea 0xc8c34d89bf0cf1) (w 0x18470f865705c6 0x17642e9876702ce 0x165a030cf110baa 0x16bc1ff83f70cb6))) (q (q (w 0x235c08582c303ae 0x19e440b875105d2 0x3994329909106f6 0x24dc03081651426) (w 0x174c2648f111ab6 0x214c4b089650bb2 0x23bc4a285d718e6 0x14dc8484061961e)) (q (w 0x401484845d78a5e 0x12dc732864f1ab7 0x193c23d8d5aa00b 0x249c0408a429ab7) (w 0x356c25a83810772 0x22f421690050266 0x132435d82ed0b2e 0x2c3c03085d712c2))))) (q (q (q (q (w 0x2514639885311de 0x175e736849880c3 0x1864a2856500c1 0x11d426181650971) (w 0x356e2de895c961f 0x235c45e810b17e6 0x37f46ad500592c2 0x59425e865702ea)) (q (w 0x24dc08590050a8a 0x235c45e8081161e 0x2c3e4b085c512c2 0x3b526adca9d0909) (w 0xf2c57787d10fee 0x242c2ea83cd078e 0x21ca1e3c95d087a 0x3d542de83c70a2a))) (q (q (w 0x15140b28c6f126e 0x25721e3c92711ae 0x22f42de8081168a 0x249c1e383810b8a) (w 0x170c4b08927161e 0x1844a890b112c2 0x23bc4a28c7310a6 0xf1e0fb8e3680c3)) (q (w 0x19ec0cd873705a6 0x266c3b48997108e 0x3ec15d81db03b2 0x1dac51e829f057a) (w 0x2b320cdc287068a 0x3ec0cd8665078e 0xaf43b48997108e 0xa7c15d81db03b2)))) (q (q (q (w 0xa1c1a2876b147a 0x1de428781168337 0x45e42386cf0f22 0x1d444de88171b95) (w 0xa7c15e888f0e8e 0x15a447e43c78cc2 0xf361f880ae8797 0x3d021f8c3eb0bd1)) (q (w 0x8c239bcd4f0816 0x6cc759830f052a 0x11445df8c5d018a 0x15d41cd430f8386) (w 0xd9c52447798972 0x1ac4699488f83b6 0xf644d3846691fb 0x242e2978b8907aa))) (q (q (w 0x166c72281a91cc9 0x11dc48549a78a5e 0x2204233490b927a 0x14c4d3894a961f) (w 0x166c0e085971216 0xf64587490b8a5e 0x269e336852f07aa 0x269a317d06b0c5d)) (q (w 0x7042cb890b0b86 0x3962485c52f0b36 0x269e47a829f215e 0xb8a587cbef015d) (w 0x14c4694b4580ca 0x40c4374bef91a2 0x353e211863c98e7 0x372e5a38ab31169)))))) (q (q (q (q (q (w 0xe6a6fec0531295 0x37ea71bc419002a 0x156c4854dfb8ac2 0x5d4012848a9c8b) (w 0x27fc3eb87090212 0x12cc1ce4e598f9a 0x5cc010816e8967 0x80c1c78a2e9d67)) (q (w 0x314c75986d89e83 0x1da43b689970e06 0x422e7f58d1ca00b 0x2e7a7d4c5631f51) (w 0x161c2c4896309de 0x1a3c33586c4a123 0x13f474750ab8d22 0x42be32b8e0a9d1f))) (q (q (w 0x12140248025121d 0x42c60b781750916 0x42ce1ad835d0969 0x23a285ac51b0035) (w 0x17aa85bc8eb00a6 0x1d822f5c73f0fd2 0x33a43b450b98a9a 0x19943318b6e99d3)) (q (w 0x36566ca8efca17f 0x34d25cac3871729 0x310c25750c1850e 0x25e2621c993176e) (w 0x3b12861c4710aa2 0x1bfc51e8993139a 0x434e081816f0e02 0x4366290846b16b5)))) (q (q (q (w 0x436e2b9856d1fd1 0x12ea870c5c510fd 0x16f44af50e39ab2 0x193c87186a2a1d3) (w 0x196c4e089bb0aee 0x4c00684d10946 0xbbc3d050e38b86 0x4c006801721d7)) (q (w 0x8545fb85b8a1db 0x1d6439787df0fee 0xa1c30281fd0d16 0x1f1c455832b1142) (w 0xbdc1af90ed05ea 0x16f400b8013001a 0x5c2e1878f21c6 0x22925fbc013001a))) (q (q (w 0x171445250e38b7a 0x1f7c4128264a1e3 0x7f434587590eba 0x43b419590f106be) (w 0x4c17a87c70c0a 0x438c4508017001a 0x15145f150ed914a 0xbd44a987c697c7)) (q (w 0x3400b8287114a 0x254e87188a10026 0x2d62879c6ad12bd 0x26540ed87391f46) (w 0x222439487470422 0xca40fe829f1136 0x1aa287ac387064a 0x29742dc860317c6))))) (q (q (q (q (w 0x271a5f1c3871326 0x1e45b790670a2e 0x10f44bc8b050a8e 0x181c31f86451132) (w 0x3b2c2dc85b70d6a 0x265c4c98a5d17c6 0x170c3c7838721ea 0xca419290f3114e)) (q (w 0x7f414389530646 0x228444d88890452 0x1e5c5fb889521c6 0x229417a87c721da) (w 0x4c0068017107e 0xd7a4a9c8a521c2 0x254c87549c7850e 0x5c0068013114a))) (q (q (w 0xfa4820483f907e 0x2f8e1f7852692a7 0x39024f3c9e70aa9 0x116c2cc4bf78ac6) (w 0x5643bc89e0a083 0x432a3bcc4c508ea 0x419e44d88890222 0x1be2449c66b1125)) (q (w 0x438e14f80ff0226 0x6e421284290391 0x3e9e07f8fa68393 0x43ae101838b0b71) (w 0x245a876c46f0909 0x15146a250f589a2 0x193c30a8dc29a8b 0xe6a87bc6a70d52)))) (q (q (q (w 0x170c45250f98832 0x43f602a8146a1f7 0x3f1458f80e1094e 0x2a940b981751766) (w 0x1ff43fa87090e66 0x20414385bb1666 0x5c45285c506be 0x180c4448013001a)) (q (w 0x43fe450843d107e 0xa1c2dd8d0d0ff9 0x10f48708d0d8102 0x21fa880c603107e) (w 0x10f43028d0d21e2 0x41d477e4d0d907e 0x2c7c72a834aa0eb 0x33ec7c850f1850e))) (q (q (w 0x5c0068916a207 0x271c83a51058026 0x5c68687a105da 0x43fa4e3c013001a) (w 0x18844558ed12202 0x271a686c8a50a8a 0x271e4528d0d0c0a 0x10f44e38ae10b0d)) (q (w 0x2bbc28d885e938f 0x271e4e388a715c2 0x5c1958cb70f41 0x744009800d03a6) (w 0x264c75141d18646 0x3c8403b87690d9e 0x20348388a43204a 0x222409e8f411b6e)))))))) (q (q (q (q (q (q (q (w 0x36e41c3843d1136 0x22ac87988a7107e 0x271c19191052172 0x1e82686c2290c42) (w 0x3a9c43f8d0d05da 0x20fc009800d002e 0x2048704d0da20a 0x12d409983811486)) (q (w 0x130c23a85771b0a 0x10f41d08f550f26 0x22ac87988a7107e 0x34686879b03a2) (w 0xc8c8828013002e 0x43861148621138e 0x441487082f31105 0x1ff43ce9090a1ff))) (q (q (w 0xa1c620878b0fae 0x222487f835f0102 0x74441f843d1136 0x5c0068d0d0f36) (w 0x1e820e8c9c70026 0x438444181d105d2 0x4c0068017220a 0x22261978cbc83a3)) (q (w 0x226e1b185e3130d 0x74688281d117e1 0xc8c19590f31155 0x2d4c6dd42298452) (w 0x261e2b18be49157 0x38b24e3c3f50b35 0xc7c1664b538ce2 0x8b40e781d30446)))) (q (q (q (w 0x74e0818ea4839f 0xa1c0e787c70036 0x170c3c785c506be 0x4c0068017107e) (w 0x7f455d8bb2839f 0xba41a687a10eda 0x4c00680170252 0x1e3c41f81cf02d2)) (q (w 0x17141af82870b86 0x73e009800d002e 0x1aec4da82c71b5d 0x5a409489b48447) (w 0x1aec0068017107e 0x74444c81cf0446 0x1c0451e90668447 0x2ec40ba81f903fe))) (q (q (w 0x20414387c703f6 0x88c44885c506be 0x4c00685c30f1e 0x20020fdc83f002e) (w 0x1c040ec81f9147a 0x7ee0fd885e863f 0x4cc3238565113d 0x265c52e82d905a6)) (q (w 0x7f414383430ed2 0xbcc3d0835f0452 0x1e6c26481fb05d2 0x73c111889100a6) (w 0x4c00680170c42 0x166a0e7c1d11132 0x73c48b41d18a5a 0x73e0098017001a))))) (q (q (q (q (w 0xd320fdc1651cdd 0x2043c742238516 0xbce23089668453 0x296a1a1c4c90969) (w 0x12f2400c4cb02a6 0x142c33d485f8aee 0x158c1a189169123 0x22660e7835d06b6)) (q (w 0xf4c1eb85c51005 0xa1c1af81cf07b6 0x1514716489f8696 0x13343c7843d0b0e) (w 0xf4c1eb88990f8a 0x73c356862107b6 0x296e3b88a070cd6 0x4cc16e82d50f41))) (q (q (w 0x196414e8a5b0972 0x73c1ae835b03aa 0x227c3b489970cd6 0xa7c70742dd922e) (w 0xa1c2e2835e913f 0x2bbc3eb87730696 0x1e5485a84cd0f1e 0x1f141ae835b18be)) (q (w 0xf5c40182dd1132 0xb760e783d307b6 0x130c3dd8f550f25 0x3e47384a5b89a2) (w 0x1c247f5816f02e6 0x2bbc72c87d71a46 0x1334261878f0f26 0x22643e2834f0ece)))) (q (q (q (w 0x4cc1ed83d307ae 0x12f40a987bb2166 0x73c1ae835b0aee 0x1f1485a891705ba) (w 0xf6c1e983d71132 0x342c48b4be5839e 0x15dc5f28bf18f2a 0x3ae25f2c2dd0646)) (q (w 0xba448b4d0d8552 0x317a5f2cbe50f42 0x317e0e7835d06b6 0x1f1462f8a5b122d) (w 0xf6c1e983d71132 0x2fc45f287c7039e 0xb762bb82dd0646 0x2ecc0b980f921f9))) (q (q (w 0x32440408bf3163e 0x2a94176835f050e 0x1f5c3e787090e66 0x1e3c3c9843d0b0e) (w 0x151426684c30f8a 0x59425e84b91426 0xd6c1ed834f059e 0x73c1ae83d307ae)) (q (w 0x8a40b948998946 0x12f48598133099a 0x1db4381826f0a8a 0xd741ad82870696) (w 0xb743cb832b039e 0x2682114c8990f42 0x34743b48643137a 0x3bc2509c32b0696)))))) (q (q (q (q (q (w 0x3acc62982d500e2 0x1d5e381875702e6 0x1db43e78fdd205d 0x284c141827b0eae) (w 0x13342a4854f0f1e 0x12f485987c50266 0xd3c3b385450686 0xf4c1eb835b07b6)) (q (w 0x1e5c19581cf06ba 0x1e3e44c87a105ba 0x1f123abc1330ead 0x1d5c25c84c915ba) (w 0x1d5c2e690d68eaf 0x362c40f8823140e 0x1e3c137828304f6 0x1e84195822906be))) (q (q (w 0xf6c1a787671132 0xd741e983d706b6 0x245c16e8797039e 0x9be28e889a8453) (w 0xf4c11490f51d19 0xb760e783db07ae 0xd741ad81530971 0xf5c1e982291d1a)) (q (w 0x8a616e81cf07b6 0xb7607c81090da9 0x43521a7c4c30939 0x17363ac875d0fbe) (w 0x12623abc6010b5d 0x158c1a1478f897e 0x435c2e189169133 0x73c1e983d707b6)))) (q (q (q (w 0x3df417a8e8c9137 0xd7c17487a1070e 0xf5c11489470b8a 0x226c0e783db07a6) (w 0x1d5e0f987569427 0x284c3e38f1b205d 0x8a44a380530f2a 0x73c1ed83d307ae)) (q (w 0x66c2b58d5294b7 0xbbc0bc817f0f42 0x127409481690ece 0x6c3ab82250332) (w 0x39ec3e3835f0f2a 0x7541e98a130b8a 0x1e4c26a83db0c42 0x73c1ac835d14b6))) (q (q (w 0x205c79b880a8037 0x1e5c33086050cf6 0x140c07987950036 0x135424c849d1cf6) (w 0x8a44a3835d06b2 0x73c1ed83d307ae 0x296c3c98a130f8e 0x42e43cb401b9136)) (q (w 0x6c3e28229128e 0x73c1ed83d307ae 0x13747b8419b9136 0x1d9e75387ba8eaf) (w 0xd741ac86750eae 0x8a44a3801b0f8a 0x1e4c2e2835f1136 0xf6c1eb83d314b6))))) (q (q (q (q (w 0xbbc3b34359839e 0x3b1c879822b0566 0xd643ca866b0cb2 0xd7c00d87c50336) (w 0x7543108a130b8a 0xf5c114894706ba 0x226c0e783db07a6 0x66e3028eb68037)) (q (w 0x2d2a00dc01b122d 0x387a0eac569037e 0x156c70f42298ac2 0xd6632084ac8567) (w 0x2f9a1e9c6b11215 0x48c24e43db999a 0x46c090879a8eaf 0x24c043879a8ecf))) (q (q (w 0x37a40888a648f27 0x263a3cbc9ff147a 0x311a3cdc46b1156 0x2a4c62347a19a7e) (w 0x403a44dc67f0f77 0x19ea455ca3d1336 0xbd44704a138c7e 0x29962918a3494b7)) (q (w 0x4d456ecb6b1fc1 0x2fc60f488e097cb 0xe1c7be82e911f1 0x136449884c3129e) (w 0x16225f9c85d118e 0x347621a8c5f8a2e 0x16b268cc0811a31 0x24c22d6c94f08ea)))) (q (q (q (w 0x3e1c5fc4d3f9f0e 0x16b417488f9118e 0x296c5f9885d0592 0x25d45f8894111c2) (w 0x1cbc3b78c468b5b 0x2047ad887a94b7 0x21745fc88c703ae 0x2db60fe8b6c97e3)) (q (w 0xfa5f8cbf112e9 0x107c069403f8086 0x22ac3e6404381ba 0x354e0eb8ac897e7) (w 0x25c4738c2870421 0x354c3a6872f0b7a 0x354e46381d703fa 0x23e2746c28720e9))) (q (q (w 0x2e8a6a9c2ef1aa6 0x2d6275cc43f1726 0x2fc25acc1fd070e 0x20325f8c9751aa6) (w 0x5ca406c54b085e 0x2b1e0388203158e 0xd3a5f8c5c517e1 0x2fc42d6434f88ea)) (q (w 0x14cc71b45ad92ea 0x2fc62cd859f0a5a 0x109e21184270975 0x425a675c08119d5) (w 0x104c3094d538a66 0x34ae23c8d2a9d8f 0x334a778c5e50cfd 0x3cde1a6834704ae))))))) (q (q (q (q (q (q (w 0x3eca7b8c3e106d5 0x3df623a8805145a 0x121c24283611e91 0x403e2ad8e649e93) (w 0x40be22886bf0b2d 0x1d5a833c56f1cd9 0xfb4364437386e6 0x122c074806f0102)) (q (w 0x5bc61f8175034e 0x41438386fb14ae 0x1d5e11a82c281d3 0x424614f810315d9) (w 0x45c70984130d35 0xac07d8051137a 0x2bb470785230ed2 0x2a445bb834715d6))) (q (q (w 0xcac8488661053e 0x1aa42e18d58a123 0x38d460e889905be 0x158c26486b50c9e) (w 0xb7c21390cca12f 0x425c35386a3067a 0x425e2b184c90d6a 0x3a85ac54d19e9)) (q (w 0x3c8c664ccc90722 0x3c8e7198371096a 0x386a86ac0eb1975 0xcac69a4e1b86ee) (w 0x20b403f8cd6a1c3 0x3fa472584530646 0x166c46785330a5a 0x23842b58a690b86)))) (q (q (q (w 0x7f40df828721c2 0x14b47f450f589ba 0x26c44d4859b08a2 0x196c87a88db1aa6) (w 0x26c64f881bf09ba 0x1aec29a869d0db5 0x2a2a34ec1bf09ba 0x1a7446f81691362)) (q (w 0x116c2298fe88db7 0x43d63018dec9363 0x15045a9c3d916a5 0x1b6c534859b07ea) (w 0x16f427181bf0ad6 0x438447046db8cea 0x171445682870db6 0x16f446d82ef1192))) (q (q (w 0x237c34e8bee8db7 0x43e425d469d8db6 0x138c2b08e211352 0x197c1958a6ca1c3) (w 0x3fa42fc868913a6 0x12ea536c8df208a 0x22a42cb817b0832 0x1fc4b550458ac2)) (q (w 0x2fdc0e188e1105a 0x233c271842721c2 0x29b40a988db050e 0x237c143869d1c8a) (w 0x16f42e188db0db6 0xbbc46485c5115a 0x3c2c547469d89c6 0x22b236dc60503fa))))) (q (q (q (q (w 0x1f7436d8a6d8b8a 0x3cac412881f0eba 0x238435f88db0656 0x1a7435d88df0d6a) (w 0x2f0a34ec1691516 0x5343e34bc38386 0x3b241a047c782ae 0x3b445b385710af2)) (q (w 0x7f41438d950c06 0x170c4f888cf10d2 0x1ab4441869d11aa 0x3e1c536434191be) (w 0xd0442185c3119e 0x3fa429c84988683 0x342c834856d1cda 0x11d426188df0d5a))) (q (q (w 0x12e41c090f09d93 0xbe484b82df11aa 0x376c19188ad1086 0x170c46d88cf1d92) (w 0x11d426185bd0b8a 0x234c1a08bd49d93 0xcfc83443419d92 0x35a2764c6ad1da6)) (q (w 0x17e419b8d0b20d2 0x232476489d3219e 0x1ab434988830682 0x1514506434191be) (w 0x236c71688cf050e 0x28361e885bd0b86 0x3b426b4c2871b1d 0xf648664ec98aee)))) (q (q (q (w 0x29b42be8a0d0a76 0x3b24356866b0646 0x341c34989d31e3e 0x43a446f834117de) (w 0x237c68386ad1e3e 0x3b441388c3493a7 0x17e42fd90db1a16 0xd045f786ad1106)) (q (w 0x394a441c9d311be 0x220c46a869d212e 0xd0646f834117de 0xb8a441c1ab0b3d) (w 0x16cc0fa838114b2 0x332425c49d38b6a 0x11d47198c870ade 0x17347404a0d82ca))) (q (q (w 0x236a2e6c1fd2096 0xd0447085bd2172 0xd8c2414a5997ea 0x268465e8641146a) (w 0x1f343e589ff137a 0x363c2c4828304f6 0x18146f5854f14be 0x2e3c46d4c35887a)) (q (w 0x5a458885150b7a 0x17144568bf50102 0xe045214c8790c6 0x130c63784b50266) (w 0x24145554e8188ea 0x10f474085451a32 0x11d45fa808111b6 0x234c2e288ad0986)))))) (q (q (q (q (q (w 0x24094490594b2 0x23442de89049d03 0x48c5414905990e 0x234c48288430f8e) (w 0x419c24c47c794b2 0x1f1c6378dff1da6 0x241442184d108ea 0x1f1e52c88d311be)) (q (w 0x236c44e843d1ad1 0x23842e288ad0b7a 0x234428a8bf50682 0x2c9a3e3c8630f8e) (w 0x3fa2482c75d0fba 0x2ffa52cc45108b2 0xa2c6d44a838382 0x242c2cb89b1105a))) (q (q (w 0x16f446d87610a8a 0x234c5f784d50a6a 0x1aec5fa834111c2 0x235434e884311be) (w 0x3df46ff43418f8e 0x26c672284751c9a 0x2c9e4218b111d49 0x22b42de88db050e)) (q (w 0x17144d888d117ea 0x1a7435d83410992 0xd0646f87c711aa 0x20b23e3c5211135) (w 0x20c42b2842d1c3a 0xd343b787f70b76 0x425c470889d050e 0x18842e288ad05f2)))) (q (q (q (w 0x172c17c49b18d3a 0x361a2e5c69d212e 0x34046df81291f66 0x140c29088d108ea) (w 0x2fbe431869d0682 0xa1452c8a831059 0x5941a688ad201e 0x205c464877305da)) (q (w 0x23845f78adb16ee 0xd044d888db0b96 0xe6c1a145cb8742 0x3e0c6fa8824905b) (w 0x26c645682870682 0x178c4f3850f15b5 0x266c3fb862d12c6 0x218c1a6876b0ede))) (q (q (w 0xd042be88d71196 0xa1c310889d0946 0x226244ec9b1115a 0x26c63278e351ab2) (w 0x39ca52cc5630992 0xa2479f4a838a06 0x321e1c08fe297df 0x207a6b4c57520cd)) (q (w 0x241634d8825120a 0x2c460408b1102e9 0x162213fc27f0c65 0x389c1cd4df597ae) (w 0x1c43674e1d9aae 0x133c6ba4e2780ee 0x3b261fa853e9ce7 0x42ea769c1531cc9))))) (q (q (q (q (w 0x2642785c38b070a 0x3cfe20e84191346 0x3b4a7bec5bd1c59 0x11d425a4ed389a2) (w 0x25ec51a4fe98986 0x419e3ba9028a097 0x181452e89bd1f29 0x425e3a185b29f2b)) (q (w 0x16ca37ac6f51a95 0x11a432284b50702 0x433604783c09a97 0x35fa47ec56311f9) (w 0x15cc6444d7f8136 0xd8c5a74c898c2a 0x3c0e0438f02969f 0x436e2a7842f0b01))) (q (q (w 0x4386084890f0905 0x1e42874d0bb0905 0x153430789791e9a 0xe042a28aaa9e9b) (w 0xd6a878c4b9096e 0x3fa47128c6f01d6 0x3a060088e80a1fb 0x10624c80410a01)) (q (w 0xec287fccfd1931 0x32827b8c3b31ee2 0x1abc69c510186fa 0x3a641388aac9a73) (w 0x3402138c66b0d4e 0x11d42618dbf21fa 0x441e3578270a20b 0x172a1cbc163072d)))) (q (q (q (w 0x10042cc45cb8d6a 0x1984755510987f2 0x44454e8ad8a217 0x1f344ff87d70ea2) (w 0x12c625886aa953b 0xd2a886cee70935 0xbdc42d510f8656 0xfbc3af5111918a)) (q (w 0x19e433d85531f22 0x205c76c8d370d36 0x19843a38751137a 0x10262048736a227) (w 0x35aa39bc54d16a9 0x12e66ff84b9077a 0x5c2125c24b0809 0x31cc4274b559b96))) (q (q (w 0xe047cc8cb698e7 0x59425b84bb0cae 0x12a43228a369ad7 0x372e52e8993095e) (w 0x3e661bc80b30809 0x121c24283e90d91 0x6e00d8798a22b 0x3d7a0e7c1cf1141)) (q (w 0xdec2d747999532 0x2e413348a183e2 0x7b418c82cc84cf 0x445e29c868e9533) (w 0x2e9645c8ba51291 0x22e274fc1ed1d3d 0x14c427511982ca 0x14c45c511b909a))))))))) (q (q (q (q (q (q (q (q (w 0x7b47e7511d916e 0x1b840888b129f9f 0x2c4e2358c288dc3 0x24ec4b788751292) (w 0x237483e8972a23f 0x37f449e507d927a 0x42be74090ae9bfb 0x13de236850b09ed)) (q (w 0x448608e812307ad 0x448e29685332001 0x19fc12b83e51469 0x32bc63f834d068e) (w 0x4496081817487cb 0x15ee1e883d50af5 0x449e61f8e7f0d9d 0x160c2c385071d41))) (q (q (w 0x1ac41384ea19dca 0x4386870848aa253 0x197c31f8e090d55 0xd1411c86789c13) (w 0x14b42998802a257 0x40c62b59030a25b 0x12ca11fc23f0799 0x15947c743cd80c6)) (q (w 0xf4e2ae83d28967 0x345a769c56f1da5 0xfd47704d1789c2 0x31760e08c5c9dc3) (w 0x36ba4dac6bb1369 0x1abc6614daf8d76 0xace23d82b29987 0x3cfa179c1c105e5)))) (q (q (q (w 0x192c7b24f3f8ae6 0x30ae2988c2a8c97 0x17aa0e4c5790391 0x132c82245eb8ba6) (w 0x3e3e0e7901e9ecb 0x2032185c9d90615 0xd4c445480d8706 0x36606c869086a7)) (q (w 0x2d52187c569061d 0x44c447469182d2 0x223e08290d89117 0x438a563c139158d) (w 0xd448244b55908e 0xf9663c83e486a3 0x30ba63cc20d1ffd 0x176433c501f866e))) (q (q (w 0x41167bd83cf0ba6 0x19ea824c00f0035 0x44a286cc66309de 0x4e47e350e38ac6) (w 0x3e22897c17502e6 0x3f1c45f4f89886a 0x44bc03b80710db2 0x8ac30e82269f8f)) (q (w 0x57c6e15131844a 0x116c86b4dc38022 0x158c70f50d788a6 0xcac77c8fb0a267) (w 0x12ac2078feca26b 0x265c4c98dbb1e52 0xb7478344ab827a 0x1c243b98e7f133e))))) (q (q (q (q (w 0x15944e38bfe9e0f 0x3fb671387389e53 0x44de22985610b31 0xe6a416ce351059) (w 0x165c71a84b508ae 0x25ca89cc64f07a2 0x2db447b513b85de 0x3fc289ec13302a2)) (q (w 0x2f4c2cd867107ea 0x379c4bb856b14d2 0x6fc27183230656 0x5a43459110a27f) (w 0xbd41a05141a27e 0x118427e80caa287 0x2c746b240cb9fe6 0x26e424385030a1a))) (q (q (w 0x24fc2358965125e 0x32c0978e0489fb 0x264c52b8c5109fa 0x37a43a3874f132e) (w 0xad40df893f0222 0x742065c879053e 0x2a044b7412f8abe 0x3fc44bb845903a3)) (q (w 0x166c45485450ad6 0x3a3c00580a489fb 0x75489081b30316 0x3fc420f84531bce) (w 0x3fcc27e858b07ea 0x138c45381bf025e 0x444417b82ef11ee 0x159488244fd82d2)))) (q (q (q (w 0x7462de81d08abf 0x5a415a82cf1ca5 0x3fc43388f7c8b17 0x166c4d483f51e7e) (w 0x216c26485630d6a 0x167a4dcc85b037e 0x3cfc4414b1d9e7e 0x14b46ac8ff10d52)) (q (w 0x31bc71283b70a66 0x132445391051fd2 0xede1a085630d6a 0x3df4416c64f1059) (w 0x31462b186b50992 0x6a47234d658b86 0x3cfc7f88e6508f6 0x1ad426485630b2e))) (q (q (w 0x22643278f7c8353 0x314223dc5630d6a 0x1724716489987a2 0xf442b186b51132) (w 0x35640d586a89133 0x193c71a8c1d0b86 0x13241e8847b1132 0x150223dc5630d6a)) (q (w 0x22662648c6f201e 0x19c452c8cc90685 0xb7c35386a90c9e 0xeda1a1c5630d6a) (w 0x23dc4dc85410b16 0x229c2b188990686 0xd0c1ec8d648687 0xd0c0d4859a8687)))))) (q (q (q (q (q (w 0x6a62b186b50992 0xd0e2cd83f50b3d 0x1ad42b181a908f6 0x171446241a98992) (w 0xcac2528f34876f 0x12967ca876888f7 0x25dc2a281d1076d 0x244c4bc41d18ad6)) (q (w 0x162e23581fd070e 0x216c44ccf87076d 0x26e67c3885a914f 0x18147f8845112dd) (w 0x26a42cd85b90a66 0x1d640df87df025e 0x196c0fe83870d16 0x237c19581d1076e))) (q (q (w 0x229e49f88a705ea 0x1a843df855119fd 0x11ac0fe83870b16 0x1a5c4b2813f2022) (w 0xedc23588df053e 0x237c14f832b2106 0x229c44c885b05ea 0x1a8427189b88d43)) (q (w 0xc8c72546a1876e 0xedc89e9140914f 0x12124dcc6b52286 0x85428180691c7e) (w 0x6fc4ff872f0b36 0x4cc14387550eb2 0x7f45ac896f1372 0x138c8a1829f0b7a)))) (q (q (q (w 0xedc235889910b6 0x1a844bb86b503a2 0x138c27e8a6883a3 0x29a48a1913f0196) (w 0x180c4d140cb89c6 0x24fc2dc837d093a 0x24bc0bc81d1070e 0x53c0a487950b86)) (q (w 0x7f4271856b0196 0x26e43ac87df076e 0x6a44a682ef11ee 0x21e44fe8de88197) (w 0xbd446f829f076e 0x25dc17788f70656 0x14cc2d041798196 0x24fc0978ff31fe2))) (q (q (w 0x6fc2718d6102f2 0x2ffc20c8ff082f3 0x138c4008ed31e52 0x1a8447b41d1837e) (w 0x25dc0bc892f05de 0x196c0e8894d0196 0x265c52e86da8197 0x74614382ae82f3)) (q (w 0xabe5fd832b076e 0x25dc0d48f871299 0x32c42d83b7055e 0xba447b41a98f6e) (w 0x74c43c41a98352 0x6a446f83b7050e 0x32e065885b125e 0x2fea0d4d0091ee1))))) (q (q (q (q (w 0x2e22065c5c30196 0x3aa20e9c4770a5a 0x1f5c39b42af8a8a 0x44521dbc6ff0e12) (w 0x32c4b944fd804a 0x1b6e1f090368d43 0x84a3cacc3d0c55 0x1cbc52b8ecb09fa)) (q (w 0x1d1c3a6874f132e 0x3e2c0fe8a49057e 0x23147eb846b053e 0x2d3c79042bf91be) (w 0x1ca44ff8f6109fb 0x1b3c738846b0e56 0xafc5ac888b027e 0x23140fe891912ca))) (q (q (w 0x256446f829f1f16 0x162a15fc46b0d42 0x1b547f587bf09fa 0x2d641c3813f1f46) (w 0x23140fe891912ca 0x1a844ac829f1f16 0x76c0ec87b708d6 0x237c15f88c512e6)) (q (w 0x13f62de8972857f 0x173215fc2bf12de 0x25ca2c5c13d0a9a 0x23147c3892f0b86) (w 0x22661428cd68b9b 0xafc2e682f510b5 0x15c435342bf92e6 0x76c36c45cd8ce2)))) (q (q (q (w 0xafc89d88f691bf 0x170c4978ea710b6 0x13f44b788c512e6 0x24ba15fc6a112b2) (w 0x17144b944fda172 0x3c8480b42bf857e 0x46436786d912cb 0x26e617a89728233)) (q (w 0x277e23b852d13bd 0x42ea350c6a112b1 0x122c242846d08de 0x29665a8893e9493) (w 0x132c0a6847d1839 0x1e9e04087a696a3 0x2fee0b78ffb02e9 0x151c1e78c3d18bd))) (q (q (w 0x378a628cf790a96 0x2c5c33b4c5f88be 0x7e42da4cff9336 0xa947074d618c12) (w 0x3f609e80fc9acb 0x2dcc16a4de7868e 0xf3a5b9c9971326 0x266c2f1840f21b2)) (q (w 0x401457c8e9716e6 0xd1c32187690ed6 0x232c46b8de71c1e 0x2326464813d0682) (w 0xbc21b83511951 0x39fc651817302ea 0x1c0c59580811ebe 0x21a44678aa51576))))))) (q (q (q (q (q (q (w 0xa1c1a585c30eda 0x232c23f82ed115a 0x1c0c58848699192 0xd2c2e1876d119e) (w 0x232417688ad050e 0x21a4468869d1086 0x2bea434c69d1086 0x10443b0855116de)) (q (w 0x171445682871196 0xc9c19683410cc2 0x2caa464cbf510d2 0x2a9424e88cb86c2) (w 0x3a94468876d01e6 0x1a9c3278b27069a 0x1ad42e188cf0ad6 0x21a419188c911c2))) (q (q (w 0x22b434e8843050e 0x30ca34ec65d0b8a 0x1a745ea4843852a 0x172c44e88e08d3b) (w 0x13242e285c3119e 0x16f446d869d11a6 0x1a762908b768b97 0x3e403886d51fc1)) (q (w 0x1dcc384816f02e6 0x1cda434caef0fae 0x1cde3b48771140e 0x162444ece6b0fad) (w 0xd04431851b115b 0x233c2e588d5087a 0x16f446d8a6d0b86 0x172e28d87d28683)))) (q (q (q (w 0x191c32489fb18c1 0x11ac24147d396b2 0x190455f48638a26 0xcac1a348c98f9a) (w 0x23464ff90e8919f 0x21a461d901d0e71 0x1f5c3b98d231cb2 0x2bbc3e6899b18fe)) (q (w 0x10bc1c18aaa90d3 0x151c23889ea91a7 0x235e28d858891ab 0x161a46dc16520fd) (w 0xf942c448e1885e 0x32bc79b49fb8a36 0x3acc5c04a6d98fe 0xcfc55e4b11895e))) (q (q (w 0x16bc0f585ce957b 0x2f5619486d2964f 0x3b1213fc5e504fd 0x2fd67d186d908e6) (w 0x3042619c36b0759 0x9d46aa4c1184a2 0xd061a088dc9bcf 0x2d2a117c425045d)) (q (w 0x34c1fc84650836 0xfe605f808701b6 0x10962ae8567128d 0x24ba46ec6051665) (w 0x4d46a64e0586e2 0xacc11480149a9b 0xa9419783068453 0x1af453143078cd2))))) (q (q (q (q (w 0x28d413d8b1694c7 0x104c3128b169c7f 0x260c34d83450cf2 0x1d444de876b102e) (w 0x2bba723c747147a 0x35940c84e5395c2 0xf3c4f38711027a 0x384c2798b770a46)) (q (w 0x1da44cb89bd18a6 0x316a279c32b068e 0x2fac5e04c5b8ae6 0x170c2de892a97d7) (w 0x253415f893e9c27 0x3a3e2b68b529cd7 0x2b3a74bc5130909 0x2b3e2a68d730c82))) (q (q (w 0x1844100825904c1 0x351a12cc33104b6 0x15b4732425b87d6 0xcc62908a7684c3) (w 0x97a6a3ce1312d9 0x1304506425f8a66 0x384e2ba8eb0941b 0x19603280590781)) (q (w 0x39960b3815f0035 0x374a754c563203d 0x134c12f4dd38ab6 0x33ce679834084bf) (w 0x2bd279bc9b910b5 0xcc1eb4af58a26 0x2ac628b8ab09ef3 0x311c7bec0e90ee1)))) (q (q (q (w 0x3fc603181b89faf 0xaea317c62f0699 0x207c3a887b31e96 0x21323ecc7d9104a) (w 0x3dc78e4f4b85de 0x2fcc2c14ff3857a 0x25bc7aa893a97e7 0x13247224ffb90ae)) (q (w 0x190c72450098d76 0xa1c6238afb0ed6 0x404632186789c93 0x19e280ec0cb12b1) (w 0x2bcc257507f93ea 0x420e67d8da295e7 0xaf2874cec1224d 0x4446324864120fe))) (q (q (w 0x4002808d0110579 0x14c437511588b6 0x148455a513b90da 0x389c4068790956b) (w 0x290a89ec0f702d6 0x43c40998d191a8a 0x351621e8d198102 0x33ea878c51b1135)) (q (w 0x260a3cecea10f3a 0x260e2a68347143e 0x32bc50fc75f07b5 0x31fc16784df1f12) (w 0x14c41e82be9d43 0x44fe86c89fa907b 0x4506156811f0599 0x12628a1c3031469)))))) (q (q (q (q (q (w 0x32ba8a2c4750986 0x1c04383899b0ee2 0x35961928d64a28f 0xe260a08389095d) (w 0x19fc63f85e31c7d 0xac7d151498506 0x137c5758e0f15da 0x2522575c29f059e)) (q (w 0x1445aa514b8b7a 0x428628990a096ab 0xa7c16a8b5505a5 0x209c84a876e96ab) (w 0x138c4e389a8a12b 0x83e14f820e938f 0x3c0a8a6c15318f9 0x18e406e4f03837a))) (q (q (w 0xa1c21e85ca8c73 0x83c6369080a29f 0xa7c16784df0eba 0x10f42e5886e841f) (w 0x4206356827098db 0x115c2258e93208d 0xf7600783dca08f 0xd34623895d1999)) (q (w 0x22f47f088c0a2a3 0x91c05c5151a2a2 0x412206ac0db01aa 0x15147f44247802a) (w 0x91e00c8246a093 0x37aa434c51310d1 0x350482851538c16 0x137c3b587011a83)))) (q (q (q (w 0x137c4345155859e 0x541ee4869859e 0x137c7ee88c087bb 0x1c1c3b888bd059e) (w 0x36d28abc7090fae 0x3e326dac5470a12 0x3df41a651598ee6 0x22d426688b89efb)) (q (w 0x15141918d0aa2b7 0x1a3427c8246a2bb 0x457e33586ad0262 0x274413885f90849) (w 0x91a212c6bb112a 0x91a8b0c5310a72 0x2f5c63b516388ae 0x3ad44bf909297af))) (q (q (w 0x1dac40b912a92ff 0x142c51e87511c8e 0xb3c26f898f0a3a 0x36f24c7c32b0cc2) (w 0x12aa723c67913ea 0x272c43844ab8cc6 0x391c2558746a2cb 0xb3c26f91111b7a)) (q (w 0x1a9c4d886a88957 0x26c62b184c90d6a 0x2fdc79f8883084d 0x2f7a441c56311fa) (w 0x38b435183d1083a 0x198457d4bdf96a6 0x444635d890a9c8f 0x12da59ccb3902d9))))) (q (q (q (q (w 0x227a8b3c47d02ba 0x178c74251698656 0xa7c1958aec9d0b 0x39c60fe8e70a2d7) (w 0x8725eac32517a9 0xb54369820301c2 0x1da44cb8d49159a 0x77c38d8bd5068a)) (q (w 0xa7c15d82bd0056 0x19ec541863081c3 0x2f4c354865f0c06 0xafa10ec56b0d6a) (w 0x22ba541c0531772 0xbd41a082ef2112 0x15f4029901d08d6 0x1d844634bb990c2))) (q (q (w 0x422646085450ad6 0x19b429880410935 0x45b60a988408083 0x3e5a8b7c8431aa9) (w 0x2e2a7cbc8250fc6 0x2b0445b8545220a 0x231c330887f1eaa 0x45ce89185d6a2e3)) (q (w 0x2fc62648bf11fd1 0x21828bac55d16a5 0xbd41a051778dc2 0x45e66b4910485eb) (w 0x45ee8b08e6d2289 0x2ab28bec64113d9 0x45fe2b989910846 0x21241fa83952199)))) (q (q (q (w 0xdb423a8cbf0932 0x2ea61be8ba8a19b 0x3cc515899f1081 0x193c3388cbea303) (w 0x461628d8860a307 0x15e47d75187918a 0x3f562bc8fd49f5f 0x448a8c4c5791829)) (q (w 0x462e2cf85a10ace 0x448c800855d0b35 0x462e6a9918b08a2 0x45328c6cd1510c1) (w 0x45328c7c391099e 0xe446fb514d8722 0x37de08590b08723 0x16221f2d0d907c9))) (q (q (w 0x145458d8dc71aa2 0x41526a8c86102d2 0x12bc2bf86770c46 0x1bfc4cd899306b2) (w 0x2a7c45b4dc78e02 0x22d47d5846908d6 0x22c445e8c3d087a 0x3dfc1994a9f81e6)) (q (w 0x181431386230696 0x266c3ef85b90c12 0x1ee43d887b50ee6 0x230a199cc3d0eca) (w 0x147a08333153e 0x1346e3816f0096 0x22c445e8c3d1ef6 0xe3c6db8dc702e6)))))))) (q (q (q (q (q (q (q (w 0x372a000c13b0002 0x2f2c1af4005870e 0x12e23a8e0b1e2a 0x12c24c80571e25) (w 0x319c8008d9b06da 0x13046ab84750982 0xcce34e88608097 0x23021c7c37d06bd)) (q (w 0x40ba311c8c70c0a 0x1164531469d8ac2 0x1ed62bb8b708ecb 0x21044348cc51645) (w 0x128c45e84d122b6 0x298e45b85131182 0x2c8c45e88691989 0x22dc77d8a9f8a26))) (q (q (w 0x2dc646285bd1182 0x39c024801f0109 0x29c40d1816f02ea 0x2e7a042c7090e32) (w 0x193c7164bcb89e2 0x45dc4f84c3d9376 0x2104633c8c5116e 0x10f45084b7196e2)) (q (w 0x151428d88b51722 0x21247128861219a 0x23041ea857d1456 0x382c079847f0b7a) (w 0x23145b884c308ea 0x1d5c13d87f89423 0x1c43b98751069a 0x161c68d87d700ee)))) (q (q (q (w 0x22d4572843d0a8a 0x28a23abc8bd1162 0x198c4058a75137a 0x87c51a867f0ec6) (w 0xc0c13d86290c4e 0x10cc6918347069a 0x7487e85450b0a 0x9ec39e86eb015e)) (q (w 0xd1c111834d0606 0x29c40d186dd0ed6 0x348c43086fb140e 0xdb48a285031722) (w 0x21fc45e88b10eae 0x382c07983df07a2 0x41ea057c4c308ea 0x87e1a382e90aee))) (q (q (w 0x231c45a83950095 0x26f45038f8315de 0x146c10f87690ee2 0x367c87e88610a8a) (w 0x21040578341024e 0x130c23a8e0b1422 0x21fc2de88c116e2 0x267c662404b918a)) (q (w 0x22e43b68703015f 0x1f5c2a58d14843f 0x36d43849147146a 0x22bc09e83252302) (w 0xd1c1a6825705d2 0x2104430851b043e 0x22f445880f31456 0xdb61a0847f1172))))) (q (q (q (q (w 0x2c42313c13d1989 0x1f2c38489931d82 0x36dc45e918d0fae 0x22e41a083df0c4e) (w 0x1acc1198c2e8c53 0xd1c8a883231fd6 0x1d7c17488af1aca 0x18a42a28b8b0a96)) (q (w 0x22f445886271b6e 0x12c1a088b910fe 0x2102314c8c507be 0x18a6314875793e2) (w 0x3d45c083590cf5 0xf7c45e88610a36 0x12c45c88c51b6e 0x1d5c313816f1d66))) (q (q (w 0x1db44c9899b0e06 0xd0431487690ed6 0x2352314c04b1172 0x152c47047638a0e) (w 0x3c8400f86ce91c3 0x3454538813b026e 0x1f3437d816f02ea 0x40c36e8b910e02)) (q (w 0x25ec8224a118a36 0xb0c28386490046 0x28f44cd86dd057a 0x28a63b4876b1326) (w 0x192415082572095 0x377c2838347069a 0x1b744c98771057a 0x1c0437f8707147a)))) (q (q (q (w 0x22c450888609623 0x450a5b8c3df117a 0x95c2a3854b046e 0xd3468a8a710346) (w 0x1dac3e686fb068e 0x29c628d86dd1722 0xf7c45e88b110c2 0x22bc14f8f8a9aaf)) (q (w 0x27ac79086cf05de 0x3aaa6e3c8bd1162 0x371c5c086630a8e 0x22f428d80fb021a) (w 0x3cc705846910c2 0x2dc442084dd07be 0x231431488b91aae 0x2dc663386298096))) (q (q (w 0x389c0358001088d 0x1c243e5817318ee 0x1d043dc89930f3e 0x152c79086cf095a) (w 0x35cc08480f91702 0x2c8c3138b5b1b6e 0x22f44588b711082 0x2314289846b07be)) (q (w 0x12c45c8629116e 0x1c240578b228097 0x22e4289883d0f5a 0x218489f8d1480d7) (w 0x264c3e6881512f6 0x1e8c4ff8a570ee6 0x22c4235883d0f5a 0x69a057c0f3118a)))))) (q (q (q (q (q (w 0x1f3437d858907ce 0x146c53886dd1722 0x22c40578a2b10c2 0x2be07988c5117a) (w 0x111e6ff856f2001 0x11d44248e1f02ae 0x453480044ad916e 0x22ba314c4d11da6)) (q (w 0x38823a0c2e90666 0x231c13090010ae6 0x46c1af81570e82 0x144c36883410242) (w 0x2bc45c84d1095a 0x2be079804b118a 0x1acc45a8a9f1181 0x37fc25d89a31992))) (q (q (w 0x9848008573084e 0x102c5e544ad90fe 0xf844ff87d70b06 0x5bc5eb87010e12) (w 0x1a4c25681331236 0x144c25188bd1162 0x12b43a088c6895b 0x12c4628f550682)) (q (w 0x1d06057884101e6 0x111e23a844718dd 0x367c45791690681 0x111c099816302ca) (w 0xc8c3ed8e0882c7 0xa7c70786dd14ea 0xe04457834110c2 0x4cc0b285031b3e)))) (q (q (q (w 0x31bc8828e251fd2 0x2104079887f0aee 0x22dc0258163118e 0x58e46280af0e82) (w 0x4602223c2e90681 0x173445786b322ae 0xf0c1a3832305d2 0x22e41a0836d043e)) (q (w 0x1ac45b886109da 0x21440b474181e6 0x1f344fd8fbf0876 0x1b741e180858ed6) (w 0x218428d87411422 0x22e445e88b109da 0xf14042443b81e6 0x21628d8a110dba))) (q (q (w 0x3cc45e88b110c2 0x1acc1894741880e 0x22bc0cc918122ae 0xd1c19182e90376) (w 0xf1443080c7043e 0xd041b68d9f023e 0x400420385790e82 0x1ac45b88b90876)) (q (w 0xf9c1b640c781e6 0x146c04281a70b12 0x22dc45c88bd1162 0x1c044ed80f300d6) (w 0x1b7210fc7090fae 0xc4e3808b110a2e 0xdb41e1821f10c1 0x22e445e88b10626))))) (q (q (q (q (w 0x1ae079806b116e 0x87e11c907f1bbd 0x1b541c680230fb1 0x87c7c88a351562) (w 0x141c28b8a29069a 0x260c85a8327065a 0x22bc4638661088e 0x4f409d8137018e)) (q (w 0x1ac0b781750266 0x3cc45e88b11172 0x144c1748b2280d7 0x43da063c841116e) (w 0xd1c46383230d66 0x4cc2668c250666 0x130c45b80c7115e 0x2bc420806b02c6))) (q (q (w 0x3542063c8c50096 0x1dc44ff8703140e 0x22dc063876b0eda 0x58c26184a322b6) (w 0x12c057884100d6 0x33d446340c7918a 0x144c06385450aee 0x58c2618a63116e)) (q (w 0x12c057884100d6 0x451c67f40c7918a 0x1904236842f0e02 0x31c8398bd702de) (w 0x22f44588a630c42 0x144c251915b01e6 0x1ac0b184c3116e 0x231402580af1082)))) (q (q (q (w 0xd8c21a8a54818f 0x456c45b8513018e 0x1ac25181630986 0x231407980af1082) (w 0x9bc607406b8096 0x3e243e689ff1336 0x31e251915b015f 0x398c8008cc918f9)) (q (w 0xf845eb416390fe 0x3edc0b181331236 0x31c28980af116a 0x10e42f18ade818f) (w 0x31c314884086db 0x22d2063c8c50096 0x2be46280c7015e 0x2c5a063c1bd199d))) (q (q (w 0x88c5618adf0cc6 0x1f343b9899b195e 0x20ac21f88850fae 0x15d4710835f018e) (w 0x54c8008d87080e 0x144c45e88b11da6 0x12c03580af118a 0x2be45b84d1116a)) (q (w 0xba44578869181d 0x22d405788411646 0x22dc4628513117a 0x210458d84ac815f) (w 0x231a063c4cd0c52 0x59445780c716ee 0x2bc266851302c6 0x2be02588c5116e))))))) (q (q (q (q (w 0x31e1ec856d1c39 0x2bbc0b1c43d166d 0x40021afc8b51182 0x10ee27c83c58aea) (w 0x31bc712815d071d 0x34041a7804b0876 0xd02057c06b015e 0x35ec4f542ad855a)) (q (w 0x2bcc3138756869f 0xe3e1a088b5070e 0x10ee025857d10f9 0x22bc4078579118d) (w 0x126c23b900105d2 0xba61a082f51082 0xba426c9185071d 0x44f44c542e98a8a))) (q (q (w 0x2c440ba438f9366 0x1f3c5528c32895b 0x1ddc1e7842f11c2 0x12b408386cb0db2) (w 0x145c1c781371d06 0x18a61c38763069e 0x15c44c98f4d118d 0x40043e587d1082e)) (q (w 0x101c21788e1017a 0xd34376879104ae 0x28a403e8e27068e 0x4dc314807702d6) (w 0xd3c7418517071e 0x22d442083870ec6 0x22f445884d909ba 0xd3205ec47f0a8a)))) (q (q (q (w 0x41c2568a29043e 0x145c51a83cf1ef6 0x260c193832d0a0e 0x15e446391710cc2) (w 0x87e20388bd1162 0x151410f8f6d1365 0x198c2838ac0843f 0x17248a488c0869f)) (q (w 0x1f341c3899b116a 0x145c77289eb1a0a 0xe3e1a788bd1162 0x22bc575857920f5) (w 0xd3c1c7879105de 0x101c2a288bd1162 0x126c234821f1082 0x126c23b90011172))) (w 0x231421d82e9017a 0x2bc45c806b0096 0x17b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3407754332579035440613137322287111),(2,124832437984112002132787240),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,131951194325124),(24,62871669742819887916654734),(30,7674732831760427630725),(31,990910679572848773),(32,5131999341297973902823682334802054),(33,7637744768020833730696),(37,9298280522168046198824),(41,16979255381),(48,7181353014),(50,7969930299079092658311),(53,9298280501825806016552),(57,99136086609449551411879943),(66,170158797699022538564539657865919639789588),(72,9150490364358582894632),(81,1117003217700716560),(87,9298280527665604337704),(94,76171514118690171530256424),(96,539804728798110070748749037703),(99,1148538315999994056),(101,138555177050236),(106,62871669612198455084646532),(108,633901773380059437864664465589),(112,762603103169231981860436148264),(116,15827720793140509253657),(119,100067639189659),(120,14161494171),(126,1445703312832929799),(138,15717068780756244143063044),(139,20771337599837721755763337266649415684),(140,32154296157679423409392996117591471140535823024132),(150,116560313385109),(151,9445746396066469290144),(152,1148557009912176828),(162,767606847874518221259964350482),(163,25994340335139282386731012),(165,1116993323170717828),(173,136351724003460),(176,136349643087893),(177,13023910276128049774660),(188,1860056472676130857),(199,1270064574820999191),(205,13208440776057699360841),(212,6652838345989826892325654798319620),(227,421967749017621098016838501415330152333316),(228,9408807865323961450646),(229,968389374981496855),(230,1720497661725851761),(231,1966243),(232,572019279244222505),(233,123709756711113),(234,123708950913159),(239,1315075283132653572),(240,1315079681179164676),(241,1315079681447600132),(249,810742502202318980),(253,1148536114761842854),(258,10846928735012546469894),(260,100067236446375),(261,95668787273862),(263,8782545827965667751368703279775748),(270,63145794357942331747352403884286812208),(273,21475762193),(275,77078245444448234050519202),(276,8302007728900404772999),(279,13423403151),(280,102266259734690),(285,9445872500154771898528),(287,1207024624592855044),(288,15385070972624821321740),(289,1080961229026295973),(290,77380587593335930254500013),(291,131956026753228),(293,584376010969011970168549965992),(295,77380587593326032837787810),(298,1657386790648406055),(300,128461577598996833016102959),(301,4132561604457372418052),(302,1139534415213011140),(303,1013427027905683604),(304,1148538315999994006),(306,115465624213973144688902182),(307,4868293349594306856941850400456836),(311,114860497212371975625351241),(312,9445881522747390787746),(313,16108085391),(319,13577366650331427348521),(326,152458630924802334858062705820768063848457),(341,77077913330979720920457388),(342,12013690932),(343,1153061709118103647),(345,1013430327178879111),(348,1387138925356941332),(351,138546787311701),(365,1842034377115516977),(366,14942245541958624911366),(370,12282306612),(377,1013430876867469457),(378,16711360564),(386,155039394127890),(387,1878070867561734170),(388,105016045502636),(389,77078356169914581881782296),(391,596755108650588329170550530184),(392,968391031027835033),(393,695760084921393312278482690068),(398,16912982196),(399,5699619561863679452929678502952966),(400,279253416688295958),(408,1391681012522197021),(409,6198678034644266836008),(410,105015642783906),(411,1148522920622260386),(413,6752310066280509227158),(416,1474612),(417,9445746397715736666272),(420,175929444253713),(423,68725987065947),(424,5679290115979549802650395551670280),(425,119998505593084561550655492),(426,136342998818837),(427,196821105123395),(428,1540298698364862486),(429,896305396087570564),(430,950348591616016516),(431,594271671346506171922812272680),(436,1459208065542299652),(437,1459212463857246212),(438,563012082338594893),(441,7969952822025367265413),(447,954875284611965077),(452,12617996332615961337863),(456,65289927291497307480203399),(459,999917328870793351),(460,117661570236615),(461,113263121064070),(462,117661167575174),(463,117661570228358),(466,1396198906136027189),(467,34155733401252737667211269),(468,9150274191577006022788),(475,1265581320789745743),(482,8228229759804418359336),(483,38388006967723750129573908),(485,8302025743848468381841),(486,119310435016855),(487,15053020595190753755202),(489,1148557008301678808),(491,932334193106534532),(493,122113314174698170788184105),(494,981900731069595794),(498,940931148534572090232270340162),(504,1639371844329447468),(508,594278926082371302174800093319),(510,13221855373),(516,1612476688926122063),(520,4685981949314176983088),(522,7933005284632488460420),(523,128452427041132916653998094),(530,77078356174453923959717974),(531,1076479072627450006),(547,16711606324),(548,2271892347914856037619194541916176),(573,38387453484350490653679638),(594,1445725306958168126),(597,170159130188585456867532092506895076761620),(598,20771337609743962153329681158490980360),(600,77078245444445487419154622),(601,123709488275639),(604,972895731106103433),(623,1491011),(626,119310501748822),(627,1387137823630499845),(632,1531276106215890964),(633,21104029996758301367311643179781152793),(634,3449173),(635,15385147559110341468186),(638,76169705905376451808206935),(639,67103352950413652806238343),(642,1080947480969519125),(659,2150173130585465956269840052797468),(660,136904230830152),(661,2515281262251981731506388558430236),(670,138553499295956),(673,756673463116800040),(683,1022637609015944406631692296217),(687,9187491979584224272546),(701,1144037465621446861),(709,38387564173822130957656089),(726,139649050722388),(733,1657386792661942313),(741,563003285104361501),(742,140754602909886),(744,508940846444748841),(747,8117549295912521187534),(749,4686036006804564549680),(750,3456759796463128546018536984818365511252484100),(751,1445689568937812009),(755,423386195406520339),(756,1639371844329504812),(757,4575283464424686731308),(762,1148557009912471759),(768,1135039063399170220),(774,14093884491595489198127),(777,13503584177088541343790),(779,1153061708514443439),(782,131957436039342),(783,139654017433774),(785,1144046258022637608),(787,75262310749017917821755415),(791,508967238280806448),(796,636374026791797746632246788232),(805,572025879736541237),(806,1387155418165714973),(808,1130507972356915350),(825,140203706269883),(830,1711436585126035515),(832,16644644976),(837,1396149973036736553),(840,84632186827337429963423764),(843,26297162171439285639913479),(844,945824577910232236332455313452),(846,75264524615085071064031439),(848,16912449632),(860,1148538315932745878),(868,2804229396311381688324),(869,1751936540138848260),(870,1769950938648330244),(871,1787965337157812228),(872,563000536660877332),(873,1751958533056086060),(874,1823994134176776196),(875,3318039),(876,1842008532686258180),(877,32039854998555396451901444),(878,1878069770264682516),(879,228700096462856),(880,68725181423645),(881,1445717610041311280),(882,1860056471401062438),(884,59489890207574397043324279231441207312),(885,3318029),(887,3481873),(888,3547409),(889,1540282755446136851),(890,13209264926540284968967),(891,1992356458997280194564),(892,51509329287318229683920247373133037572),(893,3514653),(894,3350807),(897,3449113),(899,3514649),(900,3547417),(901,508960090515644457),(903,3318043),(904,3350811),(905,2629917),(906,27808430166961556428062732),(907,226505905651792),(908,3547421),(910,3252517),(912,1139547060267884750),(914,262460819745340580137078677510),(918,1589797059492626440),(919,3481897),(921,3547433),(922,1769972931565568044),(923,1445725305884565583),(924,1783483730447679532),(925,14352044320389790793794),(926,1819512527466643500),(927,1842030525603495980),(929,34156249986663390040768556),(930,210015244632123),(932,238718269719232532),(933,61147003104704681321038613582090436649),(936,3547445),(937,1139548159443697837),(942,3547447),(943,14942340130748496445506),(944,572019281391968329),(945,563003285842878534),(946,9335137992517187469517),(947,7896021699202881994838),(953,3547457),(954,3252549),(956,7933059328379182063750),(957,3318085),(958,3318097),(961,1535771458297954312),(962,3023177),(963,3481929),(964,3514697),(966,3318111),(967,8302025743299115630788),(968,14610298737421724516418),(969,7895895594564756512854),(970,8276134276315008747109334949511234),(971,1878047778421514269),(972,11843138484485361008665),(973,3210116313280386867225),(974,36998185572564990936971705281908684104896126222344),(976,24093007913),(978,77078245453455433305161881),(979,29319919527911915526496276),(981,563000536660877337),(983,3579091736498885230614),(985,3449175),(986,9445881516149850865826),(987,138555176222792),(989,25569402921),(991,1535765960001511462),(993,1580821747216007212),(994,1008926177124515936),(995,4612194984564613259293),(1001,3210062270084858322966),(1002,114855922816204097899888765),(1006,3449191),(1007,3481959),(1015,76472860084835697019748486),(1019,3481969),(1020,6247244621162274576897000062631940),(1023,1860053722890649650),(1024,123709488152729),(1025,136354073264332),(1026,9335065929974743187604),(1027,1445724206037114900),(1028,562996686222655517),(1030,436896997912944662),(1031,572010484828921881),(1036,18858098736),(1037,1148541615004549255),(1046,621521163655566659713746190536),(1048,1657386792661884945),(1054,1531277205459083284),(1055,1335320),(1057,1085469776657268881),(1059,548888),(1060,7859069664260307075112),(1066,2150098843603716468584700197396484),(1071,1148536116573946006),(1073,12544348973408069525572),(1088,1139548160853287132),(1089,633902378470248622275396559039),(1090,1585320401322975249),(1091,572008833883742228),(1092,1720444884026351671),(1093,25692699261630871540932613),(1094,1585329197751640141),(1095,4612077878326159679510),(1096,1711436586065551445),(1097,140204713058492),(1099,1130524467044843668),(1100,279245719435616264),(1101,563012083076792361),(1102,23690354729),(1103,34088551882774),(1104,1062973770632175749),(1105,138554573168781),(1107,1153061706366836799),(1108,9445746396616225054880),(1109,1878069770264682532),(1110,508960090381484073),(1113,77380144799411771899838671),(1119,1261038133911388179),(1124,194072191664211),(1125,12101951369313712939033),(1126,9408924968811891458255),(1127,21475876919),(1128,69288159443514898147943011749539758086),(1129,3579091736498683846664),(1130,436899747497435206),(1131,1585335794821365789),(1132,169328750534692),(1133,77380661375799829842084023),(1134,4685981954812741812272),(1135,123615100264526885496700934),(1136,1585320400987480137),(1137,7379206589574336405571),(1138,544758907138954726934582444164),(1144,1396149973305188390),(1150,9408979020254092648654),(1152,29140413972516),(1154,4686022494354066038822),(1156,7047444454062500708488),(1157,9445872500154973249752),(1158,1720444884831969359),(1159,32039670540121858879045636),(1161,1544773159256252454),(1163,136349240836228),(1167,3394583752915957219336),(1172,33853944816841031409844268),(1180,68010121088617062100770900),(1187,981902380337037398),(1193,1477231810236194886),(1199,9445881522748598501550),(1201,1657386791655301168),(1202,67798660490777699302040510613112242205),(1203,8302025743298780012704),(1205,571987392467378184),(1212,1540282755446358089),(1213,1540284404713799759),(1214,1950085029682266120),(1215,34155733486817281222803473),(1216,15385147574503235821645),(1218,1540282755446382614),(1219,1148541614467752086),(1220,15237582613719651262526),(1221,3468379737509561810952),(1222,1387155418031472665),(1223,314474552821478172110793121817),(1224,9408812373322977894598),(1225,3383639),(1226,1387137825644060713),(1227,3383607),(1228,2287643984011888607240),(1229,3416445),(1230,3121505),(1231,1261055728110739476),(1232,1720444884832100414),(1233,1153061708313116883),(1234,1153060609606951132),(1235,74960116002953724585811990),(1236,77380439947316950446899353),(1237,9335047913926496157736),(1238,12655038445049581330454),(1239,1116976829422428209),(1240,9408960997608574746814),(1242,1139547610023633044),(1243,1148557009039925468),(1244,138550613057660),(1245,1148536666665402521),(1246,3383679),(1247,3137917),(1248,84122774044758),(1249,1013428127551529110),(1250,968391031363379333),(1251,77380439947316950245572761),(1252,4686036006805302902864),(1253,1387137825643929625),(1254,1387154318519672857),(1255,65893467756002448489234574),(1256,1148557009912430812),(1257,886430358055547203042895839330),(1258,119302649348120),(1259,119307280056392),(1260,119303454654488),(1261,3416349),(1262,2892061),(1263,1013430326977274009),(1264,999917329071923353),(1265,27807249431208058754859020),(1266,1261048029516038161),(1267,262472306053458114634320543810),(1268,1148557009912299708),(1269,3579091739247999860806),(1270,4686022494356415168604),(1271,4686022496005682610256),(1272,10268082216),(1273,8302007694811517321352),(1274,3121461),(1275,1148536666665402518),(1276,8191322753158112985223),(1277,7708187255893969360900892949757981),(1278,1391646373409366057),(1279,3416405),(1280,9408979025201693368482),(1281,13490126872),(1282,10201137176),(1283,3514721),(1284,2892097),(1285,176478126587984),(1286,9335020892328396513442),(1287,2629941),(1289,208915598696540),(1290,990910129817165977),(1291,9335025395928628043977),(1292,1153061709319864508),(1293,999917878962102407),(1294,38388006841625159586455600),(1295,53171269989667405922270524239386083369),(1296,5192928284428645756661108670398617),(1297,1013431976379195590),(1298,2629943),(1299,1860020734655873062),(1302,1139534415213011077),(1303,391851654179504153),(1304,1116976830227316788),(1305,1153061709319430239),(1306,262470492037476332793191841836),(1307,108209707982415902366040087),(1308,4685909891719736254505),(1309,21476401200),(1310,3416373),(1311,11342651446),(1312,9445872508950931939516),(1313,2951807853050911178760),(1314,2793781),(1315,1148557009375469775),(1316,841831266642862133021270769670),(1317,119307279974472),(1318,9408924968811555397777),(1319,972895731106521223),(1320,25703202864),(1321,8302034753246343667857),(1323,3514709),(1324,1135023662652203101),(1325,19932258345),(1326,3383655),(1327,572010485097603134),(1328,9335052421375286984858),(1330,20771337599841348607198328976205774877),(1331,1148557008301629628),(1332,9445881507353825247385),(1333,9445881507354093682848),(1334,114859759347119225349832758),(1335,4685909891718528278550),(1337,2547774),(1339,169882936098908),(1340,4612235508163019046932),(1341,1711437685778554909),(1342,972894631594893460),(1343,176475173437460),(1344,572019281391706153),(1345,1531271707766267924),(1346,4686035995256873697318),(1347,1121512861085368344),(1348,1121479873723269144),(1349,136892821962776),(1350,1121512865716142134),(1351,1396185707164614694),(1352,69822679760934),(1353,3121473),(1354,69827377725502),(1355,1955571067137730707464),(1356,1139510223473844372),(1357,42207532655818064223419863250058199176),(1358,1589824000480419869),(1360,38388006850642805812437047),(1361,38387896287276902206029894),(1362,3449161),(1363,2892105),(1364,3579082725450735730696),(1365,3579091732649990471688),(1366,1153061709319880926),(1367,1819630179841818665),(1369,900803498021822473),(1370,4612068861781056102408),(1371,51509734935508186912649946079026003972),(1372,1139514621721690274),(1373,3449129),(1374,108208269694886635664851014),(1375,229256563998812),(1376,563017030140936284),(1377,563017030140919888),(1378,631416523462150734003139920014),(1379,328793012723458055),(1380,169328482099236),(1381,12618144956902162448454),(1382,1396149973036736550),(1383,4685909894469454905366),(1384,16912982191),(1385,3210116313280386637844),(1386,9408979020803177095330),(1387,1396185707164639270),(1388,12544222866021097578525),(1389,208915733127260),(1390,435607954930828455854969815182727333429254),(1391,563009333559525456),(1392,2891838),(1393,53332622934078),(1394,9187478466036428816584),(1395,1540282755446382662),(1396,563017030140674077),(1398,34088417640468),(1399,1585329197751697481),(1400,12544200349122673680409),(1402,116556621946973),(1403,1148555905367113890),(1404,68727664902206),(1405,68727664902192),(1406,1117003218775326857),(1407,1711436586065731629),(1408,2695465),(1409,24181209932205710035435528),(1410,34155733401264832295256072),(1411,14020088513050474045489),(1412,1143983578141630485),(1413,238045945298952),(1414,69822679785510),(1415,262466260059102798556430442500),(1417,4612077878327770497053),(1418,14021056788618216644628),(1419,277331515939624790701357154348),(1420,819738700769837077),(1421,756688305986535445),(1422,633902377437149884406499500192),(1423,99136086609449551411879961),(1424,262463237744544753136515039236),(1426,12101573072442572193860),(1427,74962256316236159713312901),(1428,767599902602380218662916603942),(1429,12101455965657785245721),(1430,68726725247024),(1431,208915598639187),(1432,1878069770600489028),(1433,4169459609949992255536),(1434,4169450602750603296816),(1436,2029380552633673220104),(1437,1585388572453380169),(1438,1080925488924532757),(1439,2695449),(1440,34155733401264832295149588),(1441,12987656384900898758750),(1442,7342659925882862485639),(1443,756683907134595081),(1444,3579082725447514095624),(1445,999912927468396679),(1446,2951807853050911162376),(1447,12544222866021097775177),(1448,1148541614467260563),(1449,1153061708447334619),(1450,767548819398283230912360677397),(1451,77379554490089513927573649),(1452,3210062261838185570326),(1454,140203706245310),(1455,1261038134985170951),(1456,2629913),(1457,26389956968468),(1458,140204511453359),(1459,1153061709319880894),(1460,1080925486777049109),(1461,1002816059322052934992117514246),(1462,1396146124611723286),(1463,309519165997544756919495245870),(1465,15237402456538739040278),(1466,26389956968456),(1467,69827377725495),(1468,1148555359906676919),(1469,1261037035473543173),(1470,34088551882790),(1471,1878069769794920477),(1472,32039855025575894636969988),(1473,554660008236449400930075508872),(1474,990909030103941253),(1475,990910679572709509),(1476,1013430876733325513),(1477,9371909852130196578344),(1478,113260906021007),(1479,34155733486834873408847880),(1480,1927609366165757972),(1481,176478126571600),(1482,4169401061505099178006),(1483,62870046267194771252543621),(1484,730469250679269274514310184966),(1485,72845455238512379174199438),(1486,34155733495852522185310281),(1487,311992929939422362203222278210),(1488,18858516521),(1489,21475172369),(1490,89469366052500624518725640),(1491,12101424440460393652249),(1492,972895731307413637),(1493,4686035992510107721753),(1494,4612235505416387600413),(1495,163279154610184),(1496,2693440830086247030804),(1497,10920801280799883444249),(1498,196819964026950),(1499,1860047125082587158),(1500,75263934062532691300622376),(1501,12544348967910376710169),(1502,12101573059248230899720),(1503,8892267488468502978696),(1504,1720444884832100446),(1505,77380144799410672119259281),(1506,38388006967750141026107440),(1507,14093884498192760496183),(1508,1013430327178879174),(1510,1117010917370028164),(1511,1333088032106160135),(1512,391858251719172103),(1513,1153061709118447806),(1514,1751958533391704108),(1516,136354543165644),(1517,4686035991410394767385),(1518,136901412061238),(1519,5192928284126414261216808191852756),(1520,38387490355314592152240172),(1521,2211045119104011747347490360803356),(1522,435607954930828455854969815182727333470214),(1523,14906410421715883917356),(1524,3394592769464282038292),(1525,14094924830807268507718),(1526,1711436586065502237),(1527,10920981420936486133777),(1528,633900564048420461912847351968),(1529,4612122919274463797284),(1530,8296488555651093434651375952773124),(1531,1148557009174143191),(1532,139654687866952),(1533,123622995624126564679229460),(1534,77380144799411771631329440),(1535,9445746394417134698656),(1536,77380144799408473029337248),(1537,3579051193653321211912),(1538,1153060609606951100),(1539,1080980467325198420),(1540,1080981571735781447),(1541,12544902944752088555602),(1542,7969952822025031950489),(1543,136900472864808),(1544,15905955972),(1545,9408852906269715513494),(1546,8191286718314249896081),(1547,1612349145577234470),(1548,572017632124321840),(1549,4685981949313773871112),(1550,9408852906269715611798),(1551,1657394489444892720),(1552,131951059410985),(1553,175934678573073),(1555,4685968444563615367206),(1556,4612068869479248314397),(1557,1153060607526371541),(1558,1720444885033402430),(1559,77380661380303427791585442),(1560,138004548583588),(1562,2576145826152753942299300759879742),(1563,1878047778421514260),(1564,1153061709319749822),(1565,14647012062339038109700),(1566,633902377990552206617786040473),(1567,1261030437598470149),(1568,130868544510761266101559304),(1569,124831036756731551350833174),(1570,130568674500334762670415920),(1571,21475762217),(1572,1010270297401675909507230244912),(1573,77380144799411771630887057),(1574,3023129),(1575,37480722203628425615786028),(1576,1010265462141191375150966825026),(1577,1396149973036507155),(1578,1531277205727518788),(1579,1585336894333083677),(1580,1585336894333083733),(1581,1148554259388358860),(1582,1013423728363749521),(1583,9408924968811622899865),(1584,1612342547366469673),(1585,65289669037080275546341511),(1586,14021056788617746849869),(1588,136354408882380),(1589,14942159953224739758086),(1590,64682143544361178213457968),(1591,1121518367436087446),(1592,1139534415213011092),(1593,963853888912793621),(1594,1261048030589820950),(1595,1585335794821406800),(1596,136355548569641),(1597,12987016794579311231025),(1599,208915598639163),(1600,136353871487108),(1601,1720550988039798831),(1602,74960337607122626161082516),(1603,1612398075388026921),(1604,1148557009375387855),(1605,1153061709319749815),(1606,1117002668414541833),(1607,4169401060404648001544),(1608,1261054627659587589),(1609,1612482187222589519),(1610,1153061709319692471),(1611,1135029716073300092),(1612,8032705751221024315005589015511069),(1613,168797668150216573936684183442075429158916),(1614,1139534964834541732),(1615,63473212927221098099327446318045315116),(1616,990910129817288852),(1617,12101424440460527869977),(1618,123709488177287),(1619,21475876923),(1620,207993875794555024665588318212),(1621,1261048030589820948),(1622,1333088032240345093),(1623,1711543788650594349),(1624,1265537886321950728),(1625,1139547059999383758),(1626,14094897809208564785231),(1627,968378385771675814),(1628,972895727079120967),(1629,118211795820692),(1630,1720444884026376251),(1631,76170591758970140204089492),(1632,462804790350056340991316879557594156417028),(1633,1148557009375166637),(1634,1121495824292298792),(1635,8892262985418631422092),(1636,8043748802220925706402),(1637,123314344747336099095494722),(1638,1819512527466668073),(1640,29319919527915765965029384),(1641,38085074311363111413989420),(1642,1445681871416770568),(1643,279249567927812104),(1644,1148548762098712766),(1645,74961592143371466979074180),(1646,7969961829224622252167),(1647,3547198),(1648,999917329072046230),(1649,1531276106215891012),(1650,34086538346504),(1651,13245091034087286947865),(1652,1445725307562344510),(1653,10920801284648174125081),(1654,120960709206217),(1655,138553499295951),(1656,1153060609002537147),(1657,633901773896662832674883518516),(1659,1059710829693804739066778370103),(1660,1148554259522642124),(1661,122408425186410819356295234),(1662,119688342092277903713206338),(1664,1121517267924459668),(1665,1004420927826411592),(1666,53332622934064),(1667,1148557009912430780),(1668,1771072099553237975048),(1669,1148557009912316094),(1670,9408979012556504359093),(1671,279803768797969800951595474952),(1672,8855446076609772716231),(1673,1585335794821480533),(1674,1585335794821480477),(1675,1153045213558153369),(1676,534855084482157969181793132569),(1677,3579091732646768836616),(1678,1585335794821341257),(1679,7859209291242790887558),(1680,1661881595122647120),(1681,68727060791341),(1682,3121200),(1683,972895731106570441),(1684,140204377366732),(1685,972894630655205523),(1686,279253416688295944),(1687,3579091739247865643028),(1688,131957436039359),(1689,9445881522748598763726),(1690,572025879736598576),(1691,1720444885033402462),(1692,1148557009375371469),(1693,140200551743650),(1694,6493974569610130817159),(1695,76774168810659821910302745),(1696,53174799185892145490108620017422770198),(1697,12544348966810663755801),(1698,534855084482230036121679896601),(1699,16107044936),(1700,170427993702447),(1701,13208868674655000313939),(1702,421967748591690496340042742049644080193540),(1703,77380144848943670346965168),(1705,77380144799408472895103136),(1706,7674638256168252850309),(1708,131405062922374),(1709,12545173129390964776980),(1710,12987016787982040137801),(1711,4169292961915741569041),(1712,1612350795582660649),(1713,9335178533710866424028),(1714,3959873558),(1715,9335065929974743072916),(1716,122609976647877),(1717,108207052182773767941316718),(1718,123709488251033),(1719,1715924790651093072),(1720,2576128490155799620174094440710188),(1722,8191327264458147291289),(1723,1153060609606516909),(1724,4686035998008270110749),(1726,1657386792527863825),(1727,7785431311701242953865),(1728,508966138031079441),(1729,65289927305007556807803014),(1730,7969961829224554872966),(1731,972895730435014803),(1732,1612350795582922825),(1733,1720444884227964990),(1734,202866405638224),(1735,4169459609949858037808),(1736,4612122919274464075798),(1737,1148540514217820232),(1738,34156213124698791014170662),(1739,37782510954693660796067878),(1740,824251100920053800),(1741,972895731307823254),(1742,990909029500231833),(1744,1540282755446284310),(1745,1819630179841876074),(1746,1008927827197329615),(1747,117111478493331),(1748,38387564128778437632663569),(1749,1013430876733251732),(1750,1139534415614607388),(1751,1139547610023633084),(1752,12101573059248230965265),(1753,38387564128785036380258326),(1754,436899197472710678),(1755,563003285842878486),(1756,563012082338472009),(1757,12617964804669589348377),(1758,169328482099220),(1759,990910679573217413),(1760,77380144848951916751347888),(1761,67103316034432799172124819),(1762,10330568524685056909337),(1764,9445881522747591794850),(1766,508960090381426729),(1767,169328750534676),(1768,1914099668205010992),(1769,77380144799410672321093833),(1770,8302034753247350751377),(1771,77077913344508114605703313),(1772,9335137992517187502225),(1773,140202162692249),(1774,72844237712862870622011528),(1775,1441321209106374676),(1776,9445881516150522241214),(1777,9408924968811622957209),(1778,7969930299079226622085),(1779,7674566190327676313649),(1780,1387155418031472669),(1781,4685968444013859700798),(1782,1153061708313141438),(1783,1153061708514320574),(1784,238047824592916),(1785,77380661434360919051903166),(1786,3579082725447514112020),(1787,6896712543703496560642099014705177),(1788,1265573624208392265),(1789,77379554463065167384281233),(1790,139104865665236),(1791,972895731106570390),(1792,9408960992110882447510),(1793,3210102802479491235860),(1794,1135024217307185224),(1795,1022435876964810900),(1796,13209017296739560808518),(1797,972894631594926228),(1798,9445872495206566863053),(1799,34088551858198),(1800,175926021529617),(1801,968389382498730167),(1802,138551150084251),(1803,1144051204818452534),(1804,67103352950441144154128518),(1805,1013428677710028948),(1807,999917878962176135),(1809,999917878962151559),(1810,1121518367436087431),(1811,14647043593583743614985),(1812,972895731106242695),(1813,119859250946183),(1814,9445881521099331322062),(1815,1616862088905768998),(1816,999887088273317903),(1817,1139528917520589001),(1818,1130525566757953671),(1819,981899631423717575),(1820,1013428127148482695),(1821,77380661308244735987212496),(1822,990910679572709523),(1823,2211045117290069552543043582042156),(1824,1148557009174143198),(1825,972894630990479507),(1826,9445872500154771898583),(1827,69827377856560),(1828,4612194984562465775636),(1829,1153061706366836926),(1830,5192923324204827137583255054090392),(1831,1333105624627838993),(1832,8302034753247350751385),(1833,508960090381426750),(1834,2695489),(1835,1396185707164614678),(1836,1589821251701121029),(1837,11437553330685045284889),(1838,9445881507353825247377),(1839,1135039063399170237),(1840,1153061709319774398),(1841,120411020517526),(1842,1080982120351064196),(1843,65289853509024612403519621),(1844,15237433991081509568537),(1845,138552828133500),(1846,119861063303365),(1847,1148518522240155798),(1848,1333127615799959588),(1849,8191322758109136871577),(1850,1139543211977179324),(1851,140204713058524),(1852,1148557008100057199),(1853,9335065929974743187652),(1854,1148557009039925461),(1855,1261055727171215367),(1856,98966248267911),(1857,423386198627786759),(1858,172884213875453066930966378404622432133164),(1859,108209707982415902366040070),(1860,4686036005155297280092),(1861,1139534415078695060),(1862,4169459609948582821929),(1863,1153061708447310039),(1864,175929444253743),(1865,1013429776953188487),(1866,77380661434355418943291554),(1867,12544348973407935283220),(1868,77380587633858430155210914),(1869,67103426629303556386209934),(1870,8302034750497363517593),(1871,1017926228882399405),(1872,34714589253346086693421403770374403956765624819753),(1873,1540278906215669779),(1874,328789163828781076),(1875,4169401057655868694553),(1876,633902378027459205012183679138),(1877,563017030140936221),(1878,235846922043400),(1879,27808503967451400672321556),(1880,999917328870719671),(1882,1261030437329993745),(1883,1612349146315546697),(1884,436899746289098769),(1885,9445881516149313994914),(1886,77380144799411771899814089),(1887,117112150016197),(1889,10920981420936351916049),(1890,1540278906820042774),(1891,13503584177088541483054),(1892,1135030266232520913),(1893,1396163716931960851),(1894,89471283784231328468238340),(1895,1747425245675167748),(1896,1148557009912447198),(1897,136903896260761),(1898,7464233777429770583498205906436162),(1899,999917878961578119),(1900,1720444884026613847),(1901,2576128491667288936085707345477676),(1902,1387155418434150425),(1903,140204712927415),(1904,9445872493557030953108),(1905,1022438075987951764),(1906,193520556818509),(1907,119311306506264),(1908,1121515609998917656),(1909,9187559531922454118424),(1910,1787970838340345860),(1911,12876304794493026664514),(1912,1711436585461579821),(1913,1612342547567656967),(1914,382840056744132633),(1915,11437553313092724973609),(1916,3137598),(1917,136900472537128),(1918,13577312605487772540976),(1919,92368641335345),(1920,14093884489946423287870),(1921,936832844864520327),(1922,262470492037476332790507159556),(1923,1072088113765475416817134805017),(1924,9335137992516583030937),(1925,32039855016567046115205138),(1926,15238406781245405315094),(1927,1139543211977121945),(1928,999917878961954963),(1931,1153060608667254963),(1932,116551789518869),(1933,562997787881807901),(1934,762591013431397966705764483078),(1935,12685050031),(1936,119687567288493311217205314),(1937,626464763231352861892646871202),(1938,1315075283132653581),(1939,990909029500002452),(1940,9445746394417134674080),(1941,1720444885033427006),(1942,175929444253737),(1943,247727118241415188),(1944,169334790348853),(1945,247727118509875222),(1946,33248670142206433546395670),(1947,138550612819992),(1948,391843407708004377),(1949,1477228511902638148),(1950,3468379728163981434902),(1951,9445881502405955821775),(1952,47832447000583),(1953,7859051647112414560389),(1954,973052910991602402545413726274),(1955,123709488275609),(1956,6896781913686355331643212455911444),(1957,1121512867729408024),(1959,13577375657531823169584),(1960,11843381704157093765182),(1961,238710573137821704),(1962,563003285439946777),(1963,2693503884329522348057),(1964,1153061709118447799),(1965,238710573406298120),(1966,999917878962077849),(1967,10920801280799883427865),(1968,1860038328989589542),(1969,1153061708514320559),(1970,9445746396616157946009),(1971,1860034480363347990),(1972,16285010574855798129138720091228405785),(1973,13209409048328048140361),(1975,508965587604021296),(1976,99143871076901861686575108),(1977,1265571974269681686),(1978,26389956952072),(1979,990909030104375449),(1980,7637681711578803675270),(1981,15089828501747556081668),(1982,3394583741921914757145),(1983,208915598770235),(1984,1639378441399312428),(1985,1720444885033427038),(1986,175929444253741),(1987,391853303446970393),(1988,1585320400853246025),(1989,391858251249369095),(1990,2621631),(1991,77380661375799826956157078),(1992,1819524075560099884),(1993,1022615853111018767876459323414),(1994,1860056472676253758),(1995,1945624865596293182),(1996,71334740884036637108084869),(1997,196820836663334),(1998,1860056472676450342),(1999,15237433991082717667369),(2000,1711436584052203597),(2001,14647106643980540108804),(2002,12544200348022356475909),(2003,14647097636781151133702),(2004,1148557008301646014),(2005,1012738318503120915942388940804),(2006,381133864703174555897174829952797652434950),(2007,1148540514217558056),(2008,1720444884832075831),(2009,810731505945059460),(2010,8892267504412428337297),(2012,1585329197751574557),(2013,2150158273491089234898787252756484),(2014,1121528258879160374),(2015,1585320400316342301),(2016,8301940140817106763921),(2017,175930383654953),(2018,1333091880732368901),(2019,123622995615123215393153049),(2020,1387137825308483604),(2021,10920963408737201324040),(2022,83568588398613),(2023,1139534963693494445),(2024,7305658333200229924999),(2025,1711436584052170821),(2026,9408965491310919418006),(2027,4169378538556072632345),(2028,62871780490838325389951121),(2029,7261375016954910224157817308520452),(2030,58492522465415955934092620724577951773),(2031,9445872498499262005276),(2032,1819630178902294583),(2033,1612349144436236329),(2034,5760867886269345381003490242985988),(2035,1657386792527724585),(2036,1121518367436087494),(2037,1819512527802261548),(2038,2150116177182228783602249391816713),(2039,3022896),(2040,8191250689517230866567),(2041,762591013431397966705764540422),(2042,1008889885857849365),(2043,1143997876692230165),(2044,1950074583315062789),(2045,76171182027723709994508341),(2046,21475205161),(2047,136355549347913),(2048,981897982156013608),(2049,13577312605486631723077),(2050,1012731970867714610003559235590),(2051,8191336241416805433486),(2052,1139547610023682263),(2053,129756533653668),(2054,16710696988),(2055,1013430327178879126),(2056,14020912673431214268436),(2057,8264952076524132671509),(2058,1382790498151249048521751127997607798269591556),(2059,1010265461698437987236542169117),(2060,1720444884227940439),(2061,9408965508355497230498),(2062,138555176222816),(2063,77380661380303427321823394),(2064,88520954478620),(2065,88520953921552),(2066,792315781208162599688567537719),(2067,1747420847360221188),(2068,99143871076905710380458054),(2069,1143983581094977621),(2070,1121506268646277174),(2071,75264524615086170844102863),(2072,140202699489376),(2073,20605184100367327650158143197099343900),(2074,1657386790648414255),(2075,32039854985043498058162180),(2076,15237582624165011726398),(2077,15089733919008555704326),(2078,7637857366808617689224),(2079,1000371018179327176932072497258),(2080,68010268698602297154076817),(2081,1148518522240155671),(2083,68010121084113462272213138),(2084,1121514519011049567),(2086,136349710737540),(2087,1117016417277452433),(2088,53174799185892145231804649095668350982),(2089,8376907545156637694326583937089540),(2090,1860047125082218503),(2091,66800826099900788803436679),(2092,15237506048676554334263),(2093,25388475337674377253666820),(2094,77078245453455433774923926),(2095,136347831214165),(2096,1062973771169046661),(2097,136345952165973),(2098,1012743163614261370051109208068),(2099,119997989039210653320552518),(2100,1153061709319626942),(2101,3023169),(2102,423386196480303111),(2103,14647012062339977592836),(2104,508960090045931542),(2105,37782510914158511343714324),(2106,4169459609948582821936),(2107,122106193731482969719513124),(2108,1116976278860898357),(2109,1144014372185038888),(2110,1135043459767762994),(2112,9408979025201693687970),(2113,792320012706857735963286274114),(2114,9408852905719624179910),(2115,4685909891720541544477),(2116,72543851216106001500020776),(2117,122105418738546643587923990),(2118,4612172453919945277469),(2119,2535563671855448907461402672087084),(2120,4686036002953455116317),(2121,1585329197751697425),(2122,97021905482852875104755736),(2123,7261382442178179844518984678850604),(2124,9150670551779823460556),(2125,9445818464105330507949),(2126,15680241429890661425200),(2127,508946892818948116),(2128,4686035998007800537143),(2129,508946891745165329),(2130,9150233641033585074196),(2131,824256600089084054),(2132,140204377104438),(2133,76473708756679523212951740),(2134,27808503967456348474646548),(2135,65289853495502267374305415),(2136,6896712543703496560642099014475796),(2137,67103352950414751847989380),(2139,1139528367697477686),(2140,572019281593294921),(2141,262470492295739760873408970758),(2142,13577312605487772336145),(2143,37783470270965980770877486),(2144,572025879736598569),(2145,1540300897656692809),(2146,1481746407194722384),(2147,837764099563724943),(2148,837766848812695697),(2149,762603103169222970812420751366),(2151,1153061709319733421),(2152,851279296895164548),(2153,3210062260737264525334),(2154,968391031363133587),(2155,8302016732800453058632),(2156,208915598663771),(2157,12987079838376689000521),(2158,69825297047590),(2159,9445881522749135487159),(2160,6896281736338326593711902633959430),(2161,9408979012007419895970),(2162,855784546461073561),(2163,1121528809641279528),(2164,8052963448264860111174443603304473),(2165,1612349144637562887),(2166,1531274456545263635),(2167,67102135271651103980306574),(2168,4612194984565418565661),(2169,9408979025202901401774),(2170,1153061707440439407),(2172,114912388505734),(2173,1646755),(2174,75263823593770421912248452),(2175,8032705751221024314995693410861085),(2176,990910129816895621),(2177,314468810091802611547632033836),(2178,9187478468785342161058),(2179,9408979020803647176866),(2180,8302034751047588905101),(2181,572025878663118877),(2182,8117526774611486359576),(2183,175930383720496),(2184,9335174021314206458072),(2185,765085332285319247030309634092),(2186,68010121075104611535298600),(2187,9335178530960543686844),(2188,824251100919676968),(2189,1139528367697231896),(2190,1139528367697362984),(2191,76171182036763894597722162),(2192,7859245309593845407878),(2193,8302030245798761267240),(2194,1261037034668236808),(2195,983009019209995691254937231378),(2196,9408979012007554154658),(2197,14020966716627682312237),(2198,1117016417478811854),(2199,123622995615119366364012552),(2200,631424986754706922282082033826),(2201,9408852906269715611783),(2202,69827176546359),(2203,68010194893611054184792209),(2204,633901168511330271976415224013),(2205,139102583947292),(2208,959370086870974611),(2210,1121517267924459716),(2211,154489773064237),(2212,7707625168553521634406229856501809),(2213,136903559872598),(2215,4612194978516494000157),(2217,38387564173825980926386238),(2218,1030000268750879038627995918358),(2220,3547327),(2221,9187455922191244787752),(2222,1148557009911275583),(2223,77078356174462170498187452),(2224,1139542661952872654),(2225,8855450585157538005193),(2226,11364203208501730099225),(2227,122060287959187),(2229,69822679785492),(2230,968366288995155992),(2231,596749969941091719748711989381),(2233,557138912105542943020330319912),(2234,1153061708447359195),(2235,756673462579666984),(2236,9187469458837174001826),(2237,76473745650157774423367886),(2238,4685968444013859799123),(2239,77380661434343326463181007),(2241,77078319289972425771098260),(2243,1134999471584419880),(2244,9408771827179080302737),(2245,5192928280800945811979900732833832),(2247,118211393167513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611071 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ebc46390a11989 0x2f445b91770682 0x2bc45c804b118a 0x2f6177907a8097) (w 0x2e2c7c189bf14f5 0x2e7477d421f918e 0xba64cd867b0c82 0x22e417487cd1a29)) (q (w 0x2bc4309187181e 0x3ec83742e9918a 0x4cc16b8739021a 0x417414f83251b7a) (w 0x13741779183115e 0x87c69186210afa 0x95c191875510c2 0x452440b8751068e))) (q (q (w 0x22f4174854b0a8e 0x3bfc45c81bd1162 0x461c607876b069a 0x231403580af0096) (w 0x1ae08180848097 0x178c0ef871d1e41 0x1b74455867f021a 0x1ac420804b1336)) (q (w 0xba42a586e1116e 0x22e445e88b11a46 0x2bc8c38c0f10c2 0x31ec33f404b918a) (w 0x1c04384899b0fae 0x462035cb6302de 0x22c42c48fb90002 0x607a8101117a)))) (q (q (q (w 0x19fc2f1862520a5 0x1f2c3b9899b069a 0x3d400087d70f9a 0x223c6db806b0202) (w 0xd044f888410c4e 0x461c4308c0f0096 0x231445e80af1172 0x12e19f85cc8003)) (q (w 0x24e2035c1031bbd 0x7c36a408588b6 0x5d40d38139026a 0x1c2438c8fe102de) (w 0x205c58a41df8ee6 0xc0c669421f8f5a 0x77c1a6834704f6 0x1c640d187731a46))) (q (q (w 0x87c38c81a683bf 0x4941a042e98a42 0xb361668340824b 0xd02094c2b50251) (w 0x47c1a0411b8236 0x4860908340823f 0xd02163c2c70681 0xb241a04127824e)) (q (w 0xbc617883408593 0xd020f3c1e70681 0xaa41a042e785ce 0xc6e15a831a8553) (w 0xd0218bc3170681 0x7b41a041e983d2 0x7c60f8834083db 0xbe217fc2b505fd))))) (q (q (q (q (w 0xad417d42f9856a 0x7ce15a81f285f7 0xd0218ec2b50639 0xb2c1a042c5858a) (w 0xc6618c83408597 0xd02077c2b501dd 0xc441a0438f981a 0x10ee55c83408623)) (q (w 0xd02312c8e50681 0x32141a0462795aa 0x1bb66ce83408c53 0xd023a0c9c50681) (w 0x347c1a04757942a 0x4b615a812c8f3f 0x404a3ecc2b51e3d 0xaac1a04869856a))) (q (q (w 0x21f66e483408557 0xc22447ca010681 0x3641a04309856a 0x239615a8e4c81b3) (w 0xd0248dd0610681 0xad47d9424f849e 0x260e15a90d09273 0xd024d9cd2b0681)) (q (w 0xad483e49bf9a1a 0x280615a90ae938b 0xd02450c8a10681 0xad41254a119d3e) (w 0x285654c83408497 0xd0215ac2b51d01 0x277c1a04a299f9e 0x26e64dc834093bf)))) (q (q (q (w 0xd02515cf370681 0x45041a047678ece 0x295622e80dc8683 0x2152531c07d2249) (w 0x215614f82d71dee 0x2152538c5c31245 0x76c0ec8acd065e 0x1d344cb872f19d6)) (q (w 0x1dcc84148558e8e 0x2a66177894a94eb 0x1ac454fc4c71105 0x2a7c7d44ab19f52) (w 0x25cc74586b11bfa 0x399c48b4a9f8b86 0x7f447a4ab98116 0x20e41448cd71eb2))) (q (q (w 0xf040348ab912da 0x1a8c35384230646 0x390c823864f048e 0x230c67c81d3039e) (w 0xdc42698a7d0b8e 0x20e2351c25f0b86 0x7b448d806904ce 0x75c45582171d86)) (q (w 0x1dac3b685af1576 0x226c1438c470bc2 0x171c46186a30b22 0x140c329904712da) (w 0x36ac53e8e430b86 0x280c0e781d306e2 0x97e12f84d3153e 0x311a133cc471185)))))) (q (q (q (q (q (w 0x112c8b146a3900e 0x12fc23a85d68897 0x1274451900a900f 0x245c0f88127008a) (w 0x15347ce4a039366 0x3ac70f90b2953f 0x158c23a8a2d100a 0x24b2566c4bf130e)) (q (w 0x15dc7ae4ad59956 0x33c718834a95d7 0xdb628b836c95e7 0x2c464a58cbb1259) (w 0x205c53d857712e9 0x252c14f89cb0ea2 0xf0402b8d9a962b 0x47c3a08917072a))) (q (q (w 0x38cc1fa8973162a 0x125c4a5892d0982 0x2c4424bc94b18d2 0x35bc53d4b1190ee) (w 0x1c246a04b158a36 0x2c8e57787d70ee6 0x35f43744b37827a 0x3cec3228c6107d6)) (q (w 0x25848128ec5070e 0x264c4b6843d122a 0x255c4068db514ba 0x2a943eb87730f96) (w 0x16243e887f70f9e 0x24544b68b37087a 0x2d6e4ab850312c2 0x194c09189830b5d)))) (q (q (q (w 0x392a4c1c4990942 0x433c2fc88030612 0x299c73e83d30b2e 0x48c5c34a678d62) (w 0x264c38190e896e3 0x327a5c3c7690eda 0x26f43eb8c571dca 0x3ff437f8709076e)) (q (w 0x3d42f343b79f86 0x311c73b896c8bcf 0x34544b985830a06 0x1c241db87d712ea) (w 0x24544b08b87224e 0x190475543b78bce 0x28f44cd9010970f 0x12ae255894a9797))) (q (q (w 0x44cc5ebcd590969 0x12ac23a82f3097e 0x88c141883919a6 0x2f4c35586b712da) (w 0xd1c1a682570646 0x197c0818bcb0ed6 0x148c28186650bb2 0x25d42b5908d127a)) (q (w 0x19fc28d89570cc2 0x190c4e58751102e 0x6486a89c285e7 0x12ae67685330a5a) (w 0x29f41e08ed71ef1 0x33242b0847506e2 0x131c0e782470896 0x12ac67685330a5a))))) (q (q (q (q (w 0x14dc66444ab8b7e 0xa144b5452d8a5e 0x2f2e2de893c8bb3 0x2974169864718c1) (w 0x145c2838b1697a7 0x198433d8679121a 0xafe02982be8a0f 0x9746ff900f1cd9)) (q (w 0x2c72486c475097e 0x27fc6ad4b1d8ac6 0x7647e54c0d947a 0xf642a088a8984b) (w 0x190c89a4c3387a2 0x3dc2633c32b1c1e 0x1b541c58bcf1602 0x1e62580c0810ef6))) (q (q (w 0x3dc5808aaf20ee 0x1e660408f53020e 0x1dac4de899b0a0d 0xfbc2f445078ed2) (w 0x1e72580c67b0cf2 0x204440a8aa5140e 0x329c39f87e91602 0x7642838fc3155e)) (q (w 0x141e33080810f32 0x21ba3ccc2871e9d 0x1cac51e82f50c9a 0x24cc47581fd042a) (w 0x8723cec9b505de 0x6144a4868b0646 0x16f44cd89970ffa 0x253c39587290e66)))) (q (q (q (w 0x240c0fe8a1d042a 0x24cc0c2c8b900d2 0x1cac4cd82f50faa 0xbbc47581fd042a) (w 0x138c142879d129a 0x1e4c41a88b900d2 0xcc01a80370132 0x253a01bc00b1286)) (q (w 0x1a2c56b83231cc2 0xa7c6f48747132e 0xbd410ec1fd0d76 0xbbc49988eb10de) (w 0x1e4e2e288b9136a 0xa7c16b813313e5 0x1fa60eb87d48f3b 0x1934564893306fa))) (q (q (w 0x1e743aa8a3d1336 0x171445c81fd09c6 0x23ac4378793129a 0x251a3c9c2ef05ea) (w 0x16f48ba856b138e 0x14846198a85129e 0xa7c10e894d0cb6 0x5fc17788eb03fa)) (q (w 0x27ce499886f09c6 0x22e43c981230ece 0x15f401b80090b8a 0x190c7178f9a806f) (w 0x24143ef8f9a8ecf 0xcac56b86050eb2 0x24cc10e886e8f27 0x1e4c4a784250a6a))))))) (q (q (q (q (q (q (w 0x22e40fe85bd1292 0x27cc3aa879c943b 0x24cc0fe84e316fe 0xa1c499818510de) (w 0x28744a685bd1292 0xbbc47588b905ea 0x4484052818a830b 0x271c4a381d508a6)) (q (w 0x27040df856b14d2 0x16f48ba85c3030a 0x138c01b8895129e 0x7f417a829f1522) (w 0xde45c82ef11d6 0x2960fe832b1209 0x181405282ef11d5 0x25344a789490cc2))) (q (q (w 0xdc35d86b50d7e 0x252c2e2894b1172 0x6162e2894a806f 0x252a3cecbd5204d) (w 0xcac61a49478b7a 0x27ce538894a9383 0x287676885450e15 0xaf256bc7431f35)) (q (w 0x2e940ec8023156e 0x1d7439987510422 0x365477e838b0ffa 0x250c481894513e6) (w 0x23ac14f81fd006e 0x22e44a482871532 0x1da479649f3830a 0x174619185d09603)))) (q (q (q (w 0x25244f9860316ce 0x2a6447581851172 0x16f44a5894f0d5a 0x1e4c8a549f39296) (w 0x2a6447581fd13e6 0x27ce0c288b91296 0x250c2e18c6d1245 0x252c4f9894d006e)) (q (w 0x22e44a38949050e 0x3ff46b84037830a 0xbd20c2c3471f86 0x180201bc94b006e) (w 0x94402246018d0e 0xbea128c1ef0b5e 0x359c3604227844e 0x7f458649478d8a))) (q (q (w 0x171c2e182fa93e7 0xf4468b853e9533 0xb8c0fa8a9e8a7f 0x311c19181510ed2) (w 0x1fbc4ab854d1832 0x25d430282870a7e 0x251c4a588c312da 0x3c9c2df84770cae)) (q (w 0xd6c3298251044e 0x108c1c984212242 0x171c1b883c10b86 0x193c23a8da71afe) (w 0x14fe54c90fb09b6 0x7c448d86010599 0xd6c79382510a7e 0x195c1e883932242))))) (q (q (q (q (w 0x136c2df83c10ca6 0xdc46d390fb1afe 0x25b452d8e7086b7 0x16bc0eb88f51186) (w 0x194c17386ed07fe 0xf742df85c30b8e 0x369c1b8835b08ee 0x253456589588a7f)) (q (w 0x1da43b589931156 0xcfc19185ad068e 0x16bc0eb82fb05c6 0x140c29c853307fe) (w 0x170c234865708fe 0xe7c03180650702 0x136c1b883c108ea 0xf7429f90fb1afe))) (q (q (w 0x194c6d3847706b6 0x18c19d43ff8b8e 0x39244b94601873e 0xbea3f7c8c312da) (w 0xffc12585fd0c02 0xf741cf80650a7e 0x171c1e085c306b6 0x194c32b84db06e2)) (q (w 0x43ec6bf847508ee 0x146c35140659b4e 0x255c43b896d0497 0x170c2df88c312e6) (w 0x411c7648f2701e6 0x43ec6d3847700ca 0x35843fc435b8b8e 0xaf40ec81db0c8e)))) (q (q (q (w 0x9e481a43ff8586 0x14fe28d86dc84f3 0x45841fb8983222d 0x180623b864f07ba) (w 0x19a4c1c9830d1d 0x84447a81f502aa 0xc8c4cb8abb0d16 0x2e8c35587690eda)) (q (w 0xd744b68289128e 0x348431841558c9e 0x25d2345c6050a9a 0x554128868b044e) (w 0x255c4b688390512 0x75c23a80371186 0x123c28186530b5e 0x1a2a0aac64f1306))) (q (q (w 0x255c4b688390512 0x16b4113c0371186 0x260c2818155155a 0x194c327847f0b5e) (w 0x439447a415588ea 0x3c040fa81fd0646 0x26f432b8605153e 0x25d461186aa84a3)) (q (w 0x1ff43f8877304a2 0x25b441c82890c66 0x178401b88c312ae 0x107c227841b02aa) (w 0x16fc1dc8601083a 0x136c1b8835b0b86 0x10b46bf84750c9e 0x11dc87d8065208e)))))) (q (q (q (q (q (w 0x25d20aac5c71b4e 0x140c51482272036 0x113c20d842d1d92 0x170c1ee844d083a) (w 0x171c0aa86ed07ea 0x11dc23a8065208e 0xdc487d864f0ca6 0x318c12340659b4e)) (q (w 0xdc40e985331d26 0x369c00d808f1eee 0x55626d806506e6 0x3b22128c44f18c5) (w 0x12ec1e0916109f2 0x136c0ab83950722 0x5fc0d9435b811e 0x17c12384f909f6))) (q (q (w 0x6c53e841900c6 0xfd426d83731b4e 0x25ca1c8c0651eee 0x25b44ab91610496) (w 0x2b121cac8c310ee 0x19c5bc82090456 0x89c4ba866b209a 0x106c677841d083e)) (q (w 0x170c1ca83d9089e 0x3cc1c7842d0722 0xd6c047850314fa 0xdcc6d3801b02aa) (w 0xdc40328f7709b6 0xe4c1ca40678b8e 0x171c03383c10b86 0x369c00d808f02aa)))) (q (q (q (w 0x3cc1b98371071e 0x1947bb84db14fa 0x11dc1ee40658b7e 0x4f4797406788f2) (w 0x19cc0648230811f 0x89e30a85790856 0x21da031c0631689 0x313c319435b8a36)) (q (w 0x311c11180a286e7 0x40c0ba87070ee2 0x19442c887700d2 0x2dd21c7c5bf12da) (w 0xb9414588f5027a 0x16fc4b688c30146 0x28e034806510b2 0x3ad4068819d2125))) (q (q (w 0x1dc438186ef140e 0x110c143876d0ede 0x3ee408c43918446 0x281c61f81751cfe) (w 0x311c3b687710e06 0x25c045891701be 0x11fc05183911072 0x21dc0348961122a)) (q (w 0x16fc4b6806510b2 0x3ac25c4097871e 0x252c65d84c108ea 0x2c4447a40a3812e) (w 0x28c00d8cdd1dae 0x33b423a84c10066 0xe8404b894b1976 0x25e03288590b7e))))) (q (q (q (q (w 0x4f40fe8cb102d9 0x1dac85f8abe8147 0x8540fc8ba31136 0x44b44b98407175e) (w 0xa2448a85030a6a 0x19442c806912da 0x3ae04b89570b7e 0x1fdc60f833f12e9)) (q (w 0x16bc70885e10ede 0x194c17182c90646 0x23d415480eb1712 0x16441c82890146) (w 0x24400d808b00ae 0xdc407980330252 0x1a4032885912da 0x255c255894b0b7e))) (q (q (w 0xc8c69a4033812e 0x15e02b805905c6 0xb343f981030db9 0x16bc2f08e5f183e) (w 0x3cac76c8e848117 0x26f447a8ef10cee 0x1cac39480571336 0x75c01a8ec30036)) (q (w 0x181441c82890116 0x171c1de88c31572 0x195c32984070cc2 0x91c4b989750a06) (w 0x359c12f8dab14fa 0x25b41b880331c36 0x25840328859122a 0x74c22584d310ee)))) (q (q (q (w 0x255c255894b0b7e 0x3ab45c84033812e 0x19442c810300d2 0x39ec4b984990a06) (w 0xcc4d9887708f2 0x25c4ab84d306e2 0xd607a81188067 0x32ec3a0811f0035)) (q (w 0xe4c50140578b7e 0x112c1e08535225a 0xcc1b885bf03a6 0x43c44b9408b89a6) (w 0x125c50d409190ee 0x15c66e887711ea 0x3e544ba40978982 0x28e19183370ed2))) (q (q (w 0x3ae2a686051d11 0x123408cc251122d 0x324215416d88f2 0x3d45fd40c98a8a) (w 0xf3c381825fa24e 0x10cc3b685471e42 0x172c1a685e31a0a 0x25cc43b828721e2)) (q (w 0x230c2818961122a 0x255c03288590b8e 0x252c2df896d0116 0x7121c7c2c91976) (w 0x19ac4df8fd502da 0x15344ba8d3b02b6 0xa1c6828cb312ae 0x32ec4a5838f05fa)))))))) (q (q (q (q (q (q (q (w 0x7c40f685a70592 0x16fc4b6837121f6 0x255c281803300ca 0x56e2e388c30116) (w 0xd0409384930231 0x2443438cb3059a 0x25b42f08d811072 0x151468240918a06)) (q (w 0x255c2818cef1c5a 0x25cc36380eb12ea 0x230c14389570a06 0x186c4ba411992da) (w 0xefc68280c90a9a 0x18a453e843b0776 0x194c4b682870a06 0x30c42d781191966))) (q (q (w 0x255c46182a90122 0x171c0ad83710066 0x43ec03285bf0116 0x245c12888388193) (w 0x49c08f849312fe 0x46465980c901e6 0xdc415480911862 0x171c46185030066)) (q (w 0x255c032885902b6 0xbf42df896d0116 0x25a048c5c700ca 0x2444a58cbb08ea) (w 0x21641d0808b12ae 0x2e844b6408b80ca 0x3dec89389648123 0x25e7dc8c3f026e)))) (q (q (q (w 0x3ee404b803502dd 0x25b201acc3f1cfe 0xd204bc5bf113a 0x245423f80970122) (w 0x252c4b0806510b2 0x16fc4b6808b19da 0xd62e388771186 0xa1c1a680a300c5)) (q (w 0x230c0338a1105fa 0x171c1c0879f0726 0x36ac1e086570ca6 0x134c0e9844b1712) (w 0x43ec045803512ae 0x1942df896d06e2 0xad41cf40358066 0x37444ba408b87a2))) (q (q (w 0x1fbc1338a670ede 0xfc2d785e1050e 0x19c1c984210036 0x194c23c80f30116) (w 0x25b40328b891b56 0x230c1e084ab006a 0x74c22584d30b8e 0xdc401985bf12ae)) (q (w 0xfe0fc90ca8067 0x205c2dc875103fe 0x198436e867b0fb6 0x40c351408b8c0a) (w 0x140c29a887712e6 0x255c2e388c30066 0x19442c85bf12da 0x40c1254033806a))))) (q (q (q (q (w 0x25b42e389731186 0xd403288590b7e 0x25ca019c8770066 0x2ed4254409186b6) (w 0x181c1c6899314ba 0x27740d140978a96 0x9c16140a38b06 0x3264ed8a3d033e)) (q (w 0x19408cc5c705fd 0x3e34685415b806a 0x41ec1a3416d9186 0x111a0b6c16d03a7) (w 0x1f5c32187511396 0x92e302858313da 0x8ac098831b088d 0x342c8798faf0442))) (q (q (w 0x3eba098c33f1186 0x230c68581311a72 0x3752098c33f223a 0x3782128c82b085a) (w 0x19c24d435b8d6e 0xe4625083f3071f 0xf121c9c43f0b0d 0x10425a43958ade)) (q (w 0x349c5278395048e 0x11d443f85c9142e 0x175a020c8c30986 0x11d42b785751356) (w 0x303a1cac8c30986 0x22bc45d88611646 0x45b40b285030a6a 0xe5425b91050266)))) (q (q (q (w 0x21fc45e8041116a 0x230c26184751162 0xe568bf917a8083 0x2fc21cfc43d1bd5) (w 0x1ad44c389b10356 0x22ec25588c70ac6 0x6ae4618041015e 0x23145bb84b3115d)) (q (w 0x21fc88285030356 0x10446180af1176 0x15842ad91728357 0x22ec26184750356) (w 0x1064618041015e 0x1d44889881715fd 0xbd442040af8cc2 0x66c32382d5027a))) (q (q (w 0x1d743ee85c3116a 0x192c7d88825103e 0x10445c88af20f6 0x230c30286610d26) (w 0xb5622388c28357 0x31743168de71b31 0x2dbc0e080c508a6 0x1a6c80c882b0646)) (q (w 0x1fdc1118c830e8a 0x202c4098773137a 0x448c33d8407102e 0x10445c88b10a06) (w 0x18aa1dcc6050cc2 0x1dcc3fb822304a2 0x2dbc33c88171026 0x1a6c80c8553065a)))))) (q (q (q (q (q (w 0x22e44588bc10e8a 0x181433084d50082 0xeee0d583b91186 0xf2c07983910b31) (w 0x191c41582bd0382 0x170c45a819b1062 0x207c41087dd0fee 0xb5405783b90776)) (q (w 0x22c445e86050356 0x230c26a80411172 0xeb459f89e48357 0x126424d836101e6) (w 0x20ac5a38067070e 0x10b422c88b51082 0x165c75e81bf0382 0x10445c902f0b36))) (q (q (w 0xb5646186bf09aa 0x68c22384f3115d 0x22c445e89db0dba 0x1c044f290e68723) (w 0xe46461857d0722 0x40c2238b77115d 0x704420882b0722 0x1144430859f037e)) (q (w 0xb542819123080e 0x13540d588c10d7e 0x39541d941ab9186 0x22d4111838700fa) (w 0x10b422588411056 0x23045a981bf0382 0x22e416a859b0b2e 0x231c26a86b50082)))) (q (q (q (w 0x36c21c8c8c30356 0x2a942e188b5070e 0x22e446182230eda 0x303c1dcc82b0082) (w 0x230c0df81c11082 0xbd451e80e08777 0x210445782330ed6 0xee419f8d3b069a)) (q (w 0x230472584531dfe 0x448c1dd918b0b3e 0x6ac46386b50722 0x1354458887f117a) (w 0x3b4446340e19186 0x400445a8da9083a 0x112c77f88411056 0x23040df81c11c1a))) (q (q (w 0x444416a859b0b2e 0x38406586bb0a6a 0x230c26a80411172 0x6ae225859681c3) (w 0x40143fb85e10f29 0x3f43b78d071b6a 0xbe40b68319027a 0x22f40988d3b115e)) (q (w 0x180c68583231162 0x9c44d586151182 0x476886ad10fe 0x10445c81691186) (w 0x196207ec0e11176 0x3c407788491c0e 0x10a433581b31696 0x1ab443f82711356))))) (q (q (q (q (w 0xce44f882ef1da2 0x38445d80011a16 0x3bfc85e42d59186 0x1fdc16a81bd1056) (w 0x227c1a381330ede 0x210417789f1115e 0x180c685832301fa 0x9c44d586151182)) (q (w 0x476886ad10fe 0x3f646180e11176 0x22d459b8c8b115d 0x3f426e84d91082) (w 0x140c4d586151182 0x22f43568ed104e2 0x10445c88b110fe 0x230c07088bb0002))) (q (q (w 0x10cc3af8da281fb 0xb563b487cb0b0e 0x1d7c0818a7f1b45 0x190c320897b088e) (w 0xb544c989bd1782 0x230412585190a12 0x22f440788af0b7a 0x230c02088b91162)) (q (w 0xb5617788408497 0x1044618b8b0496 0x3f446380e11176 0x20943b9816c8497) (w 0x2e2c46380011b16 0x41ec07088bb0082 0x303c46180fd0496 0x230a070c8611186)))) (q (q (q (w 0x14e47d740fd8b86 0x4c4463416d81c2 0x22d407085450ec2 0x4c602088b901fa) (w 0x1d444da8f3105e9 0x41ec85c8f971176 0x3f445a8387118e 0x22bc46180411172)) (q (w 0x17e47d7424b8262 0x230c125816d13a2 0x2e5445d416d81c2 0x5b4420813d2112) (w 0x3f445a8131115e 0x151402088b90c42 0x4c64618c0f01c2 0x22d20b6c5bd1185))) (q (q (w 0x1ecc3ee85c31ed6 0x23047c18605103e 0x151402088b902da 0x230c09888c501c2) (w 0x22ec070856b118e 0x10646181310002 0x20744cd854315b5 0x38602088b71f06)) (q (w 0x22ec21e82831665 0x154264915b0e4a 0x29747ce8beb13a6 0x18fc3a288c3117a) (w 0xcac19683231782 0x181434f907b02ca 0x18b2098c8b90d26 0x92e14182bb047a))))))) (q (q (q (q (q (q (w 0x4c43a38de910c1 0x1a7c321907b088e 0x230c30286931782 0xce602088b7057e) (w 0x1c9445d843d04a9 0x274c02a84c922b6 0x18fc3348f9b0b66 0xb3c45c8605117a)) (q (w 0xee6323898c8723 0xafc45c89d305aa 0xeee2238041116e 0x456c45d843d13dd) (w 0xeec45c88c30992 0x1d4446186050722 0x1fdc40f87dd104a 0x22dc15f83391042))) (q (q (w 0x44621c8c0e10082 0xeee02088b7057e 0x309c2d980550e49 0x230c1dc844680ab) (w 0xb3c02a88250ea2 0x181419c881f0fba 0xb5402088b7117a 0xbbc46140559186)) (q (w 0x210476e84468773 0x230c02088b70772 0xee474880548773 0x1dcc1dd83910646) (w 0x38419c88250ea2 0xb0c08582d480ab 0xa0c316823d088e 0x1d44461860500aa)))) (q (q (q (w 0xce441087f7104a 0x1560708041116e 0x1dcc02a869303a5 0x303c0708339104a) (w 0x3863278d6c80ab 0x230202ac0551185 0x17e4800416d82da 0x44744e885730ada)) (q (w 0x21fc46180012102 0x74e02a88c70082 0x10443f90e32239 0x38b489c9000847b) (w 0x132474785971e7e 0x230c16ac5630b7a 0xe4435a88c28723 0x74c45d8055118e))) (q (q (w 0xee608589e48723 0x10445b8bb91185 0x21046a188608777 0x12a43d889ff0776) (w 0x230c2e188b5070e 0x23141c888b908d6 0x231c0e988bb047a 0x15602088b700aa)) (q (w 0x18aa0e9c32d0c19 0x42c5aa423d8862 0x1cfc66589c08723 0x10445b88b1117a) (w 0xef41419074877b 0x1a4c457907b0c0a 0xefe141862e877b 0x281c1df8f891469))))) (q (q (q (q (w 0x22c445e862b0ff6 0xefe02088b7087a 0xe2c16e8c0d088d 0xd8c577835f0f9a) (w 0x1cf439f85eb1996 0x18841d088b1117a 0x433a8041116e 0xa0c7f78efc86bf)) (q (w 0xefc177884106be 0x230c1afc3bd0c0a 0xe6a1dec5490a9e 0xace2648bc90566) (w 0xefe1918d6b20f5 0x18143498a5d1f2a 0x20ac0e09040878b 0x40041e287f11062))) (q (q (w 0x1514203840f0566 0xf1626486050742 0x13b42cc91372229 0x128c2a285550382) (w 0x8e439a87c11176 0x20c4318862b1056 0xf2e45d84c9117a 0x29741df8cdf0ff9)) (q (w 0x132430286930fe2 0x20c412883ca877f 0x230c26483c5077e 0x1542a283bd1176) (w 0x3be465e43bd8c0a 0x41d21e2c3270c0a 0xf2e302832d04f6 0x18c21eec2551f35)))) (q (q (q (w 0xefc13d883104a2 0x18142a288c30992 0xf141de83cb1176 0x19247a4425180aa) (w 0x38da1dec1111bd2 0x193c25a85972272 0x24a42098744877f 0x9440b643c5962e)) (q (w 0x5b407e88b482db 0x94600088c282db 0x231c12890811185 0x21fc02a854502da) (w 0x231c35a82d484a3 0x230c12888bb02da 0x1dcc40a8a6c82db 0x148410f8a5715a6))) (q (q (w 0x22f44308b1b1776 0x210402088b7057e 0x170c45a83870776 0x445d88b90d26) (w 0x1040b6911d1186 0x27243a28b6e84a3 0x1afc21688c10c46 0x138c0df859b0b32)) (q (w 0x13d46418bbb1082 0x202c4088773137a 0x2184290867b102e 0x231c2a885530cc2) (w 0x230c00088bb04a2 0x5b445c911d057e 0x22dc45880550a8a 0x40e440540018082)))))) (q (q (q (q (q (w 0xafc3308bed017a 0x1563498041116e 0x200423e822f200d 0x22e47698d6d02a6) (w 0x15643088b500aa 0x22e205ecf1b057d 0x2d4c1dd9001163a 0x15446386b5138e)) (q (w 0x15627185bd1182 0x3a3c1a18b1d2001 0x20c20b6c4c90d6a 0x4cc4158691189a) (w 0x38dc80084bb1bf6 0x5b44638605116a 0x13241a1859f1182 0xace1ec82b284a3))) (q (q (w 0x2f6c4058a5d1a95 0x1aec462866117da 0x231c30282b304a2 0x22dc43084c902da) (w 0x87a0b6c8c10082 0xafc5d5825183be 0x22f4460816d1172 0x10445b88611162)) (q (w 0x1544208b1b0b7a 0x42818041116e 0x159484488b880ab 0x29746b5416d8b7a) (w 0x2a54457880b0646 0x231c302833315b6 0x15041e8882d1c5a 0x140c02088b70cea)))) (q (q (q (w 0x5d216ac2b31182 0x2c6c03e8831189a 0x7040df882b1082 0xcce3028041116e) (w 0xccc46388831361 0x164445a82d5118a 0x22ba16ac8c10b1e 0x111c4208b1b1d5e)) (q (w 0x22e415f8f1b1772 0x140c02088b705aa 0x1542de8861116a 0x230c45a800102da) (w 0x11f40af84bc80ab 0x433a853c82bf 0x34ca0b6c04100aa 0x3a3c29d83d10aee))) (q (q (w 0x303c35680410c42 0x22e446280550002 0x10445b816d057e 0xf2c1af42d59186) (w 0xce430285490e8a 0x22d43e589bd1186 0xce67d38a488667 0xccc4de854f0261)) (q (w 0x140c4608aef0f96 0x5b415f88b50002 0xb544638041116e 0x230c2de80551176) (w 0x42481b400181fa 0x106241848507c2 0xf9202ad0a1057d 0x7346a540fd8816))))) (q (q (q (q (w 0x42b2098c6050c82 0xafc290846b020a 0x34cc6d2908082db 0x37a216ac6ad1d1e) (w 0x122432486410662 0x6aa198cb9114ae 0x131c2b186b107a6 0xcce29b8a408357)) (q (w 0x252a1afc56916ad 0x24821ddc92d1b42 0x3f3442643cb9f0e 0x17cc31e43d39e32) (w 0x181423d876087cb 0x33e413843f3827a 0x14d43588e7d0bf2 0x3cc8b5897487eb))) (q (q (w 0xfd220fc0531462 0x2bb2210cdfd114a 0xa7c53f4443853e 0x39dc28189e2889b) (w 0x25b45fa80ad046a 0x3f7479083cf146a 0xaf43a78a071f7e 0xca414f854b0a8e)) (q (w 0x11341a68443064a 0x2b64c9891512c2 0x2b41dd82d11ec1 0x110c1d084a31326) (w 0x28d428488d4815b 0x1f2c6ef8fbf11c2 0xc9422680ad0e8e 0x24541c384430652)))) (q (q (q (w 0x151c2c340ad92c2 0x1da43e588e11fba 0x6f41fc42d1887a 0x9d4145883907f3) (w 0x3cc056444392da 0x48c08e8917008e 0x37f443b80531462 0x128c20f842112ae)) (q (w 0x39dc3578df2815b 0x6f405f8a9a883f 0xa1c41c896d083e 0x26bc17580011746) (w 0xd1c1a6832304ea 0x43ba20fc4a31bfa 0x3c0c06a80b50af6 0x10b404381bd017e))) (q (q (w 0x15341c985871072 0x52c45284a312ea 0xabc5a1408792ae 0x3bf206ac66b0d5e) (w 0x15142218b790c06 0x3544b6843d0b0e 0x1fdc50380870cd6 0x245c1d0876f0ee2)) (q (w 0x48c05688f5023a 0x107c4ab84a31bfa 0x23d40a5811d122e 0x128c6fe8123015a) (w 0x128c7878dfc810f 0x41ac2dd40d5810e 0x10b451f800104ce 0x18142a281bf0b32))))))))) (q (q (q (q (q (q (q (q (w 0x25d406a896d0ec2 0x21c26b8535015a 0x21c1fa84a31bfa 0x21e2518dfd114a) (w 0x2dc473681d506b9 0x11e429a84a1114a 0x21c26b880508ee 0x1192056c4a31bfa)) (q (w 0xf541fe803d1bba 0x3c40cc849f07b2 0x128201ec22b0442 0x6dc48483fd02fa) (w 0x8848268093037a 0x26b41a940d58186 0xcac56785190f22 0x25b20a5cdb5101a))) (q (q (w 0x25d46948d39172a 0xf406a85450296 0x25846fe89150742 0x128c0a48133010e) (w 0x24c00e815111ea 0x6f40568957209a 0x3ed200ec0c310ee 0x32cc29c8b5b08aa)) (q (w 0x4cc2518dfd003a 0x6f4056815111ea 0x89c4ba401d90ee 0x4112839d1472) (w 0x31422a8b9b22de 0x22941d08cb316b6 0x2b44ab84a31bfa 0x19c24f403d837a)))) (q (q (q (w 0x35605880b307fa 0x210c337863b1349 0x3c0338a608297 0x331c0d681af08ba) (w 0x35520bec0d301ba 0x5f406a80c508aa 0x3d9c16840d58296 0x2c41fe849f08d2)) (q (w 0x41340998961122a 0x21dc4ab815111ea 0x29bc4ba414b92da 0x90c86481e70ce6) (w 0x128c6fe8f43114a 0x34c20d841d12ae 0x24c0de80c5172e 0x6b40d78a6081a7))) (q (q (w 0xde40078465172e 0x90a0bec1bd093e 0xa0c84e41ad8436 0x180c8128feb0ede) (w 0x92418d8673113e 0x3b8488b86c50876 0x22940d680dd07ee 0x37f41bc804512da)) (q (w 0x24541ef875f0946 0x203443b8db512c2 0x15143d741ad92ae 0x193c2348067035a) (w 0x10f40a580d302fa 0x7401e80d512da 0x24c056895710ee 0x37f445283a1037a))))) (q (q (q (q (w 0x53c8268133010e 0x760a888f50946 0x19ac4af87d90d19 0xcdc30d895e807b) (w 0x1b5455740879d2a 0x311c42b40ad96f6 0x54c00e894a81a7 0x3561e28698803b)) (q (w 0x52e3c8844920cd 0x59e0b38207214d 0x181452e89bd04c9 0x6b6172800082fb) (w 0x22620d7c6631121 0x2c8477941b780fe 0xa8415181db07fe 0x79e15e82c30c8e))) (q (q (w 0x158c16f89a3096d 0x34c2103c6b50992 0x132410382df084e 0x840268114840f) (w 0x1b2a010c3b50756 0x296210dc1350272 0x14c4a7422795ea 0x1d844ba42439282)) (q (w 0x3e2c08b42499296 0x19844cd898115b6 0x3fc089829f08d6 0x3fc3b5834681ff) (w 0x44ac1f840ff9542 0x205c3f284870cf2 0x1d4439d8a570ed6 0x142c28e874f147a)))) (q (q (q (w 0x3fc3688dbd078e 0x3fe23586611542 0xa1c0be8769221d 0x3d4a089c32b1292) (w 0x33aa132c10700ea 0x43fa133c081175e 0x5bc7df80771876 0xabe3838a0702ea)) (q (w 0x20f4c1e90001 0x140c84042d18b82 0x180c5998d8f0a8a 0x170c4918a1d087a) (w 0x25240008287112a 0x29d43fe42df8b7a 0xb9614385bb1666 0x42c21a9d17d1a5d))) (q (q (w 0x1dac3b689ff0e06 0x10e421983532106 0x10f453843539b1e 0x41438d8f0727) (w 0xed62de89490c0a 0x181414383931665 0x2e9c53843938002 0xb943fa83e9154a)) (q (w 0xed41c9857f0b76 0x213c0008903128a 0x16f44a48605006e 0xe4c16f894e8727) (w 0x16c484e870485bf 0x2045a08bb102ea 0x79c4914393850e 0x297451e85c31f92)))))) (q (q (q (q (q (w 0x251462387690ed6 0xdc427810b1206 0xed600085bd1292 0x307c1e2d06b188d) (w 0x25241438425129e 0x250c29a80010b7a 0xf1e1da893305be 0xc8c0fa893905c5)) (q (w 0x2aec491869b1766 0x18146df8b89137a 0x193c32f87690eda 0x1a2478b8c47129e) (w 0x14d41e385e113a2 0xed449989b509aa 0x213c2de8949050e 0x250c35d8001006e))) (q (q (w 0x253a16fc44705be 0x16f40fe8113084a 0xed616f88eb0002 0x24cc437821d10f9) (w 0x1ab444a83b50a6a 0x16f40fe8113129e 0x87616f88eb0002 0x2047ab915d1a1d)) (q (w 0x170c49183b5887a 0x253c1438037109e 0x23ac00081fd0226 0x252410e894305be) (w 0xa1c1da41138b7a 0x8ac18d915e843b 0x43cc8348d0b0442 0x1714089422b8d5a)))) (q (q (q (w 0xb7e08883308227 0x305218dc1131295 0x55c48b4331837a 0x16c57543b5829a) (w 0x6f475c8838878f 0x20fc5758415125a 0x27c4004801102d2 0x460ab83c70316)) (q (w 0xda1e3c8931371 0x316c25b40118022 0x13fa1ecc4751c16 0x421f8c563037e) (w 0x24f41f8895720c6 0x4601b815707b2 0x266c50387691d41 0x144c3aa875b132e))) (q (q (w 0x10b4570858887b3 0xa1441c80bf01b6 0x2e7c2c143f184ea 0x3fac0a243f59f12) (w 0x1e3432480e50dfa 0x2e7c2ac8b4f0f92 0x2e1c0104145908e 0x31945a7836301ca)) (q (w 0x51450f899b13fe 0x2a946578a4918fe 0x1f3c3b989ff1336 0xf641fa87d70f9a) (w 0x1a4c0238961108e 0xd9c08a40218a26 0x27fc27b8c5501c6 0x160c7558d2f0f9a))))) (q (q (q (q (w 0x38e23686630a26 0x38e071899b21b1 0x6e406d82951a75 0x22142168839017e) (w 0x38c01040e58b12 0xfc41a54021808e 0xa1403f80ce81c7 0x6e405d80bf1072)) (q (w 0x8421780e30646 0x1f5c3e687730de2 0x55c0b4883f01ca 0x6244f88513006e) (w 0x132c4ab8a4b030e 0xb9c47a84c5127a 0x442bb83c7006e 0xbc47ff4021806e))) (q (q (w 0x460088a4b0042 0x2010c863057d 0x56c49e40bb8b8a 0x38e7a5893c819f) (w 0x2a0c03f897d0f59 0x236046800081cb 0x2fb208ac1fd1605 0x5346c341458cc2)) (q (w 0x3cc0f3414d89a2 0x61e29f87cc82af 0x520c4c63f212d 0x1f12178c5390a62) (w 0x1cfa1e3c5750ade 0xd1c1a6832704fa 0xe7c4b643d99f86 0xac82d439f92ea)))) (q (q (q (w 0xd345b08c7487e3 0xfde23090d687eb 0x91a199c6bd0665 0x1a3a123c56d0ae6) (w 0x1adc71d43ff9862 0x6c2de89168837 0x1086094849c883f 0x112a212c15310bd)) (q (w 0x5c20f443988be 0x110e35a9174802f 0xafa225c5751c45 0x15941e3444d9776) (w 0x113e2708c5e878f 0xafa1afc1c106bd 0x2eac15f447b975a 0x123623e8dc2890f))) (q (q (w 0x2fc2247c6b71d51 0x1ac443e44978956 0x8b611691308943 0x234a25ac5d3162d) (w 0x2a8415f44b98a96 0x32608680c889b3 0xafa26dcc0b1461 0x198464144f39b2e)) (q (w 0x71e0ed81c689ef 0x422a11cc2391c7d 0xbdc00044f9853e 0xa4e149800085ef) (w 0x20f2c1e50001 0xbb400044fb8b8e 0xa5e14b800085db 0x2147c28f0001))))))) (q (q (q (q (q (q (w 0x264000409f813e 0x25604a80008133 0x2044c0890001 0x86400042eb85d6) (w 0x7ae0f580008433 0x822000c09d0001 0x834105409d841a 0x7ce10681f28413)) (q (w 0xbf2105c20d0531 0x83414d4299841a 0xbf610685ce8537 0xbfa053c20d014d) (w 0x83417c42ff841a 0x83610682fa85f3 0x2e0217dc57719c1 0x846dd8c7707c2))) (q (q (w 0x4243d687b90fae 0x11ac8398f0701f2 0x28da1f0c13d1b6e 0x25406e44ff9732) (w 0x295229dc0b10526 0x584128453d852e 0x150e42c896110ee 0x156616e90ed0da9)) (q (w 0x15be1948819225d 0x7c4f186490e29 0x150a00fc023004a 0x150e43b89150a42) (w 0x1ce22b9c4c90d39 0x24ca2bdcfc91dda 0x11d43c745918aca 0x20e46468bbc8b4f)))) (q (q (q (w 0x2fc10445ad925a 0x143c204814a8b63 0x29743c381a70766 0x1c144b989db1326) (w 0x5d419987010dfe 0x15f41ef80f30596 0x2041c3891512c2 0x102c0a542cb8c42)) (q (w 0x69c4bc83b30a1e 0x1c144ed89930f0e 0xe1c0ba87010dfe 0x4cc0fa833a8817) (w 0x1c2439981730426 0x1b643bf8f710f16 0x11c205810101ea 0x11a423c835d12e6))) (q (q (w 0xb2c44b849f1ac6 0x7cc15482fd0c42 0x11fc2be83df03ae 0xe1c48a88a512c2) (w 0x21647c388f50102 0x252c269892d09ae 0x135429983770b4e 0xecc206814a83e7)) (q (w 0x29743c384711d6e 0x5d437f87050816 0x358c31080f312e6 0x30c417e85a31dc6) (w 0x2d443b81f30b5e 0xf7c7cc84050152 0x24544b0847f0afa 0xddc2d3894b070e))))) (q (q (q (q (w 0x134c49680810a66 0x33426a84d710b2 0xd4459540cd88b6 0xd343b68aa50e06) (w 0xbc0d441f38102 0x3a8c5d9821703fe 0x2041c387b31576 0x21da0d4caa51656)) (q (w 0x17bc4b6828703e6 0x216423f83df019a 0x252c269892d09ae 0x135429983770b4e) (w 0x6a43b68ba2819b 0x33441c81f3850a 0x135c42c891508fe 0x14cc1bb85a71296))) (q (q (w 0x33626a84d3125a 0xc0c7d6421785a2 0xd1c09d828304f6 0x3a8c0b7819f069a) (w 0x1c1c37d876b10ee 0x1d1c3a78a3d1326 0x216448a89610586 0x3954111419f8152)) (q (w 0x67a165c8390b5a 0x21640eb81e906aa 0x267c27f419f925a 0x29743818ea302de) (w 0xe1c3b4876d1326 0xd460d688f48677 0xd645834355827a 0x1bfc4cd8993176e)))) (q (q (q (w 0xd341aa816f0e02 0x47c20f80470676 0x3cc2d18387122a 0x6c418a90c686ab) (w 0x3b447a81c1066a 0x4a449c831d011e 0x20e405a887706aa 0x3b8c07980391abe)) (q (w 0x67c2d78c310caa 0xe1c26b8859114a 0x334269892d1296 0xddc2d3821712da) (w 0xe626a89730a66 0x4cc3b986f115e5 0x16b41458a430f16 0x16348278839191a))) (q (q (w 0x3b6496842d0b26 0x5d438089db0341 0xcd408081b5031a 0x20e405a81c110ee) (w 0x4dc7bd8e271836 0x151405488a50266 0x154c2a883cf0f22 0x1d841ef891512c2)) (q (w 0x1da46d1412990b2 0x1ef42928129176e 0x154447a875f0e76 0xfcc30287610aa6) (w 0xe433a89b712ea 0x11fc2be83df080a 0x25b4076891512c2 0x21644968387042e)))))) (q (q (q (q (q (w 0xddc2d3894b09ae 0xf5426984d50a66 0x1d846538eda8073 0xc044e581ac81db) (w 0x3b42ab88f519a6 0xd341a3828304f6 0x20443b98751154a 0x24544b088171016)) (q (w 0x3dfc4b940ed90ee 0x18ac3c290288253 0x1cf43a184310ef6 0xa0c13d8129146a) (w 0x4a648a8961069a 0x3dc20cfc6070479 0x1dd471381750202 0x1fdc751819f0f22))) (q (q (w 0x1dbc4c98aa50e06 0x258409487690eda 0x143c43b8387122a 0x25cc43b80ed0cfe) (w 0x135c42c847f0afa 0x134c49685a71296 0xe42f085f909aa 0x85c4b680cd07be)) (q (w 0xe6299837709aa 0xee201803b0b5d 0x3362a2838117d5 0x3b60a78149083d) (w 0x4a604082871a59 0x13e20a4c769188d 0x178c3c8875f1f46 0x53e33d867f0cc6)))) (q (q (q (w 0x1fa20cfc325038d 0x2aec1d78e4f06c2 0x45a0d0c07f154a 0x10c40ff810d01f6) (w 0x18c42dc852303ce 0x3824301867b15fe 0x28f43b48a5d0d56 0x1dbc3fb876b1336)) (q (w 0xbbc4764117870e 0x2d4a0e3c9570363 0x45a10bccbf0cb6 0x193c6238b7d0646) (w 0x19d40fe8169042e 0x67c7384117850e 0x1cbc1698ecb1a92 0xa7c3a3874d132e))) (q (q (w 0x40c408b419f83fa 0x83c40b87d506ee 0x3cc08680fb03ae 0x67c6de8ac9132a) (w 0x24944aa8ddb1286 0x254448380650b7a 0x255c0e3829f10e2 0x71e2e8822a822f)) (q (w 0x11d41ca421792aa 0x205c5098c60847b 0xb4e3a3875114ba 0x318430186471651) (w 0x7f44cb8a5d1fc6 0xc461be83108603 0xe6a18acd831b35 0xd561e88e0b056a))))) (q (q (q (q (w 0x1ffa1accdbf1271 0xd7652e89bd0262 0x6e21cac3812091 0x3e521d7c4bb045e) (w 0xece4de8d8b1972 0x1a6a190c2870641 0x11d418a43df94a2 0x3fe07f82be862b)) (q (w 0xbd408b821712b1 0x45e05d84dd0b7a 0x35245738ec71fc5 0x67c4cb899314ba) (w 0x255210bc29f0e8e 0x3fac2de89971602 0x85c6de8995156e 0x3e8c09f87ed0daa))) (q (q (w 0xa7c4458b590d2e 0x7f41c38951120e 0x45c49a82f508d6 0x1a4c05d85c3124a) (w 0x16f44aa41178362 0x2ba10bc1fd0f26 0x10dc62744038c0a 0x85e10b81b0880b)) (q (w 0x2ec08b895b05ea 0x237c1e7411792ae 0x102e5b785e311b2 0x9f46668feb11e1) (w 0x11a60448d3c881b 0x134e19686111859 0x1d603a81db152d 0x26f40be87451641)))) (q (q (q (w 0xa1c7c883450ed2 0x1dac056417d8c0a 0x3f243a78a3d0e0e 0xa1c03a86d502fa) (w 0x5f60fe8792815b 0x12f21a2c4191a9d 0x27fc1de44199b82 0x340098016877b)) (q (w 0x338427584ba801b 0xd1420c40138736 0x35fc6f2841e802f 0x107a20cc47d13f2) (w 0x3e00780150032 0x22ca00cc5370a5e 0x82c31e44f98ac2 0x9c2105c61f048a))) (q (q (w 0x3cfc20c42458032 0x2fdc00c842922fe 0x6ac29684c70ac6 0x44cc70c41ab801a) (w 0x2ea420f44198ac6 0x11d48998b5102ee 0x5de25f8b1d130e 0x17f40f7837b1861)) (q (w 0xdee7c388f683df 0x13fe22c85f70c79 0x3a296c0c30b61 0x3a297c12f0ad2) (w 0x26420f45578ace 0xcfc82e408d811a 0x45c4a140998aee 0x15dc19f88da8acf)))))))) (q (q (q (q (q (q (w 0xb6e16d83ce8b1b 0x2f5a2c9c02b0f39 0x1a9c354864f1c6a 0x169e6ef8d4c8b47) (w 0x2dba2d6cf8d1f51 0x1d9400745b19b12 0x17162f9800e8b83 0x3a2e3c343001d)) (q (w 0x172635b835b0b9a 0x173619190f520b1 0x259a0d5c6b10355 0x2cbc74b45cf8872) (w 0x17be28989ff1336 0x21422b8c571001d 0x116400745f78ace 0x158c35882448c03))) (q (q (w 0x1ce1c58072848b 0x6e4328852d1719 0x2660b280990392 0x12ec32783810601) (w 0xcfc04c41c9896e 0xb8c13682088133 0x722306c0630d56 0x822308cb6d0266)) (q (w 0x2c7447e426b84d6 0x195c306461b8d62 0x16ec7c0862c8c47 0x26da314c6030fca) (w 0x18a4355462f8bf2 0xd2c7fe832317aa 0x30841a64629850e 0x304c327860c8ce7)))) (q (q (q (w 0xe048424687983a 0xe4c2408ba68d17 0x3e92346c43d15de 0x7f456b468f9f8a) (w 0x39cc31184ba8d23 0x109c122462382b2 0x1c6c766442797ee 0x86e656821b02d6)) (q (w 0x264c4bc80972065 0x17602e826a8d2f 0x5440dc87a50ca2 0x19463578c9484d7) (w 0x96a34ccbd51d9d 0x17bc598867f005a 0x1a62016c5131336 0xa7c4ca40238046))) (q (q (w 0x291c48585c084b7 0x3a2e0c5630d6e 0x1adc1ad86a70ce2 0xb7445f435b8ac6) (w 0x1a6e16784df0daa 0x5ba34ec40d17cd 0x169e14f8d490b4e 0x6a03ec07d0519)) (q (w 0x3c8a00dc089012a 0x73c23a8e33048e 0x14c400740898982 0x34e46449107012b) (w 0x5760ae841e839f 0xa361178ff10735 0x6ea298cbe520a1 0x8bc1e6839b1c56))))) (q (q (q (q (w 0x1a7e0068acc879b 0x3282091c123083d 0x49470546a99cda 0x2502362c475098a) (w 0x10d40c246d1a056 0x153c8a946ed8a92 0xb0c01790368de3 0x377a37eca3d186e)) (q (w 0xe4238ac7730ea2 0xe461958347144a 0x153c217860f1bd5 0x209465a8c928c1f) (w 0x45aa38dc7d70fc6 0x34e462d43918722 0x91a395c00d220e 0x1cd64e890810bf2))) (q (q (w 0x161a2d3c3250b4d 0x1dc20b1c43d02c6 0x31a2157c8cf055e 0x37fc736473b86ee) (w 0x389c16d8f748e7f 0xa863c882a30542 0x1c243a885a7068d 0x1f5c03b87730eba)) (q (w 0x169e08185871a36 0xae23a0c1331e65 0x1c547fc83470f3a 0x6343c587730ea2) (w 0x1aa41b08a61164a 0x1d0400982b51942 0x169c5cf840f080e 0x40c48a89610afa)))) (q (q (q (w 0x25b4496843d0aee 0x2242518ee710ee 0x23d423a82d112ea 0x344406b42b9898a) (w 0x2485583d51822 0x1f6414783cd0036 0x1874116848d0026 0x108c19f8165045e)) (q (w 0xae4758866b16f2 0x40c85188390aee 0x15f42518ee7098a 0x224496847510ee) (w 0x6e168896d12ea 0x36fc1da82610e7d 0x27da044c4750932 0x36fc24d80891272))) (q (q (w 0x6e23a89750036 0x2dac37580e71fc9 0x1c6438a8da302de 0x1c403b87730e12) (w 0x428c2c38d1b0fae 0x40a2044c43d0206 0x1dd43b68381154a 0x151467e90831d62)) (q (w 0xabc21e88f50112 0x3b9c2608103125a 0x11d448a89610946 0xcac252422d927a) (w 0x12ec47a8381119e 0x986640873b13c2 0xabc2a28cdb11e9 0x24544b0892d0112)))))) (q (q (w 0x3cc130885902b6 0x8b46df849b0932 0x21dc168896d0036 0x24b200dc93d08ea) (w 0x142400d408982b6 0x140c43b85150a32 0x42042b685c48037 0x8b60068c8913a2)) (w 0x91c01e85ff0611 0x274484089e90d5a 0x261801a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,110510113595432),(2,124832437984112002132787240),(3,1805979735667294212),(6,163),(7,14631420108),(8,631424380373024951038085087284),(9,5030592245946530131917172032848006),(10,119860593524871),(11,5192893616968319584908098972024982),(12,139103322218702),(13,76473708644013107677929512),(14,9335169478127395151945),(15,27808430036335726153506821),(16,1531277205459083332),(17,32038858757267530294009865),(22,126035128885300009135308844),(24,62871669742819887916654734),(25,138555109843145),(26,136353737678900),(27,14362550358),(28,123709622493389),(29,1017926228882071685),(30,77380661434356520938094645),(31,762603103169222968063507464198),(32,56494339984085082871243870443944869913),(33,7637744768020833730696),(37,140754602909879),(41,16979255381),(42,572010484829167671),(43,968391031362994228),(46,11208351785),(48,7181353014),(49,896320791733747847),(50,14295834777),(51,117112150016204),(53,11807303344999421419545),(57,12101573072442571956231),(58,1955571067136992509957),(62,18610672720312785016853357644136726537),(66,8302016734450324480084),(67,633902378470248612377576964258),(68,16644743240),(69,21104030014092484748382858112607264788),(70,84122438541352),(71,391843407707971604),(72,138555108892765),(74,1139532216055480524),(75,1860048775021256783),(76,77077876437505317530763305),(78,100067236438057),(79,84122371432488),(81,3579091739244107087892),(82,572024230267772969),(83,7379382251952721133609),(86,21103786607833989681169635924515110918),(87,765085332285332760029490241602),(93,2039848),(94,47834460495901),(96,539804728798110070748749037703),(99,1148538315999994056),(100,1878030183618002949),(101,138555177050236),(102,14094924883589598273649),(103,16644644948),(105,1441283832354775064),(106,519972560624358360872962164603989608742956),(108,633901773380059437864664465460),(112,138003810541721),(113,116560514154520),(114,1764780107389041121596679657783313),(116,15827720793140509253657),(117,4686036006804564705367),(118,10268893316),(119,100067571884085),(120,14161494171),(126,114859759342599132108431426),(127,21103644583930785762257760618549780504),(137,139104932773974),(138,24181209932209558795919368),(139,123155570753623),(140,136352931971125),(141,84122639949876),(143,117107988783156),(144,84122639835188),(145,959350843269857414),(146,117108257234996),(147,117107988668468),(148,4169292957519708495897),(150,116558434312245),(151,9445746396066469290144),(152,115465624614849587759161427),(162,1711437685778456605),(163,25994340335139282386731012),(164,27649777705),(165,3657474676673621053970172656489349105731518480),(166,1121514518138265747),(167,34712057837009096456689305059443095843228386426884),(170,1080987619922878617),(171,59489200162473197799421919581729816617),(173,16644743369),(174,118207634522244),(175,999917328065290387),(176,136349643087893),(177,4169401061504159629380),(179,968374537145409671),(182,391859900516638745),(187,77380661308241987006750873),(188,1860056472676130857),(190,572019278774444073),(194,792320012448531250890679009321),(195,13023964319322235707412),(196,7261407205512437375679342066483244),(199,1270064574820999191),(205,13208440776057699360841),(207,93393689006820155053219881),(208,573098648606188037556649525407988203200529),(212,1042371810314248613092720451609),(213,77078356133921526977732761),(214,12281348136),(215,208915598630997),(216,1121519462786007094),(219,328796860410282001),(227,631425893781194040237877534761),(228,1022615549662051804130683838505),(229,968389374981496855),(230,1720497661725851761),(231,77078356138423477337759906),(232,572019279244222505),(233,1720444884227964975),(234,123708950913159),(239,71947021164987797618265267568275300372),(240,1315079681179164676),(241,1315079681447600132),(242,95118829854760),(243,59489200073339398133173572978285551636),(244,11073388584),(245,11074052136),(246,11611185204),(247,138002468020357),(248,11074052148),(249,26297235958421627187961873),(253,1148536114761842854),(258,10846928735012546469894),(259,77078208559968937301237943),(260,95668719894569),(261,348491351847953545822566595078673749114921),(262,136351656091689),(263,8782545827965667751368703279775748),(267,75263897101476256423518249),(268,1368104),(269,6003756667390728781437967131664405),(270,42374274431802212618946742186733256729),(271,1945623764675502100),(273,21475762193),(275,138552692973661),(276,8302007728900404772999),(277,9408979025202901401653),(278,9408979025202968756439),(279,13423403151),(280,102266259734690),(284,269902968419197943425664499761),(285,9445872500154771898528),(286,5192928284428608822628469373067477),(287,1207024624592855044),(288,15385070972624821321740),(289,1144053407936053374),(290,9408979012007084277922),(291,1148549861341847756),(292,9372062999807368347721),(293,111232539107862523746336813),(295,77380587593326032367927348),(296,20937876514619370264337436222872035348),(298,1657386790648406055),(300,128461577598996833016102959),(301,1387138925357015081),(302,1139534415213011140),(303,1012754948353606347544638758937),(304,77078356174462170296934453),(306,238713322655129605),(307,2693472355283504406548),(309,631421963775930971221329649705),(311,114860497212371975625351241),(312,9445881522747390787746),(313,16108085391),(316,1657386790648406057),(319,13577366650331427348521),(326,8191282220214798237856),(329,97318390079528),(331,132503030603816),(332,136351656902697),(333,1080961229026328617),(336,153825243944818341567824250060276626563092),(340,12282388532),(341,77077913330979720786182196),(342,12013690932),(343,2576128492271235292016912531398676),(345,1121520016971981000),(346,83572884037685),(351,8322211925),(354,12684927028),(355,12684795956),(356,11074183220),(357,9150485859657832775705),(358,846774597487591476),(360,1974312),(361,11400650838088157159465),(362,5172640921855542077620071496843426),(365,279806488733480985624857493553),(366,14942245541958624911366),(367,4612100396326914007069),(370,2576145827362011825822506265624617),(371,12282175540),(372,562996684611813388),(373,12282175528),(374,16711606312),(376,1139532216055480455),(377,74958013056127567571165209),(378,16711360564),(379,16711360552),(380,100065759109161),(381,1148536116775272598),(382,136355549610025),(383,136349642825769),(384,124830999840710011491115049),(386,155039394127890),(387,1878070867561734170),(389,77078356169914581881782296),(391,596755108650588329170550530184),(392,968391028141760564),(393,695760084921393312278482690068),(394,7969961830873822314630),(395,139100906020916),(396,139100905906228),(397,16980295766),(398,16912982069),(399,5699619561863679452929678502952966),(400,508940846444650518),(408,8191286718313780134033),(409,1139543211977056444),(410,105015642783906),(411,1148522920622260386),(412,65969835572562788519445135619644628998),(413,53337261222434539430981317598612979718),(416,959370085729984564),(417,9445746397715736666272),(418,9445818463005751959728),(420,175929444253713),(423,68725987065947),(424,136343066148904),(425,172882219972604730385957023509116442845204),(426,534854480019734616606116085813),(427,196821105123395),(428,544758907139085325826083954741),(429,9408924968811555815614),(430,1022603762376655272967687389234),(431,1153045214430617745),(436,1459208065542299652),(437,1459212463857246212),(438,68727060832333),(441,61147003104698635621975339866022871084),(445,76169041809058655732310041),(447,954875284611965077),(452,12617996332615961337863),(455,8117540287063529193620),(456,572004437380751413),(457,4169401049957139685396),(458,1121514519010205767),(459,999917328870793351),(460,117661570236615),(461,113263121064070),(462,117661167575174),(463,628948502212721891329805197374),(466,1396198906136027189),(467,34155733401252737667211269),(468,9150274191577006022788),(471,67103352950435645521920150),(473,124829560837006696595202110),(474,1117010915356762244),(475,982999348172499781774869766169),(476,10330559527381406785553),(477,12618689956786087903254),(478,1032535089497989984654192975901),(479,5192918372444817588031893093933256),(482,24764096553),(483,122609976574048),(485,64080447529064180840996889),(487,15053020595190753755202),(489,116558433525781),(491,932334193106534532),(492,1842148177978671145),(493,122113314174698170788184105),(494,111234383827307544068096047),(495,572024230267830320),(496,2535563673064448545577523875225625),(498,77380587593335930254631088),(504,25388807397082652425232390),(505,4685981949313774182425),(506,328789163828781078),(507,1013429776952729672),(508,72543814219039465127682183),(510,13221855373),(511,9335115471768526487716),(513,93394205601236908914696258),(514,2515298598248234991777954761556012),(516,1612476688926122063),(517,28135300469020532069232304747031250388287192449030),(518,122112945239815046927032358),(520,4685981949314176983088),(522,7933005284632488460420),(523,128452427041132916653998094),(524,77077323008161510292308168),(525,77077913344507014826090704),(527,9798992004),(528,534854480019694057817633751093),(530,1148536116573946009),(531,77078356066362584764530838),(540,123709689569481),(541,1139514621251829812),(545,1148554810285105371),(547,16711606324),(548,2271892347914856037619194541916176),(549,118761685901447),(550,1531271707766267929),(551,1148550411231764633),(564,6493974569610130808872),(573,549486988999696413),(579,572004987136352281),(583,77077913344504263832076450),(587,77380439947316950917095584),(592,1148557008301211700),(597,123709488275657),(598,20771337609743962153329681158490980360),(600,77078245444445487419154622),(601,123709488275639),(602,33853944744784538091667500),(604,436896997912944648),(617,210015244754991),(620,4685864854624353722423),(621,102767844941436704780861492),(623,1491011),(626,119310501748822),(627,1387137823630499845),(632,1531276106215890964),(633,3579091736499086499878),(634,3449173),(635,1720550988039823407),(636,77380144799410672119767247),(637,1646632),(638,76169705905376451808206935),(639,77380144857960215316136109),(642,1080947480969519125),(643,172884213855163226966774518119226820337689),(659,2150173130585465956269840052797468),(660,136904230830152),(661,2515281262251981731506388558430236),(662,91818952876073),(663,77379554494590914934702240),(664,53174799185892145490108620017422770182),(669,7674624745369370665000),(670,72845344517507293060857896),(671,15385147560757058314260),(673,9150269676980920000597),(683,1148541615004664012),(684,1002834193910409017964586123268),(687,9187491979584224272546),(691,123159664861280),(695,1012660644244325817838045700104),(696,140202699505868),(697,9187564039927376830671),(701,419245489859181751221487988160039064076292),(709,38387564173822130957656089),(710,1153061708447277239),(712,1013432525932642388),(713,32038858757263131979063317),(721,77380661294731738014613694),(726,1441292085471486167),(728,59485488392382837494296002676308525102),(733,1657386792661942313),(736,9408979020803848470743),(739,77379554490088415020302496),(740,1148550411231789246),(741,563003285104361501),(742,1022615853111032278675341434935),(743,8302025744948517216416),(744,860249654926155817),(747,8117549295912521187534),(748,571987391997419528),(749,4686036006804564549680),(750,3456759796463128546018536984818365511252484100),(751,1445689568937812009),(755,423386195674996755),(756,1639371844329504812),(757,4575283464424686731308),(759,1878069770600488980),(762,1148557009912471759),(763,123159664394264),(768,1085491219885859022),(774,5172633486053544296781800698724393),(775,572010484292198462),(776,8377402766209709148557709870014505),(777,13503584177088541343790),(779,1153061708514443439),(781,77078356133921527044956320),(782,131957436039342),(783,139654017433774),(785,42374213517755773736388148575998255145),(786,544758907138869153592584994868),(787,9408979020803176939572),(788,61150978808604284778293519625635684393),(791,1148557008301686989),(796,636374026791797746632246788232),(805,572025879736541237),(806,1387155418165714973),(808,1148557009375387831),(825,175937967751209),(830,1711436585126035515),(832,16644644976),(835,42373706457515682444578006450188763177),(837,9408852905719624179783),(838,871608923743517169677666426905),(839,841888690619293825156612694021),(840,59485447827557886981547151411873415209),(843,37726393813631484561602217972116358113663300157468),(844,32038858757267530294009860),(845,122414069795498687861932036),(846,1000352277245615169952415031334),(847,1148557008301646037),(848,16912449632),(849,4612194975766372753428),(852,8117549295362765340820),(860,1148538315932745878),(866,968391031631585332),(868,2804229396311381688324),(869,1751936540138848260),(870,1769950938648330244),(871,1787965337157812228),(872,1144030862041161821),(873,1751958533056086060),(874,1823994134176776196),(875,3318039),(876,1842008532686258180),(877,32039854998555396451901444),(878,1878069770264682516),(879,228700096462856),(880,68725181423645),(881,1445717610041311280),(882,1860056471401062438),(884,59489890207574397043324279231441207312),(885,3318029),(886,53171695959888906963168605208712855593),(887,3481873),(888,4685981954811802279998),(889,1540282755446136851),(890,13209264926540284968967),(891,1992356458997280194564),(892,51509329287318229683920247373133037572),(893,3514653),(894,8458027275215042306548526664294420),(897,3449113),(899,3514649),(900,3547417),(901,508960090515644457),(903,3318043),(904,3350811),(905,2629917),(906,238047824551956),(907,226505905651792),(908,3547421),(909,237503035220047),(910,3252517),(912,1139547060267884750),(914,262460819745340580137078677510),(917,77078356169959120425378005),(918,1589797059492626440),(919,3481897),(921,3547433),(922,77078356174462170296934562),(923,1445725305884565583),(924,1783483730447679532),(926,1819512527466643500),(929,34156249986663390040768556),(930,210015244632123),(932,238718269719232532),(933,61147003104704681321038613582090436649),(936,3547445),(937,1139548159443697837),(939,990910129816936500),(942,3547447),(943,14942340130748496445506),(944,572019281391968329),(945,563003285842878534),(946,9335137992517187469517),(947,572024780023586854),(953,3547457),(954,3252549),(956,7933059328379182063750),(958,3318097),(961,1535771458297954312),(963,3481929),(964,3514697),(968,14610298737421724516418),(971,1878047778421514269),(972,13577375657531823169577),(973,3210116313280386867225),(974,32038858757263131979063300),(975,7859209280796557885492),(976,24093007913),(979,29319919527911915526496276),(981,563000536660877337),(985,3449175),(986,9445881516149850865826),(987,138555176222792),(989,25569402921),(991,1535765960001511462),(993,1580821747216007212),(995,4612194984564613259293),(1001,3210062270084858322966),(1004,12685008949),(1006,3449191),(1007,3481959),(1019,3481969),(1020,6247244621162274576897000062631940),(1024,123709488152729),(1025,136354073264332),(1026,9335065929974743187604),(1027,8302025744948517314766),(1028,562996686222655517),(1030,436896997912944662),(1037,1148541615004549255),(1048,1657386792661884945),(1054,1531277205459083284),(1057,1085469776657268881),(1059,548888),(1066,51344007465677393012979919114270457881),(1076,8264825944947502260245),(1088,1139548160853287132),(1090,1585320401322975249),(1091,572008833883742228),(1092,1720444884026351671),(1094,1585329197751640141),(1095,9408979025201693212724),(1097,140204713058492),(1101,563012083076792361),(1103,34088551882774),(1104,1062973770631782452),(1105,138554573168781),(1107,1153061706366836799),(1108,9445746396616225054880),(1109,1878069770264682532),(1110,508960090381484073),(1124,194072191664211),(1125,12101951369313712939033),(1126,9408924968811891458255),(1127,21475876919),(1128,69288159443514898147943011749539758086),(1131,1585335794821365789),(1134,4685981954812741812272),(1136,1585320400987480137),(1137,7379206589574336405571),(1138,5192923324204827137583255053860917),(1152,29140413972516),(1154,4686022494354066038822),(1158,1139534415213011094),(1159,32039670540121858879045636),(1161,1544773159256252454),(1163,136349240836228),(1165,1062973771168653364),(1167,3394583752915957219336),(1180,684630166488514613),(1193,1477231810236194886),(1201,1657386791655301168),(1205,571987392467378184),(1212,1540282755446358089),(1218,1540282755446382614),(1219,1148541614467752086),(1220,15237582613719651262526),(1221,3468379737509561810952),(1223,314474552821478172110793121817),(1224,9408812373322977894598),(1225,3383639),(1226,1387137825644060713),(1227,3383607),(1228,2287643984011888607240),(1229,3416445),(1230,3121505),(1231,1261055728110739476),(1232,1720444884832100414),(1235,74960116002953724585811990),(1236,77380439947316950446899353),(1240,9408960997608574746814),(1242,1139547610023633044),(1244,138548733771828),(1245,1148536666665402521),(1246,3383679),(1249,1013428127551529110),(1250,1135043459766722610),(1251,77380439947316950245572761),(1253,1387137825643929625),(1254,1387154318519672857),(1255,65893467756002448489234574),(1256,1148557009912430812),(1257,886430358055547203042895839330),(1258,119302649348120),(1259,119307280056392),(1260,119303454654488),(1261,3416349),(1263,1013430326977044532),(1264,999917329071923353),(1267,262472306053458114634320543810),(1269,3579091739247999860806),(1272,10268082216),(1273,69822679785513),(1274,3121461),(1277,7708187255893969360900892949757981),(1278,1391646373409366057),(1279,3416405),(1280,65289853495501715806412853),(1282,10201137176),(1283,3514721),(1284,2892097),(1285,176478126587984),(1286,9335020892328396513442),(1287,2629941),(1290,1139508573870653492),(1292,1153061709319864508),(1296,5192928284428645756661108670398617),(1297,1013431976379195590),(1299,1860020734655873062),(1301,138546787024920),(1302,1139534415213011077),(1303,391851654179504153),(1305,1153061709319430239),(1306,262470492037476332793191841836),(1308,4685909891719736254505),(1309,21476401200),(1310,3416373),(1313,2951807853050911178760),(1314,2793781),(1316,841831266642862133021270769670),(1317,119307279974472),(1318,9408924968811555397777),(1319,972895731106521223),(1321,8302034753246343667857),(1323,3514709),(1325,19932258345),(1326,3383655),(1327,572010485097603134),(1329,10330505473189151449105),(1330,20771337599841348607198328976205774877),(1332,9445881507353825247385),(1333,9445881507354093682848),(1335,4685909891718528278550),(1337,2547774),(1339,169882936098908),(1340,4612235508163019046932),(1341,1711437685778554909),(1344,572019281391706153),(1345,1531271707766267924),(1346,4686035995256873697318),(1347,1121512861085368344),(1348,1121479873723269144),(1349,136892821962776),(1350,1121512865716142134),(1351,1396185707164614694),(1352,69822679760934),(1353,3121473),(1354,69827377725502),(1358,1589824000480419869),(1361,38387896287276902206029894),(1362,3449161),(1363,2892105),(1364,3579082725450735730696),(1365,3579091732649990471688),(1368,9408979020254092648649),(1369,900803498021822473),(1370,4612068861781056102408),(1373,3449129),(1374,108208269694886635664851014),(1376,563017030140936284),(1377,563017030140919888),(1379,328793012723458055),(1380,169328482099236),(1384,16912982191),(1386,10331293683938851233812),(1388,12544222866021097578525),(1389,208915733127260),(1390,435607954930828455854969815182727333429254),(1391,563009333559525456),(1393,53332622934078),(1394,9187478466036428816584),(1396,563017030140674077),(1397,1148536666665304217),(1398,34088417640468),(1399,1585329197751697481),(1400,12544200349122673680409),(1403,1148555905367113890),(1404,68727664902206),(1405,68727664902192),(1406,1117003218775326857),(1407,1711436586065731629),(1410,34155733401264832295256072),(1412,1143983578141630485),(1413,238045945298952),(1415,262466260059102798556430442500),(1417,4612077878327770497053),(1418,4686035998008270258205),(1420,819738700769837077),(1423,99136086609449551411879961),(1424,262463237744544753136515039236),(1427,74962256316236159713312901),(1429,12101455965657785245721),(1430,68726725247024),(1434,4169450602750603296816),(1436,2029380552633673220104),(1437,1585388572453380169),(1438,1080925488924532757),(1439,2695449),(1444,3579082725447514095624),(1446,2951807853050911162376),(1447,12544222866021097775177),(1448,1148541614467260563),(1452,3210062261838185570326),(1454,140203706245310),(1455,1261038134985170951),(1456,2629913),(1457,26389956968468),(1458,140204511453359),(1459,1153061709319880894),(1460,1080925486777049109),(1461,1002816059322052934992117514246),(1462,1396146124611723286),(1463,309519165997544756919495245870),(1464,990910679572750469),(1465,15237402456538739040278),(1467,69827377725495),(1468,1148555359906676919),(1470,34088551882790),(1471,1878069769794920477),(1473,554660008236449400930075508872),(1474,990909030103941253),(1475,563003286044172317),(1479,34155733486834873408847880),(1480,1927609366165757972),(1481,176478126571600),(1482,4169401061505099178006),(1484,730469250679269274514310184966),(1486,34155733495852522185310281),(1487,311992929939422362203222278210),(1489,21475172369),(1491,12101424440460393652249),(1492,972895731307413637),(1496,2693440830086247030804),(1497,10920801280799883444249),(1498,196819964026950),(1503,8892267488468502978696),(1504,1720444884832100446),(1505,77380144799410672119259281),(1506,38388006967750141026107440),(1507,14093884498192760496183),(1509,16174973012),(1510,1117010917370028164),(1512,391858251719172103),(1513,124833028171822224678133798),(1516,136354543165644),(1518,136901412061238),(1519,5192928284126414261216808191852756),(1520,38387490355314592152240172),(1521,2211045119104011747347490360803356),(1524,3394592769464282038292),(1525,14094924830807268507718),(1526,1711436586065502237),(1527,10920981420936486133777),(1529,4612122919274463797284),(1532,139654687866952),(1534,77380144799411771631329440),(1535,9445746394417134698656),(1536,77380144799408473029337248),(1537,3579051193653321211912),(1538,1153060609606951100),(1539,1080980467325198420),(1540,1080981571735781447),(1542,1878051627853062164),(1544,15905955972),(1547,1612349145577234470),(1548,572017632124321840),(1551,1657394489444892720),(1552,131951059410985),(1554,10920963413135516311560),(1556,4612068869479248314397),(1557,1153060607526371541),(1558,1720444885033402430),(1559,77380661380303427791585442),(1560,138004548583588),(1561,77380550627778094438146208),(1563,1878047778421514260),(1564,1153061709319749822),(1566,633902377990552206617786040473),(1567,1261030437598470149),(1568,130868544510761266101559304),(1569,124831036756731551350833174),(1570,130568674500334762670415920),(1571,21475762217),(1572,1010270297401675909507230244912),(1573,77380144799411771630887057),(1575,37480722203628425615786028),(1576,1010265462141191375150966825026),(1577,1396149973036507155),(1579,1585336894333083677),(1580,1585336894333083733),(1581,1148554259388358860),(1582,1013423728363749521),(1584,1612342547366469673),(1587,69826370789398),(1588,136354408882380),(1589,14942159953224739758086),(1591,1121518367436087446),(1592,1139534415213011092),(1593,963853888912793621),(1594,1261048030589820950),(1595,1585335794821406800),(1596,136355548569641),(1599,208915598639163),(1600,136353871487108),(1603,1612398075388026921),(1604,1148557009375387855),(1606,1117002668414541833),(1607,4169401060404648001544),(1608,1261054627659587589),(1611,1135029716073300092),(1612,8032705751221024315005589015511069),(1613,168797668150216573936684183442075429158916),(1614,1139534964834541732),(1616,990910129817288852),(1617,12101424440460527869977),(1618,123709488177287),(1620,207993875794555024665588318212),(1623,1711543788650594349),(1624,1265537886321950728),(1625,1139547059999383758),(1627,968378385771675814),(1631,76170591758970140204089492),(1632,462804790350056340991316879557594156417028),(1633,1148557009375166637),(1636,8043748802220925706402),(1638,1819512527466668073),(1640,29319919527915765965029384),(1641,38085074311363111413989420),(1642,1445681871416770568),(1643,279249567927812104),(1644,1148548762098712766),(1645,74961592143371466979074180),(1649,1531276106215891012),(1650,34086538346504),(1651,13245091034087286947865),(1652,1445725307562344510),(1654,120960709206217),(1655,138553499295951),(1656,1153060609002537147),(1657,633901773896662832674883518516),(1659,1059710829693804739066778370103),(1660,1148554259522642124),(1661,122408425186410819356295234),(1662,119688342092277903713206338),(1664,1121517267924459668),(1665,1004420927826411592),(1666,53332622934064),(1668,1771072099553237975048),(1669,1148557009912316094),(1671,279803768797969800951595474952),(1672,8855446076609772716231),(1673,1585335794821480533),(1674,1585335794821480477),(1676,534855084482157969181793132569),(1678,1585335794821341257),(1681,68727060791341),(1682,3121200),(1684,140204377366732),(1690,572025879736598576),(1691,1720444885033402462),(1692,1148557009375371469),(1693,140200551743650),(1695,76774168810659821910302745),(1698,534855084482230036121679896601),(1699,16107044936),(1700,170427993702447),(1705,77380144799408472895103136),(1710,12987016787982040137801),(1712,1612350795582660649),(1713,9335178533710866424028),(1714,3959873558),(1715,9335065929974743072916),(1716,122609976647877),(1717,108207052182773767941316718),(1722,8191327264458147291289),(1723,1153060609606516909),(1724,4686035998008270110749),(1730,7969961829224554872966),(1731,972895730435014803),(1732,1612350795582922825),(1733,1720444884227964990),(1734,202866405638224),(1735,4169459609949858037808),(1736,4612122919274464075798),(1737,1148540514217820232),(1738,34156213124698791014170662),(1741,972895731307823254),(1745,1819630179841876074),(1750,1139534415614607388),(1751,1139547610023633084),(1753,38387564128785036380258326),(1755,563003285842878486),(1756,563012082338472009),(1758,169328482099220),(1759,990910679573217413),(1762,10330568524685056909337),(1766,508960090381426729),(1767,169328750534676),(1768,1914099668205010992),(1769,77380144799410672321093833),(1770,8302034753247350751377),(1771,77077913344508114605703313),(1772,9335137992517187502225),(1773,140202162692249),(1777,9408924968811622957209),(1780,1387155418031472669),(1782,1153061708313141438),(1783,1153061708514320574),(1784,238047824592916),(1786,3579082725447514112020),(1787,6896712543703496560642099014705177),(1788,1265573624208392265),(1790,139104865665236),(1791,972895731106570390),(1792,9408960992110882447510),(1793,3210102802479491235860),(1794,1135024217307185224),(1797,972894631594926228),(1798,9445872495206566863053),(1799,34088551858198),(1801,968389382498730167),(1802,138551150084251),(1803,1144051204818452534),(1805,1013428677710028948),(1807,999917878962176135),(1810,1121518367436087431),(1811,14647043593583743614985),(1812,972895731106242695),(1814,9445881521099331322062),(1818,1130525566757953671),(1819,981899631423717575),(1820,1013428127148482695),(1822,990910679572709523),(1824,1148557009174143198),(1826,9445872500154771898583),(1827,69827377856560),(1829,1153061706366836926),(1831,1333105624627838993),(1832,8302034753247350751385),(1833,508960090381426750),(1835,1396185707164614678),(1836,1589821251701121029),(1837,11437553330685045284889),(1838,9445881507353825247377),(1841,120411020517526),(1842,1080982120351064196),(1844,15237433991081509568537),(1845,138552828133500),(1846,119861063303365),(1847,1148518522240155798),(1848,1333127615799959588),(1850,1139543211977179324),(1851,140204713058524),(1852,1148557008100057199),(1857,423386198627786759),(1859,108209707982415902366040070),(1862,4169459609948582821929),(1868,77380587633858430155210914),(1869,67103426629303556386209934),(1870,8302034750497363517593),(1874,328789163828781076),(1875,4169401057655868694553),(1877,563017030140936221),(1880,999917328870719671),(1882,1261030437329993745),(1884,436899746289098769),(1885,9445881516149313994914),(1887,117112150016197),(1893,1396163716931960851),(1894,89471283784231328468238340),(1896,1148557009912447198),(1897,136903896260761),(1898,7464233777429770583498205906436162),(1901,2576128491667288936085707345477676),(1902,1387155418434150425),(1903,140204712927415),(1907,119311306506264),(1908,1121515609998917656),(1909,9187559531922454118424),(1911,12876304794493026664514),(1912,1711436585461579821),(1914,382840056744132633),(1918,13577312605487772540976),(1922,262470492037476332790507159556),(1924,9335137992516583030937),(1925,32039855016567046115205138),(1926,15238406781245405315094),(1927,1139543211977121945),(1928,999917878961954963),(1932,116551789518869),(1934,762591013431397966705764483078),(1936,119687567288493311217205314),(1938,1315075283132653581),(1940,9445746394417134674080),(1941,1720444885033427006),(1942,175929444253737),(1943,247727118241415188),(1946,33248670142206433546395670),(1948,391843407708004377),(1949,1477228511902638148),(1950,3468379728163981434902),(1951,9445881502405955821775),(1952,47832447000583),(1954,973052910991602402545413726274),(1955,123709488275609),(1957,1121512867729408024),(1960,11843381704157093765182),(1962,563003285439946777),(1964,1153061709118447799),(1965,238710573406298120),(1967,10920801280799883427865),(1968,1860038328989589542),(1969,1153061708514320559),(1970,9445746396616157946009),(1972,16285010574855798129138720091228405785),(1973,13209409048328048140361),(1975,508965587604021296),(1976,99143871076901861686575108),(1977,1265571974269681686),(1981,15089828501747556081668),(1982,3394583741921914757145),(1985,1720444885033427038),(1986,175929444253741),(1987,391853303446970393),(1988,1585320400853246025),(1991,77380661375799826956157078),(1992,1819524075560099884),(1993,1022615853111018767876459323414),(1994,1860056472676253758),(1995,1945624865596293182),(1998,1860056472676450342),(1999,15237433991082717667369),(2000,1711436584052203597),(2001,14647106643980540108804),(2004,1148557008301646014),(2005,1012738318503120915942388940804),(2008,1720444884832075831),(2010,8892267504412428337297),(2013,2150158273491089234898787252756484),(2014,1121528258879160374),(2015,1585320400316342301),(2016,8301940140817106763921),(2017,175930383654953),(2019,123622995615123215393153049),(2020,1387137825308483604),(2022,83568588398613),(2024,7305658333200229924999),(2025,1711436584052170821),(2027,4169378538556072632345),(2028,62871780490838325389951121),(2029,7261375016954910224157817308520452),(2031,9445872498499262005276),(2032,1819630178902294583),(2033,1612349144436236329),(2035,1657386792527724585),(2036,1121518367436087494),(2037,1819512527802261548),(2038,2150116177182228783602249391816713),(2041,762591013431397966705764540422),(2042,1008889885857849365),(2043,1143997876692230165),(2045,76171182027723709994508341),(2046,21475205161),(2049,13577312605486631723077),(2052,1139547610023682263),(2054,16710696988),(2055,1013430327178879126),(2058,1382790498151249048521751127997607798269591556),(2059,1010265461698437987236542169117),(2060,1720444884227940439),(2062,138555176222816),(2063,77380661380303427321823394),(2064,88520954478620),(2065,88520953921552),(2070,1121506268646277174),(2071,75264524615086170844102863),(2075,32039854985043498058162180),(2076,15237582624165011726398),(2077,15089733919008555704326),(2078,7637857366808617689224),(2079,1000371018179327176932072497258),(2081,1148518522240155671),(2086,136349710737540),(2087,1117016417277452433),(2088,53174799185892145231804649095668350982),(2090,1860047125082218503),(2091,66800826099900788803436679),(2092,15237506048676554334263),(2094,77078245453455433774923926),(2095,136347831214165),(2097,136345952165973),(2098,1012743163614261370051109208068),(2100,1153061709319626942),(2102,423386196480303111),(2104,508960090045931542),(2108,1116976278860898357),(2112,9408979025201693687970),(2115,4685909891720541544477),(2119,2535563671855448907461402672087084),(2120,4686036002953455116317),(2121,1585329197751697425),(2122,97021905482852875104755736),(2124,9150670551779823460556),(2125,9445818464105330507949),(2127,508946892818948116),(2129,508946891745165329),(2130,9150233641033585074196),(2132,140204377104438),(2133,76473708756679523212951740),(2139,1139528367697477686),(2140,572019281593294921),(2141,262470492295739760873408970758),(2143,37783470270965980770877486),(2144,572025879736598569),(2145,1540300897656692809),(2146,1481746407194722384),(2151,1153061709319733421),(2153,3210062260737264525334),(2157,12987079838376689000521),(2158,69825297047590),(2159,9445881522749135487159),(2160,6896281736338326593711902633959430),(2161,9408979012007419895970),(2165,1612349144637562887),(2172,114912388505734),(2174,75263823593770421912248452),(2176,990910129816895621),(2177,314468810091802611547632033836),(2178,9187478468785342161058),(2179,9408979020803647176866),(2180,8302034751047588905101),(2181,572025878663118877),(2182,8117526774611486359576),(2189,1139528367697231896),(2191,76171182036763894597722162),(2196,9408979012007554154658),(2198,1117016417478811854),(2202,69827176546359),(2205,139102583947292),(2210,1121517267924459716),(2211,154489773064237),(2213,136903559872598),(2215,4612194978516494000157),(2218,1030000268750879038627995918358),(2220,3547327),(2224,1139542661952872654),(2226,11364203208501730099225),(2227,122060287959187),(2229,69822679785492),(2236,9187469458837174001826),(2244,9408771827179080302737),(2247,118211393167513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611071 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98200dc0bb0035 0x33b418a422d845a 0x242130c939056a 0x45e48a240918036) (w 0x140c15ac00d051f 0xa0c01585dc8573 0x35245648dbd064a 0x1d743a88347069a)) (q (w 0x89a015c29f0ee6 0x6e00d80910572 0x146c43b82b5044d 0x2372048c5030cea) (w 0x61215ac287087a 0x1cac3b889750e36 0x5d44b687070e12 0x258449680810726))) (q (q (w 0x1424081815b122a 0x6c28188770a32 0x24f2184c09112e6 0x313a184c30920c6) (w 0x3f2431985bb0c0e 0x1dac3b78a3d0fee 0xf36143843d188e 0x35a46ba89f311e9)) (q (w 0xf344b6872b12ea 0x56c4968475122a 0x3cc28c850912e6 0x3b9c88688770932) (w 0x140c251893d08ea 0xc2442c80910036 0x103e385896c8613 0x28f43fb8fc906e5)))) (q (q (q (w 0xdce143876b0ede 0xdcc3fb86070b75 0x418c18444238ede 0x5f407188e88613) (w 0x24ec11686d11e32 0x140c0798d01127e 0x38e18480910036 0x146428483cd1c09)) (q (w 0x25bc49f8879228a 0x24c2246c5031232 0x14248a283cd06e2 0x1b4448e89710a32) (w 0x28d21b8c50310f6 0x15fc0e987451f92 0x108c4de8a3d0866 0x14241a687690ed6))) (q (q (w 0x301c43682870a32 0xae449b88ff1276 0x38c246822d06e2 0xc24048801b0a06) (w 0x181421e82e48123 0x8b443d900d0a22 0x89c433887310ea 0x140c048847f0a2a)) (q (w 0x98200dc3090036 0x11d42618d011b7e 0x6c2de83088123 0x1afc6e982b28037) (w 0x38b20e9c60101c7 0x165c21c8f3f077e 0x89e35a84430ac6 0xcac4cb83a50765))))) (q (q (q (q (w 0x10b41e285ba84c3 0x2d845d142b98b2e 0x3ad2184c3b905cb 0x15dc04c42e585ca) (w 0xdc67e481e68133 0x3a1d2cce9068d 0x3f6a1dfc45308b6 0x132411343c58e86)) (q (w 0xf362c882b8844f 0x128c2de893b180e 0x24435d822d1282 0x45ac47444538992) (w 0x213478c845305da 0x8b40488941126a 0x16446b54453a03a 0x301c474832314ba))) (q (q (w 0x25048b58d350ed2 0x24ec1138287188e 0x2ec26484a30b7a 0x114c49a884d1e32) (w 0xcb41d944538122 0x1e5c26687450af6 0x249409989bd147a 0x3a945b187690ed6)) (q (w 0xa1c623860500ea 0x256c4a885bd12aa 0x1da41c28f9488b7 0x1236443834713ce) (w 0x116c8b582ed11d9 0x148480e822d12b6 0x140c43888510a3e 0x210c27f445b9f9a)))) (q (q (q (w 0x82c33782310c3e 0x11641998d630fb2 0x8b42b9800f0be6 0x82e00690090d76) (w 0x43e403181671d31 0x12ec21c864f0cae 0x15940b28597096e 0x3480486bb0992)) (q (w 0x5d40ff831e82cf 0xa1c0408bb11eb6 0x40740b382f8863f 0x35aa0b3c45b0a06) (w 0x181419185650f42 0x21942de88752182 0x148443984c9131e 0x165c81781d28873))) (q (q (w 0x132435a8563044e 0x20ec21c887a83a7 0x116c0e981670a42 0x140c22980bb0a06) (w 0xa3c49a41678036 0x5f44324227801a 0x15942cb428f90ea 0x1afc071800f08b2)) (q (w 0x24ea21cc4d10ae6 0x23a2229c00d0abe 0x114c0be82ef1e8e 0x250221cc2270872) (w 0x89c0e984390abe 0x6c2113c2f7001a 0x85c4ad443982fa 0x148480e822d0176)))))) (q (q (q (q (q (w 0x168210bc50310e2 0x407422c85212042 0x1afc071820b001e 0x85c26885030ae6) (w 0x193419589fc81c7 0x18142b282b88417 0xbbc147820b11e6 0xa3a116c4d10d76)) (q (w 0x8b480e852105de 0x38e07182170a06 0x3c2fc80e10d11 0x407435d90091eca) (w 0x74c071887b0a42 0x89c05d8503042e 0x38600d850302ce 0x1062071c4b311e9))) (q (q (w 0x2d8456a4167919a 0x38c49e42178696 0x6c4ab85212122 0x38443b822792c2) (w 0x1af451e83bc845b 0x148456a89730e02 0x255c25f84c7127a 0x21dc42c81030036)) (q (w 0x13e400743bd81c2 0x114e35e87651c8a 0x12ac116816712e9 0x25cc290893d08ea) (w 0x159443b83bd08a6 0x140c070801b12ae 0x40c56a416785a2 0x108a1dec87710b2)))) (q (q (q (w 0x173c49e84ed0a3e 0x166421683bd0956 0x255c2b28103122a 0x1db438185030036) (w 0x59c4b68859188e 0x70433a80e110ee 0x6c4ab82e51072 0x38443b88590206)) (q (w 0x131c752892c85cb 0xb941168972877b 0x21dc42c8103077a 0x25b4143801b12ae) (w 0x44a2116c0e102ce 0xd6424d42e5801a 0x11d44c383bd06b3 0xb944b98521127a))) (q (q (w 0x40c143822d12ea 0x255c2b2887710b2 0x59c4b685030036 0x45ac47a422d81c2) (w 0x21dc42c81030966 0x413c852892c877b 0x112211c5990b9e 0x33241b780010076)) (q (w 0xee40eb892d082a 0x1db451e87030586 0x70441c82230ed6 0x12dc80786530846) (w 0x23d40b28f110976 0xef449e812d22d6 0x159443b88590206 0x140c00d8957001a))))) (q (q (q (q (w 0x3840b3896d045a 0x195c10c8cb68003 0xc8c0dc822f1d62 0x24544b084a3091a) (w 0x5944ab81c1125a 0x255c263916b11ea 0x147c851883912da 0x131c49e892d0a1a)) (q (w 0x21640818001097e 0x6c4ab856510ee 0x8b4070816712da 0x12fc1ac89868003) (w 0x25cc290893d08ea 0x1594000897505ca 0x21dc00d89570a06 0x5644d3400181c2))) (q (q (w 0x1594229403b8266 0x31c449e412d8996 0xd1a0b3c0f30222 0x23d419582610ed2) (w 0x132c49e89e10433 0x8b6096856512da 0xdcc3fb860b1061 0x20e41758c470ede)) (q (w 0x173c216904f125a 0x132c48a81bf0b32 0x25b4807916b11ea 0x143428f803b0996) (w 0x4b40b38565045a 0x443b85030cea 0xee00d80e112ae 0x21dc01d822712e5)))) (q (q (q (w 0x31c007403b81c2 0x106c466845f08b2 0x89e00690e282cf 0x24f44c38b710769) (w 0x25d411389730a42 0x21dc00084cb0076 0x140c00d80e112ae 0x6e0fe88548003)) (q (w 0xdaa01dc00d0e69 0x158440340e1805e 0xe142aa42278ab6 0xdae1da8dfe86b3) (w 0x28d21b7c4fb1259 0x1fdc6c4874307ba 0x198c33285e514ba 0x2b7c3e587d10c7e))) (q (q (w 0x10f45778db91586 0xdce48a8961125a 0xee6237846d1e15 0xf761b380771805) (w 0x3fb220dca771b79 0x5d412b830301ce 0x1ac0d1834d1bea 0x21dc073c103068e)) (q (w 0x1dcc38487510e32 0x10f4211caef0fae 0x24544ab892d12da 0x1fe222cc00112c2) (w 0x12400f87ad0ea2 0x5d46fb828304f6 0x1c04219834d02de 0x303444685890ed6))))))) (q (q (q (q (q (q (w 0x40c0ad893d153a 0x216448a89610002 0x216422c887712da 0x32cc395401f92ae) (w 0x3efc88144599912 0x1f5c03583470b06 0x1c1c3848a3d0ee2 0x15140e7445b8e02)) (q (w 0x14fc3eb89730b06 0x3400087010e12 0x117e168801e839f 0x1f5c2c180fd0b11) (w 0x1c1c384899b0ee2 0x116c4ba40fd8e02 0x24b40408175039e 0x117c48a89610002))) (q (q (w 0x21640818957003e 0x1c020e7c87702b6 0x11b656a845b981a 0x216400085bf0216) (w 0x7c0e7893d08be 0x73e0818b38803f 0xb8a22fc6e110ed 0x8bc758865700ba)) (q (w 0x270c807800e80bb 0x34118446f898e 0x12360068af68463 0x10ea19bc00d066d) (w 0x34617443b801a 0xf5e00683d6894b 0x1e7a266c00d19e5 0x3419a44ed801a)))) (q (q (q (w 0x128600684a0866b 0x93a27cc00d111d 0x34187424f801a 0x13fe00690fc861f) (w 0x441a288c00d1a75 0x341384555801a 0x156e006901e84e3 0x28322afc00d2209)) (q (w 0x34247456d801a 0x15ce00687b4891f 0x42022c8c00d0c49 0x3420a4597801a) (w 0xb5600682d4882b 0x3aea043c00d010d 0x3412245a7801a 0x109e0068426848b))) (q (q (w 0x24f2006c00d0c4d 0x7c1958ef5077a 0x29221dec29f10b2 0x1d243a7813914ae) (w 0x91449e84070c9a 0xa7c1de89750d3e 0x40c00f89610002 0x24321dec87710b2)) (q (w 0x17166388a2d1272 0x9ec3fc8a450ab1 0x1dac6d1834d0506 0xa4c06d4559981a) (w 0x10a419b841d0b1e 0x3ea412282e5084e 0x32344ba85631c82 0x1a403880770ab2))))) (q (q (q (q (w 0x1c040b781750266 0x23d42e2893d181a 0x24544b08001077a 0x40c4b6892d003e) (w 0xc12122c87710b2 0x29e4179823f0006 0x1bac387871d1e4a 0x9ec181873d0e72)) (q (w 0x69c111834d068e 0x348c37d876b0346 0x9144b98b910dba 0x40c4b689610002) (w 0xe168887710b2 0x7c4b0909101c5 0x11b449e40e390ee 0x25b40be88f4847f))) (q (q (w 0x25d42b2845319b6 0x11d434f8a2d0a6a 0xd6a122c01f097e 0x4cc29981cf2152) (w 0x25b44ba898702ce 0x9144b986a301c6 0x21dc081823f097e 0xc040801f0002)) (q (w 0x13ec001c859125a 0xa41f68b0e81c7 0xd1c0d181a70606 0xa2c13d876b0df6) (w 0x202416f8b7f1722 0x25cc4b0896d1a46 0xfb46b0857a8053 0xb0c01384890c8e)))) (q (q (q (w 0x69c4e68de91dba 0x29744ed8a3d13fe 0x258462387690ed6 0x21dc4b680e30742) (w 0xc255893d0216 0x16fc0008859003e 0x45842eb40038006 0x7e23a8dff1cc6)) (q (w 0x6e2071cd690931 0x178c348416780ba 0x31fc33d867f035e 0x1d443ed88171de2) (w 0x245447a864d16fe 0x162454e893c839f 0x5a400084a31dce 0xbac10c423f8006))) (q (q (w 0x86621e823f0006 0x8fe0018ddb1279 0x8fc122ca9d0b11 0x25b44ab843d0002) (w 0x255c496821912ea 0x4456887712da 0x255c4b6892d087a 0x9cc0c681ba8433)) (q (w 0x54c2bb86ab0346 0x1d3c33583230df6 0x19340148aed12ea 0x56c49e81110722) (w 0xc00084a3053e 0xa417588f48053 0x68e00188770432 0x274c49e86471bd1)))))) (q (q (q (q (q (w 0x29ec19189730ada 0x56426786050766 0x188a0ddca5d0006 0x15dc19f89bb0c9e) (w 0x6ec4ba823f899e 0x1da43b58a3d1336 0x23d40d18287069a 0x255c43b896d0052)) (q (w 0x8b2014c0030432 0x1d1c326893d0a6a 0x21dc325826112e6 0xc01484cb12da) (w 0xe041b181888347 0x3bc45f68c7f035e 0x16b44b9880105be 0x1d4452e876b102e))) (q (q (w 0x24f43268747147a 0xc48a80011bb6 0x68c4ba896d125a 0xa0c4c8770052) (w 0x68e0c488f505d6 0x59a0c4c18911e9 0x56480781bf1d36 0x3a7411784cb1e22)) (q (w 0xa40d180030aca 0x4448b541898312 0x27120d1c4ab127a 0xc0d189750356) (w 0xa40c484ab053e 0x1c8472841a390ee 0x6ee00184cb0aca 0x2f042a281bf0685)))) (q (q (q (w 0x514330880b137a 0x1a4c0dd89730d82 0x6ee00184cb12da 0x6ec4ba823f09f5) (w 0x115c4e184ab127a 0x23d4001815908de 0x21dc01481890346 0x243a0c4c2d10053)) (q (w 0x191437a85b7070a 0x122c56c836706c6 0x1d543ed874f14ae 0x44414f8c0d0c9a) (w 0x3ec08686f88347 0x265c8b581bb853e 0x233c54887690406 0x128c22c89750656))) (q (q (w 0xa40018169122a 0x25d210cc877053e 0x2584848823f9bb6 0x8644b942618006) (w 0x68a10cc87704c2 0x86449e818903fa 0x21dc49689610002 0x14d411689748433)) (q (w 0xc26580290b82 0x6ec6de422d88fe 0x205c101875d0ea2 0xa7c1958adb150a) (w 0x1c840df8c008377 0x132c01486bd025a 0x1adc0bb8418825b 0x8b44b981bb12ea))))) (q (q (q (q (w 0x245400084a308ea 0x132c014887702d2 0x5de001821912ae 0x25d44cb85630c21) (w 0x24f4326820b0e8e 0x255c265818902ee 0x5de43b80030432 0x3b9c23a82f101c5)) (q (w 0x38e251800302d2 0x20e465b81bd139d 0x35e421f8e630646 0x38a443b892d162a) (w 0x25cc2a28d9b00be 0x5a47738dff01c6 0x27840ac84750946 0x5dc47a80030ef2))) (q (q (w 0x17e4ab8003047e 0x160c86d876b0dd9 0x44454e8c0d048a 0x24544b0897505a2) (w 0x23d4328892d127a 0x255c000802902ee 0x25ca071c87700be 0x24f407181598dc2)) (q (w 0x4b402fc87700be 0x12cc02f40038006 0x24f4001815880bf 0x21dc0bb88f500be) (w 0xc2df80288007 0x1d4438c80e68007 0x17e05d80028053 0x20442683d3171d)))) (q (q (q (w 0x38e426893b1242 0x39e085828706a5 0x1bb2096c16502cd 0x1e9c0ba842f16c2) (w 0x59e3c1848a82b3 0x27fc52e8bb50909 0x5d41d187010dfe 0xee46514177923e)) (q (w 0x1c144ff8787090a 0x59e04081670e02 0xe8c0ff8ce70b71 0x626218848b1492) (w 0xb520ddc5fb0a21 0x373449d42038aee 0x5de0bb81668417 0x20410cc45b02e9))) (q (q (w 0x82e105822d8216 0x180c3b98a3b16cd 0x8fe2c48d8f0fae 0x23cc0b383a318c1) (w 0x12143228df912ba 0x1c0437f89ff14ba 0x9860408175123e 0x21aa069cb9301a5)) (q (w 0xa16fc92b1fae 0x164c1a342e58cba 0x1f343b986dd1156 0xbc669185890fae) (w 0x1f5c58f83950b01 0x10f438287090f0e 0x459c22583d685e7 0x127468091611ad2)))))))) (q (q (q (q (q (q (q (w 0x4cc0b880f31752 0x11d404082f3003e 0x10f40408b488607 0xc0c071c0e30216) (w 0x8f6356823c8607 0x244404081591a31 0x2da44b8847512ba 0xc16063823c82b3)) (q (w 0x566181820b02b2 0x151458f8aa70b01 0x10f46cd8c6f0702 0x1514712815c8417) (w 0x2ea424e836119a2 0x82c099817101e6 0x11d421e808105e6 0x244428340e381c6))) (q (q (w 0x5d20aec47f12ba 0x25bc488808101fa 0xec459f8c7481fb 0x264470083810266) (w 0x3cc24e83611cda 0x5744b880c701fa 0x3fec23a896f0102 0x7a071c15901c6)) (q (w 0xd5400740fd82ca 0x31c23a8d9b1c02 0x215c21e80d282b3 0xc000805f01c6) (w 0x101c85f40d385ca 0x1f7c6438fe881c7 0x2db48b087590aea 0xb9400f81330122)))) (q (q (q (w 0x24ac001860500be 0x3f4473415d81a6 0x3f606982e502ba 0x181407e80e71241) (w 0x249c47d884b0002 0x39e02f80d31256 0x31c11e82df1241 0xc00080e71262)) (q (w 0x17c069884b05ca 0x3f63dd8ada81cf 0x576497892b1262 0x399459082d711cd) (w 0x22ac5d48c7f056e 0x3dc08389971336 0x1a8c3b4876b01e6 0x5640998d23188e))) (q (q (w 0x24ac425892711f6 0x24820acc15d125e 0x39c49781590f56 0x4069884b00be) (w 0x19fa069c2e50006 0x205c6a48d89217e 0x1d4431f87550fb6 0xa7c6de841b0dba)) (q (w 0x5665bb8b0901cf 0x244677857715c9 0x1eac4a040918006 0x5c63d588e882bb) (w 0xc540048d690841 0x23b40b28c6f1b0e 0x11d44aa895b02fa 0x14d411384fe8417))))) (q (q (q (q (w 0x82c40282b7945a 0x6c8b2420b88ea 0x6e4a88907053e 0xc540318a01078d) (w 0x5941918d9b18de 0x6c47682871a6a 0x82c80e895512b6 0x89c299800e8037)) (q (w 0x2ddc4b842278ac2 0x416784df02b2 0x2194081808a82b3 0xb5e26f88f311f2) (w 0x7641ab875103cd 0x19ec53c87db102e 0xb5a0f3c6610dba 0xe040ac80610966))) (q (q (w 0x6c15982271446 0x4251820b203a 0x17c00180d305ca 0x1d745b688448037) (w 0x19ec5d488171cca 0x4074045866101e6 0x288c29a81330702 0x211c113855f18de)) (q (w 0xacc428885710a6 0x400d885110ba 0xc02f80d305ca 0x20458587ac8037) (w 0x16ec1ae87f082b3 0x62432486410c8a 0x18141438159090a 0x21a44a8895b12aa)))) (q (q (q (w 0xb3c17c4159926a 0x128c6d683cc8313 0x82e08581030d76 0x1dac52e8a3d06e1) (w 0x82c84f42d78ed2 0x21ea105c0030c0a 0x24744a0810b063e 0x128c0c480610416)) (q (w 0x24ec08582188313 0x6c0ac80810312 0x417280d300be 0x2040bb817482b3) (w 0x5c6325817082ef 0xb3c0308f1903cd 0x5760ae84a302e2 0x40740ae87ab1275))) (q (q (w 0x17c069800102b2 0x311a0acc01b0006 0x38dc2cf81c1212a 0xae429b81650976) (w 0x214415986bb0aca 0x34c0be88450c0a 0x215c001805f05ca 0x40747e681e682bb)) (q (w 0x215c42e884d02ba 0x400d815910a6 0x6e001805f01a6 0x24940be84b311cd) (w 0x17aa0acc92b1262 0x18b41f386471ac2 0x69c6f48fc90b76 0x276c51e87f70e8a)))))) (q (q (q (q (q (w 0x1dac3b78a5d137a 0x42c3028c470ed2 0x212c33a886b050e 0x24c40ac89211256) (w 0x6c000805f01a6 0xc8c2b28d6a82bb 0x24bc36e8d350fb6 0x5f414388e702ba)) (q (w 0x18140ac89210216 0x212c492892b1262 0x34c17280010036 0x8b449a401b80be) (w 0x56642880c7047a 0xb9402f801b0122 0x24600180d30002 0x407404887ab1269))) (q (q (w 0xc000885102b2 0x6c02f80d305ca 0x168c10382f88123 0x24920acc5630d6a) (w 0x17c00d81590122 0x6e00182e501a6 0x382c07982d31b79 0x37fc00a8381192e)) (q (w 0x36146cd8c6f003e 0x13440be81531da6 0x334637401588ea 0x54c52e89bd1b36) (w 0x134447c87990fe2 0x21ea00ac01505de 0x10f40be8941048a 0xce467e4091802a)))) (q (q (q (w 0x1cc2c090db169e 0x26f45528a070262 0x1fd43fd89ff14ba 0x10f43cc87f30fe2) (w 0x184546824510f6 0x128c21e80150122 0x560b4884709a2 0x5600a843912b5)) (q (w 0x54c2b281bf075d 0x2ffc7948e3680e7 0x1aec048c1bf1002 0x17441d740cd89a2) (w 0x13440a98565037e 0x34e001801b00be 0x32a066c2b30199 0x34c70b80cd01fa))) (q (q (w 0xc00d805f002a 0x27cc7de40158002 0xc00d801512e2 0x7240a4401580be) (w 0x13440a98577019b 0x408c04c886481a7 0x2a3421e8eb9048a 0x34c0d880d31bb6)) (q (w 0x186c0bd842681a7 0x261c0bd849681fb 0x2f7a098c6b50ac6 0x1dac4cd867b0cbe) (w 0x3f406581311e5a 0x158c35a85a30646 0x21d2065c4d101a6 0x7f46ed893b0346))))) (q (q (q (q (w 0xbbc479895512ba 0x1ad404840cb8196 0x400a80c70196 0x17c001801b09a2) (w 0x24c40be902c8003 0x54c06640159256 0x1a4c49584d11a06 0x400a82ef11ce)) (q (w 0x6001801b00be 0x560a289f50c99 0x600085c30005 0x29744de81cd1ad5) (w 0x16f4000401b8c0a 0x42e44b640018006 0x4496894b12ea 0xb8429681b88007))) (q (q (w 0xf8c862895280bf 0x154c55140cb87de 0x3bbc29240cd871a 0x1d8406584ef0aa6) (w 0x245449690b9070e 0x18144a582bf12c2 0x44b98dfd02b6 0xa844e540d392ea)) (q (w 0x283c6d140fd8206 0x1d7c29380fd81fa 0x51629188768263 0x2454277854d0262) (w 0x252c4ba896d12c2 0x368a0acc001125a 0x1d7c098843d1416 0x4c428788768263)))) (q (q (q (w 0x258448a8159028a 0x25d40698859125a 0x11ec43b413192da 0x252c4ba86610262) (w 0x4c64b680d30002 0x3eaa0a2c6750065 0x3e4437e81dd0f62 0xb0c16d82a31a6a)) (q (w 0x42c2018edd057a 0x142c1e7875f08d6 0xe840a2893d0a3a 0x25d44b089150262) (w 0x34c42c80011296 0x328c7f9413192da 0x12bc254804f0c92 0x24b41c18431082e))) (q (q (w 0x13e000894b122a 0xb0c254802f1f75 0x42c2358985186e 0x2bfc0278033127a) (w 0x20844cd87b3154a 0x2bc69b881d103e 0xf0c1e4860b0aa6 0x34c33a86610262)) (q (w 0x25b442c8961122a 0xce000894b12ea 0x21dc027c75f01f9 0x216449687610aa6) (w 0x25d4000894b12da 0x3cea069c91512c2 0x29743c487f12006 0x2e6207ec4370fc2))))))) (q (q (q (q (q (q (w 0x4dc3a782050e0e 0x40c86982bd0276 0x44a5891510ee 0xcb4576413190b2) (w 0xfcc43b81310206 0x252c42c896d125a 0x6a43fa41318002 0x4c40acc2870b76)) (q (w 0x3f42dc85b30c8e 0xafc48a80d3086e 0x25d449683870c0a 0x44a5885912da) (w 0x4c65ec8dd481a7 0x25cc6fe815b01a5 0x1d8404440d38002 0x25cc6fe80d30aa2))) (q (q (w 0x44a5897512da 0x514578893c8113 0x44a5881109ea 0xbfc125872481a7) (w 0x1d1482a8c170c8e 0x258449686050336 0x1fdc52e875112da 0x202c4de84f71026)) (q (w 0x205c3ae8e5b0ee6 0x2164044803315b6 0x34c000894b12ea 0x25d4019808915b6) (w 0xe470d403390b2 0x11ac61488768113 0x516869887681a7 0x216447a813d125a)))) (q (q (q (w 0x5760ad80011296 0x5c600089731bfa 0x41c07b906518a1 0x3cbc3dc87d70fc6) (w 0x23d409e81710056 0x252c4b68961122a 0x1f2a015c8590002 0x3c8480b8727000a)) (q (w 0x1dc7138f7b0daa 0x146409d8137169a 0x3a9c21e810321a6 0x180c0654077870e) (w 0x151c2a58b790a56 0xfa434b40cb8a8a 0x32c2c381630f96 0xb3c4b0891500ee))) (q (q (w 0x252c1c3843d08fe 0x108c4b9866b0002 0x25b421e8961122a 0xc4c0b740cb925a) (w 0x290c1e780712076 0x3de1c38763101a 0xf3c713903b0959 0xe1c3b1854b1e42)) (q (w 0x5ac3238df0820f 0x161c5558f690fae 0x3dc09d8137020e 0xe1c75380cb1b72) (w 0x258448a892d087a 0x25b416780011296 0x25c21987168197 0x32e0ad80ca812f))))) (q (q (q (q (w 0x32c49e8f55057d 0x2164000894b0056 0x5144a5402b8066 0x1662065c92d0002) (w 0x19c41df88030072 0x70462e905d225a 0xcfc06581330ad6 0xe1c165803302ba)) (q (w 0x25b4000894b125a 0x56c015895710b2 0xce371834c8057 0xac49e9079057d) (w 0xb44015c0011296 0x1d4401f85b68073 0x30343d686470fb6 0x42c290844d1852))) (q (q (w 0x25e201fc2bf08d6 0x1bfc51e8993139a 0x3e444c440cb8e02 0x32643eb87cb0e2a) (w 0x32c0ba8b6b1c4e 0x4dc09d81030a9a 0x34e486f40f7a1a6 0x3dc4ba81078d5e)) (q (w 0xac4b089151bfa 0x24b4869813d11ea 0x42e000894b10b2 0x389c68a8d1d1e41) (w 0xc4c29f81750f9a 0x434c09b810b12e6 0x252c4b089150206 0x21dc42c8001125a)))) (q (q (q (w 0x644064410b92ae 0x1544193870f0daa 0x3b7c03589751f22 0x1c1c47a8a3d0ee2) (w 0x4f409d81370e02 0x40c8698a6319ca 0x252c4968961122a 0x15146ec8839191a)) (q (w 0x42c0008dfd0a6a 0x25cc43b88590056 0x264c4e684a8828b 0x57638086ff147a) (w 0x2efc30f83e517b1 0x118c1af82971bb2 0x5d441c80690382 0x23d476f815d14c6))) (q (q (w 0x21dc08190d3027a 0x1af46fe853510b2 0x25cc1c3802b0216 0x51449680011296) (w 0x40c0ae817482c7 0x2164000894b10ee 0xe1c0a281630102 0x2164000892d1296)) (q (w 0x13dc0358a64828b 0x266c2a8855315b6 0x1c1c3b886ff137a 0x1c0451e81031b9e) (w 0x21dc081817500d7 0x44a58961122a 0x24b401c8081028a 0x2f8c33c414590b2)))))) (q (q (q (q (q (w 0x30c20aec66115b6 0x3d643c385f11196 0x75c47a87050ab6 0x40c7ad808f02ea) (w 0x1514000894b10ee 0x216449680390102 0xac0a289750d6e 0x32c0ba402b8216)) (q (w 0x24b44a588770206 0xae01588590002 0x24b401580810071 0x3572015c11910b2) (w 0xe628d8a7b133a 0x10f42c088c91739 0x42e0ca8e6c8197 0xa08cc3871555))) (q (q (w 0x282c467400385a2 0x4343338f04828b 0x45ac1d28737086a 0xcac2a688cf028a) (w 0x5165378141027e 0x258448a892d10ee 0x56c00089751296 0x58e00089731bfa)) (q (w 0x36f415d814107e1 0x209402a875114de 0xcac0b18bc71af2 0x15340158169053e) (w 0x58e000894b12ea 0x5ae2a68f51068d 0x2fc091c11d0245 0x76c666890082e3)))) (q (q (q (w 0x11cc0a186f70dae 0xeec4bc81ff0c92 0x5a44b089931ec2 0xc9c0b1854d0056) (w 0x252c496800302d6 0xf3a0a1c9750002 0xf647df8c5711c2 0x127a0b1c7690f96)) (q (w 0x50c0b1410b8216 0x24b44ba8961122a 0xe00180011296 0x21da0a1c0930751) (w 0x421c06740038006 0xc000894b12ea 0x38479d400390ee 0xb0c7df8f210eea))) (q (q (w 0x1dc451e8aa5140e 0xa2c1a6876b0eda 0x44a58961122a 0x1f5a067c92d087e) (w 0x32cc4428def22b2 0x38635785550a06 0x3c84068806d0d9d 0x281c8498fbf033a)) (q (w 0x4343b787710dde 0xa2c067834d01f6 0x258448a80e112da 0x11fc000894b0006) (w 0x1b6496843f0a8a 0x22ac1a3810d0f39 0x1f5c3e687730dba 0x146c2e588850502))))) (q (q (q (q (w 0x23d44b0806d12e6 0x1442036c92d087e 0x2fc1fc81b90526 0x6f482e40cf837a) (w 0x1141bc846481a3 0x14ec05881e50086 0x144406840438526 0x19ac04f81bd0086)) (q (w 0x20e400e80cf0246 0x15f4001854500da 0x252c49680bd127a 0x42a021c02b0002) (w 0x6f419881b51966 0x139c1d640d188f2 0x127c3678361021a 0x16247df85031e42))) (q (q (w 0x1dc451e8aa5140e 0x504253876b0eda 0x3441918e0f068e 0x10c48b80df08f2) (w 0x25b421e80cf0246 0x15f40018961122a 0xac00e8545053e 0x2f449e806d1072)) (q (w 0x44a5892d11ea 0x10e0188cc2803b 0x32cc2d38455018a 0xa5c3578d390aaa) (w 0x6f42a28003003a 0x2f449e806d1072 0x7601580011296 0x33e28d843d05e1)))) (q (q (q (w 0x2b7a068c0b30a79 0x79421682530bc2 0x8c2085c53b0162 0x6d440180c3032e) (w 0x58e0de83310372 0x1aaa0b5c4551fb1 0x200c33884a50c6a 0x344085851102d6)) (q (w 0x25cc28d809f037a 0x1c4c1a340d1852e 0x2a4191818d034a 0x2fc23481b90366) (w 0x200c05a853c8153 0x30c0c981950462 0x6f419881b9036a 0x28f478e40b5813e))) (q (q (w 0xd1c11981410ed6 0x2d419185111c1e 0x4134054841f01be 0x33c4b6829701a2) (w 0x744b9831d0a36 0x15140368839037a 0xc0158961122a 0x23d405e893d053e)) (q (w 0x76000894b125a 0x3c940c88509034d 0x434064871d0586 0xc9414186d50e72) (w 0x1bcc1c4870f0652 0x264c7f08347069a 0x1f2c3b987510e32 0x10f42c387d70f9a))))))))) (q (q (q (q (q (q (q (q (w 0x2b8c1918dee80db 0x34a42aa85031966 0x3c72054c6af1a72 0x4fc0a082350ea2) (w 0x36446828bf30fae 0x2a44b9851b1a2a 0x245400e806d12da 0x24f414f800312c2)) (q (w 0x252c49688f5017a 0x764738401d8002 0x2aec5038fbf189e 0x1db43b885cb0066) (w 0x2d621e8c47050e 0x115406282950085 0x20e465981bd0b4e 0x1abc69c80e10aaa))) (q (q (w 0x83400e4043927a 0x25cc73c8efc803b 0xa1c3b785cb0fee 0x2de2064c43d188e) (w 0x1234059845d0c72 0x6e4061855b02c6 0x24c19f8151037a 0x12c31b8b5c8167)) (q (w 0xa54058819901ba 0x2c04980b3044a 0xcfc0a881bd036a 0xac402f8e6e8017) (w 0x6e405f800b083e 0x146c75c8839037a 0x3244b6804312e6 0xbac05e8151067e)))) (q (q (q (w 0x24b40158003003a 0x334a005c0011296 0x3414332825704fa 0x25cc28d8eab15c6) (w 0x1514385896d0152 0xbac05e893d0016 0xac4b0801d059e 0x252c49680030d26)) (q (w 0x2e1c4f540038002 0xc43b400b8a36 0x1994574400382b6 0x763af8a351fd6) (w 0x10e1a68a93029d 0x9ec025cfa30e71 0x2b046828d910cca 0x5c406d40939a46))) (q (q (w 0x2a60a881bd0316 0xc49e845f057d 0x119a001c0011296 0x16844548e0d209e) (w 0x42444b940b38a6a 0x6fc4b0812f0166 0xc4ab84d710ee 0xfac76a40c98056)) (q (w 0x16642168f3b0c56 0x15442a987810fe2 0x92430290390a8a 0x32436086750a6a) (w 0x24b407f893d09ae 0x25b40b48961122a 0xac000894b037e 0x25d4195800312ae))))) (q (q (q (q (w 0x255c0aa802a8193 0x5415f40cf8006 0x25d406480cf127a 0x21dc47a80011296) (w 0x3260868042802b 0xa2c1918aed1a46 0x25cc41c84071c96 0x2cc82788030a06)) (q (w 0x4bc1a1859b14d2 0x25b414f8961122a 0x24f426b856b037e 0x255c000894b017a) (w 0x1962059c02b0006 0x140424c80ef0b4a 0x20e41df867108ee 0x36f451e876b0446))) (q (q (w 0x166447a818b01e6 0x2dc482681bf0ad6 0xac001895709ae 0x2340c08e3c819f) (w 0xc4ab84d7019e 0x194c593408d8056 0x7ac022849d1146 0x33e0c5904d06fa)) (q (w 0x1dac021810d0db9 0x20e414582231a46 0x75409180cf013e 0x234281912d080e) (w 0x6fc4b68961122a 0x252c05e893d09ae 0x2cc35889730056 0x5447a800110ee)))) (q (q (q (w 0x5627d800312ae 0x19ea021c1551279 0x4bc84c408d81c6 0x135c35b8de31aa6) (w 0x42444ba409f837e 0x25847878973013e 0xc4ab801511ea 0xafa00ac8770056)) (q (w 0x252c00a893d01a6 0xbac47a829f0002 0xe1c08a40158056 0x33e10680148167) (w 0xc4ab81bf0055 0x120c86190ba81a3 0xe1c23587bf1226 0x36e17e801481a7))) (q (q (w 0x166c2d0855d077d 0x9bc0d7875e81bf 0x204c3d48821207e 0x2f449e40e18ede) (w 0xac000894b09ae 0x352071c00312ae 0x2b6c612850f0a46 0x26f44cd8abb09a6)) (q (w 0x391c3b4876b0eda 0x25cc33082851746 0x245405e893d1e12 0xc4ab802b12c2) (w 0x44a580db0c42 0x1fc43b897501a2 0x35641c892d002a 0x4740a1863b0151)))))) (q (q (q (q (q (w 0x36c2318bc3019e 0x22400189570056 0x35423180e30262 0x21dc001895701b6) (w 0x10ac3018c2c8153 0x202c1ce8323137a 0x7542b48c5d018a 0x2a4281912d15b6)) (q (w 0x24f4784897302a2 0x344000894b017a 0x354231887712ea 0xc4ab80cf01b6) (w 0x2241c740a98056 0x7fc0fc87f901e6 0x393c10a81d903b6 0x135c51e8abb119a))) (q (q (w 0xd3449e876b0eda 0x252c4b08915017a 0xc4ab802b0002 0xa14496807f01b6) (w 0x34643b80a9002a 0x2fa414e81f52085 0x37f206acb1301ca 0x27c01540e38a6a)) (q (w 0xc4ab80a901b6 0x24f408880d481cb 0x140c071897301ca 0x44a5828501a2) (w 0x21dc067800312ae 0x34649680150152 0x312a06ac1071bf9 0x1adc26b8d5319f2)))) (q (q (q (w 0x15ac55e40e58386 0x2fa432387db0266 0x4442908b13181a 0x34441c80e5127a) (w 0x255c015894b070e 0x25cc43b892d0006 0x33c06d80a901aa 0x5546fe40a98002)) (q (w 0x166c068c6c1019f 0x2a42708001037e 0x35600189570056 0x2f6422b80d10b41) (w 0x2a42708001037e 0x35400189570056 0x205c3b98ba281a3 0x38c4b986610cf6))) (q (q (w 0x5400080d10a06 0x20e44ba800312ae 0x3442df80a881a3 0x2a400080ce81a3) (w 0x33e015800312ae 0xd841e083810115 0x14845c88a570912 0x55449e846b0222)) (q (w 0x245443b80cf12e6 0x25d4270801512c2 0x255c23080011296 0xac06880a10006) (w 0x2a42df896d0152 0x25cc40480428117 0xe840b481bf0616 0xc4ab802b0152))))) (q (q (q (q (w 0x544b682890116 0x73a021c8771072 0x1dac796832304d6 0x140c0aa893d16fe) (w 0x25b400a856b14a6 0x70c185897310ee 0xe8404589570086 0xac0b480030152)) (q (w 0x255c01580a9089e 0x2b0a001c08b0006 0x2ec00140158a36 0x21ec85c886a8057) (w 0x42e4425404390ea 0xe4491408b90ae 0xe64a4894f10de 0x45ac47780f711cd))) (q (q (w 0x2112050c4df0206 0x284429884b028a 0x4f486940a189be 0x217449888f90153) (w 0x23b2050c0430142 0x2554492895b07e6 0x408980a10bee 0x257407b40a18006)) (q (w 0x2ea067d0b91222 0x23ec493892b015a 0x3cf409b813b019e 0x22e045854d0206) (w 0x1f5c3b987090051 0x33e84f80ba8053 0x442c4b880cb1261 0x401c80430a36)))) (q (q (q (w 0x248c21e801481a3 0x1534330894910de 0xe64a7894d0072 0x153406884fd12dd) (w 0x2ea068c0010072 0xe1c28d8c8f0102 0x21744b8893112ee 0x401c804301a2)) (q (w 0x5147de40398006 0x2d405d40d192ba 0x10a06ac5470a96 0xc00081130116) (w 0x1dc0148aee8117 0x10f405082cf0053 0x24744b489711262 0x44c021808b10ba))) (q (q (w 0x3dca03bc0030002 0x33a045cdc5027a 0x17dc4aa80a18206 0x21c40018001124a) (w 0xe403bc077019f 0x191c5cc8e868073 0x4ec21b80fd02b2 0x1ac05789cb026e)) (q (w 0x241c04590d3009e 0x15441c3860512a2 0x40743b084870aa6 0x24944ad894310e2) (w 0x1dc01c85f712aa 0xda01cc0030002 0xc06880012172 0x401b8169108e))))))) (q (q (q (q (q (q (w 0x5a442380d4809f 0x1dc385806c80ef 0x385c4b48169108e 0xc021804f12e2) (w 0xbda021c001006e 0x24c4816800302fa 0x45c00180431256 0xe60008039006e)) (q (w 0x264c52e8aa50dd1 0x1f2c3e782870516 0x140c04585891b1e 0x10f476885970c06) (w 0x3e7c0364043870e 0x161c09e87cb10a6 0x137c0218545172a 0xa44224043887a))) (q (q (w 0x137c21e804311de 0x10e05488f28053 0xc089802910ae 0x41a48b040298002) (w 0x28ca027c33f007a 0xa1c041406d8d5a 0xc8c62486e70692 0x945b386d90d96)) (q (w 0x11c423989cd0c06 0x1fdc4bc8f6b1e76 0x1d444c98a5d154a 0x1f3c3e880490ee6) (w 0x25c55587d70f96 0x1b42c388e3172a 0x1ab4089843d070e 0xe401480010006)))) (q (q (q (w 0x15e48b0803c80db 0x1b4027893a80ef 0x14c01c86ad0052 0xa600080030226) (w 0x15143e58b3b0b2d 0x19ac3568b951886 0xcfc03b406d870e 0x1b409e88651fbe)) (q (w 0x21d489d86ad0d26 0xc00081131076 0x239a014c0390052 0x21ac4908f39009e) (w 0xe435680291096 0xc000811300a6 0x180c74682f68053 0x13e6858ed10646))) (q (q (w 0x13c2a2870b05ed 0x13e00180290072 0x8ac19185df068d 0xe402788f305ee) (w 0xa417780030052 0x71c17b404f8006 0xbbc02788e71256 0xa600180390052)) (q (w 0x255449280a110e1 0xc00080290bee 0x10f40c388d68053 0x252401b8c73129a) (w 0x152c05a404f8002 0x137c015870b0a8e 0x12a036c029009e 0x96c1948325021a))))) (q (q (q (q (w 0x2d641698b7d1b7a 0x302428d80bb03fa 0xa7c036895d12de 0xa402784df0002) (w 0x1d0c318404b8006 0x17942f182390fee 0x5456f87d10cca 0x32c2a3854b0b12)) (q (w 0x23cc47b843d0a36 0x137c027804b11de 0x2045a6404b8052 0x10f41c381030176) (w 0x1fdc12a85b480db 0x152c5b7874314ba 0x17942f187cb0fa2 0x1624065863f0cca))) (q (q (w 0x146c00a876315be 0xe1c036884710b6 0x14fc36f4015887a 0xc05d81030102) (w 0xc00a896f10ae 0x12c1778029009e 0x3e1c05d40158006 0x219475382ec8097)) (q (w 0xc000886f0096 0xbdc41d404f90ea 0x152c194840a80db 0xcc5be813f0282) (w 0x7f45ac870b033e 0x219c3b1806d050e 0x21e41c3843d10e6 0xbbc432406d853e)))) (q (q (q (w 0x21d4027883b00da 0xc000801510de 0x32435140158052 0x23ec2a580bb050e) (w 0x146c4958d23124e 0x1f34086853e809f 0x23ec0278d150126 0x24ac28d8923124e)) (q (w 0x24bc43580030002 0x27ea027c0150052 0x77c3b587cd102e 0x1a4c2a3854b0a7e) (w 0x24ac28d892711f6 0x9c003406d8206 0x1c6438682c1034e 0x4dc09d81910ea2))) (q (q (w 0x28c3eb86430cca 0x34541a78eab1b22 0x23ec425810300da 0xbbc28d80011246) (w 0x24bc435804f11ce 0xa401c8003002a 0x170c0014007819e 0x992003c007002b)) (q (w 0x14cc297402783b6 0xefc72e40298b42 0x13e35a84430073 0x3caa036c037109d) (w 0x1de30289bd20b2 0xe2041c55316dd 0x88c499883509aa 0x1dac35a84430a42)))))) (q (q (q (q (q (w 0x192c51e894f01ce 0x248c475901d1b7a 0x15f400180010226 0x14ba045c4df0206) (w 0x24e2cd85a11c1a 0x42dc0e084d50a6a 0x434c851813d105e 0xc35d80010206)) (q (w 0xcac01e8930812f 0x4f444f85350646 0x1aec04b88e71242 0x22c2be901d057e) (w 0x368a01ec003000e 0x1ac3238b6b0676 0x100c3b080ad1396 0x434c09d81370206))) (q (q (w 0x1ac02788f880d7 0x23bc474882f09aa 0x40c05e808f2146 0x239a035c00309be) (w 0x22c01e806b011e 0x24aa01ec103000e 0x401e89490086 0xac16b8c46807b)) (q (w 0x448189451246 0x1d2c60f40438206 0x1ae14386052032 0x24c4043d0cf010d) (w 0x30ac472840700d6 0x23ec49084d50a6a 0x28f43fb8fc9213e 0x1da43b5876f137a)))) (q (q (q (w 0xafc35d80bb188e 0x40c0b4857d203a 0xa021c0430006 0x373c1e2408b8142) (w 0x297451e8fc91396 0x143c29187690ed6 0xa1c3518c4700ea 0x22c47d89270056)) (q (w 0x3dc2021c1030086 0x3dec382877f0f0e 0x204013803f02ea 0x3024869813b0176) (w 0x24444ae89491256 0x4081803d0086 0x119a013c0070006 0x16844548e0d077e))) (q (q (w 0x14d44da817f0476 0xbe40bf8092807b 0x1aec26a8535136a 0x90c3358a20807f) (w 0x42dc88d817d09c6 0x407435d80bb007e 0x10e000857d0006 0x192c330847b11d1)) (q (w 0x271c042846680eb 0x110c2b58a691866 0x25040df84e30d6a 0x1d603a80bd109a) (w 0x29744de8edb17d5 0x2bec3b485e50bc6 0xc9c3308287188e 0x26a2042d0c1065a))))) (q (q (q (q (w 0x135409783bf0052 0x211c0424029837e 0x2dbc1928b7c8117 0x182433d86790a1e) (w 0x31847f1863f0c0e 0x43410787e3102e 0x67c4ca82bd01f6 0x232047c29f03fa)) (q (w 0x119c2818fe704f2 0xa44e3859b085a 0x13540df856b14d2 0x1fdc3b5899b0d6a) (w 0x9fc0ab408d8ede 0x29743b684410342 0x1dac4cd8a3d0ed2 0x26a2049c76f0fee))) (q (q (w 0x37c1df85330aae 0x25e35a84d50386 0x20bc049c0931745 0x211447c8443012e) (w 0x13541c3808b011e 0x1d41438f6f108e 0xc02186750176 0x4013806d000e)) (q (w 0x248401f82f68087 0xc2be901d057e 0x30cc0468ba2807f 0x271c1fb84671066) (w 0x15ac53480bb037e 0x192c49886b50886 0x212c4ec803f0cea 0x15f4001804311ce)))) (q (q (q (w 0x9c0368847000e 0x21c42e403f8002 0x28f43fb8fc900d6 0x1da43b5876f137a) (w 0x30ac4728407188e 0x135429a89b501e6 0x1aec1778f4b0176 0x211c2be901d057e)) (q (w 0x10e001800100da 0x209a035c3870109 0x110c04980398072 0xe1c26a885d0d6a) (w 0xa1c0018f6f00d6 0xbbc423800100da 0x403680bd1e96 0x10e021802b0006))) (q (q (w 0xfc02182ef1095 0xfe01380070006 0xafc35d803d1275 0xc271857d203a) (w 0x1fc66a8ba2807b 0x7f401488371842 0xa7c88f865b05ee 0xf433a80031256)) (q (w 0x9c036803f10ae 0x215c7de80070002 0x540018027007e 0x6a43b68c46804f) (w 0x21d414388670053 0x383440d403d90d6 0xa3c2d0859b10f6 0x1aec177817f0246)))))))) (q (q (q (q (w 0xf201fc9b509aa 0x2ec01f883b002a 0x407415f913b1b5a 0xc000886f0afa) (w 0x171a00ac027000e 0x6fc2b584e31866 0x21b41c3879b1076 0x229c796403d8d6a)) (q (w 0x2240468a69001e 0x1ad422180f305f2 0x170c0cf887b1b7a 0x44378865051e) (w 0x54015887310ce 0x1c26a802710ea 0x40640ae403f8006 0x13c43d40438822))) (q (q (w 0x204440f86730086 0x219c2be81a90eda 0x11fc43a828710e6 0xbbc41d404389aa) (w 0x21bc01f900d0086 0xac00a80070002 0xf201fc003004e 0x2194147887b0886)) (q (w 0x2dbc6e880e0807b 0xcb419384110aa2 0x10e14387612182 0x20a40e083bf14d5) (w 0x20ec3d583090a06 0x21ec35a844305de 0x21cc433803d0086 0x403443688750cea)))) (q (w 0x21bc00a802b007e 0xc0008007004e 0x1e089894c8003 0x3cec23980250d99) (w 0x1455289790e46 0x1243e587cf1326 0x10f41c38aab0b0e 0x165ca813d172a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966133),(1,2031669),(2,279803768798001336046269562905),(3,136903559970902),(5,4612122919274128392221),(6,1148557009375387700),(7,14631420108),(8,631424380373024951038085087284),(9,5030592245946530131917172032848006),(11,5192893616968319584908098972024982),(12,139103322218702),(13,1022603762376939033280256098417),(14,170158797699029966205144363584085859598365),(15,9335133483969287987350),(16,1531277205459083332),(17,32038858757267530294009865),(20,279800746114454363754859929625),(22,126035128885300009135308844),(24,62871669742819887916654734),(25,62129655382064),(26,136353737678900),(27,14362550358),(28,633902377437131870003760660496),(29,9408979025202901647575),(32,56494339984085082871243870443944869913),(37,1121444140870459417),(41,16979255381),(42,572010484829167671),(43,968391031362994228),(46,549710364585066542401754095657),(47,67102393575610480594133033),(48,7181353014),(49,896320791733747847),(50,14295834777),(51,117112150016204),(54,14362001432),(57,8302007728899733569689),(59,124826276911217266181849143),(62,18610672720312785016853357644136726537),(65,21104030014093391553518117065037660206),(68,123709353992340),(72,77379554472072916932034713),(74,1139532216055480524),(76,9408920459712222461993),(78,100067236438057),(79,9408956502805711593625),(82,572024230267772969),(83,7379382251952721133609),(89,26297088384462990667489288),(93,2039848),(96,539804728798110070748749037703),(99,1148538315999994056),(102,4686022496005011423311),(105,1416241615118155779031460240368406808806703110),(108,633901773380059437864664465460),(116,15827720793140509253657),(117,4686036006804564705367),(118,10268893316),(120,14161494171),(131,9408979024653212885175),(139,123155570753623),(140,3579091736498750955528),(141,84122639949876),(143,117107988783156),(144,84122639835188),(146,117108257234996),(147,117107988668468),(148,4169292957519708495897),(150,67103315989388005664358441),(151,9445746396066469290144),(161,1116976830026489993),(163,25994340335139282386731012),(164,27649777705),(165,3657474676673621053970172656489349105731518480),(166,1121514518138265747),(175,999917328065290387),(176,136349643087893),(177,614085362395664588840128135313),(179,5699619569722878047704562983444500),(182,391859900516638745),(187,272378848571587203816747114516),(188,1860056472676130857),(194,792320012448531250890679009321),(199,1270064574820999191),(212,1042371810314248613092720451609),(213,77078356133921526977732761),(214,12281348136),(219,328796860410282001),(221,140204713025727),(228,1022615549662051804130683838505),(229,968389374981496855),(232,572019279244222505),(233,1148554809278431447),(234,123708950913159),(240,1315079681179164676),(241,1315079681447600132),(244,11073388584),(246,11611185204),(247,138002468020357),(248,11074052148),(249,26297235958421627187961873),(253,1148536114761842854),(257,77078356174462170565370068),(260,95668719894569),(267,74960779792986060580134932),(269,6003756667390728781437967131664405),(270,42374274431802212618946742186733256729),(271,1945623764675502100),(273,21475762193),(275,1013432526336352469),(276,8302007728900404772999),(279,13423403151),(280,12483674284),(284,269902968419197943425664499761),(287,633902378469676594745653723184),(288,15385070972624821321740),(291,1148549861341847756),(292,9372062999807368347721),(295,9445872508950931685428),(296,20937876514619370264337436222872035348),(300,128461577598996833016102959),(302,1139534415213011140),(303,1012754948353606347544638758937),(304,4868228944370546489577826886557716),(307,2693472355283504406548),(311,114860497212371975625351241),(312,1153061709319749852),(313,16108085391),(326,8191282220214798237856),(332,136351656902697),(333,1080961229026328617),(340,12282388532),(341,77077913330979720786182196),(342,12013690932),(343,2576128492271235292016912531398676),(345,1121520016971981000),(346,4685981954812741754921),(347,9335174021313736646805),(351,8322211925),(354,12684927028),(355,12684795956),(356,11074183220),(358,846774597487591476),(360,1974312),(362,631425893781194101271981383892),(366,14942245541958624911366),(371,12282175540),(372,562996684611813388),(378,16711360564),(381,1148536116775272598),(382,136355549610025),(384,124830999840710011491115049),(386,631425893781194096873465094344),(387,1878070867561734170),(391,72846082598943822647009416),(392,968391028141760564),(395,139100906020916),(396,139100905906228),(397,16980295766),(400,508940846444650518),(409,1139543211977056444),(410,12819292332),(411,140200551833772),(416,959370085729984564),(418,9445818463005751959728),(423,68725987065947),(424,136343066148904),(428,105784551419033653416108103),(429,9408924968811555815614),(436,1459208065542299652),(437,74961370777936233856442500),(438,68727060832333),(439,16643588136),(441,9150485849212472533084),(445,76169041809058655732310041),(447,954875284611965077),(457,4169401049957139685396),(459,999917328870793351),(460,117661570236615),(461,113263121064070),(463,628948502212721891329805197374),(466,69827176415294),(467,34155733401252737667211269),(471,67103352950435645521920150),(474,1117010915356762244),(475,982999348172499781774869766169),(479,123709689569425),(485,64080447529064180840996889),(487,15053020595190753755202),(493,122113314174698170788184105),(494,3579051196402100281349),(495,572024230267830320),(496,2535563673064448545577523875225625),(505,4685981949313774182425),(506,328789163828781078),(510,13221855373),(511,9335115471768526487716),(514,2515298598248234991777954761556012),(516,1612476688926122063),(518,122112945239815046927032358),(519,9150665977803129298985),(520,4685981949314176983088),(522,968384434159108228),(527,9798992004),(530,1148536116573946009),(541,139100905914420),(545,1148554810285105371),(547,16711606324),(548,2271892347914856037619194541916176),(549,118761685901447),(550,1531271707766267929),(551,1148550411231764633),(567,1013428127350202518),(583,9408924968811555643564),(592,140204712927284),(600,77078245444445487419154622),(601,123709488275639),(602,33853944744784538091667500),(604,436896997912944648),(614,77380587633869974691758132),(620,4685864854624353722423),(621,102767844941436704780861492),(623,1491011),(626,119310501748822),(630,959376132037197876),(632,1531276106215890964),(633,3579091736499086499878),(636,1148557009912315956),(637,1646632),(639,9187478466036428349572),(642,1080947480969519125),(648,17114325164),(660,136904230830152),(663,77379554494590914934702240),(664,53174799185892145490108620017422770182),(673,9150269676980920000597),(685,9445881516150320717996),(691,123159664861280),(695,1012660644244325817838045700104),(696,140202699505868),(697,1153061708514386092),(709,38387564173822130957656089),(710,1153061708447277239),(712,66498890031595289398247476),(721,77380661294731738014613694),(728,59485488392382837494296002676308525102),(733,1657386792661942313),(740,1148550411231789246),(741,563003285104361501),(742,1022615853111032278675341434935),(748,571987391997419528),(749,4686036006804564549680),(755,423386195674996755),(756,1639371844329504812),(759,1878069770600488980),(762,1148557009912471759),(763,123159664394264),(774,5172633486053544296781800698724393),(775,572010484292198462),(777,13503584177088541343790),(779,1153061708514443439),(782,131957436039342),(783,139654017433774),(788,61150978808604284778293519625635684393),(791,1148557008301686989),(830,1711436585126035515),(832,16644644976),(835,42373706457515682444578006450188763177),(837,9408852905719624179783),(838,871608923743517169677666426905),(839,841888690619293825156612694021),(844,32038858757267530294009860),(845,122414069795498687861932036),(846,1000352277245615169952415031334),(848,16912449632),(852,8117549295362765340820),(860,1148538315932745878),(866,968391031631585332),(868,2804229396311381688324),(873,1751958533056086060),(874,1823994134176776196),(877,32039854998555396451901444),(882,1860056471401062438),(888,4685981954811802279998),(897,3449113),(899,3514649),(900,3547417),(901,508960090515644457),(904,3350811),(909,237503035220047),(918,1589797059492626440),(919,3481897),(921,3547433),(924,1783483730447679532),(926,1819512527466643500),(937,1139548159443697837),(939,990910129816936500),(942,3547447),(944,572019281391968329),(945,563003285842878534),(947,572024780023586854),(953,3547457),(958,3318097),(963,3481929),(968,14610298737421724516418),(972,13577375657531823169577),(987,138555176222792),(991,1535765960001511462),(993,1580821747216007212),(995,4612194984564613259293),(1001,3210062270084858322966),(1006,3449191),(1019,3481969),(1024,123709488152729),(1025,136354073264332),(1026,9335065929974743187604),(1048,1657386792661884945),(1054,1531277205459083284),(1088,1139548160853287132),(1090,1585320401322975249),(1092,1720444884026351671),(1094,1585329197751640141),(1097,140204713058492),(1101,563012083076792361),(1104,1062973770631782452),(1105,138554573168781),(1108,9445746396616225054880),(1127,21475876919),(1128,69288159443514898147943011749539758086),(1154,4686022494354066038822),(1163,136349240836228),(1165,1062973771168653364),(1201,1657386791655301168),(1205,571987392467378184),(1219,1148541614467752086),(1221,3468379737509561810952),(1225,3383639),(1227,3383607),(1228,2287643984011888607240),(1229,3416445),(1231,1261055728110739476),(1232,1720444884832100414),(1240,9408960997608574746814),(1242,1139547610023633044),(1244,138548733771828),(1245,1148536666665402521),(1246,3383679),(1256,1148557009912430812),(1258,119302649348120),(1259,119307280056392),(1260,119303454654488),(1261,3416349),(1263,1013430326977044532),(1267,262472306053458114634320543810),(1272,10268082216),(1277,7708187255893969360900892949757981),(1279,3416405),(1282,10201137176),(1283,3514721),(1284,2892097),(1290,1139508573870653492),(1292,1153061709319864508),(1299,1860020734655873062),(1301,138546787024920),(1302,1139534415213011077),(1303,391851654179504153),(1306,262470492037476332793191841836),(1308,4685909891719736254505),(1313,2951807853050911178760),(1316,841831266642862133021270769670),(1317,119307279974472),(1318,9408924968811555397777),(1319,972895731106521223),(1321,8302034753246343667857),(1323,3514709),(1325,19932258345),(1326,3383655),(1327,572010485097603134),(1332,9445881507353825247385),(1337,2547774),(1344,572019281391706153),(1345,1531271707766267924),(1346,4686035995256873697318),(1347,1121512861085368344),(1348,1121479873723269144),(1349,136892821962776),(1351,1396185707164614694),(1352,69822679760934),(1354,69827377725502),(1361,38387896287276902206029894),(1362,3449161),(1363,2892105),(1364,3579082725450735730696),(1368,9408979020254092648649),(1369,900803498021822473),(1370,4612068861781056102408),(1373,3449129),(1377,563017030140919888),(1379,328793012723458055),(1384,16912982191),(1386,10331293683938851233812),(1389,208915733127260),(1390,435607954930828455854969815182727333429254),(1396,563017030140674077),(1397,1148536666665304217),(1399,1585329197751697481),(1404,68727664902206),(1406,1117003218775326857),(1407,1711436586065731629),(1410,34155733401264832295256072),(1420,819738700769837077),(1429,12101455965657785245721),(1430,68726725247024),(1434,4169450602750603296816),(1438,1080925488924532757),(1444,3579082725447514095624),(1446,2951807853050911162376),(1448,1148541614467260563),(1455,1261038134985170951),(1458,140204511453359),(1461,1002816059322052934992117514246),(1463,309519165997544756919495245870),(1464,990910679572750469),(1465,15237402456538739040278),(1467,69827377725495),(1468,1148555359906676919),(1473,554660008236449400930075508872),(1474,990909030103941253),(1487,311992929939422362203222278210),(1491,12101424440460393652249),(1492,972895731307413637),(1496,2693440830086247030804),(1497,10920801280799883444249),(1506,38388006967750141026107440),(1507,14093884498192760496183),(1509,16174973012),(1510,1117010917370028164),(1512,391858251719172103),(1513,124833028171822224678133798),(1516,136354543165644),(1518,136901412061238),(1519,5192928284126414261216808191852756),(1520,38387490355314592152240172),(1526,1711436586065502237),(1527,10920981420936486133777),(1532,139654687866952),(1534,77380144799411771631329440),(1538,1153060609606951100),(1544,15905955972),(1548,572017632124321840),(1551,1657394489444892720),(1560,138004548583588),(1564,1153061709319749822),(1566,633902377990552206617786040473),(1567,1261030437598470149),(1568,130868544510761266101559304),(1570,130568674500334762670415920),(1571,21475762217),(1573,77380144799411771630887057),(1577,1396149973036507155),(1579,1585336894333083677),(1580,1585336894333083733),(1581,1148554259388358860),(1582,1013423728363749521),(1584,1612342547366469673),(1587,69826370789398),(1588,136354408882380),(1589,14942159953224739758086),(1592,1139534415213011092),(1594,1261048030589820950),(1595,1585335794821406800),(1596,136355548569641),(1599,208915598639163),(1600,136353871487108),(1607,4169401060404648001544),(1608,1261054627659587589),(1612,8032705751221024315005589015511069),(1613,168797668150216573936684183442075429158916),(1614,1139534964834541732),(1616,990910129817288852),(1618,123709488177287),(1620,207993875794555024665588318212),(1623,1711543788650594349),(1624,1265537886321950728),(1625,1139547059999383758),(1627,968378385771675814),(1631,76170591758970140204089492),(1632,462804790350056340991316879557594156417028),(1638,1819512527466668073),(1641,38085074311363111413989420),(1642,1445681871416770568),(1643,279249567927812104),(1644,1148548762098712766),(1649,1531276106215891012),(1650,34086538346504),(1655,138553499295951),(1656,1153060609002537147),(1659,1059710829693804739066778370103),(1660,1148554259522642124),(1661,122408425186410819356295234),(1664,1121517267924459668),(1665,1004420927826411592),(1666,53332622934064),(1668,1771072099553237975048),(1669,1148557009912316094),(1671,279803768797969800951595474952),(1672,8855446076609772716231),(1673,1585335794821480533),(1674,1585335794821480477),(1678,1585335794821341257),(1681,68727060791341),(1682,3121200),(1690,572025879736598576),(1692,1148557009375371469),(1695,76774168810659821910302745),(1698,534855084482230036121679896601),(1699,16107044936),(1705,77380144799408472895103136),(1714,3959873558),(1715,9335065929974743072916),(1716,122609976647877),(1723,1153060609606516909),(1733,1720444884227964990),(1734,202866405638224),(1735,4169459609949858037808),(1737,1148540514217820232),(1738,34156213124698791014170662),(1751,1139547610023633084),(1753,38387564128785036380258326),(1755,563003285842878486),(1771,77077913344508114605703313),(1782,1153061708313141438),(1786,3579082725447514112020),(1790,139104865665236),(1791,972895731106570390),(1793,3210102802479491235860),(1801,968389382498730167),(1802,138551150084251),(1805,1013428677710028948),(1807,999917878962176135),(1810,1121518367436087431),(1814,9445881521099331322062),(1818,1130525566757953671),(1820,1013428127148482695),(1826,9445872500154771898583),(1833,508960090381426750),(1835,1396185707164614678),(1836,1589821251701121029),(1841,120411020517526),(1844,15237433991081509568537),(1845,138552828133500),(1846,119861063303365),(1848,1333127615799959588),(1850,1139543211977179324),(1851,140204713058524),(1857,423386198627786759),(1862,4169459609948582821929),(1869,67103426629303556386209934),(1874,328789163828781076),(1880,999917328870719671),(1882,1261030437329993745),(1884,436899746289098769),(1887,117112150016197),(1893,1396163716931960851),(1894,89471283784231328468238340),(1896,1148557009912447198),(1901,2576128491667288936085707345477676),(1907,119311306506264),(1908,1121515609998917656),(1909,9187559531922454118424),(1912,1711436585461579821),(1918,13577312605487772540976),(1926,15238406781245405315094),(1928,999917878961954963),(1941,1720444885033427006),(1942,175929444253737),(1946,33248670142206433546395670),(1949,1477228511902638148),(1952,47832447000583),(1954,973052910991602402545413726274),(1964,1153061709118447799),(1967,10920801280799883427865),(1969,1153061708514320559),(1981,15089828501747556081668),(1982,3394583741921914757145),(1985,1720444885033427038),(1986,175929444253741),(1987,391853303446970393),(1988,1585320400853246025),(1991,77380661375799826956157078),(1992,1819524075560099884),(1993,1022615853111018767876459323414),(1994,1860056472676253758),(1995,1945624865596293182),(1998,1860056472676450342),(2000,1711436584052203597),(2004,1148557008301646014),(2008,1720444884832075831),(2010,8892267504412428337297),(2015,1585320400316342301),(2016,8301940140817106763921),(2017,175930383654953),(2019,123622995615123215393153049),(2024,7305658333200229924999),(2025,1711436584052170821),(2032,1819630178902294583),(2037,1819512527802261548),(2042,1008889885857849365),(2043,1143997876692230165),(2046,21475205161),(2058,1382790498151249048521751127997607798269591556),(2060,1720444884227940439),(2062,138555176222816),(2075,32039854985043498058162180),(2076,15237582624165011726398),(2078,7637857366808617689224),(2086,136349710737540),(2088,53174799185892145231804649095668350982),(2091,66800826099900788803436679),(2092,15237506048676554334263),(2094,77078245453455433774923926),(2095,136347831214165),(2097,136345952165973),(2100,1153061709319626942),(2102,423386196480303111),(2104,508960090045931542),(2119,2535563671855448907461402672087084),(2125,9445818464105330507949),(2127,508946892818948116),(2133,76473708756679523212951740),(2140,572019281593294921),(2141,262470492295739760873408970758),(2144,572025879736598569),(2145,1540300897656692809),(2151,1153061709319733421),(2158,69825297047590),(2160,6896281736338326593711902633959430),(2165,1612349144637562887),(2172,114912388505734),(2176,990910129816895621),(2180,8302034751047588905101),(2189,1139528367697231896),(2198,1117016417478811854),(2202,69827176546359),(2211,154489773064237),(2213,136903559872598),(2215,4612194978516494000157),(2218,1030000268750879038627995918358),(2227,122060287959187),(2244,9408771827179080302737),(2247,118211393167513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611071 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5628b84351551 0x1db2012ca090b09 0xe3455140278352 0x11ac28e908f1db6) (w 0x20c60f402b8cc2 0x26f43fb8f832032 0xa01ec80b1026 0x252000c0010b7a)) (q (w 0x34e476882710c2a 0x14bc5fe800e8007 0xfe26a8d53025e 0x15c2021c547069d) (w 0x1acc69c80030bea 0x1267c98b728007 0x3ec47ca866706b1 0x13e30289bd0656))) (q (q (w 0x4b2035c31b1299 0x3f4c1d540758aca 0x384a041c4350a2e 0x14e404a4085868a) (w 0x22e19a8cb6810f 0x11ba046cdff010d 0x3914048408f82ca 0x359c75f88048123)) (q (w 0x25600082f48127 0x1d5c188808706d6 0x44dc84c508ea 0x10ec7b18086812f) (w 0x28635788931cee 0x2dc42c881d50125 0x28e00089f08127 0x2a600082f51259)))) (q (q (q (w 0x2b605180651472 0x23d2057c00105cd 0x25405680b585ce 0x2844ba40ad8002) (w 0x28600080ad012a 0x33640dc891b2099 0xc6421d85110186 0x15f420785452156)) (q (w 0x40de8065125a 0x30e34c8e70817b 0x1dcc399834b1ffa 0x2f428185890fae) (w 0x180c41c80330bc2 0x2cc6ca807900fe 0xa1c4b0838703fa 0x19449680a3087a))) (q (q (w 0xb9c47a80a112da 0xdc00080ad12ea 0x24a050c00105ea 0x2842b384d70a6a) (w 0x26e404b8001024a 0x130452740938002 0x15e000847500ae 0x2e0a04bc0010359)) (q (w 0x29c104826307fa 0x4b402e806321f2 0x11d41be8d691d62 0xaa4045833502ca) (w 0x35a470f40a18002 0x49c20f8475092a 0x112a056c001023e 0x49c20f80870926))))) (q (q (q (q (w 0x25ba05ec001023e 0x216c23a85bd1a8a 0x170c497901d0126 0x3264b984c30176) (w 0x32e04980bb10b1 0x2ec067c2d112d9 0x146409c8c9a81a3 0xabc7298c670202)) (q (w 0x36e0938ba881ab 0x37e000801f1902 0x18141cf854901a9 0x10f419586f112c2) (w 0x344310869310ee 0x2ec02b892d11ea 0x32e04b84df0196 0x35661c81bb1431))) (q (q (w 0x38634185a91941 0x3842d784912155 0x327412380df01aa 0x18842be82cd0caa) (w 0x405d80d103d2 0x18741348b8281ab 0x8bc02d8d11051a 0x17e460885110962)) (q (w 0xe5c1ff875305f6 0x37c05680bd1902 0x35409389170aee 0x7a423a80930682) (w 0x25d433586210afa 0x2ec06480d10196 0x2e0a056c00100ae 0xbec82e801300b6)))) (q (q (q (w 0xf541fe8c8108ca 0x24c3548ca12202 0x1aac13980bb00ae 0x9a416385770a22) (w 0x14445b286ab1966 0x2b418c843b0aee 0x19ac06886210afa 0x32405d80cb12ea)) (q (w 0xddc11440138002 0x12fc12e811f122e 0x15e4ab8c71145a 0x32423a80bb0026) (w 0x181474640138002 0x170c182405b8656 0x16c54440ad8b7a 0xadc63840bd8002))) (q (q (w 0x217405e88510197 0x212c2de8857015a 0x24c42c8ee70b86 0x2f600980c90946) (w 0x24c068c2cf0531 0xa4406b40d58026 0x43e40538209038a 0x384c1cb812d00ba)) (q (w 0x14e40438c690172 0x2840458335093e 0xb3450a81f1179a 0xd400984750126) (w 0x23d415480c90afa 0x61202ec00101aa 0x1f5c38d8c571f7e 0x2e638387090ee2)))))) (q (q (q (q (q (w 0x98c04386850109 0x10ec050808b093e 0x5d40798a1500ba 0x23d415488770172) (w 0x17b4006897501aa 0x258406484750126 0x15f40098081122a 0x401a892d017a)) (q (w 0x14643b9818480bb 0x153c2a48d8f0ffa 0xa1c15a86050f32 0x24544b08877087a) (w 0x401a892d12da 0x2c140e58d08810b 0xa1c04081fd1a1e 0x183425e40d5887a))) (q (q (w 0x1c2c1fa85450266 0x23d41548a15066e 0x11d41c980f301aa 0x19ac1438035125a) (w 0x25b404289750002 0x2f400980c900ba 0x4064847500ae 0x4cc195832080af)) (q (w 0x24ac223801f11ce 0x16f405685c31262 0x340200fc0010986 0x31d40798133011a) (w 0x25c44ae80b902ea 0x2046a2891110ea 0x16f40568475003e 0x111c476401f8986)))) (q (q (q (w 0x204143896b00bb 0x32c492895b12aa 0x170c2de80ad003e 0x32405e80570986) (w 0xd42009c0010026 0x25b401a892d07e6 0x24c42c800105a2 0x3cea00fc0131296)) (q (w 0x140c1b08aef154e 0x15e21e849b093a 0x32744018b650875 0x195c3298477059a) (w 0x19ac01a892d00ae 0x146467b40578002 0x4f44cf8df50e0e 0x151c02b80f306a2))) (q (q (w 0x24544b080050a96 0x25b421e81e910ee 0x401a892d05a2 0x216401a857d09d2) (w 0x25cc009894b0126 0x16000801f12ea 0x1243b486ff20a1 0x23d409e83871e82)) (q (w 0x6b443b896d19f2 0x14d43588e770c5e 0x7c4ba800512ae 0xd4496891512c2) (w 0x4c4a5809310b2 0xe92002c00112e6 0x2dac39c8f910cd2 0x1dcc3848ffd1f86))))) (q (q (q (q (w 0xedc2f38c990fae 0x24544b0854d1d06 0x41c7c388f4803f 0x24b443b801f12ea) (w 0x405200fc001006a 0x290c2a3810100a2 0x4641c98b05191e 0x20425c843d070e)) (q (w 0x7c4b688770093 0xd4496891512c2 0x4c4a5809310b2 0x7e000800512e6) (w 0x18f413a80270699 0x36473684510c32 0x2204127864f0cda 0x245423f85ed0d7a))) (q (q (w 0x24c42c8035125a 0x14d400280131296 0x44b9801f12ae 0xa1c48a8028803f) (w 0x24b4009894b08fe 0x25b40498859006a 0x160008005003e 0x7e4b682870051)) (q (w 0x12013c0bb0009 0x111c1bd40518f6e 0x216c009800700a2 0x401380050126) (w 0x15e85c8a0480a3 0x44da82c71b5d 0x16f402b8856810b 0x2142fb8093000e)))) (q (q (q (w 0x15e0098051000a 0x140c35290cf0a21 0x10f46ca823f0c06 0x215c1438a05070e) (w 0x111c42281fd0006 0x15c42e86ad0cd6 0x1c04980bb0bee 0x14400280850026)) (q (w 0xc5c67840038002 0x162c6a340578002 0x24e2238bdc811b 0x2142948001011a) (w 0x3e1c22388f2811b 0x2b6000854d0ec2 0x2340568f8700b9 0x1c00180270b7a))) (q (q (w 0x14400280850026 0x17e44e840278002 0x342c8348d93010e 0x24ac35683210646) (w 0x16f409e85c31262 0x4049405d8176 0x124432405d80ba 0x111c26f88ef11e6)) (q (w 0x1742de804b0176 0x1c0288003004e 0x12600080050026 0x124223804b11d9) (w 0xc013805d010a 0x14009800700a2 0x28c42c40038002 0x4e30280a4800b))))))) (q (q (q (q (q (q (w 0x1d5c013c50316ed 0xde01b80010006 0x208c5038d1510ed 0x126001854d178e) (w 0x6fc5ec80270b31 0x277c007845109ae 0x49470d80030002 0x4024811709ae)) (q (w 0x140c5bb8002804f 0x9c36081bf1152 0x3c00186930cea 0x135c0928e1b13be) (w 0xdc0008049022e 0xed425b400f90b2 0x11d4362831118b6 0x9e000806d1dce))) (q (q (w 0xde03f82850165 0x1da4024c99717a5 0x2b0a028c1fd068e 0x184c31f87eb1e8a) (w 0x137c52e905918c2 0x1761c38763059e 0x1e047fe80831469 0xc9402e87691016)) (q (w 0x1d8c2a580510652 0xe1c43b851b0016 0x18844b082cf09be 0x128c2b3892d0006) (w 0x172c43b400b80ca 0x25b4143843d0107 0x24b400185670016 0x3352005c4a300ca)))) (q (q (q (w 0x216143822300fe 0x2c04f806505f9 0x3c0518975004e 0x406d400b90b2) (w 0x9e3b88346801f 0x146c1b940658e0e 0xd4067800310ee 0x44d2043c00112ae)) (q (w 0x23600186610c0a 0x2344ba8c81130d 0x252c04384bf001e 0x16c433c4087819e) (w 0x1904322847114ba 0x137c4cf8e030dfe 0xe1c09e8d65059e 0x17940ce8240811b))) (q (q (w 0x1cf40f082831de2 0x2340808c6b0e3e 0x80443b91551336 0x137c7a08387145e) (w 0xd44968961059e 0xc1688d6512da 0x40058087027a 0x103468e8cfa810f)) (q (w 0x1cc44cb86e5140e 0x26640ba821b0e52 0x137c0fe896b00ca 0x41958081059e) (w 0x2c0b480d080cb 0x8e457c400b810e 0xa94209852309de 0x2945bb90dd19ae))))) (q (q (q (q (w 0xb3c26f832b1522 0x2d2043c66103fa 0x23600088590016 0x24e000800b06a1) (w 0xa5484d80170c3d 0xaa4104808b0be2 0x16ac31e409f8002 0xa4404582cd04da)) (q (w 0x10b404f822115a2 0x4cc023838b1552 0x20e407980f5028e 0x3ae40ba8c3f18ea) (w 0x1b0c43b851b0172 0x24544b086750d26 0x24b404980810552 0x255c01a808d08ea))) (q (q (w 0x2c47a894b0966 0x328204fc0010006 0x82467782210142 0xbec031839b09da) (w 0x19d40b2833f03f6 0x5a415480350006 0x2c47a84b3011a 0x25b404f89750002)) (q (w 0x25d2031c94b0126 0xa1c36385db0b1a 0xc33a80630c42 0x12cc4ab892d0126) (w 0xd400588f51296 0x12d433f40638002 0x97c38091471336 0x1e4431088770a36)))) (q (q (q (w 0xe1c00a8763079e 0xc25c8961122a 0x18c04680930102 0x27e0008035125a) (w 0x10f41d38f7b1485 0x27c4b682870726 0x1d8c25c8015079e 0x20448a89610006)) (q (w 0x18c1c3808d0126 0x560008035125a 0x6d462e81971005 0x3e8204fcbd90382) (w 0x1544224899b0a46 0x262c52187010aa6 0x27c11840a182e6 0x2e14053409f866a))) (q (q (w 0x31406e912d00ce 0xb34018824d017e 0x3ed404f81ed052a 0x23d415480350112) (w 0x118c04681690016 0x2caa018c0010382 0x430c204814b06ca 0x264c52e87870daa)) (q (w 0x1bfc3828327199a 0x5d46728ea5169a 0x4dc09d803101e6 0x7cc41c80a10266) (w 0x2584001847f10ee 0x2340498081122a 0xd44968063070e 0x4310801512ae)))))) (q (q (q (q (q (w 0x30c41bb85c88063 0x7b42f88f59067e 0x25d42b586b70ab6 0x255c00588f50062) (w 0x11fc00f8001002a 0x18c4968093122a 0x2e000808d006a 0x2c00ac2f51095)) (q (w 0xe04630401f8002 0x2c2e1801e8063 0x417a885c803f 0x107c1238e24806b) (w 0x18e000814d0d8a 0x146c2a28025188d 0x19d465f883b09fe 0x16f4005402588ea))) (q (q (w 0x2114009885680cf 0x1984033808985ea 0x400580bb0006 0x215c21e8024811b) (w 0xd4063806310a2 0x2ec2e1800f0006 0x2c04685bd003e 0x38948b3841e803f)) (q (w 0x7c012c2b3044e 0x3ba4036800f0b86 0x2dda00fc00b08fe 0x2494031c86b0a36) (w 0x1942ea80a4811b 0x21c43840658cc2 0x234040806512a2 0x3cc7318cbe80cb)))) (q (q (q (w 0x2e463a81750266 0x239c476808110ca 0x137c33a806511de 0x130c05d85c308ea) (w 0x170c01280030016 0x19600584c3001e 0x31c2bb84ff197d 0x11d433a8931010f)) (q (w 0x21c4b8408d8986 0x21e261847501aa 0x31c65f80f31761 0x21c4aa895b050e) (w 0x11d433a81fd011a 0x351447940878986 0x11d404388e711da 0x19403380250986))) (q (q (w 0x130c2e180bb001e 0x2a007c00b0006 0x170c00540258176 0x21e52d8bb280cb) (w 0x252414385c31246 0x23ac01281fd00ce 0x3e005801f001e 0x176200fca3900c5)) (q (w 0xfc0e088271566 0x7c2fb86bf05ea 0xb6200fc0010946 0xfe09e81fd14e6) (w 0xc012800f003e 0x7e00585bf0656 0x198401280890015 0x18e000801f0006))))) (q (q (q (q (w 0x209479580651255 0x3e1c0fe82d90eba 0x18c1958003027a 0x7e012800f003e) (w 0x1f4a00ac0010029 0x453c41d4063870e 0x5404a88570113 0x94005800300ca)) (q (w 0xbd4005408d80ce 0x21401c40938002 0x215c42e86b50886 0x17dc03280150126) (w 0x128c00581fd011a 0x7c0338025001e 0x19c0448eea802b 0x137426a89d50bee))) (q (q (w 0x128c001847f002a 0x56012800b001e 0xe60fe8e690291 0xe444d857f0065) (w 0x41c4190832916de 0x3594032892b050e 0x4f426f80031b6e 0x9400a8f8700ce)) (q (w 0x265c7864003801e 0x311c6f687690c06 0x249435a803f0646 0xc0328d3f1256) (w 0x19c09e801f0016 0x7f400780151f0e 0x2c5458003804a 0xa447340158002)))) (q (q (q (w 0x19c479828700ca 0x11fc0128003002a 0xec2001c00f09be 0x1ca403c8213005e) (w 0x111c001400f8f02 0x2342001c0010016 0x1dac32482a70716 0x183c4678a9100a2)) (q (w 0x258443b851514be 0x7f4001893d0656 0x23d44ba85bf125a 0x1cb4442400b800a) (w 0x289a00ac07f050a 0x2ba41a387690c86 0x3c418682cc803f 0xebc21281830cae))) (q (q (w 0xc8c8c481b5051a 0x15dc0a981bd003e 0xa32012c00110ee 0x15dc0de84252312) (w 0x11f443b801f0646 0xb141da8011083e 0x20e401281f10592 0x7f42df892d002a)) (q (w 0x24f447a8a2b0a26 0x14001800b001a 0x2e42c894b0002 0x25b4008c6610025) (w 0x15dc8c78c3c802b 0x28ac363801512ea 0x442c88f50afa 0x4c0fe8766802b)))))))) (q (q (q (q (q (q (q (w 0xa64b680258c0a 0x7243b487f10c51 0x25d4335857702a6 0x139400a86750052) (w 0x216447a8961000a 0x56005896d1296 0x23d41958f2d12d9 0x1dbc3fb87988053)) (q (w 0x28aa014c96d0052 0x25b4496843d0106 0x3634314402f8002 0x25842bb88770a2a) (w 0x10f4001893d1296 0xce3358675125a 0x281c01cd0630b11 0x25d401780330ee2))) (q (q (w 0x54496843d0052 0x24f447a896d050e 0x2e00180050016 0x34143e6827d0059) (w 0x1b6a00ac5131a2a 0x11ac41e8483021e 0x27ea014c2bf0a26 0x1eb452b8773102a)) (q (w 0x10c28985890052 0x3ff4016402f857e 0xbc3eb87cd0ee6 0x21dc15f80150a96) (w 0xc49e89610742 0x1e8c01040158c42 0x4fc2a590bb00ba 0x144c03184f30282)))) (q (q (q (w 0x7c19482bf0086 0x7f400a892d10ee 0xafc26f862105a2 0x24f44b088f500aa) (w 0x7200ac00b0006 0x172c69183290866 0x7dc00e401f803e 0xdb40218433003e)) (q (w 0x21dc14385cb1a46 0x144c00a896d0146 0x258447a8859057e 0x2c26f8003127a) (w 0x31647e383ce8017 0x31fc65783da802b 0x1c244cd8b5f0d36 0x1f5c3e68e590ee6))) (q (q (w 0x1a04157892c803b 0x344a5401f92c2 0xc49e82bf12e6 0x2b5403e40218002) (w 0x5d41948237026a 0x1c041a3834d02de 0x842f782e90ed6 0x7c4ba85bf125a)) (q (w 0x5844b68003127a 0x21dc0b48003127a 0x7e26f800b11ea 0x2c27d81690531) (w 0x1b543b98fe0805b 0x2bbc03881350fae 0x14541ee8b491bea 0x5a426f887702c2))))) (q (q (q (q (w 0x2584001893d0016 0xb4496843d11ea 0xbd442b400b803e 0x7e000800b0b7a) (w 0x2a016c5c30015 0x2ec005402f8b7a 0x281c7c480148067 0xd1c3b687710e06)) (q (w 0x13e200ac32b0c1e 0x257400a89710aee 0x1c4b785c31256 0x4001893b057e) (w 0xcc59e8260802b 0x5428985c31256 0x24ec26f801f11e6 0x56005802f0006))) (q (q (w 0x2c0008003150d 0xbe02d884a803f 0x5419581d10175 0x140c11f403f8016) (w 0x10f401dc6ad0076 0x170c310884b10ba 0xfc05d828705ea 0x2c51582bf00da)) (q (w 0xfe0008015003e 0x170c17a802f0175 0x27fc014402f8002 0x172c1a684330ed6) (w 0x8c10a40298086 0x1da4394834b1ce2 0x7f468181530392 0x8e0008287124e)))) (q (q (q (w 0x27fc1a5868f0185 0x1f342e987730e66 0x10f42c48b350fae 0x42898d23050e) (w 0x1b452580228087 0x8c014886a8047 0x348c143802f17f2 0x212c02189270a26)) (q (w 0xfc01680330086 0x7e00f80150016 0x15dc2258e351c59 0x7c545800a8047) (w 0xafc003401f8002 0x4e42e58ca8800f 0x8741d38d09127e 0x250421e83930102))) (q (q (w 0x940fe82871242 0x1f5c34640298002 0x4a40408c410f16 0x2d7c34d402f850e) (w 0x1d54380869d1922 0x15bc369403f8ed6 0x33043bb877f00de 0x31fc08480f906d2)) (q (w 0x27fc4cd84f119c6 0x16242198b9f007e 0x348c00e8d13111a 0x7f4143851307c2) (w 0x80c497401d804a 0x249c498801d000e 0xcc0128029005e 0x1884005857d09be)))))) (q (q (q (q (q (w 0xc00f802d002a 0xd2c63f8cd2803b 0x1f3430487731336 0xa1c63b8d8f0fae) (w 0x2e9a014c5131a46 0x363c3fa8481154a 0xc47486050f32 0xcc1c98287087a)) (q (w 0xb44738015003e 0xec003401f803a 0xc474862111ee 0x2c01688e7087a) (w 0x23e400a8033050e 0x7c014801d003e 0xb4473843d0066 0xc00e88e911de))) (q (q (w 0x2f2c49d400b802a 0x416640158006 0x7e000811a803b 0xab2014c0010241) (w 0x4154402d8002 0xce00081e2805f 0x7c201dc00103d9 0x418c403f8002)) (q (w 0x1460008a8a8087 0x136a02ac0010875 0x4266405b8002 0x1960008ecc80bb) (w 0x1282033c0010555 0x4450406f8002 0x1e60008a1480e3 0x111a03ec0011455)))) (q (q (q (w 0x400640838002 0x60008698801b 0x255c35e84cb0121 0xafc03585bd0b7e) (w 0x1ae03e800b002a 0x1ac03ec5bd10b1 0x215c04a896c80d7 0x255a035c06b010b)) (q (w 0x23600580898b7a 0x202c52e80311001 0x14845428adb0c8e 0xc604a81fd10ee) (w 0x168c41c8323036d 0x25d435b8a4d0ac6 0x132c2df892d0062 0x34a018c1fd012a))) (q (q (w 0x14840318bd1027e 0x2584496887709b2 0x7f419585bf0b7a 0x25d2048c06d08d6) (w 0x20e2049c5bd089e 0x29a4625842d006e 0x24b44ba86b70ad6 0x14440b140378b7a)) (q (w 0xfc02284010162 0xc3c1cc8fd1083e 0x6fc2b58dd70286 0x1260fe8048813f) (w 0x9f466685e90cf9 0x14440da40a18fce 0xcc00e82331c2a 0xb4050821103ae))))) (q (q (q (q (w 0x19403f8839013e 0x1c7c024880b0e52 0x43c1b083630daa 0x1efc541848300b6) (w 0x258423581fd0cea 0x5040998521070e 0x18c2b581bf027e 0x75c186801c805b)) (q (w 0x8cc108823100ce 0x16c36a8feb199a 0x6d439487a3001e 0xb419183250b9a) (w 0x6fc2b58617013a 0x18c0998141027e 0x25d443b83870d6e 0xdc27189d712c2))) (q (q (w 0x7f400580910126 0xc426f806d08d6 0x5403582d1011a 0x2ec4b6400f80fa) (w 0x3e0078084802b 0xb6005808912a9 0x16d4286851f17c1 0x191c1528a4904fa)) (q (w 0x4e45478385042a 0x265c52e80490e5e 0x1bfc382899913fe 0x24b456a80810e02) (w 0x258443b81610b7e 0x137c00181fd127a 0xc619581690b7a 0x16f4018802112e9)))) (q (q (q (w 0x3c01882d08043 0x59c1d180488063 0x1bfc1b382670002 0x5842908ab515aa) (w 0x2042b9823310ee 0x25d435b85bf125a 0x84018893d12c2 0x5a400185bd05a2)) (q (w 0x24ca000c00f005a 0x5b443b40218796 0xce49e894b0063 0x24b201bc0030176) (w 0x21aa02dc94b1f0e 0x16f402d406582da 0x3c00080370b7e 0x42e1896c8003))) (q (q (w 0x560008014806f 0x1bfc25d83810091 0x14144cc81750266 0x1324024c1fd02d2) (w 0x54040856512da 0x24ec01680371256 0xcac00780030002 0x2041918048802b)) (q (w 0x132405d85a31256 0x25b435a85630b86 0xb4007801512e2 0x5600180011276) (w 0x25244b6804b1a8d 0x60078001002a 0x447985bd11e9 0x3e144b184048003))))))) (q (q (q (q (q (q (w 0x1fc42dd862d0cce 0x181454080130ed2 0x3e143832b02f2 0x21da002c0bb0009) (w 0x1bfc29840138176 0x279c1c28f950ed2 0x4142428ac70a3e 0x362c4b084a30026)) (q (w 0x268433386410c86 0x24f427d892d0656 0x405d80050006 0x1f0a009c4df0016) (w 0x297402782591f0a 0x1e8c3d487730eba 0x362c32180130f5a 0x128c00588891342))) (q (q (w 0x13ec496860512c2 0x4e05d832b0002 0x314c8758add10ed 0x1dcc3ae87090fba) (w 0xcac0098825103e 0x1814002896109be 0x2ec00084fb125a 0x1c440c78e56800b)) (q (w 0x28d41e782a5060e 0x565b786788027 0x2016c0a91095 0x24f2002c005004a) (w 0x9600189210b86 0x1e73580071bf9 0x1a01bc0bb06dd 0xc01b80250022)))) (q (q (q (w 0x4a003c0050002 0x1d747c28bed04de 0x202c3d1881d0402 0x3cac4828f970ed2) (w 0x18141c390390aa2 0x1984124832b09b2 0x37f449e89611cd6 0x426f800300da)) (q (w 0x4e00380050d26 0x804197880b0029 0x36cc79a855100ee 0x18140668761070e) (w 0x4f4735846b0cc2 0x4c4a58dfd127a 0x1400084df0006 0x3a002c0bb000e))) (q (q (w 0x4003800509be 0x40088004800f 0x8bc74d4005800e 0x2bac0398153037e) (w 0x132c2b183a1018e 0xdbc42c800796a2 0x25d44a5800b12ae 0x1484128400f800a)) (q (w 0x2c26f806f0d42 0x21dc4ba89610002 0xc002893d02c2 0x2c4ab800f02d2) (w 0x28c0188858801f 0x2ec0078003127a 0x16bc32989ba801f 0xfc1ba80451146))))) (q (q (q (q (w 0x38e457e841f0052 0x25d44968b510356 0x132c00080050c42 0x2c00389568023) (w 0x255c008800512ea 0x1e42c894b0016 0x20e40348cd50445 0x6fc1438fc10316)) (q (w 0x122405586c88023 0x276c4ff8ecb034e 0x1da43b585e3132e 0x14842358223165a) (w 0x415c5294013857e 0x11c009883908c2 0x3cc00f8181083e 0x6fc14380ed0022))) (q (q (w 0x336481e861c8023 0x2b4428880b70536 0x16bc32a801d049a 0xdd402288a32212) (w 0x44014803f0136 0x7f443b856b037e 0x2764496862100a6 0x2164003893d12ea)) (q (w 0xc005800512ae 0x2ca003c00f0002 0x1a008c07f0882 0x4007862118f2) (w 0x194c3458300800f 0x17843b485af1862 0xdd443b87c7188e 0x32948b3841f007e)))) (q (q (q (w 0x158c2638ab10d42 0x3c49e8975125a 0x4310800512ae 0x3a009c0030016) (w 0x188400983a105fa 0xc01940138002 0x254003c013000e 0x14843b9821e8027)) (q (w 0x3fd416a8959188e 0x1c000862110e2 0x256c2bb8003126a 0x3c0058013000a) (w 0x5629081768027 0x7600380050069 0x2f7c2a081ef083d 0x1bc01191670a22))) (q (q (w 0x158c2e185a3003f 0x7435a844303a6 0x132400086210006 0x1a011c0070026) (w 0x2ec449840258b86 0x7f41438ff7004a 0x1400080031282 0x160118169001e)) (q (w 0x1ad42648003003d 0x74c00086210886 0x4c2e189b10ac6 0x38b2002c005000e) (w 0xf442fe83fb1862 0x3e3c2ce803b0a82 0x4441381c1077e 0x18c099856b050e)))))) (q (q (q (q (q (w 0x2542e1911b005a 0x1b400e86b50886 0x188400580030bee 0x14003800f0002) (w 0x21c03289228017 0x170c14381fd0042 0x400780050016 0x23d2002c0070006)) (q (w 0x23d2003c0050176 0x427a005c0050b86 0x1c00081691632 0x23d2000c00b11ce) (w 0x3ad2003c00500a2 0x41b441282dd0e12 0x178c5b78edb2032 0x2bfc7c8908f0cee))) (q (q (w 0x34d41968327007a 0x11ac33080cd050e 0x3b6c2228bc48017 0x19e2007c6770bc6) (w 0xcb41938b6f007a 0x1d8420885512182 0x1a008c2870cc2 0xc00288e90002)) (q (w 0x16001893c8003 0x2003c0970001 0x70402f4013815e 0x40418004803b) (w 0x1ec6588eb4803f 0x21dc05c8ad48043 0x2164496891502c2 0x3cc03c808a8047)))) (q (q (q (w 0xbc66b821703ea 0x1c000892d0102 0x1c2df8022804b 0x416784a300c2) (w 0x25b400f801312ae 0x25cc00689748047 0x1d2006c02312da 0x114400b4029866a)) (q (w 0x39d460280190c9e 0x105200bc5ed0d7a 0x3c442fc865300e2 0x131c04784b70976) (w 0x662b2800102ca 0xa2016c37f1861 0x5c41c80430382 0x5940038275050a))) (q (q (w 0xccc01640178002 0x884021807900ba 0x3d7c0fa81d70116 0x1c1439780171766) (w 0x15c42c892d15aa 0x17b400985bf02c2 0xc4b689730d7a 0x3400f8001005e)) (q (w 0x15fc020400d800e 0x153c4ff8a070072 0x297c3b587710c82 0x1841a583df1832) (w 0xa1c00f82cf0946 0x216400380010c0a 0x438200bc9570026 0x22342bf804d206e))))) (q (q (q (q (w 0x16e42a482151922 0x1c0c5038c450e36 0x29747ce89ff1576 0x1dac3b687710ee6) (w 0x311c30280070ed2 0x5c1918cb703ea 0x128c030802f0742 0x4c42c801f059e)) (q (w 0x4003828712ae 0x1a5400d4017801a 0x3bf415a83230fe2 0x5c49684eb004a) (w 0xc4ab801310b2 0x18140038973050e 0x2ec200bc00d0002 0xc8c65b81f502c2))) (q (q (w 0x216400c892d004a 0xbc4b980170026 0x34143801f0002 0xa6c0604017800e) (w 0x107409581c500f2 0x1874004805907a2 0x9b435c815f0412 0x15dc04c8b790c1a)) (q (w 0xc0b2833f03f6 0x18840008007005e 0x25d4009866b001a 0x35da001c973002e) (w 0x3ea419e833700aa 0x25d433580030d62 0xe000801712e6 0x7a004cd250cf5)))) (q (q (q (w 0xc54a800320be 0x1c00e8000801b 0xa140b08020802f 0x32dc0fa80171072) (w 0x8c00683230aca 0x216400f8001005e 0x22006c0070026 0x2633089570a26)) (q (w 0x1ff426388311259 0x2fbc39487330036 0x242b280171072 0x34d41918cb703ea) (w 0x216400682870c0a 0x1c01786610026 0x260008003003e 0x1c28980e9004d))) (q (q (w 0x255c009885910ee 0x2052006c01f0006 0x334c43b8c7f01d2 0x128c030827704fa) (w 0x255c2898009059e 0x2bc42c80070006 0x3600f8001001a 0x21640068f7d10ed)) (q (w 0x1c4ab8513015e 0x3600f80030002 0x58443b86030029 0xa1441c84630c7a) (w 0xb3c251806104ea 0x123c2f886b70006 0x2bc42c801f12da 0x24b40048975001a))))))))) (q (q (q (q (w 0x85c001c0070002 0x2bc0b08859000e 0xb8a009c01f0002 0x2ecc0f781f5179a) (w 0xc8c397835b0d4e 0xc56a80130e0a 0x21640b085bf125a 0x2bc2b186b7091e)) (q (w 0x1c017896d001a 0x244ba8001003e 0x5c5f788388007 0x2aec19f81fb03ea) (w 0xa1c017834b0eda 0x21642b180070006 0x25d4000800d015e 0x165434340138012))) (q (q (w 0xc8c0b2858d0132 0x188400685630026 0xbc00489750006 0x40418001000e) (w 0x452c004c94b0007 0x2bc42c40038006 0x1c2456a400d8002 0x21dc22685bf0f5a)) (q (w 0x5a4002896d02c2 0x20c0018007001a 0x144c07540038002 0xac0074013857e) (w 0x340058011019a 0xf457f8f910efa 0x4c69a832d064e 0x11ac14386050cc2)))) (q (w 0x144b08915057e 0x1e00380030012 0xafc00380af0a85 0xc0008009000a) (w 0x10106 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h16 h28 h30 h32 h44 h51 h58 h59 h64 h78 h79 h92 h114 h115 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611071 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u51 Z954 51),(R u101 Z1940 101),Z2803⟩,⟨⟨Z161,Z3983,Z161,Z161⟩,(R u32 Z1196 32),Z2135,Z3194⟩,⟨⟨Z470,Z4082,Z470,Z470⟩,(R u21 Z1458 21),Z2325,Z3433⟩,⟨(R u92 Z605 92),Z1765,(R (R Z2456 u44 44) u64 64),Z3652⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R u101 Z1995 101),Z2859⟩,⟨⟨Z185,Z4010,Z185,Z185⟩,(R u57 Z1242 57),(R Z2169 u122 122),(R Z3237 u59 59)⟩,⟨⟨Z499,Z4103,Z499,Z499⟩,(R (R Z1552 u78 78) u96 96),Z2348,Z3496⟩,⟨(R Z693 u16 16),Z1818,Z2487,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3922,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1102 u30 30),Z2030,(R u57 Z2924 57)⟩,⟨⟨Z333,Z4030,Z333,Z333⟩,(R (R Z1313 u30 30) u58 58),Z2251,(R Z3312 u96 96)⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,(R u79 Z1599 79),(R Z2380 u78 78),Z3528⟩,⟨(R u79 Z812 79),Z1866,(R u116 (R u114 Z2686 114) 116),Z3752⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3943 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1154,Z2055,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z408 1),Z4049,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1375 92),Z2267,Z3337⟩,⟨⟨(R u79 Z555 79),(R Z4156 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1712,Z2413,Z3591⟩,⟨(R Z907 u50 50),(R u37 Z1906 37),Z2753,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z984 u115 115),(R u37 Z1959 37),(R u51 Z2813 51)⟩,⟨⟨Z173,Z3991,Z173,Z173⟩,Z1201,(R Z2142 u58 58),(R Z3205 u122 122)⟩,⟨⟨Z474,Z4086,Z474,Z474⟩,(R u85 Z1475 85),Z2333,Z3439⟩,⟨(R u92 Z611 92),Z1774,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3896 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1065 85),(R u101 Z2000 101),Z2875⟩,⟨⟨Z247,Z4015,Z247,Z247⟩,(R u121 Z1265 121),(R (R Z2191 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨⟨(R Z506 u78 78),Z4109,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u32 Z1558 32),Z2353,Z3508⟩,⟨(R u79 Z751 79),Z1831,(R u116 (R u114 Z2579 114) 116),Z3712⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3927,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),Z2035,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z346 79),Z4034,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 Z1328 92),Z2255,Z3317⟩,⟨⟨(R u79 Z539 79),Z4129,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2385,Z3564⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),(R u116 Z2690 116),Z3757⟩⟩,⟨⟨⟨Z141,(R Z3948 u78 78),Z141,Z141⟩,(R u85 Z1159 85),Z2064,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z421 1),Z4054,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1424 92),Z2274,Z3352⟩,⟨⟨Z565,Z4160,Z565,Z565⟩,(R Z1735 u50 50),(R u79 Z2417 79),Z3614⟩,⟨(R u114 Z924 114),(R u37 Z1910 37),(R Z2776 u50 50),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1971 37),(R u51 Z2824 51)⟩,⟨⟨Z177,Z3996,Z177,Z177⟩,Z1218,Z2154,(R Z3210 u122 122)⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,(R u85 Z1490 85),Z2340,Z3449⟩,⟨(R (R Z644 u5 5) u15 15),Z1796,Z2477,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3904,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2017,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z285,Z4020,Z285,Z285⟩,(R u121 Z1277 121),Z2201,Z3293⟩,⟨⟨(R Z511 u78 78),Z4113,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1571,Z2361,Z3514⟩,⟨(R u79 Z771 79),(R (R Z1842 u44 44) u52 52),(R u51 Z2613 51),Z3718⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3931,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),Z2045,(R u121 Z2941 121)⟩,⟨⟨(R Z379 u16 16),Z4039,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1358,Z2259,Z3322⟩,⟨⟨(R u79 Z544 79),Z4135,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u37 (R u1 Z1666 1) 37),Z2394,Z3570⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),Z2700,Z3761⟩⟩,⟨⟨⟨Z150,(R Z3952 u78 78),Z150,Z150⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1434 92),(R u37 Z2287 37),Z3399⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4164,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u114 Z1752 114),(R u79 Z2424 79),Z3618⟩,⟨(R u114 Z929 114),(R u37 Z1915 37),(R u114 Z2792 114),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u116 (R u92 Z1024 92) 116),(R u101 Z1985 101),Z2842⟩,⟨⟨Z181,Z4000,Z181,Z181⟩,(R Z1229 u96 96),(R Z2164 u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z484,Z4099,Z484,Z484⟩,Z1544,Z2344,Z3458⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1812 u115 115),Z2483,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3915 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),Z2025,Z2894⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4024,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R Z1309 u28 28) u30 30),(R Z2220 u123 123),Z3301⟩,⟨⟨Z520,Z4119,Z520,Z520⟩,(R u79 Z1595 79),Z2372,Z3521⟩,⟨(R u79 Z775 79),(R u116 Z1850 116),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3937 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),Z2051,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,(R (R Z1366 u28 28) u59 59),Z2263,Z3327⟩,⟨⟨Z548,Z4139,Z548,Z548⟩,(R u101 (R u65 Z1692 65) 101),(R Z2408 u15 15),Z3577⟩,⟨Z894,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),Z3784⟩⟩,⟨⟨⟨Z157,(R Z3959 u78 78),Z157,Z157⟩,Z1189,(R u121 Z2100 121),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z463,Z4064,Z463,Z463⟩,(R (R u92 Z1441 92) u96 96),(R u101 Z2304 101),Z3427⟩,⟨(R u92 Z594 92),Z1756,(R u79 Z2428 79),Z3635⟩,⟨(R u51 Z943 51),(R u101 Z1935 101),(R u114 Z2796 114),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u51 Z956 51),(R u101 Z1941 101),Z2806⟩,⟨⟨Z162,Z3984,Z162,Z162⟩,(R u32 Z1197 32),(R (R Z2138 u44 44) u58 58),Z3198⟩,⟨⟨Z471,Z4083,Z471,Z471⟩,(R u21 Z1461 21),Z2329,Z3434⟩,⟨(R u92 Z607 92),Z1770,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1061 85),(R u101 Z1996 101),Z2862⟩,⟨⟨Z186,(R Z4011 u60 60),Z186,Z186⟩,(R u57 Z1245 57),Z2170,(R Z3258 u123 123)⟩,⟨⟨Z500,Z4104,Z500,Z500⟩,Z1553,Z2349,Z3500⟩,⟨(R (R Z694 u16 16) u30 30),Z1819,Z2488,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),Z2031,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z334 79),(R Z4031 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2252,(R Z3313 u96 96)⟩,⟨⟨(R Z533 u15 15),Z4124,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z2381 u78 78),Z3540⟩,⟨Z821,(R u37 Z1873 37),(R u116 (R u114 Z2687 114) 116),Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3944 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),Z2057,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z411 1),Z4051,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1393 u123 123),Z2268,Z3339⟩,⟨⟨(R u79 Z556 79),(R Z4157 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1723,Z2414,Z3610⟩,⟨(R Z908 u50 50),(R u37 Z1907 37),Z2767,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z985 u115 115),(R u37 Z1960 37),Z2814⟩,⟨⟨Z174,Z3992,Z174,Z174⟩,(R u32 Z1202 32),(R (R Z2143 u44 44) u58 58),(R Z3206 u122 122)⟩,⟨⟨Z475,Z4091,Z475,Z475⟩,(R u85 Z1478 85),Z2335,Z3445⟩,⟨Z613,(R u51 Z1775 51),Z2463,Z3660⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3900,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),Z2009,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z258,Z4016,Z258,Z258⟩,(R u121 Z1268 121),(R (R Z2193 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨⟨(R Z507 u78 78),Z4110,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u32 Z1560 32),Z2354,Z3509⟩,⟨(R u79 Z756 79),(R (R Z1839 u44 44) u52 52),(R u116 (R u114 Z2580 114) 116),Z3713⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3928,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),Z2042,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z349 u69 69),Z4036,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1331,Z2256,Z3318⟩,⟨⟨Z541,(R Z4130 u60 60),Z541,Z541⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2387,Z3566⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1880 37),(R u116 Z2691 116),Z3758⟩⟩,⟨⟨⟨Z146,(R Z3949 u78 78),Z146,Z146⟩,(R u85 Z1167 85),(R u57 Z2067 57),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1428 92),Z2275,Z3378⟩,⟨⟨Z567,Z4161,Z567,Z567⟩,(R Z1737 u50 50),(R u79 Z2418 79),Z3615⟩,⟨(R u114 Z925 114),(R u37 Z1911 37),(R Z2778 u50 50),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1972 37),Z2830⟩,⟨⟨Z178,Z3997,Z178,Z178⟩,Z1220,Z2156,Z3211⟩,⟨⟨Z479,Z4096,Z479,Z479⟩,(R u85 Z1493 85),Z2341,Z3452⟩,⟨(R u79 Z656 79),Z1798,Z2479,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3906,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,Z2019,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z286,Z4021,Z286,Z286⟩,Z1282,Z2205,Z3295⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,(R Z1579 u15 15),Z2366,Z3515⟩,⟨(R u79 Z772 79),(R (R Z1843 u44 44) u52 52),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,Z2046,(R u121 Z2942 121)⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,(R (R Z1363 u28 28) u59 59),Z2260,Z3323⟩,⟨⟨(R u79 Z545 79),Z4136,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2399,Z3572⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37),Z3762⟩⟩,⟨⟨⟨Z151,(R Z3955 u78 78),Z151,Z151⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨⟨Z459,Z4061,Z459,Z459⟩,(R u92 Z1435 92),(R u37 Z2291 37),Z3412⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4165 u60 60),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1753,Z2425,Z3619⟩,⟨Z930,(R u101 Z1932 101),Z2793,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u116 Z1028 116),(R u101 Z1986 101),Z2852⟩,⟨⟨Z182,Z4007,Z182,Z182⟩,(R Z1230 u96 96),(R Z2166 u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,(R (R Z1547 u78 78) u96 96),Z2345,Z3488⟩,⟨Z678,(R Z1814 u115 115),Z2484,Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3918 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1082 21),Z2026,(R u116 Z2903 116)⟩,⟨⟨Z300,Z4025,Z300,Z300⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2221 u123 123),Z3302⟩,⟨⟨Z521,Z4120,Z521,Z521⟩,(R u79 Z1596 79),(R Z2377 u78 78),Z3522⟩,⟨(R u79 Z776 79),(R u116 Z1852 116),(R (R u51 Z2620 51) u59 59),Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3938,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),Z2052,(R u116 (R u92 Z3096 92) 116)⟩,⟨⟨Z404,Z4046,Z404,Z404⟩,(R Z1367 u59 59),Z2264,Z3328⟩,⟨⟨(R u79 Z550 79),Z4140,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2409,Z3578⟩,⟨Z897,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3786⟩⟩,⟨⟨⟨Z158,(R Z3960 u78 78),Z158,Z158⟩,(R u32 Z1191 32),(R u121 Z2102 121),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z465,Z4079,Z465,Z465⟩,(R (R u92 Z1442 92) u96 96),(R u101 Z2311 101),Z3428⟩,⟨(R u92 Z597 92),(R u114 Z1757 114),Z2429,Z3637⟩,⟨Z944,(R u101 Z1936 101),(R u114 Z2797 114),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,Z957,Z1957,(R u51 Z2811 51)⟩,⟨⟨Z164,Z3985,Z164,Z164⟩,(R u32 Z1199 32),(R (R Z2140 u44 44) u58 58),Z3200⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,(R u21 Z1467 21),Z2330,Z3436⟩,⟨(R u92 Z608 92),(R u51 Z1771 51),(R (R Z2459 u16 16) u64 64),Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u101 Z1997 101),Z2863⟩,⟨⟨Z190,(R Z4012 u60 60),Z190,Z190⟩,(R u57 Z1248 57),Z2181,(R Z3259 u123 123)⟩,⟨⟨Z501,Z4105,Z501,Z501⟩,(R u32 Z1554 32),Z2350,Z3501⟩,⟨(R (R Z695 u16 16) u30 30),Z1822,(R u116 (R u114 Z2570 114) 116),Z3708⟩⟩,⟨⟨⟨Z87,Z3924,Z87,Z87⟩,(R u85 Z1104 85),Z2033,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z335 79),Z4032,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 Z1325 92),Z2253,(R Z3315 u96 96)⟩,⟨⟨(R Z534 u15 15),Z4127,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2382,Z3546⟩,⟨(R (R Z829 u78 78) u96 96),(R u37 Z1875 37),(R u116 (R u114 Z2688 114) 116),Z3755⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3945 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),Z2058,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z415 1),Z4052,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 Z1422 92),Z2269,Z3341⟩,⟨⟨(R u79 Z557 79),Z4158,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1725,(R u79 Z2415 79),Z3612⟩,⟨Z921,(R u37 Z1908 37),Z2768,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u37 Z1961 37),Z2815⟩,⟨⟨Z175,Z3993,Z175,Z175⟩,Z1205,Z2144,(R Z3207 u122 122)⟩,⟨⟨Z476,Z4092,Z476,Z476⟩,(R u85 Z1481 85),Z2336,Z3446⟩,⟨Z618,(R u51 Z1782 51),Z2466,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1069 85),Z2011,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z264,Z4017,Z264,Z264⟩,(R u121 Z1271 121),(R (R Z2194 u44 44) u59 59),Z3291⟩,⟨⟨(R Z508 u78 78),(R Z4111 u60 60),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u32 Z1562 32),Z2356,Z3510⟩,⟨(R u79 Z761 79),(R Z1840 u44 44),(R u116 (R u114 Z2583 114) 116),Z3715⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3929,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),Z2043,(R u121 Z2939 121)⟩,⟨⟨Z353,Z4037,Z353,Z353⟩,(R Z1339 u122 122),Z2257,Z3319⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2388,Z3568⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1885 37),(R u116 Z2693 116),Z3759⟩⟩,⟨⟨⟨Z148,(R Z3950 u78 78),Z148,Z148⟩,(R u85 Z1168 85),(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),Z4056,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1429 92),Z2276,Z3385⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4162 u60 60),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1749,Z2420,Z3616⟩,⟨(R u114 Z927 114),(R u37 Z1912 37),(R u114 Z2790 114),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1974 37),Z2840⟩,⟨⟨Z179,Z3998,Z179,Z179⟩,Z1224,Z2158,Z3227⟩,⟨⟨Z480,(R Z4097 u60 60),Z480,Z480⟩,Z1496,Z2342,Z3454⟩,⟨(R u79 Z657 79),Z1800,Z2480,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3908,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),Z2022,(R u116 Z2890 116)⟩,⟨⟨Z289,Z4022,Z289,Z289⟩,Z1288,(R Z2217 u123 123),Z3296⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,(R u79 Z1591 79),Z2367,Z3517⟩,⟨(R u79 Z773 79),(R (R Z1844 u44 44) u52 52),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3721⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),Z2047,(R u121 Z2943 121)⟩,⟨⟨Z401,Z4041,Z401,Z401⟩,(R (R Z1364 u28 28) u59 59),Z2261,Z3325⟩,⟨⟨Z546,Z4137,Z546,Z546⟩,(R u37 (R u1 Z1677 1) 37),(R Z2404 u15 15),Z3574⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37),Z3763⟩⟩,⟨⟨⟨Z155,(R Z3957 u78 78),Z155,Z155⟩,Z1182,(R u121 Z2093 121),Z3158⟩,⟨⟨Z460,(R Z4062 u60 60),Z460,Z460⟩,(R u92 Z1436 92),(R u37 Z2296 37),Z3417⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4166 u60 60),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u114 Z1754 114),(R u79 Z2426 79),Z3620⟩,⟨Z936,(R u101 Z1933 101),Z2794,Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,(R u21 Z1046 21),(R u101 Z1987 101),(R Z2855 u115 115)⟩,⟨⟨Z183,Z4008,Z183,Z183⟩,Z1235,(R Z2167 u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z489,Z4101,Z489,Z489⟩,(R (R Z1549 u78 78) u96 96),Z2346,Z3491⟩,⟨Z689,(R Z1815 u115 115),Z2485,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3920,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),Z2028,Z2909⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4028,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2222 u123 123),Z3304⟩,⟨⟨Z522,(R Z4121 u60 60),Z522,Z522⟩,Z1597,(R Z2378 u78 78),Z3524⟩,⟨(R u79 Z808 79),(R u116 Z1854 116),(R u116 (R u114 Z2684 114) 116),Z3742⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3939,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),Z2053,(R u116 (R u92 Z3098 92) 116)⟩,⟨⟨Z405,(R Z4047 u60 60),Z405,Z405⟩,(R u92 Z1370 92),Z2265,Z3331⟩,⟨⟨(R u79 Z551 79),Z4154,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u101 (R u65 Z1703 65) 101),Z2411,Z3579⟩,⟨Z900,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3787⟩⟩,⟨⟨⟨Z159,Z3981,Z159,Z159⟩,(R u32 Z1193 32),(R u121 Z2106 121),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z466,Z4080,Z466,Z466⟩,(R (R u92 Z1445 92) u96 96),(R u101 Z2317 101),Z3430⟩,⟨(R u92 Z601 92),(R u114 Z1758 114),Z2435,Z3639⟩,⟨(R u51 Z945 51),(R u101 Z1938 101),(R u114 Z2798 114),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z979,Z1958,(R u51 Z2812 51)⟩,⟨⟨Z172,Z3986,Z172,Z172⟩,(R u32 Z1200 32),(R (R Z2141 u44 44) u58 58),Z3204⟩,⟨⟨Z473,Z4085,Z473,Z473⟩,(R Z1470 u30 30),Z2332,Z3437⟩,⟨(R u92 Z610 92),(R u51 Z1773 51),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1064 85),(R u101 Z1998 101),Z2869⟩,⟨⟨Z191,Z4014,Z191,Z191⟩,(R u57 Z1251 57),Z2188,(R Z3260 u123 123)⟩,⟨⟨Z505,Z4108,Z505,Z505⟩,(R u32 Z1557 32),Z2351,Z3505⟩,⟨(R (R Z697 u16 16) u30 30),Z1825,(R u116 (R u114 Z2571 114) 116),Z3710⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,(R u85 Z1105 85),Z2034,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z344 79),Z4033,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 Z1326 92),Z2254,(R Z3316 u96 96)⟩,⟨⟨(R Z538 u15 15),Z4128,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2383,Z3563⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1876 37),(R u116 (R u114 Z2689 114) 116),Z3756⟩⟩,⟨⟨⟨Z139,(R Z3947 u78 78),Z139,Z139⟩,(R u85 Z1158 85),Z2060,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z417 1),Z4053,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1423 92),Z2273,Z3351⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,Z1727,Z2416,Z3613⟩,⟨Z923,(R u37 Z1909 37),Z2769,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,(R u37 Z1969 37),(R u51 Z2823 51)⟩,⟨⟨Z176,Z3994,Z176,Z176⟩,Z1214,Z2150,(R Z3209 u122 122)⟩,⟨⟨Z477,Z4093,Z477,Z477⟩,(R u85 Z1487 85),Z2339,Z3447⟩,⟨(R (R Z640 u5 5) u15 15),(R u51 Z1785 51),Z2474,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1073 85),Z2016,(R Z2883 u64 64)⟩,⟨⟨(R Z270 u5 5),Z4018,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),Z3292⟩,⟨⟨(R Z510 u78 78),Z4112,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1566,Z2358,Z3512⟩,⟨(R u79 Z768 79),(R Z1841 u52 52),(R (R u114 Z2592 114) u122 122),Z3716⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3930,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1111 85),Z2044,(R u121 Z2940 121)⟩,⟨⟨(R Z378 u16 16),Z4038,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1341,Z2258,Z3321⟩,⟨⟨(R u79 Z543 79),Z4132,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1659,Z2390,Z3569⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R u116 (R Z2698 u115 115) 116),Z3760⟩⟩,⟨⟨⟨Z149,(R Z3951 u78 78),Z149,Z149⟩,(R u85 Z1169 85),(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z449 65),Z4059,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1430 92),(R u37 Z2278 37),Z3395⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4163,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1751,(R u79 Z2421 79),Z3617⟩,⟨(R u114 Z928 114),(R u37 Z1913 37),(R u114 Z2791 114),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1015 u28 28) u52 52),Z1983,Z2841⟩,⟨⟨Z180,Z3999,Z180,Z180⟩,Z1227,Z2161,Z3231⟩,⟨⟨Z481,(R Z4098 u60 60),Z481,Z481⟩,Z1533,Z2343,Z3456⟩,⟨(R u79 Z660 79),Z1809,Z2482,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1079 21),Z2023,Z2893⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4023,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1296,(R Z2219 u123 123),Z3298⟩,⟨⟨Z516,Z4118,Z516,Z516⟩,Z1592,Z2369,Z3519⟩,⟨(R u79 Z774 79),(R u116 Z1847 116),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3936,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1131 21),Z2048,(R u121 Z2944 121)⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,(R (R Z1365 u28 28) u59 59),Z2262,Z3326⟩,⟨⟨Z547,(R Z4138 u60 60),Z547,Z547⟩,(R u37 (R u1 Z1678 1) 37),(R Z2406 u15 15),Z3575⟩,⟨Z883,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z3764⟩⟩,⟨⟨⟨Z156,(R (R Z3958 u60 60) u78 78),Z156,Z156⟩,(R u32 Z1187 32),(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z462,Z4063,Z462,Z462⟩,(R u92 Z1440 92),Z2299,Z3424⟩,⟨⟨Z592,Z4167,Z592,Z592⟩,(R u114 Z1755 114),(R u79 Z2427 79),Z3632⟩,⟨Z941,(R u101 Z1934 101),Z2795,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R Z2858 u115 115)⟩,⟨⟨Z184,Z4009,Z184,Z184⟩,(R u57 Z1239 57),(R Z2168 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z495,Z4102,Z495,Z495⟩,(R (R Z1550 u78 78) u96 96),Z2347,Z3495⟩,⟨(R (R Z692 u16 16) u30 30),(R Z1817 u115 115),Z2486,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3921,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1086 21),Z2029,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z331 79),Z4029,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1312 u28 28) u58 58),Z2250,Z3307⟩,⟨⟨Z528,Z4122,Z528,Z528⟩,(R u79 Z1598 79),(R Z2379 u78 78),Z3525⟩,⟨(R u79 Z810 79),(R u116 Z1861 116),(R u116 (R u114 Z2685 114) 116),Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3942 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1143 21),Z2054,Z3105⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,(R u92 Z1373 92),Z2266,Z3333⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,(R u101 (R u65 Z1704 65) 101),(R u79 Z2412 79),Z3589⟩,⟨(R Z906 u50 50),Z1905,(R u101 (R u85 Z2746 85) 101),Z3789⟩⟩,⟨⟨⟨Z160,Z3982,Z160,Z160⟩,Z1195,Z2117,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z469,Z4081,Z469,Z469⟩,(R (R u92 Z1446 92) u96 96),(R u101 Z2320 101),Z3432⟩,⟨(R u92 Z603 92),Z1760,Z2437,Z3641⟩,⟨(R u51 Z946 51),(R u101 Z1939 101),Z2799,Z3833⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
