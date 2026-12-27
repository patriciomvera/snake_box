import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2610571 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1531270608053633044) (lf 141838207991812) (lf 141838207991812)) (node (lf 14295408787) (lf 1639378441399271468) (lf 14295408787) (lf 14295408787)) (node (lf 1417261) (lf 3211535) (lf 1417261) (lf 1417261)) (node (lf 175926021685280) (lf 3408215) (lf 175926021685280) (lf 175926021685280))) (node (node (lf 1677795335) (lf 68725718605909) (lf 1677795335) (lf 1677795335)) (node (lf 14563877001) (lf 1974385) (lf 14563877001) (lf 14563877001)) (node (lf 4228243471) (lf 3309863) (lf 4228243471) (lf 4228243471)) (node (lf 181425459019852) (lf 3424615) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 11610988677) (lf 15101321423) (lf 11610988677) (lf 11610988677)) (node (lf 6509830169) (lf 1007675) (lf 6509830169) (lf 6509830169)) (node (lf 132503030800529) (lf 3350935) (lf 132503030800529) (lf 132503030800529)) (node (lf 12322920488879407095822) (lf 3187075) (lf 12322920488879407095822) (lf 12322920488879407095822))) (node (node (lf 7674638256168252850316) (lf 129757942939812) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148121765) (lf 17249042672) (lf 12148121765) (lf 12148121765)) (node (lf 8389107771) (lf 3539273) (lf 8389107771) (lf 8389107771)) (node (lf 123709085573265) (lf 1376296) (lf 123709085573265) (lf 123709085573265)))) (node (node (node (lf 2483200005) (lf 22952001618) (lf 2483200005) (lf 2483200005)) (node (lf 14295408773) (lf 16980484301) (lf 14295408773) (lf 14295408773)) (node (lf 7315234853) (lf 3211543) (lf 7315234853) (lf 7315234853)) (node (lf 5704884293) (lf 3539287) (lf 5704884293) (lf 5704884293))) (node (node (lf 1677860873) (lf 68725718556749) (lf 1677860873) (lf 1677860873)) (node (lf 1794203) (lf 13577312605488242360368) (lf 1794203) (lf 1794203)) (node (lf 3288702993) (lf 3457321) (lf 3288702993) (lf 3288702993)) (node (lf 1679437) (lf 3309933) (lf 1679437) (lf 1679437))) (node (node (lf 1216014783430647814) (lf 1585320401457348640) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1319057) (lf 1711436586065559612) (lf 1319057) (lf 1319057)) (node (lf 1387141674136125460) (lf 3473729) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1712209) (lf 3416479) (lf 1712209) (lf 1712209))) (node (node (lf 10335977619) (lf 196819964198950) (lf 10335977619) (lf 10335977619)) (node (lf 3154452519) (lf 3195139) (lf 3154452519) (lf 3154452519)) (node (lf 8389107757) (lf 3293515) (lf 8389107757) (lf 8389107757)) (node (lf 132505178579089) (lf 1966192) (lf 132505178579089) (lf 132505178579089)))) (node (node (node (lf 7231862348606289805445) (lf 123709622493337) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1677910023) (lf 1957999) (lf 1677910023) (lf 1677910023)) (node (lf 11611185293) (lf 3473689) (lf 11611185293) (lf 11611185293)) (node (lf 13758931077) (lf 3318163) (lf 13758931077) (lf 13758931077))) (node (node (lf 92918464454791) (lf 1826911) (lf 92918464454791) (lf 92918464454791)) (node (lf 103364831641740) (lf 1007667) (lf 103364831641740) (lf 103364831641740)) (node (lf 62125695639569) (lf 3244331) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241755205) (lf 3408241) (lf 6241755205) (lf 6241755205))) (node (node (lf 13892722831) (lf 123709622460577) (lf 13892722831) (lf 13892722831)) (node (lf 10805780625) (lf 16980476092) (lf 10805780625) (lf 10805780625)) (node (lf 1482921) (lf 3178821) (lf 1482921) (lf 1482921)) (node (lf 6510223437) (lf 3359103) (lf 6510223437) (lf 6510223437))) (node (node (lf 46732801122323) (lf 860201) (lf 46732801122323) (lf 46732801122323)) (node (lf 10920940888539839889416) (lf 3293443) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12685058221) (lf 3178833) (lf 12685058221) (lf 12685058221)) (lf 6107603027))) (node (node (node (lf 2617434119) (lf 14967070875) (lf 2617434119) (lf 2617434119)) (node (lf 1261021641035644936) (lf 7584210991) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1433647) (lf 3227941) (lf 1433647) (lf 1433647)) (node (lf 180326886932548) (lf 3473761) (lf 180326886932548) (lf 180326886932548))) (node (node (lf 9731940485) (lf 6510338127) (lf 9731940485) (lf 9731940485)) (node (lf 122056529363086) (lf 1024123) (lf 122056529363086) (lf 122056529363086)) (node (lf 132503030849681) (lf 3391797) (lf 132503030849681) (lf 132503030849681)) (node (lf 1062963875027648652) (lf 3506545) (lf 1062963875027648652) (lf 1062963875027648652))) (node (node (lf 82208726765350394861289480) (lf 1153045214162190496) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 29140078370853) (lf 210014909087806) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685107355) (lf 3408201) (lf 12685107355) (lf 12685107355)) (node (lf 6510223377) (lf 3473791) (lf 6510223377) (lf 6510223377))) (node (node (lf 46732801122309) (lf 1941613) (lf 46732801122309) (lf 46732801122309)) (node (lf 483373) (lf 3449251) (lf 483373) (lf 483373)) (node (lf 516155) (lf 3473749) (lf 516155) (lf 516155)) (lf 1744981)))) (node (node (node (node (lf 9798992004) (lf 14497259668) (lf 9798992004) (lf 9798992004)) (node (lf 10268876933) (lf 16980517101) (lf 10268876933) (lf 10268876933)) (node (lf 3288703013) (lf 3457297) (lf 3288703013) (lf 3288703013)) (node (lf 175926021586976) (lf 3424599) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 2751537159) (lf 53332555767885) (lf 2751537159) (lf 2751537159)) (node (lf 972865490711117960) (lf 13577312605488510992464) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16040452239) (lf 3375401) (lf 16040452239) (lf 16040452239)) (node (lf 1695949) (lf 3457383) (lf 1695949) (lf 1695949))) (node (node (lf 13758472325) (lf 123160269373646) (lf 13758472325) (lf 13758472325)) (node (lf 6509830161) (lf 2072701) (lf 6509830161) (lf 6509830161)) (node (lf 3959857203) (lf 3375425) (lf 3959857203) (lf 3959857203)) (node (lf 14966989007) (lf 3219847) (lf 14966989007) (lf 14966989007))) (node (node (lf 7674638256168252850312) (lf 196819964199010) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11611185285) (lf 17249042656) (lf 11611185285) (lf 11611185285)) (node (lf 68723570860085) (lf 3162443) (lf 68723570860085) (lf 68723570860085)) (node (lf 132505178595473) (lf 1474612) (lf 132505178595473) (lf 132505178595473)))) (node (node (node (lf 4630683653) (lf 188022797254678) (lf 4630683653) (lf 4630683653)) (node (lf 14295670933) (lf 16980484269) (lf 14295670933) (lf 14295670933)) (node (lf 7315365933) (lf 3375385) (lf 7315365933) (lf 7315365933)) (node (lf 5704818693) (lf 3178845) (lf 5704818693) (lf 5704818693))) (node (node (lf 2751602697) (lf 105181121531399715726983244) (lf 2751602697) (lf 2751602697)) (node (lf 12684845197) (lf 13577312604388730732592) (lf 12684845197) (lf 12684845197)) (node (lf 7583703085) (lf 3506473) (lf 7583703085) (lf 7583703085)) (node (lf 5436448837) (lf 3342701) (lf 5436448837) (lf 5436448837))) (node (node (lf 9731956871) (lf 1585320401457250336) (lf 9731956871) (lf 9731956871)) (node (lf 1843361) (lf 1711436585126035516) (lf 1843361) (lf 1843361)) (node (lf 1387137825643986964) (lf 3506497) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510223439) (lf 3441021) (lf 6510223439) (lf 6510223439))) (node (node (lf 1220629) (lf 1908841) (lf 1220629) (lf 1220629)) (node (lf 2751782919) (lf 3227907) (lf 2751782919) (lf 2751782919)) (node (lf 68723570810925) (lf 3342667) (lf 68723570810925) (lf 68723570810925)) (node (lf 132506252353681) (lf 2064508) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 1105927) (lf 14564360344) (lf 1105927) (lf 1105927)) (node (lf 1252013892092182534) (lf 925807) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 15906349229) (lf 3490073) (lf 15906349229) (lf 15906349229)) (node (lf 14295801989) (lf 3375457) (lf 14295801989) (lf 14295801989))) (node (node (lf 84122371432581) (lf 6510338139) (lf 84122371432581) (lf 84122371432581)) (node (lf 14966546575) (lf 811091) (lf 14966546575) (lf 14966546575)) (node (lf 7583703057) (lf 3309867) (lf 7583703057) (lf 7583703057)) (node (lf 7315497029) (lf 3441009) (lf 7315497029) (lf 7315497029))) (node (node (lf 11745222791) (lf 1013431976446263456) (lf 11745222791) (lf 11745222791)) (node (lf 15100813465) (lf 140754468831420) (lf 15100813465) (lf 15100813465)) (node (lf 1482905) (lf 3227973) (lf 1482905) (lf 1482905)) (node (lf 7583965261) (lf 3383707) (lf 7583965261) (lf 7583965261))) (node (node (lf 29138736029701) (lf 7584161833) (lf 29138736029701) (lf 29138736029701)) (node (lf 10920940892388331929608) (lf 3326211) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 16980091061) (lf 3375445) (lf 16980091061) (lf 16980091061)) (lf 5704933395))) (node (node (node (lf 108861181722759) (lf 14899962010) (lf 108861181722759) (lf 108861181722759)) (node (lf 1261025489527685128) (lf 909391) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4228259887) (lf 3309861) (lf 4228259887) (lf 4228259887)) (node (lf 180326886834184) (lf 3490145) (lf 180326886834184) (lf 180326886834184))) (node (node (lf 95117487743109) (lf 778331) (lf 95117487743109) (lf 95117487743109)) (node (lf 14899478670) (lf 8389615707) (lf 14899478670) (lf 14899478670)) (node (lf 97318390276241) (lf 3424565) (lf 97318390276241) (lf 97318390276241)) (node (lf 1695823) (lf 3539313) (lf 1695823) (lf 1695823))) (node (node (lf 82209907429036952849072136) (lf 15839592644) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1315075283132653572) (lf 210014908956734) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12617998490) (lf 3424585) (lf 12617998490) (lf 12617998490)) (node (lf 7583965201) (lf 3506559) (lf 7583965201) (lf 7583965201))) (node (node (lf 10182981059645083369476) (lf 68727060930637) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 163831125229612) (lf 3514795) (lf 163831125229612) (lf 163831125229612)) (node (lf 516143) (lf 3490133) (lf 516143) (lf 516143)) (lf 51132995510293)))) (node (node (node (node (lf 1409359877) (lf 14295793812) (lf 1409359877) (lf 1409359877)) (node (lf 14295441557) (lf 16175177933) (lf 14295441557) (lf 14295441557)) (node (lf 7315267629) (lf 3522833) (lf 7315267629) (lf 7315267629)) (node (lf 175925887369248) (lf 3473751) (lf 175925887369248) (lf 175925887369248))) (node (node (lf 1677795333) (lf 68725987057749) (lf 1677795333) (lf 1677795333)) (node (lf 1269907) (lf 13577312605488510992432) (lf 1269907) (lf 1269907)) (node (lf 130853696299150) (lf 3408169) (lf 130853696299150) (lf 130853696299150)) (node (lf 1794253) (lf 3178861) (lf 1794253) (lf 1794253))) (node (node (lf 13758734477) (lf 1843297) (lf 13758734477) (lf 13758734477)) (node (lf 1297089471455625232) (lf 1711436586065690716) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1482805) (lf 3408193) (lf 1482805) (lf 1482805)) (node (lf 14027448463) (lf 3375485) (lf 14027448463) (lf 14027448463))) (node (node (lf 7674638256168252833928) (lf 1612349146718289958) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148056197) (lf 3162371) (lf 12148056197) (lf 12148056197)) (node (lf 4094074925) (lf 3244363) (lf 4094074925) (lf 4094074925)) (node (lf 132506252353741) (lf 1736788) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 4630814725) (lf 22951903254) (lf 4630814725) (lf 4630814725)) (node (lf 117110136283269) (lf 15906480301) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685025453) (lf 3408153) (lf 12685025453) (lf 12685025453)) (node (lf 1459212463857246212) (lf 3277149) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 2751668233) (lf 12839366271999406669900) (lf 2751668233) (lf 2751668233)) (node (lf 87971266199692) (lf 1007715) (lf 87971266199692) (lf 87971266199692)) (node (lf 3288670225) (lf 3522857) (lf 3288670225) (lf 3288670225)) (node (lf 6241787981) (lf 3285391) (lf 6241787981) (lf 6241787981))) (node (node (lf 96216999387271) (lf 1585320401323032608) (lf 96216999387271) (lf 96216999387271)) (node (lf 15100813465) (lf 17181941996) (lf 15100813465) (lf 15100813465)) (node (lf 1387141674136010772) (lf 3522881) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 7583965263) (lf 3473789) (lf 7583965263) (lf 7583965263))) (node (node (lf 29138736029715) (lf 925801) (lf 29138736029715) (lf 29138736029715)) (node (lf 1324083581899038726) (lf 3252619) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12685107381) (lf 3359055) (lf 12685107381) (lf 12685107381)) (lf 1080978823360118928))) (node (node (node (lf 1543577607) (lf 15034163352) (lf 1543577607) (lf 1543577607)) (node (lf 1253401) (lf 7584211023) (lf 1253401) (lf 1253401)) (node (lf 15906218125) (lf 3522841) (lf 15906218125) (lf 15906218125)) (node (lf 1687751) (lf 3408225) (lf 1687751) (lf 1687751))) (node (node (lf 92918464454789) (lf 6510338127) (lf 92918464454789) (lf 92918464454789)) (node (lf 10738679950) (lf 811059) (lf 10738679950) (lf 10738679950)) (node (lf 97318524493969) (lf 3326251) (lf 97318524493969) (lf 97318524493969)) (node (lf 7315628109) (lf 3457393) (lf 7315628109) (lf 7315628109))) (node (node (lf 13892706439) (lf 1153045214564909216) (lf 13892706439) (lf 13892706439)) (node (lf 15100813457) (lf 7449862207) (lf 15100813457) (lf 15100813457)) (node (lf 1384601) (lf 3342661) (lf 1384601) (lf 1384601)) (node (lf 62128917192781) (lf 3408255) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 46730922074117) (lf 16175145129) (lf 46730922074117) (lf 46730922074117)) (node (lf 10920940892388331913224) (lf 3350935) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16980091053) (lf 3391829) (lf 16980091053) (lf 16980091053)) (lf 745555))) (node (node (node (lf 1122313) (lf 53332555817045) (lf 1122313) (lf 1122313)) (node (lf 1261025489527668744) (lf 909359) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7449485359) (lf 3326245) (lf 7449485359) (lf 7449485359)) (node (lf 180326886932488) (lf 3514795) (lf 180326886932488) (lf 180326886932488))) (node (node (lf 11611021453) (lf 778319) (lf 11611021453) (lf 11611021453)) (node (lf 1318945) (lf 8389615675) (lf 1318945) (lf 1318945)) (node (lf 132503030833321) (lf 3506485) (lf 132503030833321) (lf 132503030833321)) (node (lf 7449747535) (lf 3252619) (lf 7449747535) (lf 7449747535))) (node (node (lf 82209907429036952849055752) (lf 15839592612) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1315079681447600132) (lf 210014103650366) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1548349) (lf 3457353) (lf 1548349) (lf 1548349)) (node (lf 101553901350691461298487312) (lf 1179664) (lf 101553901350691461298487312) (lf 101553901350691461298487312))) (node (node (lf 10268876947) (lf 68727060930605) (lf 10268876947) (lf 10268876947)) (node (lf 1433773) (lf 3547567) (lf 1433773) (lf 1433773)) (node (lf 4228358177) (lf 3539285) (lf 4228358177) (lf 4228358177)) (lf 1531274456545771588)))) (node (node (node (node (lf 4630585349) (lf 118761551593620) (lf 4630585349) (lf 4630585349)) (node (lf 12147925125) (lf 139104396091597) (lf 12147925125) (lf 12147925125)) (node (lf 4094009381) (lf 3277077) (lf 4094009381) (lf 4094009381)) (node (lf 1613893) (lf 3490135) (lf 1613893) (lf 1613893))) (node (node (lf 22541666230281) (lf 68725987057741) (lf 22541666230281) (lf 22541666230281)) (node (lf 1532059) (lf 13577312605488510795824) (lf 1532059) (lf 1532059)) (node (lf 7583703087) (lf 3424553) (lf 7583703087) (lf 7583703087)) (node (lf 14631420108) (lf 3244397) (lf 14631420108) (lf 14631420108))) (node (node (lf 1171471) (lf 1585320401457348688) (lf 1171471) (lf 1171471)) (node (lf 1319065) (lf 1711436586065690684) (lf 1319065) (lf 1319065)) (node (lf 1387141674136125476) (lf 3440961) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 14966972559) (lf 3391869) (lf 14966972559) (lf 14966972559))) (node (node (lf 1543675923) (lf 196819561496614) (lf 1543675923) (lf 1543675923)) (node (lf 810742502202318980) (lf 3187075) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8389107765) (lf 3260747) (lf 8389107765) (lf 8389107765)) (node (lf 123709085556881) (lf 1835104) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 13221798021) (lf 22952001558) (lf 13221798021) (lf 13221798021)) (node (lf 1677910035) (lf 1135039063399170220) (lf 1677910035) (lf 1677910035)) (node (lf 12684992677) (lf 3424537) (lf 12684992677) (lf 12684992677)) (node (lf 14295867589) (lf 3293533) (lf 14295867589) (lf 14295867589))) (node (node (lf 84122371432583) (lf 12839492374438441861196) (lf 84122371432583) (lf 84122371432583)) (node (lf 103364831690900) (lf 1007699) (lf 103364831690900) (lf 103364831690900)) (node (lf 7583703081) (lf 3162411) (lf 7583703081) (lf 7583703081)) (node (lf 7315529805) (lf 3375473) (lf 7315529805) (lf 7315529805))) (node (node (lf 11745239183) (lf 123710025179345) (lf 11745239183) (lf 11745239183)) (node (lf 15100813457) (lf 17181941948) (lf 15100813457) (lf 15100813457)) (node (lf 103366241058964) (lf 3547567) (lf 103366241058964) (lf 103366241058964)) (node (lf 62128917192783) (lf 3539325) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 46730922074131) (lf 7584161833) (lf 46730922074131) (lf 46730922074131)) (node (lf 1384489) (lf 3260675) (lf 1384489) (lf 1384489)) (node (lf 16980091067) (lf 3457359) (lf 16980091067) (lf 16980091067)) (lf 696403))) (node (node (node (lf 1543626759) (lf 6376104027) (lf 1543626759) (lf 1543626759)) (node (lf 1261025489527685140) (lf 7584211023) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8707709976289488437388) (lf 3293473) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436383241) (lf 3440993) (lf 5436383241) (lf 5436383241))) (node (node (lf 1155085) (lf 794719) (lf 1155085) (lf 1155085)) (node (lf 14899478682) (lf 679987) (lf 14899478682) (lf 14899478682)) (node (lf 132503030849705) (lf 3375413) (lf 132503030849705) (lf 132503030849705)) (node (lf 15906480269) (lf 3482023) (lf 15906480269) (lf 15906480269))) (node (node (lf 13892968591) (lf 1153045214564843680) (lf 13892968591) (lf 13892968591)) (node (lf 1351717) (lf 210014909087838) (lf 1351717) (lf 1351717)) (node (lf 12080971928) (lf 3375433) (lf 12080971928) (lf 12080971928)) (node (lf 7584096337) (lf 3441023) (lf 7584096337) (lf 7584096337))) (node (node (lf 46732801155093) (lf 16108036264) (lf 46732801155093) (lf 46732801155093)) (node (lf 11342749833) (lf 3416479) (lf 11342749833) (lf 11342749833)) (node (lf 1135011022429913260) (lf 3424597) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 679955))) (node (node (node (lf 22541666164743) (lf 68725987057755) (lf 22541666164743) (lf 22541666164743)) (node (lf 14563877013) (lf 132507191861423) (lf 14563877013) (lf 14563877013)) (node (lf 7449468967) (lf 3227943) (lf 7449468967) (lf 7449468967)) (node (lf 1477237857751433224) (lf 3359079) (lf 1477237857751433224) (lf 1477237857751433224))) (node (node (lf 13758505101) (lf 15101321435) (lf 13758505101) (lf 13758505101)) (node (lf 2214797329) (lf 1007707) (lf 2214797329) (lf 2214797329)) (node (lf 132503030833297) (lf 3522869) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731087) (lf 3449251) (lf 7449731087) (lf 7449731087))) (node (node (lf 6493974569610265067656) (lf 15839297700) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11611218085) (lf 141304224686305) (lf 11611218085) (lf 11611218085)) (node (lf 4094124085) (lf 3490121) (lf 4094124085) (lf 4094124085)) (node (lf 132506252353743) (lf 1245208) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 12147925139) (lf 1639371844329504812) (lf 12147925139) (lf 12147925139)) (node (lf 12483674284) (lf 3383707) (lf 12483674284) (lf 12483674284)) (node (lf 175926021685296) (lf 3359063) (lf 175926021685296) (lf 175926021685296)) (lf 1531274456545771540)))))
set_option maxRecDepth 65536 in
private def p2610571 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a1f6c2350411 0xb6a1f7c30f077e 0x7bc10543f18572 0xbfc1bf820e87e7) (w 0xdfa1fac09b0616 0xf241e343f787a6 0xb621fdc39507f3 0xa0c16643fd8526)) (q (w 0xffe1fb830a859b 0xf42105c2b70415 0xf4c1b9440187a6 0xf241a2440386fe) (w 0x10161e98392868b 0x28a203c24b07a2 0xedc1c240a3819a 0xf241ba43a38746))) (q (q (w 0xdfa205c3950813 0x10361048405880a 0xd2c1cdc39d0735 0x10461a28338881f) (w 0x104e10482af05ad 0x24a20ac3d30685 0x31c05a40938612 0x105e1e983ae8613)) (q (w 0x684199839106d1 0x6fc209441981f6 0x3ec17a8334837f 0xb3e0b982ce866b) (w 0xb4a209c3c90671 0x10541e84287850e 0xe7e1e9839e882b 0x3ea20dc2b70401)))) (q (q (q (w 0x105c1e843338666 0xd161a283c687a3 0xf2419244178302 0x86412143258672) (w 0x10761df83828433 0xd6a20fc20907ae 0x6741cb8421877e 0xbaa211c24b072f)) (q (w 0xefc1934425877a 0x42128364864f 0xfec16444258342 0x109e11b820887f7) (w 0xdd61ba83c906b1 0x3fa10dc0a90435 0xbca0b7c16f02ea 0xfdc1e242f385ea))) (q (q (w 0xe1e1ce838685eb 0x924164817d07e1 0xbe41c983c507ae 0x8241bf838305fe) (w 0xbfe11282b903de 0x92a1c1c2b90591 0x103412443c983ae 0xfee1fd824887e3)) (q (w 0xb1a1a2c345058d 0xe741af440d84fa 0xbf418a432b8656 0xb2415781fe862b) (w 0xbe417d83cb06f6 0x217dc33b067a 0x7fa175c2ed05d6 0xf2c15b82f906ee))))) (q (q (q (q (w 0xbb617d82c90292 0x7bc0ff8403084d 0xbb60b382ec85f3 0xbb219dc0a7016d) (w 0x6cc16242ed80ee 0xb9c1d2827e8367 0xcb219ec1a106c6 0x9cc0ce432d85fa)) (q (w 0xbf419f435f83ae 0xdde1ac8198867f 0x1dc15882fb0291 0x3ea176c2ed02ce) (w 0xb40cd42fb8662 0xd961b281a08663 0x5b60b8816d01fd 0xeea1bdc3b70769))) (q (q (w 0xbf61a682ab05fa 0xd720a5c0770295 0xed6188835d876e 0xdd41004429813a) (w 0xb4214835e86eb 0xb9c17280008853 0xc441db832885cb 0xca6016809c85cf)) (q (w 0xbfa215c3ff0419 0x89417642ff846e 0xd1c1df830e885b 0x10be0f78426861f) (w 0x272218c2b105ad 0x294057443380e6 0x10de01e8060886b 0xf1c0a482b10591)))) (q (q (q (w 0x92a17bc2f70672 0xf1e1078339880a 0x1821dac3b50135 0x10142134439827e) (w 0x109e0c98206880b 0x204034c0a500d1 0x10f61e983228877 0x2ea21fc0a9015d)) (q (w 0x5ac1634441818e 0x5640bb416b84fa 0x5de096818482b3 0x98a221c02d01e5) (w 0x111e10684458566 0x18a224c1db0339 0xa4c16b444b809e 0xf461e882a8889b))) (q (q (w 0x7fa1bfc43d06fd 0x2c2201c3f30806 0xa7420c41118222 0xefc1d9429d8536) (w 0x113e1d782a8887b 0x56a1adc43d06b5 0x29c057415b814e 0x114613c825e887b)) (q (w 0x67a179c2f30001 0x13c05d44538056 0xaa41ad819c88ab 0xa9222bc1db0526) (w 0xd3c1a644598526 0x116e0f58064869b 0x100a1d0c3bf0741 0x8f40df43bf83de)))))) (q (q (q (q (q (w 0x100e1368456837f 0x2178c2f10001 0xbbc00042e985d2 0x3ee19780fa8003) (w 0x682177c3630341 0xda40d0432f86ce 0x6861b581a086c7 0x7021b3c36d0381)) (q (w 0xf4c1b341c186de 0xc0e1db830286cf 0xc4a0e0c3b70381 0xd3c1824313873a) (w 0x3ee1e080fa860b 0xba2177c3c105dd 0xef418c42e98786 0xc7e1de831e8633))) (q (q (w 0x21a7c3bd06a5 0xeb41974001875a 0xc5e1c88316865f 0xbc21a9c391071d) (w 0xe441b142f18722 0xc761a0831c86c7 0x7ce0f981f10849 0x5221a0c1d7033d)) (q (w 0xda620984090836 0x73e0e781d50341 0x6820eac12f0309 0xea4140436b843a) (w 0x4183436d86c6 0x46c08e82d88003 0xc1e1778370823b 0x99a000c00100f5)))) (q (q (q (w 0xb0416d407b8032 0xb40ce436f82f2 0xe3e0bc818086e3 0x3d2000c0670001) (w 0xb62033c09d05ce 0x78c03042c18582 0x5841c742e780a2 0x9361cb824c871f)) (q (w 0x7f21b7c36f0831 0xc3c04e41f183e2 0xe4620082da861f 0xe0a1cbc03900c1) (w 0xae41fd439d882e 0xd161a281808753 0x2741d6c3ef0495 0xef609c8060876f))) (q (q (w 0xf06124840b03fd 0x2c21e1c2b905ad 0x13c03043d3807e 0x17a1fdc13907df) (w 0x4a40c2405f8096 0x106e0b382c6882f 0x114222bc27904c1 0x6fc1b34451830e)) (q (w 0x6fe20083f7052e 0x100a1b3c3a304c5 0xe7c22343a38052 0xd5c0ce444787ee) (w 0x117e066825488bb 0x94a02bc0570175 0x71405d44618392 0x15e1208056838b))))) (q (q (q (q (w 0x2ea231c28304b9 0x4541474047808e 0x10360b4840c851f 0xa9a232c12f0551) (w 0xfc03242a786f6 0x59c0c041e983d2 0x11a601f80ac88cf 0x11ae0da82170341)) (q (w 0x3b2007c00f01cd 0x39e1318267023e 0x47e038807905e5 0x99e15c823705ad) (w 0xa3a236c1c304b1 0x35423441b7836e 0x73411e81be851f 0x47c1b581fc837f))) (q (q (w 0x7440e5802303e6 0x7ce03c81990336 0xdae10e82230341 0x7de0fb808f0419) (w 0xfca234c21304a9 0x7f21ffc09707fe 0xfe420482290366 0x37608180dc88df)) (q (w 0x48c14f81950035 0x48e23682548037 0xb720cac0bf082d 0x8ec16b429f87a2) (w 0x8f420c43d1857e 0x20c00144178476 0xcbc1c6407d80fa 0x11b608f81a08107)))) (q (q (q (w 0xc6e06d82f10635 0x3b617d831f01d9 0xa7a16ec23d05b9 0x8741e0429f83ae) (w 0x72c0cc42fb8466 0x45408980b0863f 0xbbc1c5822c8227 0x524004831a822b)) (q (w 0xba4049422d828e 0xbbe0c484248127 0xff2046c08d0409 0xc5404c438b8572) (w 0x9f613e8418884b 0x3d2218c4310291 0x3c12d4325864a 0x10440bf400f84ba))) (q (q (w 0x104605580b484bb 0x11c615d82210589 0x532239c0710125 0x1114104447581ae) (w 0x99c1eb841d0742 0x8dc1234267846e 0x1dc1b4444583ae 0xc3e187818488ef)) (q (w 0x98a23cc41f0899 0x11e41eb82b30742 0x5fa1d0c293089a 0xb5a1c5c38b082a) (w 0x7c211cc2390536 0x3ec1d241f18442 0x77618381dc882b 0x67a160c1790581))))))) (q (q (q (q (q (q (w 0x244179419f805a 0x58c1634307811e 0xae42264163857a 0x11ee0e7824a857b) (w 0x8ba233c0c108cd 0x6c4197c32f071a 0x5ec0bc8332871b 0x11be0f7846e88fb)) (q (w 0x992044c089084d 0x24404c4265855a 0xc1c1064099803e 0xb7623e82dc884f) (w 0x3d223fc2df059d 0x3740794027804e 0x7bc10640dd81e2 0x120e09982aa8903))) (q (q (w 0x7e4242c0cb08d1 0x1400480f4890f 0x3640b2814c8013 0x11ce03c84728913) (w 0x122140c1b50501 0x5407840498242 0x66a00ac20d0032 0x42c13f40f18046)) (q (w 0x122e1bd82a48243 0xb2a03dc07b01cd 0x59419940e782ce 0x29c07f448d82be) (w 0x2c4057803d091f 0x29405b449182de 0x11ce03b84728927 0xc6e00681650635)))) (q (q (q (w 0x10f60b7843d01fd 0x3fa177c18b05dd 0x4740bf433b8676 0x12560d68198823b) (w 0x69a24bc15107c5 0x69a24cc1e103ce 0x6fc22e449b8482 0x102e205844488bb)) (q (w 0xe22202c4050889 0x9ec13e4425884a 0x9f60c4832e84f7 0x115a08ec17b0239) (w 0xfe423b841b030e 0xe0419f847502ce 0xcbe03b81670712 0xbbc0e4847706ed))) (q (q (w 0x244118823d04a6 0x7bc10681f70412 0xae413a832f0196 0xbb4110816705c2) (w 0x84c1f5849707be 0xa176c1f902aa 0x82c0a4432f814a 0xcdc1fb84808417)) (q (w 0xb8e17682e286ef 0xd9a176c41504fd 0xab61d08209055a 0xc3a1b3c15507bd) (w 0xf7405f80290266 0x69c0f281e707d2 0x96412a8123047e 0x48e06580950426))))) (q (q (q (q (w 0x125c03b816703f2 0xd9c1f582e307ce 0xfac24b8367085a 0x69c0f2825885c7) (w 0x95612a823f0482 0x5fa187c0a90159 0xd6c15142fd85fa 0x80413e81fe86b7)) (q (w 0xcd417d847a84fb 0x10560f7816502fa 0x10b604883810419 0xe04222c40904f9) (w 0x1dc16181ef041a 0x8ec11e849706ce 0x32c230445785c6 0x8041bc835d0332))) (q (q (w 0x7bc0fc82ef0426 0x118624b8077012a 0x1dc0a4831b0295 0x8f411884608297) (w 0x115c04783e70476 0x1114216431b86ce 0x7bc11e823b0636 0xd9c17180770586)) (q (w 0xb7218dc237092e 0xe34117829706a6 0xa5c0b28430845f 0x8040d8838d045e) (w 0xe041c3840907b6 0x7bc1f983bf06ee 0xfdc104422f80ee 0x52c100837305bb)))) (q (q (q (w 0x125c03b80ef03de 0xd9c048808f0636 0x7bc16e83368297 0x52c158847886a7) (w 0xb0c0f7822f06a6 0xf9c16f83e9092e 0x52e1b3831b05c6 0x52c20f82bf0899)) (q (w 0x7bc1f382df07d2 0xffa0a5c31b05c6 0x10ba117c0770182 0x96a15fc37307ee) (w 0xa0c15f8201030e 0xf2215fc1ef04ea 0xce21a9c409072a 0x1c1838209039e))) (q (q (w 0x27416e830a8673 0x8040f7833905bb 0xafc19cc3e906a6 0x7bc03b80c105f6) (w 0xc6c0a582bf845e 0x52e171849706ce 0x956065821304a9 0x48a18dc0950909)) (q (w 0x69c14482d302ba 0x7e418d8241047e 0x125c1b380770296 0xce2091c3e705c6) (w 0x1dc0f782fb059a 0x48c11b822f0182 0x125c1b3814b05c6 0x52e09984028247)))))) (q (q (q (q (q (w 0x7fa117c2930559 0x3fa0ffc1ef0816 0xa6420c42ad80a6 0xb8e09c844a85a7) (w 0xa7218dc15b01fd 0xa7616d82d702f2 0xe0420481f306d1 0xdba0f9c38506ba)) (q (w 0xbe42448223043a 0xa0c16842db846e 0x524158823885f3 0x10441fd42db85b6) (w 0x30c0e483dd009e 0xf7c1f88247018e 0x46416d807703f6 0xbe40ae816f03e6))) (q (q (w 0xe1c19f839307b6 0x9c4104838907ee 0xf840f783e7046e 0xb7c166411987c6) (w 0x5208cc11903e7 0x5608f832d07ee 0x47e168828b0635 0x73c1cc8281054d)) (q (w 0x105417d83c1074a 0x5ec0be80fb066a 0x59411b82c303de 0xdac1e040fb82be) (w 0x3ec0be8335052e 0x5e411b81ef02ca 0x6bc1b640fb82f6 0x26a0bec465054a)))) (q (q (q (w 0xcfc244401f803e 0x73e0608428835f 0xcfc1bd848902f9 0xa06097837d06f2) (w 0xa9e11e823b04fa 0xa041a682d502fd 0x1012140c12f06fa 0xc7c23642cd83de)) (q (w 0x7ec111821d01e2 0xbbc011835e81e3 0x7f412382350466 0x1024210839b01e2) (w 0x7bc1d883b30772 0x8e03881d704e6 0xd8c1b6847d05f9 0x7ec0d783ba83f7))) (q (q (w 0x520d7c12f0552 0x6841b0835701b2 0x874078829706da 0xb3423282ab0446) (w 0x9cc16181ef0046 0x113a00ac1d7025e 0x8e0e681bf052e 0x9e41b68101001d)) (q (w 0x9cc23282a503a6 0xcac1a0400f825e 0x6e2002c0050012 0x9740a64009807e) (w 0xb0c0f782a681e3 0x874169829e837f 0x8dc0ff80fb0446 0x3ee0af81650046))))) (q (q (q (q (w 0x60c229819f0189 0xd7418b818903a6 0xde42468417069a 0x9f414c82d506fa) (w 0x8c161823b037e 0x7bc07d815f02ca 0x7bc117812f04e6 0xfa41f0827307c6)) (q (w 0xdb424540c58232 0x3c40bf80d90692 0xc9424440f1825e 0x65c078847d01b2) (w 0x8040c48363035e 0xa4c117823b0502 0xb0c0f78023018a 0xf84139812f07c6))) (q (q (w 0xa062c11907d2 0x9b41d0402f805e 0x3ee136822e81e3 0x47a0afc1cd08b9) (w 0x8fc24d411f82de 0xf9c11b82be82ff 0x65e1ef80c507c6 0x9b41f482df04a9)) (q (w 0x31409181f9032e 0xb72062c0c502aa 0x30411b81ef005a 0x312091c3e707be) (w 0x544062419782a6 0x48e0cb812307c2 0x8220cbc32907c1 0x11fc062419f83de)))) (q (q (q (w 0x115419d41af8246 0x7ee0f780fa837f 0x41c23281d3082d 0x6140bc817b05aa) (w 0x19c1bd834b0306 0xb413983110626 0x5441f08197025e 0x6bc1f480c503f6)) (q (w 0x7ec1f4406787be 0x13c05c4107835e 0x79c0d380a9023e 0x41c118825303c2) (w 0x19c05e80bf07ba 0x48c0fc83df0426 0x2da033c0c502a6 0x72c1b540c58152))) (q (q (w 0x26c1258249060e 0xe241fb83150726 0x1d4060802d033e 0x8dc1f0806707be) (w 0x46400a83e8820f 0x54c1f0806707c6 0x95a00ac3e7020e 0x78412b41078196)) (q (w 0x1dc16783e28247 0x4620c1c06707be 0x24a08cc01508fe 0xe7c22382690032) (w 0x72423283af0033 0x3ec149823104ae 0x7bc1f1807100f2 0xfa413980cd00ce)))))))) (q (q (q (q (q (q (q (w 0x25400a83e10232 0x8c407d40938306 0x24e1678092812b 0xb0c00c83af001d) (w 0x3ec11d83e104e6 0x9cc01182770526 0xfa41f0812f03de 0x1e4038809305be)) (q (w 0x19c1f18077002a 0x14c04a80ba801f 0x294053800301fe 0x38407280cb015e) (w 0x1ac0f78173029e 0x24c16f83e900ce 0xff2007c00f002a 0x544007401584ca))) (q (q (w 0x4ac09383348033 0xf7c0aa800e80e3 0xf8a007c06700ee 0x602007c00f0032) (w 0x204101401988fa 0x2ec0e1806280cf 0x20421a407980a2 0x53408181848103)) (q (w 0x4b407a409382ca 0x3360c781a6812b 0x7a072c02107e9 0x244072401f8122) (w 0x40e1d6809a81cb 0x1208cc0c90921 0x82a002c2730016 0xc34185841307ee)))) (q (q (q (w 0x86405d4097812e 0x1e60278079016a 0x672014c02907b9 0xac04a4127876a) (w 0x54609c80fe812b 0x3c607882af01f5 0x1e207dc2e506a1 0xa4c1e841838272)) (q (w 0x664003818c832f 0x1b41794007833a 0x2c0cd419f80e6 0x6be04884468017) (w 0x94a013c131004d 0x92a098c241038a 0x58420b41c38186 0x8dc07841c582d2))) (q (q (w 0x7ee1c8834283c3 0xe2a0ffc1d90845 0x2fc0bb4201825e 0x7d411d82088407) (w 0x8660d884948417 0x44210ec2210591 0x43e089825f021e 0x81a088c29304c5)) (q (w 0x1b417441138422 0x5de06181768447 0xf1a081c02d0205 0x124a117c2350396) (w 0x5640584247818e 0x6ac0c64159815a 0x44e0428112831b 0xe8a0d5c2370751))))) (q (q (q (q (w 0x8417542498266 0xfb420c424b804a 0x10e02181b884ab 0x66a051c0850145) (w 0xd8a0c6c19d031a 0xb2411e847d036a 0xf441e182d9058e 0xcdc19f8401079e)) (q (w 0x1cc111425d8572 0x824159807a8447 0x1ee1cf83f7041e 0xf9212dc0cd04b5) (w 0x844051425f801e 0x98e13883308147 0x6fa088c26d0221 0x8fc08341bf8192))) (q (q (w 0x6560b48194820f 0xef2132c0a9034d 0x31c062427d83d6 0xa06177819a818b) (w 0xa660f7837504c5 0x116207dc0fb0319 0x8a40ee429f84de 0x4fc0a841dd8442)) (q (w 0xa9e0e5842282a3 0x8ce11981f507e1 0x10e2000c0050001 0x6c40d942a9807a) (w 0x2e405583fa8363 0x2d2055c04f0192 0x4920d9c0b7038e 0x1b4116404d809a)))) (q (q (q (w 0x6440d341c78292 0x8b6158841a8323 0x52212cc1e704b1 0x5b4058422d845a) (w 0x96606a82588557 0x994056803903d9 0x99604583e283db 0x952119c21f0465)) (q (w 0x61415b81430236 0x524049821f08ce 0x104c17b83f70696 0x59c186830b0626) (w 0x63c103411b8182 0x46c11382f68287 0x22c155411b861a 0x5260b883e28117))) (q (q (w 0xf8a0a7c14f07c5 0x1fc1f14087810e 0x54e0a983e280ff 0x55a070c0e107c5) (w 0x5cc1f14157828a 0x5b60b683e282e3 0xf8a0b9c47f07c5 0x5140ac408d811a)) (q (w 0x22e04583e2828b 0x8b2023c04700b5 0xfaa02dc41307f2 0x6d413f4159801e) (w 0x81e0b382c90836 0xeda046c1930119 0x3840a74193846e 0x53e0ec81c281c3)))))) (q (q (q (q (q (w 0xcfc12e83cf02d5 0x424152416b8572 0x4ae0b2812b028e 0x21e01c80870161) (w 0x48a0a3c1cd0545 0xc400141238482 0x520b2c3e1006a 0x56149839f0802)) (q (w 0x8720e1c49707c1 0x54191421d8576 0x76e0ed8482802b 0xcba10fc0cd0409) (w 0x8b605d80b70096 0x47a12ac15307bd 0xa2416840fd81fa 0x10fc21e8057034e))) (q (q (w 0x3f40b8825f04ca 0xfec07f40fd817a 0x5fc154815b007e 0x21c001822d0096) (w 0xfc0bf408783d6 0x5b4055804f04fa 0x1fc057404f83d6 0xf740278087014a)) (q (w 0x1fe02580b4809f 0x95405f80bd009d 0x994083821e809f 0x3f417080bd0246) (w 0x12c05c4087809e 0x69c00180a9047e 0x48c04381e703da 0xb8405e82650876)))) (q (q (q (w 0x11a2043c0fd009e 0x84c12c40ab847e 0x2f409180ab034e 0x3f402782e102a6) (w 0x95405f83dd010e 0x13e12a80c107ce 0x98a043c2df050d 0xbfc0ac40ab86b2)) (q (w 0x2e60678122816b 0xa9a067c46f02b1 0x59c02d40fd846a 0x41e11281dc80b7) (w 0xf8208ec2b90239 0x4f41f0411f8276 0x4ee13a83e08247 0xf8209ec14107c1))) (q (q (w 0x4d41f04137826e 0xd601a83e0826b 0xf82018c03107c1 0x37c1f0414182aa) (w 0x3de07b83e081bf 0x55a0aac0ef04ed 0x59c08d40ef81de 0x2fc0ca80188237)) (q (w 0x55e06a845a8033 0xec08f803500c9 0x48c09b80fe8077 0x5b601f83dc8247) (w 0x9b41f4828504b5 0x6560d281a304d6 0x7761ee80290891 0x98419680d7004d))))) (q (q (q (q (w 0xa840ee815506c2 0x63c004402787ba 0x3407d400983ce 0x7dc22180f501d6) (w 0x98c016841d064e 0x35e14f83e8801b 0x35a006c4210019 0xfa4097800d0766)) (q (w 0x7e40048279050a 0x2610883df032a 0xf74013827903b5 0x59c1328204804f) (w 0x80c0ae808707d6 0xd1c1d9802707d2 0x241ee812d001a 0x8441ef819503f2))) (q (q (w 0x4ec12d4009831e 0x240d281a3050a 0xd841828046804f 0xa40ee80bf0266) (w 0x944127849907ba 0x52c0b640478392 0x8ec1b2808f0496 0xf7c07881a9047a)) (q (w 0xd5c01f81dc810f 0x6e41498087088e 0xf7c01383e9008e 0x6940ca818f0422) (w 0x23e14a8146810f 0x35e15d841b0385 0x77407ac231037d 0xf2c1fb84210412)))) (q (q (q (w 0xf7c0fa80d7078a 0x2c0c640d78422 0xd941a7824b013a 0x10841bd81f7011e) (w 0xf2c1e6831507ee 0x1a005c3cf078a 0xbcc1b28355039a 0x1e01280210496)) (q (w 0x39c0ae82650161 0x73408a80218596 0x77406a8007033a 0x82003c1f9048a) (w 0x23c1ee811501aa 0x860fc824503b6 0xfdc21081f7000d 0x1e01083af0766))) (q (q (w 0xf7c0fc80d70016 0x1ea005c3eb0422 0x23c1b1832101ea 0x1c1e283cd06f6) (w 0x8607a8208800f 0x106c045813507dd 0x7d4010838107f2 0x2fc1ee80070576)) (q (w 0xa341f5800b017a 0x21c13c8289036e 0x6540d281a9008e 0xfa4004821107be) (w 0x540794007804e 0xa004c12f04de 0x2ec05280a7055a 0x9c40be400b816e))))))) (q (q (q (q (q (q (w 0x6d417640158526 0xf4018805e8043 0x10ec0df8003023e 0x10ac04c40278192) (w 0x47c08b40478122 0x68202fc0df007a 0xc641d3407180e2 0x69a03dc20701b6)) (q (w 0xa2c02f408780a2 0xf408f806480bf 0x3441e940658192 0x7c422884708117) (w 0x382047c3f90812 0x8a417640998292 0x2b2052c2c9058e 0xfc0188035065e))) (q (q (w 0x58a018c13d03d2 0x18a01ac0f9067a 0x18e06481e9010e 0x7a403181e3034d) (w 0x29c0d94063827a 0x18e0648062810f 0x17a058c16f05f1 0x62c03d405f82ea)) (q (w 0x2de0fd818080f7 0x2ee0e584070471 0x2f61ee802903fd 0x862068c2e7034d) (w 0x3560da81ad06b6 0x85c11e80830455 0x5640f080f101aa 0x452041c26d0526)))) (q (q (q (w 0x3541188217090e 0xa4c0f080f107ce 0x20c16182e104da 0x9cc1b840d587d2) (w 0x82400b82b7038e 0x10340e681c1041e 0xf641fc841d0842 0x5ac1e183d507ae)) (q (w 0xae406a8297047a 0xfa41ef808302ce 0x17e02f81be802f 0xb0403883a307ba) (w 0x3c411e82310526 0x1c61f583e907be 0xf5c210805f03b9 0x3c4136823100e2))) (q (q (w 0x1c61f583e907be 0xecc00a8101037d 0x4bc0a5800d07ba 0x8f41188159005a) (w 0x1c41ef80f104da 0x341d9407187d2 0x74c02f812f08ca 0x8c4149815900e2)) (q (w 0x9241ee80f104da 0x17e1ef83e907d6 0xfa402f823b01e1 0x3bc09580ec80bf) (w 0xb040d78269056a 0xfa413682930222 0xf341bd839f067e 0xd341e28401023a))))) (q (q (q (q (w 0x59c00b8383079e 0x50a00bc3df00be 0xa340dc4007800e 0x67c04b4045808a) (w 0x17e072822f0342 0x123a038c10d086d 0xe5c00181b3009a 0x1360f180510552)) (q (w 0x49400d80f708c5 0x224058800300a6 0x6e12f80670276 0x4dc091816f02b5) (w 0x10ca00dc3eb0036 0xc1c0cf80250236 0x39411381a100be 0xae411b81ab0176))) (q (q (w 0x18a012c1670182 0x8cc012405382ca 0x30410a80170036 0x6e07783df07ce) (w 0x6c00b81f307d5 0x11ac0828334804b 0x11ac1a2405f830a 0xcec080847d073a)) (q (w 0x6a410d81a700ae 0x24418382f10342 0x27404d843300da 0x6c065816707be) (w 0x8ec01282b90462 0x47402f4067847a 0xd2c1c182c7071e 0xc2c18983f90802)))) (q (q (q (w 0xae411e8067061a 0xcea02fc02502ce 0xa40f5806505c6 0x5c1ef805f003a) (w 0x17e00d80cb0462 0xf9421d821b00a5 0x14e00b83df00ee 0xec013821304a5)) (q (w 0x32c1188027837e 0x2fc1ee801b03d6 0x3bc00b83df00be 0xd2c04980208077) (w 0xc4c20982f700b6 0x860b3809d061a 0x16402e81bd0091 0xd2420083030786))) (q (q (w 0xccc00c81290686 0xae405b817902f6 0x14c018817e8033 0x51401b801907ba) (w 0xbc418083330202 0x1ac039806d0446 0x2dc0bd81790042 0xb0c00b82a101ca)) (q (w 0xae400d80cb02ce 0x661ef80250076 0x1ea010c0cb004d 0x16c1b4814d0212) (w 0x9e0b3841307f2 0x9a018c3810411 0xf940f7803100d6 0x594059843b015a)))))) (q (q (q (q (q (w 0x5fc01f81e900c2 0xf740f5813d0042 0xa8415c8019017e 0xec01283df002e) (w 0x66077801b0196 0x18c032823f037d 0xa40f5802d003a 0x5c00d83df0032)) (q (w 0x6620f82d6802f 0xfa200dc2710845 0x50400b402183c2 0xac0ec801a804b) (w 0x53c20781768037 0xa6019802e804f 0x51409f81e901a1 0xbe00b8085061e))) (q (q (w 0x3fc02580a70611 0xbc01c803d0006 0x10ec01481830232 0x31c05a83e5010a) (w 0x8dc00b802707ba 0x9e0128021048a 0x1e200dc0c30035 0x29c08c802902a2)) (q (w 0x2140638081015e 0xfac00d83dd04be 0x94013815d02ce 0x8dc12280170042) (w 0x8604f80168037 0x9e02180450015 0xbe0bf80c5034d 0x10ec014814b07b9)))) (q (q (q (w 0x28c00e801707d2 0xf9400d83e7002e 0xc6015814a803b 0x95c05980710289) (w 0x79c147803f0116 0xf7405c8021005e 0x34c00782e10062 0xf9c00e802507d2)) (q (w 0x117a010c0170036 0xc41ee825902fe 0xf9c00b802105c2 0x3c01283e90036) (w 0x77c129400f803a 0x44c0c7817f005e 0xf9c00780d30422 0x29200ec0170036))) (q (q (w 0x33c2008035023a 0xd5c047834d07f2 0x61c0cd836106b2 0x10407180a10022) (w 0x110402a807d0006 0x59c15c802b0542 0xcec08082470376 0x3c06980570482)) (q (w 0x56400b801b07ce 0x94138801d07ca 0xfdc239820c8023 0xd641ab801306d2) (w 0x61c0c8819b0006 0x69c0f28285004e 0x9413880d3018a 0x3c0ac816703de))))) (q (q (q (q (w 0x5c123801b07ce 0x87406c829c8027 0xcb41fc83db012a 0x6a41c48381070e) (w 0x7bc118817f0412 0xf940ac81670572 0xf9c0128271003a 0x4409840218036)) (q (w 0x5c01580d30026 0xf94010801b07ce 0x28a008c025003a 0xf9c00b843b0052) (w 0x4fc0ab40138036 0x91c0df8029007a 0xb5c0de8106803b 0xf6c0c381fd0332))) (q (q (w 0xe1c0dc840906ba 0xfc1428381070a 0x74118817f0412 0xa8400983e503de) (w 0x5c0f983eb0572 0xf740f5802504e2 0x3c00d83e70022 0x4611e827a801f)) (q (w 0x4e11381d10499 0xaf40cb8011053d 0xf141e6840106f6 0x8f414d80188023) (w 0xaa404380fe802f 0xa00cc05103c6 0x2a4187803900fe 0x43c0df40038876)))) (q (q (q (w 0xe0018243019a 0x6e007817105a1 0x70a00ec00f02a5 0xa0c00d4021801e) (w 0x39400081028037 0x30401682370326 0xfa400781d7025e 0x741ef81f90036)) (q (w 0xf9a000c02107d6 0x3c1f5800102e6 0x5408581d48003 0x8ec1a383b3054a) (w 0x13c078800d0526 0x9cc016815f025e 0x741ef81f9001e 0x6010800107d2))) (q (q (w 0x132006c00f04a9 0x1a400180190272 0x2f414880c904ca 0x13c138823704ce) (w 0x340108001048a 0xc1c0934003801e 0x4bc0e781d7000a 0x4c0d0800307d2)) (q (w 0xb4000823301fa 0x13c006802104e2 0x2340054001801e 0x1c0bf800f0196) (w 0x41f382650132 0x4841644001801e 0x3c06e4003858a 0x1e007804e800b))))))))) (q (q (q (w 0xc7417980eb0009 0x6841108002800b 0x1bc00240038756 0x10940fb400580ea) (w 0x82a005c2f3060e 0x2c0d0800305ea 0x11c14c818b0312 0xb40f782b9002e)) (q (w 0x33c0d880aa8017 0x141bf8426801f 0xa002c07503de 0x33c20b4003801e) (w 0xf540b4816101d2 0xae41fe82010012 0xb1c00781c48013 0x5ec0bc827b0022))) (q (q (w 0x3c4011823b0012 0xb4097826f0572 0x600083e48013 0x108400f820b0501) (w 0xf141e5831507ee 0x1bc0028003079e 0x5c010802d0016 0x1c0ac82b903de)) (w 0x84138800d0002 0x564004800c8007 0x1080030002 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2610571 : (runProg 5 (evenMask 217) (s2610571,get4 s2610571 0) p2610571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h91 h92 h100 h110 h114 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u123 (R u92 (R u91 Z1374 91) 92) 123)
  have u83 := (R u123 (R u92 (R u91 Z1376 91) 92) 123)
  have u75 := (R u123 (R u92 (R u91 Z1377 91) 92) 123)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have good : Claims4 f s2610571 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z2141 u44 44) u58 58),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u78 Z492 78),(R (R Z2778 u50 50) u53 53),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1076,Z3384,Z1076,Z1076⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3718,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u36 Z150 36),Z2335,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u92 Z611 92),Z2859,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u21 Z1143 21),Z3505,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3787,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u78 Z290 78),(R u79 Z2417 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u32 Z796 32),(R u63 (R u57 Z3118 57) 63),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z1227,Z3613,Z1227,Z1227⟩,⟨(R Z1983 u35 35),Z3866,(R Z1983 u35 35),(R Z1983 u35 35)⟩⟩,⟨⟨Z403,(R (R u114 Z2593 114) u122 122),Z403,Z403⟩,⟨(R u114 Z927 114),(R (R (R Z3312 u96 96) u124 124) u127 127),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u32 Z1504 32),Z3660,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2046,(R (R Z4031 u60 60) u124 124),Z2046,Z2046⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R u43 (R Z2191 u35 35) 43) u44 44) u59 59),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u78 Z503 78),(R u114 Z2796 114),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u21 Z1083 21),Z3424,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u36 Z1723 36),Z3724,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨(R u36 Z159 36),Z2346,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z2884 u64 64),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u32 Z1196 32),Z3512,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1905,Z3816,Z1905,Z1905⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z2458 u44 44) u64 64),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z3181 u58 58) u64 64),(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,⟨(R (R Z1311 u28 28) u58 58),Z3617,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z2011,Z3875,Z2011,Z2011⟩⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R (R u51 (R Z2619 u35 35) 51) u59 59),(R (R (R Z455 u75 75) u89 89) u105 105),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,⟨(R u51 Z943 51),Z3319,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u32 Z1515 32),Z3668,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2053,(R (R Z4162 u60 60) u124 124),Z2053,Z2053⟩⟩⟩,⟨⟨⟨Z87,Z2262,Z87,Z87⟩,⟨(R u43 Z521 43),Z2806,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u85 Z1108 85),Z3436,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u114 Z1757 114),Z3756,(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩,⟨⟨Z173,Z2382,Z173,Z173⟩,⟨(R (R u78 Z723 78) u110 110),(R u57 Z2925 57),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨Z1201,Z3521,Z1201,Z1201⟩,⟨(R u37 Z1910 37),Z3827,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u79 Z335 79),Z2479,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u78 Z814 78),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u92 (R u91 Z1422 91) 92),Z3632,(R u92 (R u91 Z1422 91) 92),(R u92 (R u91 Z1422 91) 92)⟩,⟨(R u36 Z2022 36),Z3880,(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩,⟨⟨Z469,(R u51 (R u36 Z2657 36) 51),Z469,Z469⟩,⟨(R Z1013 u28 28),Z3325,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u78 Z1543 78),Z3689,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u57 Z2070 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z2317 101),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R u63 Z2815 63),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1129,Z3491,Z1129,Z1129⟩,⟨(R (R u36 (R Z1839 u35 35) 36) u44 44),Z3761,(R (R u36 (R Z1839 u35 35) 36) u44 44),(R (R u36 (R Z1839 u35 35) 36) u44 44)⟩⟩,⟨⟨(R u78 Z284 78),(R u63 Z2390 63),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R u79 Z774 79) u95 95),(R u63 (R u57 Z3106 57) 63),(R (R u79 Z774 79) u95 95),(R (R u79 Z774 79) u95 95)⟩,⟨Z1218,Z3564,Z1218,Z1218⟩,⟨(R Z1957 u110 110),Z3831,(R Z1957 u110 110),(R Z1957 u110 110)⟩⟩,⟨⟨Z374,(R Z2487 u110 110),Z374,Z374⟩,⟨Z894,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z894,Z894⟩,⟨(R u85 Z1481 85),Z3653,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u36 Z2029 36),Z3884,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩,⟨⟨Z479,Z2753,Z479,Z479⟩,⟨(R u21 Z1046 21),Z3333,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3712,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2117⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u78 Z496 78),(R u114 Z2790 114),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u21 Z1077 21),Z3395,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3719,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u36 Z151 36),Z2340,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R Z613 u75 75),(R Z2880 u64 64),(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u85 Z1171 85),Z3508,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u101 Z1889 101),Z3789,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z2429 u107 107) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u32 Z797 32),Z3158,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u57 Z1242 57),Z3614,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u101 Z1986 101),Z3868,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z404,(R (R u51 (R Z2615 u35 35) 51) u59 59),Z404,Z404⟩,⟨(R u114 Z928 114),(R (R (R Z3313 u96 96) u124 124) u127 127),(R u114 Z928 114),(R u114 Z928 114)⟩,⟨Z1507,Z3661,Z1507,Z1507⟩,⟨Z2047,(R (R Z4047 u60 60) u124 124),Z2047,Z2047⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u43 Z2193 43) u44 44) u59 59),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u78 Z504 78),(R u114 Z2797 114),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u21 Z1085 21),Z3432,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u36 Z1727 36),Z3742,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨(R u36 Z160 36),Z2350,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u78 Z705 78),(R Z2885 u64 64),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u32 Z1197 32),Z3514,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u37 Z1906 37),Z3817,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z2460 u44 44) u64 64),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R Z3184 u58 58) u64 64),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3618,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u36 Z2016 36),Z3876,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨Z459,Z2647,Z459,Z459⟩,⟨(R u51 Z946 51),Z3321,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1518,Z3670,Z1518,Z1518⟩,⟨Z2057,(R (R Z4165 u60 60) u124 124),Z2057,Z2057⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z2273 u100 100) u107 107) u124 124),Z88,Z88⟩,⟨(R (R Z533 u15 15) u27 27),(R u63 (R u51 Z2811 51) 63),(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,⟨(R u85 Z1111 85),Z3437,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u114 Z1758 114),Z3758,(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩,⟨⟨Z178,(R u43 Z2383 43),Z178,Z178⟩,⟨(R u79 Z765 79),(R u57 Z2926 57),(R u79 Z765 79),(R u79 Z765 79)⟩,⟨(R u32 Z1202 32),Z3524,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u37 Z1911 37),Z3828,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u79 Z343 79),(R Z2483 u110 110),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u78 Z816 78),(R (R Z3210 u110 110) u122 122),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u92 (R u91 Z1423 91) 92),Z3635,(R u92 (R u91 Z1423 91) 92),(R u92 (R u91 Z1423 91) 92)⟩,⟨(R u36 Z2023 36),Z3881,(R u36 Z2023 36),(R u36 Z2023 36)⟩⟩,⟨⟨Z473,(R u36 Z2666 36),Z473,Z473⟩,⟨(R Z1014 u28 28),Z3327,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u78 Z1545 78),Z3707,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u57 Z2074 57)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R Z139 u75 75) u83 83),(R (R Z139 u75 75) u83 83)⟩,⟨(R (R Z590 u28 28) u44 44),(R u63 (R u51 Z2823 51) 63),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1131 21),Z3495,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R u36 (R Z1842 u35 35) 36) u44 44),Z3762,(R (R u36 (R Z1842 u35 35) 36) u44 44),(R (R u36 (R Z1842 u35 35) 36) u44 44)⟩⟩,⟨⟨Z285,(R u63 (R u43 Z2394 43) 63),Z285,Z285⟩,⟨(R (R u79 (R Z775 u75 75) 79) u95 95),(R u57 Z3111 57),(R (R u79 (R Z775 u75 75) 79) u95 95),(R (R u79 (R Z775 u75 75) 79) u95 95)⟩,⟨Z1220,Z3566,Z1220,Z1220⟩,⟨Z1958,Z3832,Z1958,Z1958⟩⟩,⟨⟨Z378,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z378,Z378⟩,⟨(R (R Z906 u17 17) u50 50),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z3654,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨(R u36 Z2030 36),Z3885,(R u36 Z2030 36),(R u36 Z2030 36)⟩⟩,⟨⟨(R Z484 u14 14),Z2767,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3337,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3713,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,Z2135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u78 Z498 78),(R u114 Z2791 114),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u21 Z1080 21),Z3399,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3721,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u36 Z156 36),Z2341,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z2881 u64 64),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z1180 u83 83) u95 95),Z3509,(R (R Z1180 u83 83) u95 95),(R (R Z1180 u83 83) u95 95)⟩,⟨(R u101 Z1891 101),Z3810,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u78 Z293 78),Z2435,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z3179 u58 58) u64 64),(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨Z1288,Z3615,Z1288,Z1288⟩,⟨(R u101 Z1988 101),Z3873,(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩,⟨⟨Z405,(R (R u51 Z2616 51) u59 59),Z405,Z405⟩,⟨(R u114 Z929 114),Z3317,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R u32 Z1511 32),Z3665,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2051,(R (R Z4121 u60 60) u124 124),Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R u43 (R Z2194 u35 35) 43) u44 44) u59 59),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z505,(R u114 Z2798 114),Z505,Z505⟩,⟨(R u85 Z1104 85),Z3433,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3746,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨(R u36 Z161 36),(R Z2351 u14 14),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R u78 Z719 78) u110 110),(R u57 Z2923 57),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u32 Z1199 32),Z3515,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u37 Z1907 37),Z3823,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z332,(R (R Z2461 u44 44) u64 64),Z332,Z332⟩,⟨(R u79 Z810 79),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R (R Z1314 u28 28) u58 58),Z3619,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u36 Z2017 36),Z3877,(R u36 Z2017 36),(R u36 Z2017 36)⟩⟩,⟨⟨Z462,(R u51 (R u36 Z2653 36) 51),Z462,Z462⟩,⟨(R (R Z957 u17 17) u27 27),Z3322,(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨(R u78 Z1532 78),Z3680,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R Z2060 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z2274 u100 100) u107 107) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z565,(R u51 Z2812 51),Z565,Z565⟩,⟨(R u85 Z1112 85),Z3439,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R (R (R Z1812 u97 97) u100 100) u107 107) u115 115),Z3759,(R (R (R (R Z1812 u97 97) u100 100) u107 107) u115 115),(R (R (R (R Z1812 u97 97) u100 100) u107 107) u115 115)⟩⟩,⟨⟨Z179,(R u43 Z2387 43),Z179,Z179⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u57 Z2927 57),(R (R u79 (R Z771 u75 75) 79) u95 95),(R (R u79 (R Z771 u75 75) 79) u95 95)⟩,⟨Z1214,Z3525,Z1214,Z1214⟩,⟨(R u37 Z1913 37),Z3829,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u79 Z344 79),(R Z2484 u110 110),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u78 Z818 78),(R u63 Z3231 63),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u92 (R u91 Z1428 91) 92),Z3641,(R u92 (R u91 Z1428 91) 92),(R u92 (R u91 Z1428 91) 92)⟩,⟨Z2025,Z3882,Z2025,Z2025⟩⟩,⟨⟨Z474,(R u114 Z2686 114),Z474,Z474⟩,⟨(R Z1015 u28 28),Z3328,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u78 Z1546 78),Z3708,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u57 (R u43 Z2076 43) 57)⟩⟩,⟨⟨⟨Z141,Z2330,Z141,Z141⟩,⟨(R (R Z591 u28 28) u44 44),(R u63 (R u51 Z2824 51) 63),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1133 21),Z3496,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R u36 (R Z1843 u35 35) 36) u44 44),Z3763,(R (R u36 (R Z1843 u35 35) 36) u44 44),(R (R u36 (R Z1843 u35 35) 36) u44 44)⟩⟩,⟨⟨(R u78 Z287 78),(R u63 (R u43 Z2399 43) 63),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z777,(R u57 Z3112 57),Z777,Z777⟩,⟨Z1221,Z3569,Z1221,Z1221⟩,⟨(R u37 Z1961 37),Z3854,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z379,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z379,Z379⟩,⟨(R (R Z908 u17 17) u50 50),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1500,Z3656,Z1500,Z1500⟩,⟨Z2035,(R (R Z3915 u60 60) u124 124),Z2035,Z2035⟩⟩,⟨⟨(R u78 Z486 78),Z2768,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u85 Z1060 85),Z3339,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u32 Z1609 32),Z3715,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R (R Z2138 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z2169 u110 110) u122 122),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u78 Z502 78),Z2793,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u21 Z1081 21),Z3417,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1712,Z3722,Z1712,Z1712⟩⟩,⟨⟨Z158,Z2343,Z158,Z158⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z2883 u64 64),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u32 Z1191 32),Z3510,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3813,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z300,(R (R Z2456 u44 44) u64 64),Z300,Z300⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z3180 u58 58) u64 64),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R Z1310 u28 28) u58 58),Z3616,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 Z1999 101),Z3874,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u51 (R Z2618 u35 35) 51) u59 59),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z930 u81 81),Z3318,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1513 32),Z3666,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2052,(R (R Z4138 u60 60) u124 124),Z2052,Z2052⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R u43 (R Z2195 u35 35) 43) u44 44) u59 59),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u43 Z516 43),(R Z2803 u117 117),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u85 Z1107 85),Z3434,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u114 Z1755 114),Z3747,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩,⟨⟨Z172,(R Z2353 u14 14),Z172,Z172⟩,⟨(R (R u78 Z720 78) u110 110),(R u57 Z2924 57),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R u32 Z1200 32),Z3517,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u37 Z1908 37),Z3826,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u79 Z334 79),Z2466,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u79 Z812 79),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3620,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2019,Z3879,Z2019,Z2019⟩⟩,⟨⟨Z463,(R u51 Z2654 51),Z463,Z463⟩,⟨Z989,Z3323,Z989,Z989⟩,⟨(R u78 Z1536 78),Z3684,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u57 (R u43 Z2067 43) 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u37 Z2278 37),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z588 u28 28) u44 44),(R u63 Z2814 63),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1128,Z3473,Z1128,Z1128⟩,⟨(R u36 Z1831 36),Z3760,(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨Z247,(R u63 (R u43 Z2388 43) 63),Z247,Z247⟩,⟨(R (R u79 (R Z773 u75 75) 79) u95 95),(R u57 Z2928 57),(R (R u79 (R Z773 u75 75) 79) u95 95),(R (R u79 (R Z773 u75 75) 79) u95 95)⟩,⟨Z1215,Z3563,Z1215,Z1215⟩,⟨(R u101 Z1941 101),Z3830,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u79 Z346 79),(R Z2485 u110 110),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z883,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z883,Z883⟩,⟨(R (R (R u92 Z1446 92) u96 96) u124 124),Z3652,(R (R (R u92 Z1446 92) u96 96) u124 124),(R (R (R u92 Z1446 92) u96 96) u124 124)⟩,⟨(R u36 Z2028 36),Z3883,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩,⟨⟨Z475,(R (R (R Z2698 u100 100) u115 115) u124 124),Z475,Z475⟩,⟨(R u92 Z1029 92),Z3331,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1548 u96 96),Z3710,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u57 (R u43 Z2080 43) 57)⟩⟩,⟨⟨⟨Z149,Z2332,Z149,Z149⟩,⟨(R u92 Z607 92),Z2842,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u21 Z1142 21),Z3501,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R u36 Z1844 36) u44 44),Z3784,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩⟩,⟨⟨(R u78 Z288 78),(R u79 Z2412 79),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u32 Z794 32),(R u63 (R u57 Z3117 57) 63),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨Z1224,Z3570,Z1224,Z1224⟩,⟨(R u37 Z1974 37),Z3861,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨Z400,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z400,Z400⟩,⟨(R u114 Z922 114),Z3304,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u32 Z1501 32),Z3658,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2045,(R (R Z3937 u60 60) u124 124),Z2045,Z2045⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z2776 u50 50) u53 53),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3341,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3716,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,(R (R Z2140 u44 44) u58 58)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2610571 ok2610571)
