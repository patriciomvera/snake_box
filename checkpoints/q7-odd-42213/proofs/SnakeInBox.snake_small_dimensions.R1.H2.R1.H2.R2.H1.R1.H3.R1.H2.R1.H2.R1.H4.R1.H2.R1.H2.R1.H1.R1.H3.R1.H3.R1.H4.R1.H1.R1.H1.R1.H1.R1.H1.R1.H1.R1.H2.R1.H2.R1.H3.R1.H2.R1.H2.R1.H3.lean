import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2729457 : Store4 := (node (node (node (node (node (lf 57349) (lf 3691421747) (lf 60480052543558) (lf 12080021539)) (node (lf 7674638256168252833928) (lf 8389107757) (lf 1974385) (lf 139653278580836)) (node (lf 1351843) (lf 5369282568) (lf 69827176415294) (lf 1351843)) (node (lf 368675) (lf 2023575) (lf 3162443) (lf 368675))) (node (node (lf 4630585349) (lf 32988906012708) (lf 1941739) (lf 16912449571)) (node (lf 29138736029701) (lf 8523341883) (lf 1007715) (lf 29138736029701)) (node (lf 95119098552453) (lf 7315529805) (lf 9445881518900173848766) (lf 95119098552453)) (node (lf 7315234853) (lf 68725987057693) (lf 3211631) (lf 7315234853))) (node (node (lf 4764917767) (lf 30239925518358) (lf 132507057823917) (lf 12080382004)) (node (lf 12282159239) (lf 139650796044462) (lf 2023607) (lf 12282159239)) (node (lf 56627600613383) (lf 6375989319) (lf 3326223) (lf 56627600613383)) (node (lf 3154436111) (lf 8523604059) (lf 15771762704) (lf 3154436111))) (node (node (lf 92918464454791) (lf 12819341499) (lf 13503521126143398363182) (lf 15302418532)) (node (lf 88521223397517) (lf 15369543813) (lf 68726792364093) (lf 88521223397517)) (node (lf 26940786647049) (lf 7584096337) (lf 3195179) (lf 26940786647049)) (node (lf 62125695688745) (lf 59380406698020) (lf 17046683672) (lf 62125695688745)))) (node (node (node (lf 1204357) (lf 3691405331) (lf 9076870068535266394310) (lf 1597475)) (node (lf 5570207763) (lf 95509714816837451367415836) (lf 62129789599792) (lf 139653412798566)) (node (lf 1351717) (lf 1695949) (lf 141304358985919) (lf 1351717)) (node (lf 1532077) (lf 6376104027) (lf 3293515) (lf 1532077))) (node (node (lf 10000343173) (lf 101716973740197) (lf 1941613) (lf 98967321215016)) (node (lf 12147925139) (lf 516143) (lf 2056439) (lf 12147925139)) (node (lf 125905424130181) (lf 14027432133) (lf 17249059056) (lf 125905424130181)) (node (lf 15906250925) (lf 14832853149) (lf 3342703) (lf 15906250925))) (node (node (lf 11208417415) (lf 105015642841239) (lf 139104127590573) (lf 131953475846196)) (node (lf 13745371906056) (lf 4161241136) (lf 8389615675) (lf 13745371906056)) (node (lf 88859811084653856798556166) (lf 16040714439) (lf 3326229) (lf 88859811084653856798556166)) (node (lf 4058562945784431820814) (lf 53332690051153) (lf 286744) (lf 4058562945784431820814))) (node (node (lf 95118293082253) (lf 12550824091) (lf 132507192058063) (lf 16913031292)) (node (lf 4228079639) (lf 6912794631) (lf 68726725247036) (lf 4228079639)) (node (lf 97318121824421) (lf 132505178595473) (lf 3326251) (lf 97318121824421)) (node (lf 7583703081) (lf 130307497681093) (lf 98966515908636) (lf 7583703081)))) (node (node (node (lf 1335431) (lf 12550856883) (lf 9076870068535266164902) (lf 15301640227)) (node (lf 10403094675) (lf 103915996946589) (lf 141303419363561) (lf 138554572243056)) (node (lf 55528894308389) (lf 1695939) (lf 141304358756543) (lf 55528894308389)) (node (lf 1925295) (lf 16846135515) (lf 3277149) (lf 1925295))) (node (node (lf 13221601413) (lf 846777897163571348) (lf 68727060930605) (lf 125355600674856)) (node (lf 810733704834072708) (lf 8523341883) (lf 2056371) (lf 810733704834072708)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 3195139) (lf 6641602578041397330052)) (node (lf 15906349229) (lf 16980353181) (lf 9663873040) (lf 15906349229))) (node (node (lf 1677795335) (lf 9076626847213796245654) (lf 1957999) (lf 12214599734)) (node (lf 120407060603027) (lf 1630403) (lf 16980599003) (lf 120407060603027)) (node (lf 100616656707719) (lf 8781650092566125265038) (lf 3309861) (lf 100616656707719)) (node (lf 12819226791) (lf 6510313552) (lf 12214255640) (lf 12819226791))) (node (node (lf 113809185431687) (lf 4094124061) (lf 132507191861423) (lf 1925216)) (node (lf 51681207435278) (lf 15503777927) (lf 1153060609606910140) (lf 51681207435278)) (node (lf 128105521160357) (lf 1810629) (lf 3277117) (lf 128105521160357)) (node (lf 132503030849705) (lf 130307497435301) (lf 125354795368476) (lf 132503030849705)))) (node (node (node (lf 873787397950718084) (lf 1482805) (lf 132506789404841) (lf 1925155)) (node (lf 15944596496403) (lf 1135011022429847708) (lf 9445818464107210014896) (lf 15944596496403)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 9445881521099734106334) (lf 88253503491431971867082756)) (node (lf 3288703013) (lf 68725987057755) (lf 3244397) (lf 3288703013))) (node (node (lf 1543577607) (lf 1499191) (lf 13429788193594314162220) (lf 138549740404776)) (node (lf 1677910023) (lf 8523341871) (lf 2089207) (lf 1677910023)) (node (lf 1368103) (lf 5436465223) (lf 3293443) (lf 1368103)) (node (lf 4228259887) (lf 6510338139) (lf 98965710602256) (lf 4228259887))) (node (node (lf 1677795333) (lf 4228358203) (lf 69826572574799) (lf 131953610063926)) (node (lf 1286173) (lf 6778560517) (lf 16846119099) (lf 1286173)) (node (lf 127005875364007) (lf 62128917192783) (lf 3227943) (lf 127005875364007)) (node (lf 16040452239) (lf 8634112179769926238370) (lf 15435874328) (lf 16040452239))) (node (node (lf 6493974569610265067656) (lf 4094074925) (lf 140203773255855) (lf 126459138850916)) (node (lf 303139) (lf 5436399625) (lf 2089087) (lf 303139)) (node (lf 8560118009301034123428) (lf 1827015) (lf 3342661) (lf 8560118009301034123428)) (node (lf 132503030833297) (lf 1062975421309026468) (lf 138548935098396) (lf 132503030833297))))) (node (node (node (node (lf 155655) (lf 3959857203) (lf 60480052543526) (lf 12080930868)) (node (lf 1204243) (lf 8389107741) (lf 62129722499121) (lf 15772467302)) (node (lf 1368227) (lf 5369266184) (lf 69826371108926) (lf 1368227)) (node (lf 385059) (lf 14966907031) (lf 3195211) (lf 385059))) (node (node (lf 2483200005) (lf 32988906012692) (lf 1958123) (lf 16912769148)) (node (lf 10182836931262867980292) (lf 4228309039) (lf 1007667) (lf 10182836931262867980292)) (node (lf 125905692598437) (lf 6241755205) (lf 9408965512754617893054) (lf 125905692598437)) (node (lf 7315365933) (lf 12839366271999406604316) (lf 3244399) (lf 7315365933))) (node (node (lf 4765048839) (lf 34088551759894) (lf 139104396091597) (lf 125356405981236)) (node (lf 100065692762246) (lf 4228358193) (lf 2056315) (lf 100065692762246)) (node (lf 56628540203047) (lf 7449731143) (lf 3227925) (lf 56628540203047)) (node (lf 7449468967) (lf 17114587355) (lf 131951059927056) (lf 7449468967))) (node (node (lf 92918464454789) (lf 16845873339) (lf 13503584177088541343790) (lf 15436636262)) (node (lf 103914654638235) (lf 1026932878448541828) (lf 68727664902236) (lf 103914654638235)) (node (lf 22542538801160) (lf 6510223377) (lf 3244331) (lf 22542538801160)) (node (lf 7583703087) (lf 55531914428452) (lf 10469269532) (lf 7583703087)))) (node (node (node (lf 1335429) (lf 12282405043) (lf 9076870068535266394278) (lf 1597603)) (node (lf 1812127763) (lf 103916399665309) (lf 62129655382064) (lf 16108052592)) (node (lf 29140078370853) (lf 1679555) (lf 141304358953199) (lf 29140078370853)) (node (lf 1925293) (lf 6241869907) (lf 3342667) (lf 1925293))) (node (node (lf 11074084997) (lf 103915996995749) (lf 68727060930661) (lf 100066832859176)) (node (lf 10537312389) (lf 8523341871) (lf 2023651) (lf 10537312389)) (node (lf 99517413499013) (lf 14832771277) (lf 17249042672) (lf 99517413499013)) (node (lf 12684992677) (lf 139103053766813) (lf 3252619) (lf 12684992677))) (node (node (lf 13356032135) (lf 105015642742935) (lf 139104127393965) (lf 138550545711156)) (node (lf 1677901832) (lf 507952) (lf 8523833435) (lf 1677901832)) (node (lf 88859811120685952352403462) (lf 13893165199) (lf 3178789) (lf 88859811120685952352403462)) (node (lf 12819243183) (lf 53332622934096) (lf 1335320) (lf 12819243183))) (node (node (lf 112710479126669) (lf 16845856923) (lf 132507192058031) (lf 17047249022)) (node (lf 6375858199) (lf 1468229558850871302) (lf 141304224768189) (lf 6375858199)) (node (lf 101716168335525) (lf 132505178579089) (lf 3178801) (lf 101716168335525)) (node (lf 7583703057) (lf 125909316706469) (lf 100066027552796) (lf 7583703057)))) (node (node (node (lf 1597575) (lf 12282388627) (lf 9076870067985174806694) (lf 15302156388)) (node (lf 12013756563) (lf 139100905971885) (lf 141303419314385) (lf 139654083887216)) (node (lf 55528088969221) (lf 1794255) (lf 140204578824415) (lf 55528088969221)) (node (lf 1925307) (lf 16846119067) (lf 3293533) (lf 1925307))) (node (node (lf 11074183301) (lf 828761849185206420) (lf 68726792429645) (lf 126455112319016)) (node (lf 1237015) (lf 4228309039) (lf 1859763) (lf 1237015)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 3227907) (lf 8412490009117514285188)) (node (lf 8707709976289488437388) (lf 139103053652125) (lf 9663963152) (lf 8707709976289488437388))) (node (node (lf 2751537159) (lf 9076653868811560468630) (lf 69826572574823) (lf 125356540198966)) (node (lf 120409073885339) (lf 1859779) (lf 16980598971) (lf 120409073885339)) (node (lf 127005875314855) (lf 1712209) (lf 3326245) (lf 127005875314855)) (node (lf 16040452263) (lf 1859683) (lf 1597464) (lf 16040452263))) (node (node (lf 113811198713999) (lf 8389107771) (lf 140203773452495) (lf 16107044960)) (node (lf 1319068) (lf 1035941177349128326) (lf 1153060609606779068) (lf 1319068)) (node (lf 101716705222793) (lf 1810581) (lf 3350935) (lf 101716705222793)) (node (lf 132503030849681) (lf 1062977070778040516) (lf 126454307012636) (lf 132503030849681)))) (node (node (node (lf 1089541) (lf 33538661834773) (lf 132506789388457) (lf 1925283)) (node (lf 29138736029715) (lf 1564735) (lf 8892402629997261095088) (lf 29138736029715)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 9445881521099734106302) (lf 88255274378863047984037892)) (node (lf 4094042157) (lf 53332555816989) (lf 3260781) (lf 4094042157))) (node (node (lf 2617319431) (lf 34638307581975) (lf 13429788191944442740780) (lf 139649252048936)) (node (lf 3691192343) (lf 140200551866551) (lf 17114783927) (lf 3691192343)) (node (lf 30239724216359) (lf 6376005711) (lf 3326211) (lf 30239724216359)) (node (lf 3288719375) (lf 69825498701903) (lf 100065222246416) (lf 3288719375))) (node (node (lf 1677860873) (lf 4094124083) (lf 69826572574767) (lf 138550679928886)) (node (lf 51131384569877) (lf 1459221259950268420) (lf 9372081034554964132026) (lf 51131384569877)) (node (lf 127005875298439) (lf 6510223437) (lf 3309863) (lf 127005875298439)) (node (lf 8781505959783715618958) (lf 1876069) (lf 1925144) (lf 8781505959783715618958))) (node (node (lf 7674566190327676371080) (lf 4094074909) (lf 8855513644349823500462) (lf 15772450916)) (node (lf 319523) (lf 5436383241) (lf 69826438225983) (lf 319523)) (node (lf 8560081976655523119240) (lf 2023647) (lf 3162439) (lf 8560081976655523119240)) (node (lf 132503030800529) (lf 1062977070777794724) (lf 139648446742556) (lf 132503030800529))))) (node (node (node (node (lf 1161947396767268868) (lf 3557187603) (lf 56631426072614) (lf 12214255651)) (node (lf 1543675923) (lf 68723570810925) (lf 62129789829200) (lf 131956831289446)) (node (lf 1466531) (lf 745551) (lf 141304358985967) (lf 1466531)) (node (lf 1342104577880981538) (lf 135254830006422) (lf 3244363) (lf 1342104577880981538))) (node (node (lf 4630683653) (lf 29140413874196) (lf 1925347) (lf 17046683683)) (node (lf 99516339626131) (lf 516151) (lf 811059) (lf 99516339626131)) (node (lf 99517145063557) (lf 7315497029) (lf 141304359002353) (lf 99517145063557)) (node (lf 11879686309) (lf 12839492372788972978204) (lf 3285391) (lf 11879686309))) (node (node (lf 13355786375) (lf 105015777091735) (lf 139104396091565) (lf 126455917625396)) (node (lf 13745439023113) (lf 4161241136) (lf 8523849851) (lf 13745439023113)) (node (lf 56628540137479) (lf 7449862223) (lf 3277077) (lf 56628540137479)) (node (lf 4228243471) (lf 17114587343) (lf 139647641436176) (lf 4228243471))) (node (node (lf 92368171745412) (lf 12819325083) (lf 13503584176538181550126) (lf 1925315)) (node (lf 8117414155484147122316) (lf 1630279) (lf 68727664902204) (lf 8117414155484147122316)) (node (lf 26391030841352) (lf 7583965201) (lf 3260715) (lf 26391030841352)) (node (lf 3288703017) (lf 486444291670442020) (lf 10940022812) (lf 3288703017)))) (node (node (node (lf 1597573) (lf 12550840499) (lf 8781695141208057757862) (lf 786467)) (node (lf 5570224147) (lf 139100906021045) (lf 141303419363565) (lf 16913358972)) (node (lf 55528357437477) (lf 1794253) (lf 141304358887647) (lf 55528357437477)) (node (lf 1433763) (lf 8255152219) (lf 3178845) (lf 1433763))) (node (node (lf 13221568645) (lf 101716973625493) (lf 62129722662989) (lf 13087604776)) (node (lf 12147990677) (lf 1040447) (lf 2023603) (lf 12147990677)) (node (lf 125906229502117) (lf 14027432077) (lf 3162371) (lf 125906229502117)) (node (lf 11611185293) (lf 16980353229) (lf 3187075) (lf 11611185293))) (node (node (lf 1122313) (lf 9076653869361651925158) (lf 8855504637150434525356) (lf 139650057355316)) (node (lf 1677885448) (lf 491568) (lf 8523833403) (lf 1677885448)) (node (lf 100617059377319) (lf 16040845519) (lf 3195173) (lf 100617059377319)) (node (lf 11879702671) (lf 6510329948) (lf 11274616856) (lf 11879702671))) (node (node (lf 9961593105863934074886) (lf 1548349) (lf 140203907735759) (lf 15301640288)) (node (lf 51678791516174) (lf 15503843527) (lf 139105067180253) (lf 51678791516174)) (node (lf 128104447402149) (lf 131955422773452) (lf 3211569) (lf 128104447402149)) (node (lf 91882494582086001678942224) (lf 130307766132933) (lf 13087506460) (lf 91882494582086001678942224)))) (node (node (node (lf 1335443) (lf 12550824083) (lf 132506789404901) (lf 15435874339)) (node (lf 801725406134829203) (lf 139100905971869) (lf 141303419314353) (lf 139654889193596)) (node (lf 55528894341157) (lf 1925327) (lf 140204578824383) (lf 55528894341157)) (node (lf 1053944579064430754) (lf 1126021967399051418) (lf 3318163) (lf 1053944579064430754))) (node (node (lf 13221798021) (lf 846776247694688404) (lf 68726792429613) (lf 15771959336)) (node (lf 1677910035) (lf 69823216672815) (lf 137455464104114) (lf 1677910035)) (node (lf 8412526037914533249156) (lf 8707854109071898083468) (lf 3252619) (lf 8412526037914533249156)) (node (lf 1433647) (lf 1826911) (lf 10939924496) (lf 1433647))) (node (node (lf 13745036271621) (lf 101717107974313) (lf 62129856897103) (lf 126456051843126)) (node (lf 119859250954395) (lf 1613893) (lf 17114816731) (lf 119859250954395)) (node (lf 127004935774343) (lf 6510223439) (lf 3162407) (lf 127004935774343)) (node (lf 12819226767) (lf 6913040483) (lf 786456) (lf 12819226767))) (node (node (lf 113261375774854) (lf 68723570860085) (lf 140203773452463) (lf 16912449632)) (node (lf 1319056) (lf 5436399685) (lf 1139548160517701820) (lf 1319056)) (node (lf 128105521225897) (lf 14832672917) (lf 3178821) (lf 128105521225897)) (node (lf 97318390276241) (lf 1062977070778040484) (lf 15771861020) (lf 97318390276241)))) (node (node (node (lf 1409359877) (lf 29140480991253) (lf 128108541542568) (lf 16107044899)) (node (lf 15944596496389) (lf 4228341815) (lf 9445818464107209818288) (lf 15944596496389)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 9445881521099733975230) (lf 88255274414894044026257412)) (node (lf 7315267629) (lf 68725987057741) (lf 3309933) (lf 7315267629))) (node (node (lf 4764803079) (lf 34088551858214) (lf 139104396091621) (lf 100067638165556)) (node (lf 30238247673863) (lf 140200551833775) (lf 2023655) (lf 30238247673863)) (node (lf 56628003282983) (lf 7449747535) (lf 3350935) (lf 56628003282983)) (node (lf 7449485359) (lf 6510338127) (lf 13087408144) (lf 7449485359))) (node (node (lf 2751668233) (lf 4094124059) (lf 69826438291535) (lf 139650191573046)) (node (lf 414364153013288980) (lf 15369609413) (lf 2072701) (lf 414364153013288980)) (node (lf 1384489) (lf 7583965261) (lf 3326247) (lf 1384489)) (node (lf 1450033) (lf 59930162274341) (lf 16107044888) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 8389107765) (lf 9372026984762365821102) (lf 131956697071716)) (node (lf 417827) (lf 5369282628) (lf 69827176546398) (lf 417827)) (node (lf 8560118005452542083208) (lf 1826967) (lf 3211591) (lf 8560118005452542083208)) (node (lf 1080961229026328744) (lf 1892455) (lf 11274616867) (lf 1080961229026328744))))) (node (node (node (node (lf 1106053) (lf 3959873587) (lf 60480052314150) (lf 12215148598)) (node (lf 1812111379) (lf 68723570810909) (lf 62129789829168) (lf 138553901154406)) (node (lf 1859747) (lf 181425459019852) (lf 141304358985951) (lf 1859747)) (node (lf 1433773) (lf 1794139) (lf 3260747) (lf 1433773))) (node (node (lf 4630814725) (lf 32988905898004) (lf 2056427) (lf 17046986878)) (node (lf 10537312403) (lf 8523341879) (lf 67076786634802) (lf 10537312403)) (node (lf 125906229469349) (lf 7315628109) (lf 17249059068) (lf 125906229469349)) (node (lf 12685025453) (lf 16980353243) (lf 3309935) (lf 12685025453))) (node (node (lf 13355835527) (lf 101717107859607) (lf 139104127590605) (lf 15772057652)) (node (lf 1677901844) (lf 507964) (lf 8389615707) (lf 1677901844)) (node (lf 88858040197222780681601030) (lf 14966989007) (lf 3293461) (lf 88858040197222780681601030)) (node (lf 7449600047) (lf 139652943790286) (lf 10469212184) (lf 7449600047))) (node (node (lf 86321394720901) (lf 16845889723) (lf 140203907735783) (lf 16107724912)) (node (lf 8117414157133615890572) (lf 6912860231) (lf 68727664771132) (lf 8117414157133615890572)) (node (lf 26391030824968) (lf 62128917192721) (lf 3309867) (lf 26391030824968)) (node (lf 7583703085) (lf 59380406452260) (lf 92369446043676) (lf 7583703085)))) (node (node (node (lf 1204359) (lf 12148170899) (lf 9076843046387410583718) (lf 1335392)) (node (lf 10134659219) (lf 139100906021021) (lf 132507192107185) (lf 17047576702)) (node (lf 29139809902597) (lf 1925325) (lf 141304358887615) (lf 29139809902597)) (node (lf 1532079) (lf 6376087635) (lf 3244381) (lf 1532079))) (node (node (lf 11074117765) (lf 846777897163571364) (lf 62129722662957) (lf 11275075624)) (node (lf 12147925125) (lf 69823216705591) (lf 2056419) (lf 12147925125)) (node (lf 125906229436549) (lf 15906480325) (lf 3187075) (lf 125906229436549)) (node (lf 15906218149) (lf 14832738461) (lf 3219847) (lf 15906218149))) (node (node (lf 22541666164743) (lf 9076653869361651925142) (lf 9298240007368015970476) (lf 13087719478)) (node (lf 102814874558611) (lf 1614019) (lf 17114833147) (lf 102814874558611)) (node (lf 127005338443943) (lf 16040714383) (lf 3227941) (lf 127005338443943)) (node (lf 16040468655) (lf 6510329936) (lf 12080021528) (lf 16040468655))) (node (node (lf 96216999387271) (lf 4094124085) (lf 140203907735727) (lf 15435874400)) (node (lf 51681207468046) (lf 13893165191) (lf 1153060609606910172) (lf 51681207468046)) (node (lf 128104984289447) (lf 114912791199888) (lf 3326257) (lf 128104984289447)) (node (lf 97318524493969) (lf 128108474179749) (lf 10469769244) (lf 97318524493969)))) (node (node (node (lf 1597587) (lf 6863008549520194945170) (lf 128108608659625) (lf 15436374118)) (node (lf 1220629) (lf 139100905906333) (lf 9445818464107210014928) (lf 1220629)) (node (lf 55528894275589) (lf 1794243) (lf 140204578693311) (lf 55528894275589)) (node (lf 1417261) (lf 1810525) (lf 3178861) (lf 1417261))) (node (node (lf 1105927) (lf 846777897163456660) (lf 13429734148748914294828) (lf 131952670539816)) (node (lf 30238247673875) (lf 8523341879) (lf 17114783975) (lf 30238247673875)) (node (lf 8412526040113556504708) (lf 1695823) (lf 3260675) (lf 8412526040113556504708)) (node (lf 3288719399) (lf 69825498701915) (lf 92368640737296) (lf 3288719399))) (node (node (lf 22541666164741) (lf 12416630952) (lf 62129856897071) (lf 15772074038)) (node (lf 119859250946194) (lf 6778626117) (lf 17114816699) (lf 119859250946194)) (node (lf 100617059360903) (lf 7583965263) (lf 3211559) (lf 100617059360903)) (node (lf 16040583343) (lf 15504023779) (lf 15301640216) (lf 16040583343))) (node (node (lf 1187857) (lf 68723570860061) (lf 131407143362735) (lf 17046683744)) (node (lf 1335331) (lf 4765294601) (lf 1153060608667254972) (lf 1335331)) (node (lf 6789194545579406164104) (lf 14765555860) (lf 3293509) (lf 6789194545579406164104)) (node (lf 132503030833321) (lf 1044961022799544484) (lf 131951865233436) (lf 132503030833321)))) (node (node (node (lf 2483101701) (lf 33538661720085) (lf 131957033566376) (lf 16107462768)) (node (lf 29139004497941) (lf 516155) (lf 9445818463007429755056) (lf 29139004497941)) (node (lf 99517413531813) (lf 6241787981) (lf 9445881521099197104318) (lf 99517413531813)) (node (lf 4094009381) (lf 53332555702301) (lf 3342701) (lf 4094009381))) (node (node (lf 2617434119) (lf 34088551858198) (lf 132507057823949) (lf 13087703092)) (node (lf 12282159251) (lf 105015844192430) (lf 16577781943) (lf 12282159251)) (node (lf 56628540153895) (lf 5436465167) (lf 3326217) (lf 56628540153895)) (node (lf 4228243495) (lf 8523620447) (lf 9664462864) (lf 4228243495))) (node (node (lf 79790579942186610048679940) (lf 4501284810151336230938) (lf 69826438291503) (lf 1597536)) (node (lf 88521223397525) (lf 13758931077) (lf 68727732019261) (lf 88521223397525)) (node (lf 26940786663433) (lf 62128917192781) (lf 3162411) (lf 26940786663433)) (node (lf 3288719401) (lf 59380406698052) (lf 16912449560) (lf 3288719401))) (node (node (lf 7674638256168252850312) (lf 4094009373) (lf 9372022478413690945710) (lf 138553766936676)) (node (lf 811043) (lf 4698177544) (lf 69827176546366) (lf 811043)) (node (lf 8560118009301034107016) (lf 1630359) (lf 3227975) (lf 8560118009301034107016)) (node (lf 1466419) (lf 61029808136231) (lf 11275624488) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93a34bc2a5058d 0x131428046998416 0xad409d823c8d37 0x152c2b1811b030a) (w 0x14b4299852f0a6a 0x12cc205413b800a 0x114c27f44ad895a 0x1404251823e8d3b)) (q (w 0x1a86100823e8d3f 0x139a351c4cf09dd 0x10f432146a5898a 0x1002353c6490c96) (w 0x16bc2c146a987aa 0x166e2d2859a8d57 0xfca356c4cf09e5 0x133c27846af887a))) (q (q (w 0x49c33d81948d63 0x1402359c101023e 0x47c0ca46b5854e 0x7140e0823c8d6f) (w 0x71610082248383 0x1ae61cb842909e9 0x162235dc43d09ed 0x61418385670b2a)) (q (w 0x108c23781948d7b 0x1b060a882508d7f 0x15a2361c0a90031 0x93a2b4c1850a7a) (w 0x12941f1424f8976 0x1b1e14d82ca8d8b 0xece1d9844309ed 0x1b2605682950461)))) (q (q (q (w 0x1402365c2bb0329 0x159c0c246cd8996 0x1b3e22985028acf 0xe5223fc34908fd) (w 0x130412840d181a2 0x1b4e10082228da3 0xb32361c0af0d85 0xa9c16546d583ba)) (q (w 0x1b66153823c8daf 0x12d236dc1110441 0xd841e744d989b2 0xc1c35585a08dbb) (w 0xa0c16646ab88c2 0x1b6425186b48dbf 0x1b8e15682ca8dc3 0x7a437146e583ba))) (q (q (w 0x1ba6100823c8dcf 0x14ca375c4cf0a31 0x142b186ed8b56 0x1bc614981948ddf) (w 0x1bc2379c39706ed 0x1bb42c246f1851a 0x8ca376c307000a 0xd8417e46b78d6e)) (q (w 0x1bde10082208deb 0x8ca37cc4a107c1 0x9b416446fb8416 0x9b411846fd89ea) (w 0xa3c14b81948dff 0x1c061df83ce851f 0x25229dc53d0a75 0x84425a453d841e))))) (q (q (q (q (w 0x1c1615386e88e07 0x652383c36107a1 0x9f4166470989ae 0x1741b083008e17) (w 0x1c3e02e83008e1b 0x1392388c2010481 0x7a438547138862 0x1c5e05980ca8e2b)) (q (w 0x14ce29a85330009 0xbfa29ac26d09cd 0x15a42d4471980ba 0xd4c214849a8e37) (w 0x1c7e05980c68e3b 0x1bfa390c32509c5 0xd4c24d4723812e 0x1c9e105822e8e4b))) (q (q (w 0x612394c14f0329 0xb541fb46ef8dde 0x85425a472b8212 0x158c0c2472d89ae) (w 0x1cbe252823c8ac7 0xf7a398c29b0a45 0x161418347338942 0xa4414581948b0b)) (q (w 0x12c413186b68e6b 0x13406646b7884e 0xae01580648e6f 0x85a39cc1ab0461) (w 0x1a40d940938126 0x17402d85b6842f 0x1cf605d82428e77 0x1cfe36c84a30a01)))) (q (q (q (w 0x14b6297852d0009 0x32a297c4270e11 0x25c0634709817a 0x146a3a1c0b30e83) (w 0xa8438d4745899e 0x13f428081c708c2 0x1c6e05080cc88c3 0x18da3a3c0590199)) (q (w 0x1b7432c47498dba 0x1d3617083f68e97 0x58a3a7c05d0195 0x26c06347518222) (w 0x1d5604f80cc8ea7 0x3323abc1e90599 0xa6c163475980ba 0x1a6e1df869a8eb7))) (q (q (w 0x12d23aec05d0ea1 0xcb41b6475f8426 0xb2a196c07f00f2 0xa943744761854a) (w 0x9ac13484b48ec7 0x10c414284e484d7 0x1d9602e81648863 0x6523b3c45309f9)) (q (w 0xf54201476988ea 0x117422f86bc8ed7 0x1b0e16886c28edb 0x100a3b7c3d70815) (w 0x131427e477188a6 0x1dd617284128ee7 0x13c23bbc3650605 0x114c3b94779887a)))))) (q (q (q (q (q (w 0x1df625e84128ef7 0x102a29dc53b0009 0x1314271477f896e 0x105425e840e8f03) (w 0x984160478387ae 0x1b2e15e86ca8f0b 0x9323c3c12f0465 0x74412841d383a6)) (q (w 0x6540e8c20b0d32 0x1e123c4c4a909a6 0x8ca3c2c69903a2 0x1b2c34c47398e72) (w 0x1e361ea84048f17 0x1e1610587850461 0x146a3c5c4bb0f15 0xf5c204478f8962))) (q (q (w 0x1e4e26284fe8f23 0x148428e846f0a5d 0x147c25485208f2b 0xbc0d681328a3f) (w 0x109c26d402f8202 0x11ee211847a835b 0xf62179c2d105e5 0xb3c17143d985a6)) (q (w 0x11f6211847c85c7 0x113a226c4210899 0x404099444f8842 0x4c608081308267) (w 0x4da09ac1010269 0x108c23f41378202 0x24e134809288ff 0x52a0a3c0fb028d)))) (q (q (q (w 0x3ec0a4414b81f6 0x46607c81188293 0x47208dc0f90235 0x3e409d411d81f2) (w 0x9a629c80048277 0x1226dc5310009 0x157c0c240058a6e 0x14c62b081848a43)) (q (w 0xc1a0c2c5650309 0x160c18345378b02 0x157e2c383068a73 0xc1a2b0c589060d) (w 0x16b42aa43078b16 0x15962d6857a8aab 0x14da290c5ad0a41 0x16bc2a645378b5a))) (q (q (w 0x136e2d784da8a9b 0x14e2298c5af0a61 0x16ac2a145398b5e 0x153e2d5854e8a87) (w 0x15fa2acc5ab0ab1 0x1694002457b8b56 0x6162d28184800b 0x151a2afc5a50abd)) (q (w 0x16542bb45478b2a 0x15fe2ca85928aef 0x1582134c59504d1 0x15cc2a045618b2a) (w 0x154e2b985528a83 0x14fa2aec5730ab9 0x15cc2a4453f8ae6 0x15be2b9856e8a93))))) (q (q (q (q (w 0x622b9c6650031 0xb3c00c43118622 0x16063048018859f 0x62168c2d10031) (w 0xc2c00c42d385a6 0xc5e18b80188617 0x622c1c62d0031 0x19a400c45878cc2)) (q (w 0x162e33580188b13 0x622c9c6670031 0x198c00c45958c9e 0x16ae2e980188b4b) (w 0x622d6c65f0031 0x16f400c45af8c7e 0x662f680188b7b 0xc6200bc0170631))) (q (q (w 0x3418c45d38c16 0x4e0098318801b 0x15ca18cc61b0ba5 0x41c1ec45738c36) (w 0x24e082809287b3 0xb4a2c0c0f70b01 0x17fc2c142d3820e 0x161e30985868b07)) (q (w 0x162a2c4c6230b11 0x187c2c9458b8c4e 0x165630385948b27 0x16aa2d2c6170b49) (w 0x183c2d645ab8b96 0x16be30185ae8b5b 0x622dac5b50b79 0x1b1411040198bca)))) (q (q (q (w 0x80c37745bd8222 0x12fc20745d3840a 0x13ca304c1530bdb 0x185e226860b8362) (w 0x135c39c82990461 0x1b2c12742998962 0x18b615682c6849f 0x1bac28e81d7057d)) (q (w 0xa9432e463f899e 0x494119464f855a 0x17a2330c20b0cbf 0x13ba331c27d0506) (w 0xb541ef46178c2e 0x199e14186968ccb 0x119c334c1530815 0x1b1616a83768cd7))) (q (q (w 0x138a3cbc033045d 0xc0a3ccc3e10942 0xed41c2479b86c2 0x4f40a086ee8f3b) (w 0x1e7e267851c8ddf 0x1b323d0c0b70a65 0x10b424246cd876e 0x1e9604e80cc8f47)) (q (w 0x1ae61e886b90915 0x4a3d3c3b90799 0x167421d407180e2 0x82411f47a98ac2) (w 0xedc1e647ab816e 0x1e7e25c879e8f5b 0x15c23d7c0b5018d 0x1512144c289030a))))))) (q (q (q (q (q (q (w 0xe6c3d64571800a 0x1ec605d80ca8f5b 0xcbc11a803505c5 0x13cc27b83770962) (w 0x1ed61d880ad0f67 0x1ec23dbc3610d71 0x26413447b180ba 0x1eee251823c8f73)) (q (w 0x1a3c00680130b15 0x1efe05c80ca8f7b 0xf8430847c1809e 0x12123e1c0f901fe) (w 0x2f43d047c5868a 0x1f1e04b86f28f43 0xc0c06683d105aa 0x162a3e4c05d06c2))) (q (q (w 0x2ec11f47cb8182 0xcc401882e28f9b 0x39e05680e706ee 0x9dc3e7c4c909cd) (w 0x1f4625c852284ef 0x1f4e0dc81bd09fd 0x1f560dc81bd0a05 0x8dc11a820b04ad)) (q (w 0x32c01f81628faf 0x165c21c47d9809e 0x1f760ce87db8a6e 0x6e40db87bb0fa5) (w 0x1f7e01283e68f77 0x1baa3f0c19d0871 0x57c12047e38a4a 0x9406647e58196)))) (q (q (q (w 0x1bb616c86ec8fcf 0x1fa60ce83b90fb5 0xf9a3f5c5250f3d 0x9b43eb81090dda) (w 0x1bb607580b9058e 0x2143f487c30772 0xd6c06680cb012e 0xcec3e4815d00ba)) (q (w 0x16223f4c3d1079a 0xc1a3f6c0c1017e 0x6dc12147ef8ade 0x3e40b147f18372) (w 0x66c27447f381f6 0x1f3a3fbc4350feb 0xbac38c47f984e6 0xc7439984e28ff7))) (q (q (w 0xee435e47fd8866 0xf443fe833b0fff 0x1743f948018ff2 0x1fdc0ef88010fe7) (w 0x15c62b880a29003 0x1f5a3f4c8010fd1 0x1fa41e648018212 0x200e02084048fd3)) (q (w 0x20160de81b70ed5 0x1002403c3d507c1 0x1d62404c341068a 0x15c3f3480b8ae2) (w 0x32c042853a8fcf 0x20360b08113019a 0x1f82401c03f1005 0xf541ef480f8642))))) (q (q (q (q (w 0x204e02e81629023 0x16123efc1130fbd 0x1f04406481586aa 0xc8c19383e6901b) (w 0x164404c83a4902f 0x20662c2855f0a66 0x206e11a84b109e5 0x167a3eec3270fb9)) (q (w 0x28a40ec7e10ad2 0xd5435e481f8736 0xa840c28545103e 0x2143eb826d058e) (w 0x44c06580cd012e 0x86408480f902c2 0xc7c0f281df02ba 0xa843664185879e))) (q (q (w 0x1182410c81d0fba 0x20841f088070942 0x128440e83e088c3 0xcf428184fd0542) (w 0x6143f9831f08c2 0x1fa43e483bf079e 0x14020c2c1e503be 0x15c2230c2a1099a)) (q (w 0x2076042839f0172 0x3c60dc81bb01e1 0xe920ddc32707bd 0x1f74376458f8b1e) (w 0x334042809702ba 0x200a376c3890196 0xd0418047dd87aa 0x1fa43e483c90dda)))) (q (q (q (w 0x1b1438c46ed82c2 0xc1a411c0411043 0x20340028545103e 0x21408982190f82) (w 0x160b080cb019a 0xa7c163825d01dd 0x3be3e085330ac6 0x1bb41e78005067e)) (q (w 0x44c0f281df0fd2 0x58406580cd010a 0x44c06580cd103a 0x163f4821902c2) (w 0x155c3f088070295 0x21429d84db0b3e 0x1f6402e8163019a 0x9760ef874f102e))) (q (q (w 0xf542cb85550295 0x58c1f383e30fc2 0x205c12e80570fce 0x1fa43e480050fb2) (w 0xa742b1400583be 0x14cc11b826d058e 0x33405b80bd012e 0x4240b081130196)) (q (w 0x202a12ec1e503be 0x159c14e82c704e2 0x15160f281df04d2 0x15fc1d283050ff5) (w 0x1f842cb859d0aca 0x3341f3813f013a 0x151402b87e702c6 0x1f6440b874f016e)))))) (q (q (q (q (q (w 0x1411c825704ba 0x1fa43e4815d0432 0x133c21484ee800b 0x189430e87c30a4a) (w 0x1f240c280050c42 0x13f2002c7e9072e 0x6161dd83cf067a 0x97621a819b09c9)) (q (w 0x1b12182c2a1058d 0x178c1f18545815a 0x13922aac0f901fe 0x208c2b845658e66) (w 0x32c0668097010a 0x155410c81610226 0x15c2089c3970742 0xcfc1e74161810a))) (q (q (w 0x14ec18383bd01de 0xcfe01a82ce81df 0xb1c2ab829f0a61 0xf9c1ea84e10296) (w 0x15c3f3816307c6 0x15fc0b087588aff 0xe5c1d085550432 0xa7c163457f8fb2)) (q (w 0x15fc3a746ed84e6 0x1cce05b880a8aff 0xf9c11d84e1058d 0x1ccc02b87e702c6) (w 0x7943ec857f0e9e 0xe842aa821903be 0x1fa40028113072e 0x44e1b18302800b)))) (q (q (q (w 0x97621a86f904b9 0x94c1c2850f078d 0x127c24d84c10416 0x4e409f841d0ca6) (w 0xff4184830d065e 0x8c17582e302c6 0x1040b0857b0036 0x32c06685850166)) (q (w 0xbfc1a9835505ca 0xddc16a805d0606 0xe641d085f1015a 0x7740ae8219073a) (w 0x1f24002867d0c22 0x1b3435e450f872e 0x1184156831b06aa 0xb8c02e8303077e))) (q (q (w 0x149401a82d50d02 0x2b43da823506ee 0x3ba2bfc611052a 0x1740668085013a) (w 0xd5429b40ef8c22 0x1f6408e83010a96 0x3bc000804f0082 0x17c41cd839f0e9e)) (q (w 0x8640ef81e50afe 0x1ec4329820b072e 0x15fe027870881df 0x19f428780ef0cfd) (w 0xb6a077c7c9000a 0x1741ad82ff0fce 0x1d3a287c38505ca 0x1f6429d46f98166))))) (q (q (q (q (w 0x3343f38085023a 0x17417f85530196 0xe1428782e50af2 0x184410c84c10df2) (w 0x1ec601181628e67 0x19e406687b5827e 0x143c13484bd00ae 0x15fc30880b3016e)) (q (w 0x82402b82688a1f 0x15e428787e50196 0x15fc30885690ace 0x81c05d87e48a1f) (w 0x77c39986530a1e 0xf341e883b503ca 0x138a002c00501de 0x6743fa40ef886e))) (q (q (w 0x19e61aa83ce8a1f 0x147429184670a55 0x1f0602e81668e67 0x20023e4c0af0b11) (w 0x1f660668167012e 0xcfa3f0c0ad06ed 0x5743ec433f8202 0xc1c21a85688fb3)) (q (w 0x1f9e26185228fcb 0x9023f4c4cd09fd 0x111435847f58176 0x149435647fb8526) (w 0x9b402e87d88d5b 0x10da002c005059a 0x6ca3ecc5610b3a 0x1af20d9c069088a)))) (q (q (q (w 0x19941bb48018642 0x9cc182466587a6 0x77c0f28566860b 0x203615582ca9017) (w 0x205e23581590815 0x1f240ec5250ff5 0x3c032881f80ea 0x214051406581ae)) (q (w 0x208e3fc86bc81af 0x17418148258552 0x20a615182ca904f 0x1cf2415c4af0a45) (w 0x1b2c28e473d854a 0x1fee26785250ff6 0x58a416c271058d 0x134c27a482f8272))) (q (q (w 0x20ce05d80c69063 0xf8a41ac2d905fd 0x424417483787aa 0x20e609f8162905f) (w 0xf3241dc33b0799 0x4c19f483d877e 0x21061d083cc907f 0x210e1dd83b70ac1)) (q (w 0x1612414c1df1051 0x1ef2422c3bb076e 0xf3a3dec68f002e 0x21261b08847876a) (w 0x1a3a425c363079d 0x8ba426c4270a32 0x2132117c1050202 0xb941c2484d8846)))))))) (q (q (q (q (q (q (q (w 0x62428c0b3109f 0x1a7a429c0ad015e 0x215615b80bb077e 0xb3242bc4c709c5) (w 0x2a442948598502 0x1a7e153869e90a7 0x8c242dc42507b1 0xeb435147978f2e)) (q (w 0x1cd411844438886 0x141424d485d815a 0x10a40d28329096a 0xf9c09982e307a6) (w 0xb54084803507c6 0xd043f781ec90bf 0xc0c17e83cf00b6 0x10a421a849b06a6))) (q (q (w 0x15940da846f03ba 0x1f5c1368735059a 0x1f8405682d510be 0x9542ff86350bce) (w 0xe5c25c84810416 0x1fbe1cc839d0742 0xbf41e783410d79 0xb3416383530372)) (q (w 0x10a421a84e10936 0x148a42fc399073a 0xde4258820d057e 0x102c2048235029e) (w 0x217c1f386650212 0x12e407a81fb0dda 0x1f8416a80ad0c0a 0x119c1cb83a10bd6)))) (q (q (q (w 0x44e02d811281eb 0x201420082e70d79 0x138442f82cd08a2 0x19541ea83df086a) (w 0xe7407380f50dda 0x1f8416a86050732 0x7ec1cb83a10bd6 0xbf41a083ce81cf)) (q (w 0x15b41a9853901eb 0x10a421a81ed0936 0xb342b281b508de 0x7ec073826d0e6a) (w 0x1f8416a81130b76 0x18ac30386570bd6 0xe841cb84810fde 0x194a073c399073a))) (q (q (w 0x39c332c63104aa 0x1b2c23787e681cf 0x9b4148873509ce 0x1dac23386328fdf) (w 0x7740db81bd0936 0xee435e82a90596 0x10a421a885f8bfa 0x1fbc3eb81090f32)) (q (w 0x18d42ff84b9015a 0x217a430c3b50ff2 0xa0c3fb84e90852 0xd4c1e687f90dbe) (w 0x21842f3485f87a2 0xd4c1aa835b10be 0x1412a83d1079a 0x8a410b819490bf))))) (q (q (q (q (w 0x1cd442d84b5041a 0x126c23784670a0a 0xb642a98118842f 0x131c0cf83df060e) (w 0x138c3cc84e90942 0x1b7c40287fe8453 0xf343fc86050bd6 0x119c32a82170f33)) (q (w 0x8a421484350936 0xd541ad85bb03f6 0x195c1e8835306c6 0x39c42f862b0c0e) (w 0x149c25c852b0432 0x3d2073c0050cca 0x6e40f640f586aa 0x10d427082cd058e))) (q (q (w 0x42413687d6842f 0x15bc10b83e70aca 0xb5408980f5060e 0xe642f380ad0fc2) (w 0x181e1cb83a1073a 0x624184830d00c9 0xd409982e3030e 0xbc05687e101ca)) (q (w 0x33406b80ca80cb 0x160a06bc2d905f6 0x1f429d808300e2 0x18d4026805900a2) (w 0x2e417540718bfa 0x4ac03880cb05fe 0xf8c1e984b50a5e 0x15242be81b501ae)))) (q (q (q (w 0xee418385390d7a 0xbc03283af0752 0x86405687d70212 0xd542fe85ff0972) (w 0x141b185b706b6 0x144065406581b2 0x12e43f7806480e3 0x1fe431a85ff0416)) (q (w 0x8641148435076a 0xf341e8835506b6 0x19600284810c0e 0xb1c1dc81b90d79) (w 0x1942f386df0506 0xd541ad8229086a 0x181c3fc83d1079a 0x9542fe841d07fa))) (q (q (w 0x19624080050432 0x2014253838f1045 0xa6c16382cb09be 0xf540ff84b10a46) (w 0x14d2072c435076a 0x39425a82350986 0x8a421a8799015a 0xf441e6835506b6)) (q (w 0x39630284b90432 0xf7c183856f042d 0x1f8416a811301ea 0xe841ce83990bd6) (w 0x19541ea80e5072e 0x18ac20c817110b6 0x124c24a849100ca 0x14ac240852701ce)))))) (q (q (q (q (q (w 0x2162032c0050cca 0x1fc416540e58fee 0x208c05d82a501cf 0x3ec07e82408267) (w 0xcec1dc81330176 0x1ff407283cd07a2 0xa04163417187a2 0xb2a099c133054a)) (q (w 0x10cc1ef438f900a 0x1f94114449185ae 0x5c60b880648927 0x137e05d82a5047d) (w 0xd6c1aa83b90265 0x1844099c3d1079a 0xf7a0b8c06502e2 0x15b42a1821701ae))) (q (q (w 0xe741d085390b0a 0x46229ac3630732 0xf9c17f828100b2 0x85c06b82e50aca) (w 0x15b42a1854f0812 0x14d429c858507a6 0xd8c1cc839d0742 0xb8a1f3c48108ce)) (q (w 0x1442b84665865e 0x32c06387ab00b2 0x8643ccc0bb054a 0xe5c1d085550fcb) (w 0x1fc63f085f28aab 0xd543fbc3bd079d 0xbf402882ea8fff 0x218617382fc90bf)))) (q (q (q (w 0x15560b8855500c9 0xf3a42fc85f0605 0x18443cc48639012 0x8640b883a10aaa) (w 0x15dc2ce406580ca 0x155641d83d082e3 0x20ee15181430479 0x9a43d081450481)) (q (w 0x1002432c5670ac6 0x218c433c33d0672 0x124c0da885c90c7 0xf341ad83550772) (w 0x86430386ed07a2 0x82c2fe86350bfe 0x4ca434c4810c56 0x21a42fe84810c0e))) (q (q (w 0x1429580650c62 0x10cc1aa84928267 0x13a41e881b9098e 0x1b7c163827709ce) (w 0x179c13bc3a10506 0x8642fe86310266 0x16cc4124133800a 0x126c0ee81fb0596)) (q (w 0xd4c1b182290852 0xee423384190ffa 0x1a0c105885c8453 0x6dc117876b0caa) (w 0xb1c165826d037a 0x124e41181b50552 0x60c30a84630ed5 0x15842d3849301f6))))) (q (q (q (q (w 0xf343fe80e50772 0x86407283cd0452 0xcec27c8481000a 0x1c8a0c1c3cd07a2) (w 0x137c06382c703fe 0x60c249c0bb054a 0x25c38f878a8307 0x181e3938231023e)) (q (w 0x82c1e683b50fde 0x1b7e33d86130972 0x60c36f84930ca5 0xf9e20c83e68307) (w 0x82c05686ff0ac9 0x15bc32a80d7042e 0x14d418383d50a92 0xe641ce80d90432))) (q (q (w 0xaf412640d786c6 0x85e105885d029a 0x8641aa83e701ad 0x151442f40d78902) (w 0xb5442f454987fa 0xaa41c745658fe2 0x10041748146871f 0xf541c784630ed6)) (q (w 0x169c2be85490aca 0xc1c2b085390aba 0x152606c84f90902 0x35c2a4854501e9) (w 0xe741cb84b9000a 0x35e0c184930732 0x194c30880d90fc9 0x35c309867b042e)))) (q (q (q (w 0x119c24d40d78972 0x85e10586068307 0x1a622a2c14d0499 0xa6628482990e86) (w 0xcec114885b096a 0x1410c80e5079a 0x17aa072c20b0972 0x864072860504ee)) (q (w 0x39624983d1000a 0x143c0dc84c71001 0x1fe427384e907a2 0xa0c2aa82cd058e) (w 0x39607286110be2 0x14d41f383d50be5 0x8a61d0848106aa 0xf6416384670e61))) (q (q (w 0xa6410b84b504da 0x1e642f542178416 0x8a41e783b5042e 0x17942fa85e30be2) (w 0x1410c80e50742 0x19409980d70972 0x462032c52b0a4e 0x106433540d78342)) (q (w 0x46613e84e481cb 0xb1a099c3f106ed 0x12ec3a24217854e 0x9de21e84ee8453) (w 0xa6622a82e70801 0xfd21ecc2e50811 0xfd21f3c441025a 0x75c0e9449387ae))))))) (q (q (q (q (q (q (w 0x2bc054858283a7 0x14d60ee84868a13 0x147c28e81d30a5d 0x16c3bb41d38d96) (w 0x15561ce87068a93 0x143e140850f0599 0x159607d80fd0479 0x8dc118820f067d)) (q (w 0x119c28c420f86ee 0x44441b456f896e 0x181e1d884f48bcb 0x882335c2010f99) (w 0x114420046df84fa 0x1c8e15b866a8dff 0x5ea226c32f0899 0xfd2398c04d03f6))) (q (q (w 0xbbc1c24743887a 0x1e6615382c48eef 0x8fa389c2810e25 0x6c422747e5854e) (w 0x1fbe0f48488889f 0x94a3f8c39707a1 0x9ec16347fd8536 0x208e36385229003)) (q (w 0x13ba412c4c104a5 0x217e267843d0a4a 0x16f2434c1c308c5 0x54c12845bd84fa) (w 0x21b618683c690d7 0x1bea437c5590295 0xb1a438c255024e 0x12fc126487384fa)))) (q (q (q (w 0x21de25b840890eb 0x21e61938389060d 0x1042381c4bf0e05 0x4c243dc467096e) (w 0x70c0a3487d806a 0x182243fc401080a 0xa3c418488187ae 0x5c2d54831832a)) (q (w 0x220e2ed800d0026 0x8a2442c0a90a79 0x9840ca42298d96 0x221e27984ef0362) (w 0x222604f83b10bed 0x139a2e9c5d30445 0x105c440488b850a 0x7641a7847a9103))) (q (q (w 0x3e407e86de911b 0x10a43e1488f8c02 0x224e3f985fc9123 0x1dc244ac1dd0595) (w 0x185244bc0ff01f6 0x105c20d861d0ee2 0x3fc07d87f30bfa 0x197e057865e8ee3)) (q (w 0x2a40e886b70461 0x130412a820b017e 0x1b0606086c08d6f 0x12d432f86b70b02) (w 0x95420c885b0982 0x1f0c21585fd0c3a 0x17243b886110fe6 0x1e2a35bc20b01ee))))) (q (q (q (q (w 0x160405f80a90e72 0x82c30c80f70d82 0x9323b8c2550976 0x8cc39c816d0d96) (w 0x12ec105861901ee 0x1c7c128416d84aa 0x2a42e4858102a2 0x9543c5c16d012e)) (q (w 0x1adc31284bb0416 0x17f43f985c89133 0x226a44cc8991137 0x189444c80af02da) (w 0x1eb4312416d8d6e 0x197c3b887db0bc6 0x101419282e70d92 0x184430a87c307c6))) (q (q (w 0x3ec240841b0832 0x82c0c080ff01f2 0x5b612a816d0c42 0x18740c0c3bf0db9) (w 0x197c25d878a8d6f 0x1892364c20b04aa 0x5b60b686c90d6e 0x224a35bc26d0c59)) (q (w 0x5b630685c902da 0x2a4364c65f0b01 0x954105825102a2 0x494014817c8ee3) (w 0x1e2c06085808f17 0x23c12a816d0496 0x93402486c88497 0x82c3b8808f0496)))) (q (q (q (w 0x5e2125c4c104aa 0x2fc0e58581024a 0x5b40a681d1049a 0x82c26082550d82) (w 0x1b0405f86c882db 0x1b2610584c104aa 0x197e12a820b0cbd 0x25413287390329)) (q (w 0x1b2434c865f0b02 0x3dc26086c102da 0x92c12a820b0c32 0x92e0ac876e82db) (w 0x16020b6c16d1135 0x9960068013002e 0x160623384b70e89 0x5b430282a50ac9))) (q (q (w 0x159613684f482db 0x122c16683970852 0x7ae0f5836707a2 0x12121b3c16d111d) (w 0x3f4112465f88a2 0x1b260b6860101f2 0xe923b7c26d0441 0x12fc1254771863e)) (q (w 0x1e2e1b386208497 0xca4132c61904c9 0x7c424c849f08e2 0xfd41f980350262) (w 0x12bc2688297051e 0x3dc21e82770d76 0x1dba13bc16d0c32 0x5b430080f901fa)))))) (q (q (q (q (q (w 0xbb423b84088edf 0x1124223819504ca 0x225c30a876f09ee 0x133c26984d10c4a) (w 0x186407b84a9095e 0x3de1d882770c3a 0xec407b876f09e5 0xddc16a83e481ef)) (q (w 0x3fc07c86c9012e 0x18443b784f70852 0x13da07bc3b101ee 0x27c3644277888a) (w 0x18042e480f70bc6 0x105c30840f782da 0xb543f985fd07c6 0x27c2f183b106ee))) (q (q (w 0x3e436480970b92 0x3dc0b6860101fe 0xf0c1e2826481ef 0x13cc35885190666) (w 0x884201826d08a2 0x3fc07c80fd01f6 0x133c25c816d0c02 0x3dc30a88970c4a)) (q (w 0x1aec44840f78c3a 0x9b42f183b109ee 0x3f41128221013e 0x5b430080f701f2) (w 0x1d1207bc6210b92 0xd9c07b43e588de 0x994176888081ef 0x1b6426882dd0c0a)))) (q (q (q (w 0xec421e84f506ee 0x1c921b3c0fd01f6 0x149c07b444788a2 0x9941b4849a88ef) (w 0x181c20184d108a2 0x10f416e81fb0c2a 0x18442d9841b06ce 0xddc16a83e30226)) (q (w 0x3ec31284770762 0x25c110826d01fe 0x3f4112809f0bc6 0x1fcc2fe860d01f2) (w 0x1e2a07dc16d0c02 0x3ee07b80fb0a4a 0x181207fc52b01ed 0x1a840bf8523048a))) (q (q (w 0xfb41f88451070a 0xb0c172804d018a 0x1f0c24283b503ba 0xf3c35c82fd0606) (w 0xddc30382d50852 0x12e407f83b1099e 0x178c04b822104da 0x1fcc2fe8225013e)) (q (w 0x5b430080f901fa 0x14a4306861d06c2 0x3de2e480f701f6 0x160207cc483101d) (w 0x95433040fb8a4a 0x39625b80e481fb 0x1fea07fc4c10d81 0x66412e416d8976))))) (q (q (q (q (w 0x74e25d81d282ff 0x104212ec4b70e65 0x1ee2132c40d0956 0x206a1b3c0f7013a) (w 0xa541d884f70266 0x5c41f4133815a 0x2b414a87b2881b 0x13c0b144118762)) (q (w 0x96443244778282 0x3dc120823f0286 0x96412d823c8907 0x6e439784028b03) (w 0x12ec25a45b3837a 0x4722f1c4cf0b93 0x141425a411d8332 0x108c3b445058a16))) (q (q (w 0x1222285c4b70826 0x1ea22fec1b70386 0x18062428489033a 0xf84192842f0d79) (w 0xf32302c0f707c6 0x1db2306c3cf063e 0x3dc377461181ee 0x14b607b852c8c2b)) (q (w 0x14ea26dc0f709b5 0x3dc299453b81ee 0x9a607b82688a67 0x15a22b3c0f70acd) (w 0x3dc2b1456981ee 0x148607b85208ac7 0x1af2298c0f70a61 0x3dc405461981ee)))) (q (q (q (w 0xa2607b82888c3b 0x15c2310c0f71031 0x3dc0b0457181ee 0x189607b87a082c3) (w 0x174a330c0f710c9 0xd5430c40f781ee 0x9a42ad81488ba7 0x157e2af85908d63)) (q (w 0x9a42b346b98ee2 0x9a42ad81468d77 0x1c922adc0851006 0x2441ca46bd83ba) (w 0x1b0621e85288123 0x6960d781a50935 0x1b262b18559028d 0x16b2377c3610911))) (q (q (w 0x19c400b800d0026 0x1cbe29d83068e4b 0xb1c166829d0c39 0x90425284028e67) (w 0x131c21986188e8b 0x1da627384e90992 0xe8a394c1030e51 0x14ca1d1c5370b1a)) (q (w 0x1db62b1858d8172 0x103a3b7c2550e4d 0x55625e815505e2 0x21aa3b8c6cb0a45) (w 0x4440b3478b897e 0x1ea60a984128f43 0x13c6210842709e1 0x102a334c4bf0cd1))))))))) (q (q (q (q (q (q (q (q (w 0x4fc11e47b3882a 0x1e8432347b98402 0x1fce09f87108f87 0x109421384c10969) (w 0x17d2405c20b0ff7 0x13ba407c68d0c0e 0xfca40cc421084e 0xfd240dc3f510fa)) (q (w 0x224253416982d2 0x20fe17083f88113 0x21960b2805d0bb5 0x102c09c863503ba) (w 0x21ae25e8423084a 0x19ec0ee80050f85 0x18d433885db00ba 0x62c0fe886b082a))) (q (q (w 0xa6c44a47c38322 0x109c25b852310d7 0x9b4278487d8846 0x13ec21582c90d1a) (w 0x14a41b084890916 0x105c20c867b0d16 0x19c434787c303ba 0x13c636b86568593)) (q (w 0x12f4164840b02a6 0x1094211887d0d1e 0x1a2c36e87c303ba 0xb2633887c30832) (w 0x64433d86b307e9 0x1ace21284210326 0x19a621284230cd1 0x774164868f09e2)))) (q (q (q (w 0x12dc41142c98f86 0x77421184270592 0x9f413d880e8593 0x13c61368421084e) (w 0x18142ab819f0a61 0x116c25084cb0292 0x140c35a803f08b2 0x1cfc34f879908c2)) (q (w 0x5741fe81dd054e 0x105c33d82c9076a 0x18163e184190d16 0xb2234fc6e10d1d) (w 0x12fc3d446b586f2 0x1a3a370c4250846 0x62c132850b0c0a 0x10940c9861b0846))) (q (q (w 0x64e3e186e10cae 0x4e40b788770d3d 0x108c37086570326 0xb241da87c3084a) (w 0xa9432b41938d6a 0x1b9434784bb0593 0x1b52302c1dd0596 0x13c4166461b89e2)) (q (w 0x15ce09285728d3f 0x1ad60cf81a307c1 0x5f236ac1dd0ec1 0x95410580ff0ae6) (w 0x9541058251017e 0x191c30286d50cae 0x32c2ed40ff8c36 0x5f610582510166))))) (q (q (q (q (w 0x5f42b9c7610cad 0x191c07f804d02e6 0x3fe0ee86050c36 0x5ce13782790ad1) (w 0x5f610182050c29 0x191a302c2810c31 0x94a30dc20b09e2 0x186c36ac29b0166)) (q (w 0x17416682cb0196 0x1b9434784bb03ba 0x15cc2ed80ff0c6a 0x12e428d40ff83ba) (w 0x146e211842710d6 0x934105869f0c8d 0x225414d81dd0976 0x62c0c881fd02ea))) (q (q (w 0xb2407f851b092a 0x1b9434740ff912a 0x82c32b40ff81fe 0x191c16582a5096a) (w 0x109c25c82cd09e2 0x5a20bac1dd084a 0x3fc212842102de 0xe5c27d86fc82d3)) (q (w 0x125c1e883cf0a4e 0x7ec2e0836f06c6 0x19ec3b584530d16 0x108c213816f02d2) (w 0x7742108315061e 0x1a0c33880ff0272 0x5a60ba868f0326 0x7740b488650c69)))) (q (q (q (w 0x16a207fc0ff0272 0x12c17941698ad2 0x5be22b86188097 0x201a0bac21f0599) (w 0x13920c5c42b0222 0xe643084191898a 0x10bc21686188327 0xb2602c862483fb)) (q (w 0xf2a187c09b0cc1 0xc5642285850732 0x14cc06482090111 0x22618182d90c4a) (w 0x120a1b7c0b7018d 0xc021e5c09b050a 0x129a216c05d05ca 0x26c10280c9011a))) (q (q (w 0x23618182d90a66 0x3261f180d707bd 0x153c044805905ee 0x131417482e7062a) (w 0x1cba044c3d50922 0x80c11040d78136 0xeec22e84fc862b 0xb1c14d87d0885f)) (q (w 0x115e211842704fa 0xf6c032c4dd00c9 0xed422b86470d66 0x176c26e8527079e) (w 0x120e012816088bb 0x334181849585d2 0x18d402e870f0196 0xed41d0845708ba)))))) (q (q (q (q (q (w 0x126c1a983cf07a2 0x1a2c07f84210846 0x11762ed84dd0a4e 0xed42b6884b03d9) (w 0x1da41cc84570a72 0xf540bf849110c6 0x1a2c0ae841b0cf6 0x9f416682c70372)) (q (w 0x124614f876c88af 0x146e29d857905b5 0x32c06680850921 0x18d402e81e50e36) (w 0xb3416381b908ae 0x19222bc5db04fa 0x196323868b0836 0x1c3c18183a10929))) (q (q (w 0x195a248c05d07a2 0x150c40580a30f6a 0x191c1cc83a10b0a 0x131c2cf80ee892b) (w 0xb2c0ef86190ad2 0x1fe41da85230536 0x12e424a83cd0a1e 0xd6c1aa8423084e)) (q (w 0x32c06680850922 0x18d420e805d07b6 0xff422e845700ca 0x19626e85270bb6) (w 0x102c32b81390e79 0x109421184190cd2 0xd4c216441d896e 0x1084211849b10ee)))) (q (q (q (w 0x1db2212c0ff084a 0x6dc11081e50406 0x1c6c3a88111059a 0x334065808504fa) (w 0x14323442d80ba 0x109420a867b085a 0x194341841d0c6a 0x176c26e868b0a4e)) (q (w 0x32c3ee808c80cb 0x14c42b681ed00b6 0xc1416687d30ac6 0x9f4272843507aa) (w 0x5fc35d408d898a 0x4340f28166883b 0x1960328670821b 0xe641ce83410b09))) (q (q (w 0x14cc33883d1079e 0x3340208085004a 0x1c3c02e83030196 0x1084211849d06a6) (w 0x22417e442581fe 0x202c3f0865705aa 0x17d41cb808d0c8e 0x2132044c3d10742)) (q (w 0xed4044868f0972 0x1a0c33d8671079e 0x109431a84190836 0x19424c849d06a6) (w 0x1a2c07f84210846 0xc8c1e840658bb6 0x13d2044c35b0606 0xefc1e683970d6e))))) (q (q (q (q (w 0x14943478421084e 0x1a2c032868d0ce2 0xf441cb8818811b 0x23424e83530ce2) (w 0x1a2c07f84210846 0xf42032c0650d1a 0x2361ad82d70376 0x16402884db0ad9)) (q (w 0x6fc0b240ff83da 0x10960f382c48377 0x1b74338442d8502 0x674242443580ca) (w 0xc9c24244578912 0x12460f1861888bb 0x13d424ac3970e0d 0x109c15282c704da))) (q (q (w 0x127632b80650842 0x15ce338868d1016 0x17d429483b109dd 0x88c14d809f0a46) (w 0x108c21384f1058e 0x19424085db0842 0x13040ff8435076a 0x15cc323849d0ff6)) (q (w 0x155a210c68d0ce2 0xd0417e449d8a62 0x13c616a84ef8676 0x10d224ec49d0291) (w 0x14622b9c671077e 0x15cc34784b90a56 0xed42408423084e 0x19421084dd086a)))) (q (q (q (w 0xaac150856680cb 0x108e25084028843 0x100a213c33d0c31 0x122a21ac1bf038e) (w 0xe3425345738346 0x176e1c486208b83 0x58c0b381b70295 0x17d626484e48297)) (q (w 0x18460b1811d02c9 0x44430dc27b044d 0x9e408a82268c6b 0x191e13985f4822b) (w 0x1e2232bc86f0ac5 0x56c207466980ca 0x19ee00e87b08ce3 0x1a0e00e802302cd))) (q (q (w 0x4ea345c5570295 0x4ee08882010216 0x140626682590a01 0x105423383d710ed) (w 0x1a3e25d82528d1b 0xc5234fc3270875 0xaa42b1431584ea 0x128c27146b3853e)) (q (w 0x1b8629286728d6f 0x1b9608281030499 0x12dc1eb84670f65 0x1cfe20a83f28dfb) (w 0x193432286fd0c91 0x36c16347698c86 0x1cfe1eb873e81b7 0x190c32286a70c92))))))) (q (q (q (q (q (q (w 0x65603281948edb 0x1cd2147c065051d 0x194365473580ca 0x1bc603286f08d97) (w 0x32127c065049d 0x194009400d80ca 0x5e03280168027 0x21720b6c06502d9)) (q (w 0x1940e9478980ca 0x1e66032888683a7 0x20c2114c0650451 0x19420647b180ca) (w 0x1dc60328770881b 0x16ba032c0650e51 0xa8c2b34729801a 0x5c00985a48f67))) (q (q (w 0x106443d47b5801a 0x5c00987288f87 0x48c22083f48e53 0x3400b85828ff7) (w 0x203e13e84e89017 0x159a40cc4a30441 0x179a411c26f04f2 0x206427348318506)) (q (w 0x4140808232909b 0x13dc1d5872490bb 0x11b414784450766 0x183c33985ef0d96) (w 0x148a370c2bd0dc2 0x9cc163486583aa 0x1516365854490d7 0x6243ec1270edd)))) (q (q (q (w 0x220600680170026 0x106423381f70931 0x202e009880a8933 0xb2a3c5c20b0f15) (w 0x522443c2a303c6 0x15740a4488f837e 0x116e22d84fe8293 0x1612162c7d30589)) (q (w 0xc7c17e48918ab2 0x225615e87989127 0xfd2235c46b0815 0x65244bc43d0836) (w 0x114420548998892 0xf6417f489b89fe 0x2942f543d988a2 0x17f435840a58b2a))) (q (q (w 0x227e01d86b0913b 0x1aca162c2ab0589 0x9e408d48a18a66 0x652451c223044a) (w 0x1eca452c1f503de 0x7c11347b3853a 0x22a61b18300914f 0x4c209dc10f0275)) (q (w 0x11d420541ab8356 0x111622284989157 0x12dc0ca80651155 0xa5c237822880cb) (w 0xeac27a4229851e 0x1054249449989a2 0x226626988988927 0x13da455c2030c31))))) (q (q (q (q (w 0x226614784f31132 0x208a244c4fb0911 0x11d412548ad83c6 0xaa443786b288eb) (w 0x11540b7486f854a 0x14e029816482df 0x205a3c5c2550f15 0x12ec3b84817897e)) (q (w 0x22be25e83848ee3 0x8a23b6c4dd0ed9 0x50c2d942298a4a 0x83c00386648287) (w 0x12c427a837707e2 0x2b411b83b10462 0x4cc208420f852a 0x8de09388968267))) (q (q (w 0x94a208c05b0199 0x11922d9c4a90962 0x43c112416982d2 0x225e12485e2821f) (w 0x22c60f381e30ad1 0x149407d84450d95 0x3ec08380e481f7 0x189c233877e81f7)) (q (w 0x18ea222c103020e 0x45c07b477f8eb2 0xb1a08ac115044e 0x134430b48b38842) (w 0xe9c1d6880a8c2f 0x133c30586a2916b 0x22de137861c8c17 0xb2a45cc1590329)))) (q (q (q (w 0x652456c2c7115a 0xeb444041cb8396 0xb1a440c3b1074e 0x88c0ff80c70daa) (w 0x22ee0f384208dab 0x1d3236ac27b0da9 0x159a45ec3d70252 0xb3245fc27104fe)) (q (w 0xf8a45dc2c71176 0x1b742ee48c18042 0x231605385ae9187 0x9e411381990599) (w 0x12bc261889a918f 0x5d40b3489b8952 0xb3a464c05d02eb 0xb7418c8013002e))) (q (q (w 0x7a4464431985c2 0x1a2e26d868a9193 0xb3416382a10c39 0x233606880169197) (w 0xeca467c20109bd 0xeb439443b38452 0x1eb440a48d1874e 0xdda40ac60d079e)) (q (w 0x62415f47418e82 0x137c2ea42bf830e 0xeb439248d38402 0x158430e48d5874e) (w 0x1cce45f873291af 0xd6c46cc39f07a1 0x23760ef82ca91b7 0x20b2399c8290e65)))))) (q (q (q (q (q (w 0xf5443148298542 0x237615588dc905b 0x17da0f9c1f30329 0x180a46fc6490266) (w 0x4fc3a2422f845e 0xb1c0f387b28e8b 0xd7c46c48e1859a 0x157e2af83a491b3)) (q (w 0x1c6a3d2c0570f49 0x9b43db48e380ae 0xb323dbc1e90eae 0x15d2472c27f03ca) (w 0x221c45f48e78a5a 0xb6a470c56111c2 0x23a618082fd0042 0x157a470c8d911c1))) (q (q (w 0x14ea475c485064e 0xf42476c0a10136 0x151437848eb91d6 0x12ec10582550526) (w 0x1c6c08b88c08a8b 0x1b5604f86d4822f 0x1784326809f0c35 0x229e45380cc8c37)) (q (w 0x16aa460c367117d 0x16441a48ef815e 0x23c601282fe906b 0x9a2479c1dd03b5) (w 0x20fa3a3c3670e8e 0x23243ac483f825e 0x23d645f82c69193 0x1e1a47bc25502f1)))) (q (q (q (w 0x11a43c84787815e 0x23e607580c68f23 0x14ca47dc2ad0a05 0xc9421b48fd8142) (w 0x32c4288300864b 0x2d405c853a91ff 0x41c25a4901860e 0x6dc0b34903820a)) (q (w 0x2416088805d0ea2 0x13fa483c34903b5 0x40c45c49098846 0x140a45cc3d70826) (w 0x21da485c3bb08b2 0xb3a43bc47305da 0x31a486c0c1017e 0x2162487c0cb003a))) (q (q (w 0x133c294485983ca 0x101227bc4f709ea 0x1f74065803b007a 0x81c01d86ba807b) (w 0x8fc121890f0196 0x6201dc7ab01ce 0x39e1cb83a10fc2 0x10ea3eec527093d)) (q (w 0x1e8a21dc5690b3e 0x5bc242435f86be 0x40c083840e82df 0xf141e187288f47) (w 0x244e22985a49223 0x1df608381030ef9 0x124a48ac4cf1205 0xc8c4494917887a))))) (q (q (q (q (w 0x41c08083f49127 0x21864338860820f 0x24520bec02502f9 0x14943bc48678972) (w 0xba42034779899e 0xbcc1c24145828a 0x180c4298234922b 0x180437686189233)) (q (w 0xc9c20b847b066e 0x12142ff81e703c6 0x1b741c487ef0dde 0xf6c228818d0e0e) (w 0x1f42300c61f06c2 0x189c28f852b099e 0xa6c1da845109f6 0x246e433862689f7))) (q (q (w 0x41a48ec8430841 0x10ac28f86130c02 0x189c48d86230a56 0x79c2148327123a) (w 0xa6c27d86ef090a 0x1b741da83610902 0x1f1430c44fb8e0e 0x21ac1ce84e10c03)) (q (w 0x78c0f38389058e 0xb2406646138596 0x25c05282c9818e 0x22fc30182350ede) (w 0x4142b085851046 0x172c08080110016 0xeec48d40a584da 0x1df448986268edf)))) (q (q (q (w 0x23ac172886708a2 0x1dbc052839f1126 0x78c2ff86130c46 0x1c1c1c482cb03d2) (w 0x2c00a82c70dba 0x29627d83610022 0xe1227dc2af0fd1 0xe6442b46138186)) (q (w 0x9f414189188edf 0x404008810504da 0x296052860e8efb 0x31c36e80b30f39) (w 0xb441678377012e 0x1c9425c8495014a 0x29418b830b0622 0x82c2f144958b56))) (q (q (w 0x79c05d803a8f3b 0x162c15382cb0f8b 0x11443d447e9892a 0xb4c36785030b4a) (w 0x7a42c180a505a2 0xefc39245038596 0x2941858311062e 0x140a367c4950b16)) (q (w 0x12542c586cf055a 0x220c3f485950982 0x29418b83110616 0x140e10585c8892b) (w 0x104c2048153083d 0x12d41c98016883f 0x3322e4c3d705da 0x2212241c0cb0906)))))))) (q (q (q (q (q (q (q (w 0x26c26d46cf84d6 0x1ea61c7861889b7 0xf423f4c6dd0d25 0x1e4242bc35b073a) (w 0x9f4426479185da 0x1d542fd83b10d2a 0x1743aa4883872e 0x244e13e86f68eab)) (q (w 0x209248cc7070d25 0x1d7c0a9819504ce 0x12f405f88170426 0x25c093877e902f) (w 0x246e13e864c8eff 0x6d444c86c10f61 0x16409185330ac6 0x231c3ac80cd0c76))) (q (q (w 0x189c2c580b1006e 0x246c34a8203040a 0x89c112803306e6 0x178408480970c9a) (w 0x29c13d85fa8163 0x1dfc32682270162 0x2c604b81090bc2 0x20e21b9c527092d)) (q (w 0x20c397449780ba 0x1641aa835b070e 0xbf4206858b00a2 0xb9417682f105fe) (w 0xd416a84bd070a 0x1a4c0fd87dc8a4f 0x1741a983610c76 0x171417282ff05fa)))) (q (q (q (w 0xf2a360c6770226 0x8040e286f7018a 0x16431d81270c9a 0xf2e344810900ba) (w 0x16642c284370edd 0x26c05082850a66 0x18ea3b7c1c50dee 0x1dbc32681271072)) (q (w 0xbfc1aa835b05d2 0x19741e5879b0606 0x1a5436083850982 0xfc416a83db0212) (w 0x19dc16e85270d12 0x1bdc32643cb8bc2 0x8ec0b1863b024e 0x197413682c70196))) (q (q (w 0xe1425484c109ea 0xb5408482ff05ca 0xf2c2f0837107e2 0x7bc48383848d83) (w 0x1ec4254831900e6 0x181c14d81390932 0x9b435082410bf6 0x71437b80c5013e)) (q (w 0x2242254c6270402 0x10340da8147070e 0x11441a4847f080e 0xd6c34981fb0936) (w 0xbf41a9835506c2 0x1974260838505ca 0x12a431d868905aa 0x18ec09381230c9a))))) (q (q (q (q (w 0xf2c360805d00a2 0x17141b883f10212 0xb7429382d50226 0x19321e5c5e10cee) (w 0x12d40ff822b0442 0x7741a9849f09d6 0x9b416687e9079e 0x6940f9422b8212)) (q (w 0xd341a387e90936 0x13d426984d10632 0xfac33b86270456 0xdec1da837107e2) (w 0x7ec3e0863a83e7 0xd4c3ee422b83ba 0x19dc084822b079e 0xfc43f483b50b8a))) (q (q (w 0x19dc1da82d50226 0x44c2e283cb03e6 0x7ce16a86770bc2 0x6dc0cd80890c31) (w 0x8ae02e81630f82 0xd1e29980510f7d 0xcdc1e8835b0b0a 0x1934112809b0142)) (q (w 0xcdc115863b024e 0xa0c2fd83a90f7a 0x1adc27484c70992 0x10a421e869509c6) (w 0x2c41bb83970212 0x8ae2f0867703e6 0xdee028803f0195 0x21fc0e2809b11f9)))) (q (q (q (w 0x16a42d1855d06f6 0x101420081c308c6 0xed4404838505ca 0x574093864d079a) (w 0xf2e24083970212 0xe1424d81d708fd 0xf341e883b506a6 0x4fc0ee865d104a)) (q (w 0x4240b187c10272 0x18ec02e84b3072e 0xf4c39f86890796 0xddc11583f30956) (w 0x1784058867703e6 0xed442784008457 0x1a241b983cd08a2 0xfcc39f84ab07a6))) (q (q (w 0x8ac1d683330656 0x7cc0588377072e 0xddc1cb89190cee 0x7ce33b80b103e6) (w 0x125c31d841b1231 0x12f426086890cba 0xe5c33b85e10212 0x2c40f983ef06ee)) (q (w 0x94042851a8457 0x1d6423b82ff0196 0xe1431d82e500ba 0xd6c34983b50836) (w 0x4241e88707079a 0xe5c33b85e107b6 0x2c40f983ef06ee 0x17447f40b18456)))))) (q (q (q (q (q (w 0x18ec1b083b50657 0x105420b86930fd2 0xdcc058868886e7 0x19dc2f081f30456) (w 0x7ce2f086f90163 0x1972115c0bf0f95 0x4a4326822b119e 0x17840f9863b024e)) (q (w 0x142f040b18162 0xdce41b868883e7 0x2c431d81f30269 0xddc02e8882826b) (w 0xcc0f9864d0bc2 0x18ec0848135006a 0x137a09ac6770162 0x243432e83e3094a))) (q (q (w 0x162a0f9c2d50c4e 0x6fc17886b10106 0x1f341c2890f06f6 0x12f41e380bb0fea) (w 0xf8c25283d50d12 0xd416a815d0212 0xb0441243cb8bc2 0x624178858b0426)) (q (w 0xf1c09b8385030e 0x13041b981530f16 0xc340f983cb0cba 0x4242f082e30612) (w 0x4d401a82d50d02 0xdcc34041898162 0x1a541d8837683e7 0x1b5404b827d0bf6)))) (q (q (q (w 0x21e2112c2250442 0xf441e7887f0aba 0xdce43182fb05ee 0x161417a83b9079d) (w 0x2142ad8533080a 0xb641b980cd0196 0x201c431803d05ae 0x1a240f983d5071e)) (q (w 0x211c47f41f38d02 0xdda17ac2f705ea 0x2cc3c5864d1106 0xbde06680cb012e) (w 0x81413e85330b1d 0x193430d8225044e 0x130405980c50f16 0x57411c81f302a6))) (q (q (w 0x14416c82d70212 0xbec1e783d10712 0x4d40c486810bc2 0xe5c3a086770162) (w 0x7cc17b82fb07a2 0x19dc084815d0472 0x2c409a81890bc2 0x494115878a840b)) (q (w 0x129410283e285af 0x54c16b864d044a 0x42411c84c103e6 0x1a0433b85e102ba) (w 0x4d605881350312 0x193c25286b50075 0x197426f80bb0d2e 0x68c0ce82cc8313))))) (q (q (q (q (w 0x1a040c485e08347 0x1c22058c1350162 0xd9c399413580a2 0x7ce18e82da8313) (w 0x1d2102c09b04d1 0x132c3b341d983b2 0xb5e3588580844b 0x1dca17bc2e905fd)) (q (w 0x252075c79301d6 0x12f43c84095842a 0x1963968064842b 0x17438682f50f35) (w 0x173c25e862905eb 0x192218ec6490c82 0x24c1ca43739092 0xc6426a84b50ebe))) (q (q (w 0x19409183f706e2 0x1932049c41707ae 0x24a1b8c6490302 0x105c1eb84bd10ee) (w 0x1904301837306e2 0xf5c0aa88bd0b5e 0x1902049c31d082e 0x12f4032864d10aa)) (q (w 0x22f42d788170c7a 0x24c20a87fb02aa 0x1962e7860307ae 0x19041df83d90ee5) (w 0x1a9c1fb82d500ba 0x12f41ed881b0262 0x24c20a848107ae 0x55600480650c52)))) (q (q (q (w 0x118418ec7d50c31 0xefc07a808902ce 0x4241c3805d0c82 0xfcc24982d50632) (w 0xf5c0aa81970882 0x18a40498415042a 0x1cac17f415580ca 0x4e4172805d02c6)) (q (w 0xf6c32687690d1a 0x105424083d707fa 0xe5c019837682cf 0x10a422087810262) (w 0x1db439f83f70c96 0x12041eb83fd07b6 0x1eec2b14033882a 0x18f427d857b0332))) (q (q (w 0x1144175816502c6 0x102419c813902b6 0x17417f88270f06 0xb842d7803705e2) (w 0x12f41fe803305aa 0x59c0aa841507ae 0x173c04980650c52 0x1961a781d88067)) (q (w 0x24e02c80510a65 0x1bfc291415591fe 0x59e15b879282cb 0xdb20ecc3a90e51) (w 0xade2408313061a 0xd3e27a848d09e5 0x21b21b8c3bf11f5 0x12e43f143738612))))))) (q (q (q (q (q (q (w 0xf2e23683c5078f 0xbf210ac4150429 0xeec1aa84fd0686 0xeee29284428687) (w 0x16c01b84830225 0x1184366831c806f 0xab416582c70336 0x2fc128431d877e)) (q (w 0x18621ecc4c10426 0x2ac46243e38772 0x10640a9817a87d7 0x110e3808640881b) (w 0x110c1ad83550639 0x66c165431d8c82 0xa9c01d82170887 0x120e422881488ff))) (q (q (w 0x32a249c2e106ed 0x66c01d44978126 0x173c24fc2c70596 0xa942e780bb0953) (w 0x68c30c44c98c7a 0x1812268c811071e 0x1bb416582cd0552 0x137e1bc887a89a7)) (q (w 0x192426481530832 0x134c30e86290dba 0xed41e783550ac2 0x244437683990636) (w 0x13ae18e864d0c82 0xcd2279c17f0f51 0x13cc3218319087e 0x1ac26984eb0c8a)))) (q (q (q (w 0x212c1a983550b72 0x1b7432486ed079e 0xed41d083990bd2 0x190418d83c3078a) (w 0xe5c18e864d1222 0x1b741dd8648866b 0x244432083350c96 0xcd618e864d076a)) (q (w 0x14743cc81d70dd5 0x23842af44eb899e 0x121436583450c7a 0x9b427a84290896) (w 0xe5c301829b058e 0xe241b084cf0636 0x23e21a2c64b0dba 0xb1c1de83890c42))) (q (q (w 0x121421484f704da 0x1441a2852308a2 0xd8436e88ff00b2 0xc6c19a83970972) (w 0x19341dd8649099e 0x19042e7864b063a 0xddc04b88f8868b 0x138432182c70632)) (q (w 0x147c22884850856 0xd8436e830d0612 0xc743268649066a 0xc261a285cf072e) (w 0x10b427081e30c01 0xa6c16382cb10d6 0xe641b086dd0612 0x137418d86410a56))))) (q (q (q (q (w 0x1f2184c3450c92 0xe141b5806b008e 0x2cc02685b903f6 0x31c06684110c52) (w 0x12e404b83eb0eb2 0xe842f4831d0c9a 0xcd41a285cf0c82 0x1f40fd862886d7)) (q (w 0xb9402280470e32 0x12a615284a8885b 0x146e05980c10c7a 0x12e42168527870a) (w 0x44c2dc831d0c9a 0xbfa216c3350b9e 0x156e04980cb10a2 0x161421685af0106))) (q (q (w 0xb7c198832901ea 0xe641b5837705aa 0x193425c83090c82 0xcd418d85cf063a) (w 0x1462184c345072e 0x190429583610cbe 0x1374324842b0c92 0x1bb427984d28653)) (q (w 0xbc432283d510c6 0x12e42938399073a 0xcc619a831d0c9a 0xd2c03a806510c9) (w 0x18a41a981fb00fa 0xd16172871905fa 0x1bb420684d10c89 0x1d3c31481fb0186)))) (q (q (q (w 0xd141c2836b8166 0x3d4004802d0b72 0xb8c01a80310226 0x193425c837705aa) (w 0xcd42e78309063a 0xe641ce83db072e 0xd16320833107d6 0x44c2dc833706d5)) (q (w 0x2294314436b8b9e 0xb941a5871900fa 0x16e41b4836b070a 0xc40898009005a) (w 0x1ca416a82e3006a 0xd1426a84d706ee 0xc2418e864d0972 0x180c1cb83350b9e))) (q (q (w 0xfac1cc839d07b6 0x13aa004c6410662 0x156c2c243318a4a 0x16bc16a808301ea) (w 0x12e41f5849306ee 0xcd42e7831d0c9a 0x1b1417e4345872e 0x1f403c835301be)) (q (w 0x37e35f877080f3 0x1a603481f900f1 0x37c31e80bb0951 0x13541ca80d300d2) (w 0xbbc02280470e52 0x16e428d838505ca 0x243218345006e 0xc24320839d0732)))))) (q (q (q (w 0xcc432585cf01b2 0x193425c8397066a 0x1d2004c603063a 0xc4291807d03aa) (w 0xca4475837708a2 0xfac24a84930c86 0xadc1c3831301b2 0x13436e83bd01a2)) (q (w 0x16e402e8629114a 0x19041b088ff00b6 0x12e430180090c92 0x34c2e7831d0c9a) (w 0xde1cb8335072a 0x11c03e80e100fd 0x229401b851b070a 0x16c02e85b90c52))) (q (q (w 0x19041b088ff009a 0x12e41ca82b701a6 0x19242e7831d0c9a 0x180c1cb83350012) (w 0x12e428d8776806f 0x11619a831d0c9a 0x30c29183d3112d 0x23ac2af8451011a)) (q (w 0x124c32183290c96 0x31c2b88083092a 0xe2419b80d90166 0x23fc02880590dba) (w 0x12e4004864906c2 0x1141f5831d0c9a 0xc2401b87290c82 0x1162e78397066a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227352682521),(4,1085466476779642932),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,92370050818182),(23,125355601207437),(25,127008962412596),(27,9224358424139753300020),(29,279253416419729430),(30,463926293533237255),(34,9224182771109499478068),(37,126457663250599),(41,26391030841351),(50,16040190086),(56,1677901831),(68,6510190600),(70,55531914666061),(72,9224371956933029175443),(73,218254735982601),(74,842257802781163667),(82,1335409),(88,17047003262),(100,88255311515560969450618884),(107,222852783928994738480156295172),(109,51131451678741),(111,631424986791600399434116333730),(114,9408924972110828724393),(115,485327204680259454180025704541),(117,69827377872919),(119,901258132033129809413424119852),(120,51680335224854),(122,6510207044),(123,18135842856281024290144260),(124,1639378441399312433),(125,9408979020804250853545),(126,824258248953725061),(127,2271751207637107473953484406128649),(131,129757943210147),(134,55528357437448),(135,238718270792957957),(137,53330877554705),(138,3726512548007116963846),(139,454917441991155717),(140,68727664902197),(141,10773348923201055662084),(142,10773348927599706152964),(152,810742502202318980),(153,140754468380829),(154,3691192327),(155,1026919682631049348),(157,314454301432251563378183651334),(161,56628540219439),(162,60480052191239),(163,10846928735012546469894),(164,15089896044747857125382),(165,88859811120683203371794438),(170,14647822802084876722194),(176,1918587497101152796676),(178,631424986976067842364865790022),(179,69827377872951),(180,38085258954455229361668140),(182,77078356138423475190014114),(183,279807093676060184251115978796),(184,2990405),(185,224854221955118),(186,238717171281338376),(190,255036504018761268568699232277),(191,68726255132717),(192,8523751521),(193,77077913394053208803508400),(194,69827176439887),(196,2029326511637369364486),(197,4612194981816908029993),(200,69827377856572),(201,2576175538225075449395465706487852),(202,102266259734690),(209,892973),(210,8892402627796626940069),(213,851279296895164548),(214,1144052860663316666),(217,626470504595802700874704461969),(221,283753167957860360),(224,30239925592079),(226,30240126828564),(229,860289795288826018),(232,9076626847213997645974),(233,633902377326298265033976938658),(236,8154388734265127051316),(245,1139548152262303761),(249,1459221260285812740),(254,34156176249234388490338350),(258,14942101404230292127748),(263,139100570427549),(266,132506655170767),(267,8523317303),(274,572019281996005467),(276,77078356138405333248000157),(277,1144014920800567422),(279,103366442377268),(283,9335137994716478873769),(293,8781695141208258961583),(295,77075810226508334890238102),(302,9408974522152426127550),(306,1071984270166769830),(308,222652312633348),(309,135255098351771),(315,9445872508950931800237),(324,37478951172067865758367772),(327,1139514621251829917),(332,62129319985231),(351,12819284141),(354,69827176136751),(356,218256749305876),(359,887298196832829572),(360,896305396087570564),(361,124804368744580),(363,2068956826090948387987620001529860),(369,125358017388676),(377,126457663250566),(378,1107947637250007065),(379,56629412298759),(386,8523849787),(387,224306412503116),(388,112712022204468),(389,923326993851793540),(391,17114986961677228093904426061900455940),(392,932334193106534532),(394,68723436593188),(395,986377388634980484),(396,125908712800453),(398,12080635956),(402,13429734148748914237484),(405,1108007559492870169),(406,72543150028157623897014408),(408,77078356160951921304895650),(410,122607626854452),(415,108312969494662),(417,572024229395554372),(419,218254735982596),(423,9335178533711067709628),(431,508967237811183693),(435,1823973793681547270),(439,30238247649299),(440,8523726945),(441,17047478477),(445,2617450503),(455,6913040431),(465,3542193746400837730332),(473,633902378470253114877692625053),(477,140204713058509),(483,1148557009375576286),(485,140204713058511),(492,101167352037523),(497,29319956358351318570876972),(498,77380661434359820882264239),(499,8892375604550803300525),(501,810734254589788212),(520,1677885457),(526,309515537338333352333466976260),(527,609139043659274608960014434487),(528,222109872152620),(529,67627347927078),(530,62126568210477),(531,33551012273072582468943916),(535,572024229798355023),(536,563017031214342189),(538,56631426015279),(541,37480722248663321169739820),(545,4161249325),(546,1085495069048594558),(547,8892393620595224207441),(550,1080994217999245484),(551,1135039063399170237),(555,62129789599789),(557,572024230469156911),(558,508967237274173517),(560,8523595835),(565,74357830281905344559308966),(570,9408884439714383716527),(571,463893304023654407),(573,1080995317645164718),(574,1144046262788145326),(575,69822679556118),(577,1783495277937262621),(580,4685981953712290521136),(584,34155475169369098174210092),(585,125908846542981),(586,80273342496881),(587,218254736015378),(588,1139540462795194525),(590,30829748429675369062522886),(591,34088551653398),(598,1071984270166614182),(612,12215287860),(617,562999436679675952),(620,1108009767845454002),(621,14499379546461262888964),(623,9408924972660920410278),(629,77380661434359819607441570),(631,6375989316),(632,13221224527),(635,1139542662959562940),(637,69826370822199),(640,69825297096763),(641,1148555359101051061),(642,1157565308007628978),(644,815243901531111464),(645,631419243840446821342454792354),(647,8389361709),(655,1153061708313116862),(656,213858904293420),(662,213856219611140),(663,1148555905367113890),(664,216057927548972),(665,218254266122244),(666,97314363261036),(667,213861052039244),(668,216060075294796),(669,224851335888900),(670,815236205016940691),(671,3350793),(672,3350799),(673,3252501),(674,77078355904214853955690658),(675,3318037),(676,62126970576913),(678,3219749),(679,3252517),(681,3350821),(682,68727060832333),(684,3252519),(687,4575211414528572620828),(688,222657145061452),(689,217707194990636),(690,1139548160517701693),(691,222105241501740),(692,224854020571180),(695,9445881521099398504670),(696,1918587496001439842308),(697,508950742452011053),(699,3318085),(701,3252551),(703,30239321432071),(704,33539064520742),(705,756685010740740136),(706,217709342736460),(707,1026900988382969956),(708,1134987379439861884),(709,1143994578694602878),(710,1787942797505085444),(713,1080944183911415920),(714,819735405523927094),(717,3285357),(722,1035908187637710950),(725,80273342496792),(726,80273342496864),(729,1130507972356915350),(730,657604719426961424),(734,563005483322351657),(736,441403896880578610),(740,609136323244017469581520232595),(745,29319771904421380357472300),(749,2515254027570674695224633979879428),(753,1148557008368492722),(754,463926291520200745),(758,8560329705973257527462),(762,68726724984891),(766,62127776063527),(771,1139548160517439645),(772,8560329705973257527465),(773,1153061709319733421),(774,6510329933),(776,88255274414892394825711620),(777,9076797992246241804422),(778,31131979875570177766735876),(779,77380587588826833874542796),(780,3320765255823988736044),(782,222105241526313),(784,2515249074903823188992562502352900),(786,1787959290313760772),(790,1040444),(794,454892702174257172),(799,77380661434359819607163062),(803,8389492795),(811,30829748465705265861550086),(816,2089231806845254059076751080964100),(817,98966516506685),(818,130307430326404),(819,8389058589),(820,626473526762809314453939830934),(821,34088551882777),(824,74357498236005667501957255),(828,6510329935),(829,22542538678277),(833,26391030702085),(837,252556090025577527100190015492),(838,1148550411634647238),(839,9408695262138332397718),(843,491575),(844,9076653869361651949718),(845,69827377766462),(846,572024230469492798),(847,13429788191944442880044),(848,34088551882774),(849,1153061709319864540),(850,69827377725500),(852,60480052568134),(853,33854018585810625662386222),(854,1148557009375428796),(855,9335137996365948010692),(857,26575626284),(860,37480131907819716311875612),(861,2140029502323630850052),(862,8892402629997260054577),(865,896315842521899142),(867,1564720),(868,17531416839961858464342022),(869,1148522920622260386),(870,69825498669118),(871,9076816000597370257555),(872,828762948696850582),(873,32989040254996),(874,9076622334259930308633),(875,8523276336),(876,69822679760934),(877,454896551270432809),(878,7584096350),(879,68723033915428),(880,631425893412038520868677877788),(881,1040432),(882,1107989974287311011),(883,8523751465),(884,34088551882790),(886,1024059),(887,62129789739056),(888,1139514621721690274),(889,13154549853),(890,62128917102660),(891,32989040255012),(893,828762948898160788),(894,1148550411634647206),(897,1126026915603767479),(898,69822679785510),(899,7584096348),(901,8389042224),(902,508960088904769561),(903,43985163067417),(904,30240126844950),(905,68727664943149),(906,68727060471849),(907,10133643272),(908,38487470710809),(909,29138735923205),(910,8892402627794478932049),(911,10133643284),(912,563017029805252677),(913,69822679785497),(914,119860593524832),(915,846777897297813668),(916,981897982156111924),(919,3320765255821304053764),(920,72846340682231216505757705),(921,222105040134173),(922,851279847053607069),(923,9194119188),(924,828761849185280148),(925,92368640614409),(926,3691298841),(927,1085497268072390852),(929,9335137996365948010660),(930,495452587550908438),(931,1823973793681522694),(932,1080956276055982120),(933,1080963972637376566),(934,1044961022799282309),(935,2751668246),(936,454892702174330888),(937,29138736037907),(938,29139809837081),(939,7583793193),(940,2751668244),(941,1564732),(942,454892702174330905),(944,450608),(945,3691421734),(946,26391030841369),(949,60480052568102),(952,77078245444448234050519202),(953,69827377872990),(954,9076870067985174544455),(956,1148557009375502524),(957,572025879736934494),(958,10939768893),(960,69827377856604),(961,1085494519158849702),(962,76775866172376166591283348),(963,1031425481885761669),(964,6789217068525882196125),(965,1040432131384615062),(966,56631627399206),(967,9445881518900173586611),(970,633902378211998707192077582498),(971,846777897163571333),(973,62128917086216),(974,1148557008368492725),(975,1153061709319749822),(976,454892702644117512),(977,1108013067185733795),(978,22541934731269),(979,6510313563),(981,34088551653395),(982,69825498669085),(983,1677885459),(984,76473265944715673285705885),(985,222105577119788),(986,1035947774888738918),(987,1139548152262303785),(988,463904850171043881),(989,69822679752751),(992,26391030824985),(993,9408924972108949561510),(994,508940846444716057),(995,13154099221),(996,9297974246605583335548),(999,68725651243067),(1000,1148555359906676926),(1001,69827176046639),(1002,69825296998447),(1003,846776247023599764),(1004,33853944789827131569438764),(1005,37480832969667857997201452),(1007,486444287844851717),(1008,120959433875613),(1010,69822679760918),(1011,9408947493956987895931),(1013,1148557009375445182),(1014,1135007721545826428),(1015,62129789599785),(1016,14831853648),(1017,463901001746030614),(1018,30239925518361),(1019,6510215247),(1020,8389361723),(1022,9076622340864584368191),(1023,794703),(1024,4161183773),(1025,56631425687559),(1026,56631627227183),(1027,59380540940324),(1029,981897982156013608),(1030,8523218991),(1031,68726725247029),(1032,59380540940356),(1033,22542538801177),(1036,67623992074276),(1038,1148557009375109293),(1039,515045322516465967765447049350),(1040,990873286579920921),(1041,222105442885678),(1042,855784546461073558),(1043,43985028849689),(1044,8523309085),(1045,9408947493957323702462),(1046,56631627620431),(1047,91820294217736),(1048,756690507694317608),(1049,3691192340),(1050,55530035027973),(1051,56631627382820),(1053,56628540227631),(1054,8523620444),(1055,1062975421308903557),(1056,68725987065885),(1057,1824027674583752780),(1058,1783495277937418316),(1060,14966202465),(1061,6510329873),(1062,563000534983155748),(1063,135254829613127),(1065,99515802632220),(1066,69825498374169),(1067,8389402701),(1068,8388976681),(1069,15436906723),(1070,101167217795220),(1071,1148557009375502556),(1072,56631426146372),(1073,56631426293839),(1075,17114833059),(1076,13503584177088541343783),(1079,459401799561175046),(1080,1031424932129874068),(1081,8389115957),(1082,8523251547150365376678),(1084,1837528577726980174),(1085,9408924972660920205478),(1086,1031427681043259561),(1088,139103053660188),(1090,99516138307731),(1091,7583752239),(1092,76473413523137769741950997),(1093,563017029805056045),(1094,131957436235919),(1095,10847144917140509089798),(1097,6241755206),(1098,633902378470293655521213210786),(1101,9261310487120478986302),(1102,279805279438555332391464910852),(1103,30829305680793252013350916),(1104,283750966988161028),(1105,88255274419400942389723140),(1107,270245116378251269),(1108,53331011706888),(1109,27203708975707367282163756),(1110,222108932620341),(1111,127008492798102),(1112,224857711657009),(1113,222109872128044),(1114,1139532215585407016),(1115,1819487788119498793),(1116,609138438938101360918879723692),(1117,222109872562236),(1119,222105442828317),(1120,2250709958520020836358),(1121,131947905663000),(1123,3557138452),(1124,62125964075033),(1125,222109872128041),(1126,75566055071188231870718099),(1127,3691421721),(1128,1139532215585505332),(1129,6442901557),(1130,139103053660256),(1131,3320765255823988760617),(1132,62128917159965),(1133,6510190621),(1134,8523210793),(1135,9445872508393927114780),(1136,4169401059305471795229),(1137,29139809804293),(1138,3020234781),(1139,178671847522308),(1140,1459221260218761286),(1142,1842001386330562566),(1143,815233455969320984),(1144,38484316323845),(1145,8781505959233355628593),(1146,222105509937181),(1147,70124449861227770748911780),(1148,52231030382612),(1151,1108007559492739080),(1152,3320765255821773955076),(1153,16779231395),(1154,454892702577008665),(1156,572017632728301606),(1157,572019281593229374),(1158,887309742778802308),(1159,1677901829),(1161,68723168157732),(1162,9076834034239010947206),(1163,1139543212379906212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2729457,get4 s2729457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2729457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14642af84dd0a55 0xe1417283491126 0x190436e8389008a 0x36418e864d0972) (w 0xcdc19a80090c92 0xde18480370e52 0x1c4c376849109a5 0x190419b839d0732)) (q (w 0x135426787290c96 0x2432480370986 0x26184831d0c9a 0x161431087af02a9) (w 0xef447f805100b2 0xcc432483610dba 0xe841cd839f0c96 0xc7432684b90c82))) (q (q (w 0x17a43018397066a 0x11f2004c5cf0012 0xf435d403783ae 0x136a022c3d5100a) (w 0x69c0e540478142 0x712034c17704c2 0x1e638d80a1003e 0x12b4132838304a5)) (q (w 0x1fe25f841902a6 0xf74192817103e5 0x2282068c0270342 0x794069c0b50172) (w 0x38616382cd0196 0x14820aac0b50b19 0x14f20b8c2a9053e 0x69e1058231048e)))) (q (q (q (w 0x56412581d704a5 0x2fc12941cb897e 0xf5c10584b504ce 0x2a40d341d5897e) (w 0x12d4135826303aa 0x69e10583d7097e 0xfd40d880a90469 0xf5c0ac8195025a)) (q (w 0x5660d380150416 0x14541fa8441006d 0x94425a8195045a 0x82c04781cb04a6) (w 0x17b41a481a7002a 0x12fc1eb81590816 0xfd40d88234811f 0x2fc0e54159825a))) (q (q (w 0x69c0478159032a 0x23e10583d7002a 0x5661fb874d059d 0x4bc0d3c4950b25) (w 0x4e440941b182b2 0x160c16887830b56 0x6c40848127025e 0x5661eb808f02b2)) (q (w 0x172c38c88f70b05 0x102c24782e505aa 0x187c08387a307ee 0x2c0808103014a) (w 0x12fc1eb808f02b2 0x12fc1788670811f 0x187a047c3d7011e 0xccc00640a5814a))))) (q (q (q (q (w 0x566249883f0722 0xb741bb83af01a9 0x1b3c2e481cb8726 0x56416880bf110a) (w 0xbc417686c3096a 0x29410583d7097e 0x13da0acc08f082a 0x35414b84490762)) (q (w 0xd341e288b9035a 0xe141c981cb002e 0x105405f88850d9e 0x82c25a8159011e) (w 0x113a06ac4bf07ae 0x20fc11a84ed0666 0xda097c493025e 0x104c412834d0a26))) (q (q (w 0x12fc060815b070a 0x4be057812e806f 0x4bc0d380a901a9 0xf5c25f84b5006e) (w 0x56404784150416 0x4b41498234806f 0x1ce41278784811f 0xc641f940d58416)) (q (w 0x4be05488ee825b 0x13a40dc83210c31 0x143c3fc82cd058e 0x56e3be82c682b3) (w 0x6b63c688690d51 0x219c311877d0eb5 0xf3c1cc85d28397 0x9020eac60d079a)))) (q (q (q (w 0x101a0ebc23f111e 0x12840b24147828e 0xf4c3ba41658986 0x8b622280a483f3) (w 0x352120c0ad07d5 0xc7c35c40d590ba 0x94625f841e8497 0x1d2070c05d01c1)) (q (w 0x1ee040807b039a 0x1e52040c2810075 0x1b2a0e6c4bb0d96 0x340d342538396) (w 0x19b42f2866e84c3 0x131c1c484e684cf 0x3c05f891484d7 0x96411f400f8982))) (q (q (w 0x130432a423f84b6 0xcf419d877284b7 0xa3e1478606856f 0xb760df81c7080d) (w 0x7ce18081f305fd 0x82c36842ef91ce 0x9a41b3836e8613 0x238218fc7a50e66)) (q (w 0x33402a81ed1216 0x148413483670ad6 0x1b5c36687bb117e 0x9c413f80bd016e) (w 0xc7c153821708fe 0x1f8202ac47f017a 0xee42c2427f8762 0x2241e8833b0b1a)))))) (q (q (q (q (q (w 0xb9438c802500ba 0xed43ac8085070a 0x12e40598009079a 0x190218fc31d0c9a) (w 0xb1a192c0090e0e 0x14bc29143298cc6 0xcd618e864c8667 0x192219ec5b30a45)) (q (w 0x1c7417e4325864a 0xebc0ec434587be 0xd1416a824106ee 0xa6c129832903ee) (w 0x148a0ecc3d30c86 0xbb432581d900fe 0x3ec25782e505e2 0x39423387c30832))) (q (q (w 0x54c19a84bf064a 0x14bc38140338066 0xc7c3a7407f832a 0x39631485cf0c82) (w 0x39207dc4cf0a55 0x108c27140338066 0xb2c21b81b7037a 0x143c30c82a9071e)) (q (w 0x3962b0859d0dda 0xa0c0ecc15907a1 0x241e6431f8742 0xcc41e588d0864b) (w 0xd541dc80e50c96 0x1c1c1e8864906b6 0x193425d86030012 0x190419283b5063a)))) (q (q (q (w 0x101a004c0330c8a 0xb2c019c1b7037a 0xa6c0b242dd85ba 0x1b404380ec82cb) (w 0x114409c833c80db 0x21e25d8401080a 0x202004c0090991 0x75a040c6970176)) (q (w 0x66c21340ed8412 0x1b34230860d079e 0xb2c31683710faa 0xc8c39041d7855a) (w 0xc7605487c88413 0x120a192c0b70cc1 0x10541f343298112 0xabc12f433587ae))) (q (q (w 0x1d3a103c4cd040e 0xca43ac809d0c4a 0x98c0ca425f80ba 0x18640f187d884c7) (w 0x19e033807c8653 0x58a159c2b3113d 0x2f409d81c5018a 0x1ba43f982af016e)) (q (w 0x1eec0e4413b827e 0xabe13a87ce8393 0xcf606080bf034d 0x1be0ab806f03b5) (w 0x64a085c10b02c5 0x28406b4157873a 0x237441188ca81af 0x128c08c419384d2))))) (q (q (q (q (w 0xd16140856883b7 0x76e13e81db0445 0x22143c2870ead 0xdec3454005800a) (w 0x26c050805d0ea2 0xd2e088805d019a 0x99623482ed04c9 0xd361e783890abd)) (q (w 0x9821b3c8310c71 0x22130c0170026 0x57c24e40ad815a 0x1b5c06682790f76) (w 0xa9c36c82c704de 0x9bc24e415f8402 0xe9c1d6826086d7 0x16dc39d88a886df))) (q (q (w 0xe0e1e1880a86e3 0xe461d3830d0c2d 0x161429d81550ea5 0x221c9c3bd060e) (w 0x189403843dd8f2e 0x1c6164809d0c42 0xb1c1658033117d 0x75e1df81d68067)) (q (w 0x55406380f100d9 0x1b602c80510126 0xe6440583bb0c71 0xe4c00440f1870e) (w 0x20d416a80510fc2 0xf2447482fd0602 0x552164c893072e 0xbfc06680cb004a)))) (q (q (q (w 0x15042ba82c900da 0xc1c29b858509a6 0x1b606c88930abe 0x1b41c480f10e91) (w 0x1dc3ff81d70c76 0x3c617682e506e2 0x231c154829f0ad1 0x322164c801013e)) (q (w 0x18c41e982d5106a 0x142401b850306ee 0x133c31582c90012 0x161431d855300e2) (w 0x18e43ff81d7060e 0x3c42f3839b0742 0xbc41728893072e 0xac017807c80e3))) (q (q (w 0x1d431587d7006e 0x6d404080090482 0xb0c136836704fa 0x134c0ac861903ba) (w 0xf1c31c87f90a1e 0x18ec17682f108ce 0xd6c1da883d0772 0xf3431b835306aa)) (q (w 0xdc4038870707a2 0xd6c072402b85ca 0x179c036870707a2 0x1dc0158633063e) (w 0xbe17287ff06e2 0xec438383310c6d 0xdc403b85ff00da 0x75c31d84b90ffe))))))) (q (q (q (q (q (q (w 0x79c31b407185ca 0xa7c16687eb0c32 0x158401988bf0536 0x18e403885e711b6) (w 0xb741da83b9005e 0xb943ff802b0c66 0xe0a015c1d70c76 0x17fc1e583310776)) (q (w 0xe6401740338972 0x18dc1cb80330c72 0x75c31d86dd079a 0xa94040402b8056) (w 0x231c4558222805f 0x1c616382cd0372 0xb2a03ac3990799 0x27c46340818912))) (q (q (w 0x4640cc881881e3 0x56613c81a3059a 0x826104835d0605 0x37416380e9018d) (w 0xa4400440dd8506 0x4ae095800881d3 0x2208fc11f0011 0x1a6400442338466)) (q (w 0x8c611880088483 0x2211ac2350011 0x2bc00440a98152 0x4960928008815f) (w 0x2212ac2550011 0x834004420b8416 0xa2e1458008841b 0x22146c28d0011)))) (q (q (q (w 0x8640984127824e 0x4de10c81368263 0x22148c2950011 0x1c9c00442938526) (w 0xb2639a8008852b 0x22181c7390011 0x74400443718de2 0x3f607e800883a3)) (q (w 0x220b6c16d0011 0x1f840044383903a 0xf1e3eb80088727 0x221e4c7890011) (w 0x21c400443df90a6 0xfae37d800887cf 0x22099c1330011 0x19a400444058d86))) (q (q (w 0x10363c58008880f 0x2220fc87d0011 0x8dc004420f841e 0x109e2a28008846f) (w 0x22073c0e70011 0x8640d5442b8a06 0x8663ce80088357 0x2201bc0370011)) (q (w 0x6c400440d581aa 0x23e04780088363 0x22097c12f0011 0xc24004442d8f0e) (w 0x9fe13f80088613 0x2218ec31d0011 0x1eec47a4009866a 0x43a19ac2a70dae))))) (q (q (q (q (w 0x3ec28f410f8142 0x12d207dc4b70a46 0x8d2222c4d7041a 0xe12145c20d0516) (w 0x9cc1a2444f8972 0x61c0d4881e84e7 0x6a62b282c6830f 0x12e426a83c30a31)) (q (w 0x11a601b8004868b 0x139c08c8327086d 0x61430c443784fa 0x70c0e386e8830b) (w 0x71e255882a8387 0x11f626785111129 0x21e223fc1d70c75 0x9f408c84e70ffe))) (q (q (w 0x120e0dc856903aa 0x26c31980450235 0x1b7c111825d0142 0x153c24184a30986) (w 0x13740ea8563076a 0xb340dc829b0c76 0x18bc0ac887304fa 0x612241c5cd0dda)) (q (w 0xe741cc819d060a 0x1a9408c82c5059a 0x120c0c2c4c504fa 0xefc23042c58c5e) (w 0xe4c16a81128907 0xac1c244898c5e 0x972247c4c10182 0xf1c42d80e90d96)))) (q (q (q (w 0x123c18b833f0926 0x13541e188cd0856 0x18bc2ff8313061a 0x123e1c980ad0b9a) (w 0x1cc23c824711e5 0xb241c282cd0d96 0x8cc015826d01d2 0xb7c01a880b078e)) (q (w 0x2b431785cd0bfe 0xd61c9820b0982 0x17fc01a890d0709 0x18bc01583930982) (w 0x1dac17540358b9a 0x32c0db81bd0172 0xbe40bf857b0ad2 0x134c2c283070c62))) (q (q (w 0xf3c18c839900da 0xed41e283cd0c1a 0x123c37687ff006a 0x18ac16284dd0726) (w 0x17340eb863b005e 0xcca01ac0770c5e 0xf241e382450256 0x30403985830592)) (q (w 0xac1c28351017e 0x18dc1e2836908da 0xebc1d487071016 0x2b42ff8035072e) (w 0xbc315820b0982 0x17340eb863b058a 0x1fc431740358c5e 0xd42db83630912)))))) (q (q (q (q (q (w 0xd631785cd058a 0xf4418f833b1081 0x1b61d084e7098e 0x18bc01a85e706ce) (w 0xf4c046403589ba 0x92424985e30c62 0xa6c01d862b067a 0x12140f384510a46)) (q (w 0x13bc2af83270916 0x31c04b837705aa 0xed41c483850166 0x1b741b087070056) (w 0x12e401984cf0c6e 0x17341d880d90c5e 0x18ba01dc0350c72 0xee01d863b03ae))) (q (q (w 0x1de42583b511fd 0xce01983cb1169 0x25c31084f106ed 0x2cc02c8051018e) (w 0xe6c1da844f11fe 0x1b740158397073e 0xcc31b83610e0e 0x179c01a86390972)) (q (w 0x18bc23f862f0076 0x684243402b8b9a 0xce13c81e70442 0xb7201ac0430d91) (w 0xd5c242403b85f2 0x91e3a383348257 0x108a124c443058d 0xe12162c7d3036e)))) (q (q (q (w 0x1a82164c4c1017e 0x392199c6e9007e 0x45219ac3b9077a 0xcee16382cd0372) (w 0xa9c09a87ab048d 0xd9e199849c848f 0x1a420c9c8e30325 0x1a4126439f8e16)) (q (w 0x7543ff83e280d3 0x14b21e4c39d03ab 0x64a05ec0b7017a 0x49c015419388ee) (w 0xf8e2588230824f 0x1c92211c02f0ba9 0x6e407b44438776 0xb3401c82c701e2))) (q (q (w 0x27c13d80cd018e 0xdc40a6806881e3 0x82c07e83dd0052 0x12d2014c12504aa) (w 0x8bc206840710b6 0xa5408f841f0416 0x8c404b871f04aa 0x1a610582550982)) (q (w 0xa4213862d0455 0xb02014c26d0982 0x3f60c686e50396 0x3f41b8802903a1) (w 0x9542608069051a 0x94c29283e48053 0x27407040698976 0x17ec136809d8eb2))))) (q (q (q (q (w 0xa4015862d0522 0x240c1b840fd84da 0xa4c07e84cf00d2 0x20bc41240698982) (w 0x32c04b80b3078e 0xac105805d0eb2 0x982014c02900d2 0x1aba034c3c3078a)) (q (w 0x179400240fd8836 0xedc2308520831b 0x72e21c87db0b2e 0x72c190832707a1) (w 0xf5424a838f10c6 0x169440888370342 0x219c2c5858705aa 0x8be16786230b5a))) (q (q (w 0x13fc36687d30d55 0xd0c18d82ad0596 0x12f448182e30986 0xb5424a822f07fa) (w 0x188c2d688670b16 0x1cc417f422f859e 0xb942da87190056 0xb4c0d3840f0226)) (q (w 0xb3c081833f05aa 0x16f4002428d8b5a 0x12f414684190056 0x8bc2c382d5034e) (w 0x9ac03a42c18b5a 0x7b42b6853900eb 0x12541c7877d059a 0x10cc41b81a1059e)))) (q (q (q (w 0x44c1ea88611022 0x16b42c385a505aa 0x8bc16085a5031a 0x172c2c385ad05aa) (w 0x12f4146418d859e 0x6860c681a7082a 0x28404982f70a75 0xc1c2c282350136)) (q (w 0x6441ce839904da 0x25c262842f0f02 0x9ae3be82ce845f 0x14ec04988030195) (w 0xe741cc83070b0a 0x139425084e910c2 0x10a404d80a104d6 0x16b42e581a10b4a))) (q (q (w 0x32a135c2cf05aa 0x5ec2ca804d0476 0x118c015840307ce 0xb3421a81dd0c3a) (w 0x21842b085a702b6 0x13941ce83990942 0x8d413684e90bea 0x10a41f6822f04d6)) (q (w 0x169404b8103020a 0x16b40c685cb0342 0x125416a833f059e 0x56c26087fc845f) (w 0x4143a780b304ae 0x8cc01582cf0206 0x4161678105067e 0xe64263888b01dd)))))))) (q (q (q (q (q (q (q (w 0x28429d859f060e 0xba41ad81050136 0xac38c882705ce 0x169411781070836) (w 0x69c04b85cb0342 0xf6c2d682d5092a 0x5ea077c2cf031a 0xac20d81fb0e6e)) (q (w 0x40c19f81a70eb2 0x63416781130b6a 0x3bc2e585ad05aa 0x75c2c540ef859e) (w 0xb3c077862310ce 0x68c0e540ef8b5a 0x162c0eb85ac8207 0x1652082c58910ce))) (q (q (w 0xe142c584c100aa 0x1ed202ac2d1089e 0x3242ca83d5081a 0xc1c2c285530c4a) (w 0xf3c1cd835505f6 0x236c02a83b5079a 0x31c06680b300b2 0x1d6401582370b0e)) (q (w 0xc2c18b831105a6 0x16b40d381050b56 0x1624077827f0032 0x5b4222863e8193) (w 0x24c422858b0a4a 0x15405983810196 0xf441ad83cd076a 0x2642d681a705a6)))) (q (q (q (w 0xe5c13f80190b56 0x1624064809706ee 0x162a00cc0ef020a 0x16943bc809b0326) (w 0x1cfc08481ab0eb2 0x3f421e83f90056 0x15607782d3034e 0x25c04f888106ed)) (q (w 0x210c17d83ce8133 0x23408188231022 0x3261ea838f10c6 0x57c20c86090b29) (w 0x1ab42c580c90f6a 0xcec136827b1102 0x334063802b0072 0x125402a85870eb2))) (q (q (w 0xc2c18b82d105a6 0x6404c85ad034e 0x162408283110b56 0xa5c0d9401981de) (w 0x15607780e68073 0xb12064c0a50361 0x67419440e7837a 0xf61ea803c81fb)) (q (w 0x12c4181826307c5 0x4160fa802a8207 0xaa083c1f70055 0x47c01541218242) (w 0x56e20d802a823f 0xaa0afc4170055 0x7ec015418d8832 0x6760f8802a8327))))) (q (q (q (q (w 0xaa0d0c1ef0055 0x184015406380c6 0x496092802a80c3 0xaa0d5c2550055) (w 0x53c015414d829a 0x54e0a9802a829f 0xaa091c1230055 0x5ac01541298252)) (q (w 0x5460a8802a82d7 0xaa0bcc1790055 0x5ec015417782ee 0x4c60ae81308057) (w 0x1c920aec15d04ad 0xddc1da8397079a 0x1d640598097070a 0xc2c16880ef0196))) (q (q (w 0x1742608311062e 0x5ee0d385ab02b6 0x16140d8c3990f4d 0x32c04487ff02aa) (w 0x1cf42d541b391c6 0x16940bd8595027e 0x5ee0d3815b082a 0xf320e5c12707ed)) (q (w 0x16941e8835b066a 0x125441e858b0d1a 0x6402a82d1034e 0x6bc09841ef8b5a) (w 0x7bc098c3f307ee 0x6be0bd80ef05a6 0x54c22881670b29 0x12f420784090b16)))) (q (q (q (w 0x69c16985a50d1a 0x59e0bd82d10032 0x131427e83bf0b59 0xa140ab41ef8032) (w 0x10a40c887810e4a 0xc5c18582b1025a 0x3bc0bd81cb0622 0x6bc0b3801905a6)) (q (w 0x1a6c2d6415783de 0xf320abc01902ae 0x20cc1da80970de6 0x1c942d580c3070a) (w 0xc5c18580ef0b2a 0x30e16884b90622 0x33406380b50125 0xe642c28377012e))) (q (q (w 0x1ffc1e6860d072e 0x59e2d5801901de 0x73424687e70231 0x4b4214844104a6) (w 0x12e40b380c3076a 0x640d381570b16 0x5ec0e58311062e 0x16b40d782d301de)) (q (w 0x4660ad83f68187 0x6e442683150791 0x4dc0cb82c7059a 0x30c084801904fa) (w 0x932080c1010b5a 0x89a096c4bb0f1e 0x76a09bc84d0f8e 0xfe4214880f0f8e)))))) (q (q (q (q (q (w 0x72a09bc1370212 0xb44204415782b6 0xb4c0d38467045a 0xfc20e41678b16) (w 0x1d7448287a1062a 0x16920bdc05d0222 0x87c20a81630c2a 0x4dc098828504ea)) (q (w 0x1d3c04d817b0b0e 0x3bc0d3805d0eb2 0x16ac00c88e305a6 0x69c0c68166826f) (w 0x26c1ce872e82cf 0x218c08b811503b2 0x59c2d283d5007a 0xb3416381b900ea))) (q (q (w 0x12e408081190b0e 0x9f409b81850b16 0x6416980ef034e 0x6aa077c5ad0b56) (w 0xf7c0618231000a 0x82c13682830efa 0x16ac2d6802f0b2a 0x130c27380ef0032)) (q (w 0x20f42ca858b0856 0x6402a82d3005e 0x662d685ab01de 0x1560a9818d0055) (w 0x229c07840c38326 0x126a078c09f04f6 0x6740ca410182b6 0x14941d94115820e)))) (q (q (q (w 0xb7c0558376822f 0x4ae22a812a8233 0x46a09bc1ff0469 0x80c18a82230046) (w 0x46e2a6853104ea 0x10920b3c12102ed 0x33c04a419184f2 0x33e094874c812b)) (q (w 0x8f2094c12707d5 0x940e24137826e 0x2a400c4027804e 0xc04d80f6833b) (w 0x6be1e187248007 0x110a0e5c31906ed 0x1d1432841d98796 0xf0c1a281cd08a2))) (q (q (w 0x76e1c1860f03b2 0x19bc233834503b1 0x94c01441d983b6 0xe0c0ec80bb0ca2) (w 0x18d2014c5d50cea 0x99c36d876b02fa 0x5f613d866f0cda 0x65c0be83a710bd)) (q (w 0x1ee432881cd0dc2 0x15bc228829b0cde 0x183c1e183450f3e 0xf2c22184cf0902) (w 0x13aa014c6750052 0x183c1dd88d5035e 0x5f633a84b90796 0x4b20bcc11f02f1))))) (q (q (q (q (w 0x11aa096c46f029a 0x7320a7c18d029e 0x49c1fd419784ee 0xc6421f81af82b6) (w 0x4c006801883b3 0x44077400d802e 0xfd2009c0150016 0x178a00bc4490246)) (q (w 0x47c14a40ef8426 0x7be092823283b7 0x34c0f8c2691159 0x7de172889283eb) (w 0x6ac0a880c10611 0x6ac14981da8183 0x76e25288a282a3 0x134c0fdc8b1060d))) (q (q (w 0x157c1ff88928407 0x5cc43c83b9090a 0x1ffc36e83d104f6 0x80441d87630d2e) (w 0x66c2b9417386c2 0x88e3d581f08337 0x89e15280bb093d 0x8b63b082a50f89)) (q (w 0x10ec30c83410d51 0x11442428457064e 0xa6c14e82a30a46 0xc92117c389076a) (w 0xe2c2e04237918e 0x14e4416811a8477 0x1d40dc81ed0ada 0x9f4439870b02b2)))) (q (q (q (w 0x19d4292817c8237 0x177c07885f882fb 0xbcc466861283db 0x12e4189830d09aa) (w 0x79c02c80d2847b 0xb1c16680cd018e 0x158c069849684ab 0xaa40ac809b0142)) (q (w 0x1aa212bc255053e 0x114421b876b006a 0x147428f85970986 0xb1c0dc829b02e2) (w 0xd613e86ed0e16 0x1e6c00f801d0389 0x13840b7401d804e 0x115a00fc399073a))) (q (q (w 0xd643fb402788a2 0xf0c1d5819682df 0xf2c08b8229001a 0x79c18741178a4a) (w 0xb1c16686d3053a 0x5c603c88870402 0x9341ee814d06e1 0x5441278253067a)) (q (w 0x54625c820b0356 0x6dc199824906d5 0x1d8c15287610d2e 0xf5c00b807e832f) (w 0x227200bc15f08ea 0x7e203fc01d06c2 0xd7c449808d08a2 0xef41ce81fa838b))))))) (q (q (q (q (q (q (w 0xf44166829f0712 0x7e61b082c70dba 0x243c065809b0565 0x20cc33580bb0fea) (w 0x95c16341fb8402 0xa040ea422984fa 0x1a5c44386ed10ae 0x1b2c08a8178849b)) (q (w 0x6ac0a988750576 0xb1a08ac18d0416 0x14a0bcc2cb116e 0x89c2ef40538282) (w 0x231c35981788283 0x2e402b853304d2 0x15e06380cd016a 0x14ca127c20d09b1))) (q (q (w 0x215c0ea404f809e 0x3142a5861084af 0x19d205ec67b017a 0x17c2014c0290a4a) (w 0x32a062c67f022e 0x26c06986b3009e 0xa7c0ea404f91c6 0x1ffc42b8900822f)) (q (w 0x6ca131c1b10e9e 0x26c0f841b380ba 0x2cc3e880c70536 0xb94242844f08a2) (w 0x1640288893064e 0x1a7a0f8c4b911fe 0x16441ea81a30b36 0x157c1d282990256)))) (q (q (q (w 0x1b741da838903e2 0x17441b0870701e2 0x137432c86510caa 0x5cc2ee41f1899e) (w 0x13740b9c197044e 0x20ec11b80c684cf 0x99c46942378402 0x9e013852284cf)) (q (w 0x11720f8c26703e1 0x23e4291862108a2 0xe2426784dd0536 0x7dc2c24267876a) (w 0x7de0598155070a 0x3240158049089d 0xfc404182e507d2 0x15c4449844d07da))) (q (q (w 0x25c06d862106ee 0x1f4415f81f7018e 0x13dc214848508a2 0xb1c165826d03ba) (w 0x133c26e87ff04ce 0x1440268389072e 0x1b741da88ff00b2 0x194432c83610972)) (q (w 0x19442e887070107 0x1602064c1f10cb2 0x157c144889307fe 0x10a4095848511c2) (w 0xb2c13681e309ee 0xe2411782c70492 0x137436e83d1072e 0x3b206dc361099e))))) (q (q (q (q (w 0x158c13485590c4a 0x148c22884570f66 0x3b614d829d0546 0x9a40f182d70acd) (w 0x1eac16382cb0492 0x23fc028805901da 0x133c25c836101b6 0xbe438b844e81db)) (q (w 0x16c07f412b85ca 0x8be11385dc81ff 0x36a135c2270ba9 0x17642ee84b903e2) (w 0x18c0d340db8ba2 0x9342ef41f180c2 0x36e2ee85d101b6 0x7e4376819b003d))) (q (q (w 0x1954064865b003f 0x9a2064c3610e0e 0xcc16187b30006 0xa6c28f84510dde) (w 0xed41008223110e 0x89c06440338dba 0x50c45f40c981b6 0x88e117865881b7)) (q (w 0x9ac32840c98192 0x1942064c0c9045f 0x213c449426b844e 0x364055855f067a) (w 0x236413d807084eb 0x177404b82750b8e 0x14fc43c881080e3 0x6c249805f0bae)))) (q (q (q (w 0xb941748385067a 0xddc16a879b05fa 0xe5c36e838900e2 0x5bc2ee836107a2) (w 0x7ac2ec84dd0972 0x2940a884cf0bba 0xd8400f83d08037 0x6c2ee85d90bbe)) (q (w 0xed4461401b8192 0x31a00dc5d50036 0x99c0fb88ad040a 0xe2447f805100b2) (w 0x12e436e870706c2 0x14d4033401f82de 0xa3c0f8833d0852 0xd2423c82c9070a))) (q (q (w 0x114426780a50972 0x1ac0e7807c80bf 0x3c130847b03e2 0x542007c88d00be) (w 0xcf202fc0a5003e 0x20441c2867d0926 0xc8c449832705ca 0xf441c4855f04ea)) (q (w 0x3da033c5f7079e 0x2d402c82691046 0x231c06380cd0172 0x155c231814680d7) (w 0x14404980470b46 0x26c1bb82d505fe 0x4ac16e806b012e 0x12e427c87ff00ce)))))) (q (q (q (q (q (w 0x17dc1d8823901e2 0x54402f868501e2 0x6c06480a509ba 0x79c35988ac80bf) (w 0x122c049826900cf 0x157c06383270136 0x5bc11481f701e2 0x14438386dd0712)) (q (w 0x1c61b088ff00b2 0xe8406e407d8972 0xc0c04b83df063a 0x82c0d580c103a6) (w 0x56401a407d80fa 0x2b418181d2806b 0x17dc01a820b0356 0x1a440d887ff063e))) (q (q (w 0x17c295807d0d0a 0x32411c80a50972 0x7fc11d40358036 0x1aa02fc4b507aa) (w 0x19f201dc0cd0076 0x26418c885b00be 0xd54078824b0076 0x133c0a888490d0a)) (q (w 0xf1405284b909ba 0xed41e783cd0786 0x1f6376820280bf 0x2b406ec37d01a9) (w 0x210408d85f70356 0x17c42486850d22 0xed430683cf06c6 0x6c06484b9006a)))) (q (q (q (w 0x31c05a81f4806b 0x9c359405f918e 0x24c13488ad0536 0x14402c805f0136) (w 0x148a013c4b911fe 0x22b41c3829b001e 0x14404982690b0a 0x2841bb82d505fe)) (q (w 0xec2df80970136 0xd941ae83570256 0x19cc25c802706a6 0x3c42f783b1099e) (w 0x3e33780a502a2 0xa5404b826d04a9 0x6ac0e9811f0606 0x14ac33a82290416))) (q (q (w 0x6c06480a5001e 0x17a007c0350ce6 0x31c06680b900b2 0x68403781a681ef) (w 0xa3c2df80ef0a1a 0xb7c2a4885b0d46 0x26416a8319065e 0x11f407885ef01ee)) (q (w 0x2942678151075a 0xf0c1e280690ce6 0xa0c1ef80d480d3 0x1be06382550166) (w 0x304037809701b9 0x1a433a82290356 0x6c01a8673001e 0x32007c0c90972))))) (q (q (q (q (w 0xeec1e58331074e 0x215c08b401b8972 0x1c2c0ac82c70372 0x50c12b403584fa) (w 0xa943b086ed0492 0x1b6141806c80d3 0x176400d80690bbd 0x175400785cb0ba2)) (q (w 0x1be0a0865a80d3 0x23fc010800301fd 0x1ba001c35501ea 0x9bc11b4021806a) (w 0x1eca052c0790da6 0x8413540c98332 0x1a400780130036 0x86433801a8027))) (q (q (w 0x3c01082270cb5 0x1241c240dd80d2 0x56c01540498096 0x5fc0ea402b824e) (w 0x12e3768857071e 0x8f403080490055 0xae1c984b90632 0x92427282e502c9)) (q (w 0x1cc0ea827306a2 0x4042208195036a 0xa2c015846d06d2 0x12c32980fd024e) (w 0xe4c16a81130b76 0x134c07281dd072e 0x6c437680ad060e 0x19542f588570ffe)))) (q (q (q (w 0xae03684810972 0x23fc0b0812b11e1 0x12625c80cb019a 0x3c06e82270055) (w 0x19d2009c01300d2 0x840098651005e 0x62009c00f00d2 0x2e00a800b0022)) (q (w 0xcf410581ab03dd 0x17540b985d08023 0x5cc32c401589ba 0x9ac00a84dd003e) (w 0x9342e84015802a 0x177c2ea85dd0043 0x1964114865a8057 0xca030c0150056))) (q (q (w 0xce295801d026a 0x215c14e80030c31 0x9f40dc819900ea 0x1a441cf891310e6) (w 0xac03084b90066 0x54015826b002a 0xb5405383768007 0xb9417886f50032)) (q (w 0x157a00ac33d070a 0x1b741e88389038a 0x54c25c80d902de 0x177c00b85d706c2) (w 0x2c001800f0bba 0xbc410980188057 0x12e419e83850d1e 0x194196403382a6))))))))) (q (q (q (q (q (q (q (q (w 0xcc003806301e6 0xb3414d81dd01f6 0xac2e3827b058e 0x177c26781eb0b62) (w 0xc2ea800f0bba 0x18613e81f88057 0xcf2031c5d50bba 0x91408281f102ce)) (q (w 0x1dc416483850b62 0x11cc17681eb01f6 0x18c2ef802b099e 0x54c25c85d50bba) (w 0xae0058003001e 0x112c1bb809104c1 0x6413684f70cca 0xa6c36582f1058e))) (q (q (w 0x12e419e8033070a 0xdbc0078017099e 0x7c01540658016 0x6422588cc803f) (w 0xaf436582f1051e 0x12e419e8033070a 0xce005836f099e 0x4ac2c2809305fd)) (q (w 0x9c04d835706ba 0xb7c130838701ee 0xcc055837705aa 0xdbc00f86d50bde) (w 0x3c0a984b9099e 0x19d200fc0030056 0xac25c801f00e2 0x13dc0c3844c803f)))) (q (q (q (w 0x170c1ca807b01c6 0xb4089826106da 0xddc16a82df0062 0xdbc2fb80070156) (w 0x1b5403284cf002e 0x12e400f86730d22 0xc015800f02a6 0x56412b40078016)) (q (w 0xe7c43981b90dda 0x19ca00fc4dd00c2 0xac00f80278452 0x7740268176803f) (w 0xf42018c2cb0196 0x4840184033869a 0x1b2c12280b3067a 0xbb407d83850536))) (q (q (w 0xac00f800708e6 0xc00781530972 0xfc0a440038016 0x119411f85810b52) (w 0x13dc214848502d2 0x1ffc136819b03c6 0x17541b086970ec2 0xdbc2e880078bba)) (q (w 0x7e00783fd09f2 0x7c2ef80210ba9 0x1fc4003401f8bba 0x14ac2ea85dd06c2) (w 0x4e420984af0a32 0xe1414d80b30486 0x7c23982ed01f6 0xff425c84f90ba2))))) (q (q (q (q (w 0x3b40414007801e 0x9ac00380030e0e 0x1f200fc223000e 0x8b40b7865b0aaa) (w 0x88c38386dd0712 0x7c003802184d6 0x640578010800f 0x6ac06083d90612)) (q (w 0xc003801182a6 0x2c0094003801e 0xd40cb865a800f 0x2c00183fd0036) (w 0x194421186748027 0xc003801b0026 0x189438840138016 0x71c0a7852e803f))) (q (q (w 0xae005846704ba 0xbc400c837f0129 0x8c4092816b10f6 0x6d40ca820d0516) (w 0xa6c163826d04e6 0x63400d84b90056 0x972015c00b015a 0xafc07482350962)) (q (w 0x2b4183802b023e 0x17ac3ff81b110ae 0x4c00d806f00da 0xc600580070006) (w 0xac0db811f026d 0x9b4056830703aa 0x1ffc0d888570492 0x1d8434b86ed0b8e)))) (q (q (q (w 0x89c0018667054a 0x1c00d806f0062 0x1e00580030026 0x1bc00384230ca1) (w 0x1e00580030036 0x71c2d980cf0fd9 0x63c237814d01be 0x4e005815b0036)) (q (w 0xe5c015c0ab0925 0x4ac1c283d10fda 0xc62ef84b905ca 0x114428283d30801) (w 0x14bc0ca85230422 0x12e412981cd0026 0xbf2009c00b0006 0xf4c16a8401088e))) (q (q (w 0x110409183f507f6 0x56c0188013020e 0x4e00580030036 0x11c09585a10359) (w 0xe3c046806b0066 0x4c06283d5007a 0x120427c81ed01e2 0xc00d85df0ffe)) (q (w 0xc00d86870016 0x6e408b40138016 0x9f40ac82cd058e 0x1c01a80128063) (w 0x34c07f80ca8027 0x1ac0ac80a10136 0x9f438582c70372 0x19d4030c5d5006b)))))) (q (q (q (q (q (w 0xc00d84810026 0x87c06640138016 0x10a402a83e1009a 0xcc1a9849b034a) (w 0xb1c07887ff011a 0x63433a85df0cfe 0x1dc414d8873020e 0x102c25783d3038e)) (q (w 0x119c0c681530dfa 0xc00d84b90026 0x1fb2001c00b000e 0xc7406a8233024a) (w 0x4e06081ab0416 0x31c00c809703dd 0x6ac10580b3017e 0x10141c240658182))) (q (q (w 0x7ba034c00b01aa 0x1a405f8019015e 0xc10581ab0182 0xcaa001c4b9000e) (w 0x19642e8800786c2 0x1b1c3e840698972 0xd840f487ef08a2 0x1c600185df099e)) (q (w 0x25c444812b1041 0x1a442ee87590656 0x1c2039c0030972 0x1cc00184b9000e) (w 0x1740ba875880e3 0x19cc46485d480e7 0x18a038c00300e2 0xc03884b9000e)))) (q (q (q (w 0x1d40d985dc80eb 0x1c203ac0710006 0x1d400186730e2a 0x2e40bd82ee80e3) (w 0x1d6447180cb0136 0x1ecc0bc407580ba 0x15fc0f280b704d2 0x80408780730e9e)) (q (w 0x554137856280f7 0x1cc0ef81e501c2 0x177c03ec74f11c6 0x2c038801b0006) (w 0xb3442b88d68107 0x9f43ff81b10dda 0x13a041c0030106 0xb34163805703ca))) (q (q (w 0xc13e85d5009f 0x1c400d80830cea 0x1edc2ee40578016 0xc038c5df099e) (w 0x15fc0c480488107 0x236001805d0eb2 0xc02b808300d2 0x177c046865a80d3)) (q (w 0x2c02b80690036 0x23c129808680d3 0x32c04b812b0166 0x8641e987590656) (w 0x11a400386910d0a 0x12e4038800500ba 0x11da003c0030416 0x14b42a98053023a))))) (q (q (q (q (w 0x9416d85750af2 0x32c09580850e32 0x1a1c3ac832b06b6 0x1402e846907b6) (w 0x12e4003801b0bbe 0x15c034800b0006 0xb2c1548272800f 0xc1c2b0861d059a)) (q (w 0x215c0d886ed0ffe 0x1e00380030037 0xdec4374053845e 0x21412c819f0c2a) (w 0x1d943e082cb0d06 0x7a43ac87570196 0x2c02e816d0ce6 0x1874068864680d3))) (q (q (w 0x1d940b1854703d2 0x401f80a30e32 0x32c02480850256 0x17425c87590656) (w 0x14c2ea80690cea 0x126003800300ae 0x19d4038c2830139 0x15c02985d500d2)) (q (w 0xe02480070006 0x17442ef83bb02e5 0xf141e1800d0baa 0xeec3a540078006) (w 0x341da86510cb6 0x12600183c50786 0x1752003c007119e 0x143430540539186)))) (q (q (q (w 0x12cc10882510a16 0xeec1bc837d104a 0xf0c00683ad08fa 0x54c00b800b078a) (w 0xf0c00683bb001e 0x5e0058003078a 0x166416680f907c1 0x129c299821b043a)) (q (w 0x72c33f83d5007a 0x28404d838d0716 0xf3401d824b012e 0xf1434383cf0ffe) (w 0xc33a83b50786 0x6340a984de8077 0x7b407883af0076 0xed436e86910bbe))) (q (q (w 0x19d41e283c3001a 0x1e0018007002e 0x25c1bb832f0351 0x133c05d82a5018e) (w 0xf141e1800d075a 0xeec02480530006 0xf141e1800d076a 0x54200bc06f0006)) (q (w 0xf141e1800d0776 0x5c009800b0006 0x18c003c4b9000e 0x3418d80308027) (w 0xc00383c50786 0x1c0098027002f 0x1c00b80608027 0x14a009c0130902))))))) (q (q (q (q (q (q (w 0xed400780110042 0xc009800709ba 0x860c68182802f 0x12c1c782730599) (w 0x64c19780210bb2 0x16c4183835306ee 0x6c41e780ad075e 0x1b42e3884b0ffe)) (q (w 0x1c18d83b50bae 0x34009801703b2 0x9e00183c50786 0x6dc0de876b0ca9) (w 0x5fc19785670042 0x134c2b081930726 0x1bb42dd86530bd6 0x340ec831b044e))) (q (q (w 0x6c442083c50786 0xf341cb83cf06a6 0x212c3ff8003076a 0x4c00b8007076a) (w 0x62010c0270006 0x4b405f8103015e 0x10ac28b85070482 0x6ac060811510b6)) (q (w 0x12e400b81d90042 0xc1e283c3001a 0x3a00bc00b0026 0x145c120400f8022) (w 0x45442d80650856 0x19440d5800f03b2 0x12e400b85d5005e 0xf0c0068013000e)))) (q (q (q (w 0x1e0058003078a 0x264136832f0c0d 0x1a4407085f7099e 0x1d6436e88e3013e) (w 0x341da80530036 0x1c00183c50786 0x1a441d681ca801f 0x1d6436e801b012e)) (q (w 0xed40078053000a 0xc1e283c3001a 0x6c003400f800e 0x3400783bb0bbe) (w 0x4600183c50786 0x2e408883fd0d15 0x1740a0867f0076 0x26c04f88e30e9e))) (q (q (w 0xe5c3ac80970396 0x1c00883b5079a 0xf0c006800f0776 0x238c1318003078a) (w 0x12007c0070022 0x3c04b83970396 0xed40088759079a 0x1c00183c3078a)) (q (w 0x262008c5d5001f 0x52c33a85e505aa 0x72c336811102f6 0x17bc02383af0aae) (w 0x27c04d80bb0172 0x1d6406588e3012e 0x1741e283c3001a 0xc00780070022))))) (q (q (q (q (w 0x6fc30a86568027 0xb2c3418259033e 0x7a43ab87650f82 0x20dc32b40178eb2) (w 0x8c33681df02fe 0x72c16a86830cf6 0x3641d783930ae2 0x17ba010c097001a)) (q (w 0xa4376802100e2 0x2ec05c80170ce6 0xf143ac80cb010a 0x1c008805d0786) (w 0xe0098003001e 0x3e29980851145 0x1fa008c1910939 0x9bc103869d0116))) (q (q (w 0x1c1401f82a7099a 0x15f2009c2010fca 0x35a00bc2eb008e 0x722010c2e705d2) (w 0x9e15a81c10bfa 0xa61d783a90019 0xdc2017c00b0329 0x2c3d840318016)) (q (w 0x2e005890c8077 0xf5c0a9815f0815 0x10e02181f2807f 0x7e2b1849d003d) (w 0x9e10081c3004d 0x6e414e8135003d 0xb3437b82c70332 0x1eec1b3404780f2)))) (q (q (q (w 0x12615387050dae 0x1a4c09a8887003d 0x11c13c826f0092 0xccc008401f80f2) (w 0xa9c0098705004e 0x17742ea85e106c2 0x50c3774011803e 0x85c34940138386)) (q (w 0x4d4134882302e2 0x29441d80a10136 0x3a00fc0110402 0x1f94366890b03fa) (w 0x13ec2b1854f054e 0x4c22b8485028a 0x17841b0801d08a6 0x4400f85dd0baa))) (q (q (w 0xcdc019400f8402 0x1a041c881c5001a 0x1a5400a802b0232 0xe5c0a984bf06c2) (w 0x1a4c36e83b50bf6 0x14a438386d50452 0x1a2432e84bf02a6 0x3600781d70d26)) (q (w 0x4617480510601 0x9a429980670915 0x17c019809b064e 0x130447f80590ffe) (w 0x1b741da870706c2 0x4407882290d26 0x75c349865d06c2 0x158a006c00f001a)))))) (q (q (q (q (q (w 0x78c050809b068e 0x1b8c07b819104de 0x19cc33b82ad0c5a 0x75c2ea400d801a) (w 0x34008c5e1001f 0xe241a0855e801b 0x1b743838089013e 0x4e386805d0eb2)) (q (w 0x3d400ac041002d 0x22241bb82d50e32 0x763ac874f012e 0x1a4c00e81850d21) (w 0x76006807303d2 0x4e00681b30025 0xae41ff810b0ac5 0x132c366848309fa))) (q (q (w 0xba401085330772 0x26c1bb82d50e32 0x238c3ac8089012e 0x1d542fb83b100ba) (w 0x7c0d98690803f 0x3400e80130d26 0x209c19c80148027 0xec41bb82d50e32)) (q (w 0x32c04b809f0bde 0x3400ac05d0eb2 0x89200ec0130cea 0xe144768307076a) (w 0xb9417482e706ba 0xddc16a8719104e 0x32c04b80b30762 0x1944260805d0eb2)))) (q (q (q (w 0x743aa85ef0276 0x4c33986770cea 0x116400b401d801a 0x1d6407580750172) (w 0x58a00bc05d0196 0x87c2bb82690086 0x7e15784e70ace 0x116a00bc0170ce5)) (q (w 0x1c3a013c1e10376 0xe2401083a3056e 0x238c3ac809b003e 0x62c3bd84c500ba) (w 0x8241438027002e 0x19dc00e84c50862 0x3402e80130ce6 0x17540c085e0801b))) (q (q (w 0x36001800d0bba 0x1aa009c4bd04b5 0x1da00bc6e301ce 0x75c328401d86c6) (w 0x1a22010c723003f 0x1c32e4027800e 0xc32e400783f6 0x1e01080068067)) (q (w 0x152010c1d70cdd 0xf84084821f0e6e 0x102c214866d07a6 0x226c1a78607007e) (w 0x22042f7826d03ba 0x75c31686e3055a 0x99411c801301e2 0x4e010818d02a6))))) (q (q (q (q (w 0x3400981d70ce9 0x1340614013800e 0x8620880cd0b8a 0xb8c1728373115d) (w 0x13401682ff0456 0xb5408985c50186 0x2c448b80210132 0xc13286950cee)) (q (w 0x860138153031a 0x82013c0030d11 0x1e00680070026 0x1e0a009c0030d29) (w 0x58c38c813905ca 0x245c39f810905aa 0x52010c05d087a 0x20f200ac00703ae))) (q (q (w 0xe1c19c835b0abe 0xb5418c8719104e 0x1054014802b0262 0x1a1c006821507ae) (w 0x5433a87550bf2 0x1ec32d4029800e 0x8e41a5402d800e 0x1c014867f005a)) (q (w 0x1ec1a54015802a 0x3400180210d02 0x1c00a8013004e 0x5602d801c800f) (w 0xd200ec0030ced 0x3413e804f0902 0x39c4064007800e 0x5e00b8006804f)))) (q (q (q (w 0x24c174803d03e5 0xa62b1857704d2 0x15dc13482e903e5 0xa8421080ff008a) (w 0x28416382cd0556 0xa42b3402d8136 0xb413780270053 0x18b2013c09b0142)) (q (w 0x1c00b802704f2 0x100a00bc00d0902 0x6dc0de855103b6 0x2d41c782cb04d2) (w 0x14402c806b01a6 0x19da013c0c7019a 0x231c013402d82fa 0x3241634027800e))) (q (q (w 0x9a441186f7059a 0xf6100883b026a 0xb1c0dc829f0051 0x10f401d403f859a) (w 0xe416a88370d02 0xec42e283770326 0x13042fd80b1002a 0xa40da80158006)) (q (w 0x25c01f826f043e 0x28404d803d0066 0x209201cc0f10026 0x5341d8802b0456) (w 0xc00a85fb0d02 0x664110880703fe 0x68c12482cd0536 0x25c078803904f2)))))))) (q (q (q (q (q (w 0x26c01e80330026 0x9c01a802d0142 0x1c0068481002e 0x19e42b0400780fa) (w 0x3646d87ad1086 0x1c00181d70bc1 0x42003c0070baa 0xc34940158006)) (q (w 0x4f41558908802f 0xc2fd402788be 0x1c14886068057 0xbc003824e805b) (w 0x8540a781570632 0x1c25e83d70012 0x19d40eb80128013 0x85c06d82ca8027))) (q (q (w 0xb42e382a7001a 0x1d0c2ea85d9095e 0x49c21e815b0012 0x2600380030bc2) (w 0x1b3409988e10b8d 0x17742ea85291216 0x1c00185e1054e 0x4a2004c0130012)) (q (w 0x17440d580c1025e 0x8d2004c0070012 0xb600384f506ea 0x1c29481330bdd) (w 0x261138008805f 0x1c0d5800b03a1 0x7e00f80328017 0xb8401680310016)))) (q (q (q (w 0x6bc25584af0966 0x49c21e815b0e86 0x10b40ce400b800e 0x82c0d580c10252) (w 0x22fc45d402d800e 0x2042f581e3001a 0xd8429483cf0266 0xc32880070cb2)) (q (w 0x2c01680318066 0x17ca004c0130012 0x97c10780bd027e 0x8e40ae87590e9e) (w 0x1d3a005c3db000e 0x4fc0038759017a 0x2e1ed800b0d12 0x3447288bf1165))) (q (q (w 0x274015400d91ba 0x25c11a826d0522 0x2c432e820b0eb2 0x4c010800b03ae) (w 0x1c00480150006 0x130417a88de8017 0xc018800d0a52 0x176a006c00710aa)) (q (w 0x1b7438380410682 0x1e9446d87590e9e 0x1e6c16a827f0056 0x2c00680170e1a) (w 0x2400a805d0026 0x83c2f7400b800e 0x1c11c824702ba 0x209c35e87c0801b))))) (q (q (q (q (w 0xc64238810907de 0x126401d823505aa 0x10f41d8829104fe 0xa200bc007011e) (w 0x17bc3d288e51052 0x32c04b8085002e 0xc33b805d0eb2 0x1c10580210cde)) (q (w 0x19bc013800d0ca2 0x5400580210cee 0x5e00980030012 0x2400a800d0025) (w 0x9c43ab400d8016 0x19bc33980850052 0x1d6406588dd0f4a 0x17401888e5006e))) (q (q (w 0x34001802f000e 0x4c00480150016 0x26005801d002e 0x7c005c2270029) (w 0x52c1ff80ea801b 0x94011867b0e32 0x150c2ac80a30002 0xc140658563010a)) (q (w 0x1743ac885911ba 0x3640048001800e 0x6c00e4013805a 0x3401680130012) (w 0xaa009c0150016 0x2400980710002 0x2c00a800d005a 0x2e00382328013)))) (q (q (q (w 0x2ba009c0070151 0x1c1054015800e 0x6e0038288802f 0x1200ec00702c1) (w 0x1c06a4005800e 0x860038124803f 0x302011c0070355 0x75c1354007800e)) (q (w 0x84005400f801e 0x2fc00f400b802a 0x1c00580190026 0x1e26080170046) (w 0x209c19083c10fb5 0xb643ef85010682 0x400e801b106a 0x8e431680b91182))) (q (w 0x43406588dd0eb2 0x19b42ea800700ba 0x6004800f03ae 0x400786e7000d) (w 0x1e003800c8003 0x433b80050021 0x18009000e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h33 h36 h44 h52 h53 h58 h59 h64 h79 h96 h106 h107 h108 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u108 (R u107 (R u106 Z2250 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2252 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2253 106) 107) 108)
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
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2729457 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1239 57),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3983⟩,⟨Z405,(R u32 Z1515 32),Z2859,Z4147⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1045 21),(R u108 (R u107 Z2206 107) 108),Z3661,(R u21 Z1045 21)⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 (R u85 Z2736 85) 101),Z4013⟩,⟨Z473,(R u32 Z1557 32),(R u57 Z2923 57),Z473⟩,⟨Z921,(R u37 Z1908 37),Z3262,Z921⟩,⟨(R u21 Z1083 21),Z2345,Z3820,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2792,(R Z4041 u112 112)⟩,⟨(R u107 Z558 107),(R (R Z1603 u79 79) u96 96),(R u121 (R u107 Z3041 107) 121),(R u107 Z558 107)⟩,⟨Z946,(R u37 Z1969 37),Z3390,Z946⟩,⟨(R u21 Z1141 21),(R u15 Z2398 15),Z3913,(R u21 Z1141 21)⟩⟩,⟨⟨Z173,(R u85 Z1475 85),(R Z2829 u53 53),Z4088⟩,⟨Z699,(R u106 Z1758 106),Z3178,Z699⟩,⟨Z1001,(R u36 Z2028 36),Z3519,Z1001⟩,⟨Z1189,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3939 u76 76),Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1251 57),Z2641,Z3990⟩,⟨(R u1 Z415 1),Z1525,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4153⟩,⟨Z883,(R u101 Z1889 101),Z3241,Z883⟩,⟨(R u85 Z1062 85),(R u37 Z2278 37),Z3668,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1316,Z2753,Z4017⟩,⟨(R u106 Z495 106),(R u32 (R u15 Z1561 15) 32),(R u121 Z2935 121),(R u106 Z495 106)⟩,⟨Z925,(R u101 Z1932 101),(R (R (R Z3315 u96 96) u112 112) u124 124),Z925⟩,⟨(R u85 Z1106 85),(R u106 Z2362 106),Z3825,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1379,Z2797,Z4046⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u57 Z3112 57),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z959,(R u101 Z1996 101),Z3420,Z959⟩,⟨(R Z1154 u151 151),Z2437,(R Z3920 u76 76),(R Z1154 u151 151)⟩⟩,⟨⟨Z287,(R u85 Z1490 85),Z2838,Z4100⟩,⟨(R u15 Z736 15),(R u36 Z1775 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u15 Z736 15)⟩,⟨Z1016,Z2047,Z3525,Z1016⟩,⟨(R u32 Z1200 32),Z2573,Z3944,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1274 121),Z2645,Z4001⟩,⟨(R u65 Z437 65),Z1543,Z2890,Z4163⟩,⟨Z898,(R u101 Z1894 101),Z3247,Z898⟩,⟨(R u85 Z1068 85),(R u101 Z2310 101),Z3746,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1337 u122 122),Z2768,Z4026⟩,⟨(R Z506 u76 76),(R u15 Z1569 15),(R u121 Z2941 121),(R Z506 u76 76)⟩,⟨Z930,(R u101 Z1938 101),Z3319,Z930⟩,⟨(R u85 Z1111 85),(R u106 Z2374 106),(R Z3895 u76 76),(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1391,Z2806,(R Z4056 u112 112)⟩,⟨Z651,(R u101 (R u65 Z1698 65) 101),(R u121 Z3137 121),Z651⟩,⟨Z970,Z2009,Z3495,Z970⟩,⟨(R u85 Z1166 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z3924 u76 76),(R u85 Z1166 85)⟩⟩,⟨⟨Z333,(R u32 Z1503 32),Z2842,(R Z4136 u112 112)⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u107 Z1811 107),(R Z3206 u122 122),(R (R (R u15 Z749 15) u16 16) u143 143)⟩,⟨Z1030,(R u108 (R u106 Z2154 106) 108),Z3602,Z1030⟩,⟨Z1215,Z2586,Z3953,Z1215⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1288,Z2680,Z4006⟩,⟨Z460,(R Z1550 u96 96),Z2907,Z460⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),Z3258,Z904⟩,⟨(R u21 Z1077 21),Z2332,Z3813,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1341,(R Z2777 u53 53),Z4032⟩,⟨(R u15 Z517 15),(R u15 Z1573 15),(R u121 (R u107 Z3037 107) 121),(R u15 Z517 15)⟩,⟨Z936,(R u37 Z1959 37),Z3325,Z936⟩,⟨(R u21 Z1131 21),(R u15 Z2386 15),Z3901,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1449 21),Z2814,Z4061⟩,⟨Z671,(R u36 Z1728 36),(R u121 Z3150 121),Z671⟩,⟨Z980,Z2019,Z3501,Z980⟩,⟨(R u85 Z1171 85),Z2537,(R Z3933 u76 76),(R u85 Z1171 85)⟩⟩,⟨⟨Z400,(R u32 Z1511 32),Z2852,Z4141⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1825 36),Z3211,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1037,(R u108 (R u107 Z2201 107) 108),Z3641,Z1037⟩,⟨Z1224,(R Z2592 u122 122),Z3959,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1242 57),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3984⟩,⟨Z406,(R u32 Z1516 32),Z2875,Z4149⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1049 21),(R u107 Z2214 107),Z3663,(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 (R u85 Z2742 85) 101),Z4014⟩,⟨(R Z484 u42 42),(R u32 Z1558 32),(R u57 Z2925 57),(R Z484 u42 42)⟩,⟨Z922,(R u37 Z1910 37),Z3263,Z922⟩,⟨(R u21 Z1085 21),(R Z2351 u42 42),Z3821,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2793,Z4042⟩,⟨(R (R Z559 u76 76) u79 79),(R u32 Z1608 32),Z3105,(R (R Z559 u76 76) u79 79)⟩,⟨Z954,(R u37 Z1970 37),Z3415,Z954⟩,⟨(R u21 Z1142 21),(R u107 Z2420 107),Z3914,(R u21 Z1142 21)⟩⟩,⟨⟨Z179,(R u85 Z1482 85),(R Z2830 u53 53),Z4090⟩,⟨Z700,(R Z1761 u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z700⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2029 36),Z3521,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1191 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3941,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1265 121),Z2642,Z3992⟩,⟨(R u1 Z417 1),Z1532,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4155⟩,⟨Z894,(R u101 Z1890 101),Z3242,Z894⟩,⟨(R u85 Z1064 85),(R u37 Z2281 37),Z3670,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1319,Z2764,Z4018⟩,⟨(R u106 Z503 106),(R u32 Z1562 32),(R u121 Z2936 121),(R u106 Z503 106)⟩,⟨Z926,(R u101 Z1933 101),(R (R (R Z3316 u96 96) u112 112) u124 124),Z926⟩,⟨(R u85 Z1107 85),Z2365,Z3854,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1384,Z2799,Z4048⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u57 Z3117 57),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z962,(R u101 Z1997 101),Z3488,Z962⟩,⟨(R u85 Z1157 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3921 u76 76),(R u85 Z1157 85)⟩⟩,⟨⟨Z288,(R u85 Z1493 85),Z2839,Z4102⟩,⟨(R u15 Z743 15),(R (R Z1791 u33 33) u43 43),Z3188,(R u15 Z743 15)⟩,⟨Z1017,Z2053,Z3545,Z1017⟩,⟨(R u32 Z1202 32),Z2577,Z3945,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1277 121),Z2646,Z4002⟩,⟨(R u65 Z449 65),Z1544,Z2902,Z4164⟩,⟨Z899,(R u101 Z1895 101),Z3251,Z899⟩,⟨(R u85 Z1073 85),(R u101 Z2322 101),Z3747,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1338 u122 122),Z2770,Z4027⟩,⟨Z512,(R u15 Z1570 15),(R u121 Z2943 121),Z512⟩,⟨Z932,(R u101 Z1939 101),Z3321,Z932⟩,⟨Z1128,Z2375,Z3898,Z1128⟩⟩,⟨⟨(R u36 Z151 36),Z1393,Z2811,Z4057⟩,⟨Z654,(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),Z654⟩,⟨Z971,Z2011,Z3496,Z971⟩,⟨(R u85 Z1168 85),Z2488,(R Z3927 u76 76),(R u85 Z1168 85)⟩⟩,⟨⟨Z336,(R u32 Z1504 32),Z2849,(R Z4137 u112 112)⟩,⟨(R (R (R (R Z826 u76 76) u79 79) u96 96) u112 112),(R Z1814 u100 100),(R Z3207 u122 122),(R (R (R (R Z826 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1032,(R u108 (R u106 Z2156 106) 108),Z3613,Z1032⟩,⟨Z1218,(R Z2588 u122 122),Z3954,Z1218⟩⟩⟩,⟨⟨⟨Z35,Z1294,Z2686,Z4008⟩,⟨Z462,Z1553,Z2908,Z462⟩,⟨Z906,Z1905,Z3259,Z906⟩,⟨(R u21 Z1078 21),Z2333,Z3814,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1358,(R Z2778 u53 53),Z4033⟩,⟨(R u15 Z518 15),Z1592,(R u121 Z3038 121),(R u15 Z518 15)⟩,⟨Z941,(R u37 Z1960 37),Z3327,Z941⟩,⟨(R u21 Z1132 21),Z2390,Z3902,(R u21 Z1132 21)⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1452 21),Z2815,Z4063⟩,⟨Z690,(R (R Z1737 u33 33) u42 42),Z3155,Z690⟩,⟨Z982,(R u36 Z2022 36),Z3505,Z982⟩,⟨Z1180,Z2541,(R Z3935 u76 76),Z1180⟩⟩,⟨⟨Z401,(R u32 Z1512 32),Z2855,Z4143⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1831 36),Z3231,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1038,(R u108 (R u107 Z2202 107) 108),Z3642,Z1038⟩,⟨Z1227,(R Z2593 u122 122),Z3960,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u57 Z1245 57),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3985⟩,⟨(R u1 Z408 1),Z1518,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4150⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1879 37),Z3239,(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u107 (R Z2222 u105 105) 107),Z3665,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 (R u85 Z2745 85) 101),Z4015⟩,⟨Z491,(R u32 (R u15 Z1559 15) 32),(R u57 Z2927 57),Z491⟩,⟨Z923,(R u37 Z1911 37),Z3292,Z923⟩,⟨(R u85 Z1103 85),(R Z2354 u42 42),Z3823,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1373,Z2794,Z4043⟩,⟨Z567,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u57 Z3106 57),Z567⟩,⟨Z956,(R u37 Z1972 37),Z3417,Z956⟩,⟨(R u21 Z1143 21),(R u107 Z2425 107),Z3917,(R u21 Z1143 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1487 85),(R Z2832 u53 53),Z4094⟩,⟨Z722,Z1765,(R (R (R Z3180 u58 58) u64 64) u190 190),Z722⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2030 36),Z3522,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1193 32),(R (R Z2566 u58 58) u178 178),Z3942,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1268 121),Z2643,(R Z3999 u112 112)⟩,⟨(R u1 Z421 1),Z1533,Z2887,Z4159⟩,⟨Z896,(R u101 Z1891 101),Z3245,Z896⟩,⟨(R u85 Z1065 85),(R u37 Z2284 37),Z3742,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1328,Z2765,Z4021⟩,⟨(R u106 Z504 106),(R u32 (R u15 Z1563 15) 32),(R u121 Z2938 121),(R u106 Z504 106)⟩,⟨Z927,(R u101 Z1935 101),Z3317,Z927⟩,⟨(R u85 Z1108 85),(R u106 Z2372 106),Z3866,(R u85 Z1108 85)⟩⟩,⟨⟨Z141,Z1389,Z2802,Z4049⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u57 Z3118 57),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z967,(R u101 Z1998 101),Z3489,Z967⟩,⟨(R u85 Z1158 85),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R Z3922 u76 76),(R u85 Z1158 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1500,Z2840,(R Z4133 u112 112)⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u107 Z1808 107),Z3192,(R (R (R u15 Z746 15) u16 16) u143 143)⟩,⟨Z1019,(R (R Z2058 u100 100) u112 112),Z3546,Z1019⟩,⟨Z1205,Z2579,Z3948,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1280 121),Z2674,Z4003⟩,⟨(R Z455 u105 105),Z1545,Z2903,Z4167⟩,⟨Z901,(R u101 Z1896 101),Z3252,Z901⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2325 u105 105),Z3756,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1339 u122 122),Z2771,Z4029⟩,⟨(R u15 Z513 15),Z1571,(R (R u121 (R Z2945 u105 105) 121) u122 122),(R u15 Z513 15)⟩,⟨Z933,Z1957,Z3322,Z933⟩,⟨Z1129,Z2382,Z3899,Z1129⟩⟩,⟨⟨Z152,Z1422,Z2812,Z4058⟩,⟨(R (R Z668 u69 69) u79 79),Z1712,(R u121 Z3143 121),(R (R Z668 u69 69) u79 79)⟩,⟨Z972,(R u36 Z2016 36),Z3498,Z972⟩,⟨(R u85 Z1169 85),(R u57 Z2490 57),(R (R Z3931 u76 76) u112 112),(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1507,Z2850,(R Z4139 u112 112)⟩,⟨(R (R (R (R Z828 u76 76) u79 79) u96 96) u112 112),(R u36 Z1819 36),(R Z3209 u122 122),(R (R (R (R Z828 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1033,(R u106 Z2161 106),Z3632,Z1033⟩,⟨Z1220,(R Z2589 u122 122),Z3956,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1296,(R (R Z2697 u100 100) u124 124),Z4009⟩,⟨Z470,(R u32 Z1554 32),Z2909,Z470⟩,⟨Z908,(R u37 Z1906 37),Z3260,Z908⟩,⟨(R u21 Z1080 21),Z2343,Z3816,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2790,Z4034⟩,⟨Z520,Z1597,(R u121 (R u107 Z3039 107) 121),Z520⟩,⟨Z943,(R u37 Z1961 37),Z3328,Z943⟩,⟨(R u21 Z1133 21),(R u15 Z2391 15),Z3905,(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1455 21),Z2823,Z4064⟩,⟨(R (R Z694 u16 16) u142 142),(R u106 Z1755 106),Z3158,(R (R Z694 u16 16) u142 142)⟩,⟨Z989,(R u36 Z2023 36),Z3506,Z989⟩,⟨Z1182,Z2560,(R Z3936 u76 76),Z1182⟩⟩,⟨⟨Z402,(R u32 Z1513 32),Z2856,Z4144⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1039,(R u108 (R u107 Z2203 107) 108),Z3644,Z1039⟩,⟨(R Z1230 u96 96),Z2594,Z3981,(R Z1230 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1248 57),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3986⟩,⟨(R u1 Z411 1),Z1519,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4152⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3240,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1060 85),Z2276,Z3666,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 (R u85 Z2746 85) 101),Z4016⟩,⟨(R u106 Z492 106),(R u32 Z1560 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u106 Z492 106)⟩,⟨Z924,(R u37 Z1913 37),(R (R (R Z3313 u96 96) u112 112) u124 124),Z924⟩,⟨(R u85 Z1104 85),(R u106 Z2361 106),Z3824,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1375,Z2796,Z4045⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u57 Z3111 57),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z957,(R u101 Z1986 101),Z3418,Z957⟩,⟨(R u21 Z1144 21),(R (R Z2432 u79 79) u112 112),(R Z3918 u76 76),(R u21 Z1144 21)⟩⟩,⟨⟨Z284,(R u85 Z1488 85),Z2837,Z4096⟩,⟨Z723,(R u36 Z1771 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z723⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2031,Z3524,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1197 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3943,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1271 121),Z2644,(R Z4000 u112 112)⟩,⟨(R u65 Z434 65),Z1536,Z2889,Z4161⟩,⟨Z897,(R u101 Z1892 101),Z3246,Z897⟩,⟨(R u85 Z1066 85),(R u37 Z2287 37),Z3745,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1336 u122 122),Z2766,(R Z4025 u112 112)⟩,⟨(R u106 Z505 106),Z1566,(R u121 Z2939 121),(R u106 Z505 106)⟩,⟨Z929,(R u101 Z1937 101),Z3318,Z929⟩,⟨(R u85 Z1109 85),(R u106 Z2373 106),Z3868,(R u85 Z1109 85)⟩⟩,⟨⟨Z149,Z1390,Z2803,Z4052⟩,⟨Z650,(R u101 (R u65 Z1692 65) 101),(R u121 Z3132 121),Z650⟩,⟨Z969,(R u101 Z2000 101),Z3491,Z969⟩,⟨(R u85 Z1159 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3923 u76 76),(R u85 Z1159 85)⟩⟩,⟨⟨Z332,(R u32 Z1501 32),Z2841,(R Z4134 u112 112)⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u107 Z1809 107),(R Z3205 u122 122),(R (R (R u15 Z748 15) u16 16) u143 143)⟩,⟨Z1022,(R (R Z2059 u100 100) u112 112),Z3551,Z1022⟩,⟨Z1214,Z2583,(R Z3952 u112 112),Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1282,Z2677,Z4004⟩,⟨Z459,Z1546,Z2906,Z459⟩,⟨Z903,(R u101 Z1898 101),Z3253,Z903⟩,⟨Z1076,Z2329,Z3810,Z1076⟩⟩,⟨⟨Z88,(R Z1340 u122 122),(R Z2776 u53 53),Z4030⟩,⟨Z515,(R u15 Z1572 15),(R u121 Z3036 121),Z515⟩,⟨Z934,Z1958,Z3323,Z934⟩,⟨(R u21 Z1130 21),Z2385,Z3900,(R u21 Z1130 21)⟩⟩,⟨⟨Z155,(R (R (R Z1445 u76 76) u96 96) u124 124),Z2813,Z4060⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1724 36),(R u121 Z3144 121),(R (R Z670 u69 69) u79 79)⟩,⟨Z979,(R u36 Z2017 36),Z3500,Z979⟩,⟨(R u85 Z1170 85),(R u121 Z2516 121),(R Z3932 u76 76),(R u85 Z1170 85)⟩⟩,⟨⟨Z353,Z1510,Z2851,(R Z4140 u112 112)⟩,⟨Z830,(R u36 Z1822 36),(R Z3210 u122 122),Z830⟩,⟨Z1036,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3639,Z1036⟩,⟨Z1221,(R Z2591 u122 122),Z3957,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1305,(R (R Z2699 u100 100) u124 124),Z4010⟩,⟨Z471,(R u32 (R u15 Z1556 15) 32),Z2911,Z471⟩,⟨Z920,(R u37 Z1907 37),Z3261,Z920⟩,⟨(R u21 Z1081 21),Z2344,Z3817,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2791,Z4037⟩,⟨(R u107 Z554 107),(R (R Z1600 u79 79) u96 96),(R u121 Z3040 121),(R u107 Z554 107)⟩,⟨Z945,(R u37 Z1962 37),Z3359,Z945⟩,⟨(R u21 Z1140 21),(R u15 Z2392 15),(R Z3909 u112 112),(R u21 Z1140 21)⟩⟩,⟨⟨Z162,(R Z1470 u157 157),Z2824,(R Z4086 u112 112)⟩,⟨Z698,(R u106 Z1756 106),Z3167,Z698⟩,⟨Z995,Z2025,Z3517,Z995⟩,⟨(R u32 Z1187 32),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3938 u76 76),(R u32 Z1187 32)⟩⟩,⟨⟨Z404,(R u32 Z1514 32),Z2858,Z4146⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1041,(R u108 (R u107 Z2205 107) 108),Z3645,Z1041⟩,⟨Z1235,Z2613,Z3982,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
