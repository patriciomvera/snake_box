import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2429556 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 53332555817045) (lf 141838207991812) (lf 141838207991812)) (node (lf 103914654638229) (lf 1639378441399271468) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 3187075) (lf 1564735) (lf 1564735)) (node (lf 6376005711) (lf 125358687682646) (lf 6376005711) (lf 6376005711))) (node (node (lf 4764917767) (lf 69825364418639) (lf 4764917767) (lf 4764917767)) (node (lf 1532079) (lf 811091) (lf 1532079) (lf 1532079)) (node (lf 11953940565911115702276) (lf 3195179) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 123709085573321)) (node (node (lf 7674638247921714299016) (lf 9445746397715736690848) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7449468967) (lf 16980598971) (lf 7449468967) (lf 7449468967)) (node (lf 118210990497927) (lf 3178845) (lf 118210990497927) (lf 118210990497927)) (lf 1744981)) (node (node (lf 85771907383428) (lf 495453140528185382) (lf 85771907383428) (lf 85771907383428)) (node (lf 4026826772) (lf 69827176546366) (lf 4026826772) (lf 4026826772)) (node (lf 181425459019852) (lf 117658213859356) (lf 181425459019852) (lf 181425459019852)) (lf 118211661586583))) (node (node (node (lf 2483101701) (lf 68725987057741) (lf 2483101701) (lf 2483101701)) (node (lf 6778363941) (lf 130307430383788) (lf 6778363941) (lf 6778363941)) (node (lf 8523341871) (lf 3293443) (lf 8523341871) (lf 8523341871)) (node (lf 7449862223) (lf 139652339056726) (lf 7449862223) (lf 7449862223))) (node (node (lf 13355901063) (lf 140202833862875) (lf 13355901063) (lf 13355901063)) (node (lf 7315267629) (lf 1859795) (lf 7315267629) (lf 7315267629)) (node (lf 125908377247941) (lf 3211569) (lf 125908377247941) (lf 125908377247941)) (lf 1008921229322191048)) (node (node (lf 10403111059) (lf 15436906723) (lf 10403111059) (lf 10403111059)) (node (lf 3288719377) (lf 68727731888189) (lf 3288719377) (lf 3288719377)) (node (lf 1646665) (lf 3260781) (lf 1646665) (lf 1646665)) (lf 118761551708356)) (node (node (lf 188423) (lf 1071984270166769830) (lf 188423) (lf 188423)) (node (lf 12685107355) (lf 141304358756543) (lf 12685107355) (lf 12685107355)) (node (lf 1679437) (lf 117661166649416) (lf 1679437) (lf 1679437)) (lf 999917328870719638))) (node (node (node (lf 13221568645) (lf 1826911) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 1648386740299874350) (lf 15369281669) (lf 15369281669)) (node (lf 507964) (lf 3178789) (lf 507964) (lf 507964)) (node (lf 14966989007) (lf 139653010145376) (lf 14966989007) (lf 14966989007))) (node (node (lf 1140924421) (lf 140202699579599) (lf 1140924421) (lf 1140924421)) (node (lf 15906250925) (lf 2056315) (lf 15906250925) (lf 15906250925)) (node (lf 1630279) (lf 3211591) (lf 1630279) (lf 1630279)) (lf 5704933395)) (node (node (lf 237589) (lf 468429893160960036) (lf 237589) (lf 237589)) (node (lf 483379) (lf 68727664771132) (lf 483379) (lf 483379)) (node (lf 468414498119122952) (lf 3285391) (lf 468414498119122952) (lf 468414498119122952)) (lf 118761551593620)) (node (node (lf 14429642887) (lf 57731273498697) (lf 14429642887) (lf 14429642887)) (node (lf 8389107771) (lf 1153061709118554302) (lf 8389107771) (lf 8389107771)) (node (lf 6241755205) (lf 138551887888456) (lf 6241755205) (lf 6241755205)) (lf 123709622493385))) (node (node (node (lf 1543577607) (lf 6510338127) (lf 1543577607) (lf 1543577607)) (node (lf 15503515783) (lf 139654017433774) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 3211559) (lf 55531042054213) (lf 55531042054213)) (node (lf 53331750412361) (lf 2064508) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 13490004103) (lf 6510313552) (lf 13490004103) (lf 13490004103)) (node (lf 3288719399) (lf 8523833435) (lf 3288719399) (lf 3288719399)) (node (lf 56630687883271) (lf 3244363) (lf 56630687883271) (lf 56630687883271)) (lf 14698586323)) (node (node (lf 696341) (lf 1892455) (lf 696341) (lf 696341)) (node (lf 4093943829) (lf 139105000063164) (lf 4093943829) (lf 4093943829)) (node (lf 119310502109321) (lf 116557896908816) (lf 119310502109321) (lf 119310502109321)) (lf 47834259308566)) (node (node (lf 163848) (lf 15638257865) (lf 163848) (lf 163848)) (node (lf 8389107757) (lf 141304359002337) (lf 8389107757) (lf 8389107757)) (node (lf 15906513101) (lf 1736788) (lf 15906513101) (lf 15906513101)) (lf 6376104027)))) (node (node (node (node (lf 1106053) (lf 68725987057755) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 139104127590605) (lf 123705863938193) (lf 123705863938193)) (node (lf 516155) (lf 3195139) (lf 516155) (lf 516155)) (node (lf 7449747535) (lf 126458199326806) (lf 7449747535) (lf 7449747535))) (node (node (lf 4765048839) (lf 6376054863) (lf 4765048839) (lf 4765048839)) (node (lf 12483674284) (lf 811059) (lf 12483674284) (lf 12483674284)) (node (lf 117111747322053) (lf 3244331) (lf 117111747322053) (lf 117111747322053)) (lf 123709085556937)) (node (node (lf 7674638256168252833928) (lf 1153045214162190496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 17114816731) (lf 7449600047) (lf 7449600047)) (node (lf 127008023109831) (lf 3277149) (lf 127008023109831) (lf 127008023109831)) (lf 50583239802900)) (node (node (lf 1237015) (lf 131407143526599) (lf 1237015) (lf 1237015)) (node (lf 1564823) (lf 69827176415294) (lf 1564823) (lf 1564823)) (node (lf 1794253) (lf 1277980) (lf 1794253) (lf 1794253)) (lf 999917878962176198))) (node (node (node (lf 4630585349) (lf 105180088500219139439820828) (lf 4630585349) (lf 4630585349)) (node (lf 6778298373) (lf 1957999) (lf 6778298373) (lf 6778298373)) (node (lf 1040447) (lf 3326211) (lf 1040447) (lf 1040447)) (node (lf 7449731087) (lf 125359358771296) (lf 7449731087) (lf 7449731087))) (node (node (lf 1122313) (lf 140202833862871) (lf 1122313) (lf 1122313)) (node (lf 4094009381) (lf 1859763) (lf 4094009381) (lf 4094009381)) (node (lf 117111747289221) (lf 3350935) (lf 117111747289221) (lf 117111747289221)) (lf 941365585509941392)) (node (node (lf 1220629) (lf 55531981545509) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 68726792364093) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 40136939708425) (lf 3342701) (lf 40136939708425) (lf 40136939708425)) (lf 118761551708308)) (node (node (lf 712727) (lf 1071983720075411622) (lf 712727) (lf 712727)) (node (lf 1548349) (lf 140204578824383) (lf 1548349) (lf 1548349)) (node (lf 5436448837) (lf 123158724870216) (lf 5436448837) (lf 5436448837)) (lf 123709622509781))) (node (node (node (lf 13221601413) (lf 69825498701915) (lf 13221601413) (lf 13221601413)) (node (lf 161631296610310) (lf 140203773452495) (lf 161631296610310) (lf 161631296610310)) (node (lf 507952) (lf 3195173) (lf 507952) (lf 507952)) (node (lf 16040730831) (lf 1867876) (lf 16040730831) (lf 16040730831))) (node (node (lf 4899020805) (lf 1843297) (lf 4899020805) (lf 4899020805)) (node (lf 15906218149) (lf 8523849851) (lf 15906218149) (lf 15906218149)) (node (lf 56630687899719) (lf 3293511) (lf 56630687899719) (lf 56630687899719)) (lf 6107619411)) (node (node (lf 5704491029) (lf 1062977070778040484) (lf 5704491029) (lf 5704491029)) (node (lf 417811) (lf 68726725247036) (lf 417811) (lf 417811)) (node (lf 468418346611163144) (lf 3252619) (lf 468418346611163144) (lf 468418346611163144)) (lf 1761367)) (node (node (lf 180244) (lf 7047274569) (lf 180244) (lf 180244)) (node (lf 499757) (lf 1153061709118423230) (lf 499757) (lf 499757)) (node (lf 7315497029) (lf 139651399532616) (lf 7315497029) (lf 7315497029)) (lf 119311374647496))) (node (node (node (lf 2617319431) (lf 8523620447) (lf 2617319431) (lf 2617319431)) (node (lf 1044931881714614408) (lf 1007715) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 55531042021381) (lf 3227943) (lf 55531042021381) (lf 55531042021381)) (node (lf 53331750412305) (lf 2080894) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 13490004101) (lf 1153045214564909264) (lf 13490004101) (lf 13490004101)) (node (lf 4228259887) (lf 8523833403) (lf 4228259887) (lf 4228259887)) (node (lf 12027664488512367419398) (lf 3260747) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 14295916691)) (node (node (lf 5704425477) (lf 495453140528414790) (lf 5704425477) (lf 5704425477)) (node (lf 4026941476) (lf 140754468831420) (lf 4026941476) (lf 4026941476)) (node (lf 8560262138234951729288) (lf 117657408552976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 51682885550102)) (node (node (lf 102265051635858) (lf 15638241481) (lf 102265051635858) (lf 102265051635858)) (node (lf 139100906021021) (lf 17249059040) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906480325) (lf 138552693194836) (lf 15906480325) (lf 15906480325)) (lf 6241869907)))) (node (node (node (node (lf 9798992004) (lf 53332555767885) (lf 9798992004) (lf 9798992004)) (node (lf 10805805200) (lf 139104127590573) (lf 10805805200) (lf 10805805200)) (node (lf 8523341883) (lf 3227907) (lf 8523341883) (lf 8523341883)) (node (lf 6375989319) (lf 1753174) (lf 6375989319) (lf 6375989319))) (node (node (lf 10134560903) (lf 8523604055) (lf 10134560903) (lf 10134560903)) (node (lf 3288703013) (lf 679987) (lf 3288703013) (lf 3288703013)) (node (lf 125908377215173) (lf 3309867) (lf 125908377215173) (lf 125908377215173)) (lf 123709085556881)) (node (node (lf 10134659219) (lf 6913040483) (lf 10134659219) (lf 10134659219)) (node (lf 11879702671) (lf 17114816699) (lf 11879702671) (lf 11879702671)) (node (lf 127008023044231) (lf 3318163) (lf 127008023044231) (lf 127008023044231)) (lf 46734747664404)) (node (node (lf 188435) (lf 1071984270166999206) (lf 188435) (lf 188435)) (node (lf 104465551376534) (lf 69826371108926) (lf 104465551376534) (lf 104465551376534)) (node (lf 1794255) (lf 139648446742556) (lf 1794255) (lf 1794255)) (lf 999917878962176150))) (node (node (node (lf 2483200005) (lf 105181121531399715726917660) (lf 2483200005) (lf 2483200005)) (node (lf 1315106069726666756) (lf 69826438291535) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 17114325179) (lf 3350935) (lf 17114325179) (lf 17114325179)) (node (lf 4058707078566841466894) (lf 1835104) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 1140924423) (lf 140202833862863) (lf 1140924423) (lf 1140924423)) (node (lf 7315234853) (lf 1728691) (lf 7315234853) (lf 7315234853)) (node (lf 125908377182341) (lf 3178821) (lf 125908377182341) (lf 125908377182341)) (lf 1728595)) (node (node (lf 172051) (lf 486445941139456068) (lf 172051) (lf 172051)) (node (lf 11879686289) (lf 68727664902236) (lf 11879686289) (lf 11879686289)) (node (lf 44535120453641) (lf 3211631) (lf 44535120453641) (lf 44535120453641)) (lf 972894631594852500)) (node (node (lf 5838659591) (lf 1908841) (lf 5838659591) (lf 5838659591)) (node (lf 499771) (lf 140203773386943) (lf 499771) (lf 499771)) (node (lf 6241787981) (lf 125357748158536) (lf 6241787981) (lf 6241787981)) (lf 119311441764553))) (node (node (node (lf 13221666949) (lf 6510338139) (lf 13221666949) (lf 13221666949)) (node (lf 1892519) (lf 140203773452463) (lf 1892519) (lf 1892519)) (node (lf 491568) (lf 3309861) (lf 491568) (lf 491568)) (node (lf 16040714439) (lf 139653278580836) (lf 16040714439) (lf 16040714439))) (node (node (lf 4899086345) (lf 6510329948) (lf 4899086345) (lf 4899086345)) (node (lf 15906349229) (lf 8389615707) (lf 15906349229) (lf 15906349229)) (node (lf 47833655336967) (lf 3162443) (lf 47833655336967) (lf 47833655336967)) (lf 5839151123)) (node (node (lf 172037) (lf 1044961022799544484) (lf 172037) (lf 172037)) (node (lf 1532083) (lf 140754468946156) (lf 1532083) (lf 1532083)) (node (lf 468418346611146760) (lf 3187075) (lf 468418346611146760) (lf 468418346611146760)) (lf 51682885648454)) (node (node (lf 1476558856) (lf 7047258185) (lf 1476558856) (lf 1476558856)) (node (lf 499741) (lf 1153061708313116862) (lf 499741) (lf 499741)) (node (lf 7315628109) (lf 117661971955796) (lf 7315628109) (lf 7315628109)) (lf 123159866687688))) (node (node (node (lf 4764803079) (lf 69825364451415) (lf 4764803079) (lf 4764803079)) (node (lf 163831125229612) (lf 1007699) (lf 163831125229612) (lf 163831125229612)) (node (lf 11953868503918762827780) (lf 3309863) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 53331750395977)) (node (node (lf 113261375774854) (lf 1013431976446263456) (lf 113261375774854) (lf 113261375774854)) (node (lf 7449485359) (lf 17114833147) (lf 7449485359) (lf 7449485359)) (node (lf 118211393167559) (lf 3293515) (lf 118211393167559) (lf 118211393167559)) (lf 14698602707)) (node (node (lf 117108525670547) (lf 495453140528414758) (lf 117108525670547) (lf 117108525670547)) (node (lf 4026941460) (lf 2089087) (lf 4026941460) (lf 4026941460)) (node (lf 8560262142083443769480) (lf 1179664) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 122610110881991)) (node (node (lf 1286173) (lf 1941613) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 17249042656) (lf 139100905906333) (lf 139100905906333)) (node (lf 1695823) (lf 139652204838996) (lf 1695823) (lf 1695823)) (lf 8255152219)))) (node (node (node (node (lf 1409359877) (lf 68725987057749) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 139104127393965) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 3252619) (lf 516143) (lf 516143)) (node (lf 5302181903) (lf 138552827412566) (lf 5302181903) (lf 5302181903))) (node (node (lf 11208417415) (lf 123710025195735) (lf 11208417415) (lf 11208417415)) (node (lf 4094042157) (lf 67076786634802) (lf 4094042157) (lf 4094042157)) (node (lf 117111478853765) (lf 3178801) (lf 117111478853765) (lf 117111478853765)) (lf 123709085524113)) (node (node (lf 10403094675) (lf 15504023779) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 2072701) (lf 16040583343) (lf 16040583343)) (node (lf 1035941177416278150) (lf 3178861) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 50583239688212)) (node (node (lf 5838659603) (lf 1044962122311188646) (lf 5838659603) (lf 5838659603)) (node (lf 12819341499) (lf 141304358887647) (lf 12819341499) (lf 12819341499)) (node (lf 14631420108) (lf 116561655005256) (lf 14631420108) (lf 14631420108)) (lf 972895731106496662))) (node (node (node (lf 4630814725) (lf 105181121517887267174711324) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 69826438291503) (lf 15369347237) (lf 15369347237)) (node (lf 17114325167) (lf 3178761) (lf 17114325167) (lf 17114325167)) (node (lf 14027448519) (lf 138553498501216) (lf 14027448519) (lf 14027448519))) (node (node (lf 4899020807) (lf 140202699612375) (lf 4899020807) (lf 4899020807)) (node (lf 7315365933) (lf 137454121795762) (lf 7315365933) (lf 7315365933)) (node (lf 1026932878649892996) (lf 3293509) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 6107603027)) (node (node (lf 5704425491) (lf 486445941139456036) (lf 5704425491) (lf 5704425491)) (node (lf 1466419) (lf 68727664902204) (lf 1466419) (lf 1466419)) (node (lf 468418346611163204) (lf 3244399) (lf 468418346611163204) (lf 468418346611163204)) (lf 117112082825364)) (node (node (lf 14429642899) (lf 7047274597) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 1153061709118554334) (lf 8389107771) (lf 8389107771)) (node (lf 7315529805) (lf 1638472) (lf 7315529805) (lf 7315529805)) (lf 123709622509769))) (node (node (node (lf 1105927) (lf 6510338135) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 131407076245678) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 3326245) (lf 1613893) (lf 1613893)) (node (lf 16040845519) (lf 1884262) (lf 16040845519) (lf 16040845519))) (node (node (lf 9740205138888510980100) (lf 6510329936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 8389615675) (lf 1433647) (lf 1433647)) (node (lf 56630687948871) (lf 3195211) (lf 56630687948871) (lf 56630687948871)) (lf 14430150867)) (node (node (lf 5704425477) (lf 1062977070777794724) (lf 5704425477) (lf 5704425477)) (node (lf 1466515) (lf 140754468946108) (lf 1466515) (lf 1466515)) (node (lf 119310502125765) (lf 3219847) (lf 119310502125765) (lf 119310502125765)) (lf 51682885648406)) (node (node (lf 180232) (lf 15638257893) (lf 180232) (lf 180232)) (node (lf 1024061) (lf 1148555359906676926) (lf 1024061) (lf 1024061)) (node (lf 14027432133) (lf 123159530176596) (lf 14027432133) (lf 14027432133)) (lf 123159866671304))) (node (node (node (lf 2617434119) (lf 6376087639) (lf 2617434119) (lf 2617434119)) (node (lf 1433773) (lf 1007667) (lf 1433773) (lf 1433773)) (node (lf 11953940561512800755716) (lf 3162411) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 53331750363153)) (node (node (lf 7674566190327676371080) (lf 1153045214564909216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228243495) (lf 16980599003) (lf 4228243495) (lf 4228243495)) (node (lf 127008023060679) (lf 3342667) (lf 127008023060679) (lf 127008023060679)) (lf 14430134419)) (node (node (lf 117108525670533) (lf 468430992672604198) (lf 117108525670533) (lf 117108525670533)) (node (lf 3355738132) (lf 69827176546398) (lf 3355738132) (lf 3355738132)) (node (lf 8560262142083443753096) (lf 116558702215196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 122610110881943)) (node (node (lf 103914654638235) (lf 1639370194458083372) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916332482716) (lf 3162371) (lf 103916332482716) (lf 103916332482716)) (node (lf 5436465223) (lf 123159664394326) (lf 5436465223) (lf 5436465223)) (lf 1126021967331868826)))))
set_option maxRecDepth 65536 in
private def p2429556 : Prog := (q (q (q (q (q (q (q (q (w 0x76a1cec29d05c5 0x16406e439f842e 0xe8e11881e28743 0xb521d2c03500ed) (w 0x49c0e643a7857a 0xe7e035839e8753 0xd221d5c24504b5 0xb5a1a4c34306a2)) (q (w 0x25413343ad857a 0xec609f81e6875f 0xb7a1d9c2b305bd 0x72214ec1d5053a) (w 0xacc17042df8246 0xede17c83ac876b 0xcf21dcc12303a1 0x2740b08325068a))) (q (q (w 0x61c0c5829c867b 0x62e0db81ca830f 0x28a14ec09504d1 0xae4171410d821a) (w 0xeee15f81fe8573 0x2721dec2a50389 0xe740eb4325864a 0xefe07b82d0873b)) (q (w 0xc121e0c10b0225 0x419183c386a6 0x41e18338878b 0xa0c12943c382c2) (w 0x3ec07e80a2878f 0x3f6186830a81f7 0xaba185c2a10499 0xacc166430d81aa)))) (q (q (q (w 0xf2607b8110859b 0x452162c2c50145 0x18c03b43cb81ee 0xc1c1828000879b) (w 0xc1e0318072860b 0x3721e2c3c50139 0x3dc02c83cf853e 0x81e10383bf877e)) (q (w 0x582191c3230139 0xac03c43398672 0xf461de80de8057 0x1021e9c05901bd) (w 0xbfc0004041807a 0xaf417842ff8602 0x95609682548603 0x3721eac05500f1))) (q (q (w 0x12c0e743d7819e 0xf6e0db81e487b3 0x96a1eec0f7059d 0x99a1efc1d90542) (w 0xa5405143e1848e 0x6f411381e287c7 0x1bc0df81e687cb 0xf9e122825c837f)) (q (w 0xcf20cac1950531 0x992147c28d051e 0x68c1214299848e 0xf6e0f583da87d3) (w 0x43207ec0fd0001 0xa2c178410d821e 0xfb6122825e87d7 0x20c3c221030d))))) (q (q (q (q (w 0xc0c00043098612 0xc0e18f809c8003 0x58204ec3210139 0xcdc0b0431f866a) (w 0xcd619d81608643 0xc0a0b0c33f02c1 0xd5418f430386aa 0xc4e1ab8312863f)) (q (w 0x272000c3570001 0xd5c190409d86ae 0xc6e1a9831a8643 0xcba19ac3510669) (w 0xd14199432f868a 0xc261a283088667 0x37a18bc32b062d 0x3441e2432b8546))) (q (q (w 0x2d416b433781a6 0x44219fc2890677 0xd4607a83458216 0x6d409ac1350609) (w 0xe5a1a9c1d703b6 0xcfc16a435584de 0x6c40d783c2867f 0xf161de80dc86af)) (q (w 0xae21f7c2bd05e5 0x85411a42138426 0x1ca100c2010573 0xe8a1f8c04f00ca) (w 0xadc16843a3827a 0x2ec05e82e0856f 0x2ec05e82e487e7 0xfde09f81e287eb)))) (q (q (q (w 0x97a15bc0ef056d 0x62412d43f98042 0x7c1fc4189830a 0xfe6122824c803f) (w 0x41608282bb05c5 0x73a15dc245003d 0x3ac08842e3836e 0x3bc081811087f7)) (q (w 0x5560cf815481df 0xec60db81ed0761 0x44a1fec1070225 0x1c40f341098212) (w 0x6dc0f443ff8282 0xb0616082d88803 0xfde0f681b707ed 0x7a2201c13f02b9))) (q (q (w 0xaa413344058262 0x4f40b342a983d2 0x31e0638296827b 0xb9610d810b05c9) (w 0x8da0aac03502a9 0x101e0cc814f030a 0x4ba064c0c907f9 0x62411b412f82f6)) (q (w 0x60c0bf825a8313 0x86411b417f8312 0xbfc196811e8313 0xff60db81e68433) (w 0x1026033806d01f9 0xd4e19c816106a6 0x7220c3c1870319 0x62a0c6c1f1024a)))))) (q (q (q (q (q (w 0x1c41fe418b83d6 0x72400a81ca87fb 0x103602880728817 0x49e02f812703a1) (w 0x7920e6c1250399 0xa22014c1e30052 0x31c179417b82f6 0x7b416f40c785de)) (q (w 0x6ec0e542df836e 0xbbe11383ba8377 0x7920a3c14703c5 0xbe41d341e5837a) (w 0x97c06080928777 0x3ec160440f84b6 0x6f417742c18146 0x6840d18166837b))) (q (q (w 0x68e13983968343 0x28a177c10d0601 0xb5c16a80b501ce 0xcde19b80dc8823) (w 0xb4a209c06b03ad 0xb4e07c80db015a 0x1ac112810b0739 0x25e04b8298844b)) (q (w 0x7360db81ed0399 0x98e157826303d1 0x73a14cc173029d 0x644121439d824a) (w 0x10560b6820e8323 0xaea1f6c26f07d9 0x22c06f441784de 0x6d403381d88833)))) (q (q (q (w 0x9d41b741b58266 0xa5413442758726 0xf8e1f1826a8837 0x8fa0cfc19f06dd) (w 0x8ac0f441918322 0xf9609f83e4883b 0x87e035821f03ad 0x1da1d0c0d10741)) (q (w 0x5b411a441f80d6 0x66419e4421846e 0xcd619a83428847 0xc740494343882a) (w 0x11c0ff44158612 0xdc17f830e884b 0xc8c18d8092806f 0xc7c1a0820a861f))) (q (q (w 0xc6e03580728417 0x28604f80a101fd 0x121a0c05900e9 0x102a00ac015008e) (w 0x1641e24427836e 0x40403180e48853 0xb3e15982ce8857 0x164216c1190389)) (q (w 0x10c606880da885f 0x10ce02c81190789 0x75221ac0f70689 0x75609981b3043a) (w 0xcc01780010651 0x81411c421d8196 0xa6e14d825c840b 0x97221bc1830679))))) (q (q (q (q (w 0xcf221cc0bf0186 0x7620cdc0c90336 0x76620480fd0272 0x3820fec1fd054d) (w 0xc6a044c0f30112 0x26413342a780b2 0x102607884308133 0x10c608181070645)) (q (w 0x70c0e281710431 0xa1408683ee8433 0xe3221dc2bd05aa 0xa7c06d443d85f2) (w 0x3b4079832481b7 0x11061228250887f 0xeb617c80fb0759 0x1032016c02d00ed))) (q (q (w 0x914207444380d6 0x111e17c8398888b 0x13e027805701f9 0x23207ec0a50229) (w 0x37e06f80dd0156 0x9920a7c16d029d 0x43c2084195832a 0x10460368308821f)) (q (w 0xf7220fc035083d 0xf121e7c0f7079e 0x92c0e2400f801e 0xf1618284308497) (w 0xf0e09c81370785 0xfba224c00901c1 0x65e15e82f1032e 0x8620cac19504cd)))) (q (q (q (w 0xa54177421981a6 0xa5e14b830084cf 0xa5a0bcc179067d 0x39c07f4197832e) (w 0x3fe0bc82d481cf 0xf9204bc295012d 0x7ac213417983de 0x6ce0d9821e852b)) (q (w 0xe4a10fc2170825 0x8a40b3429786aa 0x384045833685ab 0x1740dd42f18112) (w 0xaf419d83a68377 0x1cc21581108603 0x26a19dc0f507ae 0x99a04dc0b30162))) (q (q (w 0x2c617c83ad0602 0x106403980670821 0x2ce005825080cf 0x382128c0d101b9) (w 0x75a07ec0f301fa 0x4a40b341d7835a 0x48619681208253 0xe320b5c16b02a1)) (q (w 0x8941cd83630162 0xe6a058c31b00a2 0x1441b14267844a 0x72c0d6821e865b) (w 0x8cc0e9814903ea 0x7d618d80b10096 0x3ec16c809b0511 0xe740ab81230836))))))) (q (q (q (q (q (q (w 0x9e415e81cf0396 0x26e0e781cb02b2 0xdbc04d821703ad 0x7d4025809500d6) (w 0x99c18d80b1065a 0x59a04dc2a706f2 0x442058c1770326 0x68c1b740fb81ea)) (q (w 0x116022806082af 0x5fa08ec1730239 0xcd41074159848a 0xe7c09b834282e7) (w 0x120bbc4430366 0x5da01cc0390076 0xa9c11b82350842 0x22c0594177858e))) (q (q (w 0x5dc1cb408b87aa 0xcea059c2170136 0x11c030417780a2 0x5fe2248078808f) (w 0xf9c1d581390829 0x34c02680668327 0x19c045819280cf 0xeac09c8093063a)) (q (w 0x19e122843907ce 0xfaa045c0b30719 0x4041cd8067087a 0xa5c059839b057a) (w 0xe6c1fd83b680cf 0xf7a033c0670116 0x13402a828b0786 0x1ac18d81b305de)))) (q (q (q (w 0xedc1dd80b505f2 0x5a4059838b072a 0xeec1db80b50512 0x2cc033838b072a) (w 0xb52033c225052e 0x10ec14180b3845a 0x22c1cd83bb05f2 0x57a033c22500ce)) (q (w 0x19c1cb408b8342 0xbb413440678136 0x7ac0f141398552 0x9f41ee415f836e) (w 0x3a403f807a8327 0x6aa024c2d70092 0x3fa03dc16302ca 0x6e415f807b031a))) (q (q (w 0x46413883f880f7 0x1fc0de838481d3 0x21415382bf05ae 0x21611f823b034e) (w 0x3fe01a805900f1 0xc1407d80fd0861 0x1e41f88033005e 0xa9c1b4836100a6)) (q (w 0x12602481e480a7 0x6ac0418053037a 0xafc0b18165010a 0x122029c23f0476) (w 0x1260de823f057e 0xd641ba841f06cd 0x110c1af408580f6 0x11c0ff40fb86ea))))) (q (q (q (q (w 0x3ec0dc81cb0816 0x8ec15f80850106 0x11e0248053047e 0x11c0d3807b06f1) (w 0xc2a023c0530476 0x3ac16d81c504fa 0x1bc00240498852 0x1c039405380e2)) (q (w 0xaf417d400780ee 0x72a038c2db05b2 0x7412f407b855a 0x21620b80770036) (w 0x21c14f819304ad 0x21e07b80e101ba 0xcf207dc171029d 0x6c40e1414f830a))) (q (q (w 0xbf415e82f682c7 0xb2406e418585ea 0x8ac1ed4193853e 0x69e00d80748347) (w 0x11a0d5c09504d5 0x134000404785f2 0x6741048238837b 0x2bc05481148387)) (q (w 0x1b401680ca8153 0xc9404e83090652 0xb608a81110176 0xff2036c22703c9) (w 0xbc18240af828a 0x8c18741cf8066 0x75e0a281e68047 0x7fa0f3c2150679)))) (q (q (q (w 0x31a00ac1c9002a 0x4b417140c78586 0x726041823c825b 0x6f20c4c1990311) (w 0x1a41e241bd80aa 0x1a418241f580ca 0x40c181420980ca 0x51404c4103820e)) (q (w 0x8dc10184228133 0x982107c421046a 0x5bc14c40938126 0x11a0b7c0fb059a) (w 0x5b41a140478452 0x216137808482db 0xf2024c0590091 0xf6021803f018a))) (q (q (w 0xfe15a81f905a1 0xa2021c19d0409 0x19c1c140298456 0x60c0c083b2818b) (w 0x2fc06182608303 0x30e0dc818c817f 0xe7a0c1c26f07f1 0x5ac0a9418d8266)) (q (w 0xd341a78321039e 0x4fc09c41538522 0x5ae06b80e48273 0xc320cec1e101c9) (w 0xc3a051c0a3058a 0x21612283e7010a 0x1e403b8069009d 0xfc40b08339039e)))))) (q (q (q (q (q (w 0x13e10080430312 0x44c05c80bd04c1 0x1ac0ed41e1817e 0x8060f0830283b7) (w 0x10da063c165018d 0x4142108237014e 0xd1417283f50426 0x12053c10b0226)) (q (w 0xa9c1bd410583ae 0x8bc063410b870e 0x17602e8004818f 0x17c1d4411380be) (w 0x75e11781e482cb 0x1bc0df806d0279 0x7c41dc406d83de 0xb3c05680e080df))) (q (q (w 0x19c1bf40f981f2 0x79607683a0837f 0x8161cc820706f1 0x1220d2c1a50485) (w 0x14c08240498232 0xdc404d8368820b 0x9a4058815c8427 0x96012802702b6)) (q (w 0x482013c0830349 0x64416a40b1863e 0x21a013c027047e 0x30c0454087822e) (w 0x540e5408b824a 0x92c1e94015857e 0x30e02c82a30542 0x4ea053c21b014d)))) (q (q (q (w 0x80c11a412182fa 0x57602880fc824b 0x4541ee80a501b5 0x1062052c0f30152) (w 0xf42054c11b077a 0x382004c00b0012 0xa72005c05b001e 0x100a007c1430526)) (q (w 0x7b41d140db83de 0x49c02e40f3836e 0x1b616f806c80bb 0x140db81ef0815) (w 0x1b40f781b707fe 0xf740ba827e80db 0x10ba08dc0f705a2 0x6e40b3417d86ae))) (q (q (w 0xaf4174810e8323 0x6960768250821f 0x10a20dcc14d03c1 0x21e07b8059010e) (w 0x2e61f980b90535 0x71a02dc05b0151 0x28416b40a98596 0xe62050c2bd032e)) (q (w 0x8840c341978796 0x79a0c0c181051a 0xe220c3c20f0312 0x4f20f3c37d054e) (w 0x5040db82df002a 0x57405d8336802b 0x1cc08a80190222 0x4f602880f500f2))))) (q (q (q (q (w 0xd62093c1f1024d 0xd820a0c35b054e 0x8c40b3415d80ce 0xfc09241ef845e) (w 0x6cc0038352807f 0x9a003c06b042e 0x2f405c40278106 0x2e609b81808107)) (q (w 0xae2004c0570011 0x2a421940578406 0x2a602c811901d2 0x312003c189000d) (w 0x86204dc1d30136 0x5c408f40bd854a 0xcbc0d88163038a 0x37c188831505fe))) (q (q (w 0x1cc0048019017a 0x6c1a040bd80f2 0x3b417840c5882e 0xeac06080c5061e) (w 0xc42060c08907da 0x37406f80ab0402 0x37a055c2a30656 0x6189800101a6)) (q (w 0x418c80ab081d 0xcc01781e50182 0x4f2000c05900f2 0x2ae02880f502fe) (w 0x102406e800d0119 0xc4c04e80f101a2 0xf1c04782c0801b 0x8403a40c18506)))) (q (q (q (w 0x7341bb401d803a 0x952010c04b00b2 0x24613b82470122 0x73a068c0f104a1) (w 0x10e40a740dd836a 0xa3c17083ab0766 0x51a074c2b3048a 0x1ea014c22b0052)) (q (w 0x94a030c0d700c2 0xdba03dc285011e 0x23e1c68379009e 0x2940778107030d) (w 0x7ec0fe40ed8792 0xc840ac800c81e3 0xfc05d80cb0652 0x3dc1e483cb014a))) (q (q (w 0x7140d6841c801b 0x1e4039814b00c6 0x55c00080590262 0x9a000c397011e) (w 0x2ac0ae402785f2 0x42c07f8141004e 0x6047800103e6 0x23418b834b0235)) (q (w 0xf3c0c980e1015a 0x3dc0058059077e 0xdbc00083970152 0x21408d400186f2) (w 0xbd41a382b10516 0x2ec080810305e6 0x3dc07783cb0222 0x78411181528017)))))))) (q (q (q (q (q (q (w 0x1ac0ed81b307be 0x9e0da813304e6 0x82401b80c90645 0x2401bc3f100d2) (w 0x1cc02c80fd03ca 0x52401fc05900f2 0xe12000c3790002 0x3041b1406b854e)) (q (w 0x75c0bb8167040a 0x25c02c807300c6 0x91c04a8277001e 0xab40ce400f8002) (w 0x91c03d810d0146 0x25413b83e1012e 0x3c043838e80f7 0x7dc000827700f6))) (q (q (w 0x464203817c801f 0x641b783930086 0x16403c80730012 0x261c6800f04ea) (w 0xe34103804f0425 0xe62004c0010012 0x403d8277010e 0x111c0248398801f)) (q (w 0x9d41c9843301ee 0x1ca004c009001e 0x16c0448079006e 0x1640f2800906da) (w 0x261538385001e 0x164183813901c9 0x9e404a83af0556 0x1ac0008009027e)))) (q (q (q (w 0x2cc120400186f2 0xbe402383e90342 0x3e0e181868013 0x4c40a683cd0801) (w 0xd601a821c8033 0xb7c0f7801503c5 0x59a00ac1ed036e 0x101407d403785be)) (q (w 0x1f402f817300a6 0x14a021c1b70382 0x60c0f48393025a 0x5c407d81750262) (w 0x8e40fc81730086 0xd8c0db81c1046e 0xc2421f83368087 0x1e403480650066))) (q (q (w 0x24a019c0fd00e6 0x6f41a783190522 0x45c0a8802f039e 0xcc025804d05c6) (w 0x624021801903c2 0xdbc055800105ba 0x660ab82c7072e 0xe5c1cc80a50015)) (q (w 0x2e0ab801905fa 0xabc12280cf01e1 0x1e40dc80328033 0x92400c8392805f) (w 0x5b401783d90252 0xe5c1b781990156 0x6dc0e082c7057a 0x8d411782310002))))) (q (q (q (q (w 0x660ab8211046e 0x641cb800d0731 0x8442108237033e 0x2e1c681570016) (w 0x3cc17e80c7006d 0x2e000800b002a 0x10341ae81c906c5 0x68c031836f074a)) (q (w 0x6dc014815f031e 0x36005800103d6 0x4006806d0015 0x51406b8004801b) (w 0x25402981e901ca 0x61407181e8802b 0x59a014c2930286 0x4bc14382e3084a))) (q (q (w 0x44400280eb00e2 0x7a4080810d028a 0xfdc0db8053002a 0x4006807b057a) (w 0x27c0668040805f 0xf403f807102f6 0x59c0d4835d03fe 0x4ac009801102aa)) (q (w 0xc02f82e3022e 0xbc15e807b06c6 0xe341b7839902ee 0x3404a83f7036e) (w 0x29400740038002 0x65c1e480bb01de 0x400683f706de 0xa007c38d058e)))) (q (q (q (w 0x340db800f0052 0xa5402940038002 0xe00180010346 0x1417580d704c5) (w 0x14c00a809904ca 0x9b413a8091048e 0xfdc0db80950006 0x1da001c001001a)) (q (w 0x15402681f5006a 0x44405d8033014a 0xc02006c0f70796 0x3540d583e305ce) (w 0x7740ef80e50556 0x184072400f821e 0x102c057811300a6 0x2c04a800f0396))) (q (q (w 0x8ac00081b7021e 0x3b2008c3990006 0x8c4117816702d2 0x8ac1c680030022) (w 0xc9c06540118006 0x45408881070206 0x3dc07780a50336 0x254007401380ae)) (q (w 0x8dc00983710032 0x8bc0b381690422 0x3e00880030462 0x254029816b0209) (w 0xdc400c810f0816 0x8440db82370026 0x8c4117816702d2 0x3c00880030002)))))) (q (q (q (q (q (w 0x18c1d8800a801f 0x8ac0e8804b00e6 0x8bc0b3812303da 0x4e00080030462) (w 0xec0e5805d0089 0x4fc1d8815b004a 0x5609181ed036e 0x52007c013001d)) (q (w 0x8bc0b3800b04f2 0x44007836b0462 0xe00080030456 0x2e1c680a70735) (w 0xc1c281c3000d 0xe1404d83990016 0xe12003c00b0006 0x1c0058003031a))) (q (q (w 0x8c12e4007871a 0x4d40a8400b84b6 0xca007c0b10672 0x9dc04a8195016e) (w 0x412008c003048e 0x7ac0db82950376 0x8341a482808027 0x6bc0e3824d02ea)) (q (w 0xde421681190186 0x441c980890026 0x2ac1b183970466 0x62c1bc4011800e) (w 0x660258059002b 0x3f403c83f10069 0x6541bc80b70782 0x9d412380950026)))) (q (q (q (w 0xd8c00c801104da 0xe5c00381490156 0xe6c21a80030736 0x341cc40118006) (w 0x36008838500ce 0x641e080830065 0xe14001839b04e6 0xed2008c00d000e)) (q (w 0x3e4147833d017e 0x9cc05c81d502de 0x3a2009c0d10266 0x3c15282b705a6) (w 0x14406e81d90416 0x4c19c816100aa 0x9cc05c81d502de 0xe6401381b50266))) (q (q (w 0x8cc0088067054e 0x12003c00d000e 0x20c084400d8376 0x68401580da801f) (w 0xe3413c801902f2 0x29c1cb836f070a 0xc1cd4011800e 0x460088013870a)) (q (w 0x661b7806d06f1 0x46008809b0731 0x7b40b283ff0019 0xfc1be400d836e) (w 0xdcc0558365001a 0x360038003014e 0x79a011c0670709 0x3401140018002))))) (q (q (q (q (w 0x7406283ec801b 0x32c1e0402580b2 0x4ea013c0790062 0x2e005840f051a) (w 0x69404e8329004d 0x7c0d3825e804f 0xa8c0698309003a 0xc0c188802701be)) (q (w 0x7e07e81a5064a 0xc6419283330015 0x841c5400b813a 0x7c025801506d6) (w 0x1d400d83ec802b 0x22400582bb003a 0x6e12281d3034a 0xcbc220811d049d))) (q (q (w 0xd14122843f01b2 0x3400a801b00aa 0x2a00ac0070022 0x914012800b8112) (w 0x16400dc1e5003e 0x1c0e9800f002a 0x9ec04540158022 0x694005401d83e2)) (q (w 0x484222400b848a 0xee418c83310322 0x2c02581bd0396 0x1400b801d0702) (w 0x7c40dd81270072 0xda41a8837506c2 0x160078225037e 0xa9c02c800f0035)))) (q (q (q (w 0x440068015000a 0x641c64005800e 0x2f2005c007001a 0x9bc003800b00b2) (w 0x160118011000a 0xdf2005c06706d1 0xc1b9839100da 0x20407380a08007)) (q (w 0x68411d80b300de 0x11c17c8009016a 0x7c41c483bb076e 0x40df800b00ce) (w 0x1412c803f0006 0xe640088007001a 0x3bc052802c8003 0xc6c026805501ee))) (w 0x10d400940038002 0x30002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2429556 : (runProg 5 (evenMask 217) (s2429556,get4 s2429556 0) p2429556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h20 h27 h28 h32 h44 h56 h58 h59 h64 h79 h92 h110 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u84 := (R (R (R Z4030 u20 20) u56 56) u120 120)
  have u91 := (R (R (R Z4061 u27 27) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u90 := (R u92 (R u91 (R u84 Z1422 84) 91) 92)
  have u124 := (R u92 (R u91 (R u84 Z1429 84) 91) 92)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z4046 u56 56) u90 90) u120 120)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have good : Claims4 f s2429556 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2330,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z709,(R (R Z2777 u53 53) u56 56),Z709,Z709⟩,⟨Z1553,Z3318,Z1553,Z1553⟩,⟨(R u37 Z1960 37),Z4125,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u1 Z103 1),Z2399,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1066 85),(R u57 Z2926 57),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R Z1737 u33 33),Z3519,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2042⟩,⟨⟨Z402,Z2486,Z402,Z402⟩,⟨(R u21 Z1142 21),(R u121 Z3138 121),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1800,Z3742,Z1800,Z1800⟩,Z2117⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z2619 u59 59) u179 179),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3951,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,Z2211⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2343,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z901 26),(R (R Z2802 u117 117) u120 120),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u32 Z1562 32),Z3325,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u37 Z1972 37),Z4132,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u65 Z129 65),Z2411,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1080 21),(R u121 Z2942 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1755,Z3546,Z1755,Z1755⟩,(R Z2058 u120 120)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1190 32),Z3168,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1818,Z3814,Z1818,Z1818⟩,(R (R Z2164 u110 110) u122 122)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z2645 u123 123),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u85 Z1481 85),Z3247,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z1905,Z4104,Z1905,Z1905⟩,(R Z2222 u123 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2382,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z925 84),(R (R Z2830 u53 53) u56 56),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z3488,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160)⟩,⟨(R u101 Z1986 101),Z4140,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u12 Z152 12),Z2425,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u85 Z1106 85),Z3105,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1765,Z3644,Z1765,Z1765⟩,(R u57 Z2074 57)⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z2565 u58 58) u178 178),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z1842 u44 44) u164 164),Z3823,(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u91 Z558 91),Z2650,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u26 Z1507 26),(R Z3259 u123 123),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u37 Z1910 37),Z4112,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2260⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u15 Z2391 15),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z982 91),(R (R Z2856 u117 117) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,Z3500,Z1726,Z1726⟩,⟨Z2016,(R (R Z4163 u56 56) u120 120),Z2016,Z2016⟩⟩,⟨⟨(R u84 Z177 84),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u21 Z1130 21),(R u57 Z3117 57),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1785,Z3665,Z1785,Z1785⟩,(R u121 Z2096 121)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z2594,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u26 Z1305 26),(R (R Z3209 u110 110) u122 122),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z1859,Z3907,Z1859,Z1859⟩,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u84 Z2683 84),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u26 Z1518 26),Z3293,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u101 Z1934 101),(R (R Z4120 u56 56) u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2332,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z818,Z2796,Z818,Z818⟩,⟨(R u32 (R u15 Z1556 15) 32),Z3319,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u37 Z1961 37),Z4126,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u1 Z104 1),(R u15 Z2400 15),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2927 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1749,Z3521,Z1749,Z1749⟩,Z2048⟩,⟨⟨Z405,(R Z2487 u110 110),Z405,Z405⟩,⟨(R u21 Z1144 21),(R u121 Z3143 121),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1808,Z3746,Z1808,Z1808⟩,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨Z512,Z2632,Z512,Z512⟩,⟨(R u92 (R u91 Z1373 91) 92),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨(R u101 Z1891 101),(R (R Z3957 u56 56) u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2217 u123 123)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2351,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z903 26),Z2806,(R u26 Z903 26),(R u26 Z903 26)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z3327,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u37 Z1974 37),Z4133,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨Z141,Z2414,Z141,Z141⟩,⟨(R u21 Z1081 21),(R u121 Z2943 121),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1756,Z3613,Z1756,Z1756⟩,(R Z2060 u120 120)⟩,⟨⟨Z459,Z2551,Z459,Z459⟩,⟨(R (R Z1205 u20 20) u56 56),Z3178,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1822,Z3817,Z1822,Z1822⟩,(R (R Z2166 u110 110) u122 122)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z2646 u123 123),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1500,Z3252,Z1500,Z1500⟩,⟨(R u37 Z1906 37),Z4105,(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2250⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2385,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),Z2849,(R (R (R Z957 u17 17) u20 20) u27 27),(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z3489,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160)⟩,⟨(R u101 Z1987 101),(R (R Z4144 u56 56) u120 120),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R u12 Z156 12),Z2435,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u85 Z1109 85),(R u57 Z3106 57),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1773,Z3649,Z1773,Z1773⟩,(R u57 Z2076 57)⟩,⟨⟨(R u12 Z472 12),(R Z2589 u122 122),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z1843 u44 44) u164 164),Z3854,(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩,Z2170⟩,⟨⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u60 Z2655 60),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z3260 u123 123),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u37 Z1911 37),Z4113,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R (R Z2273 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u15 Z2392 15),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1038 84),(R u57 Z2923 57),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1732,Z3501,Z1732,Z1732⟩,⟨Z2020,(R (R Z4164 u56 56) u120 120),Z2020,Z2020⟩⟩,⟨⟨(R u84 Z183 84),(R Z2482 u110 110),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u21 Z1131 21),(R u57 Z3118 57),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R Z1787 u33 33),Z3666,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u121 Z2100 121)⟩,⟨⟨(R u26 Z479 26),(R (R Z2615 u59 59) u179 179),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R Z3210 u110 110) u122 122),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩,⟨Z1868,Z3908,Z1868,Z1868⟩,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R u84 Z2689 84),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,⟨Z1536,(R (R (R Z3315 u96 96) u120 120) u124 124),Z1536,Z1536⟩,⟨(R u101 Z1937 101),Z4122,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u37 Z2281 37)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2340,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z2797,(R (R (R Z824 u76 76) u79 79) u96 96),(R (R (R Z824 u76 76) u79 79) u96 96)⟩,⟨(R u32 Z1557 32),Z3321,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u37 Z1969 37),(R (R Z4129 u56 56) u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u65 Z116 65),(R u15 Z2401 15),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1077 21),(R u57 Z2928 57),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1752,Z3524,Z1752,Z1752⟩,Z2052⟩,⟨⟨(R u65 Z434 65),(R u57 Z2490 57),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1158 85),(R u121 Z3144 121),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1811,Z3756,Z1811,Z1811⟩,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z2642 u123 123),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u101 Z1895 101),Z3960,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2219 u123 123)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2353,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z2823,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u91 Z1592 91),Z3328,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z1983 u167 167),(R (R Z4137 u56 56) u120 120),(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨(R u12 Z146 12),Z2416,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u21 Z1083 21),(R u121 Z2944 121),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1758,Z3632,Z1758,Z1758⟩,Z2064⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R (R Z2562 u58 58) u178 178),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨(R u84 Z1220 84),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1825,Z3820,Z1825,Z1825⟩,(R Z2167 u122 122)⟩,⟨⟨(R u12 Z521 12),Z2647,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z3257,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u37 Z1907 37),Z4106,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2251⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u15 Z2386 15),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 (R u84 Z971 84) 91),Z2850,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z3495,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160)⟩,⟨(R u101 Z1996 101),Z4147,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u12 Z159 12),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u85 Z1111 85),(R u57 Z3111 57),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1774,Z3661,Z1774,Z1774⟩,(R u57 Z2080 57)⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R Z2591 u122 122),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z3205 u110 110) u122 122),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z1844 u44 44) u164 164),Z3866,(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u60 Z2661 60),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z3262 u123 123),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u37 Z1913 37),Z4114,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R (R Z2274 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2394,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2924 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1734 u33 33),Z3505,(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2022⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z2483 u110 110),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨(R u21 Z1133 21),(R u121 Z3132 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1796,Z3668,Z1796,Z1796⟩,(R u121 Z2102 121)⟩,⟨⟨Z492,(R (R Z2616 u59 59) u179 179),Z492,Z492⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z3211,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩,⟨Z1869,(R (R Z3914 u56 56) u120 120),Z1869,Z1869⟩,Z2201⟩,⟨⟨Z671,Z2753,Z671,Z671⟩,⟨Z1546,(R (R (R Z3316 u96 96) u120 120) u124 124),Z1546,Z1546⟩,⟨Z1958,Z4123,Z1958,Z1958⟩,(R u37 Z2284 37)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2341,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z2799,Z883,Z883⟩,⟨(R u32 (R u15 Z1561 15) 32),Z3322,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u37 Z1971 37),Z4131,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u65 Z128 65),Z2409,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1078 21),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1753,Z3545,Z1753,Z1753⟩,Z2055⟩,⟨⟨(R u65 Z437 65),(R u121 Z2516 121),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1170 85),Z3158,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R Z1814 u97 97),Z3810,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u12 Z516 12),(R Z2644 u123 123),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u85 Z1475 85),Z3245,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z4103,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,(R Z2220 u123 123)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2354,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z922 84),Z2824,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u91 Z1597 91),Z3351,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z1985 101),Z4139,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u12 Z150 12),Z2420,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u21 Z1085 21),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1761 u97 97),Z3639,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u57 Z2070 57)⟩,⟨⟨(R u12 Z463 12),(R (R Z2563 u58 58) u178 178),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1235,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1235,Z1235⟩,⟨(R (R Z1839 u44 44) u164 164),Z3821,(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩,(R (R Z2168 u110 110) u122 122)⟩,⟨⟨(R u91 Z554 91),(R u60 Z2649 60),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u32 Z1504 32),(R Z3258 u123 123),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u37 Z1908 37),(R (R Z4110 u56 56) u120 120),(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2254⟩⟩,⟨⟨⟨Z88,(R u15 Z2389 15),Z88,Z88⟩,⟨(R u91 Z980 91),(R (R Z2855 u117 117) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z3496,Z1712,Z1712⟩,⟨(R u101 Z1998 101),(R (R Z4150 u56 56) u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1129,(R u57 Z3112 57),Z1129,Z1129⟩,⟨Z1782,Z3663,Z1782,Z1782⟩,(R u121 Z2093 121)⟩,⟨⟨(R u12 Z474 12),(R Z2593 u122 122),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z3207 u110 110) u122 122),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1846,Z3868,Z1846,Z1846⟩,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u84 Z2677 84),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z3263 u123 123),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u101 Z1932 101),Z4115,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R Z2275 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u15 Z2395 15),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1060 85),(R u57 Z2925 57),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1735 u33 33),Z3517,(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2029⟩,⟨⟨Z401,(R Z2484 u110 110),Z401,Z401⟩,⟨(R u21 Z1140 21),(R u121 Z3137 121),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1799,Z3670,Z1799,Z1799⟩,(R u121 Z2106 121)⟩,⟨⟨Z503,(R (R Z2618 u59 59) u179 179),Z503,Z503⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z1870,Z3950,Z1870,Z1870⟩,Z2203⟩,⟨⟨Z700,(R (R Z2776 u53 53) u56 56),Z700,Z700⟩,⟨(R (R Z1547 u90 90) u96 96),Z3317,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u37 Z1959 37),Z4124,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2325 u110 110)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2429556 ok2429556)
