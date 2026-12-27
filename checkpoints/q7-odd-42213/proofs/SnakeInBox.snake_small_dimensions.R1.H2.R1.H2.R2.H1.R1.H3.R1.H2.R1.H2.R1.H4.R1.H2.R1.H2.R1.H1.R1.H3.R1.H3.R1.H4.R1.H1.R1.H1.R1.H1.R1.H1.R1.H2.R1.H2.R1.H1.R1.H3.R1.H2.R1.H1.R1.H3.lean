import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2661548 : Store4 := (node (node (node (node (node (lf 57349) (lf 125907571875973) (lf 69826438291535) (lf 17046683715)) (node (lf 6241624085) (lf 14966989007) (lf 8523833403) (lf 6241624085)) (node (lf 3288703013) (lf 8389369933) (lf 3227941) (lf 3288703013)) (node (lf 4228341811) (lf 128108608413863) (lf 16643981336) (lf 4228341811))) (node (node (lf 13221666949) (lf 44535120453641) (lf 9372022478413690945710) (lf 16107044950)) (node (lf 15100813457) (lf 53331750363153) (lf 1153060609606910172) (lf 15100813457)) (node (lf 4228243495) (lf 12913288357932669026382) (lf 3178821) (lf 4228243495)) (node (lf 499765) (lf 136905372803301) (lf 1925283) (lf 499765))) (node (node (lf 9887797121270329483268) (lf 1679555) (lf 132507057856689) (lf 15435915366)) (node (lf 99517145063557) (lf 8855446076609906966672) (lf 1153061709118423230) (lf 99517145063557)) (node (lf 132503030849681) (lf 141302345474257) (lf 3342687) (lf 132503030849681)) (node (lf 1564859) (lf 876643) (lf 16644374648) (lf 1564859))) (node (node (lf 3556974613) (lf 14832771277) (lf 2056371) (lf 139654620758136)) (node (lf 128104984289447) (lf 1794139) (lf 1157564758855909600) (lf 128104984289447)) (node (lf 103915996995733) (lf 486444291670442020) (lf 126453501706256) (lf 103915996995733)) (node (lf 565315) (lf 110016824868412175078228012) (lf 13422362691) (lf 565315)))) (node (node (node (lf 13020446852) (lf 8412634141899923931268) (lf 110621361574202983892762670) (lf 126457259802696)) (node (lf 414364153214566412) (lf 16040845519) (lf 17114816731) (lf 414364153214566412)) (node (lf 7315234853) (lf 15101305037) (lf 3260711) (lf 7315234853)) (node (lf 12819341499) (lf 1071984270166769830) (lf 1376419) (lf 12819341499))) (node (node (lf 4764803079) (lf 43985364631560) (lf 62129856716849) (lf 126458870415456)) (node (lf 417827) (lf 101553901283135817486237712) (lf 1153060608667254972) (lf 417827)) (node (lf 12819243183) (lf 140202833862863) (lf 3162443) (lf 12819243183)) (node (lf 1024061) (lf 136904835899561) (lf 17046986878) (lf 1024061))) (node (node (lf 26939175837705) (lf 1925327) (lf 9445818464107209818288) (lf 138553901154406)) (node (lf 125906229436549) (lf 1794259) (lf 141304359002353) (lf 125906229436549)) (node (lf 1080961229026328744) (lf 9445746397716005126304) (lf 3211631) (lf 1080961229026328744)) (node (lf 17114325167) (lf 1925347) (lf 13087703092) (lf 17114325167))) (node (node (lf 12080816260) (lf 15906611405) (lf 137454121795762) (lf 12080816260)) (node (lf 8560118005452542083208) (lf 6376087635) (lf 3195139) (lf 8560118005452542083208)) (node (lf 846777897163571364) (lf 1062977070778040484) (lf 1376280) (lf 846777897163571364)) (node (lf 1614019) (lf 139104396091597) (lf 15033172035) (lf 1614019)))) (node (node (node (lf 4630585349) (lf 56630687899719) (lf 140203907735759) (lf 136352864600136)) (node (lf 1318945) (lf 62128917192783) (lf 68727732019261) (lf 1318945)) (node (lf 11879686285) (lf 1826911) (lf 3244331) (lf 11879686285)) (node (lf 16845889723) (lf 128108608659657) (lf 1335363) (lf 16845889723))) (node (node (lf 40133315338247) (lf 8560226109437932765320) (lf 62129789599792) (lf 138553498501216)) (node (lf 1859747) (lf 123709085573265) (lf 69827176546398) (lf 1859747)) (node (lf 1450033) (lf 17114587343) (lf 3293515) (lf 1450033)) (node (lf 139100906021045) (lf 132506789159081) (lf 13423149128) (lf 139100906021045))) (node (node (lf 7674638256168252850316) (lf 5436448837) (lf 1007699) (lf 16644923512)) (node (lf 1324083581831888902) (lf 120960373522580) (lf 141304358904033) (lf 1324083581831888902)) (node (lf 1482931) (lf 6913040483) (lf 3252619) (lf 1482931)) (node (lf 4228358177) (lf 62129722662989) (lf 125356405981236) (lf 4228358177))) (node (node (lf 2147688456) (lf 6376005711) (lf 17181909176) (lf 2147688456)) (node (lf 1417379) (lf 9224371956933029675162) (lf 3293443) (lf 1417379)) (node (lf 1515687) (lf 1892455) (lf 13422362648) (lf 1515687)) (node (lf 1613893) (lf 8855504637150434525356) (lf 15436636262) (lf 1613893)))) (node (node (node (lf 13221568645) (lf 113263121064130) (lf 140203773452463) (lf 15301640278)) (node (lf 794657) (lf 44535388905489) (lf 68727664771132) (lf 794657)) (node (lf 1433647) (lf 69825498701911) (lf 3211569) (lf 1433647)) (node (lf 8389107771) (lf 132506789404841) (lf 15033720928) (lf 8389107771))) (node (node (lf 9740205138888510980100) (lf 647245) (lf 132507192107217) (lf 131956697071716)) (node (lf 10773132750418740527108) (lf 132506252353737) (lf 141304358985919) (lf 10773132750418740527108)) (node (lf 7583703057) (lf 53332622934048) (lf 3293521) (lf 7583703057)) (node (lf 1564735) (lf 9150634525732254580904) (lf 15436415078) (lf 1564735))) (node (node (lf 1677893651) (lf 7315497029) (lf 679987) (lf 17047576702)) (node (lf 15503581351) (lf 6308946002) (lf 141303956250849) (lf 15503581351)) (node (lf 32988906012708) (lf 59930162274341) (lf 10939924496) (lf 32988906012708)) (node (lf 34088887386144) (lf 68726792429645) (lf 131953475846196) (lf 34088887386144))) (node (node (lf 2214764557) (lf 5302181903) (lf 8523849851) (lf 2214764557)) (node (lf 1925295) (lf 8389369947) (lf 3211529) (lf 1925295)) (node (lf 16711622825) (lf 56631426072614) (lf 15435874328) (lf 16711622825)) (node (lf 11953940561512599404548) (lf 62129856897103) (lf 16107044931) (lf 11953940561512599404548))))) (node (node (node (node (lf 9518817198302440767492) (lf 15369609413) (lf 69826438291503) (lf 17047249022)) (node (lf 270233571573268492) (lf 16040730831) (lf 17114833147) (lf 270233571573268492)) (node (lf 4094042157) (lf 15101305051) (lf 3326245) (lf 4094042157)) (node (lf 4228341787) (lf 1071984270166999238) (lf 16912449560) (lf 4228341787))) (node (node (lf 13221798021) (lf 43985364631620) (lf 1974385) (lf 16912449622)) (node (lf 1335331) (lf 62127843385361) (lf 1153060609606910140) (lf 1335331)) (node (lf 7449468967) (lf 12913288357382577635406) (lf 3227973) (lf 7449468967)) (node (lf 8389107765) (lf 132506789388489) (lf 16107462768) (lf 8389107765))) (node (node (lf 11745239183) (lf 1794253) (lf 9445818464107210014928) (lf 15772467302)) (node (lf 125906229469349) (lf 1728595) (lf 1153061708313116862) (lf 125906229469349)) (node (lf 97318390276241) (lf 1153045214564942032) (lf 3178861) (lf 97318390276241)) (node (lf 17114325179) (lf 1007723) (lf 16912810108) (lf 17114325179))) (node (node (lf 29138736029701) (lf 15906513101) (lf 1859795) (lf 139654889193596)) (node (lf 128105521225897) (lf 6376104027) (lf 1157563659344281824) (lf 128105521225897)) (node (lf 103916265447589) (lf 59380406452260) (lf 15771762704) (lf 103916265447589)) (node (lf 581699) (lf 139104396091621) (lf 13423370312) (lf 581699)))) (node (node (node (lf 1089541) (lf 1630279) (lf 140203907735783) (lf 13422649416)) (node (lf 1319055) (lf 1712209) (lf 17114816699) (lf 1319055)) (node (lf 4094009357) (lf 16980386013) (lf 3309863) (lf 4094009357)) (node (lf 12685107379) (lf 1071983720075411622) (lf 12080021539) (lf 12685107379))) (node (node (lf 4765048839) (lf 43985364615176) (lf 62129722499121) (lf 15033262176)) (node (lf 1351843) (lf 101553901350691461298487312) (lf 2089087) (lf 1351843)) (node (lf 16040452263) (lf 15101321423) (lf 3195211) (lf 16040452263)) (node (lf 68723570810925) (lf 128108474212521) (lf 12080971828) (lf 68723570810925))) (node (node (lf 2951695242168969035784) (lf 1794243) (lf 9445818464106941382832) (lf 139653412798566)) (node (lf 8412490009117514285188) (lf 14765670596) (lf 141304359002337) (lf 8412490009117514285188)) (node (lf 1080961229026328720) (lf 1153045214564843680) (lf 3244399) (lf 1080961229026328720)) (node (lf 2089151) (lf 2056427) (lf 109963242962996) (lf 2089151))) (node (node (lf 17593863929864) (lf 15906480269) (lf 2039929) (lf 17593863929864)) (node (lf 385069) (lf 4501428942933745877018) (lf 3227907) (lf 385069)) (node (lf 846777897163571348) (lf 1044961022799544484) (lf 12080021528) (lf 846777897163571348)) (node (lf 1630403) (lf 139104396091565) (lf 15033983072) (lf 1630403)))) (node (node (node (lf 4630683653) (lf 47833655336967) (lf 140203907735727) (lf 138551887888456)) (node (lf 270361) (lf 53331750412305) (lf 68726792364093) (lf 270361)) (node (lf 12684992677) (lf 53332690034775) (lf 3260715) (lf 12684992677)) (node (lf 1548349) (lf 128108608659625) (lf 1597603) (lf 1548349))) (node (node (lf 40133852209159) (lf 1044945627757707400) (lf 62129655382064) (lf 139653010145376)) (node (lf 1351717) (lf 123709085556937) (lf 69827176546366) (lf 1351717)) (node (lf 7583703087) (lf 1843297) (lf 3342667) (lf 7583703087)) (node (lf 139100905971885) (lf 136904835670185) (lf 1376342) (lf 139100905971885))) (node (node (lf 7674638256168252850312) (lf 6241787981) (lf 1007667) (lf 16912449643)) (node (lf 11745435815) (lf 14765555860) (lf 141304224751857) (lf 11745435815)) (node (lf 1532083) (lf 15504023779) (lf 3187075) (lf 1532083)) (node (lf 4228259873) (lf 62129722662957) (lf 126455917625396) (lf 4228259873))) (node (node (lf 17593863929864) (lf 7449747535) (lf 16712007864) (lf 17593863929864)) (node (lf 1925293) (lf 1810525) (lf 3326211) (lf 1925293)) (node (lf 104465954128038) (lf 61029808136231) (lf 704536) (lf 104465954128038)) (node (lf 55530505183301) (lf 9298240007368015970476) (lf 1925187) (lf 55530505183301)))) (node (node (node (lf 11074117765) (lf 126457663250626) (lf 131407143362735) (lf 15435874390)) (node (lf 2214797329) (lf 62128917192781) (lf 68726725247036) (lf 2214797329)) (node (lf 3288719399) (lf 69825498701903) (lf 3326257) (lf 3288719399)) (node (lf 68723570860085) (lf 136904835915977) (lf 15302156388) (lf 68723570860085))) (node (node (lf 92918464454789) (lf 745549) (lf 132507192074449) (lf 136354743648356)) (node (lf 99517413531813) (lf 123709085524113) (lf 141304358887647) (lf 99517413531813)) (node (lf 11216124826914795126800) (lf 53332622835744) (lf 3211615) (lf 11216124826914795126800)) (node (lf 8523341883) (lf 1925227) (lf 1376363) (lf 8523341883))) (node (node (lf 29138736029715) (lf 7315628109) (lf 67076786634802) (lf 136355548954736)) (node (lf 1035923583082487970) (lf 5839142982) (lf 1157564759124410608) (lf 1035923583082487970)) (node (lf 32988906012692) (lf 59380406698052) (lf 11275468816) (lf 32988906012692)) (node (lf 4161142816) (lf 68726792429613) (lf 136351522422836) (lf 4161142816))) (node (node (lf 4093911061) (lf 7449862223) (lf 8389615707) (lf 4093911061)) (node (lf 1532067) (lf 68725987057741) (lf 3178765) (lf 1532067)) (node (lf 136901614280873) (lf 60480052314150) (lf 876568) (lf 136901614280873)) (node (lf 13758963909) (lf 62129856897071) (lf 16107724912) (lf 13758963909))))) (node (node (node (node (lf 1335429) (lf 125907840311429) (lf 110620845065368920025317422) (lf 13422477384)) (node (lf 414364153214615572) (lf 14966972615) (lf 16980599003) (lf 414364153214615572)) (node (lf 7315267629) (lf 139103322218715) (lf 3211559) (lf 7315267629)) (node (lf 8254906427) (lf 1071984270166999206) (lf 17046683672) (lf 8254906427))) (node (node (lf 7231862348606289805445) (lf 360328107062231048) (lf 62129856946257) (lf 17046683734)) (node (lf 303139) (lf 62128917192721) (lf 1153060609606779068) (lf 303139)) (node (lf 7449600047) (lf 140202833862875) (lf 3293509) (lf 7449600047)) (node (lf 499757) (lf 132506789388457) (lf 16644333688) (lf 499757))) (node (node (lf 13892722831) (lf 1695939) (lf 9445818464107210014896) (lf 131956831289446)) (node (lf 125905424130181) (lf 6107619411) (lf 1148555359906676926) (lf 125905424130181)) (node (lf 132503030833321) (lf 1013431976714698912) (lf 3309933) (lf 132503030833321)) (node (lf 17114325179) (lf 1941739) (lf 17047027838) (lf 17114325179))) (node (node (lf 3556941829) (lf 14832738501) (lf 1859763) (lf 3556941829)) (node (lf 6789194545579406164104) (lf 6241869907) (lf 3162371) (lf 6789194545579406164104)) (node (lf 103916265447573) (lf 128108474179749) (lf 139647641436176) (lf 103916265447573)) (node (lf 680003) (lf 132507057823949) (lf 704579) (lf 680003)))) (node (node (node (lf 872488965) (lf 47834058006599) (lf 132507192058063) (lf 15772221512)) (node (lf 1826977) (lf 53331750412361) (lf 9372081034554964132026) (lf 1826977)) (node (lf 7315365933) (lf 16980353229) (lf 3326247) (lf 7315365933)) (node (lf 12685107355) (lf 132506789404901) (lf 12080930868) (lf 12685107355))) (node (node (lf 1122313) (lf 1044949476249747652) (lf 62129789829200) (lf 15772418144)) (node (lf 1368227) (lf 123709085573321) (lf 69827243532351) (lf 1368227)) (node (lf 16040583343) (lf 17114603743) (lf 3244363) (lf 16040583343)) (node (lf 8389107765) (lf 136905372803273) (lf 1376323) (lf 8389107765))) (node (node (lf 7674566190327676371080) (lf 1053962173398220994) (lf 9445818463007429755056) (lf 16107044971)) (node (lf 8412526040113556504708) (lf 14765670548) (lf 141304358969585) (lf 8412526040113556504708)) (node (lf 3959857203) (lf 1153045214430625952) (lf 3285391) (lf 3959857203)) (node (lf 17114325167) (lf 1941613) (lf 12080300084) (lf 17114325167))) (node (node (lf 2147688468) (lf 1695823) (lf 17181909224) (lf 2147688468)) (node (lf 10994736881380318609442) (lf 14967087323) (lf 3252619) (lf 10994736881380318609442)) (node (lf 828761849185206420) (lf 1062975421309026468) (lf 548888) (lf 828761849185206420)) (node (lf 1728707) (lf 139104127590605) (lf 15302418532) (lf 1728707)))) (node (node (node (lf 4630814725) (lf 56630687948871) (lf 132507191861423) (lf 139651399532616)) (node (lf 6509830169) (lf 53331750395977) (lf 68727664902236) (lf 6509830169)) (node (lf 15906218149) (lf 69825498701915) (lf 3309867) (lf 15906218149)) (node (lf 4094124085) (lf 136905372803303) (lf 13423108168) (lf 4094124085))) (node (node (lf 40133852209157) (lf 1044949476249747592) (lf 132507192107241) (lf 126459138850916)) (node (lf 55528894341157) (lf 132506252353741) (lf 69827176415294) (lf 55528894341157)) (node (lf 3288702993) (lf 53332690051153) (lf 3178833) (lf 3288702993)) (node (lf 103916332548268) (lf 9150666052579048063144) (lf 15033761888) (lf 103916332548268))) (node (node (lf 7674638256168252833928) (lf 7315529805) (lf 811091) (lf 16913358972)) (node (lf 127005338443943) (lf 52232641470535) (lf 141304224751841) (lf 127005338443943)) (node (lf 1482805) (lf 8634112179769926238370) (lf 3219847) (lf 1482805)) (node (lf 4161241136) (lf 68727060930637) (lf 12080472116) (lf 4161241136))) (node (node (lf 1270064576834265106) (lf 6375989319) (lf 140754200363192) (lf 1270064576834265106)) (node (lf 1433763) (lf 68725987057755) (lf 3350935) (lf 1433763)) (node (lf 12416622761) (lf 60480052543558) (lf 15033171992) (lf 12416622761)) (node (lf 55530236715013) (lf 1957999) (lf 1597547) (lf 55530236715013)))) (node (node (node (lf 13221601413) (lf 1646665) (lf 8855513644349823500462) (lf 876630)) (node (lf 6509830169) (lf 53331750395921) (lf 139105067180221) (lf 6509830169)) (node (lf 4228259887) (lf 69825364451415) (lf 3277119) (lf 4228259887)) (node (lf 8389107771) (lf 136904835915945) (lf 15436374118) (lf 8389107771))) (node (node (lf 110512261111941) (lf 12175328519692063703106) (lf 141303419347177) (lf 138553766936676)) (node (lf 95119098552453) (lf 132506252353681) (lf 1153061709118554334) (lf 95119098552453)) (node (lf 97318524493969) (lf 53332488618016) (lf 3277151) (lf 97318524493969)) (node (lf 8523341871) (lf 893035) (lf 1925288) (lf 8523341871))) (node (node (lf 3556941843) (lf 3984911095072614285324) (lf 2056419) (lf 138554572243056)) (node (lf 97318121824421) (lf 6308945990) (lf 1157564759124410592) (lf 97318121824421)) (node (lf 29140413874196) (lf 59380406698020) (lf 98965710602256) (lf 29140413874196)) (node (lf 4026925088) (lf 110016382146554406048989228) (lf 138550545711156) (lf 4026925088))) (node (node (lf 6241394709) (lf 7449731087) (lf 8389615675) (lf 6241394709)) (node (lf 1053944579064430754) (lf 6510321741) (lf 3326221) (lf 1053944579064430754)) (node (lf 136351858458792) (lf 131407277777095) (lf 1925144) (lf 136351858458792)) (node (lf 15369576645) (lf 69826572574799) (lf 16644595832) (lf 15369576645))))) (node (node (node (node (lf 1597573) (lf 15369543813) (lf 110621361578709332567638062) (lf 125357748158536)) (node (lf 414364153214615564) (lf 16040714439) (lf 16980598971) (lf 414364153214615564)) (node (lf 4094009381) (lf 16980353243) (lf 3227943) (lf 4094009381)) (node (lf 4501284810151336230938) (lf 1044962122311188646) (lf 1376291) (lf 4501284810151336230938))) (node (node (lf 2617319431) (lf 40136872591368) (lf 62129856946225) (lf 125359358771296)) (node (lf 319523) (lf 101553310987325458780586000) (lf 1139548160517701820) (lf 319523)) (node (lf 11879702695) (lf 15101321435) (lf 3342661) (lf 11879702695)) (node (lf 8389107757) (lf 136904835899593) (lf 16912769148) (lf 8389107757))) (node (node (lf 113811198713999) (lf 1794255) (lf 8892402629997261095088) (lf 136354877866086)) (node (lf 125906229502117) (lf 5839151123) (lf 141304359002361) (lf 125906229502117)) (node (lf 132503030800529) (lf 1153045214564941984) (lf 3342701) (lf 132503030800529)) (node (lf 1564847) (lf 1958123) (lf 12080144436) (lf 1564847))) (node (node (lf 12147925125) (lf 15906480325) (lf 1728691) (lf 12147925125)) (node (lf 8560081976655523119240) (lf 6241869851) (lf 3187075) (lf 8560081976655523119240)) (node (lf 103915996881045) (lf 1062977070778040516) (lf 1335320) (lf 103915996881045)) (node (lf 811075) (lf 132507057823917) (lf 1597526) (lf 811075)))) (node (node (node (lf 1409359877) (lf 56630151028807) (lf 132507192058031) (lf 131954818023496)) (node (lf 1826959) (lf 62127843434569) (lf 2072701) (lf 1826959)) (node (lf 12685025453) (lf 1135030266232520908) (lf 3195179) (lf 12685025453)) (node (lf 16845873339) (lf 136904835916005) (lf 1597475) (lf 16845873339))) (node (node (lf 13745036271623) (lf 936859236700815496) (lf 62129789829168) (lf 131956428636256)) (node (lf 1466531) (lf 132506252353743) (lf 69826438225983) (lf 1466531)) (node (lf 8781505959783715618958) (lf 17114587355) (lf 3260747) (lf 8781505959783715618958)) (node (lf 8389107757) (lf 136905372803241) (lf 1597608) (lf 8389107757))) (node (node (lf 7674638247921714299016) (lf 1679437) (lf 1007715) (lf 16108052592)) (node (lf 1368103) (lf 14094467220) (lf 141304358969569) (lf 1368103)) (node (lf 3557187603) (lf 1859683) (lf 3342703) (lf 3557187603)) (node (lf 4228358193) (lf 68727060930661) (lf 123157382692916) (lf 4228358193))) (node (node (lf 1677885448) (lf 5436465223) (lf 140754200363192) (lf 1677885448)) (node (lf 1433773) (lf 16846135515) (lf 3260675) (lf 1433773)) (node (lf 846776247694688404) (lf 1062977070777794724) (lf 1597464) (lf 846776247694688404)) (node (lf 1859779) (lf 139104127590573) (lf 15435874371) (lf 1859779)))) (node (node (node (lf 10000343173) (lf 56630687883271) (lf 140203773452495) (lf 15033172054)) (node (lf 270353) (lf 62127843418185) (lf 68727664902204) (lf 270353)) (node (lf 15906349229) (lf 53332690001999) (lf 3326251) (lf 15906349229)) (node (lf 499771) (lf 132506789404873) (lf 1335382) (lf 499771))) (node (node (lf 40133852274697) (lf 1044949476249731208) (lf 141303419363565) (lf 15772450916)) (node (lf 55528894275589) (lf 123709085556881) (lf 69826371108926) (lf 55528894275589)) (node (lf 7583703085) (lf 53332622934096) (lf 3211601) (lf 7583703085)) (node (lf 138551150198956) (lf 8855486620552901755048) (lf 15302197348) (lf 138551150198956))) (node (node (lf 1220629) (lf 6241755205) (lf 811059) (lf 17046683755)) (node (lf 15503532199) (lf 51682885648454) (lf 141304224686305) (lf 15503532199)) (node (lf 33538661720085) (lf 1876069) (lf 9663873040) (lf 33538661720085)) (node (lf 4161241120) (lf 68727060930605) (lf 15772057652) (lf 4161241120))) (node (node (lf 2214813717) (lf 7449731143) (lf 2056315) (lf 2214813717)) (node (lf 1532079) (lf 6510321755) (lf 3178761) (lf 1532079)) (node (lf 16711622837) (lf 60480052543526) (lf 15301640216) (lf 16711622837)) (node (lf 11953832472922519257092) (lf 69826572574823) (lf 1925315) (lf 11953832472922519257092)))) (node (node (node (lf 11074183301) (lf 44535120453701) (lf 9372026984762365821102) (lf 1925206)) (node (lf 6509830161) (lf 62128917192777) (lf 141304224653501) (lf 6509830161)) (node (lf 7449485359) (lf 69825364418639) (lf 3350935) (lf 7449485359)) (node (lf 4094074925) (lf 128108608430249) (lf 1335403) (lf 4094074925))) (node (node (lf 110512261177481) (lf 1695949) (lf 132507057856721) (lf 139653278580836)) (node (lf 125905692598437) (lf 8855378520966094717072) (lf 1153061709118554302) (lf 125905692598437)) (node (lf 132503030849705) (lf 123710025113761) (lf 3318163) (lf 132503030849705)) (node (lf 1432213954964701230) (lf 909419) (lf 16107503728) (lf 1432213954964701230))) (node (node (lf 1677893637) (lf 14027432133) (lf 2056403) (lf 139654083887216)) (node (lf 97318121824393) (lf 51682885648454) (lf 1157564759124345056) (lf 97318121824393)) (node (lf 32988905898004) (lf 55531914428452) (lf 13087408144) (lf 32988905898004)) (node (lf 1597507) (lf 110016824881924623630434348) (lf 139650057355316) (lf 1597507))) (node (node (lf 4093812749) (lf 4058707078566841466894) (lf 8523833435) (lf 4093812749)) (node (lf 1417261) (lf 8389402717) (lf 3293467) (lf 1417261)) (node (lf 4228358203) (lf 131407277777063) (lf 16107044888) (lf 4228358203)) (node (lf 13490495621) (lf 69826572574767) (lf 16913031292) (lf 13490495621))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5a332c21105ad 0x12d2333c215062e 0x114425a466988f2 0x19b610882268cd7) (w 0x12ca337c21105b9 0x117c25e467187ee 0xf8c01082088ce7 0x121425082cb059a)) (q (w 0x116416c46758592 0x128422f82cc8cef 0x19ee24184a08cf3 0x68433ec06102b5) (w 0x1534284467f88b2 0x177c263867a8a13 0xdd2340c5db0bba 0xf8c33d468386a2))) (q (q (w 0x16fc2e285c30b6e 0x1a1e2aa852a8d0b 0x1292344c4830949 0x1a2e26584830366) (w 0x11d2346c4c708d9 0x35c1c3468f8766 0x1a4e22884b08d23 0x7ec165469585ae)) (q (w 0x128e24184a28d2f 0x1a22347c17b0d1d 0xae41a646998996 0xbcc1e684a68d37) (w 0x53425881be8d3b 0xecc239469f88a6 0x1a8e1f184a88d43 0x8f428a853f0a61)))) (q (q (q (w 0x9f434a46a581da 0x13d428b427984f2 0x115c1af427d81da 0x1a9e0a8816a8a2f) (w 0x17f62d285fd0011 0x3f2354c0d70711 0x119c16841c38386 0x145407646ab82de)) (q (w 0x1ab61fb84b68a2b 0x56a357c66b05b1 0xf3c24d46b18342 0x4c404881dc8d67) (w 0x1ade23c84988d6b 0xdaa35cc1770ad5 0x15c0af46bb83fa 0x1afe22984988d7b))) (q (q (w 0xcea360c31905ad 0x1a1c2a446c3853e 0x1b162028687847a 0x772363c1f10445) (w 0x120c25e46c98342 0x14442a884ea8d97 0x4541f946cd8006 0x3f208ac36706d6)) (q (w 0xcf2367c1b10366 0x68c24b46d185fe 0x1b5610381148da7 0x5b236bc44f06b9) (w 0x13d427946d982a2 0x13d614f833c89e7 0x77236dc48b01f9 0xf5c24b46dd8346))))) (q (q (q (q (w 0x1b8609881dc8dbf 0xa371c06100e5 0x153a275c4ed09d6 0x96424a44ed84fa) (w 0x1b9e0a881688dcb 0x3b206ac0d501f9 0x5dc36c46cd8d9a 0x144628880ec8dd3)) (q (w 0x8f2375c44f06b5 0xc44262452d8a5a 0x1bbe01680728ddb 0x5aa378c01f02d5) (w 0x27419d41138226 0x1bd60bb86e68de7 0xda237bc0370ab5 0x139400146f987de))) (q (q (w 0x25419c44e589ce 0x1b6e1e586da89cf 0x1b2376c4770dd9 0x120c25f46fb80ae) (w 0x10140dd84ec8dfb 0x13b625884b5024a 0x1ca37fc06300e5 0x5c42394701806a)) (q (w 0x81c1b541718702 0x45c0c781b68e07 0x1c1e0e584c48e0b 0x772384c1b903ad) (w 0x68c0ad470b8272 0x1afe35f870d80c2 0x1c460d1870f85fe 0xb72389c319066d)))) (q (q (q (w 0x18403647158416 0x1c6618c83388e2f 0x171238dc2ff0671 0x1b0238ec5b30632) (w 0x7ac10c471f858a 0x1c861e784948433 0x1c8e1eb81ab092d 0x1c961b5826706d1)) (q (w 0x10ba393c1f105a5 0x24c0ee4729879a 0x115c1ae472b8352 0x1cbe22a83748e5b) (w 0x10c029473185b6 0x1cce1fb84b080a7 0x3f239ac353070d 0x1bc437a47378832))) (q (q (w 0xcb426046f182a2 0x1ce61a883768deb 0x1a9239dc287083d 0x11ca39ec4010806) (w 0xfdc39c473f8736 0x1d0e23c84b08e83 0x125a3a2c16706d9 0xbcc1694747879e)) (q (w 0x1d2e1c784728e93 0x5ca3a6c043025d 0xc2c254474f81b2 0x1d4e0f8835e8ea3) (w 0xa3aac3f70e85 0x11e424a44f389e6 0x70e0e481c28eaf 0x5b23acc0f7036d)))))) (q (q (q (q (q (w 0xfd425f475b8192 0x1d7e09581728ebb 0x72624181c9097e 0x1d8615183f70861) (w 0x10ba089c11302d9 0xfd4262476387ee 0x1d9e1a883788ecb 0x72436747698422)) (q (w 0xc2c16641c982a2 0x1db623c84b28ed7 0x130c26084130db5 0x128422e836c8edf) (w 0x3f40e284c08ee3 0xf2c24641c58db6 0x10861e38420891b 0x107210dc1eb0435))) (q (q (w 0x7bc1aa441d878e 0x8260f4820886ab 0x107a06dc0ad01b5 0xf141f8441f878e) (w 0xfce1e283f287e3 0x332065c0ab0195 0x127438240cd8156 0x1c161e3873a893b)) (q (w 0xf7a1f0c3bd07c1 0xef41ee43df877a 0x29e05380d087bb 0x2e2068c1e103f1) (w 0xefc20340b9814a 0x7de0f081f683f3 0x1012203c3bf0811 0x5dc3784405877e)))) (q (q (q (w 0x1a860bc86a08813 0x9e233ac24b0ce9 0xefc39e4279863e 0x13c627880028de3) (w 0xa274c4e90005 0x143c076400389de 0x3b628980ec89df 0x8f2287c5290479)) (q (w 0x14bc11e45138a56 0x14ae298823c8a53 0x143a11ec5330479 0x1554274450f8aa6) (w 0x13be2aa84ee89d3 0x1402289c5550a25 0x154428345018aa2 0x148e2a885228a0f))) (q (q (w 0x3b2001c54d0005 0x153429440ed8a9a 0x13fe29f84fe8a53 0x14e2292c53f0a49) (w 0x14fc278452f8a7e 0x14ae29f852a89e3 0x1432281c51f0a05 0x147c27e450d8a3e)) (q (w 0x146e28f851a89fb 0x2228fc5f70011 0x7b40044245848a 0x7a60f4800883db) (w 0x22298c58f0011 0x77c00445338bea 0x7ae0f5800883bf 0x220f7c1ef0011))))) (q (q (q (q (w 0x92c00442418482 0x14e62d780088497 0x2229fc5ed0011 0x17fc004454d8bc6) (w 0x154e30180088aa3 0x222aac5fb0011 0x17c4004458f8bce 0x15be2b780088b5f)) (q (w 0x222f1c5eb0011 0x157c00445c98b92 0x157e2c9824c8013 0x157a003c0070499) (w 0x168428f424d8b42 0xd5605883548a3f 0x14ca051c0a30a61 0x16440ef45318b3e))) (q (q (w 0x7be05881ee83bf 0x14fa299c5890a71 0x16542a645398b36 0x15362d385508a7f) (w 0x15522a8c5a90aa5 0x165c2c745538b46 0x157e2ce85ae8aab 0x178a2b7c5670add)) (q (w 0x16342e4458f8b32 0x262ac80088b27 0x7b22acc2430ce9 0x19cc20885af800e) (w 0x172419485ae8b93 0x19e416483c507d2 0x7b22d7c30b059a 0x172616682d303fe)))) (q (q (q (w 0x53436645e38616 0x1c2fe45e7829e 0xad422145eb8ca2 0x45c25243e587ca) (w 0x117c1f8c3f10887 0x19e416682d304ce 0x6dc0b545ed8616 0x17c6230848b0226)) (q (w 0x17d615c83b10469 0xef408282590d49 0x174a2fbc35d06be 0x13aa2fdc5cb0422) (w 0xb6416e82c70426 0x180e09c81da8bff 0x544328c0c102d9 0xfc61f884a08ce7))) (q (q (w 0x19d619482af0685 0x102c33cc0d70709 0x1cee0f882d08d9b 0x5a239ec09d09e9) (w 0x113c24a4773803e 0x120c260477586ba 0xa4414d823c8eef 0xbae23f82ea8ef3)) (q (w 0x10ca3bdc05f00e5 0xf8234ec33d0d3a 0xce23bec52b0a8a 0x121c252477f862a) (w 0x1dfe17b877e8f03 0x1a5a3c1c2690949 0x19c1664697861a 0x1e1e02c84f08f0b))))))) (q (q (q (q (q (q (w 0x1e261a883f706e9 0x1e2e32c80070aa1 0x10b23c6c3cd0859 0x17c020478f84f6) (w 0xd6a020c085010e 0x125c3294085879e 0x1d1a043c3bd0786 0xf0c24a465388f2)) (q (w 0x67423e84988f23 0x1e560d484988f27 0x12ca176c2ed061d 0x12da3cbc11d023e) (w 0x5ba3ccc11d023e 0x150c1ef479b82a2 0x14d23cec3bd0a1e 0xaa615485358a1e))) (q (q (w 0x149a1efc10507bd 0x78400981f709e6 0x149e0e3874c8027 0xd723a6c1cb0eed) (w 0xef43c8479f8782 0x1e86081849a8f23 0x1e8e08f811b0e71 0xdd23d2c35106b9)) (q (w 0x1ea613a87a784f6 0xd6a3d5c25103ed 0x16427547ad86a2 0x9f42a347af8a5a) (w 0x12c21efc3bd07be 0x7da3d8c3c3077e 0x120425a45258a4a 0x96c1ad47b38376)))) (q (q (q (w 0x1eae3d583628f6b 0x12c23dbc3cd0941 0xc6c19d87b984e6 0x1e7e1de879e8f77) (w 0x40e1ed8103092d 0x125a3dec1bb03ad 0xa3411446eb8dd6 0x1f0601181e88f7f)) (q (w 0x40a3e1c2a10455 0x14e2081c3db0dae 0x4143d047c5800e 0x131420584e28f43) (w 0x7c416547c78982 0x1f0605587c08f93 0x12ca3e5c54b0809 0x104436547cd8902))) (q (q (w 0x1a2626486888f9f 0x1516295854507b9 0xe123dec1990f79 0x1dda3e8c40f01b2) (w 0x1c2aa47d38386 0x14740df47d58c3e 0x1f663d986a48faf 0x12c23edc1f5044d)) (q (w 0x22c02747dd87ea 0xbcc19c404f80aa 0x1f7e003820880ab 0x14aa3cac2ff0f29) (w 0xc8a18dc31b062a 0x131c25147e185c6 0x1f9614384c48fc7 0x5a605780ab02d1))))) (q (q (q (q (w 0xd6a3f3c1a903ad 0x11ec24a425184a2 0xd561e483548fd3 0x10723b9c77302d5) (w 0x1e0c3f147eb825a 0xbbe177848c8f07 0x19ea150c2a10de5 0x12fa3f1c3e9061a)) (q (w 0x1d3a3f6c413039a 0x1334236474f838e 0x1f0e01b87c28fdf 0x1c23f8c5030171) (w 0x1e8c0ed47f38066 0x1e9e10787a68feb 0x1fde0f983d906b5 0x88a3fcc2670411))) (q (q (w 0x1ea419d47fb841e 0x9cc13783748f53 0xd6a3d4c7a90ffb 0x7e23ffc1e103ce) (w 0x88c2f048018a92 0x7722f0c1e303c2 0x34c0b94803826a 0x1b361cc86cc900b)) (q (w 0x5c61c181710709 0x1232403c2850431 0x1c6a0c8c4b90322 0x135423844b9812a) (w 0x202e26784709013 0x10ba10dc2850435 0x135c250480d879e 0x20461f184a0901f)))) (q (q (q (w 0xdd2409c1a30d65 0x32a107c3f9041e 0x32a40ac02306ca 0x1d5a065c16d0226) (w 0xe842374817879e 0xe3c1a983669033 0x1d7e096875e9037 0x206240ec0670a65)) (q (w 0x724252481989a6 0x12c240fc483098e 0x17fc296482187fa 0x9e613c827e9047) (w 0x21213fc3fd041a 0x7f4165482586a2 0xbd41898338904f 0x20ae17d84f49053))) (q (q (w 0x1e860d387a103b9 0x8616580210599 0x1c5a416c0950679 0x274036482f812a) (w 0x20ce04c83389063 0xd1241ac4130985 0xaf41a448378142 0x12f241dc4d71073)) (q (w 0x78c360483d8816 0xca4261483f83ca 0x7f416748418822 0x211619684c29087) (w 0x211e20883310985 0x75a424c1fd06dd 0x120c3f6484b8342 0x21361d687ee8fdb)))))) (q (q (q (q (q (w 0x11b2427c4c70eed 0x4c407348518736 0xfd41ba48538166 0x215e1ca846c90ab) (w 0x11b242cc38f08d9 0x1364236485b899e 0x217e1f1836890bb 0x21860f281e305ad)) (q (w 0xd0a431c3110685 0x1fac26048658656 0x7f41b347eb897a 0x21a604981d690cf) (w 0xa2c2f0486b8352 0x7f416945e18572 0x21be04b81dc90db 0xd12438c35306d5))) (q (q (w 0x122417848738656 0x117c2504875864a 0x21de12f82630596 0xdd236fc1a70dbd) (w 0x10c243cc1e703c6 0xfca43dc1390546 0xe74239487d822e 0x21e61fb887890ff)) (q (w 0x1fb2130c26110ed 0x105422247ed8992 0x6e404c81d690ef 0x220e15c82369103) (w 0x1282442c4d70d45 0x221e24183e30992 0x11c2444c12303f1 0xc2c165488b898e)))) (q (q (q (w 0xc2c265867a911b 0x6e409881d4911f 0x224e1fa86fc9123 0x142a3e7c3290f9d) (w 0x5d40b5452f8a5e 0x5d406186d8912b 0xe7c01e80e88db3 0x96c171823c912f)) (q (w 0x226e20583889133 0xdd41bc8123014d 0x227e1a98690913b 0xa5c24a82570445) (w 0x1c2b748a187aa 0x132c37a48a38afa 0x1d1425346f588be 0x1bf23a2c46308be))) (q (q (w 0x62407e48a58386 0x229e25284a1022e 0x22a632780070aa5 0x39a2f3c5e702b5) (w 0x22ae01d80bd0286 0x1bea44fc393113d 0x64c43448ad8126 0x22c617986b6915f)) (q (w 0x1c6a328c0670ca1 0x1944051471b8132 0x28e2c3815102ea 0x19422c3c75305a1) (w 0xb623a9c17502a2 0xb62459c4c50622 0x119c0b646938d26 0x22de20586fc916b))))) (q (q (q (q (w 0x22e61e68193094d 0xcf421981dd05e6 0xa9609c82a5013e 0x130a45dc2590445) (w 0x1cca45ec3f50622 0x86245fc4790632 0x10b2143c385050e 0x7f416848c187ea)) (q (w 0x231614386909187 0x1c9a463c17908e5 0x72c427472780ae 0x2940d081589193) (w 0x28e05480a30b16 0x139a029c13d00a5 0x114436040a58632 0x772054c7bb04de))) (q (q (w 0xad4226413d813a 0x132445b44e787d2 0x19ce0ba86728b17 0x226233ac4d10ce9) (w 0xc1c2ac4899877a 0x17c624185f08ab3 0x16ba3c1c4830f05 0xef43be45af89a2)) (q (w 0x207e0bb881e8efb 0x9fa081c1010205 0x131c3c1427f863e 0x9fe147827e8f07) (w 0x1e1e051805f0f0d 0x22de296852303ed 0x1b2a0aec0b702b9 0x134441c48cb8996)))) (q (q (q (w 0x11be0bc846e9073 0xb6a466c17708e1 0x11ba467c211058e 0x8441ba446f875e) (w 0x1cea469c35111a3 0x1cee16b82230586 0x11a23e2c6370f89 0x6cc25448d58906)) (q (w 0xae41a148d787d6 0x9e01380a691b3 0x236e18982c505b1 0x7de0fb85210a1e) (w 0x2376289853b0641 0xd6a46fc21105b5 0x238622a81f307a2 0x126a471c3190cdd))) (q (q (w 0xf3c3d248e585fe 0xf3c36b874691cf 0xe2c1e387368daf 0x158c00380088e6f) (w 0x23ae26386ca91d3 0x23b608d81230861 0x1df2410c4511041 0x23be2168431020a)) (q (w 0x200a44ac1511129 0xf4c35248038136 0x28c1af835d04b2 0x11fc18e84b091e3) (w 0xc7418f86a491e7 0x132c3a648f58146 0x23e623182d091ef 0x23ee19d82530671)))))))) (q (q (q (q (q (q (q (w 0x13b247ec4d308d9 0x28c37844ed8146 0x17de05185f68de3 0xa272c0a309c9) (w 0x28c27440038146 0x13ce05184f289d3 0x13c2275c0a309d5 0x28c28a44f18146)) (q (w 0x9f6051827c8a2b 0x13ba288c0a30a21 0x28c07644ef8146 0x17fe05185fe81db) (w 0x1a923ecc0a30fb1 0x28c00946a58146 0x1ebe05187ae8027 0x208a1efc0a307bd))) (q (q (w 0x28c2f348238146 0x179e1d488c68147 0x29a47fc4d308dd 0x1a92480c4f10a16) (w 0x231a481c2a9026a 0xe4c1c24905873a 0x155a483c35301ae 0x139427b4909807e)) (q (w 0x141c05344f78072 0xa7c218490b8a22 0x18b4003858e921b 0x2446279823c921f) (w 0x11f423d83d90d49 0x352489c4990936 0x9c421640d5815a 0xb5a48ac3fd0962)))) (q (q (q (w 0x6d248bc31f041a 0x1f5a48cc0ef01ee 0x2d40ac47d781da 0x24760ba86e69237) (w 0x247e18b83130a59 0x1312490c11f0809 0x5c11749238386 0x1942492c1ff05a6)) (q (w 0x11e4338465182ea 0x24a606b838a924f 0x147a495c39110cd 0xf1443347738ee6) (w 0xfdc40648678792 0x95429a82a6901b 0x10c44798319063e 0xeec1fb87630d26))) (q (q (w 0xf5c352492d8be6 0x24be22b88d087af 0x219a009c05b0025 0x13cc44c48678756) (w 0x24ce38a838a9263 0x19e61e383c90cf1 0xdb206ec0dd06d1 0xe7c0a44935840e)) (q (w 0x52607c80f3072e 0xe5e11a82bb0295 0xf241e582c308d1 0xf2c1888706926f) (w 0x6840ea4939878e 0xe2c0a482189277 0x9241e380d70cf2 0x24a20a4c5bd0792))))) (q (q (q (q (w 0xe5a124c3c9078e 0x67c48d43978bea 0x24b2494c90b1237 0xfdc09887310422) (w 0x15f2496c1490c86 0x2742be493d8126 0x51c496864e927f 0x6840ee809b0ac6)) (q (w 0x1312496c1310afa 0x24b432c8941865a 0x24ec1e383cb0372 0x24fc0ee492d8262) (w 0x187c496862d0342 0x5440b9492d8262 0x175c448893b82ea 0x5443b94891925a))) (q (q (w 0x175c448819302ea 0x4341ae4773925a 0x4943524107820e 0x24b633586649123) (w 0x76a379c3190de5 0x1dcc2de4943813a 0xf1c1e589408ee7 0x6e442249458372)) (q (w 0x37c06d4845878e 0xf1407080dc81b7 0x16f406ec7730792 0x1dcc06787690c6e) (w 0x187c0a486430c1a 0x1d9c105839681bf 0x3e406d80cf01e6 0x190c3b980e101be)))) (q (q (q (w 0x16f406e86370292 0x7e413e854e872f 0x76c0bf8107024a 0x52c04f842303ba) (w 0xeec07c80f30ac6 0x1ce413b83510262 0x18dc1cb862d0ece 0x52432185bd01ba)) (q (w 0x116a079c773019e 0x6140c0832305aa 0x144c35281d90a76 0xcec34e82e30326) (w 0x17cc1dd83cb067a 0x1ce41fd82770262 0xf441e982350516 0x7c4042865506b6))) (q (q (w 0x3e406d80df0466 0xe5c31687670416 0x193c3b980cf01c2 0x18dc1a880f3028e) (w 0x52432185bd01ba 0x3ce1cb862d127e 0x1bc43ce819903b1 0x424171825b095e)) (q (w 0xd7c1ad833d0676 0x8cc11a81f10516 0x36c09885f3013e 0x10041a880df01f2) (w 0x51c2b187670416 0x38439c83f70c9e 0x37431b8773019e 0x16f40a4864301e6)))))) (q (q (q (q (q (w 0x27c2fa862c813f 0x1d9c1fb820b0c9e 0x37431b80f30e72 0x36c06780df0b7a) (w 0x52432180f90ee6 0x36e1fd86a4813f 0x7da06ec479092d 0x5e42de40df802a)) (q (w 0x13c428540e188e6 0x2cc0af40f3913a 0x41e108878881f3 0x526332845511a1) (w 0x1cf20a5c29f0e25 0x15f430681f785fe 0xc3c16543238c9e 0x18b41918654861f))) (q (q (w 0xebc1d984cf1116 0xc8e07085bd08e2 0x19641fb88d30c3d 0x18dc306864f0646) (w 0xea41d983af0c86 0x38607085bd073a 0x1a92191c29f0de5 0x12521cbc3d307a2)) (q (w 0x7c43a443c985e6 0x16f40bc80e08beb 0x8a4108861e81c3 0x1312379c563006e) (w 0xf2c0d181d70372 0x2743684713878e 0x111c145857d0e93 0x193c04f83c5078e)))) (q (q (q (w 0x1464150813a8ee7 0xbd438985130622 0x40c3fb87a91226 0xeec1d2863706a2) (w 0x75c08e864f0be6 0x15f404e81a303ba 0x24dc33241038b7a 0x175c30f81511272)) (q (w 0xccc26e87730206 0x19e2070c0e1091e 0x190c2de81038732 0x1c2070c64f01c2) (w 0x158c150c0370136 0xf141e38447057a 0xcc07944dd813e 0x8444678229006a))) (q (q (w 0x1c4e1a885f30c3e 0x884155852f1139 0x1ff43fb80370066 0x14be31b807106a2) (w 0x844162831d05ad 0x1c4c049852e8ee7 0xe641d286430c6e 0x1376327862d09ba)) (q (w 0x16f2155c5350555 0x3862be80e109ba 0xa2c15c87490c59 0xf141e383b1088e) (w 0x3842de860d013e 0x158a070c57d0c9e 0x27404d862d057a 0x1834145871289bb))))) (q (q (q (q (w 0x18dc1cc86430762 0x111422485bd074a 0x193c1e283c7013e 0x187a070c57d01c2) (w 0xa2c19d852f8632 0x18341d88447888e 0x14d604f83c5078e 0xa540f987b50679)) (q (w 0xb94332861e8ac7 0x88444e47138672 0x14ac28580710066 0x158c297833b0e26) (w 0x17cc1dd83510f52 0xe94223450b813a 0x27c1e283c70c6e 0x142c0818642888f))) (q (q (w 0x132432c8535088e 0x195426b862d013a 0xaf437941038c9e 0xbcc25044478516) (w 0x190c223862d067a 0xe6414584dd0c1a 0x40c22284490762 0x193c07086550b7a)) (q (w 0x27c1e283c70796 0x6ec3e6409f8afa 0x9bc41082d681c3 0x111e13e87788207) (w 0x137632c83c5111d 0x1252285c1cb1281 0x922297c47b05c6 0x14d616b86430416)))) (q (q (q (w 0x27c23f82c50e66 0xe7c33c447f8b7a 0x1d8c30686430c9f 0x18da379c255052e) (w 0x1a9432183d1120e 0x10c408683f707fa 0x17cc1dd83c70866 0x1a921fec5bd013e)) (q (w 0xff408181a50de6 0xeec23f893d03ba 0x6f42de809f0be6 0x132c42241038376) (w 0x18b4081865907fb 0x19ac1fb85348207 0x14d62de809f096e 0x40c29a888f0cb1))) (q (q (w 0x187c32a862d078a 0x1bce1fb86928207 0xb5c13f88e10d49 0xe7c10586370c1a) (w 0x190c33c8249120e 0xf1c0dd847f0de6 0x16f404f85f30776 0xff61fe86590493)) (q (w 0x4cc1fe853509b9 0x187c32a809f026e 0x922081c62d0206 0x27c23c81bd0dbe) (w 0x9244a286588493 0x142a124c62d0206 0x19a432c83c70796 0x187c081862d0492))))))) (q (q (q (q (q (q (w 0xd4406f835a8207 0x18dc2f983bb0f4a 0x64c0ee842b10ce 0xf141e5861f094e) (w 0xa4419c82f311f6 0xcec14f860d0b7a 0x40c04f857d013a 0xa7c306864f0c86)) (q (w 0x27c2de809d0676 0x37e32a857d0206 0x37c2be84b90205 0xf2c26584bc81bf) (w 0x96c2164103878e 0x77409b88f504a6 0x12bc0de81bb127a 0x37c04f85f30776))) (q (q (w 0x1c4019860c8493 0x18c02d84eb0bc6 0x17cc2d0806d00ae 0x544328851e87fb) (w 0x4dc28883fd0bae 0x6f40dd893d03ba 0x15f42de809f0776 0x37c18881030cb2)) (q (w 0xc2c1e284a70326 0x5340c341038796 0x40c43441878902 0xf2c18584a70326) (w 0x15f43168655078a 0xc6449c86588207 0x40e08180df0c3e 0x64c31b80b30dad)))) (q (q (q (w 0x54444a86d902da 0x27c08185bd02ea 0x175c49e857d0df6 0x1254129842c813f) (w 0x92435b43bb87aa 0x131432c42498206 0x68c0eb81b90492 0x37c18883c70796)) (q (w 0x24f404f81030c3e 0x6f40dd8514813f 0x40e28680a681bf 0xdda124c0990679) (w 0x180a1e2c121024a 0x69406f43c78136 0xff619688f68797 0x11fe0ed807b03a9))) (q (q (w 0x1206279821705b5 0xb5c26ec2770e85 0xcb441c450b863e 0x14d626885c48a3f) (w 0x125a2bec1cb0b15 0x11f424b45a187b6 0x175e09c84328b7b 0x17742e783fd0bbd)) (q (w 0x67c05a815e8be7 0x16860d385a08c07 0x8b2306c3fd0c29 0xc94451461f8572) (w 0x18de0cc85bc8c5b 0x190e31383fd0c7d 0x12842d183ef0fa5 0x193e04f84831022))))) (q (q (q (q (w 0x194626584c90c5d 0x19560c980f90ee1 0x1a8a07cc19301f1 0x5ca32ac3e30caa) (w 0x176232cc0af015a 0xd9a33cc5cf09ae 0x1064465471388ba 0x20403e81d68e93)) (q (w 0x3f604f80fc8f3b 0x45236ac09f0da9 0x27c0e14115813e 0x1b3e04f86ce8387) (w 0x7220e2c09f0389 0x27c00341c9813e 0x1ed604f87de800f 0x229a3e9c09f103d))) (q (q (w 0x27c45247df813e 0x208604f8922903f 0x101a04fc09f01a9 0x3562168433023e) (w 0x1612203c0070b25 0x82c16d483987fa 0x8e411d8320908b 0x8ee00385328473)) (q (w 0x1b3c41ac1cd1069 0x2276229815890cf 0x1452438c39310e1 0x1262452c195033e) (w 0x2ac0b648a7913a 0x219c34448cb815e 0x6640eb48678992 0x21c606188708333)))) (q (q (q (w 0x1c2402c1c31009 0x51407e402f805e 0x20e42c148d1827e 0x71c0e080fc91ef) (w 0xcbc198890e8383 0xae41d8844a9227 0x102c0a284449247 0x35c0b949378732)) (q (w 0x24f601680e49273 0xb6a339c6730add 0x24840ea493f8426 0xabc1a449218966) (w 0x1e5c0ea494189ae 0x251e1ff842e928b 0x20441d283e30e25 0x29c283852c8e27))) (q (q (w 0x94e12982229293 0x33c06b83770c81 0xe1a1e0c3c1077e 0x13642374287850e) (w 0x2ee05d81c29297 0xe1237cc0bf0df1 0xcac4a0494d881e 0x254626b8810929f)) (q (w 0x254e1f183a506d1 0x11d216fc20b05bd 0x251a23ac3af09b2 0x24c03647978f2e) (w 0xf5e1ea83d6928f 0x25124aac0370451 0xcc0374945837a 0x255e20b821880df)))))) (q (q (q (q (q (w 0x1c2a4acc2131221 0xad41a6470b8136 0x257605a86a492b7 0x2442283c507123d) (w 0x1a42488c217042a 0x13c406f47058e0a 0x2586049807292bf 0x258e4a8845d12a5)) (q (w 0x11c24b2c1390ec1 0x85c398496782f2 0x25ae09b890a92d3 0x25b605589530b45) (w 0x120c25f82890eed 0x804064836a8513 0x25be20c83848403 0x24da4b8c0070a7d))) (q (q (w 0x27c4b7493787d6 0xfac07e496f81fa 0x117424387d10952 0x49c22244a9894a) (w 0x10d440f41278256 0x6ec378412b87d6 0x207a222c4b50962 0x107437e47d18832)) (q (w 0x25d6188874c92e7 0x21924bbc3270475 0x244c3a64979855a 0x25ee197823a9227) (w 0x1a924bec52b01bd 0x98c1f8497f829a 0x25ce144897284c7 0x18b24c0c1890369)))) (q (q (q (w 0x98c250462d8512 0x260e09988a484c7 0x1f3a06dc3f901b5 0x135c27347cf8996) (w 0x147e050851e89cf 0xf7a4b6c0b112d9 0x10f409543df820a 0x10f61fe89128257)) (q (w 0xe5a1ebc3bd07ad 0x78c4884397877a 0x36e1df80da877b 0x23c2276c7b109d9) (w 0x135442848f18f3e 0x1ddc3a487de9223 0xc9c18283428e93 0x26160e081729227))) (q (q (w 0x261e04d803700e5 0x1b3a433c32d10cd 0x1a2e34c868b0fa2 0x1044209824d0389) (w 0x215a0e2c4c70d96 0x244c3e247d189a6 0x21ce15688729313 0x13242c589370385)) (q (w 0x24dc05886cc926f 0x262e18c82d8926f 0x1e06367878101f9 0x25ba4c6c45d0949) (w 0x70c0b9846502a6 0xc94454498f81ae 0x264626985c09153 0x180c0af80b70145))))) (q (q (q (q (w 0x14ac17282d89327 0xcea4cac29105cb 0x1354236499792ea 0x266e24283f09333) (w 0x8ea4cec2b10689 0xb4a4cfc307061a 0x81c381801f803e 0x268e4ba85c49343)) (q (w 0x110e24184430cf5 0xa34110871f1045 0x2a419d471f806a 0x19ac13b8890934b) (w 0xb6416e8693058a 0x224618c87b311f6 0x18ca4d3c0d901f9 0x76a4d4c4d70992))) (q (q (w 0x260e06f81d71306 0x26ae1a983910d75 0x26b61f6820306d9 0x1f5a4d7c9470ad1) (w 0x4a407e49b18266 0x214e429815e8253 0x26ce34d808d11b1 0x10b2462c0d71189)) (q (w 0xcbc20349b5852e 0x26e609b80de936f 0xa440ee81d705ca 0xc64052833b11f6) (w 0x31438142e5813a 0x1c541c449bb86a6 0x262c22884b107ea 0x1c141c247158632)))) (q (q (q (w 0x7bc0f586908e0b 0x2c407a87049317 0x22944c9470581ae 0x26fe0e88992937b) (w 0x74403649c1837a 0x69428a41d182b6 0x26e40ee49c3832e 0xa5c12e49b983ae)) (q (w 0xbaa12ec3d103e6 0x26d2175c31d058a 0x26d6479823d07a2 0x2dc0ae81f50a2d) (w 0x28c1ff89b48a2f 0x57c0a780b509e6 0x238429649c582b6 0x271e16c85ff058a))) (q (q (w 0xd7a4e4c31904fe 0x117c40749cb8022 0x1d224e6c3e90d2e 0x1d2624184cb065a) (w 0x260c4dc80eb1149 0xd4c1c988c481d7 0x1ac622c86b0914b 0x27124c1c21305b6)) (q (w 0x9fc2b689c58342 0x22942bb89830a2e 0x260e2bf821d0af6 0xd1411a831105bd) (w 0x25c2ab82bb007e 0xe7c048830b0d62 0x8d641c89830ae2 0xb7e41d80970aad))))))))) (q (q (q (q (q (q (q (q (w 0x64c0ad86770622 0x8d426b83990952 0x8d618585670122 0x1ac628b827f1389) (w 0xb6c18e88e10a55 0x15dc358821305ba 0x87413f80eb114a 0x1ac62bf857b0ada)) (q (w 0x4e4059890901cd 0x6840ee815f0262 0x15c41cf857f01ae 0x251c2b582350d62) (w 0x264c2bb46b1935e 0x2cc16d89630426 0x56c0af81bd08b2 0xc2c2bd856d03ae))) (q (q (w 0x20e44d985709073 0x135c1cc84a90326 0x8d418585670d62 0x23dc4d789470ad6) (w 0x272211ac947091e 0x15fc2b8857702ba 0xe641cf83930cee 0x15ec2b687150632)) (q (w 0x5340ad46b181ae 0x129c35281931073 0x4dc09983cd04b6 0x1c1c1fa890d085a) (w 0xc4418b831305e6 0xa7c04c833b067a 0x120c2ba857b0ada 0x68442981dc91c3)))) (q (q (q (w 0x35c1528557007e 0xe7c49b857f0906 0xe7c4dd856e90a7 0x15c404c885291ef) (w 0x161449b857f11c2 0x26bc11a85750d62 0x1d2211ac9470ad6 0x117c2c346b18616)) (q (w 0x211642286908e93 0x1f7449948538586 0x24ca3eec45d08ee 0x8fc133841f11f2) (w 0x129425083f11232 0x1a52133c4ab0fba 0x227c483820b07ea 0x1a56050883a8943))) (q (q (w 0x7a23eec0610469 0x23861038203049a 0x1c3da81ed05a1 0x265407547b5849a) (w 0x1c5606b8714920f 0x1ec448349098732 0xcec18c809d11f6 0x241e04e8319014a)) (q (w 0x1a4249bc09d03ad 0x8a40f8820b11f2 0x7cc4ac49638456 0x178a115c22b0452) (w 0x1f2a382c39f0e0a 0xb7434985ff04ee 0xb4447c885284ef 0xb0c16c47cb83fe))))) (q (q (q (q (w 0x1fc12e85d090a7 0x26e429688a50102 0x1754019878709d6 0x17c02c80930b8e) (w 0xc7403885cb0bb2 0x128413349598126 0x1c142e5827f12b2 0xc2c255805701ae)) (q (w 0x1f7411a85ab0bb2 0x23e401180e684cf 0x1c44628593005a 0x64c0ee81311366) (w 0x163406b83990952 0x99c2d580930616 0x99e3ee823500ae 0x176417280810149))) (q (q (w 0x16aa052c5c70baa 0x8d405282e59212 0x2963ee82670b9e 0x256425089c70ba1) (w 0x15c38285cb04fe 0x17642e385d50956 0x8d427085ab00be 0x99e05287dd0956)) (q (w 0x99c21182e50cf1 0x1c52052c7dd014a 0x4943354267873e 0x9de13b869305b2) (w 0x1f4426a88590bd9 0xb9419185ce85cb 0x1542e4432380ae 0x163404a83230b96)))) (q (q (q (w 0x15c17285cf0632 0x1543e885d880ab 0x1563ee8235014a 0x1ca2052c3fd0b51) (w 0x226406a4323824a 0x24fc27484f30a92 0x1b0c18b82cd0586 0x1c1a06ac29f0e7a)) (q (w 0x164a250c4170662 0x1c1a2e4c39f0f96 0x17242d545ed87ea 0x15c1b880d50b96) (w 0x8d402f80590b8e 0x173c04a857d0bb2 0x1542ef858d0d62 0x128420340958fba))) (q (q (w 0x120c04a8307061a 0x15602a87dd0bbe 0x256183830d080d 0x208a06ac18d0369) (w 0xc9c45184a1849e 0x15ec2b683110656 0x7400c804c8b93 0xb0c16d40198412)) (q (w 0x13cc109801905a2 0x22942bb825d047a 0x8742bf857b0ada 0x6615880450ad2) (w 0x1dc1758079047e 0x9fc032805d00fa 0x1614185857f0ad6 0x25c2ab823500ae)))))) (q (q (q (q (q (w 0x7602a85750122 0x11645182c90ed5 0x4dc09981870a29 0x13603b807b08fe) (w 0x4240ac8459127d 0x74c25780df085e 0x8f429584f3009a 0x15b400e8045049e)) (q (w 0x1dc175807b0af6 0x9fc032805d00fa 0x15c2c2857f0ad6 0x7602a8575046a) (w 0x128418580190089 0x15b404b8557003a 0xbac03c80910af6 0x19402e807d00ee))) (q (q (w 0x15d42bf856b04fe 0x8d402b80550b0a 0x12bc214873a8033 0x26d44528576803b) (w 0x6ec2b4827d003a 0x75c09b81330426 0x1740d086c909e2 0x8742b6805700ca)) (q (w 0x15ec2bf80eb04fe 0x15ac18580190b0a 0x6602a8575046a 0x6400ec5e30ae1) (w 0x15d42b3823500ae 0x24416f401980aa 0xc60188962808b 0x15a428a839909e2)))) (q (q (q (w 0xd242ab828b026a 0xc2c2bd856d1076 0xa64018404d89ae 0x1454352839909e2) (w 0x2842ab81350ad2 0x7740de81bb009a 0x15b42e4804503ae 0x9da018c30b0af6)) (q (w 0x1ee2022c56d063a 0x83448b873b08a2 0x1141858031063e 0xdc4032805d0342) (w 0x1542b5823500ae 0x15c00c801d0846 0x15d42c28567046a 0x1f40a5401980aa))) (q (q (w 0x15a200ec3190d86 0x15fc00e857104ce 0x15411a85850032 0x1544848568803b) (w 0x1542c28019003a 0x1542b386b08033 0xb0c49f401d8032 0xbf411e82cd09e6)) (q (w 0xcf418b831305e6 0x19402e80990d86 0xa7c2bd856d00ae 0x15ac00e8575046a) (w 0x964292403180aa 0x5341af835d0a2a 0x39c059815908ae 0x75c098811d026e))))) (q (q (q (q (w 0x1940d0809903ba 0x15dc1528557007e 0x15ec1cf88f701ae 0x15a42b8857f0906) (w 0x15ac11a857f0062 0x15400c801d0aea 0xcea00ec0190afa 0x4e42ad40318132)) (q (w 0x1360d08992808b 0xb2a02ac2091119 0xb5a03bc3070592 0x11542c3407988aa) (w 0xb24234414b8586 0x56605780b1049a 0x11220c3c18b08d1 0x74e14083eb021e))) (q (q (w 0x1c07e81ed030d 0x211c1978355049a 0x1fb4241884f0b16 0x91c19881c4830f) (w 0x12940c387df02b2 0x1f8c24188870886 0x211c11d41878fda 0x11bc0c383070fc6)) (q (w 0x7343ef41878396 0xeb423641c58906 0x1c4c24288e0839b 0x1bc05142139022) (w 0x28e003806880df 0x15c32a42358f6a 0x1f8c21e425985a2 0x207c0e986ca84cf)))) (q (q (q (w 0xc9441e41d38822 0x1dac04886fa84ef 0x219a140c30b0d36 0x123c34242998616) (w 0x18ca16fc3570846 0x21dc07e426784ce 0x117424386f911a2 0x1ba175c3a507c6)) (q (w 0x1be0af80b50a2e 0x21d40c6883501f9 0x1dda1afc2c9064a 0x110c0e188a3064a) (w 0xeb618585850fc6 0xc2c221835f0d31 0x8d618587e3046a 0xfac19380d505e1))) (q (q (w 0x1214164880f094a 0x234c32540d58616 0x139c224839907ea 0x203c24388d106bf) (w 0x3543c583e9056a 0xc2c11a863f0c2a 0x16bc19280a281ab 0x24f403940a38fc6)) (q (w 0x824168805702ce 0x12943a9817501a6 0xc2c12184850592 0xad41af4235827e) (w 0x24c11a878b07d2 0xa6431f86150b0a 0xc2c46b8781027e 0xa66489878a846b))))))) (q (q (q (q (q (q (w 0xec449184e70826 0x1e0409f82350572 0x130a11ac30b11ae 0x159c2088329038a) (w 0x2604261435f8b0a 0x1a6420884430652 0x1844c3443d8616 0xcac4a080a10aca)) (q (w 0xc2c21e86150bbe 0x17fa1afc30b06be 0x152c289848105d2 0x7cc0fc85490a9e) (w 0xd6c467868303ea 0x185432583510422 0x219c31f86570c02 0x112422583cd0732))) (q (q (w 0x1e0408c813f082a 0x235c157826d0846 0x4fc3e785a8827f 0xc2c4bc830b06be) (w 0xc2c0108054827f 0x6341f581b48043 0xb24178880f094a 0x84a02ac30b090a)) (q (w 0x22f4398418d85d6 0x260420e84c283e7 0x24c38b41f99232 0xba604986e28427) (w 0x2232175c45f0041 0x1d4425287f908be 0x223a178c16500ce 0x219411d412b8256)))) (q (q (q (w 0x156418583e9087e 0x43c210844886bf 0x840da823f04c2 0x203c22f84871232) (w 0x1624095835f0ea2 0x863e8846d0616 0xbc2095c2af10c9 0x98417542f18616)) (q (w 0x2662175c30b04c6 0x9340f6435f8742 0x105648c897287d3 0x234a210c8d70f01) (w 0x10f62d881cb1126 0x1d34198832f0f89 0x16e221ec7e3087a 0x16c221ec43d0afa))) (q (q (w 0x115e2e283190cde 0x152448d84050d3d 0x14a428986a50a3a 0x1dfc0eb8799051a) (w 0x684364833b11f6 0x16c43d987b10132 0x171441f83190846 0x16dc2da843d08ae)) (q (w 0x115e17e833c880b 0x11543604295852a 0x4041b1835d043e 0x1a944e181dd07be) (w 0x14ac46b87810232 0xcec19c828d05e6 0x1ecc04c877f052a 0x16242dd85c50e3a))))) (q (q (q (q (w 0x16ac211848f0b5a 0x16d42d8843d080a 0x211c4bd421f8b6e 0x17143f181cb0e9a) (w 0x1e943d4895c851b 0x12ac00c440586a2 0x6420285b88033 0x75c0ee81bd07be)) (q (w 0x20fc24781a10efe 0x108c0aa87b30f62 0x6604c831911f6 0xaa435281a51005) (w 0x4642b482a98152 0xce447d82f30842 0x16ac04c877f0676 0x20fc10e84230b12))) (q (q (w 0x6418c87b30f62 0x662db821f051a 0xcec47d877f0551 0x16d210fc3190f66) (w 0x4c422440198032 0xa3619d81dd0516 0x59e3b8816705a1 0x12c41fa80990519)) (q (w 0x64c408847707c6 0xa3616f83190d46 0x267c04c8709108d 0xaa614681930b8a) (w 0xf8c15484a30b89 0xaa418c88328553 0x16d400c828d05e6 0x264c009835a8033)))) (q (q (q (w 0x16e4341821706a2 0x10ac2148569003a 0x16ec2df85ab0d86 0x77408e85ad0b6e) (w 0x4e19d88fb03ae 0x4c24183110981 0x4e0eb81b90b8a 0x1d34021808d00a1)) (q (w 0x120c33d83f104d6 0x16fc2e286cf008a 0xcec14581310b12 0x640c9801303ba) (w 0xce2009c0991346 0x4c17980991346 0x10e479852a8027 0x1460ee89b90852))) (q (q (w 0xcec47d80a90b7e 0x26418c87b1107e 0x4e00c81930026 0x267c046c3310e99) (w 0x2242135c483094a 0x24cc06c80fd01fe 0x12c439983f50b72 0x12944c68477090e)) (q (w 0x16242d6833905e6 0x1c7404c828d8b76 0xaa62df826b0b8a 0xaa216fc125085d) (w 0x1eda009c0190026 0x114433242a988ee 0x5a42c643df8e66 0x101600c85be82d3)))))) (q (q (q (q (q (w 0x740eb81b90829 0x26b411d44158326 0x58c19782f311f2 0xce4144877702ca) (w 0x10540eb81b90392 0x64c36185b103fa 0x642e289750b12 0x16aa009c4050026)) (q (w 0x662b485ad120e 0xcec3bf8137088d 0x1b3c08c81dd0f66 0x16ec00983190032) (w 0x10140c985ad0b12 0x9ac2e240138132 0xc6414640198026 0x4c20280190132))) (q (q (w 0x1ccc15487628027 0x4e00985b48033 0x2640ee83cb1285 0x1c7c3bd88228233) (w 0x6f43cc89428393 0xcec05481c9043e 0x171438e877f11f6 0x16ec2d684230992)) (q (w 0xc8c25340a98132 0x7744a181931386 0x3404141c98132 0x1eaa006c05f00e6) (w 0x60c33e800d0172 0x270c28a81d70302 0x72409981370856 0x14ac29685030a46)))) (q (q (q (w 0x1b0c17b82910ef2 0x16b447d83390676 0x17e2df80990b76 0x64c295829b0d39) (w 0x9ae04c81dd0392 0xb6a146c2130ad1 0x15c3d780290296 0x3405c894700e2)) (q (w 0x247c35285010306 0xc4c18b809905fa 0x1060c180408297 0xa6c3bc86a509fa) (w 0x75c146814b067a 0x15a404c85bb0b5a 0xa3618983170b7e 0x17a154c29b08ad))) (q (q (w 0x17e04c833905e6 0x4cc09b89c30519 0xc5c29582a504d6 0x2642df82a90b5a) (w 0x1384241805f0626 0xccc00980a908d6 0x16e2135c5bb0ad2 0x48439c8707082e)) (q (w 0x7744a189c3024a 0x75a146c0990b76 0x4dc35289c30082 0xbcc4cf828d0266) (w 0x14ac11e84fd04d6 0x17c18883170626 0x16fc24182a50552 0x2642b480a909c2))))) (q (q (q (q (w 0x16b4199801308d6 0x1a0a02fc5b70b76 0x195a135c3f9042a 0xc644d2428d8f62) (w 0xc8e0c0845a85fb 0x23ba1e5c4e50a41 0xbdc19c44058bda 0x1df416f44158626)) (q (w 0x15a216fc1a51386 0xccc00985bf0152 0xb7401487ae8153 0x60c006894700e2) (w 0x4dc4e186a5126e 0x15a429581c90266 0x218415484150b76 0xcec148833905e6))) (q (q (w 0x120c24784048393 0x24da202c2a90b5a 0x4dc4e186a50082 0x143c27d852b0266) (w 0xb7c4a140418552 0x101419a804103ba 0x16b42dd85690a56 0x120c15282a9091e)) (q (w 0x120c0e483170622 0x1054054842309c2 0xd5c199801308d6 0x23ca009c09900be) (w 0x474481405f87ee 0x1dfc0d086c903ae 0x72610689c68153 0xb7e1df88d30c81)))) (q (q (q (w 0x1da428981231001 0x34216fc2df11a6 0x4611482230022 0x8a42b18507004d) (w 0x234c3b4835107f6 0x247a068c29f0422 0x88c12b80110a46 0x88416e4223867a)) (q (w 0x88614a891f0676 0xb7413782f70f5d 0xa5619d833911f6 0xa5448f829d08ad) (w 0x13a427c82210072 0xe6007805909d6 0x2604451832f0eed 0x1f8c344844303a6))) (q (q (w 0x1cc20e9c5670992 0x56c02e8065077a 0x4dc0998515029a 0x1b240d0852b0852) (w 0x176148856d082a 0x1961d581fd0461 0x15ec0e9805d0afd 0x23ec0aa801d0af2)) (q (w 0x17619c82f30676 0x23ec19d856d0151 0x10a054c7b3134a 0x19bc05480eb07ee) (w 0x23ec02e8585134a 0x15b40aa801d0af2 0x201436740438af6 0x1760a881750366)))))))) (q (q (q (q (q (q (q (w 0x4c054c7530add 0x88a021c0430ad6 0x34614f821101a2 0x3ae22a82d506e9) (w 0x10b447681031131 0x4840ed4103867a 0x1de428680a70266 0x1e341b341038206)) (q (w 0x1941d581fd0516 0x1ce41bb8577069e 0x15b410582170206 0xb6c18983170af6) (w 0x3442b8803f01d6 0x742bc82a50aae 0xfd42bd856d0026 0x13242bf84830e0e))) (q (q (w 0xc642c283110e9a 0x26400980a90086 0xb1c03184f68087 0x218416c806d00e2) (w 0x1eba032c2dd042e 0xb6403682c500c6 0x7b2081c8fb10c2 0xcbc23481d3800e)) (q (w 0x104c0ac80fd0316 0x6e43bb84bf0512 0x110c0c98355126e 0x13243f18689110e) (w 0x62e2418043003a 0x40a110c67f0cc9 0x1c416e82930052 0x1934081c33b00ca)))) (q (q (q (w 0xce411082f30316 0xa94032418b8086 0x62c24180430442 0xb74014803880cb) (w 0xa6430807100da 0xe602180650baa 0x19637f80b71395 0x10c110828d0205)) (q (w 0x14ac3cc81188207 0x23ec4308415043e 0x6208cc66f05fa 0x14435684e1039e) (w 0x177c17e81190846 0x11ac01c828d0206 0x23ec19d88610666 0x66021833905e6))) (q (q (w 0x10c00c87170ba5 0x1c5c0214019803a 0xdd424187648073 0x78c0f386010396) (w 0x270c0a5893680a3 0x4dc099852b11de 0xcf421882f30552 0xf12081c313062e)) (q (w 0x270c0d283e106a2 0x1044a181dd085e 0xa6c28785430a56 0x17641528103066a) (w 0x120c26284c907ea 0x177c2ea81cb0e9a 0x10c24780510072 0xc4c18b83190622))))) (q (q (q (q (w 0x25fc0ad40398032 0x18415481370266 0x1b22028c4310342 0xa9402883350082) (w 0x131426483f50c8a 0x192c0e5874d0906 0xe432085d30bde 0xc4418c83170626)) (q (w 0x66021801d0032 0x1b9a01cc0290085 0x5d40a881730176 0xe42cf83c100ba) (w 0xa201cc0190026 0xa60218039051a 0xd6c05981f10d55 0xd4425383cd0f4a))) (q (q (w 0x1061d586ba8073 0x17449b81b90cb1 0x2252028c1750326 0x4c00c80510df6) (w 0x1d4c2a840518086 0xa418c80510177 0x10c04e80190026 0x6600e85788027)) (q (w 0xa02014c7530a71 0xc2c46c831110a6 0xe405987488087 0x16d201cc3510f36) (w 0x18403740518026 0x16ac2dd85ad0326 0x16dc46987690246 0x11844c241038b62)))) (q (q (q (w 0x40c3a884a507d6 0x15a42db8769019e 0xc2c2c485b90b62 0x144235817d09ae) (w 0xdc050855a8207 0x7c44708227129e 0x15a42d5821104b2 0x117c26b85b90b62)) (q (w 0x40c1858951090a 0x25542ad410380a2 0x46622585270516 0x64c4c380570071) (w 0x4c40a081dd0ab6 0x24c1fa80cf0232 0x108410888d30ed2 0x16e42d885690b6e))) (q (q (w 0x40c26b830b0b12 0xe623583b900a2 0x117c0b382070a65 0xe41f1888512a2) (w 0x14426b830b0206 0x40e18589cc8073 0x135c09589130475 0x48e48988a28233)) (q (w 0xe415c81030231 0x1cc201cc0510616 0x16fc1fe85c507ee 0x16c401c80510422) (w 0x16dc3c485c48233 0x4642dc412b8b7e 0x14dc1e382a68233 0xf44295851301be)))))) (q (q (q (q (q (w 0x506217843107a6 0xd1443981fb12ed 0x11415d80a1045a 0xfdc10588f30282) (w 0x9ac1fe85c50256 0x87423583b50b6e 0xc2c2df85bb0b5a 0x4642b480130b6a)) (q (w 0x71437a412b8072 0x3e42d5414b8996 0x117c3a2836d094e 0x21ca07cc05708c6) (w 0x1d8c11d80450142 0x171407c83cd07da 0x209c43680770296 0x16fc185812b03fa))) (q (q (w 0x46400985b50b12 0x19ba01cc5b90072 0x13a203bc8d3095e 0x29c22d8505029e) (w 0x2522053c3c5095a 0x3e621688ed07a2 0xeb208cc0130ae9 0x48a095c4d7027e)) (q (w 0x48e08182b912f2 0x52e26b813f0469 0xcb41f8823f03f1 0x120c26586990886) (w 0x19c2b741678616 0x120c3f181588317 0x4fc09581a58b52 0x135c02a412b89ae)))) (q (q (q (w 0xd2415a88a280ab 0x212a0e2c4d7129e 0x55402a81c50122 0xc2c09141c58616) (w 0xc440e2412389ae 0x48c2b88077125a 0x4ac2bb80a90ad6 0x2462091c1190072)) (q (w 0x110c0e1897300ba 0x159c2c284cb0d32 0x48c08c830b0072 0x23c405a856a8257) (w 0x6ec0de80a91216 0x1d8a0e2c57b0ada 0x155c09c81d91172 0xc441a280910142))) (q (q (w 0x71433886ad08ee 0x23cc10b80f90516 0x15b43c4826b0e72 0xfdc1a8857b0616) (w 0xe5c09b876281f3 0x1ce447982171216 0x6ec1fb878904d6 0x3e42bf41c5837a)) (q (w 0xe4091812b0aee 0x26a413340f98232 0x114c49441238026 0x1ce434184b1042e) (w 0xb72095c1bd0376 0x18c30141d986e6 0x3ac10b80a71216 0xd4425787390d06))))) (q (q (q (q (w 0x163a0f1c1bd0376 0x18402641e78ea6 0x4ac0ec8379042e 0x6f40f385cf03c6) (w 0x4c1a8862b0bd2 0x7e6049884a809b 0x48c0f385cf009a 0xa62026c0130c4e)) (q (w 0x40c15c88d90146 0x4fc185815501aa 0x6940a585f309ae 0x135c09f8013091e) (w 0x28e01c80f9009a 0x19dc163891b12bd 0x7641bc821705b2 0x3561a887b10256))) (q (q (w 0x12bc0f188d30c15 0x19403189c08247 0x1ec4000c0d50002 0x2182091c3510246) (w 0x48c095c5e110c6 0x218403280d48247 0x236434d83110122 0x1b206ac3510246)) (q (w 0x1e8c0ca85f702ae 0x48e1a881db03ae 0xd2415a805511d1 0x24404d883b1282) (w 0xc4418f831d0246 0x55426b830b0d5e 0xc2c26b812b01aa 0x3563a9853e80ab)))) (q (q (q (w 0x10a091c0350fb5 0x3542e5404389ae 0x1572021c0770086 0xc4434a80778542) (w 0x17da09fc5cb125a 0x64c0cb891d0166 0xc7404981db03ae 0x234c49684030802)) (q (w 0x135c095813f01aa 0x15402183510616 0xe407c804d0146 0xfd409889228257) (w 0xc4404884b703b6 0x10c09588d90d36 0x13426b830b00aa 0x10e07c80a30072))) (q (q (w 0x84433784af0e61 0xae44bc898880ab 0x40e26b830b0206 0xa42e8805503f1) (w 0x28c02181030c0e 0x10e07c8039009a 0x2402026c2c71165 0x15639c8683042e)) (q (w 0x6fc16281850645 0xc275851d0a5a 0x28e10b82dc8007 0x134487824f0005) (w 0x17a425d8331065e 0x13631981b90c56 0x152081c2c705b1 0x18cc2f4804d0bda))))))) (q (q (q (q (q (q (w 0x26fa026c351078a 0x134032c06500c6 0xf1413580a30206 0x1362f4862b06a2) (w 0x28e0a7805b03a1 0x85c051806500a9 0x1561a883c50d06 0x1bf426283110099)) (q (w 0x18ac2f4805507ea 0x1360dc86330906 0x134095c1e70b9d 0x233c079404d8026) (w 0x7e409540f38422 0x136009862f009a 0x197c02a86510eb9 0x59a02ac1b90c9a))) (q (q (w 0x1eb209fc1550086 0x13c41e889bd0e4e 0xf1405183510006 0xe32b826b06a2) (w 0x28e10b867f05b5 0x195c05180650005 0xd441e2830b027e 0x3e401c8043009a)) (q (w 0x197c24180548007 0x3e402180130006 0x1ffc1e6888e8007 0x1742f940558c02) (w 0x4c1858699091e 0x2ec2ef405d814a 0x154001805d00cb 0x3e40218039009a)))) (q (q (q (w 0xc0fc80f88007 0xc2c457869880ab 0x134001805500ca 0xe02180f90072) (w 0xe00180130c85 0xd4432681e30001 0x2dc16a80a68003 0x1ce43cf87b1042e)) (q (w 0x41fb81c50f12 0x21e42fc400186a2 0x13400081f8809b 0x17643a985528003) (w 0x17543a9853080ab 0x1760268055038a 0xf0c0a087a312d5 0x23cc39c87cd042e))) (q (q (w 0x9ac3c481070ce2 0x402e805507ee 0x3e2000c04d0026 0xa42e8404d8426) (w 0x10c0018001009a 0x2542000c03901f2 0x108c4b6830b031a 0xfb431684c08007)) (q (w 0x70c241888f0996 0x161444783ef0ace 0xa014c0010232 0x844398400389ae) (w 0x2684034404387ee 0xeac413886d08c6 0x10c2b8404d8616 0x464001857f009a))))) (q (q (q (q (w 0xa40aa80010072 0x209c23180408053 0xa4054856a8083 0x84c09540298072) (w 0x30c020404d8026 0xfb419488a88083 0x197c44784cb0c9e 0x1424013405d8616)) (q (w 0xc8414b853d0452 0x1154162837911ba 0x9e108866f11be 0x9a032c2130051) (w 0x7941df83fb07f2 0x9e10888df0e62 0x134001801300ba 0x21b436c85ca80bb))) (q (q (w 0x17cc020860c8147 0xc2c009848f00ba 0x22b40514041809a 0x19402080550086) (w 0x402680030616 0x15e4000c0290072 0x18a41fe864a8007 0xa014c0130002)) (q (w 0x28402940418426 0x1c42b0802d057a 0x135c21080930542 0x972026c30b0b3a) (w 0x26e4296808100fe 0x271c27884eb063a 0x1c400780590066 0x14e13f8093128e)))) (q (q (q (w 0x19042f7804d0c8a 0x15c2f1404d8c6a 0x174c0268609128e 0x167401c80290082) (w 0xc00980010c52 0x251c02b86d88053 0xc01480410ba6 0x74000c0010072)) (q (w 0xa60e482dc8007 0xc00981e700a1 0x112c35a83488027 0x64c10c82af050a) (w 0x135c18584a90712 0x156a01cc0d9081e 0x3642d885270542 0x71c047812e8083))) (q (q (w 0x22c097404d81b2 0x14604881d70372 0x64c028804d0691 0x203c252843f0882) (w 0x13606c840f09ae 0x64c02080930dc1 0x117c16888150f36 0x103c2b48039009a)) (q (w 0x135c00088d70842 0x162400180130616 0x5440b2874e8073 0x26340f5838a8083) (w 0x108420780d90082 0x135c01c80670b12 0x4c001830b0002 0x10635885c48073)))))) (q (q (q (q (q (w 0x16242e284cb0d15 0x1e1c38084f0809b 0x16c402985be80a3 0x102029c5bb0b6e) (w 0x14c00980010b12 0xe62d680390ad2 0xc40e85890bc5 0x231201cc0130072)) (q (w 0x19cc00140418162 0x14e001818b0072 0x5d449d88cb0381 0x22540d981b1013e) (w 0x22b401c80030002 0x49c4a6403980a6 0x14e1a9838d07c6 0x26e44a387f30f0d))) (q (q (w 0x15a402685bf0126 0xc2c02985bb0b5a 0x1b3c0c980010072 0x24d2026c0130006) (w 0x127c29980538192 0xe40018353009a 0x324299404d8002 0xc026879b00ab)) (q (w 0x1624001881d0072 0x7a4438404d8b62 0x13400183931376 0xe4c02080010072) (w 0x1060008039009a 0x4c18581ed104d 0x26ac05580030192 0x600080390082)))) (q (q (q (w 0x1c742df83df0b89 0x1702001c5b50b72 0xc641ef40138002 0x16fc14f89968073) (w 0x17042b4809d030e 0x19ba020c5b50002 0x1042da85b90e3a 0x13600089908083)) (q (w 0x1342e084c70005 0xe2d880410002 0x10633081070cb5 0x842e0404d8c76) (w 0x17600184d70002 0x41fe81070cc1 0x11b4000863b0cb6 0x1354265804c80cb))) (q (q (w 0x402e83b700ca 0x841db404d8006 0x191c010c4d51332 0x1360018001009a) (w 0x402680210c21 0x233400940218006 0x6ec35240218042 0x18ec0208646809b)) (q (w 0x135426b84cb0c22 0xe00080030042 0x8600984d310ae 0x4c466801d0005) (w 0xa7c38e80308083 0x842da84c70b7e 0x862d880130082 0x202417282f10039))))) (q (q (q (q (w 0xe010800309aa 0x19c3ad40138026 0xc61eb84968043 0x10619383030689) (w 0x1e202ec32b1339 0x1aca032c7fd04e2 0x156415f407985fe 0x98a03fc243048e)) (q (w 0x121403f82b9104e 0x2841a182c9060a 0x165a03fc305068e 0x2b44d340818002) (w 0x1b2045c3530716 0x1442007c071001e 0xf5a047c7a10f26 0x231a04fc47d08f6))) (q (q (w 0x42e640a3875e 0x29e2638972814b 0x2a605880ad050d 0xbcc05dc1a90d6d) (w 0xb1417182d681b3 0x46612b825281f3 0x49e1e7842b0021 0x126a095c48902b1)) (q (w 0xda209fc2d305e6 0x4ea0a0c0b10156 0xd6409f414b812e 0x1ff43fd413f83e2) (w 0x5961f6836c82b3 0x2c405583a30d75 0x7c4336853e82cf 0x2c40558724830b)))) (q (w 0x14ec06887e0830f 0x157c20e826d0a26 0x10b42c4825b0726 0x1439e86c305c6) (w 0xfd42cf859101ea 0x168c14f8567013a 0x1a3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,9335174022961997086807),(3,119860593524869),(4,9664757776),(6,270233571573309445),(7,2147688453),(8,11953940563712092479558),(9,1139536063473451095),(12,1139509668617052184),(14,139103724535895),(15,120959433744517),(16,1031425481885761669),(19,4649088469963991867465),(20,279806489139381418888289337348),(23,17593863905287),(24,2535603291981519605144082547425326),(28,4685981958111478079561),(32,123709756670112),(33,572019281995948105),(34,92368641335345),(38,2576128490155799620174094440710188),(39,936845489248239752),(40,122406432757871134803902470),(41,1062975421308903557),(42,125906229461157),(46,1013430876330262673),(47,572019281995980887),(50,463918595811434566),(55,2150185503940344160183768146190356),(59,810727102663262233),(60,563012082607071292),(63,1153060607929073883),(64,16979878009),(66,563012082607079492),(67,16912310332),(69,8781690636507039613100),(70,140754603188431),(71,14610384314611676856352),(74,1139532215585505332),(79,37783470270965980770877486),(81,16712081577),(82,139100301500468),(83,77078356174462170967818414),(84,127558852608163),(92,1315079681447600132),(93,8523849820),(101,68915560935102388437680260),(102,1026919682631049348),(104,594283460771918658326741393481),(106,109963310866504),(108,14832099453),(109,279808000370424893023302664236),(110,69827377856572),(111,1819524075560099884),(112,8523726907),(117,495452590235639891),(118,1806001728584532012),(121,31133455808768452505681924),(124,51133398310982),(126,102266259734690),(129,6308945939),(131,4685981958111746515017),(137,828761849185280148),(138,76171182117838041390874820),(140,51132458672198),(145,454903699236659205),(147,802222928558244470100425490481),(148,860289795288826018),(149,1148538315328815267),(158,53330340872217),(159,5460799251301416796197),(160,129757943210147),(164,495452590168531017),(165,11216124826914795126817),(172,463924642991120452),(174,454892702778163205),(178,9335083949870273822884),(179,132506520723619),(180,103366442377268),(184,1121527164670107874),(194,7379584911185092993032),(195,127558718431395),(200,1157563659545428159),(204,68723637968928),(225,140200551743650),(230,140754200436937),(233,981900731069595810),(239,1081411),(244,13221773444),(245,13355991172),(246,14161297540),(247,1859716),(249,77380661150554419477798982),(251,563012082338439193),(256,8560320698774204096645),(260,1026932878649892996),(263,508963389319012425),(265,434201),(268,13826064583),(269,15436865735),(277,144296506903556983148246651605430898327556),(284,1576329145255452749),(285,119860593524904),(286,15053020595190753755202),(288,13758644356),(290,13892862084),(292,6510313552),(293,14698168452),(294,119860593524899),(296,486444291670548557),(304,140754468610253),(315,77380661420846272550281435),(316,38387453479846891496267846),(318,1842030525603495980),(319,572019280922140745),(324,1153061709319626942),(336,4899151889),(341,2271892347914856037619194541916176),(367,313080715180081920597080500675855549800514),(372,3556974600),(373,77380587588826834210005192),(374,1135030266366763212),(375,1144052860663341242),(391,9298167939327006965956),(397,122408425186410819356295234),(431,1139547611097506017),(477,563017031214809165),(482,56631426015279),(484,121504424476780),(485,1463706163987136516),(494,13429734148748914294828),(495,4685981958111276752969),(498,77380144857964065217847501),(500,981900731069595780),(505,1135039063399170220),(510,17114833121),(515,981897982156111924),(516,136901815607429),(526,1080995317645164718),(527,1144046262788145326),(545,1153061709319733421),(546,314473646016437503046470615084),(570,1121528813467402409),(576,123616465476733269268643844),(582,1144052860663316666),(590,16846266557),(604,68725987065881),(622,572025878461669447),(629,1787965337157812228),(630,38387896282777701094899756),(631,1769972931565568044),(632,1823994134176776196),(634,508960090381426720),(639,3318043),(640,3252517),(645,572025877991931983),(648,1783483730447679532),(650,1819512527466643500),(653,3350833),(655,1148550411231920273),(657,3252549),(661,14942340130748496445506),(662,14610298737421724516418),(663,68726725271643),(664,1081451),(665,1376388),(666,1157557610486235262),(668,15301902436),(671,13422854216),(674,2271899778577775274351287710793772),(678,16912515196),(680,17046732926),(681,16107208816),(682,1081430),(687,15436120166),(695,1081368),(711,15033466976),(713,12080676916),(720,68727664844845),(734,68726724984891),(747,62129655382033),(755,16711983273),(757,1117012568181407864),(760,1148555906038276244),(762,9932873797),(765,8486403092793753395252),(766,16644079736),(769,55528894341140),(783,8892375602350102462660),(795,8389492795),(809,572025879736918076),(812,12752191651),(818,463922444504809545),(819,463924093772251215),(820,69827377741886),(823,56631157776457),(826,1148550411231920335),(832,71334740735372763992096820),(833,60480052568134),(835,13540387581146570522690),(838,140204713124072),(839,1153058407294869673),(840,1044962122311188649),(843,139102315454665),(848,16711753897),(850,262470492037476332793191841836),(851,103366442524820),(852,1071984270166769833),(859,69827377725500),(860,136901613223960),(862,81917643235364),(863,563000534983155737),(865,508960090515644448),(866,2271904730338006202848682145497134),(867,108307264643142),(869,1153061709319880926),(870,1148550411634622633),(871,1139514621721690274),(872,68725986951200),(873,68727664902197),(874,76171182117838041390874757),(875,563012082606768164),(877,1148555905367113890),(878,68723033899040),(879,68727664943149),(882,563017029805252677),(884,136901345706132),(885,563009333827764284),(886,1148548759614873695),(887,75318694191124),(888,314470321470415540720478142508),(889,572019281996005463),(891,756683907134595081),(894,1153061709319880894),(897,1044961022799282309),(901,62126433706001),(902,68723033915417),(903,563003283762225177),(904,68725986730009),(907,3557031961),(908,572010485164728352),(909,8389402718),(910,139649251811423),(912,563017031214735452),(913,563017031214342189),(917,8389001241),(918,59380406312996),(919,60480052420678),(920,60480052453446),(921,572024230469492830),(922,1044962122512515238),(923,631419243840446821342454792354),(925,66496380738436621734060102),(926,508960090381426713),(927,136904701452472),(928,572019281996062758),(929,69827377872990),(931,563017031214735420),(933,136904701681848),(938,572025879736934494),(939,69827377856604),(940,138551150108844),(943,131403989008559),(944,4685981958109867147281),(947,56631627399206),(950,69827377872958),(951,77380661380303427791585442),(953,572013783632502857),(954,563009333827960868),(961,1148557009912176828),(962,120960373399685),(964,572019281996062790),(967,508966137896763471),(968,8389484636),(969,8389361723),(970,8389607521),(971,572024230469533743),(973,103366241058964),(974,6241632277),(976,68725651120160),(978,59380540940324),(979,463924644064911433),(982,59380540940356),(985,8523595835),(989,572024229395554336),(990,69827377455136),(991,436892599463755784),(992,1613989),(993,436889300592959505),(994,1026940575633997924),(995,631425591586668718407550746814),(996,14765670469),(1001,9408979025201559150754),(1002,119860593524822),(1003,4649056922773817245740),(1004,2576128491365168170659189658861612),(1006,9335092931772841107481),(1007,77380587633858430155210914),(1009,1153061709319905485),(1010,9408965499558397796542),(1011,8389115936),(1012,68726725247067),(1013,77380661420845722727334094),(1015,140204444623080),(1016,1842000837849948164),(1017,40134322102279),(1018,463926291117498400),(1019,563005485335814217),(1022,56631426162767),(1025,32988368936977),(1027,14966915271),(1028,139104932864184),(1029,140204444491960),(1030,4686036006804967432240),(1033,563012082607030325),(1035,572025879736918108),(1036,1139547611097505976),(1037,1121526065091354820),(1038,12148080789),(1040,9408965508355497230498),(1042,563012082741321796),(1043,125908847050953),(1044,563003285842878496),(1045,4612194978516762697760),(1046,53332488618009),(1047,6509994009),(1048,6509764628),(1051,1013431976714698897),(1052,32989308690452),(1056,9445881516150522241214),(1057,125908175888532),(1058,8560329705971310583890),(1059,1153061708514320574),(1060,1062977070777835684),(1062,140204444623049),(1063,1148557009912316094),(1064,140754200355017),(1066,131398552535110),(1067,140754200436967),(1068,140754200355045),(1069,140204444549345),(1070,136905372795105),(1071,9335137996365948010660),(1072,6308945987),(1073,1153045214430625887),(1076,4161241113),(1077,8389115929),(1079,4026925073),(1080,1040457421158785193),(1081,1013430876330598560),(1085,62129789542417),(1086,1135039063399170237),(1087,136904701313193),(1088,12818587708),(1089,8892375602350102446216),(1092,13503584177088541343783),(1093,140204713124024),(1094,139103322128580),(1099,69822882502617717389164677),(1100,15053034108739421585474),(1101,9408924972660920205478),(1102,67623992074276),(1103,127008962560169),(1104,4612235519709502054470),(1107,563000534983155748),(1109,8560068465856640852101),(1110,1220633),(1112,121504558719036),(1114,950360688592978068),(1115,262470492037476336092465086468),(1117,490936345016475718),(1119,4686036006804967399511),(1120,131399223705680),(1121,1031445275041407124),(1122,1044962122311205033),(1123,16712007849),(1124,140204713124062),(1126,17181909173),(1127,56630687899667),(1130,1148557008368713906),(1132,9445818456959444811977),(1133,6510305367),(1134,311992929976338370547801489474),(1135,56630687973449),(1136,125908712800453),(1137,572013784035156041),(1138,68726725287996),(1139,563012082741321764),(1141,1148557009912447198),(1146,2576128491667288936085707345477676),(1150,139104932995304),(1151,139104932995241),(1154,16711999657),(1156,8892371067959182630999),(1157,3910970977696532979718),(1158,508967237542551600),(1159,1008926177124515936),(1160,1139547610426384585),(1162,572024230469533775),(1164,12685050031),(1166,103366241099940),(1168,906210496653181138926179958844),(1170,990906280721301637),(1171,572025879736934462),(1173,1062976521022226633),(1175,495452589698654259),(1176,269899643983874462136911577092),(1177,8781690634855623934039),(1179,53330475188249),(1180,1040435979876712617),(1185,53330475089945),(1186,69827176136751),(1189,136905372737705),(1193,9335137994716478775460),(1195,1148549312122781895),(1197,9445818456959310471328),(1200,1677885448),(1202,572019281995833361),(1203,17181909161),(1204,60480052453383),(1207,631419546256495266526410383522),(1208,981897982156275784),(1209,77380661434356521609183406),(1212,1153045214430617801),(1213,1148540514352070824),(1214,314468809833471633322033012780),(1219,40133852299281),(1221,1044962118485688452),(1223,77077581330115491655917730),(1228,139104932921569),(1229,77380587588826833874542796),(1232,1044961022799741061),(1237,127008962584740),(1238,1139536614974398628),(1240,38085332759437676372172844),(1243,9408843893572164288564),(1244,14905541230839514759200),(1245,1044962122512277637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2661548,get4 s2661548 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2661548 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d61b4818707e5 0x130c27184830989 0xc441fa84af0b52 0x42aa41878372) (w 0x164418d80de8317 0x3440a0418d8b3e 0x138c1e784c30b36 0x6342d480810b4e)) (q (w 0x10b409b83cd04b6 0x108c0dc8187121a 0x1b0c188829f0666 0x17f42b3873d013a) (w 0x1e3c35240d1800a 0x16440cc82fb0926 0xb8c04e81d70b3e 0x159c4a18133026e))) (q (q (w 0x61c0c585a6830f 0xa7c00286c30e7a 0x14ca0c3c567013a 0x23242d4418d82f2) (w 0x16942aa83110632 0xa7c19d8005030e 0x5a20c3c567013a 0xbfc27a4169836e)) (q (w 0x169c0fb8566832b 0x5e432c4187830e 0x61c06881b90b12 0x2ac07880f481a3) (w 0x90c09540f58162 0x62c2fe412b848e 0x169a0c5c005030f 0x5ba0cbc18b00f2)))) (q (q (q (w 0x2bc2c681970326 0xd8a0cbc0570156 0x1baa0ccc7750bea 0x65c0cc8157027e) (w 0x15c0c585a7079e 0x65e17a87e882af 0xb0c3338481047a 0xfcc12782691186)) (q (w 0x165c2af836d079a 0x18c02d89ab03fa 0x2c4055800501e2 0x15c2d3859f0b22) (w 0xdb41e688e48333 0x64c2d380b103fa 0x163405580af02de 0x159c0ab859b0332))) (q (q (w 0x3442ca842300ae 0x1429940b18316 0x2c4418856682af 0x2dc396815c8163) (w 0xfc004406380c6 0x14098813901ce 0x16241d980ad0156 0x250c05880d10b2a)) (q (w 0x6e40c6865881a3 0x159c058800501a2 0x3ec07881688163 0x576196834281a3) (w 0x14068817b0a65 0x68c329416982aa 0x6360bc880a8317 0x2c42cc818b0b52))))) (q (q (q (q (w 0x169c0b485930b12 0xea42994169800a 0x5a42cd842301ea 0x5e40ab40f5800a) (w 0x2c42cc80f51012 0xd1a058c005030e 0x2c40db40f58606 0x15ba058c0f101f6)) (q (w 0x2ac057816f115a 0x159a055c0050162 0x1405585930426 0xc24181824c8157) (w 0x55e1ce898a8163 0x8b4119803f0581 0x7a403482ce82d3 0x61e055815503da))) (q (q (w 0xb2a0c5c3ab0229 0x1a3c11681690682 0x7b40f581e90846 0x91412589710766) (w 0x61c2c980ab0482 0x2cc0c9891c82d3 0x6661e787750936 0xbcc0cc818b0f89)) (q (w 0x17f4000854d0596 0x7a40f7842302d2 0x92c4b887d503da 0x164c0558241048a) (w 0x11a20b4c533030e 0x5ec43f418b82a2 0x4561d481148333 0x154446a81f70a99)))) (q (q (q (w 0x6642af81ef0072 0x1f540b481ed0ade 0x2ac1258241048a 0x33c3a041a582a2) (w 0x15441d481730a72 0x11c440588c70322 0x11a40d2890f1012 0x5ec0cc855f02a2)) (q (w 0x90412281ed03de 0x33e29980ab0496 0x157a0abc0ab02ad 0x9143ea815711be) (w 0x2ac12081690496 0x646446890e82af 0x7b40f483c90595 0x15341e780ab08a2))) (q (q (w 0x108c0f781150a72 0x2ac12081e902ae 0x1fac188866e822b 0xe42a88483098e) (w 0x45400e855f0846 0x90412287d5019e 0x6440b480ab0496 0x9140f4824b022a)) (q (w 0x14cc05581ed0482 0x7b40f4830e819f 0x90412287d50002 0x33c2fe80ab0496) (w 0xbcc0d686be822b 0x1ccc07588de82af 0x153423c816907ee 0x1f5406785fd0002)))))) (q (q (q (q (q (w 0x2ac1258241048a 0x6bc3cb86a481d7 0x1d1c18082f9033a 0x14e439083cf0323) (w 0x9fc075855f10e2 0x7a40ef853108f2 0x9143ea80010a9a 0x17f4055824b0482)) (q (w 0x1d1a075c169019e 0x42a681998352 0x92c12082450faa 0x21c429c80cf0bfa) (w 0x62a067c0ab03d2 0x7bc2af80cf08ee 0x33e29980ab03da 0x90412280270fa9))) (q (q (w 0x33c0b480ab0496 0x14cc0c3859301d6 0xb6a013c1150666 0xe3443e40cf88a2) (w 0x324029879b06d6 0xdb2075c353040e 0x17f208ac163093a 0x24540c841638192)) (q (w 0x5a61e784790eae 0x61e1a883c50fe9 0x1a9202cc05900d9 0x6740d782f90602) (w 0xd401980f28317 0x64623b879481e7 0x7a0cec1a3114d 0xc5c16e401f8046)))) (q (q (q (w 0x696184895a8047 0x436086810503b9 0x4ea0d7c27d1131 0x13bc2788519005e) (w 0x7740eb811d0a2a 0x75c08e87d6805f 0x6a4437413b83ba 0xabc26c83428383)) (q (w 0x71e1d088fc838b 0x726445880b0c61 0x15720e8c2ff0491 0xac4203403f807e) (w 0x246420e41d9856e 0x10d424184a50736 0x1bf4255846b0d02 0x131c14480950d1a))) (q (q (w 0x259c00141e38bba 0x177426385cd03c6 0x23404a41e38396 0xa244db408d898e) (w 0x110c1f681c3109e 0x11ac0f1808d0d02 0x177426384ab0b1a 0x25626981cc811b)) (q (w 0x172c0f1c6a10b55 0xe43a585d283cb 0x2342ef88190bb2 0x174a0f3c5dd03ca) (w 0x23fc00e85d90072 0x2342ef81e70006 0xe2ee81e5043a 0x177c01c81c70bb1))))) (q (q (q (q (w 0x8742ee8013011a 0x742e941c783ca 0xc0bc85dd038e 0xad420340038b9a) (w 0x218c1ef41c7855e 0x26641d785d905d6 0xd5c2d585cd0616 0x79410e808d0bbe)) (q (w 0xc2e785dd09aa 0x7644b2855c83cf 0xf7c188807f0686 0x1734185835f0bb2) (w 0x13540f2808d0bbe 0x174400185cf0bba 0x742e6400383ce 0xe2ee80030ba6))) (q (q (w 0x13aa046c3a110b5 0x15aa0f3c0350066 0xa2c18585cf105a 0xc0c0e341f985e6) (w 0xbcc1458248842f 0x702110c5cf043f 0x7642ae82238272 0x177410f85cf0606)) (q (w 0x85c11041d983f2 0x175a0ecc1d90bb2 0xaec2e8855d079e 0x7e60ec828b104e) (w 0x5411e81370fe1 0x1eb43fb820f0866 0x561a883cf0f4a 0x123c00180a50bb5)))) (q (q (q (w 0x87e26487e2842f 0x8861a581d9068d 0x1312113c6c70595 0x4b436542319182) (w 0x4b624184c10fbe 0x4a2032c26f00c9 0x43e0728189021e 0xe6406b88070711)) (q (w 0x6261b882de8253 0x8ce10c82850fc9 0x2ac2d181670151 0x8d620682188153) (w 0x8f61b5870303d1 0x8d411e889f00a9 0x8f202ac0a906a6 0xd4c1c181eb0192))) (q (q (w 0x9c2a942358152 0x8f4124c0c9048f 0x8b211ec0a906a6 0x7f40f583670872) (w 0x8d411e80550402 0x168a02ac3530152 0x8140b240a98156 0x15a2055c0c9000e)) (q (w 0x1f9c2e141658126 0x24c2100c1650002 0x125c01982c704da 0xb6c00782190932) (w 0x73c49980cf00e2 0x42e181650402 0x16b42e085b10ad2 0xe4c1c7839106a6))))))) (q (q (q (q (q (q (w 0x1541c0837d0416 0x15a439585c2801f 0x3c02a83930002 0x1541c9838f0b82) (w 0x3e02a83930b66 0x33e06381b302dd 0x63c07e875f0115 0x73e24587368367)) (q (w 0x45c08a805303d1 0x5441a980c702de 0x31e02a838d0152 0x90c16880eb03d1) (w 0x11a4054848d05de 0x1541c6835302a2 0x5bc0648244822b 0x45407b818f083e))) (q (q (w 0xe34054838b039e 0x544234800f00aa 0x9240b7411586a6 0x4541bf808b031e) (w 0x3c02a838d018e 0x4561a9815108d2 0x23843ea830d05a1 0x404580fd0836)) (q (w 0x4542428487019e 0x3c02a838d0152 0x4561a9815108d2 0x3f44d6841b0bd5) (w 0x121c06781630116 0x2a40a88353090a 0x1541c7800f071a 0x90c07585fc819f)))) (q (q (q (w 0x22c07e8419091a 0xe3c1c6800f0152 0x58c0b7411780aa 0x33c0638117031e) (w 0x11a402a838f022a 0x5aa063c35302a2 0x11a406381130366 0xe34054815106a6)) (q (w 0x7b2063c00f00aa 0xb2405481b70156 0x5bc06481ec8157 0x22c07e841b0156) (w 0xe34054815106a6 0x3e063800f00aa 0xd4c1b6826905a5 0x31c0f680c90406))) (q (q (w 0x22e02a838d0152 0x2a404580670481 0x3a045c055071a 0x3ac0b783ef0362) (w 0x91c03380c900a6 0xe340a883530116 0x23841b3400f80aa 0x15626788cc80a7)) (q (w 0x109c13d82e30d89 0x75425a84b3023e 0x1b4c12d848f010e 0x21e0d186b708f2) (w 0x22e18183090475 0x6a42ad804510dd 0x47412a86a48157 0x1e4c0ee81d70936))))) (q (q (q (q (w 0x2142ee40c78f42 0x1a1a064c5d10bb2 0x1adc24b892104b6 0x11e424c82e308f2) (w 0x33e3b6866904f6 0x3ae22e848b12dd 0x1a0a07ec1a9126d 0x169a089c7671112)) (q (w 0x6e42b3808110d6 0x45e265812c822b 0x11dc22788550989 0x7540828496825b) (w 0x95445d4163834e 0xb720b5c1190eae 0x59c054418f91ea 0x59e1c989ba8153))) (q (q (w 0x8a0d8c45d039d 0x1e440474023841a 0xa64308028811f 0x9da063c791018d) (w 0x3720d9c4d10912 0x70c3b741cf879a 0x69e0d388028403 0x1d62102c007048d)) (q (w 0xb8c24c422d81de 0x9d426e423588f6 0x1ec03e86b6847b 0x9cc138874280f7) (w 0x92600085c280fb 0x486090812506f5 0x170a07ac32701e9 0x41c3314253918e)))) (q (q (q (w 0x184c31e83330392 0xea41d786490cba 0x170c12983b3073a 0x41e2e181790c46) (w 0x7261648303104d 0x1302129c2330e6d 0x31a12ac489065e 0xbfc2ee42598352)) (q (w 0xcb4110425d842e 0x98e26888d88443 0x88c2ae82bb106d 0x886048822084cf) (w 0x177a135c20d0f7d 0x17442fd8789031a 0x241435085d30bce 0x252c2ec426f8b56))) (q (q (w 0xd0a137c5ab04de 0x9bc2e642738876 0x9d638c85de84df 0x172c05181f70bb1) (w 0x173c00185ab03c6 0x6a403c40a384de 0xa7c0e8800280f3 0x11c4266827483a3)) (q (w 0xc17f80990b9a 0x1762001c26f0b9e 0x9bc2e7800303a2 0xe05186b903ca) (w 0x372051c0bd112d 0x8f416e41d1821a 0x78e18f801d0bba 0xb2a0f2c1a901b9)))))) (q (q (q (q (q (w 0xb6c0ff81f78586 0x1a4410588c50b26 0x95c1b0423d8732 0xf6400584950172) (w 0x144447a85930a02 0x171c2ea81bb037a 0xd3c43584790b42 0x17442d084ed047a)) (q (w 0x11e41b885d903c6 0x8f2005c01d0bba 0x16ac2ec800b06a6 0x2e00e85dd01b2) (w 0x164a05cc1690ba1 0x16ac05c80d982ce 0x175400e85dd0016 0x15ac2e685df0b8e))) (q (q (w 0x1de03b856a8017 0x1da01dc5cb0076 0x1de06b80e50286 0x172c03b803b0b25) (w 0xec05e85928077 0x11940a982528077 0xec0e1893908c2 0xee06b800b0b1a)) (q (w 0xe7c4c780a30b25 0x35c005858d0076 0x15c0ff80248077 0x1574088809b00da) (w 0x2f401e88ab01ce 0x15ac1cf80d70b26 0x82c16e85cc804b 0x3ac41086a90622)))) (q (q (q (w 0x2c2c68025073e 0x157400d804e80db 0x4c409c828b01ce 0x17441e7842f085a) (w 0xfd420585d902ce 0xe7c10b85dd00da 0x6e01e800b01ae 0x13e005840b00d9)) (q (w 0x4c409c803f01cd 0xf3c00d842f019a 0x1b41fa80d90ba2 0x85c2ee839f01ae) (w 0x6e02785d9004a 0x4940bf810b0fad 0x21ec385804b03b6 0xa8c01b81390136))) (q (q (w 0xfe09484c4804b 0x157406b88ab0b25 0x15ac00d85cb004a 0x12e2ea800b0956) (w 0x8c4199828f11b9 0xa4188852f0f8e 0x17543fb80c903ea 0xf3c00184ab0b8e)) (q (w 0xa62ee85d10bb2 0xa422a834f1089 0x163402580eb0386 0x172c00585cd014a) (w 0x36400185db0036 0x113c0cc404b8bb2 0x4bc0238218809f 0x11e0d886db06fa))))) (q (q (q (q (w 0x1734023804f0051 0x157406b80a50bba 0x3642e885d9004a 0x12ac2b5801b0b96) (w 0x38c2ea80030bb6 0x16340e1803b0096 0x6fc43540258016 0x4cc014c0ed0a3a)) (q (w 0x12ac2ea83f5085e 0xcb4271403b81fe 0x9401d84c5097e 0x3642e883cf0c6e) (w 0x176c05285dd0bb2 0x96005856b0006 0x174401284770331 0x2942ee85d901b2))) (q (q (w 0x2c0e580030bb6 0x11740e5803e804b 0x6c01286cd0816 0x1112005c5ab0016) (w 0x6ec0de810511ea 0x171c2ea886b0e56 0xbe4180856b08f2 0x174c0d486b701ba)) (q (w 0x2942ee85cd0016 0x20b200dc0030bb6 0x177404e85c704b2 0x17341898317042e) (w 0x173c2b5825d0b9e 0x173c10b85dd0e36 0x6a4063833c804b 0xf2c008403b85fe)))) (q (q (q (w 0x8a400a80350066 0x237200ac5c70baa 0x147c2ae403385c6 0x8a400a80370bb2) (w 0x1754467803300ca 0xccc00d85df0b8e 0x177417182f3004a 0x17341088119014a)) (q (w 0x2c2e980030bb6 0x24c2b540158ad6 0xd618581168067 0x4cc227820f013d) (w 0xde0ee84990936 0x1a9413e85410471 0xa5c06d403f8266 0x83c01f8433085e))) (q (q (w 0xfe227847b0922 0x1732023c5d50fad 0x11c090804b8bf6 0xcc3d08793043a) (w 0x9418880350bba 0x174c2c6801b0bbe 0x23a023c0150016 0x76c09981270a46)) (q (w 0xfc24a83d5008e 0xccc2e385d5006e 0x177401987a10f26 0x542e9858d006a) (w 0x94188821d0096 0xde005801b0bbe 0xfe08d811f06f5 0x11e1a887a70225)))))))) (q (q (q (q (q (q (q (w 0x44297827111b9 0x153c023854707ba 0x148c3c987a104fa 0x9f42a08239011e) (w 0x1e4c19985c70baa 0xfc0ed40118f42 0xcc01b80110242 0x174c2c680350bba)) (q (w 0xc4410e804b002a 0x2c00d85df004a 0x1e4c3d0813a8023 0x175417981a90066) (w 0x9418880350bba 0x562c6801b0bbe 0x17641a887c90109 0x5441382630ba2))) (q (q (w 0xd42ee80110b96 0x6c2ef80250622 0x4600585d30b1a 0x130404f84d10bb1) (w 0x7740eb81b9023a 0x174a00ac4770b8e 0x2582019c00b0cde 0x7641178057005a)) (q (w 0xd641381fd1086 0xbcc3c987a10051 0x1cc0c3805705a6 0x1754117802d0126) (w 0xb7410580350ba2 0x442e680330b96 0x174c05285dd0036 0x15ac00185db0016)))) (q (q (q (w 0x6a400a84988053 0x1344131822105e6 0xd442ee80c90f5a 0x7e42ec40158ba2) (w 0x540f880290572 0xb741058215006a 0x6c2ef80330b96 0x17342b58011004a)) (q (w 0x2c2e980a50bba 0x177c19680030bb6 0x164a008c0250036 0xb240e3822f03fe) (w 0x8bc0ec8266802b 0x542ec859303fe 0xb6c10582d90622 0x2942ee88df0b96))) (q (q (w 0x174c00882c30b9a 0xe00580030bb6 0xc016809300e1 0xea001c0250ad6) (w 0x95c372400b8132 0x1a9409985448023 0x374084815e802b 0x1af4166401b8356)) (q (w 0x179c2e140258592 0xbcc01280528053 0x3c00181a3033a 0x10dc1a983690166) (w 0x5c4206802910b2 0x206a012c38f06a6 0x268436a820704d2 0x94123838f06a6))))) (q (q (q (q (w 0x742f385b2804b 0x1b4a00ec00f004a 0x41c318402588a6 0xce32985c48053) (w 0x56a01ac9050ad1 0x7942e24025804a 0x742db83cf00aa 0x4cc0374037920a)) (q (w 0x1842d685bb0e56 0x216c019403f835a 0x6b401f85b10736 0xd4482801d0b6e) (w 0x16ca019c0370006 0xcc08389110026 0x24142df8905003a 0xd648285be8067))) (q (q (w 0x1aa01bc26b0455 0xa7c04e803700b6 0x204c17a83cf00c6 0x79c011852c806f) (w 0xbd401b883100b6 0x1f742e188131056 0x15a42d885b3013a 0x742dd85ad0b6e)) (q (w 0x5dc0018035120a 0x75c4d886dc8047 0x68c0ad8603029a 0x214426f84ab00c2) (w 0x16cc04e87dd0b86 0x742dd85b70ad2 0xc01a8033120a 0x170a011c02302ee)))) (q (q (q (w 0x16dc39f801300f2 0x241400e80230b66 0x241401985b5006a 0x217448285b4803b) (w 0x72011c01d072a 0x8340c7403390ae 0x24142d9403589da 0x8c00e8909006f)) (q (w 0x7401984d30b86 0x11e18c871a807f 0x8e01f8023006e 0x13341ca88c70b89) (w 0x76011801d0066 0x52011c2350075 0x126c3c983cf07aa 0x4fc36b4015826e))) (q (q (w 0x74a019c3cf0dd6 0xfa201bc2b3055a 0x6a42e1403b800e 0x19c00f88b4807f) (w 0x62c40b401f8f0a 0x812025c4790e8e 0x812027c307061a 0x5ec00140538566)) (q (w 0xac08d890a80ab 0x16e0bc88088057 0x11e42f387470c0d 0x183c06a80030346) (w 0x5e4404810708ea 0x18e350818d0c2a 0x1712032c4d500fd 0x16fa036c5b510b6)))))) (q (q (q (q (q (w 0xaec15c855b0446 0xc1c121899a80df 0x1de17f85c280e7 0x171203cc33112f5) (w 0xca4045407f865a 0xd1a042c34b069a 0xabc045823b064a 0xd12042c1a5010a)) (q (w 0xde0e48827006e 0x2a047c1d101bd 0xa4404e88290b5a 0x16dc1a9892a8137) (w 0x16e204fc3cd079e 0x16fc26d83f7003a 0x22c13940a38b8a 0xcb40e588470986))) (q (q (w 0x2e640e8002814b 0x133420e822d0d4d 0x75c0dc84c50982 0x8fc00e803f0be2) (w 0x12e4188871d013a 0x5dc00185c30172 0x15a205ec5690006 0x2f62e180bd0e22)) (q (w 0x15a40d4870f0171 0x95411d40b98b86 0x1c642e240c7908e 0x2f419982ec8193) (w 0x11cc1b280ca819b 0x119c169801f116a 0x7e0018177059a 0x15a2065c2f50671)))) (q (q (q (w 0x2e4066801f105e 0x13340c884bc803f 0x2e619c871d0822 0x122426688810981) (w 0x16cc05c823b0192 0x26c19e40b98b7e 0x26401f80b90ad2 0x2f42d9801f00ee)) (q (w 0x1024001401f8b86 0x2844c3855a80ef 0x13641a681cd0b62 0x1b4c080889c8137) (w 0x2e60cf810d03ba 0xa05ec16d0005 0x55403440c982de 0x19e033800280d3))) (q (q (w 0xa060c0c10005 0x54400140cd82ea 0x3660aa81b481ab 0xa071c1610005) (w 0x5540be40c38186 0x3ae374800281cb 0xa076c6cf0005 0x247400141018fa6)) (q (w 0x42e0aa89188213 0xa00cc1550031 0x3c0014111919a 0xe0108002801f) (w 0x239a010c2ad00a5 0x1240354053816a 0x22417380748093 0x53c27f80490106))))) (q (q (q (q (w 0x1cac0d3815b0a2a 0x12603080930352 0xfc19c83170045 0xea011c5b30b6a) (w 0x68c012403b8592 0x1ae0498580804b 0xfe410a872f05ad 0x8c2e14083862e)) (q (w 0x8e2da80990b5a 0xc343c180d90201 0x29c03c80ef01ee 0x123c12485c1109e) (w 0x2262d981cb0b12 0xccc2e182ff0045 0x22410f80788047 0x9242e0801d109e))) (q (q (w 0x1e62d981cb091e 0x31c15a808b0685 0xcb40e584d1108e 0x22603c80230b6a) (w 0x84446783cb024d 0xdc2dc85b112d2 0x109c00685b7001e 0x60c17983010e8e)) (q (w 0x1f5c3c9847d0b7a 0x4cc02280a103ae 0x24c07281dd026e 0x16cc2d685890b76) (w 0xc29940378352 0x1d1c38685b701aa 0x75c3eb847d0302 0xdc0ee81370266)))) (q (q (q (w 0x16ec0d485690126 0x170c19685bf0956 0x6ba001c08907fa 0x24c24c80dd021a) (w 0x123c2d685bb007e 0x21a40dd81bd08f2 0x924247831f007e 0x22604781d6806f)) (q (w 0x14404480030b89 0x16ec04981a90fe6 0x16d4081846b0b5a 0x16c42b482490972) (w 0x29e0d2823a811f 0x1cac24c847b0029 0x170c2d685bb007e 0x1adc29a85be802b))) (q (q (w 0xd2c179803f002a 0x15a4050832b00ba 0x92413680010562 0x134442040158b66) (w 0xc0417c897c80bb 0x6e402e85c50d6e 0x7040eb85bf026a 0x16ec01f8223012e)) (q (w 0x924000826d0b5a 0x5600a855b0b66 0x3204bc0f5014d 0x4d43de802f00ea) (w 0x16404481dd09fe 0x10405085690ab6 0x9242d685bb05c2 0x16cc000803f0846))))))) (q (q (q (q (q (q (w 0x14ac0fb850a801b 0x11e424c808905f2 0x3411d824f03f6 0x22c12485ad0b76) (w 0x16cc000803f002a 0x15a2006c1650572 0x16cc006808f006e 0x16e41088226801b)) (q (w 0xad411d803b0366 0x171400a808b0516 0x16c40ae85b3001a 0x171426880150116) (w 0xcb4131402f801a 0x22c00685c5005e 0xec166400d802a 0xde2358002805f))) (q (q (w 0x27c18887550b71 0x171426d80dd0686 0x22c000846b006e 0x5400685bf0352) (w 0x92403785b30492 0x97c01740378b66 0xc26d402f85a6 0xadc050820501ea)) (q (w 0xbc02b89870ab6 0x22c000846b0ad2 0xdc2d8800d002a 0x26e403f40038b66) (w 0xc4408187f300a2 0x20dc04985ad0b76 0xfc111855b0ad2 0x16fc01b85b10006)))) (q (q (q (w 0x400a808b001a 0xd2001c5b30492 0x4011400d88f2 0x32a001c0030b6a) (w 0x9c438d4015862a 0x126423d833d0016 0xc2d9402385fe 0xc7c0de80308007)) (q (w 0x1ccc07084b300be 0xfdc23c85b30b5a 0xc2e0801d0b72 0xb2c0f88224805f) (w 0x15a437b803b0422 0x28414582b50b62 0x7141a3834311b2 0x13642d9801d0b72))) (q (q (w 0x22c4018c0030b82 0x123c01f802f0b7e 0x16fc05080aa805f 0x17142678031068e) (w 0xde00185c1005e 0x28405580a50b7d 0x1714199806d099e 0x2aa01dc0030b82)) (q (w 0x2141a585bf0562 0x133c01b808b0076 0xc2e0802f0b8a 0xa0c47585c4805f) (w 0x156c11d85b10ec2 0x2841308021008a 0xc41a383430b7e 0x41c26a830b00ca))))) (q (q (q (q (w 0x170400e85b9005e 0x1e400f402f8006 0xbc2da80030b82 0x11b41d080128063) (w 0x16fa01bc4d3012a 0x742dc80370de6 0xc2e0801f0b66 0xbc2da871d0077)) (q (w 0x16d2017c0310b8a 0xbc18889990076 0x17041d3868d0b8a 0x1e42e240318006) (w 0xbc188803b007f 0x86c49281ec8077 0x16244bc823b0d2e 0x170426a802f003a))) (q (q (w 0x1cc010830b0006 0xc401d85b509aa 0xc621180030b82 0x742dc83df007d) (w 0xbc18880030b82 0xc62d980310b62 0x16cc01880370b7d 0xba018c0030b82)) (q (w 0x170400f85b5065a 0x26a01dc0310006 0x25c045833f00c2 0x17143aa85bf0656) (w 0x16e42b481110076 0x170c0178311003a 0x1704018801f0b6a 0x28c3a1403b8006)))) (q (q (q (w 0xec26785c509b2 0xbc188801f0b6a 0xc2e080310b86 0x25cc08584a48007) (w 0x43c0b9401f8906 0x3840de88f4805f 0xfdc49387550776 0x9e2018c4790dbe)) (q (w 0xee03e8401063e 0x75444c851b0295 0x2ec0d481d701ba 0x1db420181630802) (w 0x11e40dc856d0cd2 0x15b40d480ce807f 0xfe0dc803f0af6 0x15e4007804b0aed))) (q (q (w 0x9ec1fb83ff010e 0x15b401f86690eda 0x1612007c1b90af6 0xe1a007c00f0396) (w 0xa01fc38512ae 0x1dc123404591fe 0x3042aa404b808a 0x91c00b802e80a3)) (q (w 0x14407580e301a6 0x165c02a804b01da 0x15ca00bc003008a 0x185a00bc017105e) (w 0x5e001801700b6 0xa017c5e70005 0x18c00140458186 0x1460d688e48097)))))) (q (q (q (q (q (w 0x15604c80930ae9 0x79202cc0cd0005 0x23fc2d2405b879a 0x4e000801300bf) (w 0x1ecc0c782110019 0x23d404987bc801b 0x6a42d08945001a 0x14c4013856708f2)) (q (w 0x153429c824f03be 0x7ec101853f0026 0x3612381e90aaa 0x994150851f0011) (w 0x159c00685a9048e 0x360fd853f03d2 0x91c009c3a50005 0x6dc024810880c7))) (q (q (w 0x24405087bd0012 0x3ec07887c10a62 0x1260f4848f0ace 0x12402088730499) (w 0xc35b82f3128a 0x91c10482b908f2 0x10600681e90352 0x213402e81150bf9)) (q (w 0x1260f482470162 0x98c33a83250499 0x340f482470092 0x40e685a48093) (w 0x154402085a709ae 0x155412382090092 0x1532020c1e9001a 0xe8442f814100b6)))) (q (q (q (w 0x7a43e081ef048e 0x73c0a040498082 0x42a681a900c6 0x1242d2405b83d2) (w 0x1040f4855500b6 0x174095824c8093 0x16a404685fd022a 0x91c00680410092)) (q (w 0xe64001400d83d2 0x1262b381e88083 0xc643dd80150fb1 0x5640c4401588f2) (w 0xec42af853f06a2 0x1c401680e70732 0x4741ec801511b6 0x4f43758131020a))) (q (q (w 0x153404e81a901fa 0x14c401382470002 0x2b43e081f103be 0x163c024853903d2) (w 0x560018555001a 0x1f04016817901d1 0xc12383af015a 0xb60f480150b4a)) (q (w 0x169400e81850abd 0x155401681e9002a 0x542d280030d42 0x1842b3401583d2) (w 0x64c472402d83d2 0x2bc1e6802d0192 0x7a4006858f00ae 0x4c0a0402d8f82))))) (q (q (q (q (w 0x7a400a8247005a 0x39c04e86ee805b 0x2b400183a5028e 0x7c412387c30012) (w 0x7a4054853f0f82 0x159c006858f002a 0xa004c1e9005a 0x91c00485a712a6)) (q (w 0x540f487c103de 0xc040805e8013 0x91a006c54d048e 0x17ac123803711fe) (w 0x92c120854d0002 0x362aa800d048a 0x8200ac3b10005 0x78445b40218572))) (q (q (w 0xde23c8944805b 0xa01dc2150075 0x5140014049875e 0x17e1d9800280b7) (w 0xa031c3930005 0xe7c00140658756 0x1be0bc800280db 0xa038c0c10005)) (q (w 0x2fc001407381ae 0x1de062800280eb 0xdaa001c03d0005 0x1cc1c3403d808a) (w 0xc5c189800a808b 0xbfc0ef809d0672 0xf2005c58f001a 0x55c169403d8026)))) (q (q (q (w 0x15bc004800d00d2 0x11406881ea80d3 0x3424781ef00b2 0x116123804100d2) (w 0x44c16284810a9d 0x1e646782110312 0x238c3b982a10555 0x3cc11487fd00f2)) (q (w 0x77c10887f70246 0x157c1a880270a62 0x1554006856f008a 0x7ac30f800a804f) (w 0x14fc00a805901a2 0x123c0048247004e 0x1554034856f001a 0x7bc034803d0a72))) (q (q (w 0x1c5a004c2470012 0x160a005c58100d6 0x1dc38140018002 0x11ca006c06306a6) (w 0x20e2013c05f00de 0x18c39a403d8336 0x1c42c7404580e6 0x163c03380ea80bf)) (q (w 0x84c2ba405f80be 0x113202fc05f00d3 0x16e00983e700b6 0x160a003c0070011) (w 0x6a4011406b8426 0x1600280088047 0x8e2b680990045 0x11c203bc06306d1))))))))) (q (q (q (q (q (q (w 0x1f626f807980de 0x802006c00d0011 0xd4c03b4005800a 0xe1422e823280ef) (w 0x82c022407f9136 0x15fc01c8570808b 0xe600e82130af2 0x5c01c82130b09)) (q (w 0x1f4005805f0016 0xa2402740398016 0x131c00e81cb003e 0x160a00fc00b0072) (w 0x26414f82130da2 0x1974388857e8073 0x15c201cc01f0072 0x7c01c86130e22))) (q (q (w 0x9c005401f80d2 0x13200fc01f004f 0xbe4180820f0236 0x1d04493880d00a6) (w 0x186201cc81706a2 0x18742f28039005e 0xe6005801d0c36 0x133c026c0790015)) (q (w 0x181401480390c4a 0x5e199800b002e 0xccc014806f1011 0x194c32540298016) (w 0x74017880b0c6a 0x3cc174403980de 0x180431f804f86a2 0x10c037802f1016)))) (q (q (q (w 0x5c00581a10072 0x14c0158788802f 0xbc3038741101a 0x18243058061007a) (w 0x202c30a402b803a 0x2c00b806f0056 0x13c31c40178052 0x7432285f9005e)) (q (w 0x2c00b86210c1e 0x742bc4017803e 0x1e242bb401d8016 0x1bc017880b0b0a) (w 0x15cc005801d0422 0x5c00f800b0096 0x5e01380170afe 0x11b2001c0030011))) (q (q (w 0x134c035401d8092 0x161200fc0170016 0x15cc026801f008e 0x1b1c1b7401f8426) (w 0x16c03a83e70516 0x1fbc00f40278422 0x7e00b800b0092 0x15d400b84d90039)) (q (w 0x2e00f800b0426 0x19ba00bc0550e2d 0x15fa00ec21103e6 0x2c2b98001032a) (w 0x5e02a80170aea 0x1cc1a98063007d 0x1a94090876c803f 0x1dcc0b5801b0de2))))) (q (q (q (q (w 0x6e01e82110076 0x63a014c2130ae5 0x1b7c2bb83d5008a 0x194c06e80370376) (w 0x15ec2b6808708f2 0x160c0d1857f0af2 0xae10980290032 0xf3c05980770aed)) (q (w 0x68c012815f079a 0x7e10e801e805f 0x15c00f80330aed 0x68c0158585005e) (w 0x15e401480190b06 0xc200fc2130afe 0x15fc000857b0ada 0xa40058213003e))) (q (q (w 0x56c06d892e8057 0xfe4398402f807a 0xc6108856d11ba 0xc40a484250e75) (w 0xbcc07c802f00ae 0x1c8c36988a10932 0x3c0d1832d025a 0x15ec2b680170666)) (q (w 0x7c2bf80010422 0xac2c280290016 0xf6c06e40178426 0x23d401a401f8356) (w 0x342bb402b88f2 0x6ec12d802b003e 0x21c35b80dd006e 0x15e42bd856d0846)))) (q (q (q (w 0x642c181a3002e 0x1fa006c0290426 0x102c0208073001e 0x642c1800d0b0a) (w 0x5c10e85790052 0x37c3ce400d8426 0x1dcc35b801b0a56 0x68c108803b02d6)) (q (w 0x84c01180008033 0x8e0058029003f 0x52400383f507c9 0x9c0028311064a) (w 0x72003c4d10026 0x1614011857509a2 0x15b400b800f0032 0xa410980010af6))) (q (q (w 0x6a009c00b001a 0x11442d0401980f6 0xc4400386650aee 0x1344007800500ba) (w 0x8c2ba80190b0a 0x400980ff0172 0x5c005800d0052 0x16109857b0ada)) (q (w 0x1e1e882510859 0x3605980651091 0xc44181ff0011 0x84c0028571002a) (w 0xa400f82130aea 0x15c01240138016 0x560d183cf0066 0x7240108003046d)))))) (q (q (q (w 0x15fc00a857703fa 0x400285710026 0xe00580290426 0xc03280150aed) (w 0x142b880130afe 0xa400582130002 0x142001c2130aea 0xd4c0fe8367079a)) (q (w 0x84c2b8806d0006 0xf3c0284015800a 0x4c2bf80150aee 0x1bb200ac0030426) (w 0x1c008833707ea 0x2dc01682fb0536 0xf3c412835d032e 0x3c2bd800506a2))) (q (q (w 0xf3400640078426 0x6b417f8051114e 0x142b880070aee 0x15e445f85850106) (w 0x4c2bf8003002a 0xa400082130052 0x2f4000c00b0426 0x1600080668007)) (q (w 0x1c2003c00101a9 0x402c400b8002 0x1400580028003 0x380010012) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h27 h28 h32 h44 h52 h58 h59 h64 h75 h78 h79 h91 h96 h106 h108 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2661548 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1754,Z2823,Z4101⟩,⟨(R u14 Z690 14),(R u101 Z1986 101),(R u57 Z3118 57),(R u14 Z690 14)⟩,⟨(R u21 Z1077 21),(R u14 Z2349 14),Z3491,(R u21 Z1077 21)⟩,⟨(R u21 Z1458 21),Z2630,(R Z3937 u76 76),(R u21 Z1458 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1825,Z2858,(R Z4129 u107 107)⟩,⟨(R u79 Z812 79),Z2029,(R Z3205 u122 122),(R u79 Z812 79)⟩,⟨(R u21 Z1140 21),(R Z2406 u15 15),Z3632,(R u21 Z1140 21)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z2684,Z4008,(R u32 (R u14 Z1512 14) 32)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1890 101),Z2898,Z4148⟩,⟨Z923,Z2061,(R Z3260 u123 123),Z923⟩,⟨Z1218,Z2475,Z3757,Z1218⟩,⟨(R u91 (R u79 Z1591 79) 91),(R u37 (R u21 Z2719 21) 37),(R Z4031 u20 20),(R u91 (R u79 Z1591 79) 91)⟩⟩,⟨⟨(R u14 Z471 14),(R u101 Z1933 101),(R u121 Z2941 121),Z4166⟩,⟨Z1022,Z2276,(R Z3315 u96 96),Z1022⟩,⟨Z1320,(R (R Z2566 u58 58) u178 178),Z3911,Z1320⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2778,Z4079,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1761,Z2832,Z4107⟩,⟨(R (R u14 Z697 14) u142 142),(R u101 Z1998 101),(R u121 Z3143 121),(R (R u14 Z697 14) u142 142)⟩,⟨(R u21 Z1083 21),(R u106 Z2366 106),Z3503,(R u21 Z1083 21)⟩,⟨(R u85 Z1475 85),(R Z2645 u123 123),(R Z3982 u20 20),(R u85 Z1475 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2869,Z4134⟩,⟨(R u21 (R u1 Z847 1) 21),Z2034,(R Z3210 u122 122),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1157 85),Z2416,Z3661,(R u85 Z1157 85)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z2688,Z4016,(R u32 (R u14 Z1516 14) 32)⟩⟩,⟨⟨Z365,(R u101 Z1896 101),Z2909,Z4152⟩,⟨Z929,(R u121 (R u106 Z2096 106) 121),Z3292,Z929⟩,⟨(R Z1230 u96 96),Z2485,Z3820,(R Z1230 u96 96)⟩,⟨(R u91 Z1597 91),(R u101 (R u85 Z2745 85) 101),Z4037,(R u91 Z1597 91)⟩⟩,⟨⟨(R (R (R Z506 u73 73) u76 76) u78 78),(R u101 Z1939 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R Z506 u73 73) u76 76) u78 78)⟩,⟨Z1039,(R u37 Z2287 37),Z3319,Z1039⟩,⟨(R Z1336 u122 122),(R Z2589 u122 122),(R (R Z3922 u20 20) u76 76),(R Z1336 u122 122)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2793,Z4085,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1773,Z2840,Z4111⟩,⟨Z777,Z2019,Z3167,Z777⟩,⟨(R u85 Z1105 85),Z2382,Z3521,(R u85 Z1105 85)⟩,⟨(R u85 Z1488 85),Z2676,Z3991,(R u85 Z1488 85)⟩⟩,⟨⟨Z148,Z1867,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4139⟩,⟨(R u85 (R u65 Z875 65) 85),Z2046,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1182,(R u79 Z2428 79),Z3668,Z1182⟩,⟨Z1533,Z2692,(R Z4022 u20 20),Z1533⟩⟩,⟨⟨Z403,(R u37 Z1906 37),(R u57 Z2924 57),Z4157⟩,⟨(R (R Z957 u20 20) u27 27),(R (R u106 Z2168 106) u122 122),Z3298,(R (R Z957 u20 20) u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u57 Z2490 57),Z3854,(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u32 Z1609 32),Z2765,Z4042,(R u32 Z1609 32)⟩⟩,⟨⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u37 Z1960 37),(R (R (R Z3101 u108 108) u122 122) u123 123),(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1061 85),Z2325,Z3325,(R u85 Z1061 85)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2594,(R Z3928 u76 76),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z1712,Z2802,Z4090,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1813 u67 67) u107 107),Z2850,(R Z4125 u107 107)⟩,⟨(R u32 (R u14 Z793 14) 32),Z2024,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u32 (R u14 Z793 14) 32)⟩,⟨Z1129,Z2388,Z3546,Z1129⟩,⟨(R u32 Z1504 32),Z2680,Z4000,(R u32 Z1504 32)⟩⟩,⟨⟨(R Z164 u20 20),(R u37 Z1873 37),Z2888,Z4144⟩,⟨(R Z904 u20 20),Z2054,Z3241,(R Z904 u20 20)⟩,⟨(R u32 Z1202 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694,(R u32 Z1202 32)⟩,⟨Z1553,Z2697,(R Z4027 u20 20),Z1553⟩⟩,⟨⟨(R u14 Z460 14),(R u37 Z1911 37),(R u57 Z2928 57),Z4161⟩,⟨(R u91 Z980 91),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3307,(R u91 Z980 91)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2560,Z3899,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u32 Z1630 32) u64 64) u160 160),Z2770,Z4046,(R (R (R u32 Z1630 32) u64 64) u160 160)⟩⟩,⟨⟨(R u14 Z682 14),(R u37 Z1971 37),(R u57 Z3106 57),(R u14 Z682 14)⟩,⟨(R u85 Z1068 85),(R u14 Z2339 14),Z3352,(R u85 Z1068 85)⟩,⟨(R u91 Z1429 91),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3933 u76 76),(R u91 Z1429 91)⟩,⟨(R Z1737 u42 42),Z2812,Z4095,(R Z1737 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u106 Z1755 106),Z2824,Z4102⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 Z1987 101),(R u121 Z3132 121),(R (R u14 Z692 14) u142 142)⟩,⟨(R u21 Z1078 21),(R u106 Z2356 106),Z3496,(R u21 Z1078 21)⟩,⟨(R u21 Z1461 21),(R Z2641 u123 123),(R Z3938 u76 76),(R u21 Z1461 21)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2859,(R Z4131 u107 107)⟩,⟨Z830,Z2030,(R Z3206 u122 122),Z830⟩,⟨(R u21 Z1142 21),(R Z2408 u15 15),Z3635,(R u21 Z1142 21)⟩,⟨(R u32 Z1513 32),Z2685,Z4010,(R u32 Z1513 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1891 101),Z2906,Z4149⟩,⟨Z924,Z2064,(R Z3262 u123 123),Z924⟩,⟨Z1220,(R Z2482 u108 108),Z3810,Z1220⟩,⟨(R u91 Z1592 91),(R u37 (R u21 Z2720 21) 37),(R Z4032 u20 20),(R u91 Z1592 91)⟩⟩,⟨⟨Z473,(R u101 Z1934 101),(R u121 Z2942 121),Z4167⟩,⟨Z1033,(R u37 Z2278 37),(R Z3316 u96 96),Z1033⟩,⟨Z1325,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3913,Z1325⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2790,Z4080,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨Z35,Z1765,Z2837,Z4108⟩,⟨(R u79 (R u75 Z755 75) 79),Z2011,(R u121 Z3144 121),(R u79 (R u75 Z755 75) 79)⟩,⟨(R u21 Z1084 21),(R u106 Z2367 106),Z3505,(R u21 Z1084 21)⟩,⟨(R u85 Z1478 85),(R Z2646 u123 123),Z3983,(R u85 Z1478 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2875,Z4135⟩,⟨(R u85 (R u65 Z862 65) 85),Z2035,Z3211,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1168 85),(R u79 Z2417 79),Z3663,(R u85 Z1168 85)⟩,⟨Z1518,Z2689,(R Z4017 u20 20),Z1518⟩⟩,⟨⟨(R Z379 u136 136),(R u101 Z1898 101),Z2910,Z4153⟩,⟨Z932,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3293,Z932⟩,⟨(R Z1232 u96 96),(R Z2486 u108 108),Z3821,(R Z1232 u96 96)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R u101 (R u85 Z2746 85) 101),Z4038,(R u91 (R u79 Z1598 79) 91)⟩⟩,⟨⟨(R (R (R Z586 u11 11) u28 28) u140 140),(R u101 Z1941 101),Z3052,(R (R (R Z586 u11 11) u28 28) u140 140)⟩,⟨(R u21 Z1044 21),(R Z2299 u173 173),Z3321,(R u21 Z1044 21)⟩,⟨(R Z1337 u122 122),(R Z2591 u122 122),(R Z3923 u76 76),(R Z1337 u122 122)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2794,Z4086,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1774,Z2841,Z4112⟩,⟨(R u32 (R u14 Z789 14) 32),Z2020,Z3178,(R u32 (R u14 Z789 14) 32)⟩,⟨(R u85 Z1107 85),Z2383,Z3522,(R u85 Z1107 85)⟩,⟨Z1500,Z2677,Z3992,Z1500⟩⟩,⟨⟨Z150,(R Z1868 u108 108),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4140⟩,⟨Z883,Z2048,(R (R (R Z3233 u59 59) u64 64) u191 191),Z883⟩,⟨(R u32 Z1191 32),Z2435,Z3670,(R u32 Z1191 32)⟩,⟨Z1544,Z2693,(R (R Z4024 u20 20) u107 107),Z1544⟩⟩,⟨⟨Z404,(R u37 Z1907 37),(R u57 Z2925 57),Z4158⟩,⟨(R u91 Z967 91),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3301,(R u91 Z967 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u121 Z2516 121),Z3866,(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u32 Z1614 32),Z2766,Z4043,(R u32 Z1614 32)⟩⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1961 37),(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1064 85),Z2329,Z3327,(R u85 Z1064 85)⟩,⟨(R (R u91 Z1389 91) u123 123),Z2613,(R (R Z3930 u76 76) u107 107),(R (R u91 Z1389 91) u123 123)⟩,⟨Z1724,Z2803,Z4092,Z1724⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1817 u67 67) u107 107),Z2851,(R Z4126 u107 107)⟩,⟨(R u32 Z794 32),Z2025,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u32 Z794 32)⟩,⟨(R u21 Z1130 21),Z2390,Z3551,(R u21 Z1130 21)⟩,⟨Z1507,Z2681,Z4002,Z1507⟩⟩,⟨⟨Z179,(R u37 Z1875 37),Z2891,Z4145⟩,⟨Z920,Z2055,Z3245,Z920⟩,⟨(R Z1205 u20 20),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752,(R Z1205 u20 20)⟩,⟨(R u32 Z1557 32),Z2700,(R Z4028 u20 20),(R u32 Z1557 32)⟩⟩,⟨⟨Z462,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4162⟩,⟨(R Z985 u67 67),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R Z3312 u96 96),(R Z985 u67 67)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3900 u20 20),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2771,Z4047,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u14 Z683 14),(R u37 Z1972 37),(R u57 Z3111 57),(R u14 Z683 14)⟩,⟨(R u85 Z1069 85),Z2343,Z3372,(R u85 Z1069 85)⟩,⟨Z1435,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3934 u76 76),Z1435⟩,⟨(R u106 Z1749 106),Z2813,Z4096,(R u106 Z1749 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1757,Z2829,(R Z4104 u107 107)⟩,⟨(R (R u14 Z694 14) u142 142),(R u101 Z1995 101),(R u121 Z3137 121),(R (R u14 Z694 14) u142 142)⟩,⟨(R u21 Z1080 21),Z2358,Z3500,(R u21 Z1080 21)⟩,⟨(R u21 Z1462 21),(R Z2642 u123 123),(R Z3939 u76 76),(R u21 Z1462 21)⟩⟩,⟨⟨Z87,(R (R Z1840 u44 44) u164 164),Z2862,(R Z4132 u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2031,(R Z3207 u122 122),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1144 21),Z2411,Z3639,(R u21 Z1144 21)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z2686,Z4012,(R u32 (R u14 Z1514 14) 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1894 101),Z2907,Z4150⟩,⟨Z925,(R u57 Z2076 57),(R Z3263 u123 123),Z925⟩,⟨Z1221,(R Z2483 u108 108),Z3816,Z1221⟩,⟨(R u79 Z1595 79),(R u101 (R u85 Z2736 85) 101),(R Z4033 u20 20),(R u79 Z1595 79)⟩⟩,⟨⟨(R u14 Z476 14),(R u101 Z1936 101),(R u121 Z2943 121),(R u14 Z476 14)⟩,⟨Z1036,(R u37 Z2281 37),Z3317,Z1036⟩,⟨Z1326,Z2583,Z3917,Z1326⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2791,(R Z4083 u107 107),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1770,Z2838,Z4109⟩,⟨(R u79 (R u75 Z757 75) 79),Z2016,Z3155,(R u79 (R u75 Z757 75) 79)⟩,⟨(R u21 Z1085 21),(R u106 Z2372 106),Z3506,(R u21 Z1085 21)⟩,⟨(R u85 Z1481 85),Z2674,Z3984,(R u85 Z1481 85)⟩⟩,⟨⟨Z141,(R Z1865 u108 108),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4136⟩,⟨(R u85 (R u65 Z868 65) 85),Z2042,Z3227,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1170 85),(R u79 Z2418 79),Z3665,(R u85 Z1170 85)⟩,⟨(R u14 Z1519 14),Z2690,(R Z4020 u20 20),(R u14 Z1519 14)⟩⟩,⟨⟨Z401,(R u101 (R Z1904 u69 69) 101),Z2911,Z4154⟩,⟨Z934,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3295,Z934⟩,⟨(R u57 Z1242 57),(R Z2487 u108 108),Z3823,(R u57 Z1242 57)⟩,⟨(R u79 Z1599 79),Z2753,(R Z4040 u107 107),(R u79 Z1599 79)⟩⟩,⟨⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1958,(R (R (R Z3099 u108 108) u122 122) u123 123),(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2304 101),Z3322,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1338 u122 122),(R Z2592 u122 122),(R Z3926 u76 76),(R Z1338 u122 122)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2796,Z4088,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1782,Z2842,Z4113⟩,⟨(R u14 Z790 14),Z2022,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u14 Z790 14)⟩,⟨(R u85 Z1109 85),Z2385,Z3524,(R u85 Z1109 85)⟩,⟨(R u32 Z1501 32),Z2678,Z3994,(R u32 Z1501 32)⟩⟩,⟨⟨Z156,(R Z1869 u108 108),Z2886,Z4141⟩,⟨Z901,Z2051,(R (R (R Z3234 u59 59) u64 64) u191 191),Z901⟩,⟨(R u32 Z1196 32),Z2437,Z3689,(R u32 Z1196 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z2695,(R Z4025 u20 20),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨Z405,(R u37 Z1908 37),(R u57 Z2926 57),Z4159⟩,⟨Z969,Z2181,Z3302,Z969⟩,⟨Z1288,Z2537,Z3868,Z1288⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2767,Z4044,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R u37 Z1969 37),(R (R Z3104 u108 108) u122 122),(R (R Z644 u5 5) u15 15)⟩,⟨(R u85 Z1065 85),Z2332,Z3328,(R u85 Z1065 85)⟩,⟨(R u91 Z1422 91),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3931 u76 76),(R u91 Z1422 91)⟩,⟨Z1728,Z2806,Z4093,Z1728⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1818,Z2855,(R Z4127 u107 107)⟩,⟨(R u32 Z796 32),Z2026,Z3193,(R u32 Z796 32)⟩,⟨(R u21 Z1131 21),Z2394,Z3610,(R u21 Z1131 21)⟩,⟨(R u14 Z1510 14),Z2682,Z4004,(R u14 Z1510 14)⟩⟩,⟨⟨Z183,(R u37 (R Z1888 u5 5) 37),Z2896,Z4146⟩,⟨Z921,Z2057,(R Z3258 u123 123),Z921⟩,⟨Z1214,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3754,Z1214⟩,⟨(R u32 Z1562 32),(R u37 (R u21 Z2710 21) 37),(R Z4029 u20 20),(R u32 Z1562 32)⟩⟩,⟨⟨(R u14 Z465 14),(R Z1931 u166 166),(R u121 Z2939 121),Z4163⟩,⟨Z1016,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R Z3313 u96 96),Z1016⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3901,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2776,Z4048,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u14 Z684 14),(R u37 Z1974 37),(R u57 Z3112 57),(R u14 Z684 14)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u14 Z2344 14),Z3380,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2626,(R Z3935 u76 76),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u106 Z1752 106),Z2814,Z4098,(R u106 Z1752 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u106 Z1758 106),Z2830,Z4106⟩,⟨(R (R u14 Z695 14) u142 142),(R u101 Z1996 101),(R u121 Z3138 121),(R (R u14 Z695 14) u142 142)⟩,⟨(R u21 Z1081 21),(R u106 Z2361 106),Z3501,(R u21 Z1081 21)⟩,⟨(R Z1470 u157 157),(R Z2644 u123 123),(R Z3981 u20 20),(R Z1470 u157 157)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2863,Z4133⟩,⟨(R u21 (R u1 Z842 1) 21),Z2033,(R Z3209 u122 122),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1156 85),(R u79 Z2412 79),Z3641,(R u85 Z1156 85)⟩,⟨(R u32 Z1515 32),Z2687,Z4014,(R u32 Z1515 32)⟩⟩,⟨⟨Z336,(R u101 Z1895 101),Z2908,Z4151⟩,⟨Z927,(R u57 Z2080 57),Z3291,Z927⟩,⟨Z1227,(R Z2484 u108 108),Z3817,Z1227⟩,⟨(R u91 (R u79 Z1596 79) 91),(R u101 (R u85 Z2742 85) 101),Z4036,(R u91 (R u79 Z1596 79) 91)⟩⟩,⟨⟨(R u106 Z505 106),(R u101 Z1937 101),(R u121 Z2944 121),(R u106 Z505 106)⟩,⟨Z1038,(R u37 Z2285 37),Z3318,Z1038⟩,⟨Z1331,(R Z2588 u122 122),(R Z3921 u76 76),Z1331⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2792,(R Z4084 u107 107),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1771,Z2839,Z4110⟩,⟨(R u79 (R u75 Z768 75) 79),Z2017,Z3158,(R u79 (R u75 Z768 75) 79)⟩,⟨(R u85 Z1104 85),(R Z2379 u78 78),Z3519,(R u85 Z1104 85)⟩,⟨(R u85 Z1482 85),Z2675,Z3990,(R u85 Z1482 85)⟩⟩,⟨⟨Z146,(R Z1866 u108 108),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4137⟩,⟨(R u85 (R u65 Z873 65) 85),Z2045,Z3231,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1180,(R u79 Z2424 79),Z3666,Z1180⟩,⟨(R u14 Z1520 14),Z2691,(R Z4021 u20 20),(R u14 Z1520 14)⟩⟩,⟨⟨Z402,Z1905,(R u57 Z2923 57),Z4155⟩,⟨Z936,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3296,Z936⟩,⟨(R u57 Z1245 57),Z2488,Z3825,(R u57 Z1245 57)⟩,⟨(R u32 Z1608 32),Z2764,Z4041,(R u32 Z1608 32)⟩⟩,⟨⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R u37 Z1959 37),(R (R Z3100 u122 122) u123 123),(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),(R u101 Z2310 101),Z3323,(R u85 Z1060 85)⟩,⟨(R Z1339 u122 122),(R Z2593 u122 122),(R Z3927 u76 76),(R Z1339 u122 122)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2797,Z4089,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1785,Z2849,(R Z4124 u107 107)⟩,⟨(R u32 (R u14 Z791 14) 32),Z2023,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1111 85),Z2387,Z3525,(R u85 Z1111 85)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z2679,(R Z3998 u107 107),(R u32 (R u14 Z1503 14) 32)⟩⟩,⟨⟨Z159,(R Z1870 u108 108),Z2887,Z4143⟩,⟨Z903,Z2052,(R (R (R Z3236 u59 59) u64 64) u191 191),Z903⟩,⟨(R u32 Z1197 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690,(R u32 Z1197 32)⟩,⟨(R (R Z1550 u78 78) u96 96),Z2696,(R Z4026 u20 20),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨Z459,(R u37 Z1910 37),(R u57 Z2927 57),Z4160⟩,⟨(R u91 Z971 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3304,(R u91 Z971 91)⟩,⟨Z1305,Z2541,(R Z3895 u76 76),Z1305⟩,⟨(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2768,Z4045,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u14 Z672 14),(R u37 Z1970 37),Z3105,(R u14 Z672 14)⟩,⟨(R u85 Z1066 85),(R u14 Z2333 14),Z3351,(R u85 Z1066 85)⟩,⟨(R u91 Z1424 91),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3932 u76 76),(R u91 Z1424 91)⟩,⟨(R Z1734 u42 42),Z2811,Z4094,(R Z1734 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1819,Z2856,(R Z4128 u107 107)⟩,⟨(R u32 Z797 32),Z2028,Z3199,(R u32 Z797 32)⟩,⟨(R u21 Z1133 21),Z2399,Z3613,(R u21 Z1133 21)⟩,⟨(R u32 Z1511 32),Z2683,Z4007,(R u32 Z1511 32)⟩⟩,⟨⟨Z186,(R u101 Z1889 101),Z2897,Z4147⟩,⟨Z922,Z2060,(R Z3259 u123 123),Z922⟩,⟨Z1215,Z2470,Z3756,Z1215⟩,⟨(R (R Z1579 u15 15) u27 27),(R u37 (R u21 Z2716 21) 37),(R Z4030 u20 20),(R (R Z1579 u15 15) u27 27)⟩⟩,⟨⟨(R u14 Z470 14),(R u101 Z1932 101),(R u121 Z2940 121),Z4164⟩,⟨Z1021,(R (R (R Z2196 u11 11) u59 59) u171 171),(R Z3314 u96 96),Z1021⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3905,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1659,Z2777,Z4049,Z1659⟩⟩,⟨⟨(R u14 Z688 14),(R Z1983 u167 167),(R u57 Z3117 57),(R u14 Z688 14)⟩,⟨Z1076,(R u14 Z2345 14),Z3447,Z1076⟩,⟨(R u21 Z1449 21),Z2627,(R Z3936 u76 76),(R u21 Z1449 21)⟩,⟨(R u106 Z1753 106),Z2815,Z4100,(R u106 Z1753 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
