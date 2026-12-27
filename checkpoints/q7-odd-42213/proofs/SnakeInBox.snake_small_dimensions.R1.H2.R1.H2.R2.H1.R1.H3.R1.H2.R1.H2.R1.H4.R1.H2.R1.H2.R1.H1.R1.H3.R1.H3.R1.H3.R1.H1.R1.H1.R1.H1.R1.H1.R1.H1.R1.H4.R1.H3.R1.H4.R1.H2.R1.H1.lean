import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s2719865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597603) (lf 57349) (lf 57349)) (lf 1044931881915957412) (lf 5369282568) (lf 1925227)) (node (node (lf 92368641532036) (lf 14362894422) (lf 92368641532036) (lf 92368641532036)) (lf 62126769446929) (lf 53331750395921) (lf 9445818464107210014928)) (node (lf 5838921751) (lf 104465887019158) (lf 1794139) (lf 1148555359906676926)) (node (lf 4362346525) (lf 140200686117047) (lf 53332622835744) (lf 3277139))) (node (node (node (lf 873787397950718084) (lf 17046986878) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 1925339) (lf 7315693613)) (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 1080987069898670224) (lf 2007219)) (node (lf 2147663880) (lf 16845856923) (lf 53332555816989) (lf 3326211)) (node (lf 417827) (lf 106115691421873) (lf 9445746397715736690848) (lf 3342703))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 15906611405) (lf 69826438291503)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 16443482329) (lf 8523833403)) (node (lf 3394471143134332141588) (lf 4094009373) (lf 69825498701915) (lf 3326247)) (node (lf 125905424130181) (lf 1630403) (lf 128108474179749) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 16040730831) (lf 1974385)) (node (lf 10537312403) (lf 1098981675319574692) (lf 47834259308566) (lf 69827176546398)) (node (lf 279240770828025870) (lf 35738356211759) (lf 123710025195735) (lf 3227973)) (node (lf 100616656707719) (lf 6912794631) (lf 131407277777095) (lf 126454307012636)))) (node (node (node (node (lf 286739) (lf 15033720928) (lf 286739) (lf 286739)) (lf 1044931881915941000) (lf 745549) (lf 1007723)) (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 62128917192721) (lf 9445818464106941382832)) (node (lf 5838659591) (lf 1531963) (lf 6376087635) (lf 141303419248833)) (node (lf 4362346513) (lf 864796144299327662) (lf 123710025179345) (lf 3293533))) (node (node (node (lf 4630585349) (lf 1376323) (lf 4630585349) (lf 4630585349)) (lf 1925307) (lf 6241787981) (lf 132507057627309)) (node (node (lf 7674566190327676371080) (lf 131955757547606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855234388183685070992) (lf 5839151123) (lf 1859795)) (node (lf 6107127827) (lf 35738222026781) (lf 6510321693) (lf 3326223)) (node (lf 1466531) (lf 869299194305052832) (lf 106993846205060452603936802) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 125356405981236) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 1695823) (lf 140203907735783)) (node (node (lf 12013723795) (lf 139653412798566) (lf 12013723795) (lf 12013723795)) (lf 33538661834773) (lf 16443482309) (lf 1144052309766652090)) (node (lf 121506572230797) (lf 103916399665309) (lf 6510338135) (lf 3309867)) (node (lf 125906229436549) (lf 6778626117) (lf 8707908163813707907236) (lf 139647641436176))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 13893165199) (lf 62129722499121)) (node (lf 12147990677) (lf 1098981675319459988) (lf 122610110881943) (lf 141304358985967)) (node (lf 1318945) (lf 69823350956079) (lf 140202833862863) (lf 3227975)) (node (lf 127005338427527) (lf 127008023109831) (lf 1071984270166999206) (lf 139648446742556)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 385059) (lf 1695949) (lf 2056427)) (node (node (lf 112711552966797) (lf 1925187) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849681) (lf 132505178595473) (lf 1007667)) (node (lf 118209782145159) (lf 4228341811) (lf 14832853147) (lf 141303352131776)) (node (lf 123705863938193) (lf 35738356260913) (lf 141302345474265) (lf 3228003))) (node (node (node (lf 9463472261) (lf 15302197348) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 7315628109) (lf 1067481769849749676)) (node (node (lf 7674638256168252833928) (lf 15033262176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 1794259) (lf 2007269)) (node (lf 119857237680274) (lf 35738221977645) (lf 123709890977949) (lf 3178789)) (node (lf 55528894275589) (lf 1153027620231053472) (lf 59930162520101) (lf 98965710602256))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 6375989319) (lf 140203907735727)) (node (node (lf 1220629) (lf 17047576702) (lf 1220629) (lf 1220629)) (lf 32988906012692) (lf 1098997070428668052) (lf 7315628093)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 69825364451415) (lf 3244337)) (node (lf 1368103) (lf 13758931077) (lf 1892455) (lf 98966515908636))) (node (node (node (lf 1140924421) (lf 123158187999296) (lf 1140924421) (lf 1140924421)) (lf 16040583343) (lf 8781650092566125265038) (lf 62129655382064)) (node (lf 188435) (lf 34638307581975) (lf 122609976533143) (lf 140204578824415)) (node (lf 6509830173) (lf 8523341883) (lf 1144037465621479630) (lf 3195211)) (node (lf 8486285992611741450374) (lf 1035941177349128326) (lf 132506789404901) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 1925283) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 1695939) (lf 62129722662957)) (node (node (lf 113809185431687) (lf 16107724912) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 132506252353681) (lf 67076786634802)) (node (lf 1543675913) (lf 16845873339) (lf 16846119067) (lf 3227907)) (node (lf 123156108116112) (lf 35738289143856) (lf 9445746397716005191888) (lf 3211631))) (node (node (node (lf 11074117765) (lf 16107503728) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 14027432077) (lf 62129856897071)) (node (node (lf 3422724115) (lf 126459138850916) (lf 3422724115) (lf 3422724115)) (lf 12282405043) (lf 14698569875) (lf 1040507)) (node (lf 1286173) (lf 4362575917) (lf 123709890863261) (lf 3326245)) (node (lf 95119098552453) (lf 581699) (lf 55531914428452) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 7449731087) (lf 140203773255855)) (node (lf 3557007381) (lf 99517816152213) (lf 52232641470535) (lf 67077457805372)) (node (lf 6375612439) (lf 1564735) (lf 6376054863) (lf 3178813)) (node (lf 10847144907794593103878) (lf 5839118407) (lf 60480052543558) (lf 13087506460))) (node (node (node (lf 92918464454789) (lf 15772155968) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446959) (lf 62128917192783) (lf 141303419347177)) (node (lf 450583) (lf 34088551759894) (lf 999917878962077846) (lf 1153061709118554334)) (node (lf 4362346513) (lf 8523341871) (lf 53332555735073) (lf 3342667)) (node (lf 128104984289447) (lf 5436399625) (lf 131957033582820) (lf 12886237248))))) (node (node (node (node (node (lf 548869) (lf 14362001443) (lf 548869) (lf 548869)) (lf 8560081976655523119240) (lf 5369266184) (lf 893035)) (node (node (lf 86321394720901) (lf 15033172035) (lf 86321394720901) (lf 86321394720901)) (lf 11215908654132681342992) (lf 7584096337) (lf 9445818464107210014896)) (node (lf 5838659603) (lf 100617260679318) (lf 6376104027) (lf 141304358904033)) (node (lf 6509830173) (lf 140200686117039) (lf 53332488618016) (lf 3178845))) (node (node (node (lf 1089541) (lf 12080971828) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 1053962173398220994) (lf 110016382146554406048989228)) (node (node (lf 26939175854089) (lf 126458199326806) (lf 26939175854089) (lf 26939175854089)) (lf 132503030800529) (lf 1080987069898653840) (lf 2056419)) (node (lf 2147647496) (lf 9224227824150620029082) (lf 6241869853) (lf 3350935)) (node (lf 811043) (lf 141300197744829) (lf 9445746396616225063072) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 14832738445) (lf 110620845065368920025317422)) (node (node (lf 12013707411) (lf 15435915366) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 16443449541) (lf 17114816731)) (node (lf 88521223397525) (lf 95507501207548606221221916) (lf 6510338139) (lf 3162411)) (node (lf 99517413499013) (lf 1728707) (lf 130307497435301) (lf 9664552976))) (node (node (node (lf 13355901063) (lf 12214689846) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 14027448463) (lf 62129856946257)) (node (lf 12147925139) (lf 1098981675319574676) (lf 51682885550102) (lf 69827176546366)) (node (lf 423355958903881742) (lf 4362592311) (lf 140202833862875) (lf 3293509)) (node (lf 127005875314855) (lf 56630687948871) (lf 128108608413863) (lf 10469859356)))) (node (node (node (node (lf 548883) (lf 15301640227) (lf 548883) (lf 548883)) (lf 385069) (lf 647235) (lf 1941739)) (node (node (lf 95118293049477) (lf 15435874371) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849705) (lf 101553901350691461298487312) (lf 9445818463007429755056)) (node (lf 5838921751) (lf 4228358203) (lf 4501428942933745877018) (lf 141304291786976)) (node (lf 6509830161) (lf 1144019871287689390) (lf 123710025179297) (lf 3342685))) (node (node (node (lf 2483200005) (lf 1597608) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 7315529805) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 139652339056726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 6107586579) (lf 1859763)) (node (lf 120407060603027) (lf 4362575931) (lf 6241755165) (lf 3227925)) (node (lf 1859747) (lf 1153027620231151792) (lf 15504023779) (lf 9663963152))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 5436465223) (lf 132507192058063)) (node (node (lf 14161207443) (lf 16107044971) (lf 14161207443) (lf 14161207443)) (lf 29140480991253) (lf 1098999269854691524) (lf 8255283293)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 69825498701903) (lf 3326251)) (node (lf 6641602578041397330052) (lf 6778560517) (lf 9003056068993060733092) (lf 10469269532))) (node (node (node (lf 1140924423) (lf 12885450816) (lf 1140924423) (lf 1140924423)) (lf 11745419407) (lf 16040845519) (lf 62129789829200)) (node (lf 12147925125) (lf 1499191) (lf 119311441649815) (lf 141304358985951)) (node (lf 270365) (lf 8523358271) (lf 140202699612375) (lf 3293511)) (node (lf 127005875298439) (lf 118211393151111) (lf 1044962122311188646) (lf 1376291)))) (node (node (node (node (lf 1335429) (lf 876579) (lf 1335429) (lf 1335429)) (lf 876591) (lf 1679555) (lf 1941613)) (node (node (lf 918828892453707908) (lf 1597547) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766697) (lf 132506252353741) (lf 811091)) (node (lf 100065692762246) (lf 8254906427) (lf 16846151899) (lf 3162371)) (node (lf 123708011454621) (lf 35738356260897) (lf 141302345441489) (lf 3178861))) (node (node (node (lf 10000343173) (lf 15436415078) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 14027432133) (lf 1957999)) (node (node (lf 1204243) (lf 15772418144) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 1728659) (lf 16443547829)) (node (lf 119859250954395) (lf 35738221977629) (lf 14832853149) (lf 3195173)) (node (lf 10773132750418740527108) (lf 1153027620096835744) (lf 59930162274341) (lf 100065222246416))) (node (node (node (lf 9597689991) (lf 139650057355316) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 7449731143) (lf 140203773452495)) (node (node (lf 1946329107) (lf 139654083887216) (lf 1946329107) (lf 1946329107)) (lf 29140413874196) (lf 1098999269451923604) (lf 8188166236)) (node (lf 8117414155484147122316) (lf 864795044787683500) (lf 6376087639) (lf 3326257)) (node (lf 56628540203047) (lf 15369543813) (lf 61029808365639) (lf 100066027552796))) (node (node (node (lf 73733) (lf 125357211287616) (lf 73733) (lf 73733)) (lf 16040452239) (lf 1712209) (lf 141303419363565)) (node (lf 3691175955) (lf 34088551858214) (lf 999917878962176198) (lf 140204578824383)) (node (lf 270353) (lf 4228309039) (lf 1843297) (lf 3244363)) (node (lf 8486322024707295297670) (lf 1035945575395639430) (lf 128108608659625) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 16107044899) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 1794255) (lf 7584194637)) (node (node (lf 113811198713999) (lf 17046683715) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607917) (lf 1080987069898670284) (lf 2056437)) (node (lf 2214764553) (lf 12819325083) (lf 9224371956933029675162) (lf 3252619)) (node (lf 1335331) (lf 35738289143840) (lf 8302034753247350751392) (lf 3244399))) (node (node (node (lf 13221601413) (lf 17047027838) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 14832738501) (lf 69826572574799)) (node (node (lf 5570207763) (lf 15301697636) (lf 5570207763) (lf 5570207763)) (lf 12550840499) (lf 14564352149) (lf 1007707)) (node (lf 33537319477275) (lf 4362575901) (lf 14832738461) (lf 3211559)) (node (lf 125905692598437) (lf 680003) (lf 59380406452260) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 117659958689846) (lf 10134610055) (lf 10134610055)) (lf 3154436111) (lf 4058707078566841466894) (lf 8855513644349823500462)) (node (lf 3556941829) (lf 103915996881045) (lf 52232641470487) (lf 7248511036)) (node (lf 6375858209) (lf 35738356244535) (lf 8523604055) (lf 3244349)) (node (lf 100617059377319) (lf 6912860231) (lf 60480052543526) (lf 117658213859356))) (node (node (node (lf 79174032212100) (lf 131954281152576) (lf 79174032212100) (lf 79174032212100)) (lf 62125695688721) (lf 6510223437) (lf 132507057856721)) (node (lf 712727) (lf 100617327796375) (lf 999917328870719638) (lf 1153061709118554302)) (node (lf 6509830161) (lf 106115691405495) (lf 53332622934096) (lf 3178833)) (node (lf 97318121808009) (lf 5436383241) (lf 128108541542568) (lf 548899))))) (node (node (node (node (node (lf 155655) (lf 14362632278) (lf 155655) (lf 155655)) (lf 1044928033423917192) (lf 647245) (lf 909419)) (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 11216124826914795126800) (lf 6510223377) (lf 8892402629997261095088)) (node (lf 47832446984211) (lf 104465886920854) (lf 6241869907) (lf 141304358904001)) (node (lf 53328528777233) (lf 140200551866551) (lf 123710025212121) (lf 3244381))) (node (node (node (lf 1409359877) (lf 12215189558) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 1679437) (lf 132507057823949)) (node (node (lf 44531361898505) (lf 14362173526) (lf 44531361898505) (lf 44531361898505)) (lf 132504104607889) (lf 1728595) (lf 2056403)) (node (lf 1269787) (lf 1548349) (lf 6510321741) (lf 3211535)) (node (lf 1351843) (lf 141300197744817) (lf 1859683) (lf 3187075))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 15906480269) (lf 110621361578709332567638062)) (node (node (lf 14161191059) (lf 15772467302) (lf 14161191059) (lf 14161191059)) (lf 6863008549520194945170) (lf 14564237461) (lf 17114816699)) (node (lf 88521223397517) (lf 106115557187765) (lf 53332690001999) (lf 3195179)) (node (lf 125906229502117) (lf 1859779) (lf 9003074085041039229124) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 15772074038) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 14966972615) (lf 62129856946225)) (node (lf 99516339626117) (lf 1098977826827436180) (lf 119311441748119) (lf 69827176415294)) (node (lf 423372451980984342) (lf 69823350956087) (lf 123710025162959) (lf 3342661)) (node (lf 127004935774343) (lf 56630687883271) (lf 131407143297191) (lf 15771861020)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302156388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 745539) (lf 1958123)) (node (node (lf 112710479093893) (lf 15436636262) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783057) (lf 132506252353743) (lf 1007715)) (node (lf 47832446984199) (lf 4094124083) (lf 14967087323) (lf 141304291786944)) (node (lf 6510092321) (lf 1144019321196298414) (lf 141302345490641) (lf 3318163))) (node (node (node (lf 4630683653) (lf 14362673238) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 6241755205) (lf 1080994218402152620)) (node (node (lf 7674638256168252850316) (lf 125359358771296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691421747) (lf 12470404365078690807826) (lf 1728691)) (node (lf 120409073885339) (lf 4094124085) (lf 12839366271999406604316) (lf 3277077)) (node (lf 1351717) (lf 1153027620231151776) (lf 8634112179769926238370) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 6376005711) (lf 132507192058031)) (node (node (lf 12013756563) (lf 16108052592) (lf 12013756563) (lf 12013756563)) (lf 33538661720085) (lf 990910679371776148) (lf 8255283261)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 6510338127) (lf 3178801)) (node (lf 8412490009117514285188) (lf 11953940561512599404548) (lf 9003074083391570215076) (lf 10940022812))) (node (node (node (lf 1140924423) (lf 13087801408) (lf 1140924423) (lf 1140924423)) (lf 16040452263) (lf 14966972559) (lf 62129789829168)) (node (lf 810733704834072708) (lf 34638307680295) (lf 122609976631495) (lf 141304358985919)) (node (lf 2214830097) (lf 4228341815) (lf 140202699579599) (lf 3342663)) (node (lf 6715398561535624495238) (lf 127008023044231) (lf 1071984270166769830) (lf 1376419)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 876603) (lf 1794253) (lf 7584194661)) (node (node (lf 1171471) (lf 1925315) (lf 1171471) (lf 1171471)) (lf 97318390276241) (lf 123709085556881) (lf 811059)) (node (lf 117657878806662) (lf 12819341499) (lf 14967070875) (lf 3187075)) (node (lf 123708011454609) (lf 35738356162593) (lf 123709622460577) (lf 3309933))) (node (node (node (lf 11074084997) (lf 1376363) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 14832771277) (lf 69826572574823)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 14698602707) (lf 2007221)) (node (lf 981886983818403986) (lf 4362575925) (lf 15101305037) (lf 3227941)) (node (lf 10773348923200854310916) (lf 1597507) (lf 59380406698052) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 3288719375) (lf 5302181903) (lf 140203773452463)) (node (lf 3556941843) (lf 32988905898004) (lf 1098999269854576788) (lf 8188166204)) (node (lf 8117414157133615890572) (lf 864795044787617948) (lf 8523604059) (lf 3227955)) (node (lf 56628540137479) (lf 1026932878448541828) (lf 56631493189671) (lf 105563585773596))) (node (node (node (lf 139273) (lf 126456722931776) (lf 139273) (lf 139273)) (lf 8781505959783715618958) (lf 6510223439) (lf 132507192107185)) (node (lf 5838659603) (lf 34088551858198) (lf 999917878962176150) (lf 140204578693311)) (node (lf 532513) (lf 69823216672815) (lf 53332690051153) (lf 3260747)) (node (lf 97318121824421) (lf 5436399685) (lf 132506789404841) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 1925327) (lf 7584194605)) (node (node (lf 113261375783055) (lf 17047249022) (lf 113261375783055) (lf 113261375783055)) (lf 132503030833297) (lf 1008921229322190992) (lf 2007267)) (node (lf 2147663892) (lf 16845889723) (lf 1810525) (lf 3260675)) (node (lf 303139) (lf 35738289045536) (lf 9445746397716005191840) (lf 3285391))) (node (node (node (lf 11074183301) (lf 100067638165556) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 15906480325) (lf 69826572574767)) (node (node (lf 5570224147) (lf 15772450916) (lf 5570224147) (lf 5570224147)) (lf 12148170899) (lf 14161584277) (lf 1007675)) (node (lf 33537051025429) (lf 4094074925) (lf 1826911) (lf 3227943)) (node (lf 99517145063557) (lf 811075) (lf 125909316706469) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 14027448519) (lf 9372026984762365821102)) (node (lf 10182836931262867980292) (lf 134702322458773) (lf 51682885648454) (lf 2089087)) (node (lf 4228079639) (lf 4362592315) (lf 8523604047) (lf 3350935)) (node (lf 96218610196615) (lf 6912925767) (lf 56631426072614) (lf 123155772080156))) (node (node (node (lf 92368171745412) (lf 139650862661696) (lf 92368171745412) (lf 92368171745412)) (lf 35737416605713) (lf 7583965261) (lf 141303419314385)) (node (lf 3691175943) (lf 105015642742935) (lf 15101272279) (lf 1153061709118423230)) (node (lf 6510092321) (lf 140200686117051) (lf 436900847076114464) (lf 3293521)) (node (lf 128104984289445) (lf 5369282628) (lf 131957033582760) (lf 1597475))))) (node (node (node (node (node (lf 548871) (lf 15033172003) (lf 548871) (lf 548871)) (lf 1044931881915957384) (lf 630851) (lf 876643)) (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 7583965201) (lf 9445818464107209818288)) (node (lf 3691175943) (lf 855784546461073558) (lf 8255152219) (lf 141304358772929)) (node (lf 53330676293661) (lf 140200551833775) (lf 123710025212113) (lf 3277149))) (node (node (node (lf 2483101701) (lf 12886278208) (lf 2483101701) (lf 2483101701)) (lf 1532067) (lf 5436448837) (lf 132507057823917)) (node (node (lf 6493974569610265067656) (lf 15772336214) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 6107619411) (lf 2056371)) (node (lf 6107144219) (lf 35738222026805) (lf 53332555702301) (lf 3293455)) (node (lf 1368227) (lf 141300197744801) (lf 6913040483) (lf 3219847))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 12684992653) (lf 8707854109071898083468) (lf 110621361574202983892762670)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 16443449493) (lf 16846119099)) (node (lf 86322065875085) (lf 106115557187741) (lf 69825498701911) (lf 3244331)) (node (lf 125905692565637) (lf 1613893) (lf 9003074085041039229092) (lf 131951059927056))) (node (node (node (lf 7305658333200028598407) (lf 131953610063926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 16040714439) (lf 62129856716849)) (node (lf 10537312389) (lf 9002857884217955877012) (lf 122610110881991) (lf 69826371108926)) (node (lf 423372451980951566) (lf 4362592303) (lf 140202833862871) (lf 3211591)) (node (lf 127005875364007) (lf 98531217821735768159698950) (lf 1071984270166999238) (lf 131951865233436)))) (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 876589) (lf 12175328519692063703106) (lf 1925347)) (node (node (lf 112711552835717) (lf 876611) (lf 112711552835717) (lf 112711552835717)) (lf 132504104607919) (lf 123709085573265) (lf 1007699)) (node (lf 118209782145171) (lf 8254890043) (lf 16846135515) (lf 141304291655872)) (node (lf 106113677893777) (lf 1581121) (lf 123709890961617) (lf 3342687))) (node (node (node (lf 4630814725) (lf 15033761888) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 7315497029) (lf 1080994218401956012)) (node (node (lf 7674638256168252850312) (lf 126458870415456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 1761491) (lf 1126034062429536434)) (node (lf 102265051635858) (lf 4094124061) (lf 15101305051) (lf 3326229)) (node (lf 55528894341157) (lf 9445602264933595480224) (lf 1876069) (lf 11275468816))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 7449747535) (lf 140203907735759)) (node (node (lf 7748434236364146507923) (lf 17046683755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988906012708) (lf 1098999269854691476) (lf 8255152189)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 8523620447) (lf 3211569)) (node (lf 8412526040113556504708) (lf 15369609413) (lf 9003074085041038983332) (lf 11275567132))) (node (node (node (lf 73735) (lf 117660629778496) (lf 73735) (lf 73735)) (lf 12819226767) (lf 16040714383) (lf 62129789599792)) (node (lf 1237015) (lf 34638307680279) (lf 118211661586583) (lf 141304358756543)) (node (lf 4362346525) (lf 69823216705591) (lf 1008928926708973774) (lf 3162443)) (node (lf 8486322024707362447522) (lf 963883583311200390) (lf 1071983720075411622) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 1335403) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 1925325) (lf 62129722662989)) (node (node (lf 9961593105863934074886) (lf 16107044931) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030833321) (lf 132505178579089) (lf 679987)) (node (lf 2214780949) (lf 12685107355) (lf 14698569883) (lf 3195139)) (node (lf 105563922071696) (lf 35738221944865) (lf 141302345441441) (lf 3342701))) (node (node (node (lf 13221568645) (lf 1925288) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 15906513101) (lf 62129856897103)) (node (node (lf 1812111379) (lf 139653010145376) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 14430134419) (lf 2056315)) (node (lf 119859250946194) (lf 35738221912093) (lf 15101304989) (lf 3309861)) (node (lf 99517413531813) (lf 565315) (lf 59380406698020) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 7449862223) (lf 131407143362735)) (node (lf 1946329093) (lf 103915996995749) (lf 1761367) (lf 8188035132)) (node (lf 4228128791) (lf 851282596235411612) (lf 69825364418639) (lf 3277107)) (node (lf 10846928735012479320070) (lf 1630279) (lf 61029808136231) (lf 10469531676))) (node (node (node (lf 92918464454791) (lf 12885778496) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 7583965263) (lf 141303419363537)) (node (lf 188423) (lf 30239925518358) (lf 972895731106496662) (lf 140203773386943)) (node (lf 794657) (lf 8523341879) (lf 53332690051105) (lf 3293515)) (node (lf 128104447402149) (lf 4765294601) (lf 132506789388457) (lf 12885426211)))) (node (node (node (node (lf 1597587) (lf 17046683683) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 1794243) (lf 7315693645)) (node (node (lf 113261375774854) (lf 123159664394326) (lf 113261375774854) (lf 113261375774854)) (lf 106114751733905) (lf 1080978823360118928) (lf 2007251)) (node (lf 1476558856) (lf 12550824091) (lf 6510321755) (lf 3293443)) (node (lf 319523) (lf 35738154827808) (lf 9445746397716005126304) (lf 3309935))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 13758931085) (lf 69826438291535)) (node (node (lf 3025491222364862709779) (lf 131956697071716) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12550856883) (lf 14832836805) (lf 8523833435)) (node (lf 51131384602653) (lf 4094074909) (lf 53332690034775) (lf 3309863)) (node (lf 125906229469349) (lf 1614019) (lf 130307766132933) (lf 125353990062096))) (node (node (node (lf 13355835527) (lf 125356540198966) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 14966989007) (lf 9372022478413690945710)) (node (lf 99516339626131) (lf 846776247694688404) (lf 51682885648406) (lf 69826438225983)) (node (lf 6375858199) (lf 69823350956091) (lf 105785658228184424664186958) (lf 3178821)) (node (lf 127005338443943) (lf 5839052807) (lf 60480052314150) (lf 125354795368476))) (node (node (node (lf 92368641532038) (lf 14362001475) (lf 92368641532038) (lf 92368641532038)) (lf 62126769446957) (lf 62128917192781) (lf 141303419314353)) (node (lf 5838659591) (lf 104465887019174) (lf 15034163414) (lf 1153061708313116862)) (node (lf 2214830097) (lf 106115691372719) (lf 53332622934048) (lf 3227987)) (node (lf 792726454291169416) (lf 4698177544) (lf 131957033566376) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23560b783630735 0xba246bc3dd09b9 0xd4416fc2df0d42 0xc02174c0e50386) (w 0x6f416f48d98572 0x1ae437248db81ca 0x52a46fc37711bb 0x8aa470c2410486)) (q (w 0x1b92471c37d0706 0x1c1c2d148e58d1e 0x23a62a484e291cf 0xbda475c56d09e5) (w 0x237a476c5dd0d2a 0x14942bf48ef8a9e 0x10fc21d815291e3 0x172434e85ce91e7))) (q (q (w 0x1c5439881b48b93 0x17a22e7c00d0e26 0x40408e48f58d56 0x23e631a86e291ef) (w 0x4da47dc6a50df1 0x23f60a68155062e 0x1b9447fc69105e9 0x240e34b84de9203)) (q (w 0x133626a869f0999 0x42c26ac2ad05e9 0x241e35c86d6920b 0xb42484c10b09c1) (w 0x3ec474490b81b2 0x24362d385d891d3 0x1372487c7a70ee1 0x1ae437049118d26)))) (q (q (q (w 0x245634786e09227 0x1ae4371491789ba 0x6fc45e822a9233 0x1b9248dc1a5036e) (w 0x247e35c891d86ca 0x8aa490c1b70455 0xab416949238526 0x249e15083b2924b)) (q (w 0x1dda494c3590739 0x85c20787490f1a 0x1834328822a9257 0x24be0f08302925b) (w 0x24c607182bd05c5 0x115622a8459122d 0x1d2a22cc2a10755 0x133a3a5c2170e46))) (q (q (w 0xb041804917895e 0x24d634a85b89267 0xb8a49bc6350dcd 0x8ec11549398572) (w 0x24f60f185ec9277 0x8aa49fc1db0609 0x14f42c04941870a 0x6940d382049287)) (q (w 0x251e35f86e4928b 0x85a4a4c6ad0605 0x119c32f47498e92 0x253621e86809297) (w 0x4ae25c812b0a35 0x137a25cc2a10761 0xc0c3fa494f91ca 0x1b5a4a8c1a70352))))) (q (q (q (q (w 0x1aba4a9c529067e 0x243c3cc49558d8e 0x255e321890f881e 0xe724acc3c707f9) (w 0x1e8c38c495b86d6 0x18ba4aec00d0e8e 0x257e2e285cb048a 0x18bc11f82450411)) (q (w 0x258628e84d2848b 0xb3a490c92105c9 0x1a342db4963855a 0x259e2a384dc92cb) (w 0xe724b4c169015d 0xc94171496b86ca 0x25be15682f292db 0x27a4b8c0890151))) (q (q (w 0x1c8c390426b84d6 0x1c8e15e80ce8e43 0x1b1c4b9c2bf0d5d 0x25de15f822a92eb) (w 0xeb24bcc6b90da5 0xf041f7497b86f6 0x25f619283ae87df 0x25fe42f861510cd)) (q (w 0x108a4c0c4830b05 0x1a24341845d0c52 0x8fc34049838782 0x1a0431889858d12) (w 0x2626362822a930f 0x4824c5c61d0da9 0x12242c0498d81de 0x1c6c38c800c931f)))) (q (q (q (w 0x9a413083aa8e33 0x26460c585828e37 0x1a0c34484370c61 0x265619286d69327) (w 0x1e824aac4b512a9 0x184c34249978e96 0x266e077811c9333 0x25b24cec42f0da5)) (q (w 0x11cc342499f81a2 0x268e0f188229343 0x69c0f389770601 0x269e15c82e0934b) (w 0x160a4d4c1df0455 0x26b624189ab82ee 0xea24d7c29f0161 0x257410b49b1853e))) (q (q (w 0x26ce30986d292bb 0x26424dac1c5134d 0xb0c35749918906 0x120c1fe42c38d8a) (w 0x1d1e3a38216936f 0x16d24dcc3590e01 0x1dcc20749bb8d1a 0x26f61a2822a8ee7)) (q (w 0x26fe1a883490455 0x184435383191241 0x270610e83889243 0x1f24e1c0f90239) (w 0x90417149c5806a 0x272606682c4938f 0x1eba4e5c6911239 0x3e417c49cd80ea)))))) (q (q (q (q (q (w 0x274634886e4939f 0x1c4e38a87130019 0x267a38ac0d105c5 0xddc4e7499f8556) (w 0x275606586ae93a7 0x15fa4ebc3250751 0xe0437d49d98306 0x277607784e293b7)) (q (w 0xbda4c4c6111311 0x78c41349df81f2 0x278e068811c93c3 0xd8c17c49e581de) (w 0x27a61ac82f893cf 0x97c321835f132d 0x48a4cbc6e10dca 0xab417b49eb80e6))) (q (q (w 0x27be28e84ce93db 0x152445549f181a2 0x138434b82f693e7 0x27de1e985ca93eb) (w 0x48a4fcc6a10601 0x1941f749fb81b6 0x27fe04380ac93fb 0xb44500c6910dad)) (q (w 0x281615582d09407 0x1f3a503c0d50239 0xf4c2664a098a52 0x2836474882c9417) (w 0x283e16880d109a5 0x284625982c10d5d 0x126a4f0c9e110a9 0x284e05780a70872)))) (q (q (q (w 0x13d250ac6150da5 0xc7c3574a17895e 0xcf436a43218642 0xc5c1a94a198c3a) (w 0x287619f87d49437 0xd524dec34b1379 0x153c2bf4a1f8482 0x172c21e85c69443)) (q (w 0x28961e384cc9447 0xe7a513c45d0b35 0x12bc2684a29866a 0xcec0c0839e9457) (w 0x156c1b586e4945b 0xb4c34a85b6945f 0x1a2421b86829463 0x7400c81149467))) (q (q (w 0xf742ad84e2946b 0x138434985d8946f 0xeb414689bc9473 0xa644714a3b8762) (w 0x100251ec3ad0766 0x18d43704a3f890e 0x4400781149483 0x291604381549487)) (q (w 0xaa2523c6550455 0xec41d68267047a 0x292e2b284f29493 0x23c09b834f02a5) (w 0x64c1ab408f843a 0x15842794a4d8762 0x12dc27b4a4f896a 0x159c37e4a51821e))))) (q (q (q (q (w 0xd3c1154a538702 0x1941814a55868e 0x6b416f4a5780c6 0x296e233865c94b3) (w 0x297631f86411255 0x17a252fc6930bb9 0x7442ed4a618b56 0x29962ad88de94c7)) (q (w 0x2952533c28f0761 0x29a61d883b306fe 0xa3c1158a5512f5 0x17624bdca690536) (w 0x15942d04a6b8d1a 0x14c42ce4a6d891a 0x185436a4a6f8ac2 0x29ce1eb85ee94e3))) (q (q (w 0x237253ac6330df1 0x178c1814a7786b2 0xc5450f4a7989ee 0xec250fc2e505c6) (w 0xa6c1154a7b84c2 0xeb41d9837b06fe 0x29fe1ee84e294fb 0xbfa540c37b0455)) (q (w 0x13f450b4a838702 0xcc01a82de950b 0x294e3838a52950f 0x9a417e806103d9) (w 0x2a2e2ad88dc9513 0x24ea546c0d105bd 0x1642f5493b84c6 0x17bc35186fa951f)))) (q (q (q (w 0x100a549c6551523 0x1aac1724a95890e 0x1c840064a978d3a 0x2a662b384f88e43) (w 0x2a6e2d585f10bd5 0x21a254ec28f1379 0x2a7e1ac88e31516 0x29ee1bf8a7b05fd)) (q (w 0x26f2550c1eb0605 0x2a8e1d983b106fe 0xe2a552c3dd0bbd 0xe1c4a04aa7862a) (w 0x1acc0e482e49283 0x2aae13682fe9553 0xae446c82690605 0x2abe2d385da955b))) (q (q (w 0x2a9e46c8aad154d 0x13d24e3c9c705c9 0x18d43364ab18ace 0x29661928a589567) (w 0x19c255ac35905fd 0x250446c4ab7890e 0x2aee24c80b09573 0xf7455ec5a70bb9)) (q (w 0xae455382e2957f 0x2b061c088d8954f 0xd5a561c9890df5 0x1bea1abc2190446) (w 0x16ac2f34ac58d4e 0x2b2611f85c6958f 0x1f4a517c6b9145d 0x19444c44acb8676))))))) (q (q (q (q (q (q (w 0x1bf2566c6ff0dfa 0x1a4435b82f506b2 0x2a8c54e8a7c959f 0xd2c14d83b294fb) (w 0xe412181cc953b 0x9ae02e826a9547 0x2a8a544c1a71511 0x69c0f74aa3834a)) (q (w 0xb160d482c483df 0x197a364c6110d91 0x183432d465f8c1a 0xfc61e083f08cb7) (w 0xf522d6c3c50b59 0x69c0f643d5877e 0x7ce0d381f283db 0xfca0f8c1a703e1))) (q (q (w 0x183432e43f38782 0x18be305862e8cbb 0x18c2316c60b0c59 0x6940e646318c16) (w 0x72e0d281ca839b 0x252a0e7c1a5039d 0xc7c4e4494b8c1a 0x24ee0d2893a863f)) (q (w 0x188a4e4c60d14b5 0x67c0eb46238c06 0x7660cf81d883af 0x12b215bc1a1056d) (w 0xedc1e644ad8776 0xf9e1dc83e6879b 0x19120d9c19d0365 0x181432346458c0a)))) (q (q (q (w 0x190e30286428c8f 0x6d22d4c6070b51 0x1ac44fb41b5833a 0x28de07d8a3693ef) (w 0x24824c1c21f1305 0x182c12249218d36 0x11562ab8454848b 0x2972047c415011d)) (q (w 0x219454f4a5b8c0a 0x173e0ce85ce94bb 0x3238fc71f0019 0x1c7400647178e2e) (w 0x1c763a18216801b 0xada10bc745042d 0x1d5c15b47438eaa 0x1d163b7840e856f))) (q (q (w 0x103a3aac771081d 0x1ddc20747578eea 0x103e3bc840e8edf 0x12b23b8c77f0959) (w 0x1e442d444ad8f02 0x1c763d2871c8b53 0x1cca3a2c7a50e89 0x1e9c38b47338f4e)) (q (w 0x85e3d382168e2f 0x1caa3aac7a70ea9 0x1e8c39a472b8f46 0x1cf63d1873c8e6b) (w 0x1da23b0c7a30ec1 0x1e8c3a147698f46 0x1dc63d187708e87 0x322d4c7a30b51))))) (q (q (q (q (w 0x1e743ab400d8f3a 0x1c9e3c687268eaf 0x1daa3b1c78d0ec5 0x1e343be476b8f1a) (w 0x1dde3c687888eeb 0x1dba38fc78d0e3d 0x1d74394476f8f1a 0x1ce63ae87388e53)) (q (w 0x1cba3a0c75d0e81 0x1d743a9472f8eba 0x1d7644a80208ea7 0x8220cc4190041) (w 0xefc01043c38786 0x1de63fe8020877f 0x823bec8930041 0xf0401043b5876a))) (q (q (w 0xf161e280208783 0x82209c4130041 0x20ac010441f883e 0x1e0644480208eff) (w 0x823c4c86d0041 0x2264010478d913a 0x1e7644080208f23 0x823d1c8590041)) (q (w 0x221401047a5911a 0x1ff642180208f4f 0x823dcc7b90041 0x7c21140218fb2) (w 0x1f664008422803f 0x108a00ac0150845 0x20643ec401b8036 0x1d7640c875c8847)))) (q (q (q (w 0xc7a2d6c1ab0b59 0x66c3bc431f8352 0x1df640b877c8ef3 0xf121dac7ff0769) (w 0x68c2d443c58356 0x1dfe3f6877e8b53 0x1e223c0c80d0f01 0x20843c647898ff2)) (q (w 0x1e4640e87908f1b 0x1e8a3cec8050f39 0x20443d247a38fea 0x1e9e40487a68f4b) (w 0x1ee23ecc7f10ff9 0x1f3401047ad8f5a 0x1ee64d283048043 0x2972047c011011d))) (q (q (w 0x184c2e647fd8fea 0xac4157895c9003 0x210e08582f49057 0x78c2f5485986c6) (w 0x1894249868090db 0x158c2b4801a9103 0x271c1aa82e2910b 0xb42444c6a70d8a)) (q (w 0x2504180488d855a 0x22561b5839a9127 0xa0444cc615156d 0x26961998894913b) (w 0x1a0a52ec3dd1095 0x1c6254fc5f50c92 0x137c27184a907be 0x15642a9876e95a3)))))) (q (q (q (q (q (w 0x214431a884a95a7 0xdac1b1886895ab 0x2b66140839c95af 0xae456dc1bd05c9) (w 0x222634d888895bb 0x2b7e19a833b0fa1 0x2b862b4848d0b31 0x81417f83851275)) (q (w 0x19242fa88f5040e 0x17d447a4ae383c6 0xcec46a4ae58c92 0x2ba60f185e895cf) (w 0xa645404aeb8c92 0x2a061d983ad051a 0xbd2576c3c709a5 0x6344c04aef8556))) (q (q (w 0x2bce23980b095e3 0x1b4a57ac03d05c1 0x100a57bc5b70d1a 0x6b42dc4af98906) (w 0x2bf629e84fa95f7 0xa6614c828d0455 0xea257fc0f30e31 0x15044a34b0186b2)) (q (w 0x11e423f840e928f 0x2c162a1857e9607 0x19b24aec2b312b9 0x1f4a583c6030c0a) (w 0xbd2584c7b3031e 0x2c360798b0b856a 0xbd2587c5410afd 0x343964b118d2e)))) (q (q (q (w 0x2c3e2908b0e9627 0x2aba58ac43f0125 0x3ac1da4b178c6a 0x3a42674b1981c6) (w 0x2c7607584ce9637 0x176258fc0d30e3d 0x7c3c44b218c6a 0x2c2591c0150036)) (q (w 0x6c3c64b258106 0x19aa593c8d1002a 0x11fc2c14b298c26 0x2cb61b886e49657) (w 0x2302597c0f70241 0x18143354b318b6e 0x16dc4054b338c06 0x19aa59ac19d0346))) (q (q (w 0x3f457f4b3788ae 0x2ce60d689a695ff 0x1aba59dc0d112c1 0x4443c64b3d857a) (w 0x2d0607c82f4967f 0x221c5a1c6150b69 0x1b525a2c3b7077a 0x29c25a3c6030c12)) (q (w 0x1d641a14b498d72 0x2d2e187871d0eb3 0xecc1d483810e15 0x2d3e1c08700969b) (w 0x1b6c36986091695 0x2d4601d83d49697 0x5542698b53887e 0x1b4a5aac6b501d2))))) (q (q (q (q (w 0xacc34c4b578c12 0x2d6e35e86d696b3 0x95c3714b5d865e 0x95c3734b5f84a6) (w 0x1c743a64b6184a6 0x1dee3a2877a96c7 0xe041d5834b1599 0x1d4c2074b658e0a)) (q (w 0x94c12882f896cf 0x2d5e3018b5696d3 0x2d6a5b5c2310db5 0x26ec3694b6d8656) (w 0x3725b7c61f084e 0x13c2ee4b139626 0x95c1288aae809f 0x2dce2d385b696e3))) (q (q (w 0x2dd622884570bb1 0x482027c04d009d 0x1c643a84b7781f2 0x2de632486888ea3) (w 0x1dca5bdc5a70b69 0xe041d54b7d88ea 0x10b421885ba96ff 0x182430286e09703)) (q (w 0xd7c36086e49707 0x94c12a8166970b 0x9562d3804e82cf 0x1b825c3c4af09a5) (w 0x2e262a58581089e 0x2e2e31082310da9 0x2bb25c6c35f0735 0x100a576c4af01d2)))) (q (q (q (w 0x16c434c4b8f8b66 0x26ec36a45b18d96 0x2e4605a8b128d97 0xe6a5c9c041077d) (w 0x100a5cac32b06ba 0x25945c54b97890a 0x6c3c04b8b8c42 0x2daa5ccc015003e)) (q (w 0x19243884b6b8466 0x2e1a5cdc6fd0e02 0x153c46e4b9d878e 0x2e8629e88dc973f) (w 0x2e8e25780e909a5 0x13e25c9c1a51725 0x21e45914ba58a7a 0x103c310874a9647))) (q (q (w 0x2e961eb8ba4974f 0x190a5d4c6b70e01 0xa944694bab8f36 0xcec1cf4bad8f92) (w 0x180c30385b4975f 0x2ece36086e29763 0x2ed63b787950c45 0x13ea5dbc7a10c85)) (q (w 0x24aa544c7011512 0xcac5c64bb98856 0x19340f385e8971b 0x2d9414d8acc9777) (w 0x1e725b2c7050702 0x229c00f80150036 0x2efe05a80dc977b 0xd9c5e0cb6d1255)))))))) (q (q (q (q (q (q (q (w 0x2f1635187009787 0x25a5e3c4af09f5 0x272c17a47258e4a 0x1c144718acc9397) (w 0x16dc34686d89793 0x2f2e119822f0462 0xa6c14788e31585 0xf2c1ff4ac38e0a)) (q (w 0x2f3e0748938979b 0xeaa5e8c6b5069a 0x10ec1ea4bd386b2 0x38c5eac4cf09a2) (w 0x11342bf4bd78022 0x13cc031811297b3 0x6c5c94bdb89ea 0x2f7e00a83d497bb))) (q (q (w 0x2f86294833b0dad 0x2f8e2a585410edd 0x2f962a585410ee5 0x2c9e468801f164d) (w 0x160a5f3c6150ce1 0x14a42bf44818902 0xa6c147822a97d3 0x2fb6242858097d7)) (q (w 0x2fbe30886f911a1 0x2fc60d481a505c1 0xb925f7c60d17dd 0xf5c27d4bf38d4e) (w 0x1a625fbc0ef17eb 0x3ac01042ef85de 0xd3416f4bf981d2 0x2ff615283b297f7)))) (q (q (q (w 0x2ffe3e6834d17e1 0x1b4a600c0e30781 0xce41cf4c038d76 0x2fe60718bf8980b) (w 0x16b24e5c3651395 0x2bd41714c078c1e 0x302625b83c295eb 0x552605c64f130d)) (q (w 0x194437d4c0d8112 0x3a44df82e2981f 0x2a8c35682e69823 0x2e5e03a8b969827) (w 0xff460ac4510b01 0x25043288ba8982f 0xc941a889bf0dae 0x306e39c81b29833))) (q (q (w 0x8d42da840f0796 0x2bdc36d868d0d76 0x11d460b4c1d8da6 0xe6c1298284982f) (w 0x307e31086d1073e 0x307c2dd8a590d95 0x2e5c60b840f0ea6 0x1f3c0748ba3078e)) (q (w 0x147429485250a3e 0x30864138829106a 0xfec0918bbf0241 0x2f2c6024bbf8796) (w 0x30165b4839c9797 0x2f0407c8c2386c6 0xfec0d985b8984b 0x3e439c812100e6))))) (q (q (q (q (w 0x309e2a1844d081e 0xd8c614c3390735 0xe72612c543184a 0x187c2da4c2b96e2) (w 0x2e9c60e4c2d8792 0xa8c4cc4ba796ae 0x3e41b182f49333 0x307c5df85b4985f)) (q (w 0x1d543b9874f0e56 0x121428f85250a52 0x2ec457687e29863 0xce403981b29867) (w 0xf5c36585bb07fe 0x1cd42f38c1f177e 0x1dcc2d2874f0e56 0x14942948c310eaa))) (q (q (w 0x16d261ac4850a3e 0xedc1de87b71332 0x11cc3308649186a 0x10f41ea4999890a) (w 0x1cc0378b12986b 0xd8c090811d161a 0x2e8c3f04c3781f2 0x30ee0d682029873)) (q (w 0x100c1fe806f07cd 0x30fe5ba8580987b 0xa125eccbd90b05 0x74c1794b6396c6) (w 0x75417b4c4186c2 0x1d243a3871f15fe 0x113c22585d89887 0xff261fcc3f188b)))) (q (q (q (w 0x93c6084c4787ae 0x11ec23a8543174e 0x30845ca85830afe 0x1fac41b87ed058e) (w 0x198441282b91052 0x15fc23d8c249893 0x19846108bd90b06 0x312441487eb106a)) (q (w 0x30862b987111062 0x1aec30f8475174d 0x1b5c36d858304a6 0xcec5d7839b16ba) (w 0x30843e78ba78a52 0xb1c3f588291062 0xe743d58bc2975f 0x184c34282770546))) (q (q (w 0x2b8a5e1cb57183a 0xedc42b83ff00d2 0x12145e183b91122 0x19242fa8b6f08e6) (w 0xae46084bc38a86 0x2fc45578861118a 0xe74192825704a2 0x2f0412783670736)) (q (w 0x19145574bc196ae 0x2f040cf8211101e 0x8465ab876f0f3e 0x215c2dc8c191671) (w 0x1ffc44883b7077a 0x2f2c2a182109673 0x2f0c59c857f16de 0xb1c5e5857f0a7a)))))) (q (q (q (q (q (w 0x160c22686dd0cc2 0x267c1cd42118afe 0x3e41b18c2f023a 0x2ce63cc8644933f) (w 0x2ae2108c99f0421 0xb8c0db80d11336 0x14f460c8bc1934e 0x22f440682b90afe)) (q (w 0x30644cf885e9833 0x17d44cc42118422 0x3a44b686ca9333 0x21845df8c1f0572) (w 0x103c2d3872f0ea6 0x149409c82c71862 0xb92397c4850a3e 0x16e415c80e9035a))) (q (q (w 0x25b61db83bd10ae 0x2efe0ed838705fd 0x1cba60cc2b91822 0x198416384751332) (w 0x2bb461e472f92da 0xf1c61e4aed8ba2 0xd9c6154c1f9872 0x17641f081d69843)) (q (w 0x169c6108645155e 0x1e7c3b38aed183e 0x103c3b787550e82 0x4e461986dd0cc2) (w 0x1cbc2c0854d12da 0x149428e81391866 0xc94365472f8a3e 0xee41db83fc8ecf)))) (q (q (q (w 0x8444cf872e92db 0x306461b885e8423 0x203445e880b110e 0x84609c82c70422) (w 0xc605780310159 0x10f41ea82e90c61 0x1cbe324868485d3 0x9f41cf4aed8bea)) (q (w 0x307e2a6858084fb 0xbfa5e0c2b91781 0x26fc4a08c2583b6 0x30ae15c8bc106a2) (w 0x1bb444489e511b1 0x279625786ae8ddb 0x11345e18c070dda 0xae41638bcb0afe))) (q (q (w 0x1fcc5d387d29787 0x160c1638bc310ae 0x1aec5dc499f933e 0x1b6c2c18b6b04a6) (w 0xe7c1cd8b6d0dae 0x221c3ef833b17b2 0x267e4cf88bb1016 0x30c44cc85a70fc1)) (q (w 0x1f5c3f1866108ea 0x19244dc49998a52 0x1abc19285ad0736 0x16b615c86ed1782) (w 0x14f42d68c370fa5 0x1f7c25789990b02 0x1f343f287d70f96 0x844163899f0a52))))) (q (q (q (q (w 0x15cc388870f175e 0x16b62b584f28423 0x2bb443a85a7184d 0x1ed430986210546) (w 0x11cc23d8485183a 0xb1c2c1857f17b2 0x21cc43b886b104e 0x267e11b81b29333)) (q (w 0x4842dc85b5004a 0x21d407c85a7023a 0xa8c43982c715da 0x6f41044ba7904e) (w 0x10cc20183d500d2 0xa8c5d384730cfa 0x2e5c20787b50e72 0x2e8c1e382e9182e))) (q (q (w 0x30ac42a887710d6 0x147c41387f910f2 0x21544cc851d0a4a 0x21e43fc88271856) (w 0xae437686ae85d3 0x19f461388548cfb 0x12bc60388750b4e 0xa8c309862115da)) (q (w 0x121423a87b5183a 0x160c2bf847308f6 0xb1c17487d50a52 0x21dc4358873104e) (w 0x15cc38787110422 0x17d4575421182ee 0x19f607c89e685d3 0x1b52376c68f0dad)))) (q (q (q (w 0x119c1f84739866a 0x30400a83c09333 0x132c26885350a5e 0x13c41f749e780c6) (w 0x4da278c06308ca 0x62c5f64aeb818e 0x2ebe0778304974f 0x27a5dcc6350cd5)) (q (w 0x18543654bc180b6 0x2f2e3248ac29787 0xfc25f6c61f0db1 0x13d427b856500b2) (w 0x2a3e02b8a8e983b 0x16025e1c3351785 0x252427b4c278906 0x13d423283f09857))) (q (q (w 0xf6c2ec4c3189ee 0xeb261bc6371867 0x73261cca9d11c6 0x134a0e6c0410b82) (w 0x153c6134c498962 0x313635a82e29897 0x74452fca5f11ad 0x29fc1ac80ef060a)) (q (w 0x171a627c3dd11ba 0x2aaa628c627038a 0x12bc27b4aab84e2 0x3ac071877e98a7) (w 0x184c239868698ab 0x31665628a8298af 0x15fa62dc1e70caa 0x18ec3704c5d82ee))))))) (q (q (q (q (q (q (w 0x3d407f872098bf 0x31863b9840f15a2 0xf6422ac45508b5 0x169c5a1445b8c76) (w 0x2d9e5b3828298c7 0x1bfc37e8aab1311 0x153c41d4c659282 0x245e27e891698cf)) (q (w 0x24ea54ac0751529 0x9840f84c6986f6 0x31a663489a698d7 0x26d251fc075147d) (w 0x44462949b586a2 0xce45b5839e98db 0x2c340e9895c98df 0xbca4aec2f905ea))) (q (q (w 0x1eda638c19f0342 0x644639c12100ea 0xee44844c7582d2 0xc6c49d4c778776) (w 0x226a63cc3b3075a 0x16743838c7b8d72 0x31fe08984f498fb 0x3206265803f099d)) (q (w 0x1eda641c1830b05 0x1a403a8207053e 0xb8c15e8b92990b 0x36408e4c8785be) (w 0xd3464384d29913 0xd8c1ce4c8781d2 0x323632886fe9917 0x225c34c870518f5)))) (q (q (q (w 0x31ee1de83bb168a 0x18cc32485d91115 0x1a6435c889b0df2 0xeec1dc8b45112e) (w 0x31f434c4c8f877a 0x21fa63ec3bd0776 0x324e27e8c9198ee 0x145c58c86b5099e)) (q (w 0x3e46444c958a22 0x31f40b481930fae 0x32544208c93055a 0x325642b85110a2a) (w 0x325e1db83b9136d 0x1c1464cc0f9159d 0x225c64dc6b91136 0xeec1568699192e))) (q (q (w 0x220c42b8515077a 0x326444d4c9d992a 0x271c5e44c998d72 0x22443ff88ef1136) (w 0x328634c82ab193f 0x326c28a83bd0776 0x2c6435a8c97112e 0x215c64e88410a2a)) (q (w 0x16d264acc951106 0x25b264dc3bd076e 0x12642cf4c9d88e6 0x329630a8c9a9947) (w 0xce410b80a30e49 0x2e545b4812102c2 0x1fec205839d0736 0x5d41b18007111e))))) (q (q (q (q (w 0x1c9609280a381f2 0x215c64a8ca790d6 0x32a60df82de992b 0x2d62655c6490df1) (w 0xc3e1de83bb061e 0x32b635c85671135 0x289a657c4730b35 0x2b9c3eb4a278aca)) (q (w 0xeec1dc84e09963 0x32d60fa85e89967 0x193c65bc5690dfd 0x7c00a83b49973) (w 0x20a265ec48d1977 0x14dc6584cbf837a 0xc5c1a681349963 0x330635c8698826b))) (q (q (w 0xb7a65ec4931979 0xd340994cc398f2 0x330e4488cc3062e 0xed2662cca91051) (w 0x6fc4144cbf997e 0x1c246528896998f 0x64c18b81329993 0x330e6648cc305c6)) (q (w 0x1b5c3488c7b1931 0x14a40c1857f0a7a 0xd343eb8cc31106 0x1ad444382e3064a) (w 0x32546638cbf019a 0x2af44454c7b90ae 0x8240ff85f503a2 0x225c41480690542)))) (q (q (q (w 0xedc1dc8b4507fe 0x4d46624cbf910e 0x4d664a8c7b197e 0x1acc09a80cd05c9) (w 0x33658c8c7b197e 0x4d607c835905e9 0x2ba63dc7350369 0x1edc1508c95831e)) (q (w 0x29403484731052 0x58c0908581012a 0x326429e80f902ee 0x29635c889b0e0a) (w 0x29465fcc97112d 0x1c1c2b38c989987 0x1ae444d8cc31106 0x4941de83bb0d32))) (q (q (w 0xb42661cc7710fe 0x1f5c662c0d9067e 0x33442082ad1986 0x33642b8ca710ae) (w 0x21fa653c2ad185d 0x2c641714cc389fa 0x332624785a0998f 0x1342665c2ad1681)) (q (w 0x226a21dc4cf0876 0xcd41cd4ccd91de 0x334614b8a32999f 0x222c669c6330bb1) (w 0x32f64488cbc99ab 0x332a66bc3590761 0x18c27a4cd986ee 0x145409b4cdb89e6)))))) (q (q (q (q (q (w 0x337e46f889a99bb 0xd8c670c17d0739 0x6fc2dc888699c7 0x1a4151820299cb) (w 0x33a603084f699cf 0x1a22675c0750241 0x18cc3db88970546 0x176423984850906)) (q (w 0xef41db83b907fa 0x33be35c8a4099db 0x1c743a68c970509 0xbd45b482310566) (w 0x1d41b1839d0736 0x215c44787fb0242 0x62c4c74cf1831a 0x33363828ccc99e7))) (q (q (w 0x33c44358c97112e 0xfac27d4cf190ae 0x215c07c8cf099eb 0xeec156869899e3) (w 0x14442674cf7877a 0xd2c58a45178a2e 0xeac0558b87031e 0x11cc3db851d0762)) (q (w 0x15fc0348359012a 0x5940b1896d174e 0xa8463b887f0242 0x3e40bb8c97112e) (w 0x193c37f4b15824a 0xc5c18d83aa99f3 0xa84074812f825e 0x325c4148897162a)))) (q (q (q (w 0x15ea18bc017001e 0x15fa58ac6cf08e6 0x1474248809912d2 0x145c267843b0036) (w 0x50c58a80b08a2f 0x34407682d1028e 0x22447e41479082 0x4c400d8969831e)) (q (w 0x326444d85150ada 0x51c28b84bf0d72 0xab400780171122 0x51e44b84af1082) (w 0x60c05881490fad 0x15ec2bf847302d2 0x1b3c62e41498a3a 0x5245c380d105a2))) (q (q (w 0x1edc1508077028e 0x20a464b8ba7112e 0xab467b8c7710fe 0x4c20a3c3171082) (w 0x33dc44b8515014a 0x221c1568ca5191e 0x1a6c35a86b11082 0x326467b40a5824a)) (q (w 0x12143db41498a7a 0x225c493896d031e 0xc5e1a68c971052 0x20a444b82a1025d) (w 0x5244208317192e 0x5c0528147002e 0x294051886a814b 0x215c0928cf1019a))))) (q (q (q (q (w 0x2963528cda8147 0x215a097c4930b35 0x18d448c41478e4a 0x145464e859a8293) (w 0x65463943178a22 0x1f5c098816b062e 0x239c29e8cde8263 0x64c64e85370b36)) (q (w 0x21ac00b80f90262 0x3340518883028e 0x28c4418c9310ae 0x3e463a40a390ae) (w 0x4c60ba839a819b 0x324c42b414786c6 0x2b9c06687d6862f 0x145e02b807a819b))) (q (q (w 0xa840ca82090402 0x6fc4fb80cd10d6 0x226a066c8571052 0x1c24381886b123e) (w 0x1b3e2cd85a30a7a 0x1b3a392c01b1979 0x215c0668b15993a 0x3444e140cd862e)) (q (w 0x2c540b484cf18e7 0xc5c42b80cd0d52 0x17dc41440cd8d66 0x1662066c0cd162b) (w 0x12cc2674c758ace 0x1dd403a848a991f 0x15cc203840b0e6e 0x25b41ff82370366)))) (q (q (q (w 0x33444385b90b6a 0xef41db80030772 0x21aa066c661058e 0x32c4066440795ce) (w 0x5a46754c9390ae 0x21ac0ca87b701f2 0x32ea649c8571926 0x22443924ca58036)) (q (w 0x241c44d4725891a 0x2a741d8832511c6 0x22443ff82a1124e 0x32c443587091052) (w 0x33428e88571926 0x249e4488ca4819b 0x172a649c24b0c5d 0xfa44454ca58b56))) (q (q (w 0x198c44d85d911d6 0xef41dc86db120e 0x32c41928ca89963 0x10ec28e852f124e) (w 0x25b435984af099e 0x31dc5a2887f1052 0x33444b831710ae 0xedc1dc83fe9953)) (q (w 0x2ba65dc0691963 0x65414f81ff00ba 0x1edc0df8c9d080e 0x32c403480751052) (w 0x2c6407487d7168a 0x215c06688971952 0x124c29c86ce80bb 0x101e1b28398819b))))))))) (q (q (q (q (q (q (q (q (w 0x33dc26e8cad10fd 0xeec1dc8c7d0a7a 0x21aa63ec537055a 0x215c18b8c7d194e) (w 0x322a63ec05d1082 0x64c3db886b0502 0x215c63e81690322 0x64c617886a98fb)) (q (w 0x158426e887e9953 0x33dc35b851b0a7a 0x12c405183bb0772 0x33429b86cf0e4a) (w 0x17442082ad1952 0x31f444b8857062e 0x158c361851a819b 0x117c23086fe862f))) (q (q (w 0x1c961568cc48d9f 0x17442080cd0fae 0xeec660405d90ae 0xce44c540cd877a) (w 0xab41b282f498fb 0x32b6243866e9953 0x317265ec2490c5d 0xcd41674cc18a7a)) (q (w 0x33c604480b099bf 0x6b41044cfb892e 0x1b5462b858099fb 0x1bec29e86b702ee) (w 0xa3c1c186511792 0x226c44887ff0432 0x1f5c156890a98af 0x315c4de8a551082)))) (q (q (q (w 0x21ac44887ff064a 0x242e42b805d1106 0x1b5c2bf853d1931 0x17444185290306) (w 0x1a841914c5790ae 0x2e1c4c4822b11c6 0x3440a988f30122 0x3e4493811d0a76)) (q (w 0x1ffc2b5856d02ee 0x220c42b80a31122 0x327a479c89b00ba 0x1a6442082ab0d6a) (w 0x47456780d119ee 0x1f5c479817701f2 0x21ac1de83bb18ae 0x220c63b887f1136))) (q (q (w 0x315e485885700ba 0x3741a1872b0eb5 0x3e408e8acf19ee 0x23cc5e4822d02ee) (w 0xc44887ff0fae 0x21fc44d886b0016 0x315c187890b18ee 0xe42b805d1106)) (q (w 0xeec07c8acf1941 0x15fc29e86b5077a 0x21ac42b805d1106 0x14a462b833f1082) (w 0x220c44d80030306 0xc0c18c7300ba 0xe42b805d1106 0x1a1c068844502a5))))) (q (q (q (q (w 0x14a4239811d0fae 0x160407c89270a3a 0x15ac2b681690afe 0x19445e483af0a7a) (w 0xc10c828f0706 0x22443ff889b1216 0x31dc43f886b0146 0x23bc42b805d1106)) (q (w 0x333442b805d1106 0x174441885710d6 0x223c3fd8b628007 0x331c192839a8147) (w 0x215c1b18c2f0556 0x1744418003031a 0xedc672430f8d6a 0xd0e41481ad077a))) (q (q (w 0x1a2c34385f519a9 0x11cc3db82a30422 0x16d44b68b970c26 0xef41db83b9110e) (w 0xc1c7805d1106 0x222a395c4d70d6a 0x7440f2875b8bba 0x1a43db82a30406)) (q (w 0x1cac58a8cb1172e 0x220c1de83b70772 0x20a41a1830f00ba 0xa187c8571922) (w 0xc3c42082ad185e 0x1744418cbf10ae 0x1762a4857e8007 0x17a2187c3f109e5)))) (q (q (q (w 0x5f41cd41ed83da 0x1cae1ac83068687 0xe6242bc1e30409 0x97432248f386b2) (w 0x2d8e0e885dc9217 0xc0262bc3810609 0x78c1814c738d5a 0xd6413b83989923)) (q (w 0x26960b789a49933 0x327e15c86b305c9 0x2c82650c5670df1 0x72a590c3bd0772) (w 0x78c3ad4cbf8486 0xc1de83b903a2 0x331e3ba873e8eb7 0xee41dd80fb09c1))) (q (q (w 0x284266ac87f199b 0x2e4c11589270d8e 0x171c2e281bb079e 0x1ac400188910ffe) (w 0x8ac4ba89268d8f 0x193436386270c4a 0x2a6c2f483e907da 0x22443ff85ab0d62)) (q (w 0xc0f185f5095e 0x16e41518c3a8d8f 0x32c403480750f6e 0x17d40f186c7110e) (w 0x20a400183bd076e 0x184c38786868d8f 0x33b2493c8971936 0x249c4438b150e1e)))))) (q (q (q (q (q (w 0x1d043d086450dba 0x18cc12e847303ae 0x17642ee896d0546 0x222c65880750f6e) (w 0x325c44b88290d8e 0x102c1dc84fd1106 0xc17583bd000e 0x327a363ccd5071e)) (q (w 0x32146584927837e 0x220c64b88970bee 0x33343ad887f09fa 0x25d6363886b1052) (w 0xede1de83b70b71 0x2c561508cbb03fd 0x325c6668cc31105 0xedc0d68b149877))) (q (q (w 0x20a461d88970eb6 0x1b1c4358975110e 0x10442468c0a876f 0x240c17b46c78e06) (w 0x13d41f68c088eb7 0x2240a6497589f2 0x99e133865c962b 0x30260df82bb05c1)) (q (w 0x81a491c2871245 0x103a605c1df0516 0x17b261dc4310a06 0xdd44954c858c92) (w 0x9740eb4c9f86de 0x21b265dc5d90bba 0x10b41fe4cc38b56 0x333630d847d0da6)))) (q (q (q (w 0x1c8e25980e30e45 0x40466ac90305e9 0x33b60b58c8899cb 0x33de01e803303fd) (w 0x16b2415c82b05a1 0x1ae44a945ad896a 0x340619e86d699ff 0x330a681c62b0b99)) (q (w 0x31ec3a34cc38be6 0x341611b86da98f7 0x341e139846f0cb5 0x341619e8d05059d) (w 0xd4a53dc6a714f5 0x1382684c2190446 0x342e08682f700a2 0x1fbc0ce81a119bd))) (q (q (w 0x343e66187ea9a1b 0x253e2ad836b129d 0x203c688c1e305fd 0x275660389d49a27) (w 0x1772612c37f1849 0x34560d1819f07ba 0x203c68bc6350bb5 0x1fac2f985f71036)) (q (w 0x2b6a68cc1a3033e 0xb8a56dc6b501d6 0x43c0718aad1242 0x24ba68dc6b50572) (w 0x346c3bc8d1d8222 0x345440186af15b6 0x206c2fa880f180e 0x2cd425286150fd6))))) (q (q (q (q (w 0x1ad468c86991016 0x68c0cd81a10d72 0x250417f4d198572 0x66c17289c703ee) (w 0x4720fbc2b9102a 0x3bc3fb8d1b82de 0x1de40f083031506 0x1f2c0fb80d101c6)) (q (w 0xae440a819b1832 0x1fac35a8d19103e 0x3ac0fb87ea9833 0x346440f86b51832) (w 0x30660f0877883ef 0xe6a68cc3591515 0x34860c08d1f8676 0x38c691cadb0ef1))) (q (q (w 0x349615c830303c2 0x349e0de80330409 0x25043fb894f103d 0xb7416d81b718d2) (w 0x1544018205040e 0xbf469387790222 0x3bc0fb88150336 0x185457b42db8182)) (q (w 0xbfc0308d2285bb 0xae469280c105b6 0x1ad44ea811485b7 0xc0417f806103c6) (w 0xc94490839b06b2 0xb6c49382b90336 0x452490c17509ae 0xbfc19181e1018e)))) (q (q (q (w 0x6dc55c89410456 0x248417182df0d36 0xb6c15c88150336 0x2efc517881f09ae) (w 0x248615c8a2f103e 0x98c3bc81bd0401 0x76c55682ff021e 0x7de15c8d1d03ee)) (q (w 0xae468e810f1a45 0x1f2a4a7c9211006 0x275616f8d21137e 0xb6c40a819b037a) (w 0x253c46c835903ee 0x2752556c9211006 0x33c18d822b036e 0xd645568779096e))) (q (q (w 0x34740fb894f11b2 0x20540cd89211006 0x30620fbc2db0572 0xc8c46c82ff018e) (w 0x6f40db822b06f6 0x26f417182df0d36 0xb6c15c88150336 0x1fdc61281f70fee)) (q (w 0x137a0fbc2b903ee 0xc8e38082db8a7a 0x1faa490c1e714c1 0x245426f41f783ee) (w 0x6840cf82f6922b 0x6c00f8778929f 0x3e44a749d5802a 0x253e080894e94c3))))))) (q (q (q (q (q (q (w 0x12b2556c42f07f9 0xddc6384bbf8eae 0x2a661eb8a989833 0x18cc634c53d0dfd) (w 0x1c0435284fa98e3 0x348e29e8a409a43 0x345e0d1819f1a2d 0x349635c85470dc1)) (q (w 0x7de0fb8a610fe5 0x298640586151669 0x302635983451811 0x15ea693c17f0245) (w 0x238c5334d2987ea 0x299e61c8a9d137a 0xfba25cc3810971 0x19aa61cc5e908ce))) (q (q (w 0x185440d4d2b8c66 0x3432696c80b166a 0x14cc4ea4d0d83ee 0xc124eac8150a76) (w 0x8141038c79074a 0xfbc034814f00c6 0x13fc23383ff0326 0x133c2f483d7078e)) (q (w 0x1ac42d58cc309a6 0x30e44364c7983c6 0x81c34e8a8f1a5f 0x206c1e382a109a6) (w 0x31e44058a610b72 0x78c0d1819d102a 0x17d42f98d2c98f3 0x134434e85e89a63)))) (q (q (q (w 0x16e440d83c70c96 0x68c0ce880b14c2 0x330c23385e89a67 0x275427f8d330b56) (w 0x78c6988c790a6e 0x135c68a87eb101e 0x1fdc0d18699094a 0xb3c19280d11a1a)) (q (w 0x68416980d90f96 0x31e60fb87ef033a 0x31e663c894f0fe5 0x172512c9d51449) (w 0x343c407405d82ee 0xc8c1eb86330bb6 0xe040d1819f09c2 0x2cd44a787f301f6))) (q (q (w 0x6740d082cf0d9a 0x1a3c35b81f70fde 0x34343fb86b9103e 0x5dc2c0494f98f2) (w 0x343e15f82fe98f3 0xb4a68ac6c51245 0x7dc3f7819d0342 0x34de19283aa9a6b)) (q (w 0x168a69cc6a509a5 0x31cc27a4d3b88be 0x34f624c85a098e7 0x1334358849316a1) (w 0x13f426785a302aa 0x253c40181930a6e 0x1f2c1928d0d0fee 0x6840ce82cf067e))))) (q (q (q (q (w 0x2d4a5a8c1f70fde 0x133c0aa84cd0d62 0x153c5e988dc96a7 0x34343fb87eb0542) (w 0x201c0ce82cf064a 0x1fbc34c84a516a2 0x68435c81a303ee 0x203a5a8cd3501a2)) (q (w 0x1bec31986490bb6 0x2d4440f81a3033e 0x34fe4ef87f297a7 0x35060d0819f0702) (w 0x6740d08d37059d 0x1b145f581f70fde 0x2d4440f8d4117a6 0x34343fb88150336))) (q (q (w 0x2e1c241895896a3 0x330c1eb83e913aa 0x2f4e358894f1006 0xe041d58d150df5) (w 0x176c68b8633103e 0x66c0cf8bd3101e 0x3643e581a3102a 0x298469a80d10fd6)) (q (w 0xb3c1928d0d0fee 0x1fbc0ce8b511036 0x67c69f81a103ee 0xc945a94b518342) (w 0x14dc25782cf17a7 0x34406c87cb0326 0x200c0ce81a11a6a 0x1fbc5a88807129e)))) (q (q (q (w 0x34343fb4d1583ee 0x201c27e8d151a83 0x2d464a7880316a2 0x80416080350ef1) (w 0xfb42758303040e 0x253c4018cc303c6 0x34560d0819f1a7e 0x242a0877117c9)) (q (w 0x34fe4a788130ff6 0x1b842bd86331341 0x30b430986d11a7e 0x34c468a880b166a) (w 0xa84403819d059e 0x253c40184fd0e1e 0x68c0d086b90d32 0x2d440fb87ef0fd6))) (q (q (w 0x1b4469449a1903e 0x30b45b985b91a7e 0x100a59ac1a3033a 0x160c69f811b085e) (w 0x184c34284730af6 0x2efa68ac6b90da6 0x17dc68a85250a3e 0x114c3198b351016)) (q (w 0x268440785dd0bb6 0x1c3c35c82a10d32 0x1fec0d18009033e 0x68416982cf1026) (w 0x1fac27e8807033a 0x200c0fb87ef16a2 0x3502004c81f129e 0x265a880090e0a)))))) (q (q (q (q (q (w 0x63c17b8b4d0fe5 0x2e5c20187ab0232 0x1f2c1678325033e 0x6740d082d301b2) (w 0x206c24181f70fde 0x1fee5a88711100e 0xf1c5c3851d1359 0x3444a788030ff6)) (q (w 0x201c0ce81a105a6 0x1fbc40d8a610d62 0x1b444c847fb83ee 0x9dc14f86710f56) (w 0xb3c38887fb0906 0x6740d08b510fd6 0x206c40381f70fde 0x200c27e80090f57))) (q (q (w 0x28942dc4009929e 0x68c0ce85af1a66 0x253c40184af0012 0x133c1f489d48ff7) (w 0x1fec40586b11986 0x200c257800903c6 0x147464047fb929e 0x202c68a87790d62)) (q (w 0x2cd43198a5118da 0x203c2ee85db07ae 0x1a6425782cf0ff6 0x254c69a87cb01a2) (w 0x6840cf8709100e 0x245a881a3033a 0x7dc3f7894f1006 0x1ac426747798d72)))) (q (q (q (w 0x1c2c53085370ff7 0x1b7400487791036 0x1f2c4a78803095e 0x2d4469a80d101b2) (w 0x1772004c1f70fde 0x202c34c82cf166a 0x1c2c2fa85f7101e 0x6740d0819f0ae6)) (q (w 0x2d440fb87ef0346 0x34b20cec6b90dba 0x203a0cfcb510e12 0x206c0cf85f31a2e) (w 0x2d440ce88070e12 0xafc68b8d12833b 0xa841d289231036 0x20540cd819d0012))) (q (q (w 0x30643f9400996a2 0x1eaa004cd410012 0x34343fb87070e0a 0x26004881f16a2) (w 0x1faa0cdc53d184d 0xef42d440098012 0x67e2228c92833b 0x2e8a0d0c70315c1)) (q (w 0x1acc4da41a38d6a 0x16a635a8b1c83ef 0x30ea3bcc5f51815 0x1ad45eb47ab8c06) (w 0x1b1e20e86c68f97 0x299a3f5c6b51821 0x1ad464347ef8e0a 0x1fde1178b8a8fe7))))) (q (q (q (q (w 0x20222dc55708b5 0x128203fc07f001e 0x1f2a040c4a30822 0xe1c62d44a18966) (w 0x1f2e2148b6e8947 0x2c7a22dc47708b5 0x2f72401c00901ae 0x6c41694807803e)) (q (w 0x203e3818ca29017 0x204e25480f509c1 0xc2c621481587ba 0x2417b82f503a6) (w 0xa1405187509037 0x17041ea47518012 0x1b6a40fc43b0082 0xf742ec494f8c2a))) (q (q (w 0x47a4d0c5a712a7 0x22f45cc49b58202 0x289602481d693ab 0x22da530c0f509bd) (w 0xf742704a678e12 0xf2430b85b495c3 0x3ac6004b1d8d26 0x2cd625a84fa963f)) (q (w 0x2d4608282b505ed 0xff25b7c25d0c8d 0x6142c14b8b87ba 0x27ca0c2c529090a) (w 0x152461349f38a9e 0x2e8e34984de9733 0x1f1a374c6e90d5d 0x2dca5ebc483090a)))) (q (q (q (w 0x22644664bdd8c2a 0x18544b28a709803 0x302e3568bd492cb 0x1ea2608cbe90fb5) (w 0x291a0bdc17102f6 0x1eb2523c5ef0c1a 0x1f1400d8015003e 0x30ee69d859c9833)) (q (w 0x15ea62dc56709f5 0x19ba643c5050a12 0x317a649c25104ba 0x78c5414c5f8d1e) (w 0x142628484ac9947 0x13e213ec18904f9 0x13e2686c06100ca 0x24aa689c05500b2))) (q (q (w 0x16e42db842f0c32 0x1544370442f8012 0x156c48a4d158d7e 0x154c26f4d1781f6) (w 0x23fc3714d2981f6 0x15442ab892a9a5b 0x1aa42694d318012 0x5d40904d338d3a)) (q (w 0x265a69dc0fb1a6b 0x2452d49978012 0x1c4e004871294b7 0x1c5a006c0090019) (w 0x2439047178012 0x1c6600487188e43 0x1d2238fc0090e3d 0x243a547498012)))))))) (q (q (q (q (q (q (q (w 0x1d1e00487468e97 0x85a38ec0090e39 0x2456842178012 0x2d2e0048b4a95a3) (w 0x2c4a495c0091255 0x245c84b138012 0x2bfe0048afe9723 0x2572621c0091885)) (q (w 0x24630495d8012 0x327e0048c9e98c3 0x31ea415c0091055 0x11d449540098012) (w 0x34fe1b5813098f7 0x16d26a0c0e10efd 0x7626a1c92b0792 0x2e7a6a2c71f0e7e))) (q (q (w 0x1c7c3a44d4786d6 0x352e39f81d69a93 0x353605a804f0e3e 0x59605a80b702c9) (w 0x23726a7c10909bd 0x17cc2f44d5186d6 0x75a6a9c5ab03c6 0x19ba6aac7470e7a)) (q (w 0x6c3d34d578906 0x3566459801f002a 0xff26adc721081d 0x2fa26aec47507b2) (w 0x63c1d74be9830e 0xbdc34a85da9abf 0x74c1ba896e9ac3 0x12dc08784f49ac7)))) (q (q (q (w 0x1aec30f892a9acb 0x359e36b86db0d7a 0x35a6125824902a9 0x14b24d4c1a71351) (w 0x13e26b5c7450f06 0x173a6b6c97507e2 0x173e16782d10056 0x214a0e3c1c70b91)) (q (w 0x1b5c34886b905a2 0x1b84226866a9adf 0x6bc1674d718c76 0x7941f685ea9ae7) (w 0x151429f87729aeb 0x35e612b86429aef 0xc1444981db12ed 0x35ee4a0870092ef))) (q (q (w 0x156c6bec0fb09bd 0x36060f185ee9aff 0xa7c1508c011831 0x360e15088369803) (w 0x7442f74d85919a 0x36261c088d09b0f 0x311a6c5c05907dd 0x7442e285ed078e)) (q (w 0x185445e82f30d62 0x182c30682ad156e 0x2192623c4870c1e 0x183c3068c4715d2) (w 0x17cc44c89d4988f 0x30641ac8277188e 0x105c210841d053e 0x2492623c2a1119a))))) (q (q (q (q (w 0x17c42f44d8d81a2 0x311e62388369b1f 0x269c155884310c9 0x7f441b484385c2) (w 0x74448483d70bda 0x40417a82f90d2e 0x1aba6c8c8430c1a 0x184415c89390976)) (q (w 0x229a25dc6b50c1e 0x364635a84fd1b22 0x22f448d85f30b8d 0x120c33888370c2a) (w 0x182c114822504ee 0x36446ac86b50c1e 0x108420b841d06b2 0x311c42784bb10ca))) (q (q (w 0x12ee1d08d83119a 0x183c30681fd1969 0x17a403285e6996b 0x13445c98cb5039a) (w 0xb7c17186ad057a 0x1ad4307860d043e 0xd640e882f2839b 0xfb442188a69b23)) (q (w 0x364c6c885ee9b27 0x183c30682ab05b2 0x32d441b4d9186b2 0x1d7435a8d9105c2) (w 0x12ec0e680e301d6 0x3646623884f0742 0xae40f58a570bdd 0x38c3ae8d9110ca)))) (q (q (q (w 0x183425d81cd01d6 0x311c42783a10c1e 0x1abc062875c839b 0x183c3088af505c6) (w 0x105c13b8c008977 0x20da600c421083a 0x5cc4f14c4783c6 0xa7c0fe8c1905be)) (q (w 0xd64665884f106e 0xe0443280f90742 0xe8620b841d0842 0xd646c2c1491b09) (w 0xe8446881cd118a 0x246c30e85b68743 0x1c4102895d035a 0x23340b9812100d2))) (q (q (w 0x75414f82a11832 0x213c34a883703a2 0x3e46658b4105f2 0x8a4112838110ca) (w 0x10841ac88910c02 0x7344628417083a 0x361446840718742 0x734462835900e2)) (q (w 0x23742aa8a5a80e3 0x5cc09041cd8dc6 0x257617f88648743 0x29fa6c2c61d1255) (w 0x183437d4d918216 0xcb44464d938c22 0x365e2b787009b2b 0x62c2c0853d0e01)))))) (q (q (q (q (q (w 0x364c3838d590912 0x108420e829f1832 0x20dc15088cd082e 0x1c6308860d00e2) (w 0x1226307861113c9 0x32b24f2c6b50572 0x107414f8c1904ee 0x233431a84170842)) (q (w 0x1c446888370542 0x32b60ca85a280e3 0x18343078c470bd1 0x364e1eb85ec988f) (w 0x179a6ccc1010eb5 0x138a6cdc60f0c1a 0x7444e94d9d8202 0x368639087aa9b3f))) (q (q (w 0x65409080751831 0x108420e841702d2 0xc1c1eb89dc9b47 0x27526d2c5ef13bb) (w 0x300641b85f31802 0x32d63058cb50b91 0x121c1fe83d70bcd 0x183c3068cb5078e)) (q (w 0xa7c60c8071118a 0x32d620b8421083a 0x9dc14f88991831 0x360c4668cb513aa) (w 0x20dc20e84170842 0x32d605d86989833 0x160a6c1c10509bd 0x300460c4da78a3a)))) (q (q (q (w 0x231420e84170842 0x1ad4357407180e2 0x183c30884a51803 0x7b61f681ec9833) (w 0x167a6d4c17512b5 0x5f443c4dab8a6e 0x22f448d85c69b5b 0x183c3058229044a)) (q (w 0x183c3068ae89237 0xbce4e882f295d3 0x4046d7cb111211 0x36ce19a83989b63) (w 0x1f926dac70111a1 0xcd44274db782de 0x36ee0ba839c9b73 0x1c443c82771b51))) (q (q (w 0x5d449487009b7b 0x18343088dbd11a2 0x24a6038887904ee 0xae41ac8db3109d) (w 0x9dc6488dbd860a 0x36fe41b807110f2 0x1a5c6df885910c9 0x14f4038887909ba)) (q (w 0x19449484f107ae 0x85a6dfc3ed114e 0x764217873b046a 0x18ec31e868d0d7e) (w 0x2e14373891d009a 0xd9417989cb080e 0x174413b88910c02 0x17cc45e89290a7a))))) (q (q (q (q (w 0x1c443c85f5119a 0x5f4613442f906e 0x10bc46885671166 0x1c443c85f5119a) (w 0x2476494853d106e 0x9dc2b38ce31165 0x272e03888791252 0x272c468836505e5)) (q (w 0x24a429e807110f2 0x183430785e903a2 0x36f453c42f3923a 0xbcc43281e315d2) (w 0x36fc1f784e709da 0x21e413b841d09e2 0xbce494883700e2 0x13b6307860d1b01))) (q (q (w 0x17b4523842f11a1 0x8a440c860d043e 0x20dc27688650c1e 0x10bc0fc85e6885f) (w 0xbcc41b860f0c1a 0x3114620892a85e7 0x1a3435f842b0472 0x2acc3378bb30d22)) (q (w 0x2244300863511f2 0xd9417988c504ee 0x1f12217c07110f2 0x233415188f98312) (w 0x101c1ce891d885e 0x1c443c827706ca 0x40438a811c9253 0x1c443c83250726)))) (q (q (q (w 0xaac156895c8e2b 0x171a4aec1ad059e 0xd644ae89cb8d62 0x183c30583350732) (w 0x2576038887904ee 0x29e6038833510f1 0x1c025c2c3611255 0x2ece30686110ace)) (q (w 0x22cc5d9836b11a1 0xe641cf835902fa 0x1c443c827714f2 0x1c41b5887894f3) (w 0x1a3c0ab84de9883 0x14f419a8a71073e 0x1bec3818701119a 0x18441ac8c4111a2))) (q (q (w 0x1c443c82770c1a 0x1c443c82771b66 0x21e413b8ce09b67 0x36f66d988b300e2) (w 0xd646208d9711a1 0x29e44538db31b7a 0x1834308895d117a 0x1d724aec421083a)) (q (w 0x40c3904a79837a 0x113c1918d4f081e 0x1a3c35d802f085a 0x2dcc36d86710cda) (w 0x233430a8b4314e2 0x1c0429e856f0e06 0x107430686110df6 0x9dc44886010842))))))) (q (q (q (q (q (q (w 0xbcc46285a7114e 0x1c443c827711e6 0x1c464c88788843 0x23ce15c82fe8adf) (w 0x23442b7840710ca 0x1c443c82770842 0x246a210c95d109e 0x21e22b7c8bd0d66)) (q (w 0xc8a620c071145e 0x184443283890216 0x1c411482250c1a 0xd646dd4c9991a2) (w 0x30646208c9905fe 0x1c443c82770d42 0x3bc5704c41909e 0x231415c83031832))) (q (q (w 0x36c260cc8a705e6 0xbcc462871507ba 0x1c5415588588e2b 0x10846208c1910ca) (w 0x15bc0388879114e 0x16da210c95d109e 0x22ca38ac2350472 0x23441c4817d1766)) (q (w 0xe741758229044a 0x1c443c827706c6 0x9dc1b1839d123a 0x81248ec07110f2) (w 0x29e615c8d1d14f2 0x9dc1b1891d0731 0x29e248ec07110f2 0x219415c8303021e)))) (q (q (q (w 0x10844ae884f123a 0xc0c0778d348843 0x1dc47c491d8572 0xb7c6db80df0eba) (w 0xe641ce8325150e 0x7ec48e886506c6 0x2574427842100d2 0x37e038887904ee)) (q (w 0x7ee30686111941 0xbfa210c38b05fd 0xce449548f98d42 0xd640778306923b) (w 0x9dc1ac8ce092bb 0x297a53cc07110f2 0x37c41b4a5f87ba 0x184453c86fa81bf))) (q (q (w 0x9dc1ce4a798c1a 0x1c02543c07110f2 0x233430686110336 0x19fc6d68a8706b2) (w 0x29e603880df14f2 0x30ba543c3d30b99 0x249c17288650556 0x3066359807110f2)) (q (w 0x30640748a2d0fc9 0x3066038887904ee 0xe7c038817510f1 0x17e460c884f066a) (w 0x87c33f82a703fa 0x1c443c8277044a 0x1bea33fc0df05e6 0x3066306861106b2))))) (q (q (q (q (w 0xcd44278c411085 0x306413b8399064a 0x20dc0fe807110f2 0x19fc0fd88a701be) (w 0x20da06fca791166 0x5e446687c50546 0x9dc203839d085e 0x21e406f88d106ca)) (q (w 0x17dc41b41fd80e2 0x21e415c8db8880f 0xdac1cc842100e2 0x21e413b8229044a) (w 0x219406f88d100e2 0x20c05440df83fa 0x10861ac8bae83fb 0x7c40f7806518d9))) (q (q (w 0x7c60328ce883df 0x2ac468682fd03e5 0x8942b38bb309fa 0x10be25780df05e6) (w 0xd8c35782b910c9 0xcd4427839d0d6a 0x10bc459818d073e 0x9dc3078611095e)) (q (w 0x171a217c07110f2 0x297a33fc1f903ea 0x231406f81d10a92 0x182c33f484385e6) (w 0x1be233fc0df0c1e 0x14f433f82a70e06 0x22f434986b109ba 0x184410f8abf0bba)))) (q (q (q (w 0x74403882250c1a 0xbcc46283dd01be 0x10bc45388431166 0x1ac433f8836854f) (w 0x37c0e88abf117a 0x3542217c2f3118a 0xfc427988438a7a 0x1c443c841d03c2)) (q (w 0x37c27e81ef095e 0x219253cc22505e6 0x13f40f78a791252 0xa9c46880df044a) (w 0x7be21788a705e6 0x1a02217c6b10cfd 0x2334151849d0e1e 0x10bc45e8aaf0c6a))) (q (q (w 0x107420b860d03f2 0x7bc06f81d10c16 0x234417988c500e2 0x1e82038c837054e) (w 0x7be32280df8e96 0x229a0fcc06507e1 0x6b416742a787ba 0x10be31c892a85e7)) (q (w 0x1cfa33fc6b90da9 0x29e665d89298e3e 0x1f925d7c51f14b5 0x29341d54c19869a) (w 0x29360388229043e 0x5a40c18c190765 0xc2c4954c4180e2 0x1ab456d83d49933)))))) (q (q (q (q (q (w 0x105c07484cf099a 0x33a61b586e69943 0x24aa686caeb02a5 0x19c230bc6190c2e) (w 0x17c1f8461988fa 0x1c1454f88369b2f 0xeca6d6c0710c16 0x14a43f2818f069a)) (q (w 0x22cc24e8c410b06 0x11cc038841d082e 0x36ce03a84009883 0x126445387c507ba) (w 0x23142398c4103f6 0x182c30686871b5a 0x276a6dbc70500e2 0x10024edc60d0c22))) (q (q (w 0x127403a81fb054e 0x11cc20e84170f8a 0xd646348580854f 0x12644598b4102ee) (w 0x36dc42782ad054e 0x182c306868708e6 0x21946d688c500e2 0x3062634c70513b6)) (q (w 0x368c09083b302fe 0x17d441b4c1980e2 0x182c466860d0d06 0x1cc57f4dad80e2) (w 0xbd42eb8be50802 0x18044b7891911ca 0x310a6dbc2ad1122 0x13e44534db981aa)))) (q (q (q (w 0x36fe1ac8b9e9b7b 0x33fc3f2818f0762 0x22cc24e8c41109e 0x1a1c20e8c6911a2) (w 0x105c038860b0c1a 0x3062620c8cd10f2 0x12643e2807501f2 0x182c30680710d0e)) (q (w 0x3428486e09833 0x1ae406a85d70d32 0xf2c07c811f05ee 0xf741f088910b4e) (w 0x101c45e400d855a 0x100c60c884f001a 0x1a0c63488d10802 0x1f1403a88c508e6))) (q (q (w 0x182c30686870932 0x2794453400d80e2 0x11cc20083dd080f 0x1a1c24c87c500ea) (w 0x2334038860b0c1a 0x13cc1ac8ba08a13 0x293627e84af149a 0x229a5d0c03d0395)) (q (w 0x10041eb83dd149a 0x1d400688650a12 0x231462084990f8a 0x183434384731b5a) (w 0x31a446880710c16 0x2cf2006c8cd10f2 0x6f41f7875d095e 0x1ad4103820900ca))))) (q (q (q (q (w 0x1074308840100d2 0xf5c23980710c1e 0x29362a38d9c8a13 0x183c30586b10b89) (w 0xb4411a8746967b 0x1cc08c8aff124a 0x306615688910c02 0xbdc1ba836f0802)) (q (w 0xab42f481d112de 0x183c3068509109e 0x229c0f683d708e6 0x8946cd83d7149a) (w 0x183403886850c1e 0x31a446882eb0c16 0x1dcc28f857a83db 0x1426448860117ca))) (q (q (w 0x1c6408f82b51969 0x310620183cb15fe 0x1a41fb8afb0411 0xf841ed85091882) (w 0x30b435c80711122 0x1a41034afb8b4e 0x2bec55e840103a2 0x1c434284730ade)) (q (w 0x31a4468860b0c1a 0x35ca2b7c1ed118a 0x296c6194afb867a 0x36dc1b78afb1256) (w 0x169c34c8c2d190e 0x358c15688910c02 0x365460c4afb8d72 0xcf440d4c198232)))) (q (q (q (w 0x6b449282cf01aa 0x306417b81d10406 0xf1c201806900e6 0x358c57d88bd167a) (w 0x18042b7884f055a 0x1c434284731122 0x31a4468860b0c1a 0x7b641b81ed118a)) (q (w 0x33f22b7c547189d 0x206e20185b900d2 0x296c57dc1d1155d 0xb3c15582af05fe) (w 0x169c310881b0b66 0xbca40dc0711122 0x1ac424485c70556 0x147c292881b117a))) (q (q (w 0xea419289070daa 0x213c67f87e5031e 0x182c2b788a713ca 0x36fc35c80710c1e) (w 0x127441b8c47118a 0x1a1423981ed10ca 0x182c20e84170c1a 0x22cc63488d100e2)) (w 0x7b646688790e12 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(4,32040223829836485148057604),(6,140753259855936),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,7674638256168252850309),(39,56631425687559),(46,6510313559),(56,1925297),(63,11275468937),(64,131956429430928),(71,66498484113164671900614789),(81,33852395074151213481426960),(82,1130525566757953671),(102,8523374642),(111,1652879341253935148),(149,9224371956933029240979),(151,72846082666534655126773920),(152,4362584124),(154,12818243634),(163,4362567735),(164,69826572509246),(178,423372451980943379),(179,423365306162085910),(189,85771571437601),(194,6509797393),(205,122603130593312),(206,218259904036963),(207,16108069005),(208,9408924968811891458255),(209,990910128676315293),(217,1315079681447600132),(218,1315106069726666756),(227,8707908163811694452869),(229,810742502202318980),(230,314473646016356425058098823212),(231,1026919682631049348),(235,1324087980348203014),(236,1324114368627269638),(246,1157554312420655168),(247,311994743918519647700338982956),(248,972895731106242695),(249,1035927981531652230),(251,1031424932129906845),(252,126457663250599),(253,1153061708111814871),(254,62870046285209169761992837),(264,636374933080365630774510886998),(267,1769972931565568044),(290,8855504636049311998088),(298,56631627014151),(307,1144046262788145329),(309,13825794191),(318,35738154803217),(332,8633945523490613641361),(339,9445881512850913099879),(347,14757656497436332810258),(353,9408938480159858057363),(354,837769598330101906),(365,122601385639958),(366,62129185718308),(367,103366241058964),(372,9408924972110828724393),(375,4501446951832817950743),(377,90713736257586),(391,69521425955105635693084806),(395,9408852908469007302810),(399,100067639189659),(400,1099002567986733211),(401,77078245444430635421286422),(417,53330676531260),(427,103915929854108),(464,1476534280),(474,80273342496835),(475,1777731),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(486,1459221259950268420),(490,125358017388676),(499,12027736550504854511622),(503,117661570228358),(504,126457663250566),(505,126458200121478),(515,129204898668630),(519,15053020595190753755202),(521,923326993851793540),(524,932334193106534532),(527,986377388634980484),(528,100616454529047),(529,119860593524899),(535,18777597050402363529304283675741339692),(541,1098997070428741780),(554,38387453479846891496267846),(556,9445818439365111021737),(557,69826572378191),(576,436899746557460497),(592,125358822563987),(593,9445881510650816422063),(598,1801489334743490578),(604,77380661380287484403196064),(605,9003069557248934428806),(614,120960776175764),(618,34088551882774),(630,1058472919314129065),(632,14966907031),(644,119692326683573416144519244),(651,91818885718148),(695,824228557710172247),(724,990910679371653253),(726,1148538315999994054),(728,4021845122763840700453),(740,1062977070777794724),(743,247607957346947703477347958790),(779,2292182188181463838263381710028846),(780,62129655357488),(785,13429734148748914294828),(790,131957302001836),(791,131957301805228),(792,130307430383788),(801,13503521126143398363182),(802,13503584177088541343790),(803,13503584176538181550126),(813,1080995317645164718),(814,1144046262788145326),(815,1144045712428351662),(830,4362526758),(831,8523710524),(867,9408924972660719100111),(868,139654822838458),(869,59380406452284),(871,1153061706366836926),(884,77682892848727232232439986),(886,6174695484),(905,1751936540138848260),(906,55531914371117),(907,1769950938648330244),(908,1787965337157812228),(909,1153027620096827559),(910,1751958533056086060),(911,1823994134176776196),(912,1842008532686258180),(913,99516138307731),(914,3691421725),(915,3318031),(916,3350799),(917,824256599484973119),(919,77077913394053208803508400),(921,3219749),(922,3252517),(924,67077457584181),(926,3252519),(928,3350823),(929,14646976032994075500562),(930,14352044320389790793794),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(936,2271773491464582780496249394085892),(937,3350833),(938,14499618272979467206722),(939,14794766178158820032578),(940,117268165960611931365933084),(941,423386197419933718),(942,129202415255684),(944,3252549),(945,3318085),(947,103911097409604),(948,3252551),(949,3318087),(951,14942340130748496445506),(952,1787978535861379090),(953,14610298737421724516418),(954,3318097),(955,3318109),(956,1085494515534733448),(957,12433582936723997425730),(958,80273342496875),(959,92368775725188),(960,1026900988382969956),(964,864771401797632064),(966,1143994578694602878),(968,1080944183911415920),(974,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(981,15053034108739421585474),(982,657604719426961424),(988,8634116662475879710870),(997,6778658893),(1004,810728206269186100),(1013,8633891475896837357725),(1015,77077913385024565716205728),(1017,8117513254468970586246),(1019,6778396717),(1021,1031445275444134036),(1022,7121303500047816253494),(1024,9003042556542897651821),(1025,1823994134915096582),(1027,8634058124478226407589),(1029,454892702778163205),(1031,77077913344508114605703313),(1033,5839044627),(1034,6912925715),(1039,73753072152123709762871444),(1045,2150098844208105591415719610859524),(1057,14966317121),(1067,8560329682331811217544),(1068,47833118335026),(1078,8560329705973257527465),(1088,77380144857964065217847501),(1090,9408893443614701092999),(1092,9408969986663605567636),(1094,32989040254996),(1097,77077654900915705845399702),(1098,69823350931488),(1100,62129185357841),(1102,62129185497105),(1130,35738154885149),(1131,56631157776466),(1132,104465887043734),(1133,846776247090651269),(1134,8523595838),(1135,8523595831),(1136,6383316631413488566420),(1137,9408893426020367302818),(1138,69825297276990),(1139,77077323026176458423279776),(1140,6510272582),(1141,9408812373322977894598),(1142,463909248217432086),(1143,8523620407),(1144,53332622811168),(1145,104465887043750),(1146,1071984270166614182),(1147,47832447057940),(1148,134702926586022),(1149,1153061708313116883),(1150,66498963579883003948712076),(1151,67624126308374),(1152,572008833883758614),(1153,51682885394454),(1154,47832917008437),(1155,8523579452),(1156,47834259308599),(1157,13503584177088541343783),(1158,60480052568134),(1159,13540387581146570522690),(1160,54432134520902),(1161,8523726942),(1162,572017632124526614),(1163,1099002018902237332),(1164,8523726910),(1165,9003069581438190166116),(1166,2150158270771006118245676865765422),(1167,69825297129527),(1168,8781695141208258961583),(1169,8633945523490613698722),(1170,30240126828564),(1171,1031424932129874068),(1172,1328598175166021636),(1173,262470492037476332793191841836),(1174,9408924976506190790818),(1175,824256599686299783),(1176,134153036538003),(1177,104465886789779),(1178,55529901023268),(1179,572019281996005438),(1180,1098981675453816980),(1181,1053947328648847525),(1182,8781695141206178586793),(1183,855784546259771542),(1184,9408893424920318804130),(1185,122602056712224),(1186,127554691555464),(1187,69825498669118),(1188,116010759012502),(1189,1144045712428294318),(1190,77380144857964063808397509),(1191,62129185718332),(1192,10939973686),(1193,60480052543575),(1194,9003029041897000100018),(1195,2271904730338006202848682145497134),(1196,13221101638),(1197,69823350833184),(1198,824256599484260375),(1199,604187283354563639420124758212),(1200,1098993770953867357),(1201,32989040255012),(1202,62129185456164),(1203,572010484829143110),(1204,544759511306770669516230901905),(1205,571992890495336480),(1206,655427),(1207,34088551882790),(1208,62871706505693199774892168),(1209,9224471039422762541239),(1210,69823657410009289765077124),(1211,631420149206578397316054794390),(1212,8523710556),(1213,633898146528692003996467200157),(1214,9445602264932790042685),(1215,1080989267109191734),(1216,62128917282848),(1217,633898146676441616215547707565),(1218,9445818464106941382829),(1219,633898146676450631113330262220),(1220,1148555905367113890),(1221,67077793087533),(1222,10133700616),(1223,508960090515308561),(1224,62128917282833),(1225,633898146676450631113330000044),(1226,12684574812),(1227,2576168110887181895000463889670188),(1228,131407076188294),(1229,10133700628),(1230,67076383940677),(1231,1315111018065862660),(1232,60480052568151),(1233,1040432131317489716),(1234,69823350874141),(1235,1098981675453816996),(1236,8634116660276118233255),(1237,6510313552),(1238,7584096348),(1239,62871263824369476659413128),(1240,7121298999746523037841),(1241,15905800284),(1242,47832446959624),(1243,62128917102660),(1244,1148555359906676799),(1245,67627213692996),(1246,8633945525140149616802),(1247,8633927506343123763357),(1248,864796144030826669),(1249,3691249684),(1250,92370050818182),(1251,1098977826827509908),(1252,1144046262788087982),(1253,1062977070778040484),(1254,11275468809),(1255,4161200166),(1256,69825297104947),(1257,8523276326),(1258,1026940575633997924),(1259,869299193499615293),(1260,53332622934045),(1261,1153061708111552695),(1262,60151070112832410555760727),(1263,3691397158),(1264,1040437078246555702),(1265,9999482902),(1266,129207046168757),(1267,40546200512425496035685994571203100823),(1268,105007051751446),(1269,2147647493),(1270,30240126844950),(1271,1098997070428274781),(1272,1098997070427824149),(1273,139652338819167),(1274,391851654179504150),(1275,1044961022799282309),(1276,134702926586006),(1277,29139205685253),(1278,117661570228391),(1279,62870636653085369849487502),(1280,6174507059),(1281,50581561843732),(1282,98410317651988),(1283,29139205799955),(1284,92369446510685),(1285,1031445275443626117),(1286,117659019255878),(1287,73752592509748489774080050),(1288,1126034062429315219),(1289,594278926303732231058777817224),(1290,67077793423452),(1291,122060287959190),(1292,67077793030189),(1293,864795044384964763),(1294,864776894657568821),(1295,73751559406503730701631636),(1296,69825498677280),(1297,9003056068993060806820),(1298,1324087980348203017),(1299,68010194893611054185111712),(1300,35737685065760),(1301,1098997070764212372),(1302,4362469405),(1303,8523538497),(1304,486444288650280980),(1305,9445818464106941358256),(1306,14362632343),(1307,8523669591),(1308,495452589698629654),(1309,633896029395861152452834492561),(1310,633902377769060657947357741201),(1311,7583875089),(1312,572024230469492830),(1313,14362534021),(1314,66497856833787026402869393),(1315,631419243840446821342454792354),(1316,633897844481704544924962390160),(1317,8302007728900404797638),(1318,572010484829044791),(1319,1013430327178879174),(1320,972895730301067411),(1321,9408965501208202059959),(1322,8633945525139679756445),(1323,109413689344135),(1324,99515734925349),(1325,314470321470415540720478142508),(1326,1035926876180766772),(1327,56631157776422),(1328,51682885648403),(1329,91816603738210),(1330,8523538487),(1331,9482770500696165826656),(1332,633896029395829624506663829661),(1333,67627347927110),(1334,77380144799408473029337248),(1335,77379554476576516559077533),(1336,67077793423420),(1337,1071983720075149383),(1338,1153061709118423151),(1339,12818833502),(1340,255045269358210332626765529092),(1341,9445863475360914858144),(1342,633898146528692003997742284960),(1343,56631157776406),(1344,633896029395852146353091379345),(1345,1148524020133937318),(1346,123709958054038),(1347,9003074083391569952901),(1348,5172633490890096238072543470485671),(1349,8523538494),(1350,103366241058837),(1351,1044962122310688903),(1352,77380661366797577248817318),(1353,77380661335254237378371750),(1354,7583858705),(1355,124806717800596),(1356,9408852906269715120199),(1357,1085494519158849702),(1358,9445818439364506919072),(1359,77380661380311127124476073),(1360,1040432131183132807),(1361,125355601207437),(1362,60480052453414),(1363,76775792421428668772040852),(1364,1031423832416747653),(1365,131403921899695),(1366,59928753053766),(1367,60480052568102),(1368,9408852906269715611798),(1369,572019282331623472),(1370,100617260679231),(1371,62129655119889),(1372,77077654900917355112841366),(1373,72846082459336082153635976),(1374,56631627399206),(1375,56631627538470),(1376,1148524020133961878),(1377,77077913403061505019486370),(1378,1153061708312854707),(1379,1071984270167023814),(1380,73753035317191152250495140),(1381,819740898450972726),(1382,77380661380303427791585442),(1383,9445881505698315427862),(1384,14647138180723541983236),(1385,14942340133497879494722),(1386,8855473082259450224692),(1387,139650191073343),(1388,508942496181780497),(1389,99517749076101),(1390,9002835366219214913669),(1391,98966516015165),(1392,56630687973398),(1393,77077913385045456571408520),(1394,9408924972107674493094),(1395,4362526749),(1396,1058473471284535465),(1397,119859250946199),(1398,77077913394052657503928489),(1399,98410451886102),(1400,62128917282881),(1401,6493974569610130817105),(1402,1098981675319574661),(1403,59380406648868),(1404,62128917086216),(1405,91816603738213),(1406,968389381894357087),(1407,1787965339640979460),(1408,869298093987987519),(1409,123314603042287727034376258),(1410,53332488708128),(1411,7584178224),(1412,7121262956098378498064),(1413,34088551628819),(1414,4161200147),(1415,572010485097168925),(1416,45633893752854),(1417,19949194611137382822494212),(1418,66498483964537087903039633),(1419,572019281996062758),(1420,99515802632259),(1421,9003002018649632841885),(1422,62129185644621),(1423,896315842521899142),(1424,69826572509251),(1425,981897982156210240),(1426,62870636594536924620849285),(1427,1144034165945630846),(1428,130299712094288),(1429,508960090381459488),(1430,69827176415291),(1431,2147549191),(1432,9371972879435973804068),(1433,7584178256),(1434,999919528229519510),(1435,508966137896763471),(1436,14462814868921438027822),(1437,1098993770953416725),(1439,76774722469722402436710526),(1440,4161200178),(1441,62129185767492),(1442,15301746755),(1443,876604),(1444,69826572492860),(1445,32644391618763516815966236),(1446,72543814187520866819375264),(1447,9408965508355497402551),(1448,47832447107091),(1449,66498890018103733714657428),(1450,68916889231285583149793437),(1451,876636),(1452,549493036112371767),(1453,6174507067),(1454,6174498845),(1455,69827176046639),(1456,69825296998447),(1457,91816133935174),(1458,77077913330981370322133154),(1459,17614096554156082120664074686847877136),(1460,30239858483222),(1461,6174416941),(1462,6174548027),(1463,13503584176538181550119),(1464,56631627227183),(1465,59380540940324),(1466,56631426277455),(1467,3691249672),(1468,77380661380308928101482672),(1469,59380540940356),(1470,119687567288490562035482690),(1471,9445881489759759950000),(1472,55531578957860),(1473,8523702366),(1474,17614096554156082120668585983862038572),(1475,1098999269787467924),(1476,572024229395554336),(1477,56630687957060),(1478,69823350923296),(1479,490947890089598984),(1480,19949194611138482535448580),(1481,108312969494662),(1482,4362559520),(1483,6510116881),(1484,62128917241888),(1485,77078245412924138787963070),(1486,1098999269787074629),(1487,8523620414),(1488,810742502202318997),(1489,54432134520854),(1490,972895727079120967),(1491,6510329873),(1492,1148548761762906235),(1493,14610325770565971460142),(1494,9371815281487770419216),(1495,2576140873485902440565880637571116),(1496,7181475908),(1497,1148547112696996030),(1498,2271899778577775274351287710793772),(1499,15053047628335000698926),(1500,572019282331623504),(1501,8892375605650314944687),(1502,981902380337037398),(1503,262470492332655769768214151186),(1504,113261375840399),(1505,508962287794004021),(1506,1148548762098712766),(1507,122060220711062),(1508,77077913385040509440196770),(1509,77077913385045457242562722),(1510,55530034888709),(1511,1098981675453816989),(1512,106115154485405),(1513,66498890018088340350468157),(1514,9003038047446651535492),(1515,131951059804241),(1516,53332488609824),(1517,8191327264458147283090),(1518,62129320009764),(1519,8634103167071704154309),(1520,67076719386653),(1521,122408425186410819356295234),(1522,119688342092277903713206338),(1523,62129185620016),(1524,53332622712861),(1525,8892384591956164354210),(1526,549494686051049532),(1527,140753260757118),(1528,134153036538019),(1529,1130537659036631188),(1530,999917328870326343),(1531,999917328869679127),(1532,99515802632220),(1533,869294244891959444),(1534,9445818439364976574609),(1535,1098984424098521116),(1536,1126024165750907058),(1537,7248511067),(1538,2398355982998862823446),(1539,15436906723),(1540,1031430430090764457),(1541,9003038047444571160708),(1542,66498484090639526938181777),(1543,9445881521099398168751),(1544,7895909078422180773920),(1545,604183655728356383366185123981),(1546,436893149622231072),(1547,53331616104480),(1549,1842000837849948164),(1550,69521536635570077949935753),(1551,53331683303456),(1552,463926291318824992),(1553,292764215503224854),(1554,869295345343258793),(1555,62128917299232),(1556,35738289020960),(1557,7969961822626344386710),(1558,6778798157),(1559,4362526770),(1560,8486475169637499846790),(1562,130307430326404),(1563,62129319985231),(1564,70126220951341722831732870),(1565,9445746396616225054880),(1566,12027736550504988786756),(1567,463924644199129120),(1568,8052418700548291658526225644716038),(1569,17614360195764928077450771906454241284),(1570,56631426162767),(1572,1098999270055903380),(1573,69826572460064),(1574,103366241173652),(1576,73753367372096930460377261),(1577,118761685827734),(1578,99517077823622),(1579,1148524020133838998),(1580,77380661366776685990961318),(1581,9408852905719624155286),(1582,6510329948),(1583,572019281391935567),(1584,262471701406067351385574752260),(1585,62129320009796),(1586,633902377769191259588846256290),(1587,139649251811423),(1588,140203907702977),(1589,1035925232349929606),(1590,972895730301067399),(1591,50581897322528),(1592,1153061705090981983),(1593,8191327264456805114006),(1594,77380661308244735987212496),(1595,5839020087),(1596,6510329936),(1597,2150175605558518084890695901233196),(1598,67077793128493),(1599,67103352950441142543073414),(1600,1098999269854691461),(1601,53332488618013),(1602,9408924972660920205478),(1604,29139205857302),(1605,35737819283488),(1606,9445881516150320775343),(1607,1098999269854183571),(1608,1040432131183288470),(1609,62127776063527),(1610,62871263855893024783581320),(1611,7584096323),(1612,2150158270771006118244577354039340),(1613,7248584771),(1614,1712195),(1615,2576128490155799620174094440783916),(1616,604185771975874141903767543965),(1617,9408879915220948369577),(1618,9003056070092773687460),(1619,4362526773),(1620,571992890495377430),(1621,9445881521099398504670),(1622,77379554481080115716956305),(1623,8302034753247350358097),(1624,548872),(1625,5839020054),(1627,9445881514501254799550),(1628,9445881516150522241214),(1629,10847149439983603335174),(1630,131957301805245),(1631,810740302977540228),(1632,14966071388),(1633,1040457421293019305),(1634,3557179421),(1635,2760999),(1636,77379554490087314904318097),(1637,4161200181),(1638,67077793226822),(1639,35738289086496),(1640,77380144857964063606808745),(1641,131398552535110),(1642,423386197889835030),(1643,1153027619291398207),(1644,8523276341),(1645,999917878962176135),(1646,122608030015634),(1647,35737685082148),(1648,53330676531248),(1649,53330676473904),(1650,51682885484599),(1651,72846340682231216505757705),(1652,69826371108929),(1653,2147663889),(1654,3557007382),(1655,69826572509278),(1656,62871706577752443885592712),(1657,62128917299217),(1658,8191322758109539254407),(1659,792726454291046533),(1660,9445881516150320914622),(1661,72845344589573134576918664),(1663,69825498357789),(1664,67076383744045),(1665,73752924623204367514050724),(1666,50581092057133),(1667,131957436235919),(1668,105565801316527),(1669,391858251249369095),(1670,544759510679549845812915896460),(1671,104466155495590),(1672,1040435979809603753),(1673,999917878961578119),(1674,69826371084375),(1675,8523726935),(1676,12818833495),(1677,35736074240020),(1678,968374537145360519),(1679,35738288914461),(1680,77077802650529023699435670),(1681,1004372544080191591),(1682,69826371133527),(1683,15944260919304),(1684,6107619410),(1685,131399223705680),(1686,572017629976780822),(1687,574474002033391384641664237702),(1688,2576128491667288936085707345477676),(1689,124809335308436),(1690,4362256392),(1691,1153027620231053373),(1692,1130537661654139028),(1693,5839003656),(1694,77380144799411771630944401),(1695,8523358268),(1696,756691059061342340),(1697,17946728128607861300258957993254961196),(1698,30830043577577798159613956),(1699,8523620417),(1700,262463237744553761983627837444),(1701,1819483939358957574),(1702,2089330845373090467388814004494340),(1703,51682885648391),(1704,8523595841),(1705,1071983720276615337),(1706,32038674285319895036256262),(1707,62129789739056),(1708,1008926177124515936),(1709,262470492037476332790507159556),(1710,53332153065540),(1711,77378373754336014173970577),(1712,495452587550883862),(1714,999917878961954963),(1715,262473817099998114286678687788),(1716,8744747577974843482260),(1717,262472305979671133941301526556),(1718,549710667369995814319500083332),(1719,1144013267573112852),(1720,572024230469533775),(1722,8560329705974398263431),(1723,119687567288493311217205314),(1724,13503521126143398363185),(1725,631424986680973997978596769954),(1726,6308946002),(1727,8523538514),(1728,8781690634857772146857),(1729,423386199232012307),(1730,2292182188181057955849465059819566),(1731,1071983720075411495),(1732,1058452028123439230),(1733,117661570228361),(1734,81917307691044),(1735,8892402627248280846502),(1736,56631157776439),(1737,1071984270166507591),(1739,126457663250575),(1740,51682885427238),(1743,11208220727),(1744,269899643983874462136911577092),(1745,1058469620443521046),(1746,4827785482278566801817606686490711),(1747,121502545084448),(1748,8523358256),(1749,9445746397715199426717),(1751,391851654649405462),(1752,47833453936695),(1753,5369282577),(1754,9224444022773605974142),(1756,144296838723706290810587421937615167987716),(1757,4362584112),(1758,8670969632521310093398),(1759,12818833505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719865,get4 s2719865 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719865 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac408f80bd0d31 0x100c1e5871901aa 0x63c4eb82d0817b 0x1c643e280d50562) (w 0x142405e807300ea 0x1c444883e107b6 0x23142d38c2d0d72 0x12264688cff0fca)) (q (w 0x18fc65d873d0a11 0x122420085d900de 0x36fc46285a7185a 0x3543b8448991a2) (w 0x296c18882d10d32 0x188446e86e10ee6 0x241c36a85750a3e 0x1f140c783a9064a))) (q (q (w 0x15bc2448475090a 0x224430088651b7e 0x169c61686b900e2 0x234467f87e5118a) (w 0x101a188c8d111de 0x267c2da44078ade 0x1cc1fb84898b72 0xf6c28487351882)) (q (w 0x30b435c889107c2 0x23bc432449d8b4e 0x22f4188884f080e 0x23442fa85f7118a) (w 0xc4638488b318d2 0xb3a203c0d51ab5 0xc4441b4509855e 0x7b6466887903da)))) (q (q (q (w 0xc462a5863f0dc1 0xe6a006c1ed0019 0x183430883351372 0xe3c10888a683db) (w 0x135c27f8ca08423 0x1f9448d85af0422 0x7b442786b50a52 0x1c3c2c0853d0a3a)) (q (w 0x6342c18573071e 0x1dc60168b908b6b 0x1a1423985b5106d 0x2334038860b0c1a) (w 0x2e9c14245b5801a 0x7b43aa853d0e9e 0x30b461f8d670a3e 0x17dc45e85a70fee))) (q (q (w 0x94c46688910c02 0x63419a839f0736 0x15fa0f6c837001a 0x1e643aa851f0a7e) (w 0x2afc4d0825d0c8a 0x30b461f86b50422 0x18042fb88bd0b4e 0x1b740c688cd1122)) (q (w 0x213c1c785730e1e 0x1c3c2da81ed106e 0x7b6006838f0ae6 0x17a443281d10cf9) (w 0x183c30685f515d2 0x23340f688c5106e 0xf746de41ed801a 0x2192108c40107ae))))) (q (q (q (q (w 0x8444628ae901f2 0x1d40c4812101de 0x16342c984990f8a 0x182c306868508e6) (w 0x95405e421180e2 0x1d3c14280750242 0xe7c5af8747042e 0x169c4488601171a)) (q (w 0x1ae419a86d50c42 0x163619a8d3e817b 0x3e42dac9e510c9 0x1fdc6a4467d8242) (w 0x24641ce8b0d0c82 0x2e34448860106ca 0x1cc03785b51037 0x32ea2dac84f0cfa))) (q (q (w 0x1bc38b881b0e76 0xf7440a840100e6 0x169c44885b5114e 0x206a33ec1750b6b) (w 0x134443283d50046 0x1ad427e84af13ca 0x22f40908255082e 0x246e427812301a2)) (q (w 0x206c2458cc71975 0x1cc03a806f07f2 0x206e2d38c45185a 0xffc32083cb1a99) (w 0xf7455f89a10202 0x484091891b114e 0x169c45988911036 0x154426e481b917a)))) (q (q (q (w 0x206a48dc3dd094e 0x22f42c6867d02ea 0x8442fa85f7118a 0x2334459870311a2) (w 0x19f638e87928423 0x20da3bdc77b0915 0x7b600681ed0422 0x62445984990f89)) (q (w 0x2f42da4211831a 0x11cc24c82a711a2 0x22f42fa88c50422 0x1a0c34388370bee) (w 0x2334305860d00e2 0xf1c24e83fc854f 0x229c4f281a310ca 0x160405e8547109e))) (q (q (w 0x160c29487e50a3a 0x22cc2c0853d17de 0x17dc46288bd054e 0x11cc10888370bea) (w 0x18340f686830d0e 0x3446680710c16 0x100c2168582801b 0x1c5c3a740bd88f6)) (q (w 0x7b6142807300de 0x846495832f1ad5 0xbe2153c8910c02 0x140c369449d9926) (w 0x3fc39045b58d76 0x300442740f581ea 0x1af419686d48c17 0x206e118892a8f8b)))))) (q (q (q (q (q (w 0x12a4466c0251625 0x47419a833b0096 0xe7c4cfc4e309be 0x22440ba8d3b01f6) (w 0x12a401287189373 0x138c26f811d0096 0x34ec5ca80fb0e8e 0x9e413f88910c02)) (q (w 0x26e64dc8395001a 0x34ec07d899f0735 0x267e44889b902ea 0x13b4182806307dd) (w 0x276a276c41d03c6 0x33bc46889b98e0e 0x22cc41b84ed118a 0x267c43c84d7001a))) (q (q (w 0x1d5458e88bc89db 0x7642f6873b0be6 0x18345208c5f118a 0x20dc00688910c02) (w 0x23124ebc68f03a2 0x275c4688a4714fe 0x96402883d7094e 0x1d6c27184df03a2)) (q (w 0xd6427688650202 0x183c1148819043e 0x13b446e8d88843f 0x13b610f899f10f2) (w 0x87c2768ce510c9 0xea40778da2843f 0xc941b58879060a 0x78c6a988bd14e2)))) (q (q (q (w 0x1c43068a41118a 0x234435c800d106e 0x229c45983591766 0x32441f844ed843e) (w 0x1d7434f810f18b6 0xae446d8d1d0976 0xcd419d884f0fca 0x21e40ba839b064a)) (q (w 0x184446e88d114a6 0x229c4598837083a 0x219225dc4ed043e 0x2ecc46884bb11be) (w 0x87c45388b306b2 0xaac156860a89db 0x12bc54280ef05ea 0xe62305c60f0c22))) (q (q (w 0x206619c860f84fe 0x7ec5d987070711 0x8a411288dd11a2 0x12ec10f88a71166) (w 0x634667421f89da 0x13b6192898a8977 0x87c46dc177184d 0x14a44ec421f801a)) (q (w 0x267e2ad821e9317 0xe546b584290cdd 0x3444886010302 0x10a4218866a872b) (w 0xe7c13f8d3113af 0x1b7c1b4835f072a 0x155c00688910c02 0x1c621cac21f0aa2))))) (q (q (q (q (w 0x156c46849db87be 0x2cf60b587e495d3 0x27d2600c2791255 0x40460cc04b0092) (w 0x310607d811c9867 0xc9445e81ad12c9 0xae449c892705ca 0x1cea623c00d106e)) (q (w 0x13b41d44c4f842e 0x22443008359193e 0x13b635c800d00e2 0xbe431e805103b1) (w 0x13b46d881491232 0x2244300840f0e82 0x87c2a88557001a 0xb8c1ac8aee89db))) (q (q (w 0x3a459e4aef8752 0x1f9262fc6b5188e 0xc9409f8aef01d2 0x13b430d86d50da6) (w 0x1ad400680710d72 0x2cf2276c10102d2 0x234438383b3069a 0x21940ba887909da)) (q (w 0x22cc038816918be 0xc141ac839a89db 0x1d74077833b03c2 0x3a4071811d0fca) (w 0xae46238adb01a2 0x2c4a3aec6b5106e 0xd8c1cd8b0d0676 0x47409080251866)))) (q (q (q (w 0x22443ae88650202 0x2fba276c84f09da 0x21e44cf88d10e0e 0x22cc10f853d09da) (w 0x26e457444ed914e 0x229c459821f0ebb 0x19aa4cfc17510f2 0x26e630d86d30852)) (q (w 0x1b7c4dc8a19193d 0x180435c85570aa2 0x2414006821f1122 0x234438386fe95b7) (w 0x2194482835915b6 0x18340ba8879133e 0x229c459821f0a7a 0xe54483499f89da))) (q (q (w 0xcd41cd83591b6a 0x87c29e860d0c22 0xe564cf84ed114e 0x87c1ca875d10f1) (w 0x7fa1cac8a71166 0x1c1c43c833505e6 0x23440e880690dfe 0x2b6c17b812106b2)) (q (w 0x21941568101120a 0x229c276899f072a 0x14f441b80710c1a 0x182a038c8b3043e) (w 0x14f44f2886506ee 0xbce03888b3043e 0x1c1c1c489e500e1 0xbcc46881fb1766))))))) (q (q (q (q (q (q (w 0x1c44598229044a 0x8a662781d8844b 0x22f428e80d10ff5 0x3453886d705a2) (w 0xdc44dc892a85e7 0x224430086df06f2 0x15542ae86b9001a 0xa9c3694389843e)) (q (w 0x22f430a8a71199a 0x52431e88c51aa6 0x15742aa83890dc6 0x20dc30684f307ae) (w 0x1ae4006821f0a7a 0xa9e25788b309fa 0x1d3414180a1093d 0xdd436f871d0cde))) (q (q (w 0x1984300841d082e 0x182c239800d043e 0x1f9429b81930b36 0xcd4196833f10f2) (w 0xa9c43282ad05e6 0x1ae427e84af1432 0x22cc006821f0a7a 0xa9e112884f00e2)) (q (w 0xd6443c83350261 0x23440fd8bb30e0e 0x1c4112884f054e 0x153c10f40719166) (w 0x3132112c07103f7 0x2d0408e82ab01a2 0x5dc1c0886501f2 0x1c0438883a306b2)))) (q (q (q (w 0x184411288d10df2 0x87c29e86610c1a 0x3600680710ae6 0xa9e1b4835f0e91) (w 0x18441ac81fb1b69 0x1c410f853d0c1a 0x18343088b4e83f7 0xbcc665886485e7)) (q (w 0x12ec43c822511a2 0x1c4006884f03f6 0x24aa006c21f0a7a 0x39c50540718c42) (w 0x87e0e882f883f7 0x1a1a112c03b02a9 0x1a342ed42f38932 0xe56227892a8713))) (q (q (w 0x105e085890310b1 0x176a20ec5250901 0x19c2240c25904be 0x113433744ed8472) (w 0x5d4620460188ae 0x1c841f284e08c17 0x141c34c460d81ea 0x184622989128a0f)) (q (w 0x1b523aeca2f1075 0x1af436a47e58c42 0x20de33588ca8ff7 0x19c2427c3650dc5) (w 0x175c17c48658462 0x2246140867090f3 0x1dfa453c3f71a75 0x6342c148b38392))))) (q (q (q (q (w 0x1f9619c87e4917b 0x1fea2e9c5d30d31 0x7ac2f548c58656 0xdfc0d3822a91a3) (w 0x34180830306f6 0x18243038698933f 0x282e301897893cb 0x1b9256dc6c11659)) (q (w 0x2b1a574c6c10616 0x2502577c5f10c92 0x2cb600683810ff2 0xcb42844b3d860e) (w 0xd741b387468a13 0x2ece34886d2969f 0xbfa01cc039197d 0x363a5f7c1a9034e))) (q (q (w 0x1bf2620c5ab0c92 0x17c42e24c478702 0x4160828b0a989b 0x238a585c5ab1899) (w 0x3411548e3801a 0x1ee600687b88457 0x26fa4c9c00d1325 0x344af49bf801a)) (q (w 0x26f600689bc92bf 0x261a52ac00d14a9 0x345344987801a 0x29f60068a7c94d3) (w 0x250249dc00d1275 0x3455c4941801a 0x28ee0068a3a9573 0x2b8a449c00d1125)))) (q (q (q (w 0x3400a4ae3801a 0x2a060068a80802b 0xa6251ec00d1479 0x3400d4299801a) (w 0x7e006801e8037 0x2b0a442c00d1109 0x345e44ac3801a 0x2f7e0068bde9793)) (q (w 0x2faa3f5c00d0fd5 0x344f34beb801a 0x1fbe00687ee93cf 0x25ea5e5c00d1795) (w 0x34632497b801a 0x248e0068922989b 0x35ea403c00d100d 0x344d44c5f801a))) (q (q (w 0x3600689769353 0x29f24bbc6bd16b1 0x9dc1d44a7d8e12 0x319600a87d896b3) (w 0x1e8a634c3610e91 0x296436d4c879506 0x1c743ac4a5995ee 0x32861b6892a8eb3)) (q (w 0x328a65ac2530e91 0x1c1445a4cbf8572 0x65469e4cc78e0e 0x33f62fa8c84999f) (w 0x296269ec2cd0db5 0xab46854a598c2a 0x358e1a588e29a17 0xeb26b3c3b10766)))))) (q (q (q (q (q (w 0xa1c14989bd11c6 0x34f457b4d679ace 0x35ce35e87589a7b 0x1d226bdc34d0fd1) (w 0x6c6324d8984f6 0xa4c4714d8f803e 0x171a6cac3ad0766 0x17dc6cdc1bb0c4e)) (q (w 0x1b603684009b3b 0x24aa6d1c6270b91 0x11c2004dad9a0a 0x640d38c869b6b) (w 0x321e00e81a90026 0x36de00a801f0efd 0x36f647189230761 0xecc1d6837b1245))) (q (q (w 0x370e0278cba9b83 0xb3a6e2c3350db5 0x19244c34dc78d22 0x32962f98ca49b93) (w 0x372e19383310e91 0x1b5a6e6c33b0f9d 0xf7c2704dcf9b8e 0x6a40d282e49ba3)) (q (w 0x37562d385b89ba7 0x37426ebc6330dfd 0x5ac08e4dd1821a 0x9be13787009bb3) (w 0x16ea6edc32b0735 0x6fc6524ddd8c2a 0x3443054ddf8d66 0x378e063814e9bc3)))) (q (q (q (w 0x36f26f2c8e30761 0x1c1c6ca8347069e 0x36560358120868f 0x36f61eb8cc314b9) (w 0x379e14582970455 0xd1a6f4c0fb19d9 0xd1a6f5c38117de 0x3ec6ec43478326)) (q (w 0x1acc0df89a69bdb 0x37c62d38cba9bdf 0x1fa26f9ccc31191 0x1cec6f84df59bda) (w 0x37de23386f89be3 0x1a1a006c9410019 0x6c0104df98ca2 0x142a6fdc015003e))) (q (q (w 0x9dc0ff4dfd8d76 0x38061608c909bff 0x17d432482970d05 0x36de00d8db68d07) (w 0x32421bdc37b0455 0x38043c64e038572 0x3244355886c9c03 0x381e12c81d89c0b)) (q (w 0x1f625a8cb51020a 0xdfc1bd4e098182 0x81c2fb81ce86f7 0x18f43714e0b83fe) (w 0x7942f982049c1b 0x330c4e48d529c1f 0x384e11b82ce9c23 0xa9c37186650731))))) (q (q (q (q (w 0x1ae419a86d51432 0x1b8c6bc83989c2b 0x385e246859e9af3 0xe624bdc70912f5) (w 0x18f43364e1996be 0x38162fa8e048c7b 0xff270dc73d0ee5 0x176c46144298852)) (q (w 0x181c30281d103c6 0x29a41438a549c3b 0x30e42f54dc19b82 0x387e4e485e89873) (w 0x2502710c9f3116d 0x388e17f81ff047a 0x2a9a494c9291449 0x289615c89c7133e))) (q (q (w 0x389612f82390eb1 0xbfa713cc251379 0x2ffc3fc4e299a32 0x38ae1bd893e97ff) (w 0x17a2713c2b91c4d 0x18d45354e2d8c9a 0x38be0c783a894d7 0x2852707ca8f1c1d)) (q (w 0x2d7c31e49bb9376 0xaec0db822a8c7b 0x3612718c2e305be 0x18cc5944d858c36) (w 0x38d612e86e29c67 0x351271bcc931a89 0x64c6e04e398092 0x38f603a87b09c77)))) (q (q (q (w 0x38fe0b481910242 0x47a70cc3691c31 0x194c1f74e4180de 0x341e68387009c87) (w 0x2b260dd8ac90405 0x2e12722ca570781 0x74417b4b8586b6 0x215e2f988569c8f)) (q (w 0x188a724c19f02a9 0xe94687467d8cfa 0x1c645a743a59246 0x393624985a29c97) (w 0x2b82727c32514e1 0xf8c6ad4e5181f6 0x7546a44e5387ca 0xa54144822a9cab))) (q (q (w 0x396613c86709caf 0xb521adc35b18d1 0x12142004c69804e 0x119422e859e9cb7) (w 0x397e02f83ee9cbb 0xc12730c0c10605 0x2ad44e84e6384da 0x9040e54ab58556)) (q (w 0x251449182069ccb 0x399e32a85e8928b 0x399a70fce1f0bd5 0x2c9a4d4c22b1352) (w 0x1732733c6490c96 0x9e46e54e698482 0x39b632a89209cd7 0x2cd2217c637085d)))))))) (q (q (q (q (q (q (q (w 0x64c6f54b358ad6 0x34a62538d289bd7 0x12e24bdc19312f5 0x2fc471844b98e0a) (w 0x36163018d849c63 0x394a30bc6030c2d 0x18142174e538772 0x160028b50885f)) (q (w 0x48a4cbcb83132d 0x39be0c48b5180ea 0x191a738c6a7060d 0x7c632464781be) (w 0x22162b48563110a 0x319613f82790e95 0x39ce6f389831351 0x18cc18383590dcd))) (q (q (w 0x3bc2f585ed0d56 0x151c4b384df07ae 0x208432485e89ceb 0x26a273bc1a70356) (w 0xbfc73cc6ab057e 0x384273dc1e31282 0x2e244cb4e7d84e2 0x39fe28e8980932f)) (q (w 0x3a060d481a70605 0xe72741c1e70455 0xa9c735c39b1cd6 0x20c07381549d0b) (w 0x8dc11786709d0f 0x98e131822a9d13 0x34ba745c0730ea1 0x25741cd4d2f83c6)))) (q (q (q (w 0xa9a746c1811a36 0x147402e4e8f84fe 0xccc5028e8c9d23 0x16ac0e089f6940b) (w 0x17b447a89dc9d1b 0x239437083590c66 0x27762a38e750d1e 0x21b61e283c110d9)) (q (w 0x1d2273ace7d1aa5 0xe7a194c329066e 0x142a19bc39b1d1e 0x142e2a884a70d7e) (w 0x6c440583cb1269 0x129c58e87728d7f 0xf52405c4df15a2 0xa42dc49358866))) (q (q (w 0xcdc1058dca963b 0xafc18343379d0a 0xabc1684e7d9282 0x17bc35582fe9d0b) (w 0x23941eb863306b2 0x3a3e26f84e3122a 0x23943198a7309b9 0x364c6d84a738dce)) (q (w 0x87c0808d2d0c66 0x12a46a2421f8202 0x12a44f282169a5b 0xc2c0ec8d450e76) (w 0x9640138c33046a 0x241417b89b5111a 0xbac00182ad124a 0x3843ec49e58202))))) (q (q (q (q (w 0x137c1ba8d2c9b27 0xbac0018ce50eb6 0x8bc1cf4d2d8202 0x138a749c33105aa) (w 0x43417b8e9580a2 0x3a6651788729d2f 0xefa74dca2f10a9 0xf3c211801b003e)) (q (w 0xf0c2694e9d87a6 0x6c00a8bdf003e 0x4646594e9f8846 0xeec26e4cb19962) (w 0x114c5d54ea18772 0x2eae271891515a2 0x100a751c06f0241 0x1d7c1e64ea58236))) (q (q (w 0x3aa621383fe9d4f 0x3a8a755ca2f107d 0x5dc4234ea381fe 0x137c12f88e49d5b) (w 0x34b2472cbab122a 0x2456080875b1d2a 0x259e1dc83bb12cd 0x7a5d5c18919d5)) (q (w 0xab47234d2d8256 0x3a5608a83069c8f 0x137a036c48700d9 0x3ac62a88eaf894e) (w 0x42638c810915a1 0x2df26c1c4a91b05 0x2df64788581161e 0x1ee25dbc74b176d)))) (q (q (q (w 0xdcc1144eb386f6 0x3ade6f487d29d6b 0x3ae63fa8a351679 0xb8275dc6ad05fd) (w 0x129c2074ebd836e 0x86410e838c9d7f 0x3b0625886ae871b 0x3b0e0d481ab0846)) (q (w 0x2702762c0930155 0x2e8426949c18432 0x158c6554ba18b9a 0x3b260b489e29d8f) (w 0x33aa765c383196d 0x1d469d417f82fe 0x3b3e6a282f69d9b 0x28e2768c10113e9))) (q (q (w 0x19647654c7198e2 0x28e41ac8dd68cb3 0x3b26ebc1011b62 0x108c1e14ecb8182) (w 0x216434b8ae09da7 0x375c29e84e290b3 0xf1c2444dd78202 0x149e29385829dab)) (q (w 0x169c61f4ed788f6 0x3b6e3098b729db3 0x23da76ec277015d 0x2fc43f84edf8306) (w 0xe6c13f835a97e3 0x3bc1804ee1873e 0x11fc2934ee38556 0x2b44081810888ff)))))) (q (q (q (q (q (w 0x2d5460981548207 0x18dc1f1890c8213 0x2b465c188ce8a4f 0x304e370825f0c85) (w 0x27a2772c7130ebd 0xa7c0ff49e983a2 0x15fc2908b029dcf 0xde437345218b02)) (q (w 0x202e1ec880a9607 0x21ea6f9cdf310d1 0x26844614ee9984e 0x181441b4eeb8c0a) (w 0x97459c48378c06 0x3bac4d08abf0eaa 0xca61948ee09673 0x10041fe80290799))) (q (q (w 0x3bb635185ee9dd7 0x1c82777c3dd1bad 0x3bce06d8ef181aa 0x3bd62c083f909c5) (w 0x136634984d90bb1 0x2c7277bc4a91625 0x16ea58ec9fb0362 0x281277cc0270052)) (q (w 0x223c38e4a0581b2 0x3fc0da87310e26 0xb5412982af0562 0xe6c168811d1d26) (w 0x3bee19980d9073e 0x36477d8c690245 0x39a45d04c698666 0x39a607a87649743)))) (q (q (q (w 0x375a77dc469015d 0x2c445704efd94ba 0x28d651a83069623 0x138a5e6c0731799) (w 0x298277fc0ff07ca 0x200c1944a618952 0x29e2780c1811a36 0x225a53cc3dd102a)) (q (w 0x6046344b219642 0x3fc1f28a3898d3 0x28e417885de9e07 0x28e436f84e29e0b) (w 0x29e2783c1011b62 0x14f446b4f098d26 0x216608088589e17 0x1bc03983bb1e11))) (q (q (w 0x3c2607d8d3b15c2 0x1cfc38b880313d5 0x5ac0904f0d8e76 0x17a2788c0fb1e1f) (w 0x27f669985e713fa 0x1c7a405c80b09c5 0x23ca4f5c80313d6 0x27ac3a448f383c6)) (q (w 0x2a1e0e48a869a67 0x1b06360836f0dc9 0x19c4335827f0c8d 0x119c32d46178c2e) (w 0x179c4c1822a9e27 0x1a8c36186c51776 0x1c143248bcb0df6 0xc945a34f158702))))) (q (q (q (q (w 0x1f0c3838195075e 0xe0424184871162 0x232c583883704ee 0x167a583c863119e) (w 0x26f41d54f178322 0x2c1c3828bcb0946 0x233c46188170702 0x180c39c4f1990c6)) (q (w 0x388c16f4f1b8c12 0x20d415c81e3037a 0x388e09080d100d2 0x3c764618e031069) (w 0x20de4658483106d 0x1f8a78fc1770239 0x2aa407280d11bb2 0x3bc08781110efa))) (q (q (w 0x17d478a40e58572 0x218c4678817160e 0x1ce443b4b079186 0x18243018835160e) (w 0x5d4711811c960f 0x3bc08781110efa 0x213478c8f1d10ee 0x22944318817160e)) (q (w 0x1762583c8c3119e 0xf5c711c6070c0a 0x13f4257856709e6 0xf8406a89289e33) (w 0x17642ed811d0242 0x14a43f187f3109a 0x84c43b8b570a3a 0x3bc44786070c0a)))) (q (q (q (w 0x3c64458817709ca 0x43c088877d0046 0x70c6ff44e590c6 0xd644a08835073a) (w 0x3c6c42682b905fe 0x181440b85db03a2 0x43c088877d0c0e 0x5dc077812100d2)) (q (w 0x139478c88b110c6 0x70e45288cf160e 0x1f8a272c0eb1551 0x2ae443b81f717c2) (w 0x7de30488171582 0x21dc1c08a630609 0x181430486030e72 0x7de0fb884d0c0e))) (q (q (w 0x3c6c43b4607919e 0x20d470e8c57111f 0x2bec181492990c6 0x22ec494884d0572) (w 0x218c30281c30c0e 0x233c5838f191162 0xf5c61541c3914a 0x181441a890d1c3a)) (q (w 0x181c0fb88ba8c0f 0x14745ab41f7919e 0x181e67687e303f6 0x3bc30380e51099) (w 0x39608781110efa 0x2ec4303c3f71219 0x5dc07288bb0242 0x22c40e181f701de))))))) (q (q (q (q (q (q (w 0x229443186051e32 0x13ca072cb07119e 0x2b1a0e1c4af09fa 0x1a7c27941f78c96) (w 0x64c11284cc9253 0x213419f87e301ce 0xdac43b83250b52 0x147408884ef0efa)) (q (w 0x282c371835918e6 0x181430486030daa 0x472112c1c31aca 0x892277c15b02be) (w 0x218c45280e509fa 0x16a60fa83aa844b 0x394112853d1705 0x1b742a78ad0844b))) (q (q (w 0x39611288b101ca 0x2112112c0db0e31 0x11344884a0b94ca 0x14a44a74911988a) (w 0x2ae666d83f094c7 0x2b1e0908bf70801 0x103c07880f70e41 0x2c1e09089fb15f7)) (q (w 0x2e0e0d481ab0d5d 0x2f860ba81730f69 0x311a615c065060d 0x1a408f4c738ac6) (w 0x35960d381a503fe 0x16ac2f781a71d05 0x38761bc8e0c9bff 0x3a0e22e801b07e1)))) (q (q (q (w 0x44a664c5651991 0x19dc24d4f19801e 0x19de38086fd08c2 0x3c6e32983e90bcd) (w 0x3c76088810f077d 0x3c8630e86150b9d 0x3c8e09080250239 0x3c960ea83e51da1)) (q (w 0x3c9e19c832b1a61 0x3ca66378b6d0e8d 0x2ba774cee910e1 0x1946204f2b832a) (w 0x14d42654f2d95de 0x10ea798ce9d1e5f 0x27da799c6a10d5a 0x137a54bc1c9152e))) (q (q (w 0x1d1c282819d05de 0x1b0431d825f1b0a 0x1ae448988dd1482 0x136c17a42ef8c3a) (w 0x6743a482b312ee 0x1dcc3b78e0d0292 0xbbc2ab8503193e 0x67630e84310d72)) (q (w 0x1772177c51f081d 0x95409080490096 0x136e27e84ce84ab 0x18ee35a80e9122d) (w 0x48415980491a91 0x301417a82f91e46 0xf0c27946c1961a 0x68c01049178782))))) (q (q (q (q (w 0x48a4bbc51d0a52 0xf2c1fd81211722 0x30162d382550b72 0x17d4576870f0d15) (w 0x1b6c6b986d295db 0x1af435d8d84993f 0x38360dc81fe9ae7 0xeb279ac42f0cd5)) (q (w 0x91279bc19314aa 0x15ac6c74245806e 0x1aec2174f398ada 0x69c00c8c389e77) (w 0x17cc3bf4c398356 0x129c28184dc9e7b 0x10a621684289e7f 0x3d0630a86691dd5))) (q (q (w 0x70a7a1c4311ad5 0x1b0c7614f458ace 0x133428e86da9d87 0x6ac0d289ca9e8f) (w 0xf1c2d98f469397 0x31141ed83fc8b67 0x3d26228892a9e8f 0x3486234846f1a41)) (q (w 0x13ea7a5c3f10385 0x11741f84f4d87e2 0x5242108a389e9f 0xc9437644218c6a) (w 0xc9419a8bf09ea3 0x6ac0d28a229ea7 0x11245ca892a9447 0x9e421885f30cb6)))) (q (q (q (w 0x355c33587ed04fe 0x8845788c270a06 0x63431988170ffe 0x1b027aac81d0906) (w 0x288c3174f5781f2 0x1c4437f4a238b8e 0x14f431986df1042 0x2f8c1534f5986b2)) (q (w 0x272a7adc8170ffe 0x185437f880d1eaa 0x10c47ad88210e22 0x355c335827f0c26) (w 0x15cc33083591eb2 0x634613853d0906 0x24aa7aac38f15e2 0x14943688b37966e))) (q (q (w 0xe6c40b87ff1bb6 0x9e413f8503031a 0x120c6138af119c2 0x2fe41724f59831a) (w 0x3d6e0d280190352 0x17327aacf551eb1 0x36fc4104b299652 0x3d545f7821b165a)) (q (w 0x3d661ec84e29b7f 0x4c00e8dbf0f45 0x34ac2f74dbf8032 0x69410d8a229ebb) (w 0x1732511cf3d0356 0xa0a7afc3d712b2 0x236a7b0c2170e9e 0x1d4c1414f638a92)))))) (q (q (q (q (q (w 0x1494563840f00ea 0x14f440b87ff0aee 0x3d8c3ce84af1356 0x3d5400c8013003a) (w 0x236c22b87f70b6a 0x120c338866b04ae 0x4c00e87810c2a 0x2fe41734f558032)) (q (w 0x149449587c50fe2 0x1b5436983250a52 0x1ffc0d280190352 0x44c27d4f63902e) (w 0xf1c1fe83d71ecb 0x6ac0d286130b9a 0x1e7425786b10a7a 0x3d9e00c801d0026))) (q (q (w 0x3d9c36a88651ec5 0x1adc46d82eb0906 0x4c3ce84af1706 0x3d543588019003a) (w 0x3a7459448659b7e 0x6ac0d2844908ae 0x150c4324b298d62 0x12bc5c186c31652)) (q (w 0x6400e80130f3a 0x120c46d8f550d62 0x19c412b866a90cb 0xbac24188651ece) (w 0x21967aa88db1b7e 0x194c3098e9d0b99 0x10547614b298cd6 0x18cc5944ec38836)))) (q (q (q (w 0x2ca635881ab034a 0x219646d854910c9 0xdbc1ba8d850cd5 0x743d286351232) (w 0x20843ff80190026 0x18bc7af85ee86df 0x1b2420d84150cba 0x1e74257836f1706)) (q (w 0x20842a085470a96 0x19847aa86b110ca 0x64009801d0436 0x8840d581a7034a) (w 0x236c6df8483044e 0x219628f8c0286df 0x2032601c5671509 0x4c1928a711446))) (q (q (w 0x1adc3308019003a 0x288e25786b51706 0x36fe2b0852f0b39 0x3d2e20d85611e95) (w 0x1b242b38a8318fd 0x89c0d381a91e96 0x12bc1b7880909fa 0x288c5c18019003a)) (q (w 0x89c1aa86b5095e 0x37b401043558436 0x6940d482e501a2 0x4c35a8355100a) (w 0x1ad45f8801d0032 0x25743d14355858e 0x5d40a3811d0736 0xa040c4839e92bb))))) (q (q (q (q (w 0x69c0d28ee69447 0x18ee29b863a97e3 0x3d6a773c1470f45 0xd561aa86b50272) (w 0x7400c83351dcd 0xd640984ee78026 0x3b9c0d48e951eab 0xd543ec8789066a)) (q (w 0x135c00e81a70026 0x15446a74e958032 0x354296871f094e 0x15463bb80db01b2) (w 0x8843308e110efd 0x6400e80130f46 0x1e941ee84209a9f 0x20340ce87a31a9e))) (q (q (w 0x69c53886d70daa 0x208435c88170ffe 0x67600c801d0026 0x20840d381a91c51) (w 0x34c436f89b89a9f 0x27941ba80db122a 0x1ffc6a787a3120a 0xcf441086b9102e)) (q (w 0xd543ec819d065a 0x2456009801d0032 0x26e469882591549 0x353e31a814919de) (w 0x67419e832d122a 0x205c3ff88210d72 0x7400983550fb2 0x375c643419d8032)))) (q (q (q (w 0x3a540ce870707ba 0xfba48ac36f1012 0x3b0c5944c879cba 0x19ac30a880d0d62) (w 0x14dc64385ef0c66 0x245440884d70e0e 0xdbc4048e950326 0x69c0d5819d0032)) (q (w 0x35ac7a88150901b 0x3ec694808909be 0x14f42b18cdd0846 0x11dc2438dab0f5a) (w 0x194c406847308fa 0x24544088c870bde 0x69c09c81930a6e 0x205c3ff82270356))) (q (q (w 0x6400e801309ae 0x202474a819d0e0e 0x14bc211419d86de 0x37a401041ab8a6a) (w 0xd543ec819d0fff 0x67600c801d0026 0x4c0d4801d12b9 0x2d4a406c1a70032)) (q (w 0x3643e685370322 0x288c40687ad01a2 0x12bc1b7880909fa 0xcd4113821b06a6) (w 0x1f640ce879d0f12 0x4c00c835386aa 0xe0437f480d803a 0x159c1f88c7f08ce))))))))) (q (q (q (q (q (q (q (q (w 0x33b401048118e0e 0xfa40d5859d0326 0x13f41aa87d91022 0x2a1407781c3095e) (w 0x4c0ce879d0ace 0x20343838019003a 0x2082406c36f1012 0xd543ec880d19b2)) (q (w 0x205e00c801d0026 0xf1c0c98caf07f9 0x133c26583d701da 0x1b242b0852f0386) (w 0x13f425786b11706 0x89e1138013003a 0x245608e80ef12a1 0x20241aa880d044d))) (q (q (w 0x640ce879d06de 0x3592113c013003a 0x25443d680ef053e 0x34448a87ed02e6) (w 0x64c27e84af16a6 0xc9419f851d0f9a 0x89c3c08a71142a 0xdbc40488170d72)) (q (w 0x6743ce83550fb2 0x74009880d1042 0x7400983530032 0xf047a2419d8032) (w 0x3bc57e4227833a 0x2e1c068811d184e 0x6741e183c1077e 0xf040cd84fa86a7)))) (q (q (q (w 0x35640ba819d0786 0x107c2098419044e 0x12ec6ac4355833a 0x107c2098419044e) (w 0x25dc578436f833a 0x35641df836f0fb2 0x107c2098419044e 0x14741a9436f833a)) (q (w 0x14f42bf435395e2 0x14744f184cc8f9b 0x3bc0ce83bf0afe 0xf0427984f70a7a) (w 0x89c6ac81750786 0x67420f84130832 0x1bf434d8352901b 0x2034388835509d2))) (q (q (w 0xe3c1138d5902ea 0x67420f84130832 0xd4e1b783590cc2 0xd941ce827f1ead) (w 0x1e340ba83b50efa 0x18cc6c0435586a6 0xf1449b86e70f4a 0xdbe3bf819d0782)) (q (w 0x245c2a784fd1ab1 0x104c20c841f0a7a 0x1b9e1a9878d033a 0x1e34373836b06dd) (w 0xd4e1aa87a306a6 0x13421aac3770f45 0x3441b7c4fd0d62 0x179c136865c8dcf))))) (q (q (q (q (w 0x78c3bf426d8bd6 0x244a40bc355101b 0x3bc034812102b6 0xd643bf893f03fe) (w 0xb1c0e782670c66 0x197410c826d1e7a 0xf141e088170bde 0x19840ce84190dba)) (q (w 0x23cc1aa481786aa 0x17fc1ac88170fb2 0xf14330826d1e7a 0x1b740ce84190782) (w 0xbfc2d489a684db 0x244a1aac2b91c4e 0x1e9431a85a98a9e 0x14f40e1481784da))) (q (q (w 0xf0440b8d591226 0x674209841f0832 0x9b613687a50c6a 0x132a400c80113a9) (w 0x1ad4265481789fa 0x13ec4068112922b 0x52431987a50bde 0x1ae446e853d0dc6)) (q (w 0x6741e183c1078a 0x153c46d426d84da 0x25466238112926f 0x35644aec53d11b5) (w 0x107c136878d0ace 0x27560ce84130832 0xefc3588e7f09a5 0x474068819d0786)))) (q (q (q (w 0xf044ea84fb01de 0x2ca60bb819d0786 0x5ac6fd8deb0efd 0x3bc08986e7023a) (w 0x2c8c1df8b291ab2 0x104c20f841906a6 0xf0c1e089d509f6 0x1b9e136878d033a)) (q (w 0x2ca613682270f19 0x34428e869b1d3d 0xe0408e85830e02 0x18cc077811302ee) (w 0x2ca46ac84830cd6 0xf0c1e084fb0c2a 0x2c8c136878d13aa 0x104c20f841906a6))) (q (q (w 0x9b63738781033a 0x371a373c5370995 0x275650c833d035e 0x14742948bf909a5) (w 0xae43574b298d6a 0x13fc74884ca98ff 0x2ef41e183bf1ab2 0x107c209841904da)) (q (w 0x3645014caf833a 0x14dc0108cdd867e 0x3bbc4f24d658a3a 0x1dfc3838e3b0f46) (w 0x29c440087389b03 0xb4416a8691035a 0x6b44004deb866a 0x200616a8a710daa)))))) (q (q (q (q (q (w 0xe9432e837f0751 0x1e8c71d81e30bde 0xf1433087a513ca 0x2ef46c0877f0782) (w 0x107c209841904da 0xcb46a78193033a 0x1ae450c8801064a 0x37ac5918d810f1a)) (q (w 0x359426980d101da 0xed43be83c5058e 0x9b45de83c3077e 0x67420f84130832) (w 0xc143d14801995e 0x3c1c07781d106b2 0x136457085df0292 0x1ae41ee86351482))) (q (q (w 0x104c20c826d177a 0x24aa26cc19d083e 0x148c19783410c7a 0x134c5fc8d4f8a56) (w 0x285430a8a710a3a 0x13643d28ddf0f02 0xed43be86b908b6 0x9b45de83c3077e)) (q (w 0x67420f84130832 0x23dc65f87a289b3 0x2fe419d813f1646 0x29c428e84d301a2) (w 0x9b45de83c3142a 0x1e3420f84130832 0xefc6ef878109b2 0x386c0ec4cbf833a)))) (q (q (q (w 0xbdc12c8d6587b2 0x40447f8dd11212 0x1aec63f8c2d0f46 0x1a4435b868d0d1e) (w 0x1e946ef8781197e 0xefc1da877d078a 0x10641368bbd0786 0x1dfc0ce841f0826)) (q (w 0x375c3838b22997f 0x2b026c0c3dd10b2 0x3c243c44ddf822a 0x32fc6c087a31bbe) (w 0x20043ec84d90f1a 0x10641368bbd0efe 0x32bc0ce841f0826 0x11dc75f8d0a89b3))) (q (q (w 0x18cc33581d908fa 0x1df41e287a50bde 0x1ad43ec83c1076a 0x2ef435887810c2a) (w 0x107c209841904da 0x310a0ecc1d1033a 0x7641ee8815179a 0x9643a3874b0e7a)) (q (w 0x404156890505ee 0x1f144ea83b50efa 0x1f6435887810c2a 0x9b45de84d90d6a) (w 0x67420f84130832 0x10bc2da8efe83b3 0x169c5e683c914f2 0x1f141ee8b7b1342))))) (q (q (q (q (w 0x78c2ff48018c2a 0x1372657c5ef0bce 0x2c8a65fc4a70b6a 0x93c13c865d1946) (w 0x1ce41414d0b8cc2 0x85c495874f0d76 0x20342f585ff1a16 0x19b4243847d08ee)) (q (w 0x1e9465786330cd6 0x1f140ec87a31002 0x1f643c0861513aa 0x136435086b50d62) (w 0xed43be83c50cc2 0x10641368bbd0782 0x7660ce841f0826 0x2dac12b8397193d))) (q (q (w 0xe5e366866b0ce2 0x179a26cc56119b5 0x1a8c36186c51ce6 0x1c0c65586490bea) (w 0x200634784e08bff 0xfa43578519003d 0x1dc4091480d8b56 0xae455447718242)) (q (w 0x1c8c25983209553 0x2dae3618ec08643 0x1b52624c6b51891 0x327e3a58d850682) (w 0x32b638484991959 0x2a0a685c5ab0bd5 0x2b0615c8ac100c2 0x25e46b88d4f14e1)))) (q (q (q (w 0x1c5a6a7c6150d72 0x169c12a8d8181aa 0x4144828b129bbf 0x24aa6f5c2eb0006) (w 0x27ac1944dfb9842 0x1bc53c432981e6 0x35ec43e4e1180e6 0x160a6bdc18d0306)) (q (w 0x7da70dc47b0a4a 0x207c26841f787d2 0x2c423180a6903f 0x171272ec18f08c7) (w 0xa3452a4e738c4a 0x39fe1568cde851b 0xdcc6a24e9190d2 0x267c15f822a9d2b))) (q (q (w 0x3afe06c89249d3f 0x3b0646989651181 0x158474e8f2f164d 0x3b9e35884af0aca) (w 0x78c115831d060d 0x43c5dd82c11422 0x3cbe0df883a9dff 0x347441d4f3d90a6)) (q (w 0x3440d6892510d2 0xaac01e878d10a6 0x6b4068885305a6 0x20ec0dd899e9e8b) (w 0x3843f4833310fa 0xb541558f450182 0x214c492886905a6 0xcce06881ad1e5e))))))) (q (q (q (q (q (q (w 0x168429785351d05 0x119474e4f2f8b3a 0x12bc4ba84f70a1a 0x179c23584f292eb) (w 0x3d4661388d29e8b 0x6fc38c80d510a5 0x11ec2a1883b0ee6 0x3c8c2c1857f00de)) (q (w 0x226c467811d0242 0x5dc07784cf0a3a 0x3d5e3588333095e 0x14dc3f48ebf1e79) (w 0x3d7e35884cf035a 0x5dc28e8bd91ead 0x3c744348f5f116e 0x134402084cf1042))) (q (q (w 0x2f663588333095e 0x1c3a7abc2a31075 0x19843428681175a 0x119c23584f88d03) (w 0x1f242488680975b 0xff45d2857a9ebf 0x24c68980aa974b 0x86414882731ada)) (q (w 0x201c32f85330a1a 0x120c4698681175a 0x2e5c3e48ba508e6 0x170c1e3843b0ae6) (w 0x2f644ba881f0a3a 0x12bc26884cf0082 0x197e41086b10666 0x197c45b8ee71509)))) (q (q (q (w 0x1a4762465f97b2 0xffc10c829104e6 0xa4627d83d71296 0x1bc03980b30e31) (w 0xfb43b983ff0f1a 0x399c27d850107ae 0x11cc46986810522 0x160c4c08c171dae)) (q (w 0x233c3f481830a52 0x22dc5cb87c91136 0x14040598d5a8523 0x1bc039847508f6) (w 0xffc1fe88070f1a 0x13ec1eb83e907da 0x1041e3889b119e 0x1c3c1398c94974b))) (q (q (w 0xa8c340868b1296 0x11cc241883b11a6 0xf5c1ff83fd00d2 0x13ec45b8b970f92) (w 0x170c02083c70522 0x13f445b83cf174a 0x214a148c4af0cbe 0x1abc15582d7059e)) (q (w 0x252e2358f5e85af 0x1a2c0a7818f0e1d 0x160429484730fd2 0x201c28a81770afe) (w 0x1f2445b8f571296 0x5dc7a845158a7a 0xf1c5cb85c30a2a 0x214a28ac8b70a7a))))) (q (q (q (q (w 0x2be408d8d7b05aa 0x1c3e19288d31ea2 0x252c403851305ad 0x14f428a83250e1e) (w 0x12bc0d68b970522 0x13f445b83330d62 0x170c1e785bd078e 0x3cf2148c65f097e)) (q (w 0x1bc59742d7867e 0x16f63b985158e32 0x233c0bb858308f6 0x35406d84491136) (w 0x20ec0df885305a6 0xb5c3f48533164e 0x1b4c5d986db0d76 0x2e1c28e81ad0c26))) (q (q (w 0x22dc14883330d62 0x48216bc65f09fa 0x8922e1c06f009a 0x170c65d892501aa) (w 0x19143d0879b0e82 0xf5c2ee85d904ba 0x15fc29e8b7509f6 0x226c0df885302ee)) (q (w 0x198428e84af035a 0x2c2c2d288c91076 0x1ac45c382d70b8a 0x13f445b82910666) (w 0x2fd42ec42258cbe 0x1a042bf86330a7a 0x16944648583090a 0x1fa42e28b0b0306)))) (q (q (q (w 0x89429d8441086a 0x1ac45c3851d095e 0x13f445b82910666 0x26b446942258cbe) (w 0xa445c3851d044a 0x13f445b83330d62 0x5dc45b42258cbe 0x234a148c65f09fa)) (q (w 0x22dc41d85f71302 0x2e1c28e865f09fa 0xccc35882250b82 0x43c59f42258522) (w 0xdcc19e8c428523 0x332c15689630616 0x1cc06a829110d2 0x7044298121023a))) (q (q (w 0x233c0bb883b037e 0x13f445b81ad1136 0xb5e11280ef0cbe 0x37cc4298e470bd5) (w 0x13ac07781bf0be6 0x23242d5865f044a 0x52112c83b05ae 0x292a16bc53b0a66)) (q (w 0x158427a433387d2 0x78c18345c1895e 0x64c43e838b1d22 0xfc4067813302aa) (w 0x375446440cf8f1a 0x90c06783ed0717 0x119410c821d0482 0x13dc27a8853039e)))))) (q (q (q (q (q (w 0x6b435086b50992 0x12bc02083c71182 0x1042578bd50b82 0x10542b884f4819f) (w 0x33c1ea84658822 0x1fa2067c041095e 0x3afc10e82411a1a 0x105421f8853039e)) (q (w 0x2f541ea86b50992 0x3c744348041035a 0x1042578821019e 0x2ac139865c819f) (w 0x17bc2f5829f0bea 0x30bc46481d110fa 0x1a542d285a713be 0x1a403a85b90f92))) (q (q (w 0x13ac43481770242 0xf1c41080ef1e3a 0x3514059878c8993 0x3c8c2e1825907da) (w 0x3e44ef8b4109f6 0x22dc44d857102ee 0x16e434a85a71192 0x1041e384af035a)) (q (w 0x1a061f68e008cbf 0x21a41c5857109f6 0x10fc21984c90cbe 0xf5445b8411082a) (w 0x12bc0d680cf09fa 0x33e02083c71182 0x1fa475f8c9110d1 0x2c7c07080c310a6)))) (q (q (q (w 0x208427b83ed0f1a 0x131402084af035a 0x23040d6838b019e 0x1316112883b078e) (w 0x24921c5c38b1181 0x278c06744c9835a 0x214c07487e902d6 0x3bc78e88690992)) (q (w 0x10406780d1098a 0x33e41d82251042 0x234c266851d05b9 0x13265ee88d2898b) (w 0x132c28e82dd11a5 0x28c216ec4af035a 0x214c30a84c501a2 0x6b446982dd0d6a))) (q (q (w 0x38468e878c85bb 0xcfc43482ab0fd2 0x34416a892505a6 0x74c24089ce898b) (w 0x13dc02a82068ae3 0x197e2fa83ed03ca 0x15c43a38aff1bb1 0x226c46785b90796)) (q (w 0xa8432f88c90b4e 0x3cc1b08e8a8ae3 0x347c7378123073e 0x21f40c0833b1a36) (w 0x2d7431088690ae2 0x1fa457b80451a3a 0xb64074851d0f1a 0x1314429891501c6))))) (q (q (q (q (w 0x12bc0d680d1007a 0x20ec06782dd0cc2 0x7ba16cc2251182 0x169c2ee890d04ba) (w 0x233c1eb83e91192 0x330449441ef8892 0x14cc45b8b2703de 0xcb43f485370a76)) (q (w 0x214c3108dcf067e 0x134428e86b515ee 0x12bc0d682d9099a 0x230406782dd0cc2) (w 0x14d472641ef844a 0xb763408e0485b3 0x2bf2262ccdf10f9 0xb743c68f5107da))) (q (q (w 0x8ac32b8b2685bb 0x2e1c29d85330bde 0x23e43f486ab057e 0x214c1bd8ced05fe) (w 0xa440de803d0372 0x78c41080ef09d6 0x6e40bb82dc89d7 0x13ac6488eb30582)) (q (w 0x13f445b84af1042 0x32ec1fa858285bb 0x377c5c3873b0a3a 0xae442982d301a2) (w 0xbac44d82ab0d42 0x13ae2d382550796 0x1dcc29e851f0af9 0xfd41ed871909f6)))) (q (q (q (w 0x1e342ee80b307ae 0x13ac1818d1d03a2 0x12bc44d88cf04aa 0x5dc1e583c90b4e) (w 0x8aa2b8c8c1035a 0x267c1bd82bf127e 0x15c641085710372 0x48417f83f716c5)) (q (w 0x6e41bd817709d6 0x169c2b880ef0522 0x208416e88c90716 0x230427e88b7035a) (w 0x32ec3a087aa85bb 0xfec1fb85830b02 0x150c2c044eb987e 0x1c642ee877307ea))) (q (q (w 0x48c09080b51a9a 0x9541e483cb09d6 0x169c6108b73187e 0x226c46788c90716) (w 0x2b1a275c18d1182 0x15c61fb83f51286 0x1f244698f5715d9 0x100423984850906)) (q (w 0xcd416a457d916e 0x3bc08c8e0310a6 0x21f40d682eb09d6 0x89441d80cf05ba) (w 0x197e0f784fd116e 0x1c7c1578cb5073d 0x131419a84bb0c42 0x134c35a885301aa)))))))) (q (q (q (q (q (q (w 0x147432f811d01a2 0x15f403783fb0b06 0x13ac44d88cf0c26 0x15c41e581ad05d6) (w 0x230416e887d031a 0x33c0f784fd116e 0x15c625782251076 0xa460de82911c05)) (q (w 0x1a542db85710b71 0x13ac1488853098a 0x6b417582dd10fa 0x23040f784fd116e) (w 0xa46112883b019e 0x2b5c34a87150d81 0x233c61780f9028e 0xe7a16ec8691136))) (q (q (w 0xb72262c2390466 0x7bc27e88b7031a 0xb7614882251182 0x13ae03780fd0241) (w 0x1ad442986d112c5 0xfec2c1851d170e 0x85a2b8c5b70b72 0x964703873b06da)) (q (w 0x15c434a85a705ee 0x233c08e812101a2 0x6b446080f909d6 0xa4443484fd116e) (w 0x15f611280cf03de 0x197e14880f910d1 0x48434a80d10ae1 0x15f432f82f5023a)))) (q (q (q (w 0x7bc27e88b7035a 0x21a411280cf1182 0xd34717457d8522 0x35406988530fd2) (w 0xbd417b83591a8a 0x1f2434a85a7053e 0x48406880750ae2 0x13ac44d8f23023a)) (q (w 0x6b42be820b01f2 0x23040f784fd116e 0x21a4112883b019e 0x5dc16e887d0522) (w 0x33e0f784fd116e 0x1e320f7c35909a9 0x1162105c93103c2 0x384409042258e12))) (q (q (w 0x23cc464816b0b4e 0x6fc0db88c106f6 0x3bc175889b1042 0x22ac41d8bd10fd2) (w 0xafc6884291819e 0x1e3216ec1e3128a 0xdec0318d110192 0x15c641081bb1986)) (q (w 0x15f606080c70295 0xb5232fc5711075 0x2f02340c0d9067e 0x8ec12180a71cba) (w 0x26c40e5423b8432 0x5cc3e4823b06f6 0x47c0b480691486 0x1fa40778821023a))))) (q (q (q (q (w 0x8ee0d688530d02 0x37041d481f50749 0x394c474470f86f6 0x63c45b87c9083a) (w 0x232438781690326 0x20840e781cb0cbe 0x6b434087e9119e 0x1dca32fc8531a52)) (q (w 0x23a438c85810896 0x1f2403589f3083a 0x64c0c78121116e 0x34a444d88cf02d2) (w 0x144409b406b9156 0x1ac470857d02aa 0x3bc32f821d0486 0x6b445586810fd2))) (q (q (w 0x8ec06d80d501a2 0x29e2035ca4310a6 0x226c68888c907ca 0x1a54155802305d6) (w 0x1b5211dc1ad059e 0x20ea1f2cdcf0f56 0xb3c34b84e10476 0x214c07788ab035a)) (q (w 0x1ac120837b064a 0x8ee06788210522 0x1384306845107c9 0x1a5c158890301b6) (w 0x232416782d50d22 0x8ec0e781cb0ae2 0x214c03583250482 0x6b444d80ef0522)))) (q (q (q (w 0x482035c0cf1156 0x3ec2a481771dea 0x20844bd88b7039f 0x263c3e4423b9156) (w 0x37040b4818f13e6 0x234c41085730e16 0x554121870e8523 0x1e34155892e859f)) (q (w 0x34401e80e105a6 0x22dc29b8193059e 0x1fa4410823b0522 0x8ee0d688530d02) (w 0x8ec1208e2b14a9 0x214c34087e91042 0x82a11dc83b035a 0xdec49f8305137a))) (q (q (w 0x1ad441d81b7037a 0x33c410806b0476 0xea47648e3080d7 0x38c20fac1f503ba) (w 0x1fa41d480e9050e 0x1ad408e8ded02d2 0x64c7108a608417 0x22ac44d87e91626)) (q (w 0x13fc40f423b819e 0x34c6a284c9044a 0x3c8c03482070476 0xbdc1d481690242) (w 0xaac356824f050e 0x82c06882e31c62 0x4040d6889b03ea 0x1ac43480cf1156)))))) (q (q (q (q (q (w 0x1140df88c1058e 0x6f435a89310f1a 0x3440748df483eb 0x40417a82ab05c6) (w 0x22ac0fa83590d6a 0x7d60358869019e 0x103c3488b8117d9 0x34c025872105ea)) (q (w 0x36c42ac855301ae 0x5ac66a8ded0242 0x40444d88cf06b2 0x1912105c3251182) (w 0xfdc4a984e308ae 0x1e64464838b0b4e 0x1a461987170ef2 0x4740908f2301a6))) (q (q (w 0x230408081ad1136 0x198406788ab049e 0x5dc53383b0844b 0xc94760822502d2) (w 0xa1c1a687e90416 0x6fc0fa8821137a 0x33c455806b10d2 0x56c27141f5835a)) (q (w 0x30cc02881210417 0xcf41968c431a8a 0x258c12c80d501b6 0xab448282f7124a) (w 0x226c46781f510a6 0x33c4558101035a 0x1b6a035c06b10d2 0x20ea0fac3410c3a)))) (q (q (q (w 0x1b440a3406b80d6 0x1a340df8b30844b 0x6b44b186d510a6 0x16dc34a8c2e8477) (w 0xcd442981bf1182 0x20ec0d682250476 0x23040df8852844b 0x8ee0d68af71b8a)) (q (w 0x1441fb8b131369 0x4046d8810505f2 0x1cec40a80048483 0xd6c10b84eb0e3e) (w 0xf2c12083610726 0xd846278e06800b 0x1a4c17a82f71ba2 0xe2c2dc85d10d2a))) (q (q (w 0x12120c8c1119e 0xf645c240058676 0x1b5c27086bb11fe 0x187c12080050dda) (w 0xb1c0df88c10c42 0x4040d6889b119e 0x20ec112823b16da 0x33c455806b10fa)) (q (w 0x1ac43e8e7f10a6 0x229c2704005835a 0x1a542dc8a2501de 0x214c35a8de10d2e) (w 0x8960d688ab10fa 0x1d3c07f8d950509 0x94c3a482170e3e 0x5d411dc39f0736))))) (q (q (q (q (w 0xac415782d501b6 0x226c4678225066a 0x188443e88ab035a 0x21a403580cf0c2a) (w 0x2b4c4814225800a 0x94c3a4871f01fe 0x5d4262839f0736 0xb546e780db0862)) (q (w 0x214c19a82b1055e 0x894460883b037e 0x22ac0d6889b119e 0x896035887d019e) (w 0x214c3f486b5179d 0x1b5439c83250676 0x1ac43e8691044a 0x1fa2112c00510d2))) (q (q (w 0x21a4192833b179e 0x337c42986b5000a 0x1ac43e81ad044a 0x9040ba839e8483) (w 0x24e2120c06b10fa 0x1ad40028869064a 0x89466f885301d2 0xa46035887d035a)) (q (w 0x301470883dd0801 0x23cc46088c90b4e 0x21a444d883b037e 0x89466f8853000a) (w 0x22ac035887d035a 0x21f41cd8359019e 0x5d4148813900d6 0x8ea002c06b10fa)))) (q (w 0x230476086610fee 0x6b444d88cf037e 0x182c79180d31076 0xcec0c080fb172a) (w 0x214c12080050fd2 0x1ac43e822519be 0x1606788ab035a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,17047003262),(4,32040223829836485148057604),(6,9408663730893022838934),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,7674638256168252850309),(28,98967322140813),(39,56631425687559),(46,6510313559),(54,62127104729095),(56,2211045120615058287353740191547438),(63,11275468937),(64,131956429430928),(71,66498484113164671900614789),(81,33852395074151213481426960),(82,1130525566757953671),(94,53331481591816),(102,8523374642),(111,1652879341253935148),(114,7181353014),(122,1842020080779714564),(129,1787980734951604228),(130,47832917008403),(132,4949472510446778586668704984178836),(149,9224371956933029240979),(151,72846082666534655126773920),(152,4362584124),(154,12818243634),(163,4362567735),(164,69826572509246),(178,423372451980943379),(179,423365306162085910),(189,85771571437601),(191,1946337297),(194,6509797393),(205,122603130593312),(206,1335409),(207,16108069005),(208,9408924968811891458255),(209,990910128676315293),(213,123709890871459),(217,1315079681447600132),(218,1315106069726666756),(225,123709958054086),(227,8707908163811694452869),(229,810742502202318980),(230,314473646016356425058098823212),(231,794711),(235,1324087980348203014),(236,80273342496881),(246,277318517883936931955645480969),(247,105007051874326),(248,972895731106242695),(249,1035927981531652230),(250,62128581353501),(251,8892375605650516533455),(252,126457663250599),(253,1031445275443699845),(254,62870046285209169761992837),(261,391851654716334102),(264,17614218285756136892392588130853961772),(267,1769972931565568044),(271,8560329651539981877303),(275,77077323003619972412899441),(276,32040297616812779986280454),(277,102266259734690),(285,152464114416257645017047235912217445679108),(290,72544293978515965767655557),(298,463926293533294599),(305,860289795288826018),(307,1144046262788145329),(309,13825794191),(310,968354193227153521),(311,9408965508355497255055),(318,35738154803217),(326,7121294490099111927953),(332,869296994543485073),(339,14905541226988472623148),(347,14757656497436332810258),(353,9408938480159858057363),(354,837769598330101906),(363,121509860581509),(364,9445818456959042035872),(365,122601385639958),(366,70126220802709739915255944),(367,103366241058964),(372,9408924972110828724393),(375,123314344747336098625716290),(377,77380144857966263972266129),(391,69521425955105635693084806),(392,572024229798355023),(395,9408852908469007302810),(399,100067639189659),(400,9003029024302532051091),(401,77078245444430635421286422),(404,18777495539307656041419178430911668230),(409,8523409190731657134287),(411,122106193763037305243082784),(417,53330676531260),(419,9408852893622244491421),(425,7932757550916841644097),(426,633899051710410190126558027938),(427,103915929854108),(439,8449622213886727454868),(445,869299743725289634),(452,67627347927078),(454,139650796011693),(458,2251609936497483573855380341899308),(459,2495016187737962739106383581683740),(464,1476534280),(466,77680605177708426292412578),(474,80273342496835),(475,1777731),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(486,1459221259950268420),(490,125358017388676),(499,12027736550504854511622),(503,117661570228358),(504,126457663250566),(505,126458200121478),(515,2150158270771006118239077111218180),(519,15053020595190753755202),(521,923326993851793540),(523,51682885509175),(524,932334193106534532),(526,53331481591825),(527,986377388634980484),(528,55314481138421038309892166),(529,119860593524899),(532,6241755206),(535,279808000370424893023302664236),(541,1098997070428741780),(554,38387453479846891496267846),(556,9445818439365111021737),(557,69826572378191),(561,7637744768020833730696),(562,76775054659769705579520150),(575,508960089374457885),(576,56631426015279),(580,10773353456489376153604),(590,4169324482717100138518),(592,125358822563987),(593,9445881510650816422063),(598,1801489334743490578),(604,9408924951217222000800),(605,53330676531253),(610,59927746158624),(614,120960776175764),(618,34088551882774),(620,8302021240249378291847),(621,9003024538847128731796),(626,125906229543045),(629,3691249671),(630,508950742452011053),(631,6375858196),(632,14966907031),(643,441403896880578610),(644,3959857188),(645,572007736318550042),(650,1787965338097434628),(651,91818885718148),(656,1010193228122421062063626649629),(659,508963389520404559),(680,8214690355266556165292224770646037),(695,824228557710172247),(710,8523358261),(724,8523726945),(726,1148538315999994054),(728,4021845122763840700453),(729,7969660028117345337381),(730,7248535643),(734,262470492037476332791446781956),(736,1013430327178879126),(737,2617507847),(740,1062977070777794724),(743,247607957346947703477347958790),(745,4501505510174121058354),(767,77077913371531361771659426),(768,62128782958640),(771,495452590638145545),(773,5839003668),(774,123616465476733269268643844),(775,508942496182009901),(776,69825297244231),(779,1405100772751617522123035201276605641217490990),(780,62129655357488),(785,13429734148748914294828),(790,131957302001836),(791,131957301805228),(792,130307430383788),(797,123709488013469),(798,572024230469533743),(801,13503521126143398363182),(802,13503584177088541343790),(803,311994441502579288907440308268),(812,9445881507353221144751),(813,1080995317645164718),(814,1144046262788145326),(827,77078245381397841012424894),(830,277331515939669825596911108140),(831,8523710524),(832,3557064733),(833,77380661380311127124451497),(863,55528894136325),(864,262463238002880242658658484246),(867,9408924972660719100111),(868,139654822838458),(869,59380406452284),(871,1153061706366836926),(883,9003024536647769817245),(884,77682892848727232232439986),(886,6174695484),(905,1751936540138848260),(906,55531914371117),(907,1769950938648330244),(908,1787965337157812228),(909,1153027620096827559),(910,1751958533056086060),(911,1823994134176776196),(912,1842008532686258180),(913,99516138307731),(914,3691421725),(915,3318031),(916,3350799),(917,824256599484973119),(919,77077913394053208803508400),(921,3219749),(922,3252517),(924,67077457584181),(926,3252519),(928,3350823),(929,14646976032994075500562),(930,14352044320389790793794),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(936,2271773491464582780496249394085892),(937,3350833),(938,14499618272979467206722),(939,14794766178158820032578),(940,262462633392378466706752110620),(941,423386197419933718),(942,139649251729473),(944,3252549),(945,3318085),(947,103911097409604),(948,3252551),(949,3318087),(951,14942340130748496445506),(952,20856405592774857612918790),(953,14610298737421724516418),(954,3318097),(955,3318109),(957,2271892347914856037619194541916176),(958,80273342496875),(959,92368775725188),(960,1026900988382969956),(964,864771401797632064),(966,1143994578694602878),(968,1080944183911415920),(974,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(981,15053034108739421585474),(982,657604719426961424),(988,1040435979809554582),(994,7248240693),(997,6778658893),(998,122602056810528),(1004,810728206269186100),(1010,67076987822125),(1013,815249400767201437),(1015,9408924951217087725728),(1017,8117513254468970586246),(1019,6778396717),(1021,7248248891),(1022,7121303500047816253494),(1023,5756041750219114340405),(1024,67625804152854),(1025,1823994134915096582),(1029,279806489139381418887819214852),(1030,40546139675099903163493854070885802131),(1031,77077913344508114605703313),(1032,42373807876991340938732488625486971014),(1033,5839044627),(1034,6912925715),(1035,9003024538847128731844),(1036,62126769553453),(1037,2150158270771006118243477641109550),(1045,2150098844208105591415719610859524),(1051,16107004001),(1057,14966317121),(1063,572024230267854903),(1067,8523427186985137373320),(1068,56630687834167),(1074,7248552027),(1078,574474000446768720772995268740),(1084,4095641094161963606038),(1088,77380144857964065217847501),(1090,9408852910117267865652),(1092,9408969986663605567636),(1094,32989040254996),(1095,12885778485),(1096,508966136890007569),(1097,9408663734191759048854),(1098,69823350931488),(1100,62129185357841),(1102,62129185497105),(1113,8449424029661579591814),(1118,53332488618049),(1122,7248289851),(1126,19949194611137382822518790),(1128,8560329705973257527431),(1130,35738154885149),(1131,56631157776466),(1132,104465887043734),(1133,7584096350),(1134,8523595838),(1135,8523595831),(1137,1148524020670759074),(1138,314470623664994976676175855620),(1139,77077323026176458423279776),(1140,6510272582),(1141,9408812373322977894598),(1142,463909248217432086),(1143,8523620407),(1144,53332622811168),(1146,1071984270166614182),(1147,47832447057940),(1148,134702926586022),(1149,1153061708313116883),(1150,66498963579883003948712076),(1151,67624126308374),(1152,572008833883758614),(1153,51682885394454),(1154,47832917008437),(1155,8523579452),(1156,47834259308599),(1157,13503584177088541343783),(1158,60480052568134),(1159,13540387581146570522690),(1160,463918595811434566),(1161,8523726942),(1163,67103352950414751847989380),(1164,8523726910),(1165,69825901322327),(1166,2150158270771006118245676865765422),(1167,69825297129527),(1168,8781695141208258961583),(1169,869296994543542434),(1170,30240126828564),(1171,1031424932129874068),(1172,1103503968993730758),(1173,262470492037476332793191841836),(1174,9408924976506190790818),(1176,134153036538003),(1177,104465886789779),(1178,125358352932996),(1179,8523751521),(1180,1098981675453816980),(1181,105015844151461),(1182,8781695141206178586793),(1184,1148522920622260386),(1187,69825498669118),(1188,116010759012502),(1190,77380144857964063808397509),(1191,62129185718332),(1192,633902378359487075443297894534),(1193,60480052543575),(1194,9003029041897000100018),(1195,2271904730338006202848682145497134),(1196,13221101638),(1197,69823350833184),(1198,14966202465),(1199,73753330478608783041462468),(1200,1098993770953867357),(1201,32989040255012),(1202,62129185456164),(1203,69825498636355),(1204,544759511306770669516230901905),(1205,571992890495336480),(1206,655427),(1207,34088551882790),(1208,62871706505693199774892168),(1209,9224471039422762541239),(1210,4685803661782650067628055927636100),(1211,532373460936253588940776022109),(1212,8523710556),(1213,8892344059559316570269),(1214,9445602264932790042685),(1215,1080989267109191734),(1216,62128917282848),(1217,633898146676441616215547707565),(1218,9445818464106941382829),(1219,77380144857964065150599372),(1220,1148555905367113890),(1221,6510329885),(1222,10133700616),(1224,62128917282833),(1225,77380144857964065150337196),(1226,12684574812),(1227,2576168110887034298529875203817504),(1228,131407076188294),(1229,10133700628),(1230,67076383940677),(1232,60480052568151),(1233,1040432131317489716),(1234,69823350874141),(1235,1098981675453816996),(1236,631419546256495266526410383522),(1237,6510313552),(1239,62871263824369476659413128),(1241,15905800284),(1242,47832446959624),(1243,62128917102660),(1244,67077793497165),(1245,508966138299514948),(1246,869298644079460514),(1247,851279847053607069),(1248,105565935550637),(1249,3691249684),(1250,92370050818182),(1251,1098977826827509908),(1252,1144046262788087982),(1253,129757943210147),(1254,11275468809),(1256,69825297104947),(1257,8523276326),(1258,62129185398829),(1259,62129789706317),(1260,53332622934045),(1261,14647106646730057334788),(1262,70126220757660545743331415),(1263,3691397158),(1264,1040437078246555702),(1265,9999482902),(1266,459414994439020564),(1267,4949465081598428824118705165451415),(1268,105014568083478),(1269,14942159954874275610630),(1270,30240126844950),(1271,1098997070428274781),(1272,1098997070427824149),(1273,139652338819167),(1274,391851654179504150),(1275,1044961022799282309),(1276,134702926586006),(1277,29139205685253),(1278,589329584920765330977520648340),(1279,62870636653085369849487502),(1280,6174507059),(1281,50581561843732),(1282,824249995636416541),(1283,29139205799955),(1284,92369446510685),(1285,963869284827062324),(1286,117659019255878),(1287,73752592509748489774080050),(1288,1126034062429315219),(1289,594278926303732231058777817224),(1290,67077793423452),(1291,122060287959190),(1292,67077793030189),(1293,864795044384964763),(1294,864776894657568821),(1295,73751559406503730701631636),(1296,69825498677280),(1297,62126769537041),(1299,68010194893611054185111712),(1300,35737685065760),(1301,1098997070764212372),(1302,4362469405),(1303,8523538497),(1305,9445818464106941358256),(1306,7896062248094149165219),(1307,8523669591),(1308,495452589698629654),(1309,77378373754332164943773841),(1310,77380661164111952100982929),(1311,7583875089),(1312,572024230469492830),(1314,66497856833787026402869393),(1315,631419243840446821342454792354),(1316,633897844481704544924962390160),(1318,572010484829044791),(1319,1013430327178879174),(1320,972895730301067411),(1321,9408965501208202059959),(1322,869298643609600157),(1323,109413689344135),(1324,815232903998644316),(1325,314470321470415540720478142508),(1326,1035926876180766772),(1327,56631157776422),(1328,6308945939),(1329,508962289740120093),(1330,8523538487),(1332,77378373722804218773110941),(1333,572024780225306694),(1334,77380144799408473029337248),(1335,77379554476576516559077533),(1336,67077793423420),(1337,69823804758733514997424190),(1338,1153061709118423151),(1339,12818833502),(1341,9445863475360914858144),(1342,72846082535909922618753184),(1343,56631157776406),(1344,77378373745326065200660625),(1345,1148524020133937318),(1346,123709958054038),(1347,9003074083391570092165),(1348,5172633490890096238072543470485671),(1349,8523538494),(1350,103366241058837),(1351,1044962122310688903),(1352,77380661366797577248817318),(1353,77380661335254237378371750),(1354,7583858705),(1355,1044961019779252357),(1356,9408852906269715120199),(1357,1085494519158849702),(1358,9445818439364506919072),(1359,77380661380311127124476073),(1360,1040432131183132807),(1361,125355601207437),(1362,60480052453414),(1363,76775792421428668772040852),(1364,1031424932129702021),(1365,131403921899695),(1366,59928753053766),(1367,60480052568102),(1368,9408852906269715611798),(1369,572019282331623472),(1370,824249999797502003),(1371,62129655119889),(1372,69521425955105635693084871),(1373,72846082459336082153635976),(1374,56631627399206),(1375,56631627538470),(1376,1148524020133961863),(1377,9408924975956904779938),(1378,1153061708312854707),(1379,8191322758101015461896),(1380,604184865318429917036764512392),(1381,819740898450972726),(1382,77380661380303427791585442),(1383,9445881505698315427862),(1384,17046528094),(1385,14942340133497879494722),(1386,8855473082259450224692),(1387,139650191073343),(1388,508942496181780497),(1389,8523595835),(1390,9002835366219214913669),(1391,98966516015165),(1392,56630687973398),(1393,9408924972107942928520),(1394,9408924972107674493094),(1395,4362526749),(1396,69825297096763),(1397,119859250946199),(1398,596758434082315238355125010601),(1399,1148550411634647238),(1400,62128917282881),(1401,6493974569610130817105),(1402,1098981675319574661),(1403,59380406648868),(1404,62128917086216),(1405,32039854985043497655132164),(1407,1787965339640979460),(1408,869298093987987519),(1409,69826371108911),(1410,53332488708128),(1411,262470492037476332792856182792),(1412,7121262956098378498064),(1414,4161200147),(1415,572010485097168925),(1416,463918594536169494),(1417,19949194611137382822494212),(1418,66498483964537087903039633),(1419,572019281996062758),(1420,99515802632259),(1421,9003002018649632841885),(1422,454917441991213061),(1423,896315842521899142),(1424,131949919002691),(1425,981897982156210240),(1426,62870636594536924620849285),(1428,7748515315999771992157),(1429,508960090381459488),(1430,1148522920622260288),(1433,7584178256),(1434,1148538315932745878),(1435,153825576576377935648053573835921901862956),(1436,38217860739756093822885803305158148162),(1437,1098993770953416725),(1438,77075773310498890396647488),(1440,4161200178),(1441,62129185767492),(1442,15301746755),(1443,876604),(1444,69826572492860),(1445,32644391618763516815966236),(1446,72543814187520866819375264),(1447,1783483730917580844),(1448,2147647505),(1449,66498890018103733714657428),(1450,68916889231285583149793437),(1451,876636),(1452,869299194304921649),(1453,6174507067),(1454,6174498845),(1455,69827176046639),(1456,69825296998447),(1458,77077913330981370322133154),(1459,17614096554156082120664074686847877136),(1460,30239858483222),(1461,1148552060566462642),(1462,6174548027),(1463,13503584176538181550119),(1464,56631627227183),(1465,59380540940324),(1466,56631426277455),(1467,3691249672),(1468,77380661380308928101482672),(1469,59380540940356),(1470,980486898419940586668159139869),(1471,9445881489759759950000),(1472,55531578957860),(1473,137455329755299),(1475,1098999269787467924),(1476,572024229395554336),(1477,56630687957060),(1478,69823350923296),(1479,490947890089598984),(1480,19949194611138482535448580),(1481,108312969494662),(1482,4362559520),(1483,6510116881),(1484,62128917241888),(1485,77078245412924138787963070),(1486,1098999269787074629),(1487,8523620414),(1488,40546241087151246336811815460798890152),(1489,54432134520854),(1491,6510329873),(1492,1148548761762906235),(1493,4362256401),(1495,2576140873485902440565880637571116),(1496,7181475908),(1498,2271899778577775274351287710793772),(1499,277332120402588641210264829996),(1500,572019282331623504),(1501,8892375605650314944687),(1502,981902380337037398),(1503,262470492332655769768214151186),(1505,508962287794004021),(1506,1148548762098712766),(1507,122060220711062),(1508,9408924967160811716770),(1509,9408924972108614082722),(1510,6778568709),(1512,106115154485405),(1513,66498890018088340350468157),(1514,9003038047446651535492),(1515,131951059804241),(1517,8191327264458147283090),(1519,1026940575633998021),(1520,12886081569),(1521,122408425186410819356295234),(1522,119688342092277903713206338),(1523,62129185620016),(1524,53332622712861),(1525,1085473625552068770),(1527,12752183459),(1528,869287647754985608),(1529,1130537659036631188),(1530,999917328870326343),(1531,999917328869679127),(1532,99515802632220),(1533,869294244891959444),(1534,9445818439364976574609),(1535,1098977825819983900),(1536,18777495598732707710884520403124232236),(1537,140202833797270),(1539,15436906723),(1540,1031430430090764457),(1541,9003038047444571160708),(1542,66498484090639526938181777),(1543,9445881521099398168751),(1544,7895909078422180773920),(1545,906210496653181138927253831743),(1546,436893149622231072),(1547,53331616104480),(1548,391843405627465735),(1549,1842000837849948164),(1550,69521536635570077949935753),(1551,53331683303456),(1552,463926291318824992),(1553,292764215503224854),(1554,869295345343258793),(1555,62128917299232),(1556,35738289020960),(1557,7342659925882862485639),(1558,6778798157),(1559,4362526770),(1560,8486475169637499846790),(1561,47832446869511),(1562,130307430326404),(1563,62129319985231),(1564,127558852722851),(1565,9445746396616225054880),(1566,12027736550504988786756),(1567,463924644199129120),(1568,1148550411634647206),(1569,17614360195764928077450771906454241284),(1570,56631426162767),(1571,9445881521098123124919),(1572,990912327699570836),(1573,69826572460064),(1574,77380661294713593589498018),(1576,73753367372096930460377261),(1577,118761685827734),(1578,99517077823622),(1579,1148524020133838998),(1580,77380661366776685990961318),(1581,9408852905719624155286),(1582,6510329948),(1583,77078245444448234050519202),(1584,262471701406067351385574752260),(1585,62129320009796),(1586,15089945617330784911409),(1587,139649251811423),(1588,450407795855368221),(1589,1035925232349929606),(1590,972895730301067399),(1591,50581897322528),(1592,633902376145341804362129260566),(1593,77380661420837475651690679),(1594,77380661308244735987212496),(1595,5839020087),(1596,6510329936),(1597,2150175605558518084890695901233196),(1598,67077793128493),(1599,9224471039422762508469),(1600,1098999269854691461),(1601,53332488618013),(1602,9408924972660920205478),(1603,77379554481079015601078406),(1604,29139205857302),(1605,35737819283488),(1606,9445881516150320775343),(1607,1098999269854183571),(1609,62127776063527),(1611,7584096323),(1612,2150158270771006118244577354039340),(1613,7248584771),(1614,1712195),(1615,67959256018281958239479837648251895837),(1616,2150158270771006118244576951386156),(1617,9408879915220948369577),(1618,9003051565391419875492),(1619,4362526773),(1620,571992890495377430),(1621,9445881521099398504670),(1622,8892344074404938391697),(1623,72544330867513709645316279),(1624,5839020053),(1625,5839020054),(1627,9445881514501254799550),(1628,9445881516150522241214),(1629,10847149439983603335174),(1630,131957301805245),(1631,59379735519302),(1632,14966071388),(1633,1040457421293019305),(1634,3557179421),(1635,1157565304919687264),(1636,77379554463065167384281233),(1637,4161200181),(1638,67077793226822),(1639,77380144799411771631214737),(1640,77380144857964063606808745),(1641,131398552535110),(1642,423386197889835030),(1643,1153027619291398207),(1644,8523276341),(1645,999917878962176135),(1646,6174449693),(1647,35737685082148),(1648,53330676531248),(1649,53330676473904),(1650,51682885484599),(1651,72846340682231216505757705),(1652,69826371108929),(1653,2147663889),(1654,3557007382),(1655,69826572509278),(1656,62871706577752443885592712),(1657,62128917299217),(1658,8191322758109539254407),(1659,792726454291046533),(1660,9445881516150320914622),(1661,72845344589573134576918664),(1662,9408924972108949561510),(1663,69825498357789),(1664,67076383744045),(1665,73752924623204367514050724),(1666,50581092057133),(1667,77078245453459833969164431),(1668,105565801316527),(1669,1044962122512515238),(1671,104466155495590),(1672,1040435979809603753),(1674,69826371084375),(1675,8523726935),(1676,12818833495),(1677,35736074240020),(1678,968374537145360519),(1679,35738288914461),(1680,77077212323189069018480783),(1681,1004372544080191591),(1682,69826371133527),(1683,15944260919304),(1684,745559),(1685,131399223705680),(1686,75566055071188231870718099),(1687,70126220951341721758015622),(1688,2576128491667288936085707345477676),(1689,2150098843603384418177577369354246),(1690,4362256392),(1691,1153027620231053373),(1692,1130537661654139028),(1693,5839003656),(1694,486444291267665941),(1695,8523358268),(1696,756691059061342340),(1697,17946728128607861300258957993254961196),(1698,30830043577577798159613956),(1699,8523620417),(1700,262463237744553761983627837444),(1701,1819483939358957574),(1703,4685981959761013784605),(1704,8523595841),(1705,1071983720276615337),(1706,32038674285319895036256262),(1707,62129789739056),(1708,1008926177124515936),(1709,262470492037476332790507159556),(1710,53332153065540),(1711,77378373754336014173970577),(1712,495452587550883862),(1713,9408708777335999340706),(1714,17614339972785211798528644899104153606),(1715,77380661164108104280064160),(1716,8744747577974843482260),(1717,262472305979671133941301526556),(1718,549710667369995814319500083332),(1719,1144013267573112852),(1720,572024230469533775),(1721,4538408008819061309486),(1722,8560329705974398263431),(1723,119687567288493311217205314),(1724,7423676388582859890083266424193084),(1726,6308946002),(1727,8523538514),(1728,14499438108649581494276),(1729,51682885427219),(1730,34156176199688194714189870),(1731,1071983720075411495),(1732,122105677222651654631161873),(1733,117661570228361),(1734,81917307691044),(1735,981897982156111924),(1736,56631157776439),(1737,6641535013599545688116),(1739,126457663250575),(1740,51682885427238),(1741,73753367372096930460311721),(1742,9003096601389706879145),(1743,11208220727),(1744,269899643983874462136911577092),(1745,8892375604548789969060),(1746,4827785482278566801817606686490711),(1747,121502545084448),(1748,8523358256),(1749,9445746397715199426717),(1750,17614137148686455198707750115234693166),(1751,391851654649405462),(1752,47833453936695),(1753,5369282577),(1754,43985162919943),(1755,119860593524904),(1756,144296838723706290810587421937615167987716),(1757,4362584112),(1758,69217755492009345446109236),(1759,9445746396066469306528),(1761,10847149439983603335191),(1762,59379802447925),(1763,67623992074276),(1764,633902378027490739008688488652),(1765,14905446628856040955950),(1766,92369446248509),(1767,50581561843748),(1769,134152566628500),(1770,56631627382820),(1771,9445881440274957778999),(1772,1946337300),(1773,35738289135648),(1774,62129185521700),(1777,66497856775238581576958099),(1778,77380661164105355702321312),(1779,1085469776657326242),(1780,5838905373),(1781,26296424220596698611761156),(1782,5838708756),(1783,1031427681043259561),(1784,14462711280079942893574),(1787,9445881521098123239623),(1788,77380661380311125580972207),(1789,144296839433669862053082236192911238987808),(1790,423388948615282714),(1791,71939609694265668510605484),(1795,1324114369768120326),(1796,6641507992001781465140),(1797,596741507091464576815783280772),(1798,6494033129601170997381),(1799,70126220964859116770328711),(1800,3800470679780835377161),(1801,490925348289396781),(1802,14905541230839514800181),(1803,77380144799411771899764896),(1804,572024227247915055),(1805,6510190624),(1806,69827176570927),(1807,76775645027646455489609894),(1809,7181492294),(1810,2251617368972795316747496375877660),(1811,7121294493398921978018),(1812,824256599484784727),(1814,8892375605650314879142),(1815,7121298999746992775313),(1817,131407545245776),(1818,572024227046481959),(1819,279805279438672425981776543748),(1820,30830043577577798159638532),(1821,77379554359464781218594973),(1822,98965710602249),(1823,8301845569623447470102),(1824,1476558855),(1825,9408915964910768808070),(1826,7342628397935618048132),(1828,72544293924463971663061140),(1829,262463238002884740209226858500),(1831,103912037032037),(1832,6912925778),(1833,262474421489161483201370275844),(1834,17614360195764928077432756408097587204),(1835,837766848812695697),(1836,508966136890007599),(1837,53331011706888),(1838,62569032400989367489888392),(1839,117661570228367),(1840,824256599484965011),(1841,1076464776828543126),(1842,851279296895164548),(1844,1463717712080592900),(1845,122105677222655503794348064),(1846,9408884439714383716527),(1847,4362240017),(1848,1130507972356915350),(1849,73753367372096930460573892),(1850,76775645023141754001875113),(1851,1085495069048594558),(1852,631419546256301607894142754978),(1853,77077581330114941900103842),(1854,77075920906969478210011286),(1856,12282257558),(1857,1035947775090065607),(1858,32989308690452),(1859,8117414157133615865989),(1860,62127776047141),(1862,1044962122512277637),(1863,69822218338743175975985174),(1865,292763115857379348),(1866,252559717614778690169397624836),(1867,423386197420032007),(1868,1026926276680384599),(1869,864791192536801334),(1870,125908712800453),(1871,7121267466852751392918),(1872,6308945987),(1873,5838733319),(1874,43985028784149),(1875,1747451636101980164),(1876,44535388880904),(1877,864790093025173556),(1878,123157382332449),(1879,51683154124822),(1880,69825095983126),(1882,262474118261451783627883208710),(1883,819740899927310389),(1884,631414104134708923506312609846),(1885,116011228913830),(1886,9002857884217955950761),(1889,140204108898467),(1891,77380661420846272550281435),(1892,10805747734),(1893,810733704968315012),(1894,5839003665),(1895,2068969204282230954725107117899780),(1896,47833453879334),(1897,65894242622850078675615876),(1898,10773785803704884428804),(1899,53331481591837),(1900,463926293466570784),(1901,130299040931876),(1902,7674566190327676338225),(1903,436896996301971476),(1904,122105677222655503660146720),(1905,104465885978647),(1906,1463706163987136516),(1908,8855446067256540790816),(1909,1459221260218761286),(1910,1130534363857469606),(1911,1153061699252314167),(1912,15089733919008287145988),(1913,1842008535035191302),(1915,215426654481617591692678971396),(1916,59380405968901),(1917,62871780468320326447669384),(1918,633902377621428111828247306292),(1919,332155637814299985588503960515407043117203),(1920,2292174748450641606618551853170694),(1921,60480052453383),(1922,4058747614811174461495),(1923,572013783363928119),(1924,56630687834166),(1925,122602459422802),(1926,10883876258658174255110),(1927,1946337288),(1928,5838708744),(1929,1080995317645107374),(1930,77077913376038257987870882),(1931,77379554490089513994657937),(1932,100065692762245),(1933,9408884439714182652111),(1934,7932987261437885997188),(1935,6509740052),(1936,279807394542320903619929587718),(1937,2147663877),(1938,56630687752199),(1939,2576128491667288936085707815362606),(1940,14610298738520363483168),(1941,68009752068149049088393352),(1942,1148550411634647175),(1943,77379738971042150021128352),(1944,604183958476455248320439894221),(1945,118761014583444),(1946,2292179711394285029385142635282476),(1947,77379554359468629844836509),(1948,9408843898519966613556),(1949,304567405914248757810381144108),(1951,51133398310982),(1952,11953999126450166874161),(1953,269902968640626434001976442908),(1954,574474002033400409435856822470),(1955,56631426146372),(1956,2150170653798176453410861072367660),(1957,1035951624051941510),(1958,69521425950599287017750662),(1959,126457864577158),(1961,134151357866045),(1962,12818325564),(1964,51682885623830),(1965,134152566628380),(1966,69823804902870144825262160),(1968,32038895664264827462058000),(1970,67103316034428399917351046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719865 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae0a68a1b02a9 0x802067c4270799 0x38c267414d8542 0x2de2112c6b50966) (w 0x3b2c2e042418e06 0x14bc27e84cf1902 0x363a148c4b50d62 0xb3e286845f086a)) (q (w 0x363a1adc52f1b1d 0x27a1b0c495091e 0x292437d427384e6 0xe4e23b866a8717) (w 0x3b21f2c0610225 0x3b2c5ea4427801e 0x13260c78bfc88bf 0x144624684931b1d))) (q (q (w 0x16742d1856106c1 0x332429c8d8e8ae3 0x14e60c885710a62 0x212a2b8c0fb14fd) (w 0x744210457d946e 0x14b436944218bbe 0xde41b88c9f1b0a 0x16e620787570f0e)) (q (w 0xf841ff465f8d72 0x172c21e82448e1f 0x31b2122c1c10b8e 0x29541d7477987da) (w 0x14d42b48d8e8f0f 0x18cc48948078a1a 0x29a41468a80903f 0x229e1508822851b)))) (q (q (q (w 0x57e48c815f1225 0x23863588f311b1d 0x30c27a85130d5d 0x32435740c38182) (w 0x133c268850f12ea 0x16ac35884af0186 0x134c07087d08187 0x1ae4369851d0a52)) (q (w 0x32635885c50c26 0x3822161c2c31351 0x170426c84cf1902 0x12bc19988e10a5e) (w 0x4406145c18d62 0x197411182c491e7 0x3ce42f78c6d0d5e 0x7c466d83ed0a26))) (q (q (w 0x208a0f8c415095e 0xf4c268803d194a 0x1fc447981f10fb2 0xf62d586b1095e) (w 0x17140f8c5f31045 0x3a742658441058b 0x1ac4257803d1b1e 0x7c47a2403d8b56)) (q (w 0x16ac257803d07d2 0x7c64ae8850807b 0x1abc508831f0a35 0x172c25f8e9d0d86) (w 0x16ac35882c30376 0x312c42945138be6 0x144a479c17710a2 0x17cc2d584af1e36))))) (q (q (q (q (w 0x211c3f881f111e6 0x35d474687d909fa 0x208c2f985ab007a 0x13f44778846807b) (w 0x20f425782c310a6 0x35d474687d91dfe 0xf435885f11b36 0x3220f8c7f10b56)) (q (w 0x170406188471d3a 0xb0c42981f703e2 0x35d474687d9095e 0xf435885f11b36) (w 0x24aa01ec7f10b56 0xf441140c396c2 0x32679c84f4807b 0x1c620f8c46f04e5))) (q (q (w 0xb0e039827380de 0x1ac41ea446f958e 0x2bbc79683ee8a27 0xbd439d8e068b83) (w 0x26ac42348f385ee 0x13e248ac51d08e6 0x3ec09044f9931a 0x1d40b984f9108a)) (q (w 0xb3c22e848f0f62 0x24541ad89150b1e 0x22f441f42cf886a 0x10d63828caa86b7) (w 0x246227ccadf11a9 0x23ec475458f86ee 0x126a45ec46108ba 0x198420a841b0ae6)))) (q (q (q (w 0x23ae3b08eea91ab 0x10bc33782790e8e 0x11cc426884116da 0x185430d861d0a02) (w 0x18d41538918922b 0x1dbc27e85ad10a6 0xf5c52e83db108a 0x186c46a8847122a)) (q (w 0x140442688410c3a 0x16b442248d58ba2 0x355248ac3d714ba 0x9e42ee8b9111ee) (w 0xe5c40080470052 0x19c419d83390d1a 0x2db43698b8b0802 0xe5e42688410db6))) (q (q (w 0x16b406480631e9d 0x12c448a8397108a 0x11cc5dc88530ba2 0xe5a064c41511aa) (w 0x32427e884514ba 0x105420d84730936 0x32646a85d10cc2 0xbc207827f1835)) (q (w 0x2dec6168c370ce2 0x21242d3861516e6 0x1404239884d1082 0x24543868538872f) (w 0x2e2c42284fd0522 0xe3c23983c707fa 0x1054330841b093e 0x3b9229cc5d1072e)))))) (q (q (q (q (q (w 0x1004775802900de 0x297440a8b8b0852 0x14e426584fd108a 0x21041cb85af0d62) (w 0x174425882cf08e6 0x105420d849b0192 0x3a1c56f40c98cc2 0x346c3e84397864a)) (q (w 0xe5a29cc0d101ce 0xf1c3658adf0322 0x31c20f8539099a 0x13f454284d901de) (w 0x146c30a849b093e 0x1fc401e8f391092 0x12c420a841b059e 0x34ea1cbc6c30cc2))) (q (q (w 0x8f404f80a700d2 0x3a1c073806b1a12 0x16b61c7800f0106 0x212430a8e590c2d) (w 0x13842ac883d1b7a 0x12a45308823185e 0x3c8c5898b950172 0x210407d860b02ea)) (q (w 0x16b43ec8045109a 0x11cc09c812b0322 0x1b0c36e8501059e 0x105420d849f0936) (w 0x212c3308397108a 0x144c267449f8192 0xd6437e8593099a 0x3c07681811a3e)))) (q (q (q (w 0xb3c36184b1002e 0x1054330841b0936 0xc7c37445138fa2 0x212435885ab1986) (w 0x1c04319866b0c2a 0x347c1ac88230dfa 0x1f4428983ef02de 0xe5c20d8473093e)) (q (w 0x12c428d80c91096 0x32aa064c2cf0d86 0x153c674416f9e72 0xe5e2a78846863f) (w 0x31e224fc54f18b9 0xbec27d45138a9e 0xf5c2ec42fb8d5a 0x16b6252869309e6))) (q (q (w 0x20f230bc0511aa9 0xa946af46e986c6 0x2456477885291ab 0x1b920fbc5f103ed) (w 0x114c1fe492f9826 0x24fe2a584750dc2 0x30f24a1c5110b31 0x1e6432186e10aea)) (q (w 0x24fc3b987550ed2 0x152c23a857a8c87 0x1b4c7128912927f 0x1ae446e89070616) (w 0x252e03c8b24928b 0x35d2049c2470125 0x16724aec5ab0be6 0x20f24bac5a1059e))))) (q (q (q (q (w 0x15cc27f498f86ee 0x17c02d84fa933f 0x26b62a18d5a9353 0x2bc0c787d101a6) (w 0x11ec23a87b11352 0x21344208473090a 0x24524d8c53d008a 0x63c05380871792)) (q (w 0x48403a87b11352 0x160c29487d11722 0x1143f888411362 0x3e479149b18a7a) (w 0x24524d8c9c31362 0x2c44d480891e72 0x14a43e8818f015e 0x16042bf87b108e6))) (q (q (w 0xa8425789b1174e 0x26c641e8915933e 0x245441e811118ad 0x1dc4cf854f10a6) (w 0xc1453b8852922b 0x24544d8811118ae 0x2e5a48ac99f00ee 0x1d402288410ee2)) (q (w 0x1ec44d8c185133f 0x9d44c44915922a 0x238c2308677139f 0x29c21c80870936) (w 0x1dc4d4818f015e 0x26c43e887b1053e 0x309c2c1853d0a52 0x15cc3f884af0906)))) (q (q (q (w 0x13da21cc91510a2 0x251c061491587da 0xe741a1823115b6 0x30e2a7817706d6) (w 0x1ae448985d307cd 0xadc390802d07fe 0x48c09080b5095a 0x1dcc3b48757081e)) (q (w 0x208c0f08e0a856f 0x20f411682b700d2 0x23741bc83771256 0x3c428884d1082) (w 0x5dc28f8adb008a 0x30c41f82a50a9e 0x2144420884d08ea 0x5dc478857f0906))) (q (q (w 0x144c2a78ba70f62 0x43c18144ad89ae 0x23e45c345d38582 0x7fc0dc8b9306f6) (w 0x174c3ec807919ee 0xbca4d8c51d0fe2 0x20fa179c2a50e12 0x13e43e84a1b9aa2)) (q (w 0x159c383897489f3 0x28c62a1892a944b 0x1f42521c0e71b25 0x276628e853b13b2) (w 0x363a524c51d1981 0x211c2b28a4b8a6a 0x7e2286c50d1492 0x3c7427b83071346))))))) (q (q (q (q (q (q (w 0x23741ac8377107a 0x15842b28d8f07a2 0x1a84266853d0fe2 0x268e257850d099e) (w 0x1b54524c2350b75 0x2e2428f892b0c42 0x5dc1b8857f11e2 0x211c46e891304be)) (q (w 0xf1c42486b91346 0x143426784cd0d62 0x12bc42688410a7a 0x18845bd86428a1b) (w 0x15fc28f892b184e 0x23c41bc83711712 0xf1c42486b911ba 0x210426784cd0d62))) (q (q (w 0x153c25784d7109a 0x18cc2d4464382ee 0x211c15185f70d0a 0x15041298c988b53) (w 0x33bc6ab81490c36 0x8e42d4885115aa 0x1ec448389790c26 0x212c5cb893f1046)) (q (w 0xf1c4268841007a 0x16a642382cf0a3a 0x208a49fc1691441 0x24fc05889a38546) (w 0xf543d880370076 0x20f249fc3c7172e 0x24fc4284a6791de 0x16a442486b9142a)))) (q (q (q (w 0x190c423851d059e 0x60c4a245a9908e 0x133428e849e927f 0x1d222d4c8470b52) (w 0x274c48c880304ba 0x20f41bb84eb023a 0xf4c54280ef1e3a 0x1fc4426884106de)) (q (w 0x29e60b584af0a1a 0x24ac57ec4810dc5 0x21242d3861f14b6 0x1ae4426884114f2) (w 0x1c24453868694f3 0x1554489863315aa 0x20fc4bc861314f2 0x241c56f832f0682))) (q (q (w 0xccc42584490fa2 0x14dc2978d8f095e 0x229e2d4851d059e 0x5a441f8adf1129) (w 0x1ec42cd81950322 0xffc1fe807508e6 0x133449483c707ae 0x12bc2d488a7099e)) (q (w 0x13ac39045a98a1a 0x15540b4840f1e46 0x211c46e859b0aba 0x20f4059864306ee) (w 0x10cc1e88f1d122e 0x1fc44268841099a 0x13d40778cdb084a 0x143625785a90a1a))))) (q (q (q (q (w 0x14d4423854f13b1 0x14362d4850d0c87 0x16a62bf818d127d 0x119636e84af08c9) (w 0x1d43d88195135d 0x48c03488231436 0x5c6b6853d02d6 0xfc219843f01da)) (q (w 0x4e420880d10fe2 0xddc180883c807f 0x13d429e88dd06b2 0x143401f84cb0d42) (w 0xfe25784650c86 0xd840c888430b35 0x190c0688e6f0f62 0xfc3e8841508ca))) (q (q (w 0x4bc56a48438a1a 0x4be46e89190a7a 0x197a453c70905b1 0x33bc50a8c370a06) (w 0x64c09788a710a2 0x21344208843107e 0x169c2b98643084a 0x1ae442489151096)) (q (w 0x12bc208846511c2 0xfc3e88a43082a 0xd844b8403f8a1a 0x4740b481730f62) (w 0x344521805500b6 0x2252097c0ef082a 0x229c41f81810676 0x21344208d4f10a2)))) (q (q (q (w 0x238409787d11092 0xfc20a84af0822 0x5a408e412f8a1a 0xfc07780d1025e) (w 0x14a42d4412f8a1a 0x4bc78f884688cb 0x1434068803f01de 0x14342568a42807f)) (q (w 0x109e00b8426825f 0x34408e80ef142d 0x4bc3e881830a1a 0x16a429e84648b53) (w 0x4be426812f0fa2 0x16a62b085651b1d 0x474321c0ef1509 0x16a428680d102d6))) (q (q (w 0x210e01f812f108e 0x210c3e88cdb1485 0xfc09788470b52 0x211a01fc4af0a1a) (w 0x4be01f84fd0a26 0x14362fa81e30405 0x78c0fc818f1df5 0x2df427d89b10fa2)) (q (w 0x1cc14f883d0e32 0x3e402380f100d2 0x48c41f882301de 0x12b4061849f023a) (w 0x11d43d8854f02ee 0x4bc239847b090a 0x211c257884d1082 0x252a023c03f09fa)))))) (q (q (q (q (q (w 0x1f6429487d1031e 0x20fc53382a3021e 0x214406187b11046 0x23c45d3847308ea) (w 0x12b4289849f184e 0x2134420854f02ee 0x9ce1398772825f 0x211a2d4c18b19d5)) (q (w 0x4be01f84fd025e 0x1f64239809503f9 0x153c256851302c6 0x2dc05987d100d2) (w 0x48403788411626 0x16a43d881771e46 0x11c01f84fd108e 0x153c1b5816483fb))) (q (q (w 0x2c4c0fe818f107e 0x1bc79188410fa2 0x16a43d881770242 0xfc27e8847008e) (w 0x1c645f28b7c82cb 0x1bc0b280d31dae 0x21040bb8f230242 0x13f44238047109a)) (q (w 0x13f41cb4165807e 0x213423241fd807e 0x7f401f84fd108e 0x1dc45fa83fe83fb) (w 0x46408b81fd01ee 0x2104023812f02ca 0x395c4114047895e 0x5960688122825f)))) (q (q (q (w 0x7f609080f7056d 0x2c405980830fb1 0x7f40c780690586 0x119428f87d10ee6) (w 0x11cc24f8adb05d6 0x11d4061883f054a 0x210442688f10a26 0x309c4288ba70f62)) (q (w 0x12b446e898f02ee 0x211c023853d09ae 0x289201fc03f09fa 0x3ab401f885309fa) (w 0x14a43e8404782d2 0x11cc1eb8db28187 0x25d42cc81950f62 0x13f42b387070386))) (q (q (w 0x44a0fec03f10a6 0x34ac38042b78702 0xe9c6f182b6872f 0x120c30a83970746) (w 0x482256c70510a2 0x2cc275811d119a 0x21046238951107a 0x11bc3b9484381de)) (q (w 0x2cc0958d8f0892 0x11be257884d1082 0x233635883d3170d 0x1f6446684ad1091) (w 0x1c14428848308de 0x214c09c80471086 0x290c0fe8847007e 0x2bac727815288df))))) (q (q (q (q (w 0x290c3ec88cd1092 0x21443828cf8895b 0x1f6415b803b095a 0x1b0c6c786c50d6e) (w 0x1a6c5c3803f10a6 0x48215bca4308de 0xadc05984ad8586 0x1b0c6c784490ee6)) (q (w 0x213442080ef08de 0xade01f8853008e 0x214434d87050df1 0x10041e38483170e) (w 0x119c3b982c307fe 0x214c42688410892 0xf5c0fe8847007e 0x363c361812a88df))) (q (q (w 0x13ec52180b308de 0x12bc01f8853056e 0x10040c78e3c88df 0x238c1a7808b02aa) (w 0x21442418615072e 0x106c36183f1086a 0x211c01f88530fe2 0x233442483d703fa)) (q (w 0x8bc0d9408b9486 0x120c30a85b70ce2 0x243455e825d0c8a 0x212c398879f0b4e) (w 0x11241f487450ede 0x2334424808b1b1e 0xf5c23787d90046 0x210452182b709f6)))) (q (q (q (w 0x211c01f84af109a 0x10e4411402383fa 0xfc42980610117 0x13ec032808a856f) (w 0x8c032ccdb056e 0xfc4298047095e 0x192011c1fd108e 0x19601f8853095e)) (q (w 0x1c145e486290d05 0x1fdc22b8b668117 0x19c4335807504ae 0x120c30a8c270802) (w 0x2104411808b10a2 0xfc42987f1109a 0x7f44238047071e 0xf5c1f8803d1092))) (q (q (w 0x204223403d8822 0x44a045c62d031e 0x4747918b130166 0x4e4420883d09d6) (w 0x2f2404542b781de 0xf44466808f11fa 0xadc08787d9011a 0x194521803d09f6)) (q (w 0x12bc3f88023082a 0x211c01f8853008e 0x4447e402383fa 0x2c40298a4300fa) (w 0x22415284b9015a 0x2e9c23987b1031e 0x11c61388510b02 0x3ce429e81fd108e)))))))) (q (q (q (q (q (q (q (w 0xf601f88530ad6 0x2c4c3d880b312d1 0x484068802500ea 0x20f407c84eb023a) (w 0x8c79c856b007a 0x30c09c85250a3e 0x210402381fd108e 0x8e28e803f10a6)) (q (w 0x338401ec2310d81 0x63442688410686 0x3e42b3884700cb 0xfc429883d06c6) (w 0x24aa045c023107e 0x2365bd8c21098a 0x9dc047caed1045 0xe7c1b3891c8187))) (q (q (w 0xade0c68b9519c2 0x1a7464284e70995 0x78c17485f5087a 0x309c428808b0186) (w 0x11d415b882308e6 0x2104212853d0b02 0x147479c884d0a3e 0x159c423818d095e)) (q (w 0x8c41f803f10a6 0x30e3fb8dfa8117 0x212474e8625088d 0xadc045884b0186) (w 0x11cc23a87b10112 0x21445ca8581174e 0x14a428f87d1184e 0x15b429e884d1082)))) (q (q (q (w 0x20fc0c684250ad6 0x3ce42b388470046 0x22e28e803f10a6 0x3a745c380d109dd) (w 0x185436888490686 0x104437f86330cd6 0x22c2418c27082a 0x8c41f818d10a2)) (q (w 0xe5e28e803f10a6 0x20643688279166d 0xd641a1839d1bb6 0x147c2418c27072e) (w 0x21044238711031a 0x20fc4288425109a 0x30411343978046 0x2ac466d8c81099e))) (q (q (w 0xe5c113c4af09fa 0x22c01f885310a2 0x1c0c4a143978a3a 0x147401f885309fa) (w 0x17c05544398116 0xa8c27d84970112 0x208c07780690f62 0x290c08e81231cde)) (q (w 0x14a43e8818d01a2 0x12bc20a8439108e 0x11be0458023107e 0x16402f89a30155) (w 0x1961b1806489cf 0x3bc088862d907a 0x139c421c4fb0d07 0x1ec4011883f095e))))) (q (q (q (q (w 0xffa273c08b172e 0x2386161812117ee 0x1dcc27387d90166 0xf4421f8433182e) (w 0x147c2378b87078e 0xe5c21c8847031a 0x1094257884d1082 0x20fc28e808b082a)) (q (w 0x9a42f443978046 0x18a433c831b0456 0x23a18dc44702a6 0xc9413b831b088a) (w 0x2e6c1ac8343073a 0x130c1f886491956 0x214c25784f509f6 0x1a7434d8411007e))) (q (q (w 0x14740458a43072e 0x10e4423818d0fe2 0x23e011883f082a 0x44c0f8821918bd) (w 0x2ac58980b3013e 0x1a403780890546 0x3c8c09087b11046 0x23c077811d0b52)) (q (w 0x104401f88531082 0x22c09c83970d36 0x10e4423818d0fe2 0x23e011883f082a) (w 0x11cc24b8e3d158d 0x10e4423818d011e 0x8c41f8415095e 0x1c4453a408f8116)))) (q (q (q (w 0xc6e23984950cd6 0x1c442418d2b0df1 0x166a237c851108e 0x11bc27e86798322) (w 0x185444e87b10636 0xfc429808f10a2 0x8c41f851d0116 0xe5c35888490d36)) (q (w 0x133429c8eca811f 0x214430a86cb078e 0x13f4558843901de 0x1f4456f8529108e) (w 0x105401f8853095e 0x2124011883f0a3a 0x11ba18dc3970d62 0x2aa237c8510c2a))) (q (q (w 0x1a441182a31352 0x11bc24b84e70ee2 0x6344cf87b10112 0x11466d84fd108e) (w 0x212418d8139011e 0x21041cb869b0d62 0x20fc01f8853095e 0xada047c0230116)) (q (w 0x169c61f8b950186 0x213442083ed1096 0x1494011883f031a 0x20fc25788430a3e) (w 0x2aa061c08b0046 0x317c4a081f10cee 0x20c02181b90226 0xa8c58980b30fb2)))))) (q (q (q (q (q (w 0x1ec4411806900de 0x4742d48f230242 0x4e43f8884101de 0xc6e41f8847031a) (w 0x10c0dc88930c59 0x2c4c05987d90106 0x1ec4411806900de 0x210408e85a90242)) (q (w 0x63409c803f10a6 0x10e3f88023107e 0x1dcc1cbc475183d 0x3dc316c71909cf) (w 0x2134420804301e2 0x2f34011883f031a 0x130c18d84fb07ae 0x214c25786a1098e))) (q (q (w 0x22c011808f007e 0x211c061851f0a4a 0x27c0f8826e8087 0x11cc15180ab08d2) (w 0x9be1eb83fd1046 0x2e54286808d1095 0x63442688410226 0x13ec046c8230546)) (q (w 0x4401b87b104de 0x10401d8b97182e 0x10c5c383c707aa 0x23c01f8853095e) (w 0x22c011883f031a 0x147c29285af0a3a 0x10e42380c31486 0x2e5c3d884490119)))) (q (q (q (w 0x11a409780aa811b 0x1ec4248808d09f6 0xec5cb8011006e 0x363c1e383d50082) (w 0x1a6c36186c5170e 0xfc42984af0086 0x22c011883f011e 0x14942d787f10a3a)) (q (w 0x211c0618a430a3e 0xdc13787b08087 0xf5401d869b172e 0x133427984cf078e) (w 0x12bc0618a430086 0x211c047803f10a6 0xee2d7851d0116 0x2cc60b88e10ee5))) (q (q (w 0x23345c387d9078e 0x12bc42688411486 0x22c011883f031a 0x20fa021c6b10a3a) (w 0xff2046c0230d06 0x29c2398143173a 0x24b462f40c38156 0x21c14e80c2825f)) (q (w 0x20f407c80648187 0x146c09680c3025e 0x16402f8d8f0d86 0x23427d83d707d6) (w 0x1ac4021899f0f62 0x149428f803b1092 0x20fc2578847031a 0x22c09c808f0046))))) (q (q (q (q (w 0x1fc401f88530a3a 0x1b0c0b78f4a8077 0x13f421c870319b6 0xfc42984af0076) (w 0x166a01dc08b011e 0x32427e86431c7e 0x20fc01d88510a3a 0xfc429808b0046)) (q (w 0x233423788488087 0x4ac521806584da 0x8c01d88510086 0x1474045803f10a6) (w 0x2ac0a280ae8187 0x30c04684fb00be 0x1d43d888231cae 0x211c2418ac700d2))) (q (q (w 0x32409681750086 0xfc42984af0a36 0x8c41f803b10a2 0x10e3f8851d0116) (w 0x22c257808d19e9 0x2c4c0598064811b 0x4e442080ef023a 0x120c563806f00e6)) (q (w 0x634257803b10a2 0xfc4298023107e 0x363c423808d1486 0x1474045808f0086) (w 0x119c38886f880cb 0x214c257806509f6 0x22c011803b007e 0x19604780431b1e)))) (q (q (q (w 0x70c51380ef1c7d 0x363c03284fd1562 0xfc42984af0086 0x10e28e808b011e) (w 0x31f45ca8c01056d 0x1124292851f031a 0x1b0c1138d8f108e 0x2144021869b0d6e)) (q (w 0x214c42688410076 0x1474045883f007e 0x211a01dc08f0046 0x10e01d87d10a52) (w 0x1b2c516866910a1 0x1bf41e3870307fa 0x347c29c8359099a 0x212406387d915be))) (q (q (w 0x147414886c30a36 0x20fc01d87d10302 0x2ac40778cdb0046 0x70c1eb84fd095e) (w 0xfc429808b0086 0x22e161877280cb 0x14ac291808d81a6 0x363c224811d0242)) (q (w 0x23c426884100ca 0x20fc01d87d10302 0x214c55880ef0046 0x10c27e84af007e) (w 0x10e2978a4a8077 0x9c432e406583fa 0x2dc412a8d48811f 0x36c6c040c38b4e))))))) (q (q (q (q (q (q (w 0x1c0435382fe8257 0x50e2258910825f 0x5be18a823d04c5 0x7f606d80271249) (w 0x13c4183422793f6 0x17d40f188f50bda 0x9be4e6811e84c7 0x2114148c0d90fb5)) (q (w 0x3640bf87b0853b 0x19fc65f82108637 0x174459c421192f2 0x13743498dc28873) (w 0x3dc725444b89c6 0x3dc38c446f81e2 0xd7438e44c381e2 0x9c418344c786ce))) (q (q (w 0x24e2138c1e71242 0x32c46c4315862a 0x32e35980c5062a 0xc7449c80c111b1) (w 0x16ac06586af0632 0x269a065c6b30572 0x8ac0e285c70492 0x7435985ab03ce)) (q (w 0xae473041e78196 0x924173431583ce 0x143635981c50b8e 0x143429ccaab0455) (w 0x32c0f385e9062a 0x32e15c85ab003a 0x6a0f3c6b318a1 0x1abc2588e9d1ce6)))) (q (q (q (w 0xfbc0318307063a 0x8ac35982b90bca 0x30e42d58bbb03ce 0x27dc1df43158c96) (w 0x330c3bf431d8b96 0x17ac0f5831d0392 0x16ac35980cb062a 0x72418e43159872)) (q (w 0x17a42f381eb0782 0x30e406586b30b56 0x192e0ec87908bcb 0x19de359831d0392) (w 0x71428684bd0b95 0x272437989410d5e 0x17ac0318271060e 0xae42d5867703d6))) (q (q (w 0x179461c80cb0d66 0x22ca18ac5e5062a 0x16ac065831d037e 0x8043bf431d8d66) (w 0x20744e585e90cea 0x4c0d281a7033a 0x32e2d580cb063a 0x32c18ec3ed11a1)) (q (w 0x2072065c5ab062a 0x17cc41c419d833a 0xc0a18ac0cb0be2 0x12f615c8a57022a) (w 0x24c417f837f1379 0xb0a25ec2b9097a 0x3ec69d84e10952 0x20a41eb8ddb0e8e))))) (q (q (q (q (w 0x3682286c175106a 0x1b5403784a90892 0x138479183ef0dae 0x3bc03188010242) (w 0xd641c883071b4a 0x9e441481750a1a 0x17cc15c85ab04fe 0x32c2f185e107ae)) (q (w 0x1bc77b4315862a 0x48408e84e11e46 0x28b41ac830701de 0xb1c4148175073a) (w 0x178c2f983d70572 0x17cc41683150196 0x1acc25e88270196 0x17c40ce85e30be6))) (q (q (w 0x110400a43158196 0x1acc4668a870a1e 0x134c29d8132897b 0x203428c8133879e) (w 0xf0408787230642 0x12bc58f86af097a 0x16ac18a83ed07d2 0x17c40ce86b30572)) (q (w 0x12bc09943158196 0x15b436441338a32 0x13ec28c8133003e 0xc5408787230642) (w 0x16ac15c84af0d5e 0x9b43c841338d66 0xb9c2208cbc84db 0x1acc46681c9150e)))) (q (q (q (w 0x11ac378808e8393 0x7ac27d85ef060e 0x3ac0e443218222 0x9b407181328393) (w 0x12bc35783210392 0x17c435982b90b56 0x37fa099c3150196 0xd144de81c99556)) (q (w 0x1acc15c8939138e 0xc5406585f1033a 0x7260e4822a84db 0x24c44e383218632) (w 0x32c2f8819d0572 0x1acc50880e3062a 0xc8417144418b56 0xae42d586af138e))) (q (q (w 0x32c2f8819d0d66 0xae40e44321862a 0xc5406585f1033a 0x19bc13c8d848393) (w 0xfe419186330cd6 0x137c27089410ab2 0x34ec69480fb1076 0x20e4414882d145e)) (q (w 0x32c2f8819d0be6 0xc8425286a50266 0x17cc41381c90612 0x71468141338196) (w 0xf3c09981c98d66 0xbfa099c26d0b56 0xae4111865d1282 0x17bc29c81eb033a)))))) (q (q (q (q (q (w 0x4cc075841303d6 0x32c2f8819d0572 0x7242088441062a 0x23a099c5ab079e) (w 0x20ea047c01b16d6 0xd6404786531232 0x17c42f986b30572 0x7ac2f786330266)) (q (w 0xbfc06583150b56 0x2aa2047c1eb0572 0x17c4047864b01d6 0x2a82047c4410196) (w 0x224c55340cb8222 0x482099c2b9138e 0x1a946238be1139a 0x2bac0a88ecb09a6))) (q (q (w 0x12542ca85930b12 0xe40e58447043a 0x3a7429a85cd1cca 0x3bc08884ff0d62) (w 0x16ac661801b011e 0x1fc04e80668393 0x19e29a8447092a 0x12bc27d86f70609)) (q (w 0x17bc32a806709fe 0x16ac2e6803903d6 0xe6661808f0d62 0xe2033c3351439) (w 0x192c0e4801b1d3a 0x8ac4a08d0e8073 0x17bc32a80390c56 0x192c00d81eb0b56)))) (q (q (q (w 0x3a742e24039833a 0x6ec73e822a80ff 0x2762f98ca51cda 0x2440a88595088d) (w 0x4dc31584271742 0x252415f894109a6 0x14d404e8a57060a 0x23c2d586b11d3a)) (q (w 0x6740f5801b00c6 0xfb427f864b0072 0x1fa01cc64b0072 0x14ec213407f8d62) (w 0x39143568f330996 0x67404786b11d3a 0xe632580390036 0x199422b850312ad))) (q (q (w 0xe6437286e304ae 0x1ae439c8431168e 0x36da04ec335120e 0x24ea0e4c52f0a6a) (w 0x10ac49541cb857e 0xe7c1cd86db04a6 0x33220f5cc6f16da 0x3646934223832a)) (q (w 0x35e4218890e84db 0x140c35c89070daa 0x237422b86b90dae 0xfd47ae43099232) (w 0x1a4c2d284e107ae 0x209a18ac5bb0b6e 0x1fe4438887b0bfe 0xc8e0688dd88643))))) (q (q (q (q (w 0x1fc435a8dd317fe 0xd6407c838f09aa 0xe661c088e30fea 0x3d4c220c6b50fe1) (w 0x1102223c3430976 0x2432220cf53066a 0x3c5a25ecabd1216 0x644407450d8932)) (q (w 0x1fe42208f548a1f 0x3c8c0288dea8a33 0x4046d888f705f2 0x160428f8c7a8a73) (w 0xbda2cac8f10afe 0x177a2ddc2f51c0e 0x334c38045e183ae 0xff22f1c6b70d1a))) (q (q (w 0x116c22786230796 0x2ab22f2c6050ede 0x17be21489790856 0x17942278db50e31) (w 0x137425384a91256 0x34c43cb891309c6 0x13763a4874b0e8e 0x179646e825f1225)) (q (w 0x3a32315ce770339 0x1c1c32c465d8be6 0x19d635a8f5a8cb3 0x290a341c6b51261) (w 0xd2c75e46c981d2 0x1bce0758a968de3 0x3482391c6c318e5 0x12d426c446d88da)))) (q (q (q (w 0xdbe257836e89b3 0x2eda3b8c56d1179 0x374c09947918c0a 0x40e75081028267) (w 0xe82084c0e90211 0x2d5c79443a180ea 0xfce40883f2901b 0x7aa405cea11015)) (q (w 0x99404f41eb96ae 0x1aa054c0b10152 0x3b1a035c19f1ad2 0x1b020cfc7030d86) (w 0x19fa132c1750672 0x250456648118c26 0x9f619c827c903b 0x210e1cc85191281))) (q (q (w 0x902449c94d130d 0x18cc68b489d9796 0x262413085e89167 0x123423842618d46) (w 0x1bfc4f485e8917b 0x238600a864a91a3 0x361464f852d12f1 0x1d143c1840f0d72)) (q (w 0x1aec28186d68f07 0x5c0878f4c9217 0x25ac13f86c0921f 0x5c03e491186ca) (w 0x1ae450a491d8022 0x198c22787909243 0x244c2bd8a5b04be 0xc2c17a492d91ba))))))))) (q (q (q (q (q (q (q (q (w 0x159c66d430d861a 0x24e60708c8e9263 0x166a49dc2c30e8d 0x184249fc48f0aca) (w 0x1134489445188a2 0x360c589444f889e 0x48460c8f23023a 0x1846294854902ee)) (q (w 0x250e12c825f0bbd 0x33e20080cf07fd 0x361a4a5cab91251 0xc4c34c494d8d46) (w 0x1c4c15980bb161a 0x8dc24487310e3a 0x169c6ea8b7b0056 0x302449182008627))) (q (q (w 0x175434c4923837e 0x248e2fb892292a3 0x1c6a16ece7505b9 0x29ec154435786ae) (w 0xec41d6823d0716 0x17c13a423d8702 0x17e2f881e90bda 0x14820f4c70516f1)) (q (w 0x2c4c38c87211aee 0xe2e34d8bf28553 0x24021d6c2b90605 0x3cc08e452186ee) (w 0xddc5a040f39006 0x92c22286308e37 0x188438a867e8497 0x241c09d8944888b)))) (q (q (q (w 0x151c28f850b0afe 0x142e2a385e48277 0x48415a80730e41 0x20f407c8b4109d6) (w 0x240642083590702 0x1bf435b8d370dad 0x21342a1840f1202 0x214415287051082)) (q (w 0x260423d84850f62 0x113401f88531982 0x8c02385830afe 0x11e1ee88e88047) (w 0x1d541618ea90801 0x240632287990f36 0x1aec30d842f12a5 0x251636b86db0d1a))) (q (q (w 0x100a4b4ccbf1ab5 0x13323e5c3c90f96 0x3c2c2cf496b87a2 0x1a7e34f894a92e3) (w 0x44a4a5c03f10a5 0xcec53149878022 0x196c4c48700931f 0x1e7c241892e8cb7)) (q (w 0x151c5c485130ede 0x213442086b90ba2 0x151c2bf85250a3e 0x23d24cfc85302ee) (w 0x38a40f185f51166 0x22ce411885103c6 0x17cc16e8a8f1a5d 0x34641d442dd8b56))))) (q (q (q (q (w 0x1f440c98e3b074a 0x21245388d4f064a 0x210442687f105ba 0x198442986b909ae) (w 0x22cc4238eab03c6 0xb764118853133e 0xe9607d855b1745 0xb74459c03f1089)) (q (w 0x12642cd42dd90a6 0x23d6227877a8b37 0x1bde65786f709f5 0x2b7c0c885371489) (w 0x2e64305884701a2 0x267e1928175108a 0xfb43ec80791c19 0xa043d8899f0dee))) (q (q (w 0x341cd839d04ee 0xb0435589490fe2 0x5d4428830506b2 0xc0c5728c57107e) (w 0x1f62140c1e305ba 0x17cc12281bb1c1e 0x1aac1608ae50502 0x1fc4181800d0d42)) (q (w 0x71a006c1e305ba 0xa5411f807b006e 0x39ec0dd820110ae 0x78c66185f300c6) (w 0xa4c5d5883e838f 0x10c4c88846848b 0x32bc26986530a3a 0x121c16e840107ae)))) (q (q (q (w 0x1fc400681c710a2 0x1aac0f1838111f2 0x20fc16e8ca30d5a 0x91410085f51756) (w 0x1e401b80330f62 0x3407781e300d2 0xa5444c87b0848b 0x2b8c0ff885104ee)) (q (w 0x340e3884903c6 0x20fa140c7f105ba 0x1f641608a831a6a 0x1a402a82450def) (w 0x3407781e30502 0x15437b424585ba 0xc52140c0ef00d2 0xd4a18ac8450c2a))) (q (q (w 0x3bc18a85d30222 0x1f64088831486a7 0xd4c41f8ca30582 0x6e41408ae310a2) (w 0x3bc0f18245035a 0xb7400681c71092 0x13c438041c78fe2 0xafc1158a470caa)) (q (w 0x250468886a70d56 0x78c16e87f1038e 0x195413a400d801a 0x9162948c82838f) (w 0x9d6115898912e5 0x1602006c00d1045 0xe24369428188ea 0xe74311825104ae)))))) (q (q (q (q (q (w 0x31bc49583671842 0xb763b78795172a 0xc5601f8a2f1089 0x14a419d81eb0b05) (w 0xec023884486a7 0x150c16e44f18afe 0x2bc42c1847b08ea 0x210442688450076)) (q (w 0x212c423818d09e2 0x212c4238047001a 0xbac78444f1801a 0x34425803b108a) (w 0x1a3461b8d728def 0xe7c36b86db04f2 0x1e3c784855e8f2b 0x10ba3ecc2790e96))) (q (q (w 0x1f64338866d08fa 0x1a3435d86cd186e 0x211406884da885f 0x21343a48ad309de) (w 0x31bc5b683671082 0x136e37b84f102ea 0xf5c52e81c31089 0x3d043b0880c89df)) (q (w 0x186c26d839d04f2 0x21343ca842f0da6 0x2db42b982eb1082 0x1bdc425817518de) (w 0xc54278853d09de 0x95c2ef442f801a 0x2dd425e44db84a2 0x113416e46cd8b4e)))) (q (q (q (w 0x1e5c3118eeb0b6a 0x31bc3a587a10d9a 0x1b36406876116da 0x19142af80fb1471) (w 0x1e8436684050812 0x2104426874b0f1e 0x10166378b6d0ae6 0x10264a184db0739)) (q (w 0x30b479d4405880a 0x21242d3890d142a 0x2104202842f0d62 0x212c0ba8c6f16da) (w 0x13c429e84ef0dee 0x178a202c00d062a 0x347c36b842f86b2 0x101429b87d115be))) (q (q (w 0x212c37b817509de 0x214c278853d001a 0x2dc0b14405862a 0xb0c2248097812e) (w 0x1c9c1f88bab00de 0x1024637880d0e92 0x5d408e8121172a 0x24c427980ef07ae)) (q (w 0xec60184fd0ace 0x344258841109a 0x1014278831510a6 0x58e2b8884a816f) (w 0x3ec2714315801a 0x2114202831489b7 0x129472840b7816e 0x12bc422800d1096))))) (q (q (q (q (w 0x10ac36940b7816e 0x214a18ac5250af6 0x15bc07781d118ae 0x344258a7f14be) (w 0x10162a480b7107e 0x20fc20280231089 0x13741084405816e 0x2a2c222863f06e2)) (q (w 0x169c4a9825d185a 0xe0462c4211957e 0x18cc0e8821110a6 0x21242d38953157e) (w 0x210442685f714ba 0x211c384800d1096 0x84605b883f080a 0x1b545e4868f05b5))) (q (q (w 0x1a2c07d86130492 0x1c8c5bf8511064a 0xa84108857d10a6 0x20fc384800d0fe2) (w 0x208c2028847016e 0x19216dc8b30423 0xe042b386ff0c9e 0x84442282db10a6)) (q (w 0x20fc20288470e12 0x7445414065816e 0x13bc31986a70bbe 0x212c1c086ff188e) (w 0x20fc2028847001a 0x345c4224211816e 0x34032803f15aa 0x159c0b1884480cb)))) (q (q (q (w 0x1c1c10841638a7a 0x211c032885302c6 0x3405b883f080a 0xd1c146823c801b) (w 0x17442340658e0e 0x20f442081010c22 0xd4a05bc847001a 0x8c4234163830e)) (q (w 0x15fa108c0b7108a 0x84441f818d0076 0x84605b8845108e 0x24ac07c8b69056d) (w 0x8442a18846847b 0x2104426847b047a 0x8441ad844d107a 0xec0c68c6f16da))) (q (q (w 0x211c41f80b7108a 0x21144238023001a 0x2b9c41f4023816e 0xa842fa81e8816f) (w 0x159c67288448423 0x8c006883d0a7a 0xb6e00686e8847b 0x8c2b384ef1219)) (q (w 0x3e413243479096 0x2b341ac8147828e 0x20f4420884d0fe2 0x8c2b38703001a) (w 0x15c0f94265907e 0x6ec100820903e7 0x21221adc2970bee 0x34132835b068e))))))) (q (q (q (q (q (q (w 0x99632886331046 0x211441e88591095 0x20fc1328347801a 0xd1e1a3883e84cb) (w 0x1a1c309803b0da5 0x1b143618de70a22 0xd1c2b386f90d6e 0x8c3f8870304ca)) (q (w 0x9964a5803b9046 0x40448c88791b61 0x994006883d108a 0x212c01d885306ca) (w 0xee006883f107a 0x20f41b2821f1165 0xec2fa800d107e 0x9dc6dd42659046))) (q (q (w 0x192428882db0d12 0x9944298703033e 0x20fc411803b0bea 0x3bf441e403b8046) (w 0x1f42132c84b001a 0x64c0ca811d0636 0x289407c82db82d2 0x3441e802309fa)) (q (w 0x4f40b0434790a6 0xf5c45e86d9012a 0x184c0b58ded1b62 0x1bfc34386b706b2) (w 0x15a43e88ac30df2 0xb3c02185370c9e 0xec38487f10a3a 0x3441e81010046)))) (q (q (q (w 0x15a416d859e812b 0x8c01d8709091a 0x9942ff8822827b 0x8c01d87090fe2) (w 0x1cec7298e06859f 0x363c38b84a7084a 0x360c3ad84e309be 0xb3c29e8563047a)) (q (w 0x21340908f231866 0x25409e80231082 0xec1a388450202 0xb3e006883d10a6) (w 0x363c34386291bc9 0x2f2c0cf86490a22 0x1fc4167816904ca 0x25409e80230e12))) (q (q (w 0xec1a388450202 0xee429800d107a 0x390204ac03f1415 0x25401d40fd81fa) (w 0x8a01dc00d107a 0x158c4ba4095910a 0x8c383819506c2 0x4f41d087b0827b)) (q (w 0x3441e88450202 0x21140808baa827b 0x4f441f800d107a 0xd842b180c8859f) (w 0x4f441f82cf0f62 0x326011803b10a2 0x13e409ec5370cf1 0x324011800d107a))))) (q (q (q (q (w 0xb3c29e8416859f 0xb3e422800d107a 0x6544ba880711cd 0x20fa16dc0230e0e) (w 0xb3e06482db059e 0x20f41b1817915b1 0x1ec401d8851001a 0x394c6a24179859e)) (q (w 0x34a46c183731866 0x484791875b09c6 0x2540858425047a 0x239c2cc81690a7a) (w 0x3244228841109a 0x20fc383800d107a 0x1b4a167c02302f2 0x103c1b9861b11fe))) (q (q (w 0x30cc38f87210e92 0x4847918d2901a6 0x7d40b48101023a 0x15a43e885a116ba) (w 0x147402185370892 0x5e441f8707059e 0x20f4420884d0192 0x21440118845001a)) (q (w 0x17cc46840c98076 0x285435188491046 0x9943298acf0df2 0x14742c880430b0a) (w 0x32442280230202 0x3441e803b10a2 0xc6c0ca80b68087 0x5a471f811d0fa2)))) (q (q (q (w 0x2de006883d0046 0xd8c0ba88190d81 0x2144422810102f3 0x2104006883d0076) (w 0x8c433642cf909a 0x361449586330daa 0xf6434784a71522 0xdcc1b681d107ae)) (q (w 0x138c26f842506b2 0x14f404a823d0eb6 0x20fc38382650b3e 0x21044268043059e) (w 0x40405b803b10a2 0x8c422800d107a 0x1d042dd404390a6 0x1bfc31989b9081e))) (q (q (w 0xd641ef83d9094e 0x3394271890309be 0x21445678841109a 0x3441e81010076) (w 0x1ec413d8ca0812b 0xd844dc866f045a 0x1b0c31986550456 0xd6437e86ff0d8a)) (q (w 0x20f4420884d0fe2 0xec4288023001a 0x8c406f423d88e6 0x1b54335867116de) (w 0xbd464982b31b0a 0x2104426823d05f2 0x17440808acf08e6 0x3441e885104ca)))))) (q (q (q (q (q (w 0xec02185930b12 0x214c42280c90046 0x30cc0398ece81bf 0x204c2008b690d2e) (w 0x4041ec860109c2 0x16ac1e382c4847b 0x1ec44248a950d62 0x16d41b08a150c26)) (q (w 0x8f406f85010a06 0x9942e88acf012a 0x10c23985930b12 0x210442280c90202) (w 0x2144011800d107a 0x25d2021c8530076 0x214c2b380b709fa 0x5e204ac0230086))) (q (q (w 0x3441e8841109a 0x1c1c41f803b10a2 0xee0118853012a 0x10c01d80ef1805) (w 0x16ea011c02310a6 0x8cc7b0403b856a 0x2442021c66b0cde 0xfc011409582ea)) (q (w 0x34532883c807f 0x3601f88450046 0xb0c08c830d0e8d 0x3e404a4023961a) (w 0x2562348d96807f 0x23c42c082310729 0xc7c5b0894715b6 0xdac0be839d112a)))) (q (q (q (w 0x3263f7800c816f 0x385a06fc36d1b71 0x12e441641798ad2 0x9964de800c847b) (w 0x2672162c0f90741 0xa7444642cf885a 0x20144de8a55001a 0x15a45de429d864a)) (q (w 0x17c40f342db8ac6 0x13f46df41e78b56 0xc7e36186fc8637 0xe7a18cc3190455) (w 0x9e45da4347831a 0x43c183435b9256 0x17cc4ae886d0582 0xd842ad886e86c3))) (q (q (w 0x1ae437086e306b2 0x354c32e86330ff2 0x2b2473c8b3c86c3 0x17cc2d5805900c6) (w 0x6ec74e8ca4872b 0x12cc50882750d86 0x16ac736839510da 0x1ac46a984670be6)) (q (w 0xd8443e43958cba 0x38e21b0c7f9072a 0x2454325439586e6 0x105e5358a40880b) (w 0x32234c53512d5 0x32043c444b99112 0x192a112c6b5044a 0x363226ec0e701c2))))) (q (q (q (q (w 0x14dc2ce44e1835a 0x3bb438044ef8326 0xbdc12c8e5489e3 0x280227cc2ad09aa) (w 0x1446662833f0a52 0x192a2afc5491315 0x20722b8c111021e 0xd5c74f457b8ace)) (q (w 0xd5e1bd88d9060a 0xc122bece3b1059 0x322c2c05700aa 0xa94795459196ca) (w 0x177e5e8800c8b27 0xb52300c6b1170d 0xcf433f8611846e 0x1b063e68b648cbb))) (q (q (w 0x4ec4bc83151259 0x1ae44838341065e 0x2f2c635413b8a52 0x2a0c5f783ab08b2) (w 0x1b662928bae8d9b 0x173a374c0db080d 0x1ce22e7c2d101aa 0x158c18f46f78d22)) (q (w 0x1c5e5f18336863f 0x2582391c4950b45 0xce43a54727878e 0x1bde37b82d08e77) (w 0x10123c7c19300c9 0xb5c64044058ae2 0x114e22987908f2b 0x38c173479784be)))) (q (q (q (w 0x14fc75747b1857a 0x1f3630a89ba8a7f 0x1f4600680e917f5 0x25aa3eccf5918c1) (w 0x138a16bc01505ae 0xd6a086c10d07be 0x1b6c5b686150c36 0x4478c47f184fe)) (q (w 0x201e3298cb68023 0x28ea38ac7151a85 0x202a406ca3d1ac6 0x259240cc5490216) (w 0x16ce30a86cb0b66 0x18aa411c0151da5 0xf043d3879d149a 0x3734413483d87ae))) (q (q (w 0x21bc19d87da907f 0x7c00d88e09083 0x1c8e0c88722908b 0x34d233cc4950cf1) (w 0x2594456484781f2 0x3a6074800c9093 0xb0a411c01b1045 0x354161484b81a6)) (q (w 0x5a44e1484d8242 0x214e0e88c8490a3 0x211242bc7451d4d 0x167461d886d8ac6) (w 0x125443648798e46 0x21b60ca85a30b3a 0x221619e8e130da9 0x1a6c4948df70d3d)))))))) (q (q (q (q (q (w 0x24e244cc5671113 0x5d441348b38a6e 0x1ebc4e68e5a917b 0x23861a6800c91a3) (w 0x132a406c80d0019 0x318a473c1c91d3a 0x20e2488c831078e 0x482494c831129e)) (q (w 0x3e42a1811d011a 0x14a44c58583089a 0x60c76b88351052 0x1b541598758811b) (w 0x3bc56782f509aa 0x24340e983d7166a 0x184c3138831155e 0x2f24116838f106a))) (q (q (w 0x20cc37e83590fda 0x1b0c37c8633086a 0x96c6a441d38e0a 0x3c8c6b082b304aa) (w 0x3e45a08b0d02c2 0x20d441485a702ee 0x9340a287ee82c3 0x1fb40b08831038a)) (q (w 0x49414d834f045a 0x146c3f68bc9001a 0x20cc37e8359096a 0x1b0c37c8633086a) (w 0x332c3e781d30e0a 0x1c1436186fd06b2 0x5540c789cc824b 0x5dc090811d01a2)))) (q (q (q (w 0x2f241a7809101f2 0x5420a2c8390fda 0x3bc57581531d92 0x1a1c31385fa82a3) (w 0x58622e83e91306 0x340a8824305c1 0x58427d80ef09aa 0x1bfc34d86a706b2)) (q (w 0x36dc32788fb0df2 0x8743828125028a 0x2f2414d87cf069e 0x26aa092c8390fda) (w 0x26ca0a2c51d08e6 0x54637c86870d6e 0x544327853b1b6d 0x1c1428e8839028a))) (q (q (w 0x20e43f68bc90536 0x4963e781250a66 0x5160c782a519e1 0x1a42c08473139a) (w 0x36dc0bb80f90242 0x49429e856d0ad6 0x356a092c7cf1072 0x13ac1cb8f230a3e)) (q (w 0x5460bb80f91302 0x5520b0cb290019 0x340c78089069a 0x35428e80d1139a) (w 0x5444c08f1f0242 0x20d4414817701f2 0x23409287cf084a 0x175c77541559076))))) (q (q (q (q (w 0x4246c285af0cd6 0xdb41b9834d0d6a 0x2c342dd89df001a 0x1d043b080b901aa) (w 0x63c207877302a2 0x273428e851f0a4a 0x474241898109d6 0x11240bb80f90242)) (q (w 0x49441a88291b6e 0x341c05741d38f9e 0x16ec14c83590ba2 0x1d0409680b9161a) (w 0x63c207851b02a2 0xe5c24d851d0a4a 0x20a44c084eb139a 0x19842b987ed106a))) (q (q (w 0x47436185010836 0x3e40bb812100d2 0x15ac25a87cf024a 0x20ec046815503a6) (w 0x2e60f880a6811b 0x20d44148d911ac9 0x1a3c1b98315024b 0x14fc271875b05ea)) (q (w 0x42c4818e9709be 0x236046882d0a92 0x1c840a8c4c3140d 0x5562a6840f0ee6) (w 0x12bc563807300de 0x2f440068549105a 0x140c29485250f9e 0x20a429e85750aee)))) (q (q (q (w 0x1b520e9c825106a 0x1a1c37d86130d6e 0x23541928a550ca2 0x1c143f685290f9e) (w 0x160441c8473054a 0x2e9c3d78177184e 0x74e41281d30702 0x20743d7834f11a9)) (q (w 0x20e4242853d0e0a 0x5dc4c085830afe 0x20940e983810fda 0xc9436089288487) (w 0x43c3bf8af509ca 0x236456082b90d6a 0xe043f68511001a 0x209412187cf02e2))) (w 0x17183a6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,17047003262),(4,32040223829836485148057604),(6,1474612),(8,12215050373),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,2150098844812863689661711319736329),(24,7674638256168252850309),(28,42374010715946587046437488984683856004),(29,10847144912741254455302),(30,2150098845719594974887376522051606),(31,4685981959758664966199),(33,279807698249605411214385856528),(35,6913007703),(39,56631425687559),(46,6510313559),(47,596759038545247553771170816135),(50,631421963886624946462603346077),(51,105563585749045),(53,594282855829226881257624019092),(54,62127104729095),(56,2211045120615058287353740191547438),(63,8707908163813708087502),(64,131956429430928),(69,32039854985043497655091209),(70,869287095515750455),(71,127008962437301),(73,918838238302544004),(74,15436669071),(75,44863351597376203923658941901215760390),(78,4685932398172464201781),(81,33852395074151213481426960),(82,1130525566757953671),(84,62871743399174749788635270),(91,4685950429615350104129),(92,72239811696543703319511174),(94,53331481591816),(97,17614360282423148789742580150055354372),(100,9408924951215812640820),(101,1040449723704950919),(102,8523374642),(103,1459221259547115524),(111,144296838723718670210980275740364159229956),(114,7181353014),(116,10537312308),(121,122406174453914507237548038),(122,1842020080779714564),(126,3691151367),(129,218259367059460),(130,47832917008403),(132,604183656060397776692957151389),(134,51682885427207),(146,27915694680841480600169751990952583174),(149,1769950940997263366),(151,9408911456361728368806),(152,4362584124),(153,9002875899716178198676),(154,12818243634),(157,2576128492272010149849650170331165),(158,8302034751047790207121),(161,56630687965263),(162,72845455400660107969831048),(163,477417848747573303),(164,69826572509246),(166,8892375584755768672420),(168,14647012061239996211204),(170,17614238573117500627372513737817767940),(175,8523726871),(176,7748515290158765678644),(177,3579073717151499558941),(178,9999482888),(179,423365306162085910),(183,105016045478050),(184,9408807857625903145014),(188,77380661380305079072579744),(189,85771571437601),(191,1946337297),(194,6509797393),(205,122603130593312),(206,1966243),(207,1148550411634614491),(208,9408924968811891458255),(209,990910128676315293),(213,123709890871459),(217,1315079681447600132),(218,1315106069726666756),(225,123709958054086),(227,77077544251975361669415054),(228,123709890871464),(229,860288146155643045),(230,314473646016356425058098823212),(231,794711),(233,9408708764685440884790),(235,1324087980348203014),(236,80273342496881),(243,1085494519158710445),(244,77077913376038258994585776),(245,227808171048175156737998290976),(246,277318517883936931955645480969),(247,105007051874326),(248,16040190086),(249,1035927981531652233),(250,62128581353501),(251,1085494519158989007),(252,126457663250599),(253,1031445275443699845),(254,30240126607365),(261,391851654716334102),(264,9408924972109620846761),(267,1769972931565568044),(271,8560329651539981877303),(273,77379554463065167384551569),(274,66498890018105934147010624),(275,30240126795781),(276,32040297616812779986280454),(277,102266259734690),(285,152464114416257645017047235912217445679108),(286,77077913294952573302997078),(288,77077913376038260135559344),(290,6510215197),(293,15906668685),(304,631425288912419899384035377314),(305,72846562322414615743881385),(306,869298643609600052),(307,1144046262788145329),(309,13825794191),(310,29139004432392),(311,92368640589844),(312,70126220964835477874401430),(313,262470492037476332790507184132),(314,631423172849414610433667858594),(318,4362444817),(320,53332622827552),(326,77378373722796522057474193),(328,963856087936049173),(332,869296994543485073),(334,7896075762191297069111),(339,14905541226988472623148),(340,1260136399559208892119734373530681077569470468),(347,262472608100391528860626722864),(353,218257487446025),(354,450577),(359,8187912261),(363,8043753306917111496837),(364,9445818456959042035872),(365,9408852910117939150934),(366,18611342131450266005122966177324736544),(367,103366241058964),(372,9408924972110828724393),(375,123314344747336098625716290),(377,8892402629996791210129),(381,8191322751510859112615),(388,314470623812604946517932359740),(390,33539064520726),(391,69521425955105635693084806),(392,572024229798355023),(393,17614360282423753547827318640745816070),(394,67076719624269),(395,9408852908469007302810),(396,1130507421997170850),(397,1153045214363574432),(398,8560329705974398378119),(399,1153061707440677054),(400,77077544396099341609861184),(401,9999458326),(404,18777495539307656041419178430911668230),(409,8523409190731657134287),(411,122106193763037305243082784),(417,53330676531260),(419,53330676514864),(425,29319771890905084386869277),(426,633899051710410190126558027938),(427,77378373722802019749822614),(429,148380726276937133354443399985792811409452),(432,571997516495687557605160697920),(439,1031448024155979924),(445,869299743725289634),(452,67627347927078),(453,138000857333908),(454,139650796011693),(457,62129789829199),(458,252559717614778690169397649412),(459,6510207008),(460,140200686117036),(464,180241),(466,8523636823),(470,100617462005910),(474,80273342496835),(475,1777731),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(486,1459221259950268420),(490,125358017388676),(498,100066766545042),(499,12027736550504854511622),(503,117661570228358),(504,126457663250566),(505,5172583969359294525661072386572422),(514,594281042293027106009832898692),(515,2150158270771006118239077111218180),(516,463909248888594464),(519,15053020595190753755202),(521,923326993851793540),(523,572019281996005446),(524,932334193106534532),(526,53331481591825),(527,986377388634980484),(528,55313042229331244914237510),(529,119860593524899),(531,98966516703367),(532,6241755206),(535,9408839344336025468991),(538,9408965510005369061569),(540,2555860939762476901350322098241602),(541,1098997070428741780),(544,10939277373),(546,69825767161901),(547,89616707756094),(549,10847149437785721061430),(551,8523489359),(552,8523472967),(553,33854018585800178959499308),(554,38387453479846891496267846),(556,9445818439365111021737),(557,69826572378191),(559,604183655912922902744521695364),(561,7637744768020833730696),(562,4685950429615349989405),(564,1013428677172691077),(566,9408807865323961368719),(567,32038969482774016138862596),(575,508960089374457885),(576,56631426015279),(580,10773353456489376153604),(590,4169324482717100138518),(591,8523620444),(592,125358822563987),(593,9445881510650816422063),(598,1787965338097467410),(604,9408969986661927780404),(605,53330676531253),(606,110621361578704934185582662),(609,218257487486980),(610,59927746158624),(611,1751958533525987372),(612,9445818439364976550033),(614,120960776175764),(618,34088551882774),(620,1013430327178879111),(621,6308945990),(622,131951932645510),(624,90719708962869),(626,125906229543045),(627,119687567288490561699856416),(629,3691249671),(630,508950742452011053),(631,9445746397715736567965),(632,77077802691065268636467366),(636,17614360195764928077464281604348329988),(643,441403896880578610),(644,3959857188),(645,69825498636335),(646,77380144799411771899355281),(647,77077913344508114605678737),(648,6509994013),(649,8523620432),(650,1787965338097434628),(651,91818885718148),(652,12886466723),(656,69825297047574),(659,508963389520404559),(668,391847256132943900),(680,8214690355266556165292224770646037),(687,6510272541),(695,824228557710172247),(696,1080982120351064196),(701,633902378027459205012183679138),(702,633893310087543782531386286166),(706,104465886683271),(710,8523358261),(711,8523726903),(712,77077913330981370321977396),(713,72846082603469412171366536),(714,262472608247911428357827690528),(717,72846082666534655126405265),(724,6509740049),(726,8191327264451435749459),(728,4021845122763840700453),(729,972858890956611644),(730,7248535643),(732,21103969166863673941035617451690704959),(733,10847144912743133528070),(734,262470492037476332791446781956),(736,9408924972111030304974),(737,2617507847),(740,1062977070777794724),(743,30225580730828577084637190),(745,118209782268051),(751,106115154288692),(752,88860106489280708592648198),(753,9408839381171007447110),(754,8523595823),(759,8523456582),(767,77077913371531361771659426),(768,1031445275376910484),(771,495452590638145545),(773,5839003668),(774,123616465476733269268643844),(775,508942496182009901),(776,490925348289355796),(779,32039153918684608174850087),(780,62129655357488),(785,13429734148748914294828),(789,127558852305022),(790,2150175605558333572395268149657604),(791,131957301805228),(792,130307430383788),(797,123709488013469),(798,572024230469533743),(801,123709958053911),(802,13503584177088541343790),(803,311994441502579288907440308268),(805,131951194325124),(812,1148541613930717359),(813,5172608729671458850694393765396642),(814,69822545502228),(815,2576145826152717039800105996664895),(826,12148039708),(827,594281345004146879235148103814),(828,68010268698602297154052241),(830,277331515939669825596911108140),(831,8523710524),(832,3557064733),(833,12617949331),(847,9039940546092263465166),(863,55528894136325),(867,9408924972660719100111),(868,86321663098932),(869,59380406452284),(870,5192928280799765103251850121330822),(871,1153061706366836926),(876,314470321470447075263718572076),(883,9003024536647769817245),(884,262470492037476332792856092678),(886,6174695484),(888,9002880402216092803241),(889,127558718234757),(891,486424497910882324),(903,56629412298759),(905,1751936540138848260),(906,17946728128607861300258957993456386094),(907,21103786607843360405955800022187941920),(908,1787965337157812228),(909,8523276338),(910,1751958533056086060),(911,1823994134176776196),(912,1842008532686258180),(913,77379554481080115515334801),(914,3691421725),(915,1098993767732191301),(916,3350799),(917,824256599484973119),(919,77077913394053208803508400),(921,3219749),(922,3252517),(924,67077457584181),(925,15089914069593136513070),(926,3252519),(928,3350823),(929,14646976032994075500562),(930,14352044320389790793794),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(936,2271773491464582780496249394085892),(937,3350833),(938,14499618272979467206722),(939,14794766178158820032578),(940,262462633392378466706752110620),(942,139649251729473),(944,3252549),(945,3318085),(947,103911097409604),(948,3252551),(949,3318087),(951,14942340130748496445506),(952,9445881502405955821775),(953,14610298737421724516418),(954,3318097),(955,3318109),(956,1040450275608289415),(957,2271892347914856037619194541916176),(958,80273342496875),(959,92368775725188),(960,1026900988382969956),(961,21103786607843057990042468324678778926),(963,633883637795466583818462560413),(964,864771401797632064),(966,1143994578694602878),(967,77077876451004021784985757),(968,33854018585804027250196524),(970,9002984000952319844485),(971,33854018585800179295141932),(974,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(981,15053034108739421585474),(982,657604719426961424),(984,1098981675319459987),(988,1040435979809554582),(994,7248240693),(997,6778626056),(998,62129185718340),(1000,106113879220276),(1004,262471701406067350285391675396),(1010,67076987822125),(1013,815249400767201437),(1016,2292174756309581874911115928371249),(1017,8117513254468970586246),(1019,6778396717),(1021,7248248891),(1022,7121303500047816253494),(1023,5756041750219114340405),(1024,67625804152854),(1025,1823994134915096582),(1027,9445881510652964102334),(1029,34156065568772145859969028),(1030,77380661164097658315481140),(1031,77077913344508114605703313),(1032,15905841212),(1033,5839044627),(1034,6912925715),(1035,9003024538847128731844),(1036,34156065568773795127681028),(1037,2150158270771006118243477641109550),(1038,77380661380303427321823394),(1039,16040058974),(1041,981900731069595794),(1045,2150098844208105591415719610859524),(1051,16107004001),(1054,4706091024053079385222146354610231),(1055,105564391833661),(1056,963875883843239997),(1057,140200551833772),(1058,131956026753228),(1059,4362526728),(1060,8412724166056936439844),(1061,1787965337896132617),(1062,14647012061239996235797),(1063,572024230267854903),(1064,10804977684),(1065,9408924972660920205351),(1067,262473514794756239832709087236),(1068,56630687834167),(1074,7248552027),(1078,5192928280498714375092293766488209),(1084,5192928280498714375092290679185553),(1088,77380144857964065217847501),(1090,67073766473773),(1092,77380661398322226495422679),(1094,32989040254996),(1095,12885778485),(1096,508966136890007569),(1097,77380144857964065150599365),(1098,69823350931488),(1100,77380661398322226696749271),(1102,631422266376505427030502285474),(1107,8892344072205176938656),(1113,1099002018633326739),(1118,12886278177),(1122,7248289851),(1126,1031445275376517253),(1128,92368641204294),(1130,77380144655278989489971345),(1131,56631157776466),(1132,104465887043734),(1133,7584096350),(1134,8523595838),(1135,8523595831),(1136,106115556941876),(1137,1148524020670759074),(1138,314470623664994976676175855620),(1139,604183958476455248320439894184),(1140,6510272582),(1141,1787984033016807494),(1142,463909248217432086),(1143,8523620407),(1144,53332622811168),(1145,14462706751190205644806),(1146,2576143350272638469041205465858064),(1147,47832447057940),(1148,134702926586022),(1150,66498963579883003948712076),(1151,67624126308374),(1152,20937612838342762561661904518285475858),(1153,51682885394454),(1154,47832917008437),(1155,8523579452),(1156,47834259308599),(1157,6376087612),(1158,60480052568134),(1159,69521425950599287018021011),(1160,1026929028211023975),(1161,8523726942),(1162,8523368657784918950023),(1163,67103352950414751847989380),(1164,8523726910),(1165,69825901322327),(1166,11275493513),(1167,69825297129527),(1168,69826572492892),(1169,72846230109861411978264738),(1170,30240126828564),(1171,1031424932129874068),(1173,262470492037476332793191841836),(1175,110621398517234025747955790),(1176,9408852906269715611783),(1177,104465886789779),(1178,125358352932996),(1179,8523751521),(1181,32038969451239472898392073),(1182,8781695141206178586793),(1183,68010194893611054184792209),(1184,1148522920622260386),(1185,56629546967087),(1186,279805582112943777846500212780),(1190,1130534363857469479),(1192,4501469469831491633191),(1193,60480052543575),(1194,9003029041897000100018),(1195,2271904730338006202848682145497134),(1196,13221101638),(1197,69823350833184),(1199,73753330478608783041462468),(1201,32989040255012),(1202,62129185456164),(1203,69825498636355),(1204,17946728093939495054625374286634860548),(1206,655427),(1207,34088551882790),(1208,633893310308972252761967747154),(1211,532373460936253588940776022109),(1212,8523710556),(1213,8892344059559316570269),(1214,9445602264932790042685),(1215,1080989267109191734),(1216,62128917282848),(1218,9445818464106941382829),(1219,100065692663941),(1220,1148555905367113890),(1221,6510329885),(1222,10133700616),(1223,508962289740161053),(1225,77380144857964065150337196),(1226,12684574812),(1227,2576168110887034298529875203817504),(1228,131407076188294),(1229,10133700628),(1232,60480052568151),(1234,69823350874141),(1235,1098981675453816996),(1238,2150175607069564678944537427623940),(1242,47832446959624),(1243,62128917102660),(1244,67077793497165),(1247,851279847053607069),(1248,105565935550637),(1249,3691249684),(1250,92370050818182),(1251,1098977826827509908),(1253,129757943210147),(1254,11275468809),(1255,5172635966768994041551097521520782),(1256,69825297104947),(1257,8523276326),(1258,62129185398829),(1259,62129789706317),(1261,14647106646730057334788),(1262,70126220757660545743331415),(1263,3691397158),(1264,1040437078246555702),(1265,9999482902),(1266,459414994439020564),(1267,4949465081598428824118705165451415),(1269,14942159954874275610630),(1270,30240126844950),(1271,1098997070428274781),(1272,1098997070427824149),(1273,139652338819167),(1274,391851654179504150),(1275,1044961022799282309),(1276,134702926586006),(1277,29139205685253),(1278,589329584920765330977520648340),(1279,62870636653085369849487502),(1281,50581561843732),(1282,824249995636416541),(1283,29139205799955),(1284,92369446510685),(1286,117659019255878),(1287,73752592509748489774080050),(1288,1126034062429315219),(1289,594278926303732231058777817224),(1292,67077793030189),(1295,73751559406503730701631636),(1296,69825498677280),(1297,62126769537041),(1300,35737685065760),(1301,1098997070764212372),(1302,4362469405),(1303,8523538497),(1304,2150175607069564678944540112306220),(1305,9445818464106941358256),(1306,7896062248094149165219),(1307,8523669591),(1308,495452589698629654),(1310,77380661164111952100982929),(1311,7583875089),(1312,572024230469492830),(1315,631419243840446821342454792354),(1316,486444289657118765),(1319,1013430327178879174),(1320,972895730301067411),(1321,9408965501208202059959),(1322,869298643609600157),(1324,815232903998644316),(1325,314470321470415540720478142508),(1328,6308945939),(1330,8523538487),(1332,77378373722804218773110941),(1334,77380144799408473029337248),(1335,77379554476576516559077533),(1336,67077793423420),(1337,69823804758733514997424190),(1339,12818833502),(1342,72846082535909922618753184),(1343,56631157776406),(1344,77378373745326065200660625),(1345,1148524020133937318),(1346,123709958054038),(1348,5172633490890096238072543470485671),(1349,8523538494),(1350,103366241058837),(1351,1044962122310688903),(1352,77380661366797577248817318),(1353,77380661335254237378371750),(1354,7583858705),(1356,9408852906269715120199),(1357,1085494519158849702),(1358,9445818439364506919072),(1359,77380661380311127124476073),(1361,125355601207437),(1362,60480052453414),(1367,60480052568102),(1368,9408852906269715611798),(1369,572019282331623472),(1370,824249999797502003),(1371,62129655119889),(1373,72846082459336082153635976),(1374,56631627399206),(1376,1148524020133961863),(1378,1153061708312854707),(1379,8191322758101015461896),(1381,819740898450972726),(1383,9445881505698315427862),(1384,17046528094),(1385,14942340133497879494722),(1387,139650191073343),(1389,8523595835),(1390,9002835366219214913669),(1392,56630687973398),(1395,4362526749),(1396,69825297096763),(1397,119859250946199),(1399,1148550411634647238),(1400,62128917282881),(1401,6493974569610130817105),(1402,1098981675319574661),(1403,59380406648868),(1404,62128917086216),(1405,32039854985043497655132164),(1406,4686022494356817854511),(1407,1787965339640979460),(1408,869298093987987519),(1409,69826371108911),(1410,53332488708128),(1411,262470492037476332792856182792),(1412,7121262956098378498064),(1414,4161200147),(1415,572010485097168925),(1416,463918594536169494),(1417,19949194611137382822494212),(1418,66498483964537087903039633),(1419,572019281996062758),(1420,99515802632259),(1421,9003002018649632841885),(1422,454917441991213061),(1423,896315842521899142),(1424,131949919002691),(1425,981897982156210240),(1429,508960090381459488),(1430,1148522920622260288),(1433,7584178256),(1437,1098993770953416725),(1440,4161200178),(1441,62129185767492),(1442,15301746755),(1443,876604),(1444,69826572492860),(1445,32644391618763516815966236),(1446,72543814187520866819375264),(1447,1783483730917580844),(1448,2147647505),(1449,66498890018103733714657428),(1450,68916889231285583149793437),(1451,876636),(1452,869299194304921649),(1453,6174507067),(1454,6174498845),(1455,69827176046639),(1456,69825296998447),(1462,6174548027),(1465,59380540940324),(1466,56631426277455),(1467,3691249672),(1469,59380540940356),(1471,9445881489759759950000),(1472,55531578957860),(1473,137455329755299),(1475,1098999269787467924),(1476,572024229395554336),(1478,69823350923296),(1479,490947890089598984),(1481,108312969494662),(1482,4362559520),(1483,6510116881),(1485,77078245412924138787963070),(1487,8523620414),(1491,6510329873),(1492,1148548761762906235),(1493,4362256401),(1496,7181475908),(1498,2271899778577775274351287710793772),(1503,262470492332655769768214151186),(1505,508962287794004021),(1506,1148548762098712766),(1507,122060220711062),(1508,9408924967160811716770),(1509,9408924972108614082722),(1510,6778568709),(1513,66498890018088340350468157),(1514,9003038047446651535492),(1515,131951059804241),(1517,8191327264458147283090),(1519,1026940575633998021),(1520,12886081569),(1523,62129185620016),(1524,53332622712861),(1525,1085473625552068770),(1527,12752183459),(1528,869287647754985608),(1532,99515802632220),(1537,140202833797270),(1539,15436906723),(1541,9003038047444571160708),(1542,66498484090639526938181777),(1543,9445881521099398168751),(1544,7895909078422180773920),(1546,436893149622231072),(1547,53331616104480),(1550,69521536635570077949935753),(1551,53331683303456),(1552,463926291318824992),(1553,292764215503224854),(1554,869295345343258793),(1555,62128917299232),(1556,35738289020960),(1557,7342659925882862485639),(1558,6778798157),(1559,4362526770),(1560,8486475169637499846790),(1561,47832446869511),(1562,130307430326404),(1563,62129319985231),(1564,127558852722851),(1566,12027736550504988786756),(1567,463924644199129120),(1568,1148550411634647206),(1569,17614360195764928077450771906454241284),(1570,56631426162767),(1572,990912327699570836),(1574,77380661294713593589498018),(1577,118761685827734),(1578,99517077823622),(1581,9408852905719624155286),(1583,77078245444448234050519202),(1584,262471701406067351385574752260),(1585,62129320009796),(1586,15089945617330784911409),(1587,139649251811423),(1588,450407795855368221),(1590,972895730301067399),(1591,50581897322528),(1592,633902376145341804362129260566),(1594,77380661308244735987212496),(1595,5839020087),(1596,6510329936),(1599,9224471039422762508469),(1600,1098999269854691461),(1603,77379554481079015601078406),(1604,29139205857302),(1605,35737819283488),(1606,9445881516150320775343),(1609,62127776063527),(1611,7584096323),(1613,7248584771),(1614,1712195),(1616,2150158270771006118244576951386156),(1619,4362526773),(1620,571992890495377430),(1621,9445881521099398504670),(1622,8892344074404938391697),(1623,72544330867513709645316279),(1624,5839020053),(1625,5839020054),(1628,9445881516150522241214),(1629,10847149439983603335174),(1630,131957301805245),(1631,59379735519302),(1634,3557179421),(1635,1157565304919687264),(1637,4161200181),(1638,67077793226822),(1639,77380144799411771631214737),(1640,77380144857964063606808745),(1642,423386197889835030),(1643,1153027619291398207),(1644,8523276341),(1645,999917878962176135),(1646,6174449693),(1647,35737685082148),(1649,53330676473904),(1650,51682885484599),(1651,72846340682231216505757705),(1654,3557007382),(1655,69826572509278),(1656,62871706577752443885592712),(1657,62128917299217),(1661,72845344589573134576918664),(1662,9408924972108949561510),(1663,69825498357789),(1664,67076383744045),(1666,50581092057133),(1669,1044962122512515238),(1674,69826371084375),(1675,8523726935),(1677,35736074240020),(1678,968374537145360519),(1679,35738288914461),(1681,1004372544080191591),(1682,69826371133527),(1684,745559),(1686,75566055071188231870718099),(1689,2150098843603384418177577369354246),(1692,1130537661654139028),(1693,5839003656),(1694,486444291267665941),(1695,8523358268),(1696,756691059061342340),(1698,30830043577577798159613956),(1699,8523620417),(1700,262463237744553761983627837444),(1701,1819483939358957574),(1703,4685981959761013784605),(1706,32038674285319895036256262),(1707,62129789739056),(1708,1008926177124515936),(1709,262470492037476332790507159556),(1710,53332153065540),(1715,77380661164108104280064160),(1717,262472305979671133941301526556),(1719,1144013267573112852),(1720,572024230469533775),(1721,4538408008819061309486),(1726,6308946002),(1727,8523538514),(1729,51682885427219),(1732,122105677222651654631161873),(1733,117661570228361),(1740,51682885427238),(1742,9003096601389706879145),(1743,11208220727),(1745,8892375604548789969060),(1747,121502545084448),(1748,8523358256),(1749,9445746397715199426717),(1750,17614137148686455198707750115234693166),(1751,391851654649405462),(1752,47833453936695),(1755,119860593524904),(1761,10847149439983603335191),(1762,59379802447925),(1763,67623992074276),(1764,633902378027490739008688488652),(1765,14905446628856040955950),(1766,92369446248509),(1767,50581561843748),(1770,56631627382820),(1771,9445881440274957778999),(1774,62129185521700),(1780,5838905373),(1782,5838708756),(1783,1031427681043259561),(1784,14462711280079942893574),(1788,77380661380311125580972207),(1790,423388948615282714),(1800,3800470679780835377161),(1802,14905541230839514800181),(1804,572024227247915055),(1805,6510190624),(1806,69827176570927),(1807,76775645027646455489609894),(1809,7181492294),(1811,7121294493398921978018),(1814,8892375605650314879142),(1815,7121298999746992775313),(1817,131407545245776),(1818,572024227046481959),(1819,279805279438672425981776543748),(1825,9408915964910768808070),(1828,72544293924463971663061140),(1832,6912925778),(1837,53331011706888),(1838,62569032400989367489888392),(1839,117661570228367),(1841,1076464776828543126),(1844,1463717712080592900),(1845,122105677222655503794348064),(1846,9408884439714383716527),(1847,4362240017),(1848,1130507972356915350),(1856,12282257558),(1857,1035947775090065607),(1858,32989308690452),(1859,8117414157133615865989),(1860,62127776047141),(1863,69822218338743175975985174),(1865,292763115857379348),(1866,252559717614778690169397624836),(1868,1026926276680384599),(1869,864791192536801334),(1870,125908712800453),(1872,6308945987),(1873,5838733319),(1874,43985028784149),(1880,69825095983126),(1882,262474118261451783627883208710),(1883,819740899927310389),(1884,631414104134708923506312609846),(1885,116011228913830),(1889,140204108898467),(1893,810733704968315012),(1894,5839003665),(1896,47833453879334),(1898,10773785803704884428804),(1899,53331481591837),(1900,463926293466570784),(1901,130299040931876),(1902,7674566190327676338225),(1903,436896996301971476),(1904,122105677222655503660146720),(1905,104465885978647),(1908,8855446067256540790816),(1909,1459221260218761286),(1911,1153061699252314167),(1912,15089733919008287145988),(1913,1842008535035191302),(1916,59380405968901),(1920,2292174748450641606618551853170694),(1921,60480052453383),(1922,4058747614811174461495),(1923,572013783363928119),(1926,10883876258658174255110),(1927,1946337288),(1928,5838708744),(1929,1080995317645107374),(1930,77077913376038257987870882),(1933,9408884439714182652111),(1934,7932987261437885997188),(1935,6509740052),(1936,279807394542320903619929587718),(1937,2147663877),(1938,56630687752199),(1939,2576128491667288936085707815362606),(1942,1148550411634647175),(1943,77379738971042150021128352),(1945,118761014583444),(1946,2292179711394285029385142635282476),(1947,77379554359468629844836509),(1951,51133398310982),(1953,269902968640626434001976442908),(1955,56631426146372),(1956,2150170653798176453410861072367660),(1957,1035951624051941510),(1959,126457864577158),(1970,67103316034428399917351046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719865 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1342121caf50019 0x20b212ac69b0d4a 0x2340e9817100ba 0x36c08f408d9076) (w 0x1fb4032417180e6 0x20bc0c986611076 0x1c1c6d54065811a 0x23441781931076)) (q (w 0x138c086812483a7 0x33946cc83731a52 0x36dc41684250216 0x14f42b185690ace) (w 0x234417883b03a6 0x1eba092c065104a 0x21e408581d38742 0x159c2c48587105a))) (q (q (w 0x20bc0c9883b0e0e 0x324c114425b811a 0x2c4411682b307be 0x238c5a08db105f2) (w 0x4b414c83b106b2 0x36dc36184b10a36 0xe843d78495091e 0x13bc27e882d0202)) (q (w 0x1c1c3f688350a6e 0x23441781931076 0x2094092825b08e6 0x1682032c66100ca) (w 0x20bc383856709fa 0x257a092c83b011a 0x18544a988310b4a 0x201c33688330bfa)))) (q (q (q (w 0x14d40e484bf0982 0x4b633085a10b3e 0x3ec2128f230fb1 0x15a46db816b1a52) (w 0x20d4414853d0ac6 0x96e046882f1076 0x20cc13b897d1289 0x7d45ae8807025a)) (q (w 0x1bfc28e81c90c66 0x1c1c414825b0b3e 0x20b403287cf1076 0x496046882f024a) (w 0x168c096c5690391 0x339441641f58b42 0x20bc41d853d0ace 0x1274011425b811a))) (q (q (w 0x23dc6d886d707f2 0x42c0b588ff0242 0x167c27e851d105a 0x20d4414825b0b42) (w 0x1f3c046882f0e0e 0x238c116835900ca 0x4941c088250fda 0x9dc1d840239076)) (q (w 0x1c1c37f86330cde 0x8c2c484731076 0x38da092c08d105e 0xbe4588810509d6) (w 0x3ec412816b1e46 0x20b409283590702 0x20bc41d882909fa 0x11cc03287cf011a))))) (q (q (q (q (w 0x200c3a441058046 0xbe41598c930092 0x3e45a089c30242 0xe04116882502d6) (w 0x20d4414835911c6 0x3ec1d041258fda 0x1ebc1a6c82d04b7 0x167443685670937)) (q (w 0x1c1c09286cf0392 0x1f3c330808d105e 0x414011847300ca 0x2a6441640239076) (w 0x5fc788840101de 0x1f3c41d89cd090e 0x8c0ca87af00ca 0xd32032c08d105e))) (q (q (w 0x1ebc032810589fa 0x2344178023032a 0x1ebc082882e8047 0x3c443e74065811a) (w 0xdf412481370296 0x34e2082c7ed11c6 0x32e437d81c90d36 0x1f40198037020a)) (q (w 0x2b4034891d00a6 0xbcc2f8824b0162 0x1c1c0cf8649113a 0x19415281950932) (w 0x1fb441d80231072 0x23441784fd105a 0x49629e84da820b 0xe0465c81c90b3e)))) (q (q (q (w 0x20cc1ee8dd7104a 0x19424c8195020a 0x20bc38384fd105a 0x8c41c883b011a) (w 0x32b409685a080cb 0x20bc3838499032a 0x8c41c883b011a 0x36dc2b1859c8047)) (q (w 0xb640fa848d0392 0x194011849a820b 0x4de07783a0825b 0x8c3d7812d1806) (w 0x20ec046882f00ca 0x196546800c8047 0x20ca046c8ef1049 0x4b641c80230292))) (q (q (w 0x1f20a5c49f0045 0x262a018c0af0062 0x1f601187cf0a9e 0x27fc05380591e9d) (w 0xc20fac095010e 0x144a018c0951e9e 0xc402c80af08e6 0x2344152807d031e)) (q (w 0xc601183d7012a 0xc441c854f082d 0xc601183d71066 0x24ba03ec9370045) (w 0x11d42ba87550f32 0x1ae428f807d0a26 0xc42e8814b0852 0xf5c41a88290046)))))) (q (q (q (q (q (w 0x1f62a780b68063 0x130c08e8167012d 0x25e039806f0586 0x1bc0d181550019) (w 0xff42008bcd078e 0x10a428e85751dd6 0x48401684c2816f 0x2dc04b83ff0246)) (q (w 0x1dcc15b87290ebe 0x10a40c6840f0e8a 0x20a41cb851f012f 0x2344050818d106a) (w 0x28241eb8031104e 0x350205bc3d7141a 0x2a8c055414b81ce 0x209416f808f138a))) (q (q (w 0x51c00686c9013e 0xc946e68335049e 0x7ac49582770722 0xfb45b68c6f056e) (w 0x1742a1882d07d2 0x15fc239847508f6 0x20a446880b70b06 0x209c0c683d7106a)) (q (w 0x11ec16e41558062 0x1f3c04b8af10b06 0x2840aa883306a6 0x20b40c6839711a2) (w 0x20a441a83d711d2 0x5562a18031104e 0x209c0c680b70afd 0x112a018c1550062)))) (q (q (q (w 0x18ec00640b787ba 0x51e1b1814682ab 0x209c41f833501d1 0x7ae16189fa82cf) (w 0x32125c5450501 0x147c2bf4281857a 0x159c305882c857b 0x1c0c0118599104e)) (q (w 0x2734136434d8dba 0x65a1a9ccad0f5e 0x1c0c1a681050932 0x7241c789a51076) (w 0x209a082c7cf01b2 0x7243e7810506a6 0xabc5a485ce820b 0xd3635c8a19065a))) (q (q (w 0x371a1a9c3dd1e0d 0x13141cf8739045e 0x11f4201422f8662 0x304558437d859e) (w 0x57468d40c1818a 0xcec0c081410736 0x5061a8800c818b 0x320aec1b70019)) (q (w 0xb9400641b785c2 0xb9646c800c85c3 0x32171c2e30019 0xd2c0064345868a) (w 0xb9e173800c8697 0x3b216fc2df0019 0x38c00640ed858e 0x3ae075800c81c7))))) (q (q (q (q (w 0x321a8c6b50019 0x6f400643918d66 0xae615c800c837b 0x3215dc2bb0019) (w 0x6fc00643498692 0x7160e2800c837f 0x32225c9a70019 0x2a74006449b937e)) (q (w 0x12fe4e3800c893b 0x32260ca1f0019 0x2d5400641a38346 0x1286250800c89a3) (w 0x3228dcc550019 0x2fe4006453f8fd6 0x15d658c800c8a8b 0x322bbc7f30019))) (q (q (w 0x2c7c0064587924e 0x173e1638d6e8b43 0x322fdca590019 0x37bc00645fd9c4e) (w 0x19be6b3800c8c77 0x32359ca7d0019 0x42400646b58de2 0x1b06379800c8213)) (q (w 0x32364c9770019 0xb1c76546758cea 0x1bce63f800c8de3 0x321aac3550019) (w 0xb1c22f46838d06 0x1ca6560800c88bf 0x323a2cc490019 0x19dc00641338266)))) (q (q (q (w 0x109e16384268cef 0x32272c4e50019 0xb1c035408f811e 0xb1e1d6800c80d7) (w 0x321c5c38b0019 0x89400643ad95ba 0x1d6e3d8800c844b 0x320f3c1e70019)) (q (w 0x2c6c006475f9246 0x1ec64e1885a801b 0x1f660c78c2f10dd 0x22a438488050af9) (w 0x9b603a826c8afb 0x22aa3f5c4990f76 0x14f416d82f3103e 0x1b540ca859f0c26))) (q (q (w 0x280c34887bb0a3a 0x1fac1488cc504da 0xb6e3ed833f0e12 0x18cc489823d1155) (w 0x184c2cf82f30a7a 0x1a443dd86d5032a 0xcfc3848cc504da 0xb6c29a84930fb6)) (q (w 0xd5211ec8a90afa 0xae441686b506f6 0x1c24402823d06a2 0x3e40bf423d9152) (w 0x6540c987bb0fb6 0x228216dc23d10b6 0x1554159843100e2 0x2d0436b875f0aba))))))) (q (q (q (q (q (q (w 0x1ae466c867f11be 0x93c1c182691156 0xecc1ac8325053a 0x201445282db0762) (w 0x8f442d870910fe 0x1c641688a90542 0x9a6299853b1089 0x16d41858b5f1035)) (q (w 0x246433f8d710cda 0xb6e35c89b91226 0xc2e2aa855d0cbd 0x2a242f643559372) (w 0x194c49e86a30d52 0x15f61f4856d1e36 0x16d636282bb0d5d 0xb9a2f6c32512c9))) (q (q (w 0x1cea1a4c2bb0692 0x14c4287465f8656 0x1c24111450f8ac6 0x14c630a82da8447) (w 0xacc0e6c6b90399 0x19fc4858f428ac7 0xe9c38046a9920e 0x15ac37c43a78df2)) (q (w 0x23c43b9473b8d86 0x1d7e06d81170e32 0x6442d983251d0d 0x1f543da853701ce) (w 0xd8467683a110e6 0x70c27e81e30ae2 0x1fe42ff8a8501de 0x2f7a1b0c5730642)))) (q (q (q (w 0xc5c35887b50cf2 0x31c45983a1099a 0x14dc4c389170182 0xd8442a87250faa) (w 0x12bc66d83330ff2 0x30654280ef09fa 0x4f42ce84990e19 0x33b43ea85370322)) (q (w 0x13f406083a10f6a 0x23f2060ca8501de 0x18cc0688263123a 0x2374489811f06b2) (w 0x64404480a900d2 0x33b41d087d50f6a 0x2a629e8b230926 0x1a8418bc72b11b9))) (q (q (w 0x159c43e853d0996 0xccc2b08b230a6a 0xc5a1b0c4af09fa 0xd841e883c10582) (w 0x245442a882703c6 0x1fe407780f909ee 0xccc2b08b230a7a 0x159c43e84af09fa)) (q (w 0x1c8c054870c862f 0x33b442a87d50ef2 0x21f41d087b519b2 0x158459185350ace) (w 0xc5c25784fd0666 0x1f5407783228153 0xd440aa8915099e 0x2c8c29a80a9044a))))) (q (q (q (q (w 0x12bc27e83330ac2 0x14d42978b228153 0x8940608826862f 0xccc0548cdb062e) (w 0x2dfa054c4af09fa 0x188a060c2a10e0a 0xcd436b87390862 0xc5e15582e0844b)) (q (w 0x1b6c35e86150011 0x291a191c6d71a0a 0x3e42d443618576 0x214414887d90f76) (w 0xeba2cec85b055a 0xab409a859d053a 0xd4435a429d90b6 0xeac1cc81350556))) (q (q (w 0x1c444f829d04ca 0x22a41508705100a 0x22a4328886f10b6 0x167616287ba853b) (w 0x116429e88e11821 0x19bc0b483990dfe 0x1ec222cc8050e0a 0x5741a582df01a2)) (q (w 0x5a4038889f08b2 0x22a440287050cde 0x188e2398c7888b3 0x19be37f853d0d12) (w 0x1e6a311c53d0c45 0xfec25e812115fe 0x2dcc0178c3f07ea 0x1b7443f85a716f6)))) (q (q (q (w 0x188c343861310b6 0x1bfc29e85811152 0xfd42fb88a087eb 0x19bc2fa88a302ee) (w 0x227c22c82ad026a 0x1c14150829d00e2 0x20b442d88a910de 0x295428887da853b)) (q (w 0x27ec26143f5900a 0x19445628c2487f7 0x20b406085fd07ea 0xa7411e8381113e) (w 0x22a44378705100a 0xb4434886d48183 0xa7619f87d2847b 0xfd607d80f910b5))) (q (q (w 0x116625984b11045 0x302311c0631855 0x303a337c8ab028e 0x38c17046798e0a) (w 0x1c362b882e48d7b 0x1782391c54911e1 0xc022f0cf031e1a 0x151c09d472b8556)) (q (w 0x1b543478d7c8277 0x2e543a4479b8466 0x3a8c12989eb0f36 0x604516833b0736) (w 0x1e6e5308829106a 0xec23d8c9cd1e21 0xd643d882a5032a 0x209c011870911ba)))))) (q (q (q (q (q (w 0x1f3c4c5882f0f36 0x9bc0b4859a854b 0x1d447a459b823a 0x13341e383ff07fa) (w 0xf5c2f7859b01a2 0x67c2b08a4f1076 0x15cc41488350a02 0x13f419981c90cc2)) (q (w 0x32a4412479b895e 0x209c41d83511e3a 0x1c0c26784cd08d2 0x166c2cc80d10e12) (w 0x3bc27e84af0fda 0x34423447b18926 0x43c45e877f023a 0x1ebc4128cad0ef2))) (q (q (w 0x159c41d83a10a42 0x1e6c6db87b10a7a 0x13f425783330392 0x39c082479b81de) (w 0x43c3bf846901d6 0x36dc29088250222 0x14f42b385651076 0x209a290c0ef09fa)) (q (w 0x7243e782231a36 0x9bc2cd8499027a 0x94c49d426f89fa 0x347c5168c6f0242) (w 0x209c28e818116da 0x1ebc1a88223099e 0x20d40bf80d301b2 0x13f425780d11052)))) (q (q (q (w 0x1f3c09e81d28447 0x3bc137848d0446 0x1ec46db41d389fa 0x74e29081d30392) (w 0x166c068869f099d 0x74c20d852f0ac2 0x13f425780ef0f36 0x229a111ca8503a7)) (q (w 0xdac41381050326 0x12bc267835111ba 0x74c601883b09fa 0x15846db81c90a7a) (w 0x1dfa137c2230aca 0xd6407380e10c46 0x336441288dd020a 0x13f4350835118a6))) (q (q (w 0x14f40e98c031076 0x41613782230aca 0x2d8411880f10ea1 0x22f46d48d3f023a) (w 0x27340378cad104e 0x19845e683ff00ea 0xf5c27b452195b6 0x132c41883c70a42)) (q (w 0x9bc068810511ce 0x14f42b285610392 0x74c601883b0446 0x1f3a082c4fd095e) (w 0x1dfc07780e719da 0x31b45288c530a36 0x197470e874883a7 0x3c4039871f0d72))))) (q (q (q (q (w 0x5ac676812301ee 0xfb42d0814b0f9e 0x74c1eb84171066 0x20d456d88df104a) (w 0x20e427e88290fda 0x52a0e9c0d1020a 0x4740b587cf19b6 0x12bc0e9853d0c86)) (q (w 0x266a0a5c0d109fa 0x20ec0118c03117a 0x1f3a0a5c0d10296 0xc9419f819516a6) (w 0x2f0c2d987af104e 0x1ac41e38831152a 0x52c26784cd06a2 0x20e427e84af0392))) (q (q (w 0x1ac448841c9820a 0x33ba0e9c4cf099a 0x4b435c863506aa 0x15cc41488350046) (w 0x1fc2096c8331072 0x20fc51686d70d76 0x1f3c4148835104e 0x74c28e8537025a)) (q (w 0x20cc22481051072 0x12bc27e81c90666 0x3ec0bf41058296 0x52e3818cb8825b) (w 0x2d3a0e4cecd0f5d 0x9fc3058d3b1096 0x28b441488351072 0x41441681810736)))) (q (q (q (w 0x3c1440a85e083a7 0x18cc324883307ba 0x28bc41d87030dfe 0x94c0e982a50a7a) (w 0x28b40c0839b06b2 0x20b441487cf107e 0x36da0e9c827020a 0x2734287819119f6)) (q (w 0x1d740a58d3b00d2 0x209c082882d04ee 0xe7a111c35903a6 0x88e4138223117a) (w 0x209c11188bd0735 0x7260c881c88447 0x216441281251039 0x5e42e0883307ba))) (q (q (w 0x4240e287ed0e06 0xb7c0e985370392 0xcd41a88167064a 0x41441688270446) (w 0x41441688270eba 0x6cc4b2883082cf 0x205406a8833011e 0x1d243a3871f0e6a)) (q (w 0x2094037825304fe 0x2e541cf839b1e46 0x182c0a38d3b01f6 0x20b44148835117a) (w 0x59c41c8827020a 0x23c40a883282cf 0x3c8c412806f1626 0x182c0a38d3b01f6)))))))) (q (q (q (q (q (q (q (w 0x209c4148835117a 0xc9419a83510212 0x4e429b81c902ce 0x414416882703a6) (w 0xd040b58d328213 0xcf40b88d4882cf 0xf7c0b387cf0bbe 0xde41b884a909b6)) (q (w 0x3ec6bf855b104a 0x20a441a8a651516 0x4240118105105a 0xf643c1895682cf) (w 0x156c1bc837109b6 0x2a2c6948a371a2e 0x1ae436b843102f3 0x15cc01181670cfe))) (q (q (w 0x20b408488351052 0x24dc4174105820a 0x34a44ab4109820a 0x20a441a83dd0212) (w 0x1ae418a850b1a4a 0x41441784510a8e 0x426082882f11d2 0x8c413818d0495)) (q (w 0x59e082882f0212 0x484025c04b0e41 0x103c07d84e31e46 0x29842bf88f10a3e) (w 0x209c0c68829106a 0x41441781090046 0x414417854902ce 0x1b5c1cb87aa8213)))) (q (q (q (w 0x6342ca83350e72 0x6d20b3c2530e96 0x36c06a88330186 0x1adc66f82d11736) (w 0x14f439a81670d22 0x20a441a85950e8e 0xe7c12983591076 0x63411784bb066a)) (q (w 0x30e0118827105e 0x6340618b95104d 0x4144178023104e 0x1d2c1bc8b9e8187) (w 0x2e242928167881e 0x20d428f88290d72 0x36c06a8514838b 0x1dcc0e2865d0393))) (q (q (w 0x20a436b85250a3e 0x20bc35c8b89106a 0x59a0e2c0c3020a 0x1ae45c48829106a) (w 0x59e19e8105105e 0x59a0e9c5410579 0x30c0e281d31c36 0x20bc0bb8105105e)) (q (w 0x153c56d4167820a 0x59c082882f0186 0x1b74633898a8187 0x14ec60641678046) (w 0x1f3c2ef808c838b 0x414417802302ce 0xf1c5cb40238186 0x20b4082882f0346))))) (q (q (q (q (w 0xc427d408d8212 0x25045cd41678222 0x233416f8c070282 0x1bcc0b3841f1726) (w 0x1054361856b1a5a 0x41441787ed0836 0x68c0748351095e 0xb820b3c109105a)) (q (w 0xae407483510082 0x106084882d0346 0x1fb40208f1d09f5 0x42441681a3095e) (w 0x106082882f0062 0x95c07b8aaf07cd 0x1da43a5812104a2 0x103c41883f90fee))) (q (q (w 0x147c04b82b70ee6 0x15fc47885811d3a 0xe5c020853d0ada 0x20b40d18167172a) (w 0x20940c680c30212 0x209c03e883b028e 0x20a4082882f0046 0x14fa020c0a1106a)) (q (w 0x193c01884710136 0x36dc41c856d0922 0x147429d853315e2 0x42441687ed0082) (w 0x30c0a388250572 0x8c413807d1076 0x20d44148105105e 0x4146d3882e8063)))) (q (q (q (w 0xc43d78485011a 0x8c413818d0186 0x2fa2018c105105e 0x1aec2c18163089a) (w 0x20fc020c5290dae 0x209c0c680310f9e 0x41441788290046 0xc61bc89188047)) (q (w 0x2362aa855d081d 0x18d43478d230b59 0x28611c8a48812f 0x8a061c38d0755) (w 0x6941734105850e 0x18cc23841098352 0xdd471a896e82cf 0x22d40c68a2883a7))) (q (q (w 0x161c011422390f6 0x1dcc3bd88ea84df 0x18fc2ab8454850f 0x6ec01142a5889e) (w 0x1ac46ce80228377 0x17dc01143418b56 0xdd64f886d686ab 0x28c21bcc63b0045)) (q (w 0x8a20bc595072e 0x17fc01141e383c6 0x94025444d8ace 0x17aa012c40307fa) (w 0x2242025c5e91c86 0x1441ff4451890e 0x12a62fa802288ab 0x8a0dec1bd0045)))))) (q (q (q (q (q (w 0x57401142098412 0x7960f280228997 0x8a287c6b50045 0x146e45681bf837e) (w 0x148634e86ab05c5 0x14ce3e988df0fd1 0x8a0ffc1ff0045 0x1a9c17141df83be)) (q (w 0x132c1cc45418d36 0x1656532885c8aaf 0x5ec3ee816d0f79 0x35cc2ac84de82db) (w 0x5ee36b86db0dda 0x22322cdc5fd0045 0x814011437586ea 0x3c6c3518434840b))) (q (q (w 0x10dc6ac85ad8ada 0x2f2c54f82110bea 0x1924382873b1012 0x253417c44378046) (w 0x36c429e83d7086a 0x42c1ac864919aa 0xe0442e8437113e 0x7a43678d588217)) (q (w 0x1b0c4048bcb1466 0x1c14324810b0df6 0x22c40a3410b8952 0x42c2e0c8711106) (w 0x7444fa45e190ba 0x4042f385e907ae 0x17fe1eb88528bfb 0x2f141ac8db105f2)))) (q (q (q (w 0x17f632481010bfa 0x35643778cd11085 0x15f4324856b04c6 0x112a131c5e10bea) (w 0x4c4192833502ba 0x4c662f8bc506b2 0x1a8c324880904c6 0x21c42f082e90d3a)) (q (w 0x2024098415d8216 0x42c43886a30c92 0x4942f082e90d3a 0x24f41eb815d113e) (w 0x8c32485f50bc2 0x4c614d824c824b 0x213c0aec4570f21 0x8a126c69113a2))) (q (q (w 0x8a131c2b91a3a 0x784011429b875a 0x18fc79386a883c3 0x1ae437188dd0c82) (w 0x230463188c885d3 0x14645f743ad91a6 0x15ac2b688448afb 0x2c241a78a3c8bc3)) (q (w 0xe843e987070f66 0x1fd407d8de9071a 0x108a1c6c85b0ffa 0x6aa2b0c5610aca) (w 0xbcc6678cad08d6 0x1d420141ab8e12 0x32b42cc87ad08e6 0x147422087890e12))))) (q (q (q (q (w 0x272c30986d30cfe 0xefc1e3856109fa 0x1e341e7864b0d72 0xfcc28c814a879f) (w 0x1ac476181c31d3a 0xefc2b384af09fa 0x69c3258c410c96 0x192c1aa83cf077e)) (q (w 0x1fd41ac8bee879f 0x1d43c68b7711ba 0x5a43d6853d0ace 0x1c2445381ab0b32) (w 0x6ae29a84fd0c96 0x34fa235c70318e9 0xefc0d587f90882 0x14d4235878d186a))) (q (q (w 0xf3c49a84fd07aa 0x29943d141ab8c96 0x1df42b98178879f 0x6ac3ce8425076a) (w 0x6a428c8a3482f3 0x11ae0d583bf034e 0x8c67e8eef0f49 0xfbc0d3846b0f46)) (q (w 0x1c0c0d5879d0822 0x192c1df81791042 0xf743198a3888d7 0x84415087a50d0e) (w 0x192c38180230202 0xe3c75c81ab0f3a 0x10f40bc882108d6 0x69c0d4821b0866)))) (q (q (q (w 0x5320bcc1ab077e 0x5e45c983d50bee 0x192c1df81a70046 0x84610180228357) (w 0xf52235c3550c95 0x20444e5456182f2 0xefc3fc844108d6 0x108a2b2c5610356)) (q (w 0x208428c814b1d86 0x6ac2b086b10aca 0x52e1df864b02f2 0x1eb40118ce707fd) (w 0x192c2f58b9707ae 0x69c5c983c7078a 0x12a40a587a7077e 0x1a40b241798c96))) (q (q (w 0x19d45f8838b0306 0x2b20b2c3511706 0x1444010818f013e 0xefc1108b9302ca) (w 0x10fc0a587a7095e 0x59632582a30822 0x1d540d5c90b0579 0x11041cf82850e9e)) (q (w 0x1e22110c18d1842 0x1df40ec822102ca 0x375411b83bf076a 0x3d1c49a8b7b0c3e) (w 0x2e5c3d683d50b4e 0x1e9c3c087a5078e 0x1e740bc80230296 0x34a47918c6082cb))))))) (q (q (q (q (q (q (w 0x8860bb80fb0a92 0x10946ae83b50efa 0xf540a587a7078e 0x1c3c390416582ca) (w 0xb9c06a80db0586 0x147c192840f0ee6 0xc444bc867f0a4a 0x235211bc0d10d72)) (q (w 0x11043c487050732 0xefc10d864b064a 0x15e402781208437 0x1dcc01287210586) (w 0x3d1c292851f081e 0x86c36a868d0db6 0x35406c80db0042 0x8dc4108b970f5a))) (q (q (w 0x1ac40bc87a50c26 0x6a40a587a702ca 0x1df41da83c71726 0xbc4090404f877e) (w 0x161c10187a300d2 0x9dc32280230bb6 0x63422383470902 0x23843b787f90f3e)) (q (w 0x147c34680211e8e 0x1b6c36a85290a4a 0x8dc02782e7064a 0x69c0d486130b7e) (w 0x5e43d280d10d62 0xefc0a587a702ca 0x1df41da83c71726 0xd544e5404f83b2)))) (q (q (q (w 0x594325804f02f3 0x184c0bc404f877e 0x280c10d878d12f2 0xefc5cb87ad0c96) (w 0x144401083c702ca 0x100a0bcc14b0f4e 0x80c03481230af2 0x5e401185f70546)) (q (w 0x1eb40d38b930c96 0xf1c0b283bf172e 0x19d20bcc14b0f4e 0x110436d41a98a52) (w 0x5342e387f90c26 0x8c35881a70bee 0xf1432581790352 0x1e9c0b283bf1726))) (q (q (w 0x270a027c04f0296 0xd443ad414b82ee 0x59607382d6829b 0x320bcc4990b25) (w 0x125c0a2400d86a2 0x6a61c18678828b 0x243a101c18f0519 0x193402f421b896e)) (q (w 0x8de381857a80bf 0x19f2146c6050c8d 0x5d464542d78c06 0xd1e02786c885e3) (w 0x255a1dfc19d0ced 0x180c5da43d58c0a 0x108e0c888788823 0x119221fc3350ded))))) (q (q (q (q (w 0x1ae470c44418a22 0x11960bb8722888f 0xd6a152c3e30549 0xc642a042338466) (w 0xc66353869b097e 0x8a149c2930045 0xa5c0114295852a 0x6e60dc8022852f)) (q (w 0x8a14fc29f0045 0x17cc01142a18542 0xa8e151802286b7 0x8a145c28b0045) (w 0x1e401142898512 0x1de03b802280f3 0x8a0edc1db0045 0x70401141dd83ba))) (q (q (w 0x80610080228383 0x2402011c2070045 0xf469f42078c0a 0xd9407c81751b52) (w 0xe7401e839a87c7 0xe761aa85c4807b 0xdbc27e86e701d9 0x147c582436f8d62)) (q (w 0xe440df85ca896f 0x15860898c5a8a33 0x163c3d14237846e 0x179c3c681e30c66) (w 0xf143d28aef0bd6 0x159623583c10c96 0x1b842a7836f0f4d 0x11ac28c86b90786)))) (q (q (q (w 0x1b622bcc3c5009e 0x19fc4bc8d59067a 0xdc403f861306de 0x107c20983c3076a) (w 0x13c23585190832 0xdc62bc8565078a 0x14f42b2c3c10385 0xdc45cf88dd0f4e)) (q (w 0x15e6150802286e3 0x3442bf851d0c01 0x5dc27d89c30a7a 0x1e8c2b08d590226) (w 0x107c20983c3009e 0xb0a209c3c10832 0x48c08e856181e2 0x147c3b984d301a2))) (q (q (w 0xe5c2bf88f10a3a 0xed43be81770d62 0x1ce22bdc3c3009e 0x20743c486731752) (w 0x184c31388431792 0x15ec209853d00fe 0x107c32583710f1a 0x13c23585190832)) (q (w 0x6ec6d1407f878a 0x13c1b8878d046e 0x11ac1e183c10c96 0x17aa03fc07f0f4e) (w 0x190457e423783c6 0xd5435885ca86e3 0x106656282fe8827 0x107e6e78b3b05a9)))))) (q (q (q (q (q (w 0x1b5428e8691141d 0x6b42e686130db6 0x146220fc6b1083e 0xf042f3446b86aa) (w 0xf1432586490c56 0x78c182457b8f1a 0x1df41da8afa8b0f 0x11d460a84008b27)) (q (w 0x2f416681ab0b26 0x2f60d881230242 0xb3416181ab09cd 0x16fe3be83b501aa) (w 0x164a2f3c5430b25 0x4742f3857f0a3e 0x6c42df83970bcf 0x1b442db40bd817a))) (q (q (w 0x6c616982d50d2a 0x35456382c309cd 0x160428f853d0362 0x12bc3be83b50b06) (w 0x482273ce1b017a 0x36c06a82c30b26 0x147c0d885938ee6 0x386c05e877d076a)) (q (w 0x164a05ec4e708ea 0x179a2c9c77d076a 0x15fc2a185930d7e 0x386c2738475017a) (w 0x104c0d2807e817b 0x13c32580bd0f02 0x76c52a407f878a 0x1fe0bb807e817b)))) (q (q (q (w 0x104e32584a90af5 0x2ac444c86e708bd 0x139e27e84af0e06 0x107c2738d3f0f19) (w 0x12bc1e2804f0c96 0x139e19a807f0f4e 0xcd42738d3f0825 0x1d45c782d489cf)) (q (w 0x1a2c3d680d108e6 0xa842548cad099a 0x241c33f851d0c26 0x192c27387890e12) (w 0x12bc27e836f0f02 0xdbe03f87a7009e 0x237403a87970801 0x14f43d684731226))) (q (q (w 0x64c2778cad0b46 0xcf419680210a6e 0x1c240ec836f067e 0x174432584e70f12) (w 0xdbe03f87a709fa 0x10d427786f104a9 0xdbc3c685671562 0x1c2427e84af009e)) (q (w 0x1fc3d384e70f12 0xfcc0e142558c96 0xdbe27e84af0ace 0x36419f851d1405) (w 0x13c0768021099a 0x3b603f87a709fa 0x3a0c3d6813709ed 0x29bc65688a70b46))))) (q (q (q (q (w 0x95407685370326 0x13f427387890e12 0x192c257807f0f4e 0x3b619a8a0280ff) (w 0x4de03f860b0f39 0x1a2434383550c61 0x5e405881f1010e 0x1eb40a282a10932)) (q (w 0x840b4817300d2 0x3ec6f4811d023e 0x192c09b87890e12 0x318209bc07f0f3a) (w 0x136c34983d9185a 0x1eb4286853d09be 0xed407d8d290742 0x1fc3ce864b0efa))) (q (q (w 0x1c2406d81798f02 0x4dc06c80210c96 0x19ec4b887a484ab 0x69c2e585cd1536) (w 0x134c25283c3034a 0x64c64382550d62 0xf14027864b0e12 0x84068807f0f3a)) (q (w 0x1e920d2c13701b2 0xf0c46b81a71536 0x13c325841f094a 0x1fc3ce8335078a) (w 0x321c2cf853d02f2 0x4dc06c802101b6 0x5e603f81a50f12 0x69e0c88ecd0f59)))) (q (q (q (w 0x8ec3e28b8f0a11 0x1d40c4827d0f02 0x126422c87ad083e 0xed4239848d0926) (w 0x13c32581d90efa 0x4dc06a80db078a 0x1e740d28789066a 0xba404e418980fe)) (q (w 0x241c33f8431054e 0x1ac41ce423b866a 0x154411d87e50f02 0x241c33f86130862) (w 0x5e4381878d0d72 0x1e2419a81a70312 0x4dc06c8021034a 0x13c325877d076a))) (q (q (w 0x1fc3ce8573078a 0x4dc29b87fe826f 0x1e7209bc07f0f3a 0x4dc3d3807f00ba) (w 0x8840bb839680bb 0xed402e852502f3 0x1e9c03f879d0efa 0xd64172405d826e)) (q (w 0x159c3c686b90dca 0xf0a03fc05d0a7a 0x1e8c03f84fb1d02 0x3a041e0407f96ee) (w 0x1e8c09080ef00fe 0x15f42b2407f96ee 0x4dc0a387a2826f 0x4de3be83b50f12))))))))) (q (q (q (q (q (q (q (q (w 0x2c422188e10125 0x1c240ca859f0766 0x1264034805d026e 0x1fc03a87ad0546) (w 0x65435940938c96 0xd641b58bef0f12 0x1e3446f88dd0f46 0x1eb4049853d0ace)) (q (w 0x1fc02e864b00ea 0x1eb447084c880ff 0x192c0b581730042 0x192c384807f00ba) (w 0xacc12e824c8043 0x1e22049c2f505f2 0x8603f802102ea 0xc9419d854505c5))) (q (q (w 0x51c3d182b906a2 0x1b5c02e83b50efa 0x51c3d186f30d6e 0xd1c1e2877d076a) (w 0x1e9c257805d06a2 0x1adc36b407f8042 0x12bc1a883c50de6 0x17401087a7068e)) (q (w 0x1b5c29e8ace826f 0x4dc3d1857f01f2 0x127c3c6870502ee 0x17401087a7068e) (w 0x4de325807f0f12 0x34427d81090781 0x15fc07c811d0a7a 0x12bc1a887a30226)))) (q (q (q (w 0x843d3834702ee 0x42609b832500ba 0x42415c83810d99 0x1e343828137064a) (w 0x1e9c1a3864b093e 0x1fc3c4805d0042 0x8dc61c83c08043 0x192c2548021078a)) (q (w 0x1e7420983cf00ff 0x2dd421c41098042 0x242427186df094e 0x254c1ee81011b5e) (w 0x18343d041378b4e 0xf7421c84bd094e 0x5fc06e4189902a 0x103c39680f5023e))) (q (q (w 0x15bc48d877b0eae 0x38442008c450312 0x30b45e681370f46 0x1df41da83dd102a) (w 0x1e942d3805d03b2 0x376010879d0212 0xd9442787e50125 0x3743c040938d72)) (q (w 0x13c1e2805d08d6 0x64455d404f8c96 0x351206ec0830546 0x14602883dd02e2) (w 0x36c08f802705a5 0x3d60dd8210804f 0x8601a85d30041 0x1a1201ac35105cd))))) (q (q (q (q (w 0xa2c115410986aa 0x78c5414137852e 0x69e2578816834b 0xdec1f780630f71) (w 0x1d9406741d9846e 0x93631b83928477 0x1dcc3b284771dd5 0x1cc03782c30e42)) (q (w 0xbd414c8b0084ab 0x2b213ec2ab0576 0xeaa029c0b100a6 0x27b2145c3a90b2e) (w 0x1a4c08089090baa 0xa0c30d86188533 0x1c743c5874d0a5a 0xd6c2e342a78e96))) (q (q (w 0x6b4173c6b10b56 0x240c013810285d3 0x28642f2874701f6 0x2b6c36e8ad10d72) (w 0x1aac53940278ab6 0x3bc182830306b2 0x40e2ad81e31d1e 0x1424168802b0369)) (q (w 0x1ccc10b832d055e 0x85e0e082008057 0x27217cc52f1089 0x394185409d86d6) (w 0x52467789b906ee 0xc12185c6b90c6a 0x183a1a3c1e10222 0x2a443a43318662)))) (q (q (q (w 0x35415882d28727 0xed61c083b0873b 0x27da1e0c10b10e1 0x7061ad85ab0382) (w 0x28aa1e1c3810e19 0x25c34c43c587a6 0xf3e2578c30812f 0xc1418181cb0045)) (q (w 0x1d042ad80b68397 0xf7448d85ef081e 0xbac15288b11106 0x40c45743f38b2a) (w 0x24921f9c59507e6 0x3a12016c02f005a 0x33346504413865a 0x78c1ad8d0a883f))) (q (q (w 0x10e623e8d6a886b 0x24620e5c1cb0409 0xb0a1b4c3690c82 0x12047a44443902a) (w 0x296c371890d1226 0x22ba22cc6b90b4e 0x22d445b8871086e 0xe0439582d0886f)) (q (w 0x6a40ed8e70894b 0x129406c87dd14aa 0x12961c083251012 0x1b0c2b684e902c9) (w 0x1f7452a81a9191a 0x43c08887a719da 0xe0440484a501de 0x3b6a088c8090b36)))))) (q (q (q (q (q (w 0xe2c4568687035a 0xb143de8355092e 0x35644e18a3301a2 0x19442b5856d02d6) (w 0x2f245f587dd0352 0xd2c1a288e104ca 0x217408588af1012 0x6bc45643458222)) (q (w 0x28cc1b683551886 0x1b0c2b68d591996 0xe0c0d48651191a 0x1f7452a824f051e) (w 0x1c944b180d501b6 0x21741a2888d055a 0x22c444183250222 0x42e08588af1012))) (q (q (w 0xd6446a83a10f79 0xab466287dd09aa 0xa841d5411181f2 0x132c03289c28353) (w 0xeac064839902d2 0x19608888090542 0xe0415c87290d99 0x21741c081a88223)) (q (w 0x2f1a032c10b00ca 0xe041a3410b87e2 0x8ac26582088353 0x1a220d7c1dd00ae) (w 0x802147c64f0ee2 0x1a9c28743458996 0x15b41d38bc91112 0x10621a3c0c90c9e)))) (q (q (q (w 0xb7a1c1c65103b6 0x1f221c5c3ab0aae 0x38b220cc7e904da 0x2e224bc4a903be) (w 0x1a2a05cc00f00f2 0x12961aa8627052e 0x13261aa81bf0b91 0xc3e2b38931061d)) (q (w 0x2f3420081430311 0x169c1ee8e11185a 0x3a7431284c88287 0x13262f888808313) (w 0x1924120898504c1 0x1954149822a8483 0x1bf437f83af0d8a 0x134e0ca880c84c3))) (q (q (w 0x3cbc32c8319074d 0xc3c49884670b42 0x159c25784fd0386 0x1bfc233830e874f) (w 0x159c25784fd0386 0x133c21d82f889bf 0xc7c42242f98b42 0x162c799431f900e)) (q (w 0xa4c08a83b1084e 0xafc11586fd14a6 0x1e3c18286a70582 0x6740f181a50946) (w 0x1f8208ac381063e 0x64c3c344278e4a 0x139e1d087c08947 0x80203dc1dd00f5))))) (q (q (q (q (w 0x5402741af835e 0x123400ac01f0036 0xa840f48a330037 0x7e324819f0952) (w 0x29b418d82d90029 0x16140ff41dd89fa 0xb660de82e083d3 0xc6e0f0807703fd)) (q (w 0x13de237871f1cd5 0x118a286c3d70851 0x31942074463810e 0x2e542a182b70a1f) (w 0x14be6138e1b072e 0x15462d785f90421 0x17e2118c23109d9 0x13b60ff8023037e))) (q (q (w 0xf22abc0690241 0xbac001836301f2 0x2944cc84f2807b 0x29637e86ff0d4a) (w 0x105a282c5050a0d 0x141e1cd8253172a 0x3b6401545659c36 0x94c142874f0eaa)) (q (w 0x12ec514822f0356 0x21720d5c18d066a 0x5d401e457b828e 0x22404c8844807b) (w 0x21122bec053015e 0x123e2be8495091e 0x12d41f88d2d1ec9 0x105620d84150d86)))) (q (q (q (w 0x47413f807308dd 0x5d41cd839f0246 0x11bc2568746892b 0x12d61de8cba895b) (w 0x8bc06a80db0959 0x5d424a835d06ce 0x18e465f8714895b 0x268429385a70c2a)) (q (w 0x1bc3a8458b87ba 0xb14178821300e6 0xbac0018147108e 0x185c4864213961a) (w 0x1adc3198225155e 0x131c37e86ff0f26 0x28a41cd825306b2 0x89619a8175172a))) (q (q (w 0x81a178c25d1aa9 0x34a451c84090ab2 0xf7407d817509b6 0x7544764409902a) (w 0x442083c3e1020e 0xd6466541118b36 0xb40fe8af883ab 0x386c06a89ac805b)) (q (w 0x52c0838c27072e 0x3cd2016c02d02ee 0x7f628f85250da2 0x307a088c7050221) (w 0x7440ff447988f2 0xbf40b781fe898f 0x164e14f8e2e85fb 0x8e2c980bd0045))))))) (q (q (q (q (q (q (w 0x47205ec59b06f1 0x3cda2cac2d11dc6 0x165e0c983b1020a 0x2494209833d0011) (w 0x275c6b54009911a 0x37c0a5459f8a0a 0x11fa06fc2ad1682 0x18c0e5447f8306)) (q (w 0xd6c685804b151e 0x1eea0e5c1e30b56 0x16b400a45a3853e 0x16b632487050e76) (w 0x16de0d286a714a5 0x16b22dfc03d10b9 0x1c1432484a91466 0xa5423145ad8542))) (q (q (w 0x1534292850e88c7 0x160c1cf835d0a06 0x5f42418343184e 0x4346c18d448a1f) (w 0x24142a48d9906e6 0x1b61ef806c821b 0x3c8c09080d50729 0x52c66580f913be)) (q (w 0x17441cac2ad02ee 0x5d4256839a87bf 0x9dc5794549866a 0x32f22e4c66d0cd6) (w 0x4dc1a245cd887a 0x78c17f83851282 0x317a1a2c4a90572 0x175610c83871cc6)))) (q (q (q (w 0xc043808f1305f5 0xbee35385d5060a 0x25522dac5b50455 0x386c20b45d58576) (w 0x17ae2928b2a8bcf 0xbda0bcc46502f1 0x19205ac2b5016a 0x8e436940658e0a)) (q (w 0xcb45ad42398dae 0xd761ae841688cb 0x1c0c0cf84c90029 0x3bc0f744c98c92) (w 0x7be25780a509ea 0x130c27d850d0ee5 0x26345e344f581de 0x7b2286c3d707f2))) (q (q (w 0x1e432541ed80ea 0x8c40fe45f180ee 0xc430850f172a 0x6342418af1106e) (w 0x219a0fec837007a 0x20dc0fe8231807a 0x17ce45885be83fb 0xc01641fd83fa)) (q (w 0x21ec42a887510ee 0x25422fac1fd10e2 0xb0c05a80bb056a 0x13d43b989c3159e) (w 0x68c1e38c1707fa 0x17d470d85290faa 0x140c28e8ac700e6 0x12bc61389810a7a))))) (q (q (q (q (w 0x21d443b87110006 0x21c443d848310aa 0x7f4438817703fa 0x1c7c6e5882a8177) (w 0x48c07b80f100e6 0x15220fece93023a 0x325c26b82eb01ca 0x17de30a82548beb)) (q (w 0x3442a285290189 0xd441318c4d097e 0x892062c5f50572 0x12fc6264225845e) (w 0xae41a880e90beb 0xe5c0b187e7044a 0x31444b88c7096e 0xbac072819d0e22))) (q (q (w 0x3160c680bb09ae 0x4ca0b1c18d0335 0xd4400680e909d2 0x231c5f481ab0fce) (w 0x121428e8163112e 0x14f447885810afe 0x394257818d018a 0x3605d84d705d6)) (q (w 0x3a4c08e80f109ed 0x3441928494818b 0x313426584bf0896 0x1c442a482b906a2) (w 0x135c17580e5033a 0x3445a88830176 0x3dc03980c482c7 0x4ca062c11d0246)))) (q (q (q (w 0x1254077833b0a8a 0x10ea0cdc351023a 0x66c068813309d2 0x5d42a4835104c6) (w 0x220c45a81630bc2 0xbac07284af001a 0x17d2006c4d70176 0x34406a82b906a2)) (q (w 0x1cc16184f5023a 0x11e425b8773158e 0x1c440bb89811c36 0xbac072819d095e) (w 0x120c43584d70176 0x2ee006887110f6 0x2ec29e81771dd1 0x1592006c00d10e2))) (q (q (w 0xc05dca29045e 0xcec0204163866a 0x63444781628083 0x13ea0cdc88f0b7e) (w 0x8420cec1f900c2 0x105a0d5c1bf06aa 0x2e5470d8c210fee 0x1dc0ce81aa844b)) (q (w 0x68c2578e9d082a 0x1b541eb842e8877 0x105c32f84711852 0x189c115824f0136) (w 0x10ec32784910212 0x217c11981bf0692 0xf1c5cb87b3044a 0xb7413b851d0346)))))) (q (q (q (q (q (w 0x2e54074840f056e 0x1f4c70d8397096e 0x198426b80e510c2 0xc0c6804106a2) (w 0x84a084c03d0137 0x854107821386c6 0x34330809b0212 0x22c42bd409b8336)) (q (w 0x13a04dc0030136 0x4e00e80130032 0x196a00cc29b0ae1 0x4c14981050732) (w 0x7e402c84ec803b 0x154276410987e2 0x66e08484fb033a 0xa7c6ab808102cd))) (q (q (w 0x16c02a84ed04ee 0x12bc1f584fb00c2 0x4c38383a680c3 0x166c12183c28103) (w 0x152442a41678572 0x2fa112c00303f3 0x24ac06a84ab0252 0xcd4196887509f2)) (q (w 0x1adc6668a1906ea 0xd6412c87010d36 0x89415684d513da 0x112460180ef02e2) (w 0x119c447800307ae 0x13f4257830f0386 0x8c443d40bf801a 0x2fe44780bf0253)))) (q (q (q (w 0x39c0fd85b30f7d 0x12b2112c537027a 0x5d41cd8c890fae 0xcd45d58225066a) (w 0x1f5409e87b4844b 0x13f41128ced0742 0x1f9a112c88f01de 0x2eac67687c7027a)) (q (w 0x2fc2b8822510f6 0x70c22e8c0301de 0x3427e84af061e 0xd435d8994817f) (w 0x2cc14081bf04aa 0x1f34008811317aa 0xff41ff847d16ae 0x133c28e8a2b078e))) (q (q (w 0x6400184af09fa 0x232c094422586a2 0xd442d08019044a 0x24c40e183d7017e) (w 0x12bc0068c0309fa 0x3bc478f40bf8026 0x17ac25b84f5081e 0x11e420080291302)) (q (w 0x217424189b702ee 0xc25784d701ca 0x4a60c78a128053 0x139c3de87c30059) (w 0xc01480f9058a 0x164094804507ae 0xb202cc09507e2 0x1c9421387dd0fc6))))) (q (q (q (q (w 0x1f4a094c0030052 0x396a112c85d0a22 0x164094423380ea 0x1661eb83f1008a) (w 0x4842f580d504e5 0x5dc78f84b708f2 0x39442e812982e2 0x9ce077800309ae)) (q (w 0x284a14dc8370251 0x2c5216ec05b00aa 0x44c42280e1018e 0x1ef40c782dd082a) (w 0x9a4001829b058a 0x16427d80ef04e6 0x38625780bf003a 0x894392829b0fb9))) (q (q (w 0x16427d80ef01c2 0x2fc00e8003095e 0xe5c70d8d5a80b3 0x5dc0b880d5096e) (w 0x38607c81070296 0x232c45a88c710ce 0x16600180590537 0x2604563807309e9)) (q (w 0x12bc0bb8129096e 0x39442e82dd8906 0xd26224800309ae 0x1124001883705b9) (w 0xe9e4e7870086eb 0x13ec236846703ea 0x21c1d341f58026 0x1542be80a708c2)))) (q (q (q (w 0x29e009841b00b6 0x1a342f185d70b3d 0x2cc27c8d05110a 0x63c0fa80a70226) (w 0xdb43de81d1053e 0xb144ef817106b2 0x22bc3ee80f91996 0xc25783751162)) (q (w 0xd2439282ad0892 0xc14d80bf00b2 0x13bc67687d280b3 0x13f438380ef03de) (w 0x16605f80591806 0x1ef42fc85f10045 0x9a407383a1119a 0x3940948ced0fba))) (q (q (w 0xedc00984d705d6 0x42c32584f301de 0x12bc10d801d07e2 0x2fc02c81a90702) (w 0x17c40418e5c8047 0x325c16e40a7853e 0x135c02c82eb01ca 0xc02085c0230892)) (q (w 0x1ef20f7c01305f6 0x33b41d087dd014e 0x15c407780230216 0x2fc1c081ef021e) (w 0x386c045402380b2 0x35425b83970242 0x225c45a8f1f02ee 0x135c17580e50046)))))))) (q (q (q (q (q (q (w 0x2fc1c081ef01de 0x7bc087836f00b2 0x2fc02c83810352 0x2cc012814a8047) (w 0x58408987d3078e 0x4240cd84fb0aee 0x2fc01184af003a 0x160c294851d0006)) (q (w 0xf4c325401d82ee 0x318c01287df0166 0x1f4c3f083c70296 0x74030857702c2) (w 0x11e4207851d0a52 0x5dc25b85eb0b06 0x2fc0118081095e 0x7641b84830006))) (q (q (w 0x2122012c3990e01 0xb8419281ad037e 0xd4407182810d06 0xf5c1f284fa80b3) (w 0x17c427681d111da 0xb143de829f00b2 0x74457885d01f2 0x2fc0118081095e)) (q (w 0x1860098166803b 0xb0c27681d10169 0x1f1c3b98069053e 0xe5c25b8e1b0242) (w 0x5dc07c82c50296 0x22d443380a79196 0x1840018081003a 0x7605f802306a2)))) (q (q (q (w 0x219a011c1870081 0x106447800303f2 0xc02083df0039 0x1042df88708083) (w 0x1bc0144041911e 0x9cc27d83d70802 0xa625788670906 0x3a7430084e10b95)) (q (w 0x744278408186b6 0x3bc26a89ed06b2 0x12bc32983e909f6 0x17441ca8028817f) (w 0x36b2014c01d0006 0x34407e41099ad6 0x28640e282290217 0x42428086bb108a))) (q (q (w 0x10c52a847708fa 0x63c38086330caa 0xdb44ef87bd06b2 0x17441628ccb06e6) (w 0xab445888b5071e 0x2fc00987250fba 0x42c0e24043803a 0x277c3de8229031e)) (q (w 0x22c41628ccb06e6 0x1f14192810b855a 0x2114456861514e2 0x1adc36180811432) (w 0x9a4021869b0d46 0x217405f87250fba 0xc2e88029116a 0x2a2014c01d0082))))) (q (q (q (q (w 0x135c07280030a92 0x10a429185f68083 0x47c501823d0562 0x1f4c14e80d9198a) (w 0x394020870709de 0x3bc00184d710ce 0x13f40e183d71806 0x2a2020c029003a)) (q (w 0x104014801d194e 0x279c21985988087 0x1bf418f869b0a6a 0x13541ac80430e0e) (w 0x13f419981c30082 0x300c077801d095e 0x1fa014c0130052 0x13ec18383ed0582))) (q (q (w 0xffa020c1e30ae2 0x2d1428740438586 0xcd41ac80410382 0x39400e84af0976) (w 0x20601484d705d6 0x21ac0bb847905b9 0x135c17580e50102 0x8bc2f340818052)) (q (w 0x63425d8253172a 0x20444b887b0446 0xa426b82eb01ca 0x2fe2a488708103) (w 0x39404088b51106 0x20626b802905d6 0x9dc089c06903fd 0x9a40b6812082c3)))) (q (q (q (w 0x17c40198037170e 0xa4c0dc81ff00d2 0x194c32a80ef04ea 0x4bc18288f90d56) (w 0xe040d280410ba6 0x740f184af0102 0x1522019c0130052 0x2e43804037968a)) (q (w 0x20c0c8835904ee 0x1f1c1cd839f0d36 0x1f9c5d581750f2a 0x78c5028335006e) (w 0x3bc26b82eb01ca 0x15c42db80a90382 0xcc27e83331806 0xa6257801d0052))) (q (q (w 0x20dc11880030a5d 0x3c02019c1750be6 0xec16140378652 0x2b1c27587730e7a) (w 0x11e425b80f90bd6 0xee24184af02ee 0x215443d887710e2 0xc00e85d10066)) (q (w 0x68c1f389588067 0x14a43b987d30ed2 0x11e44c085eb0a3a 0x135c0728003096e) (w 0x174402281770906 0x14a42bb87d28083 0x5dc02085830a3a 0x106257885d0906)))))) (q (q (q (w 0x7441b85d10075 0x7941f683608077 0x15dc26582e30a42 0x1f4447080e904d2) (w 0x2060098351095e 0x132c2a086530049 0x1f4447080e90102 0x22b2012c029003a)) (q (w 0xb8c0df832514e2 0x16ec155869105c2 0x3440698f0d0107 0x5ac07c811d09d6) (w 0x1744020803b0fba 0x74014800306a2 0x22a01dc033004a 0x34c23a847b0a86))) (w 0x52c09085830afe 0x1f9c0bb80f90a52 0xec46588b510ce 0x9601980250006)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1491011),(2,17047003262),(4,32040223816329534690721796),(6,9408920467961311584448),(8,12215050373),(9,163),(10,14631420108),(12,73753330402022295575101492),(13,1085491219885859020),(14,1148549861811667159),(15,9445881516150925041857),(16,7932924201697455186054),(17,53330743664669),(18,9408920464662642483382),(19,69826572378165),(20,1148549861274738741),(21,14499618278475347378220),(22,34156065577780992973135925),(24,8523726895),(26,846774597487591476),(27,2292174748450641606618552054554630),(28,42374010715946587046437488984683856004),(30,7114072119),(31,4685981959758664966199),(33,1787967539537002514),(35,6913007703),(37,77077581330138584218648710),(39,9798992004),(40,215423027704163261301594963986),(41,7674638256168252833927),(44,1008887138219720756),(46,80273342496821),(47,72846304058972241673969799),(48,77078024092522701171122228),(50,9408924968261799911520),(51,105563585749045),(53,594282855829226870262306340917),(54,62128245579783),(56,1013427576855461974),(59,9731907719),(60,9731907717),(61,788221753675554948),(62,572015433302425665),(63,1040432129035518084),(64,631421964108084967185384185908),(65,400212609496521288592572724260767617171462),(69,32039854985043497655091209),(70,15053115179580162408514),(71,127008962437172),(73,38387527302859678928003094),(74,15436669071),(75,534855081420111061080647417906),(77,5172583969057284454200448715604033),(78,572013232198787125),(80,55529901105197),(81,33852395074151213481426960),(82,77380661330763833635692734),(83,594280739212558042070021234740),(90,30239120072723),(91,1324114921604702262),(93,32040113185411286344048672),(94,1031430429822173236),(95,67706929957108576703496245),(96,1148535560240545856),(97,77380624270623806024188077),(98,34156065411130213701779476),(100,9408924951215812640820),(101,1040449723704950919),(102,8523374642),(103,1459221259547115524),(110,8892344039765556920453),(111,2150190462954056196874644654227460),(112,3911173667718787686453),(113,10000425012),(114,7181353014),(116,10537312308),(117,10000310324),(118,50581897388052),(121,122406174453914507237548038),(122,8560320671284534231176),(126,3691151367),(129,127005874970711),(130,12953460911),(131,6912663559),(132,144295676136037333445750340847532746588188),(133,304927066143523418146072491162651182145580),(134,30831187460372798764392452),(136,9408924951217221943348),(137,96768164659209),(138,633902377990592743960758116405),(146,1148550411634606176),(148,4169441595549603504150),(149,1769950940997263366),(150,5838708753),(151,9408911456361728368806),(152,72846488364282292471103628),(153,9002875899714097807412),(154,12818243634),(155,132503634845858),(157,314468810091766577252920623133),(158,8302034751047790207121),(160,103915459944500),(161,38085295852459622738182198),(162,8892253987565024190600),(163,58278545989687),(164,69826572509246),(165,6510010388),(166,103365100068916),(168,14647012061239996211204),(170,123709487816756),(174,33854018585813373099032620),(175,8523726871),(176,91270471360521),(177,6715092277721454518304),(178,981903479848280197),(183,105016045478050),(184,3556950021),(188,58280626544706),(189,34155548996872292234805270),(191,1946337297),(194,6509797393),(196,8892362087703265255476),(206,69521425950599287017889927),(207,1148550411634614491),(208,9408924968811891458255),(209,990910128676118580),(210,1148544911525994674),(211,1099002018902237380),(212,1148536115432972423),(213,8892362064610836152372),(215,70124560519167617329586228),(216,454914693212176404),(217,1315079681447600132),(218,1315106069726666756),(219,1098981675118133300),(221,15369347237),(222,11074052148),(223,15369281588),(224,15504023685),(225,123709958054086),(226,7564011834922329342097),(227,77077544251975361669415054),(228,1787965339506835477),(229,1148544913942167735),(230,38387195144353520189653036),(231,794711),(233,572024226576769071),(234,12818243637),(235,1324087980348203014),(236,4706091024657542326580500145471650),(237,12282355879),(238,1153054010859249824),(239,15503581351),(240,12282290311),(241,15503646887),(243,1085494519158644788),(244,7010587003509603074183),(245,14647012061239996203013),(246,33852358140129020014116873),(248,16040190086),(249,1035927981531652233),(251,1085494519158989007),(252,58035154465310067101450293),(253,1031445275443699845),(254,32038969482768518715015188),(255,96768164659336),(256,127555161342116),(257,9445602261083559796881),(258,127554490237064),(259,2555860942179922658157416654684178),(260,127555161325704),(261,391851654716334102),(264,1044931881714614408),(265,504438896286162988),(267,1044961019443855493),(271,8560329651539981877303),(272,3911146640624270803010),(274,1008906382558543925),(275,30240126795781),(276,32040297616812779986280454),(277,102266259734690),(279,35737685041184),(281,6510133265),(283,1044962122311188663),(284,8188035117),(285,1837523628246237188),(286,59377654865940),(288,5192928283823850728894325843427490),(289,1098981675117879348),(290,6510215197),(293,53332153065504),(294,62129655570511),(298,2292174758727433505135374113062921),(301,712721),(304,5192928277778520478883451067711648),(305,118209782014004),(306,869298643609600052),(307,1144046262788145329),(308,131956228079773),(309,13825794191),(310,3557007377),(311,125906363514932),(312,70126220964835477874401430),(314,631423172849414610433667858594),(318,3914970573064951588295377695440918),(320,12013690932),(323,18611342124023834695230299157373141008),(324,11879702673),(325,8302012220404061929648),(326,38085258954455229361668140),(327,633902378027490730761478856880),(328,963856087936049173),(329,12953460909),(330,11879686289),(331,16174686381),(332,463925193283657781),(335,12953460881),(336,16174817457),(337,16174686353),(338,69825901289551),(339,153825244066549941621821125237436668149776),(340,1260136399559208892119734373530681077569470468),(347,262472608100391528860626722864),(348,12282388532),(349,12550823988),(350,53332622925856),(353,218257487446025),(354,450577),(355,100616455241780),(359,8187912261),(363,33853944789819433645621292),(364,1098976175546474548),(365,4685981961960507129922),(367,103365100077108),(368,1098976176620339252),(369,1098981675118002228),(370,104465886789684),(371,129757876101284),(372,129757876101157),(375,123314344747336098625716290),(376,33551602465288054177587206),(377,8892402629996791210129),(380,40546322206883117945708538252428886068),(382,57733181580107307937882248),(388,314470623812604946517932359740),(389,4685981958111410962498),(390,33539064520726),(391,77077507516135194125549774),(392,572024229798355023),(393,17614360282423753547827318640745816070),(394,67076719624269),(395,1098968478964416563),(396,1130499174854459444),(397,824255499839086727),(398,8560329705974398378119),(399,77380661375804778315612350),(400,77077544396099341609861184),(401,2292174756308474957667905302732804),(408,508942496181952557),(409,8523409190731657134287),(411,122106193763037305243082784),(416,132506655170733),(417,53330676531260),(418,9408924972107942871092),(419,42540468476322859249022893731790209076),(421,106115557072948),(422,4685981937767962550278),(424,2007092),(425,69825901289527),(426,16175145189),(427,77378373722802019749822614),(429,15638257893),(430,2150175601326724264376036529373216),(436,69825901109295),(440,572024229798363183),(444,125906699345972),(445,869299743725289634),(446,67077793226760),(449,9445881516148173234351),(452,67627347927078),(453,77380661164111953040408628),(454,68009973429086182422528053),(456,16443547700),(457,1013428126544085056),(458,459420492735373365),(459,6510207008),(460,140200686117036),(462,3557064723),(464,180241),(466,8523636823),(470,9372026979814160187460),(474,9445881489759424348320),(475,1777731),(479,72544109497576520995094580),(480,9408924972110693793856),(482,9003042551046614450309),(486,1459221259950268420),(487,1035946675980648582),(490,277332120254960645426268094510),(497,572015431222042679),(503,117661570228358),(505,123153825923159),(506,14362787863),(509,14647012061239996243976),(514,594281042293027106009832898692),(515,2150158270771006118239077111218180),(516,4649083966363760345153),(519,15053020595190753755202),(520,277331515718263861816842534956),(521,3959857172),(524,1144000076923781173),(526,53331481591825),(527,166076572553016702877616332017121783824428),(528,55313042229331244914237510),(529,633902377990565719615758114961),(531,1035913683047735349),(532,6241755206),(538,127008962560183),(539,67707778565886061436469312),(540,2292174757518618429041630098505756),(543,59377990410260),(544,572015433302655005),(545,1787985682753929225),(546,69825767161901),(547,69823350931503),(549,1098981675453677620),(550,9408924972110761877666),(551,8523489359),(552,62129655259153),(553,33854018585800178959499308),(554,37386012655623),(556,2576128494085657147204922440630316),(557,69826572378191),(559,604183655912922889550046462005),(561,7637731257222756966536),(562,6174498869),(564,1013428677172691077),(565,1085493419445878836),(567,32038969482774016138862596),(572,62128917176352),(575,62128917159965),(576,56631426015279),(580,10773353456489376153604),(583,4868335443787030466444542472159367),(587,132506655146159),(589,851275997957562420),(590,9445818439363969941556),(591,8523620444),(592,125358822285364),(593,633893309312767016789217656989),(594,1153054011127627949),(596,16175145191),(602,10847149424590239219718),(603,6510305312),(604,9408969986661927780404),(605,53330676531253),(606,110621361578704934185582662),(608,73751559406502079957729332),(609,218257487486980),(610,59927746158624),(611,96768030212135),(612,9408924972111030395086),(613,11611185204),(614,120960776175764),(616,68916889231285581740482612),(617,77380661308229888955785268),(618,34088551882774),(620,1013430327178879111),(621,6308945990),(622,131951932645510),(623,9445881510103208353982),(624,90719708962869),(626,125906027847732),(627,126453501706262),(629,3691249671),(630,8855473080063044419636),(636,17614360195764928077464281604348329988),(642,53882311630898),(643,2150175601326724264374387463258144),(644,3959857188),(645,69825498636335),(646,999917320212635680),(648,6509994013),(649,8523620432),(650,1787965338097434628),(651,91818885718148),(652,1044961022799544372),(653,1008897032951955508),(659,508963389520404559),(664,4685981961960372871234),(665,1144014371379986460),(668,391847256132943900),(671,801736402056486964),(676,508965036438855733),(680,72544035471876461765394533),(683,9194176534),(687,6510272541),(688,218257487486985),(689,314467902622544037393436401708),(695,824228557710172247),(696,1080982120351064196),(698,81922609406004),(700,1085495066498482312),(706,104465886683271),(707,127006345191574),(709,279806489213199920380049334330),(710,8523358261),(711,8523726903),(712,77077913330981370321977396),(713,869299194304897169),(714,7010586939730344280084),(715,9445746381771072880797),(717,869298644213579828),(718,117657408553015),(720,896305396288897076),(721,963876435008339984),(724,6509740049),(726,1148550411634532545),(728,4021845122763840700453),(729,972858890956611644),(730,631423172849414605485731233844),(732,21103969166863673941035617451690704959),(733,10847144912743133528070),(734,262470492037476332791446781956),(736,123158187999287),(737,2617507847),(740,48362382970945264964976748),(742,131957301747901),(743,1143964886913949716),(745,118209782268051),(746,9003029041897000099892),(751,106115154288692),(753,9408839381171007447110),(754,8523595823),(755,32040113185407437113753632),(758,103911432953892),(759,8523456582),(760,131951194415241),(761,123157516910657),(765,666594874036551732),(766,77077913376038259933241399),(767,9408924972660919164967),(768,1031445275376910484),(771,495452590638145545),(773,5839003668),(774,123616465476733269268643844),(776,490925348289355796),(790,2150175605558333572395268149657604),(791,131957301805228),(798,572024230469533743),(802,13503584177088541343790),(814,69822545502228),(815,1842030526073380910),(823,64682180433350673807458359),(831,8523710524),(832,3557064733),(833,12617670708),(857,72846082535909921343668276),(862,1098976176620331060),(863,55528894136325),(864,127558717841460),(867,9408924972660719100111),(869,59380406452284),(884,262470492037476332792856092678),(886,6174695484),(889,9224471039422762508340),(905,1751936540138848260),(907,21103786607843360405955800022187941920),(908,1787965337157812228),(909,8523276338),(910,1751958533056086060),(911,1823994134176776196),(912,1842008532686258180),(914,3691421725),(915,1098993767732191301),(916,1148524020133584948),(919,77077913394053208803508400),(922,3252517),(926,3252519),(928,3350823),(929,14646976032994075500562),(930,990912327699300404),(931,1783483730447679532),(932,1819512527466643500),(936,2271773491464582780496249394085892),(937,3350833),(938,14499618272979467206722),(940,262462633392378466706752110620),(943,144295842370696156140246871918623695454214),(944,3252549),(945,3318085),(947,103911097409604),(949,3318087),(951,14942340130748496445506),(953,14610298737421724516418),(954,3318097),(955,3318109),(956,1040450275608289415),(961,21103786607843057990042468324678778926),(967,77077876451004021784985757),(968,33854018585804027250196524),(994,7248240693),(997,6778626056),(1000,106113879220276),(1010,67076987822125),(1019,6778396717),(1021,7248248891),(1024,67625804152854),(1025,1823994134915096582),(1027,9445881510652964102334),(1029,34156065568772145859969028),(1030,77380661164097658315481140),(1031,77077913344508114605703313),(1033,5839044627),(1034,6912925715),(1036,34156065568773795127681028),(1045,2150098844208105591415719610859524),(1051,16107004001),(1054,4706091024053079385222146354610231),(1056,963875883843239997),(1057,140200551833772),(1062,14647012061239996235797),(1063,572024230267854903),(1064,10804977684),(1067,262473514794756239832709087236),(1068,56630687834167),(1074,7248552027),(1090,67073766473773),(1092,77380661398322226495422679),(1094,32989040254996),(1095,12885778485),(1097,77380144857964065150599365),(1098,69823350931488),(1122,7248289851),(1126,1031445275376517253),(1133,7584096350),(1134,8523595838),(1135,8523595831),(1136,106115556941876),(1138,314470623664994976676175855620),(1142,463909248217432086),(1143,8523620407),(1145,14462706751190205644806),(1147,47832447057940),(1148,134702926586022),(1150,66498963579883003948712076),(1154,47832917008437),(1155,8523579452),(1156,47834259308599),(1157,6376087612),(1161,8523726942),(1164,8523726910),(1165,69825901322327),(1167,69825297129527),(1168,69826572492892),(1170,30240126828564),(1173,262470492037476332793191841836),(1176,9408852906269715611783),(1177,104465886789779),(1179,8523751521),(1183,68010194893611054184792209),(1184,1148522920622260386),(1185,56629546967087),(1193,60480052543575),(1197,69823350833184),(1201,32989040255012),(1202,62129185456164),(1203,69825498636355),(1204,17946728093939495054625374286634860548),(1206,655427),(1212,8523710556),(1213,8892344059559316570269),(1215,1080989267109191734),(1216,62128917282848),(1220,1148555905367113890),(1221,6510329885),(1223,508962289740161053),(1225,77380144857964065150337196),(1227,2576168110887034298529875203817504),(1232,60480052568151),(1242,47832446959624),(1248,105565935550637),(1249,3691249684),(1257,8523276326),(1258,62129185398829),(1261,14647106646730057334788),(1262,70126220757660545743331415),(1263,3691397158),(1264,1040437078246555702),(1265,9999482902),(1266,459414994439020564),(1269,14942159954874275610630),(1270,30240126844950),(1271,1098997070428274781),(1273,139652338819167),(1276,134702926586006),(1278,589329584920765330977520648340),(1279,62870636653085369849487502),(1281,50581561843732),(1283,29139205799955),(1288,1126034062429315219),(1292,67077793030189),(1296,69825498677280),(1297,62126769537041),(1300,35737685065760),(1302,4362469405),(1303,8523538497),(1305,9445818464106941358256),(1307,8523669591),(1308,495452589698629654),(1311,7583875089),(1312,572024230469492830),(1322,869298643609600157),(1325,314470321470415540720478142508),(1328,6308945939),(1330,8523538487),(1332,77378373722804218773110941),(1336,67077793423420),(1339,12818833502),(1343,56631157776406),(1344,77378373745326065200660625),(1349,8523538494),(1351,1044962122310688903),(1352,77380661366797577248817318),(1353,77380661335254237378371750),(1354,7583858705),(1362,60480052453414),(1367,60480052568102),(1369,572019282331623472),(1370,824249999797502003),(1371,62129655119889),(1374,56631627399206),(1379,8191322758101015461896),(1381,819740898450972726),(1385,14942340133497879494722),(1387,139650191073343),(1389,8523595835),(1392,56630687973398),(1395,4362526749),(1396,69825297096763),(1397,119859250946199),(1399,1148550411634647238),(1400,62128917282881),(1403,59380406648868),(1404,62128917086216),(1407,1787965339640979460),(1409,69826371108911),(1411,262470492037476332792856182792),(1412,7121262956098378498064),(1414,4161200147),(1415,572010485097168925),(1416,463918594536169494),(1417,19949194611137382822494212),(1419,572019281996062758),(1422,454917441991213061),(1424,131949919002691),(1430,1148522920622260288),(1433,7584178256),(1440,4161200178),(1441,62129185767492),(1442,15301746755),(1443,876604),(1444,69826572492860),(1445,32644391618763516815966236),(1446,72543814187520866819375264),(1448,2147647505),(1449,66498890018103733714657428),(1451,876636),(1452,869299194304921649),(1455,69827176046639),(1466,56631426277455),(1469,59380540940356),(1472,55531578957860),(1475,1098999269787467924),(1476,572024229395554336),(1478,69823350923296),(1482,4362559520),(1485,77078245412924138787963070),(1487,8523620414),(1491,6510329873),(1493,4362256401),(1496,7181475908),(1503,262470492332655769768214151186),(1505,508962287794004021),(1506,1148548762098712766),(1508,9408924967160811716770),(1513,66498890018088340350468157),(1514,9003038047446651535492),(1515,131951059804241),(1517,8191327264458147283090),(1520,12886081569),(1523,62129185620016),(1537,140202833797270),(1539,15436906723),(1541,9003038047444571160708),(1550,69521536635570077949935753),(1553,292764215503224854),(1555,62128917299232),(1558,6778798157),(1561,47832446869511),(1563,62129319985231),(1566,12027736550504988786756),(1568,1148550411634647206),(1577,118761685827734),(1583,77078245444448234050519202),(1584,262471701406067351385574752260),(1588,450407795855368221),(1592,633902376145341804362129260566),(1595,5839020087),(1600,1098999269854691461),(1611,7584096323),(1613,7248584771),(1614,1712195),(1616,2150158270771006118244576951386156),(1621,9445881521099398504670),(1623,72544330867513709645316279),(1624,5839020053),(1625,5839020054),(1630,131957301805245),(1631,59379735519302),(1634,3557179421),(1635,1157565304919687264),(1637,4161200181),(1638,67077793226822),(1643,1153027619291398207),(1644,8523276341),(1645,999917878962176135),(1646,6174449693),(1649,53330676473904),(1654,3557007382),(1656,62871706577752443885592712),(1657,62128917299217),(1661,72845344589573134576918664),(1663,69825498357789),(1664,67076383744045),(1666,50581092057133),(1674,69826371084375),(1675,8523726935),(1677,35736074240020),(1679,35738288914461),(1682,69826371133527),(1684,745559),(1693,5839003656),(1694,486444291267665941),(1695,8523358268),(1698,30830043577577798159613956),(1699,8523620417),(1701,1819483939358957574),(1703,4685981959761013784605),(1706,32038674285319895036256262),(1717,262472305979671133941301526556),(1720,572024230469533775),(1726,6308946002),(1727,8523538514),(1732,122105677222651654631161873),(1733,117661570228361),(1740,51682885427238),(1743,11208220727),(1748,8523358256),(1761,10847149439983603335191),(1762,59379802447925),(1764,633902378027490739008688488652),(1770,56631627382820),(1774,62129185521700),(1780,5838905373),(1782,5838708756),(1784,14462711280079942893574),(1788,77380661380311125580972207),(1790,423388948615282714),(1800,3800470679780835377161),(1802,14905541230839514800181),(1805,6510190624),(1806,69827176570927),(1807,76775645027646455489609894),(1809,7181492294),(1817,131407545245776),(1828,72544293924463971663061140),(1832,6912925778),(1839,117661570228367),(1844,1463717712080592900),(1846,9408884439714383716527),(1847,4362240017),(1848,1130507972356915350),(1859,8117414157133615865989),(1860,62127776047141),(1866,252559717614778690169397624836),(1868,1026926276680384599),(1869,864791192536801334),(1870,125908712800453),(1872,6308945987),(1874,43985028784149),(1880,69825095983126),(1882,262474118261451783627883208710),(1883,819740899927310389),(1885,116011228913830),(1894,5839003665),(1896,47833453879334),(1898,10773785803704884428804),(1899,53331481591837),(1902,7674566190327676338225),(1903,436896996301971476),(1904,122105677222655503660146720),(1909,1459221260218761286),(1911,1153061699252314167),(1913,1842008535035191302),(1916,59380405968901),(1921,60480052453383),(1922,4058747614811174461495),(1927,1946337288),(1930,77077913376038257987870882),(1934,7932987261437885997188),(1936,279807394542320903619929587718),(1937,2147663877),(1938,56630687752199),(1942,1148550411634647175),(1951,51133398310982),(1953,269902968640626434001976442908),(1955,56631426146372),(1957,1035951624051941510),(1959,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2719865 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1c03f80eb0031 0xd440f182630ba6 0x70c19982f88033 0xd4425784fd1262) (w 0xa400c80250026 0x38443a401d803a 0xc04d885510ee 0x26c43840258026)) (q (w 0x9601280298026 0x217c77584730949 0xce33086dd097a 0x2b1c0778a070585) (w 0xee1eb850d09f6 0x1d543b087990066 0xe5c25b8e1b0ee6 0x135c072886102ee))) (q (q (w 0xce001801d095e 0x1061ca8e2301c1 0x13840a9407f87ae 0x14ec31480910262) (w 0x1b0c327801515d6 0x13541ac86fd0dfe 0xcc03f84fb01de 0x1c1400184af069e)) (q (w 0x4c00e8bc9043a 0x1c140198bc880ff 0x37a019c013003a 0x96428881710fc6) (w 0x13ec07784d513da 0xcc213804107ae 0x8b400184af00fe 0x194009801d1792)))) (q (q (q (w 0x2ea012c01d004a 0x39442a833502fa 0x135c1ca80338006 0x742d685d10006) (w 0x21740a3843680ff 0x1b7403f80919162 0x942e880030cc2 0x2bfc4f64025803a)) (q (w 0x21cc303831280ff 0xdcc0e886450356 0x1c643cc8b0d016a 0xa8c03487730eaa) (w 0x48425b8e1b072e 0x5dc0a587b51e46 0x21d408382c501f2 0x1b7404d885510ee))) (q (q (w 0x94001801d0cc2 0x7fa014c0290026 0x1be403b864f033a 0x66407586a7009e) (w 0x1a0c1c587d1036e 0x2f241a584cb093a 0x12bc01482a10e0a 0x4c012801d06a2)) (q (w 0x2f1424b89888053 0x26e00986491736 0x93c11582bb05c5 0xd641cd83250cbe) (w 0x3a42d683510136 0x1a9c5cd409b8026 0x132c4e08141006a 0x386c074840f0136))))) (q (q (q (q (w 0x8c3e98397096e 0x135c0728855031a 0x7401285ad0006 0x1cf42dd40238052) (w 0x386c5898773056a 0x12dc0a584eb072e 0x26e0bb80f91e46 0x854107821310ed)) (q (w 0x34c275862c8153 0x3c8c054809b1dae 0x5dc07c814b096e 0xc33080230137) (w 0x9401485ad0ba2 0x198436e8091003a 0xa400e85d10006 0x9607989ea8047))) (q (q (w 0x16ac0f381df0b69 0x7b2014c0131882 0x308c6718b0d041e 0x3e40908363028e) (w 0x39c466409182ee 0x2d62d285d88153 0x1074242896d06b9 0x16bc015874f050a)) (q (w 0xe6c12984d701ca 0xae1178335073e 0xcd41178507073d 0x355205dce1b0173) (w 0x222c4438abd172a 0x2ea06fc3b9000e 0x37c26b82eb01ca 0xe6c129822f0056)))) (q (q (q (w 0x19840ba8335073e 0x135c17580e5003a 0x10443e2402b8046 0x1a5444240bb841a) (w 0x39e2f185d901bf 0x75c2ed838901bd 0x8b442180e707c2 0xbac36e85e70c8a)) (q (w 0x1d543cc87730e7a 0x37e25b8e1b072e 0x2d201dc4af0075 0x317c35780b58c66) (w 0x4c1158989057e 0x1a1405a85c681cf 0x39c14b86270376 0x93c01d8eeb08e6))) (q (q (w 0x1dcc3b080bb01be 0x19842578397096e 0x16bc26b82eb01ca 0x386c00e83550d62) (w 0xe041a783aa816b 0x37e15087051792 0xec25e88730fbe 0x7433086dd016a)) (q (w 0x1d543cc87730a22 0x135c17580e5072e 0x4c0bb84b71c36 0x21d406f87e08077) (w 0xe0405240b58026 0xec43583b70e0a 0x740158511016a 0x7b4090402b8046)))))) (q (q (q (q (q (w 0x8bc06d80d508de 0x28a41cd825303fa 0x21c401dc175066a 0xac03280a59106) (w 0xbac072801d0cc2 0xed2015c4d70046 0x213408e40b58e0a 0x2c741cb87730986)) (q (w 0x21cc6168177096e 0xd6409284bb10d6 0x31042f485a5178a 0x192425485ad03c6) (w 0xbac072801d0056 0xb62015c4d70046 0x43c08e804f01a2 0x37e13182b901de))) (q (q (w 0x12bc09985a109f5 0xb62073c01306a2 0x39c087804f01d6 0x16441a882b904c6) (w 0x4c00e80230056 0xd54008845e8047 0x14dc3628137051e 0x222432781a10df2)) (q (w 0x13f460184af061e 0x1132008c0130e06 0x1e4055402b8026 0x12940cb845f010a) (w 0xe144a08381026e 0x22240ee8c030022 0x3d3c04a870309be 0x68429b81c31262)))) (q (q (q (w 0x13f4257802b061e 0x168425c40118026 0x1be429b8011068e 0xac187864f0342) (w 0x1c0c27e89310386 0x4c257801d0046 0x7635883c48023 0x3c3a011c4eb0049)) (q (w 0x309c433402581f2 0x180203cc1770057 0xcc42e40859d3a 0x5d40b185f28067) (w 0x4742e18406812b 0x277c11384b7072e 0x254438817701f2 0x135c01982ad111e))) (q (q (w 0x15ac00a84250ace 0xce00180110ada 0x159c29e807910b9 0x155c05840798022) (w 0x3e414f8089031e 0x309c2c087c708e6 0x15ac00a8177174e 0x14f403c80330ada)) (q (w 0x3841ca40958022 0x331400180950fc6 0x17e204ac079055a 0x16bc08582110ba2) (w 0x1dc192833d035a 0x137444689250012 0x33143ee88b101a2 0x2d041b6837302e2))))) (q (q (q (q (w 0xa7c15689df03a2 0x2ae07c83a10f7a 0x259419186bb054d 0x22b419289d514e2) (w 0x63c0558085038a 0xe841b9836d0f7a 0x3e45a0826902e2 0x25445888b50fba)) (q (w 0x159c03c82ad198a 0x442b6856b002a 0x2c1a042c033071e 0x5141cb84b700d2) (w 0x2e9c3d9822502ee 0x14f426b80e510ba 0x15ac00a84250ace 0x21400180110ada))) (q (q (w 0x159c03240958066 0xfe402040658022 0x3e40bb81210b02 0x21404a80650083) (w 0x4429e80030066 0x225c05c887a8067 0x109429e8177184e 0x3942b6856b002a)) (q (w 0x4426b803305d6 0x23f413585d2810b 0xa7c044818f015a 0x2e9c2c087c708e6) (w 0x309c3f3826909ba 0x15b42b580150a7a 0x2140bb81a90022 0x27e2042c0330a22)))) (q (q (q (w 0x2262668b8709d2 0x1762b8893300b9 0x22613484dd0111 0xcfc06c816b0b29) (w 0xf4404487dd012b 0x21c40d4838100ba 0x21444188b50a92 0x15b42b580150ace)) (q (w 0xcc17580e50022 0xd9c051405d89ae 0xd0c1cf8b95045e 0x1d7a042c3350172) (w 0x48c09080d501ee 0x544161408982ee 0x21ac3b9808900e6 0x2e9c1cb84b7010a))) (q (q (w 0x198400a842502ee 0x442b6856b0a7a 0x135c01982eb01ca 0x442b380a500ba) (w 0x135c01982eb01ca 0x222042c05d0cc2 0xe5c06a87730586 0xaf428887d70b2a)) (q (w 0xe0c0b4832514aa 0x1c1405a83ab00ca 0x17404283810542 0x135c01982eb01ca) (w 0x15ac00a84250a7a 0xce00980110ada 0x236c465803d10f5 0x14f4006801900f2))))))) (q (q (q (q (q (q (w 0x17600880330ace 0x218203cc4a90e5d 0x1e41288257155e 0x68c3fb843d0e92) (w 0x1f4c15b876f0546 0x2e5407287b310be 0x198421284d70122 0x15b42b580150312)) (q (w 0x11cc25b898b0006 0x5dc2bf851d0b02 0x3b5203cc0110a7a 0x68c2d38f230e6a) (w 0x21cc04d80f90ee6 0x1e442a88770faa 0xe5c25b857f0a3a 0x109429e8ba71316))) (q (q (w 0xc02e81890cc2 0x15b42b580150066 0x13a03cc1770022 0xe0c087831901d6) (w 0x1bcc37a86eb05ca 0x1e41318345180e 0x54257805d0312 0xd44008856d0ad6)) (q (w 0x3202ec0130066 0x3600885670032 0x37c37986f505c9 0x340c48345180e) (w 0x21c40a3817510ba 0x12bc02e88b11106 0x5401983510ace 0x4c008856d0ad6)))) (q (q (q (w 0x4429e802a801b 0x34019835100c2 0x29c04087e68033 0x14f42bf8c270a52) (w 0x18400180110ada 0x5dc006803306a2 0x99200cc1770032 0x2e1c1c5843d1bf2)) (q (w 0x14a4584885101a2 0x15fc23984850a3a 0x32408881690b02 0x14f400c82a10e0a) (w 0x15b42b5801506a2 0x4c019800d0022 0xb845a1851a8033 0x23b4155869507ee))) (q (q (w 0x22bc27681d113be 0x270c06880f90242 0x1cfc041402b916a 0x174404087dd1006) (w 0x270c27580d10056 0x17c414f80f91106 0x217416287bd00b2 0xcc006835100c2)) (q (w 0x442b388b50ada 0x23842c9402b8032 0x5ac40687dd0dde 0xb143de802b02d2) (w 0x341a8806110ba 0x442b380330032 0x3400c80650026 0x181442780e4801b))))) (q (q (q (q (w 0x39403e40118c12 0x296c581892a8033 0xce1388e1e8057 0x1761ed83e10dd1) (w 0x472030c02f0799 0x19607c840f1de6 0xfa40278267042d 0x8dc18e85d30bd2)) (q (w 0x307203cc5ab03c6 0x1e2040c5d303c6 0x4c3c7407986b6 0x216009897a8107) (w 0x23e2044c19303b9 0x24600981e306f6 0x4c534829306f5 0xcb419e87468137))) (q (q (w 0x2962a1805c8147 0x12bc2f8810f0101 0x4c115408189fa 0x2ae009849a814f) (w 0x2952058c01304c9 0x4c53440b58026 0x3260098a808173 0xdea06fc0130a7d)) (q (w 0x4c35940e18026 0x3ce0098f1481cf 0x80a07bc0131e39 0x4c0b7410b8026) (w 0x49600982748223 0x2032098c01306ad 0x4c0ec41418026 0x2f600980bc828b)))) (q (q (q (w 0x9820a8c0130b2d 0x4c25141538026 0x59e00982fc82c7 0x4da0b6c01304f9) (w 0x4c0d741378026 0x5f6009824082df 0x166a0c4c01309a5 0x7c417940138026)) (q (w 0x91c1248053015a 0x65406483b101c2 0x7fa056c7090932 0x26c0a840c9853e) (w 0x7cc104409b8326 0x18d4210418f8402 0x184021419787ba 0x1d8466286810562))) (q (q (w 0x5120ccc52b0ee6 0x387c2f482190cae 0x5162d5835b03c6 0x54c37f86550169) (w 0xa9a0a9c7070326 0xe84335867104ae 0x45638381148337 0xb9a0cec2cd15ed)) (q (w 0xd6c2f441a18c26 0x8020d1c5ab03c6 0x77c0e341a983c6 0xa4c1cc41ab820a) (w 0x154c0938dfc835f 0x27fc029809e824f 0xa4c3174053810e 0x160204fc2090b8e)))))) (q (q (q (q (q (w 0x6e6241818d0a8e 0x19c412b87f70519 0x70e12e85dc8377 0xe520e2ccd9116d) (w 0x71e0e282eb0006 0xc3a3822900fd 0xb4469407f85d6 0x20dc175800319b2)) (q (w 0x2282016c1c7038a 0x21bc451885b028a 0x71e2a78ab4838b 0x1f9c0858bd70a25) (w 0x48a0ebccff0e16 0x44e16981ad0226 0x24dc43d81d710cd 0x5120ecc02d03af))) (q (q (w 0x10b461e407980f2 0x1c5c2a5876b028b 0x2bc40dc8c27066e 0x6e60c68c970906) (w 0x7965d3853d158d 0x20dc0dc889700f9 0x5a42f341b983b2 0x19ac13b82570172)) (q (w 0x2f9c38587e90f8a 0x230428889d50c2a 0x226c46788c900f2 0x234c241802d10d2) (w 0x152443e40b98372 0x233c44d80b903b3 0x100205cc1b911a6 0x22a0dcc3e100de)))) (q (q (q (w 0x1f40eb408b81e2 0x2d420ebc8371642 0x62c20e8233014a 0x1fa408587c919e6) (w 0x234c41b85110e16 0x226c43481d91136 0x2e441b81d711a6 0xaac08940a5805a)) (q (w 0x1ef4077829f0606 0x2e60f1811d16a2 0x1d40b983fb0741 0x1f74051810b0f7a) (w 0x353c5a486150c7a 0x1e4456870b0d72 0x22d445b88831162 0x35428a87468217))) (q (q (w 0xcc4193827901b6 0xdac44a895b018a 0x22dc44188b1018b 0x217445a810b10e2) (w 0x21c40ba80a5005a 0xb442e88af0216 0x65c185410b814a 0x22dc08588b51106)) (q (w 0xb601680a510ba 0x20dc64b83f50251 0x161a052c02d001a 0x4a443780ef0702) (w 0x325c00688a30a92 0x325c0168179106e 0x432052c0a5106e 0x882085c9e501b6))))) (q (q (q (q (w 0x232c44b8e1b0496 0x5dc016800d1152 0x7ac39040a5814a 0x11e4078840f0ee6) (w 0x260428f8e1b0252 0x5dc24181b9106e 0x3402388a910fe 0x23ca023c0a5005a)) (q (w 0x279408084eb0256 0x14740ce40a5855a 0x34426786150b66 0x2e447c8ebb115a) (w 0x78c00681cb0702 0x22c4052885d017e 0x22d4006889f1106 0x14410540b9915e))) (q (q (w 0x241406a89ed04b2 0x2d62078c9e50202 0x18cc32a866d016a 0x1f74405853d025e) (w 0x3bc30a8cc502e2 0xe0418288ad0556 0x227c45881cb034a 0x21c2086c1e3001a)) (q (w 0x3c442e810d02ea 0x22d427f80b902d2 0xb4006889f1106 0x103a05cc047115e) (w 0x200461b84a7199a 0x23dc14c89091de6 0x4361ee84eb0202 0x44e06c833f0b29)))) (q (q (q (w 0x5ec75d88f913dd 0x93c0ed80fb01a2 0x164c19280b50b2a 0x22d41c081130fba) (w 0x2fc006889f1106 0x220c458810d10ba 0x227c1ee8a3f0f7a 0x107a05fc8b5001a)) (q (w 0x120461b84a71432 0x241414c89091002 0x3942086c3dd0202 0x198c36a41138d2e) (w 0x46c51c88010802 0xc9408982d1022e 0x1ef4438829f169a 0x43442e83dd147e))) (q (q (w 0x22c4441800d113e 0x29fa08bc169116a 0x45a094c3dd18e2 0x2e427f80bf02ea) (w 0xb6023802d001a 0x11e66e85230331 0xd6c0d18e330b89 0xd3403f40b98b56)) (q (w 0x2864275822703a6 0x2444bf40bf8d72 0xc941a786b10cfe 0x24629b8b53099e) (w 0x29c462983d704a9 0xac4077852b0a46 0x33b409185cf0d22 0x45e06c833f198a)))))))) (q (q (q (q (q (q (q (w 0x48c08e85610e8d 0x76c47c412f8826 0x2d4c26780b50746 0x1f8404d81930a6e) (w 0x2d625784fd10c2 0x545c085010211 0xcb416482cd1ae2 0x2d2430a892108d2)) (q (w 0x1de42e987df009e 0x15cc3e981e300f2 0x12bc19980d10d72 0x64c048417b89fa) (w 0x4bc06880b502f6 0x1ae405f8e1d1432 0x65e27e8117095e 0x332c4ef80d51d29))) (q (q (w 0xab427582271386 0x13745e985b28333 0x21a403c87791182 0x1fa40c985370332) (w 0x13f408b81971192 0x1e45a24117895e 0x45e08b80031116 0x226c4b686690cfd)) (q (w 0xe4c19a839f0a92 0xcf403f4117822e 0x115203fc88d01fa 0x46c2668d45078e) (w 0x14dc03f80d101aa 0x1fa40b8837306da 0x336407c8ccb13be 0x123a03fc16b055a)))) (q (q (q (w 0x137414f808109b2 0x21843f080b50f82 0x6b40d840b589fa 0x2043ef81ff1242) (w 0x1ea40f18079053e 0x1dc247411b8fa6 0x25fc11e407789b2 0x2d4c26783250d62)) (q (w 0x1ecc14f807709ba 0x65e29b84af09fa 0x133c0ccc3a311f1 0x1de404d84dd16a6) (w 0x46c29b819703c6 0x5ea08dc4af09fa 0x387408d80d10122 0x24625784fd0d72))) (q (q (w 0x78c14f808103fd 0x1443487c90237 0x5ac03f80b50122 0x5a427e839302e6) (w 0x1fe08b8175022e 0xd6c15585710065 0x78c06681c10b56 0xc445889b168a)) (q (w 0x724097403380fe 0x1854196863d0e8e 0x2fc06281c51692 0x22ac35c8a1910fe) (w 0x155453b407f8066 0x5cc3dd82a70b26 0xc94196863d0fb6 0x2d2430a89211a9e))))) (q (q (q (q (w 0x1ae450c886f038a 0x5d4455887f19b2 0xb42b9803300fe 0x39466c88ce8067) (w 0xbfa019c03300ff 0x2c84185409183b6 0x13f418d83ce816b 0x21a414f80bf800a)) (q (w 0x4744e187c901de 0x152443e85d116a2 0x1ac41d640c59136 0x14dc26684cf078e) (w 0x3643f484fd095e 0x22ac062811781a2 0x3162e88573016a 0x74403485510011))) (q (q (w 0x5c408f81ad06e6 0x3e44928ccb13be 0x17e2004c5d1055a 0x204104857103f6) (w 0x1405f84fd0a6e 0x1fa414f800910d2 0x5cc0b5887d0f92 0x22ac08b80c502ea)) (q (w 0x17440168573016a 0x3ad2019c07f0066 0x332c4ef80fd067a 0x45442d82ad111a) (w 0x21fc452854910de 0x1fe209800d1146 0x1140b183ef1525 0x7446a28807053e)))) (q (q (q (w 0x277c09a87bb06e6 0x216c15682c51996 0x15244378707022a 0x34451887f114a) (w 0x1fc06d80d50522 0x116019800d005a 0x21bc16285a30011 0x2643f88a50a92)) (q (w 0x20c1c080950fb5 0x1524437800910b6 0xb4006887f114a 0x10e2004c0450066) (w 0x3414744824d0d76 0x1d1c4b18f211432 0x1c641b9836d0146 0x1fe15681071996))) (q (q (w 0x21bc03f808310b5 0x21fc45285730a92 0x36406a8291001a 0x34022800901b6) (w 0x322004c02d0066 0x21f43e4806903c6 0x47c00288c910d2 0x279407d80270742)) (q (w 0xb0c33184028067 0x184296840d1a2a 0x111c3b187770e8e 0xe3c44783351c2a) (w 0x11630d86150c3a 0x2324030c2e71181 0xac40d68c69008a 0xb4416a86130c2a)))))) (q (q (q (q (q (w 0xcc19a843f01da 0x432019c4130ae6 0xf7471181011966 0x1fe3498e10808b) (w 0x3ec44d8ae1023e 0xb40198045146e 0x46411d40338012 0x1dcc4ed83fe8103)) (q (w 0x28e1be809590ae 0x1002052c0f10149 0x1f2c6b583d908ee 0x7fc14f87c8816b) (w 0x34a405a806900ea 0x1e446086151a7a 0x364052886903c6 0x232400288cf1962))) (q (q (w 0x140c4054079804e 0x15cc03c8008817f 0x1e1203cc033005a 0x1aec29680b50586) (w 0x185453883c91b8a 0x184062c3351786 0x288c3e4819100d6 0x14dc03c887d066a)) (q (w 0x233c00288c90fd2 0x3440168573004e 0xcc65880d501b2 0x384405140278012) (w 0x2b8440085590d26 0xf7471180fb09b6 0x1ae0228d2900c3 0x30b469e8cbf1ad5)))) (q (q (q (w 0x388c2d386150a4e 0x39a4067407987ba 0x9c03c806a8147 0x36c06c80d51962) (w 0x2401685730066 0x34ec03f8ae0804f 0x1f4c13687b28067 0x1f8413687c080d7)) (q (w 0x326035811500ff 0x65414f83b51d6d 0x1c1c00489e50192 0x47a078c02d004e) (w 0x3f63d9807501f6 0xc7c034858919e1 0x3ec1c6811f02a6 0x218407e829f0846))) (q (q (w 0x3c429b81930106 0x9c26b802d0e0e 0x217a078c00913ca 0x21d207ec86105ce) (w 0x21ca083c7e118d2 0x41c17387df18d2 0x6b453886d50c26 0x19c16882d50d22)) (q (w 0x1f047378874820f 0x215473787b2821b 0x1ac41e380b8822f 0x1ed44398487152a) (w 0x184c17487be8173 0xcd421f8e6f05aa 0x9ec14641358172 0x28fc55b866b07b2))))) (q (q (q (q (w 0x275421f87b5090e 0x43408b81350c2a 0x21d2086c9e50826 0x6b407e41178c16) (w 0x10fc16a86130c2a 0x3d209ac855066a 0xe42588125052a 0x39b43298d8b002e)) (q (w 0xd6c0d184350096 0x78c2d586b10382 0xe63058872802f 0x53c16080c7060d) (w 0x1722025c4dd009e 0x18cc32a80a7010e 0x39c41838701057e 0x19b42398edc818f))) (q (q (w 0x2f1465740f58cd6 0x18c02d80f50c66 0x12e743804b018e 0x11cc14682570ce1) (w 0x21c23180530b92 0x12c4218387052a 0x202c034853d0ab2 0x8f419280fb023e)) (q (w 0xe430a89d50d7e 0x45c09a81e3002e 0x41c29b810d0322 0x104c4f280f1111e) (w 0x1b7400484d7005a 0x2940644039804e 0x2ccc24387c28097 0x20c12d87b280a7)))) (q (q (q (w 0x2a42025c04b014a 0x77c32a81ab1cbe 0x1f4c1c6880702c6 0xa7c1da80a510c2) (w 0x135c383804b032a 0x215476687b28097 0x1f04766887480b7 0x1f146c48ab680c7)) (q (w 0x1b430a89d50e3e 0x152444787b50172 0x223c052805b00c6 0x2940fc405b8096) (w 0x21d2031c04b111e 0x1b6025888f0a92 0x15643b9847d0335 0x3ec05a880b0586))) (q (q (w 0x27543e28d3d1a52 0x36c2b988730c2a 0x223c65880d501b2 0x1b42a484d7002e) (w 0x12c447805b00c6 0x36c06c80d51962 0x24013802d0072 0x44c66287a8802f)) (q (w 0x4a201cc7b30106 0xa7c1da80fb071a 0x135c3838039032a 0x28fc0168045004e) (w 0x9e004801707ba 0x388c3db85490f69 0x35aa01cc3dd147e 0x3cfc34a804b986e))))))) (q (q (q (q (q (q (w 0x10fc07682d10c36 0x16e19a83dd1c46 0x1bb431b8ccd1ad5 0x2b8451c88011216) (w 0x18e1ee8e2314fe 0x11a036c1190145 0x185461b8c6910d6 0x364662823d0d2a)) (q (w 0x202023c3dd1c46 0x31402d8ef301b6 0x1f5c03187d501fe 0x388c40a8067008e) (w 0x10a4025404787ba 0xb4450186951e7e 0x182025c3dd1c46 0x34a407d81710b16))) (q (q (w 0x11440a84130096 0x4e42b983dd1c46 0x33341968108808b 0x1a5c25386370c72) (w 0x2b8451c880100c6 0x1b2025c3dd1c46 0x12c02280db00f2 0x11609c83dd0ae6)) (q (w 0x3274750853d0279 0xe40238045076e 0x240168573004e 0x6b408d4009802e) (w 0x9b434088670f8e 0x6645a940178e4a 0x1de420284dd1902 0x64c27e84af0a6e)))) (q (q (q (w 0x219c0f1809b0ba6 0x231c66c80170fce 0x21ea00bc00d11a6 0x234c01680170b1a) (w 0x237200bc009001a 0x234a013c15702b2 0xe643381150206 0x170a022c8c713ca)) (q (w 0x1446a284e302b6 0x40448289ed04b2 0x11406a80db112e 0x21ea01cc8c70072) (w 0x225c01c80458076 0x5c454802d1196 0x336446940178012 0x9c08f4039801a))) (q (q (w 0x19040af40278246 0x11e19f8ced1056 0x3d2c1e781650ae1 0x13f429b8077127e) (w 0x65414f80470fce 0x1bc03980750f8e 0x197401c8867004e 0x234c2e888cb112e)) (q (w 0x14146b54039801a 0x169c6ea8f470596 0x241c33f88bf0862 0x133c1e383250d62) (w 0x64c29b84cd16a6 0x3643f384fd095e 0x225c2b9803901a2 0x11400688d31196))))) (q (q (q (q (w 0x232c44b802d1152 0x246201cc0170012 0x197452d892b1286 0xf74152891b0bde) (w 0x33143f340458826 0x3bbc43380830226 0x341422c40478e0e 0x35ac04a869708ca)) (q (w 0x36c06c84430c1a 0x17bc0228773081e 0x20541ee82a51236 0x11c204887a808b) (w 0x15cc01c804511a6 0x244658897005a 0x12140f24009802e 0x1f442a40178316))) (q (q (w 0xe606088aa805b 0x11642d800d10d1 0x8418e86ab0195 0x12a415085790402) (w 0x34451402183c6 0x5c447240479192 0x113c12f83d48097 0xc5448988dd0a3e)) (q (w 0x1ae42a7849f0a26 0x1865df85b080b7 0x18e19e86210cfd 0xc66c805b10b9) (w 0x16a033c0090cc2 0x351c435405b8cc2 0x16c445887f0042 0x8404e887080b7)))) (q (q (q (w 0x16c44188af113e 0x21ba02dc00900ce 0x24330806780e2 0x64c0ca806a80ef) (w 0x1e638481dd00d7 0x216c03c809d10a9 0x16c004800319b2 0x84056807e80f3)) (q (w 0x1dc1c982a1010a 0x163403c805b0012 0x3ec2ad804a80b7 0x278425489dc8097) (w 0x1e6175887510e2 0x1fe3028d251161 0x12e6bf83bb0095 0x2063e28f4308c9))) (q (q (w 0x24330804b00b5 0x16e4b388828097 0x20e43e800d10dd 0x12a407980211155) (w 0x5e03a80168043 0x153470d85c300c9 0x277c02081770a86 0x198401c800d119e)) (q (w 0x8402282ad0006 0x7541d740418106 0x21e384808880cb 0x1c943f48041116e) (w 0x340418021008a 0x11c00486610072 0x3445b40218096 0x21fc01d4041913e)))))) (q (q (q (q (q (w 0xea023c661114a 0x11c006889b119e 0x12c00480210cc2 0x21a400281a88043) (w 0x11e44d88c90216 0x64c4348cd71209 0x11c45b8709010a 0x21f43f484a90542)) (q (w 0x5e445740479192 0x2261e088c31116 0x2984271837300a1 0x14f4156890513be) (w 0x64c29b880f10c2 0x21d43f084e7010a 0x73c04480fb1116 0x840258de9008e))) (q (q (w 0x109463040518012 0x15a4271801507b2 0x21dc43583210a7a 0x1c0c028819f003e) (w 0x5c402381cf0112 0x19846f48d2901f6 0x11e010804b0012 0x8bc06a83670ea1)) (q (w 0x1bc5ca839b073e 0x5d430581711756 0x11c19a80fb1a76 0x8601080090cc2) (w 0x153c25b8e1b0055 0x11e35c831102ee 0x19742098cd901ca 0xdc46aa404b8042)))) (q (q (q (w 0xee400383bd0bba 0x1ae4209865d0096 0x12e0108cd901ca 0x11ec70d82cf1d49) (w 0x147c03080ba80a3 0xabc28487c508ca 0x1dcc42b804280c3 0x18c680851f00ba)) (q (w 0x14406a80db0622 0x39403080470d72 0x1ae402880d50622 0x17740e881c68087) (w 0xee400183bd019a 0x8466c804b0086 0x732025c0090cc2 0xea42d38c2d06b2))) (q (q (w 0x1cd4192839d036a 0x1d243a3882b0e3e 0x1cc037865d0826 0x19040184051804e) (w 0x1440b4812e8063 0x122a028c0310cba 0x6e41d085ef089e 0x1dd438f84c307c2)) (q (w 0x17601887490e8e 0x2b6c485855d0101 0x3dc3004061865a 0x22b428e83010152) (w 0x18c68080e10556 0x18402e822d110a 0x36c06c80d50fba 0x220c42e805101a2))))) (q (q (q (q (w 0x3364072804b113e 0xa8435c80210cc2 0x124c00d404b8012 0x14615080508037) (w 0x1cf402883b90969 0xc4013874700de 0x336407284130cba 0x8b4077813080a3)) (q (w 0x1843d4805d0742 0x64c0ca806b0fae 0x36c06c80d503ba 0x1c2466c80e500a2) (w 0x1984025857300ee 0x11a025c0210012 0x1974209887710d6 0x542808458808f))) (q (q (w 0x6d404c85a7185a 0xe7467d80af009e 0xa8c24c80dd0166 0x2f8439a82c30faa) (w 0x1a4039816902d6 0xc4013812f0e8e 0x104c32e804710e2 0x17200ac86b10ee)) (q (w 0x1ac4030887300c6 0x13f42578537099e 0x35402187d510e2 0x5406880db01b2) (w 0x21bc43b886b19b2 0x8400486610096 0x22dc3848064802b 0x223442883250296)))) (q (q (q (w 0xe400680830542 0xe5c04540318cc2 0x12dc70d811d0246 0x34467889b02ee) (w 0x21405684188087 0xc40228043116e 0xe400680830542 0xe5c2de40318cc2)) (q (w 0x22dc0bb84b71c36 0x36406a87e9010e 0x226c467803101b6 0x540418039001a) (w 0x163400ac0090cc2 0x229400688ce8063 0x21fc006889a8087 0x5401880430076))) (q (q (w 0x33a00ac0090cc2 0x1cdc389876300de 0x13417840318e62 0x1a5c4a985dd15c2) (w 0x388c0da82d30d2a 0x8d427c403b87ba 0x404492888d02e2 0x104c1ee8e23102a)) (q (w 0x254c17885dc808f 0xb54169833d0d2a 0x403983ff005e 0x620983dd1c46) (w 0xec19e86110479 0x11c0a180010062 0x198440a83dd0826 0x2dd41034001946e))))))))) (q (q (q (q (q (q (q (q (w 0x29fc51c8943094e 0x40448282991212 0x81a018c81507ba 0x1a4c25384570386) (w 0xf7453f8ae11472 0x4ac6f8403b902a 0xc401d80ff00da 0x198451b800101b6)) (q (w 0x1974322400187ba 0x9743a08d550f42 0x254c2ee8dc30826 0xef463b8cb31962) (w 0x388c000840b000e 0x24330801507ba 0x3446940018042 0x38417f40079152))) (q (q (w 0x1fa400687da8013 0x8629282ee802b 0x2dea018c067113d 0x32aa01dc2cf0c3e) (w 0x1324246856902fa 0x246c52d40478e06 0x1c0c6e4404b9342 0x29c00085d4809b)) (q (w 0x7dc24b846b1d3a 0x41c885ab03ce 0xa4259883c80a3 0x2bbc1c883550382) (w 0x13a014c0011e5a 0x32f404f8683151e 0xb9c0e08519087a 0x6fc1c885ab06b6)))) (q (q (q (w 0x4401e405d8002 0x18e021803c80c3 0x9bc27280e3009d 0x19600082b904c6) (w 0x1ea00ec0eb0039 0x8040c78209032a 0xa8438481dd0d82 0x40df805106aa)) (q (w 0xb9c2e685ca80cf 0x40df839106b6 0x129c291812680d7 0x1ce14086bc80db) (w 0x80203bc5f310e1 0xd542e082a11b3e 0x40df88ef116a 0x2060a3808280f7))) (q (q (w 0x1ec02182eb0006 0x540348024810b 0xa8c04287d10412 0x12bc00680170f92) (w 0x1ec00383550082 0xc3378001037e 0x1e03d804305d6 0x43f087d110e9)) (q (w 0xbac001830a802f 0x22bc02e807680f7 0x198417588ef00f6 0x43e84085800e) (w 0x91400a8081010f 0x21402180410906 0x6fc1758003000e 0x34418b40078002))))) (q (q (q (q (w 0x1a40e889b505ee 0xd5415082090402 0x408081bf0722 0x2060e780068083) (w 0x21c40148859115d 0x20445b88b50082 0xa600384d714ca 0x2d5c0698c330551)) (q (w 0x11fc76f80d70242 0xbac00181830a52 0x1702042c0010202 0xf7476840898102) (w 0x7fc1ad81d1115e 0x1ef414f85f10412 0x21c02c87dd02fe 0xa433080810112))) (q (q (w 0x40df80070202 0xa60308062800f 0x15542eb85ef050d 0x163c4e982c50aba) (w 0x166175800311be 0x20c01888770726 0x1c2b985af0052 0x76000801c8053)) (q (w 0x232c02e8059118d 0x1c4006806711a6 0x15cc17585af0052 0xd8c29c4029800e) (w 0x1c6573805982ea 0x17e09b805f014d 0x3a447b813f0fa9 0x17c15d803501a2)))) (q (q (q (w 0x19fc192814d009e 0x87c309835912f2 0x21d417381c10682 0x41aa81bf06a6) (w 0x1c0c7778874806b 0x1c401a887d008e 0xf201ac3550082 0x6da020c0351196)) (q (w 0x231a02fc00102da 0x6fc1a9867f0342 0x331c0a040818002 0x17c192808111a6) (w 0x1f9c0bf87c7032a 0xd4020887b010e 0x6fc1c880290202 0xa600080070ae6))) (q (q (w 0xbac0018011007d 0xd60118ee08023 0x21ba008c01100c5 0xfe0008155010e) (w 0x1f82020c57300f5 0x351202fc7d500ba 0x38747918b0d09d6 0x3e41bb816b13a6)) (q (w 0x17c031c2eb0006 0xfc33086b90082 0x10600081bf0022 0xaac08284c713bd) (w 0x34416f82e10162 0x5ac01289c300d2 0x54041805f8002 0xe44008803f0082)))))) (q (q (q (q (q (w 0x3922008c001037e 0x6fc2d582e700d6 0x4201fc00101d2 0x2d1c01a404180b2) (w 0xc020833b0302 0x2994008403585d6 0x32846b582388083 0x33344a184a70c6e)) (q (w 0x2b847118f051002 0xbac00183dd1622 0x87411f816e80f7 0x10f40a6862f077e) (w 0xd6c173806b0a32 0x433081bf0b56 0x5e03d801680d7 0x333425382550049))) (q (q (w 0x20545708e231002 0x404175800307ba 0x206383818880f7 0x1ec46488750f82) (w 0x104035801702fe 0xa40088101006a 0x6fc2d780070ae6 0x403940078002)) (q (w 0x8e421584108023 0x14a41228b0f12f2 0x25e200bc6b91712 0x202014c61b0a56) (w 0x2dc1ea40358002 0x1fc010851f0e82 0xc542bf824b0a16 0x1ae42b985471a4a)))) (q (q (q (w 0xc043802c8083 0x1140df885d10c6 0x5a016c001000e 0x1f4c29481831302) (w 0xc2d78045005a 0x10200bc00710ba 0x5a016c547184e 0x5e003885d039e)) (q (w 0x19fc29584c505ad 0x2b2c039cb8d120e 0x218442a83690302 0x16bc433805100ce) (w 0x11442d81550fa6 0x2b2c69f40518002 0x14f466d406790aa 0x44430804f1482))) (q (q (w 0x144330806700ba 0x12bc35c81bf0722 0x216c27e801d02aa 0x40038045002e) (w 0x6fc0438e9a803b 0x102443040518002 0xc4338355008e 0x21a40df808710aa)) (q (w 0xfd4019405d8002 0x1eca019c4d70006 0xfc309819108a2 0x1984019886101fa) (w 0x21c42a805100ba 0x40df85af0a6e 0x2b2c5af8072807f 0x1ae43e98a2d0302))))) (q (q (q (q (w 0x1b0402b804e80a3 0xa8400882090402 0x19841aa805110aa 0x40df83910b5e) (w 0x3c0c6a58aa480a3 0x52431a876f1286 0x1ac430891b07ba 0x144433845b0052)) (q (w 0x1463e988630006 0xd54023803310c1 0x11e01f805110d2 0x82410086c10a2d) (w 0x11c42a82a1006a 0x14443481bf06aa 0x35f2023c001007e 0x1d24347852b15a6))) (q (q (w 0x184c46286d50db6 0x9fc13c803301fa 0x218c0018a2d1596 0x5fc3d940578fa6) (w 0x15c42a803501f6 0x144434804710ce 0x6fc2d7803f0fa6 0x5c003801d0002)) (q (w 0x8140888584800f 0x346a00bc1e10402 0x2f4437830301de 0x4402781e10fb6) (w 0xae42728391037e 0x19413780d101d2 0x37b43f3401d8002 0xc6c08882fe807f)))) (q (q (q (w 0x1f841ee8a3f0f52 0x11e00081e10572 0x5d451681610245 0xfc6f6804680a3) (w 0x9bc07480d1003a 0x13c00b8355011e 0xae427283910022 0x5e00081bf06f2)) (q (w 0x1ae4545806d0b71 0x5c003401d8052 0x5e00081b6800f 0xb8a014c00105c1) (w 0x41a5403f8002 0x15e00082de808f 0x38a02ec00101d1 0x407540658002))) (q (q (w 0x1ae00081b280cf 0xae2039c00106a1 0x4225407b8002 0x20600080aa80ff) (w 0x1302041c0010161 0x425c40898002 0x23e00087428117 0x128204ac00109a1)) (q (w 0x458940998002 0x27600080de8137 0x15d204fc0010485 0x42fd40a38002) (w 0x29e00080e6814b 0x552054c0010eb1 0x45a540ab8002 0x2be0008682815b))))))) (q (q (q (q (q (q (w 0x1d12058c0010e51 0x409940b38002 0x2e60008488816f 0x177a05dc0010275) (w 0x447040bd8002 0x31600081bc8183 0x98a063c0010995 0x400940c98002)) (q (w 0xcac19c815c8003 0x4e18488dd1232 0xf8a065c003028d 0xd9400189190c0a) (w 0x356060803e819f 0x64c0a881af0765 0x33206bc7070182 0x2e7a005c00b011e))) (q (q (w 0x2152047c6dd15ae 0x1de03b808f11de 0x1cc057809f009d 0x661758018811f) (w 0x32428e80a3099d 0x12bc00c83b71442 0x13a00cc17500e6 0xa204fc06500ce)) (q (w 0x28e0398067018a 0x1f200cc01900ed 0xbac072801910fe 0x43c05b401980ee) (w 0x324051804f00ca 0x227c032c07300f6 0x21ba00cc0770032 0x6603b801900ca)))) (q (q (q (w 0x23a02bc0c500ad 0x1de03d80c90002 0x15e027806700ad 0xd642c98ba70f65) (w 0x1f4c2a780c1173e 0x1102033c07711de 0x19c47788630a9e 0x352033c01900ee)) (q (w 0x1dca03ec07300ba 0x3c8c38c80b7985a 0x1f74012816b0092 0x1554155869500fa) (w 0x1c6c4e98b0d0aba 0x220c07c837711be 0x12600388ad1162 0x217202bc0af00ad))) (q (q (w 0x6403380770092 0x124477889e8093 0x1b744f9844080cf 0x216c05e87db114a) (w 0x12400c889f00ce 0x12a024ca650033 0x23741af8445062a 0x12e35c85470b4e)) (q (w 0x63402587e5132d 0x151c001885510be 0xb2025c0070d72 0xb600c818d00b6) (w 0x21ec00c856f00f1 0x64024804b005a 0x1f40628c0a805b 0x1c039808700ba))))) (q (q (q (q (w 0x16e2af87d28097 0x151c4c587d70081 0x13fc02581770032 0x6401684d70092) (w 0x1060038e98805b 0xc5449583a50889 0x18145a4886515d2 0x35c446e891304be)) (q (w 0x185435c8547168a 0x640208049800e 0x2ec3ef4041805a 0x221c45d885f017a) (w 0x23bc0248007071e 0xb6020802d0032 0x6601683f30031 0x2645ed853d11bd))) (q (q (w 0x6417584af09fa 0xb600388a1000e 0xe3c42f80651141 0x21ca020c02d000e) (w 0xb442f804100ee 0x28bc016c0071142 0x126532802c8083 0x6543ef812d0f7d)) (q (w 0x12442f80a7017a 0x6445f804110e6 0x24aa016c007005a 0x155400980418076) (w 0x246446e8b5f08ae 0x1f945c6836b12b6 0x158a009c02d0d72 0x56404982f50076)))) (q (q (q (w 0xd9435c87e50026 0x30a024c02d123e 0x18140244047808e 0xd9417580031232) (w 0x2d7c00587468093 0x5d46d48b950026 0x2e01686b90fca 0x1e42009c04901ca)) (q (w 0x1a5415984450082 0x18142ae855504ba 0x163c46f89d30e36 0x1ae401682eb0006) (w 0xbac00180228083 0x12603288548047 0x2f54254800f079d 0x9c31980d11326))) (q (q (w 0xe8403a80ef02be 0x1dc0ca80470f66 0x1cc25784fd03ba 0xa8400c87090dba) (w 0x1040098049000e 0x3c452803c801f 0xc2013c00f10de 0x15cc0138031871e)) (q (w 0x2a013c00f0032 0x3c4378027114a 0x642b9800f0062 0x10403b88668017) (w 0x2c454801310f6 0x3e05580188017 0x156c6948adb0055 0xeec6bf40138016)))))) (q (q (q (q (q (w 0xae3028d16804f 0xec15284450025 0xac01386b90b4e 0x114a009c00b005a) (w 0x345c26d8adb0bca 0x1112013c00b0ab6 0x4c6bf80270d26 0x252005c02d0016)) (q (w 0x20404e80138d5a 0x4c03e4027800e 0x4e00380c10a6e 0x1f4a016c05d007d) (w 0x39442f8d4f0156 0x1c001800b0032 0x5144bc4031819e 0x199c332876d011a))) (q (q (w 0x237448c865f0aba 0x22544ad8e1d0292 0x2c35c8b4506d6 0xbac0728175000e) (w 0x18442d40318062 0x1cc016403b8062 0xe3c33f83251082 0x2c30a803b00f6)) (q (w 0xb600380311142 0xc638e873100d5 0x14c201dcb170015 0x2c31a887310ee) (w 0x163c42f403d800e 0x106003800b0c6a 0x218c14582ed012d 0x2acc16d832504ee)))) (q (q (q (w 0x18542d38b490076 0x5241ac803d0082 0x1ae401680190c6a 0x1f7a01dc0030016) (w 0x2c00c80ab00c6 0xec42f86b9000e 0x14f4299403b800e 0x12bc27e809917b6)) (q (w 0x6436e8d4f001e 0x1c001803b0016 0xf1c03981a6801f 0x147400c800f1762) (w 0x2c01d861512f2 0x1dc1758048801f 0x4a007c00f005a 0x353c3ed80138326))) (q (q (w 0x21bc452887f0032 0x2c00788a1005a 0xbc018400f800e 0xbe517800e805b) (w 0x1c0078a6510bd 0x2a416780a08063 0x642b98d4f0f06 0x185435c863d1ae2)) (q (w 0xac007403b8016 0x3ac4186803a8057 0x185433f802f0202 0x1f4a01dc00f0016) (w 0x353c01d88550026 0x2c00c80310056 0x72009c003005e 0x21cc05e87df08b6))))) (q (q (q (q (w 0x2c2b988871176 0x4c017800f0032 0x243ea400f800e 0xfc0f080c700ba) (w 0x1ec039808f002e 0x19fc192802b1a9e 0x2c00786151936 0x15a004c013005e)) (q (w 0x32c02240018002 0xca005c0090086 0x2842007c00b00e2 0x242009c04f0116) (w 0x4a00cc07b070e 0x7840284013813e 0x34402e809f0fd2 0x1cc03d80050052))) (q (q (w 0x4a015c009003b 0x278c044401380e6 0x78418182ff01de 0xac00c809d0026) (w 0x301c1c780730146 0x3c0ba807b0ba2 0x59c03f400f800e 0xbfc02a8843018e)) (q (w 0x27400981e10606 0x6403d80730146 0x21a446781468027 0x1a1200cc0090006) (w 0x184c25486490546 0x1b6c3d9886708e6 0x61c0c2898f0b06 0x1c42f833b0a52)))) (q (q (q (w 0x36642ff84e28057 0x40425485fd0a7a 0x2541e38766805f 0x1c02e84b10166) (w 0xce02c800a8063 0x22e401b802f117d 0x24241fb80b91176 0x1cdc17b86950d2e)) (q (w 0x34c61988031a8a 0x346c0908c231e46 0x3c08080330302 0x1c00c800b0006) (w 0x14dc44989fc8067 0x1c0c0cf801b0d8e 0x12a432481cf10ba 0xde003805d001a))) (q (q (w 0x15641fc81bb0cd5 0x1bc04d880b1026 0x5d43058d3b1e46 0x219c4bf88c501f6) (w 0x2c00187d3006e 0x3c430885f10c6 0x1c00480330032 0x6c519804c8017)) (q (w 0x12a43248703033e 0xb4365401b800e 0x219c4bf8965118a 0x9dc3fb82530036) (w 0x28b419d8d1f10ba 0x218400581810056 0x64019886310be 0x2322005c007001e)))))))) (q (q (q (q (q (w 0x1c0048c070026 0x2400e800a8033 0x59c02a809e8037 0x1cc06380170052) (w 0xc0c17f801b1086 0x3c1c7801903c6 0x59a005c00b00f6 0x4400b804f00aa)) (q (w 0x1fa2007c07b00e6 0x14039808700be 0x24005887d10d2 0x4141bf81e8802f) (w 0x44027808303c2 0x1403980a300fe 0x5c03d800b10fa 0x13fc02540058012))) (q (q (w 0x2943938ddc8023 0x21c02e86ad035a 0xe200bc07300fa 0x14006800b039e) (w 0x3be457c40198012 0x185440c801b8796 0x21bc42a887310ee 0x64003800b001a)) (q (w 0x91400a401d800a 0x1d4c01040158012 0x202c22b8283015a 0x6c33582570fee) (w 0x1f8c30a85a917ce 0x16c08080850fbe 0x7427f804b002a 0xc002800b001a)))) (q (q (q (w 0x1c00c84830ae6 0x3bbc0178874802b 0x21ec381800b10aa 0x14006803910e2) (w 0x4200cc0090016 0x22ba008c00501ae 0x6e42e83c11dde 0x1c42f8eef1171)) (q (w 0x8677784e6803b 0x74010814310c1 0x6c01a801f07ea 0x2c00680390006) (w 0x6e0048005198e 0x40401a817f0f8d 0x6c43388b50fce 0x3401c80190022))) (q (q (w 0x2400a80050016 0x35c00b88ac8023 0x25a200bc007000a 0x3c941ee8c2d0796) (w 0x169c293881516f6 0x1a5405b40198c2a 0x1cfc40585bb0ab2 0x8c79180d30586)) (q (w 0x37b4036802509d6 0x6e00c810102d6 0x1d41e580bf0169 0x17b402b401d952a) (w 0x1a40ff848f035a 0xa240ef8d29016a 0x1ed40c880270062 0x17429b80a5003a))))) (q (q (q (w 0x185443b86610272 0x21c4439800d10de 0x1f5200fc0070016 0x6443a801f0036) (w 0x215443988770202 0x54001800b10de 0x1c0088005001a 0x227c01a859c8033)) (q (w 0x36004800d008a 0x40401a817f0f7d 0x1c42f88ad0fbe 0x8619787fa803f) (w 0x743fb827b0159 0x1f8c01a87a9156e 0x6a00ec6150fba 0x14c00d40239162))) (q (w 0x40400e8023006a 0xf64146401b8016 0x19ac3fb827b07ba 0x1ecc2438ab7147e) (w 0x1f4c42e8021006a 0x3400f86150036 0xc0028019002e 0xe0048011002a))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,12953510022),(1,182),(2,254),(3,229),(5,65),(7,860288145148797060),(9,140202900717751),(61,1499315),(81,1458309),(88,140200686051463),(99,1417381),(241,15503646887),(1430,1148522920622260288),(1539,15436906723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2719865 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0xc0c59680c7001d 0x28c00581e305fe 0x2c4000400980f6 0xc0048c070026) (w 0x7000a 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h20 h28 h36 h44 h52 h58 h59 h60 h62 h64 h76 h79 h92 h106 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2719865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u92 92),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2700⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4084,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1202,Z2026,Z2906⟩,⟨(R u12 Z522 12),(R (R Z1390 u92 92) u123 123),Z2276,(R Z3263 u123 123)⟩,⟨(R u12 Z789 12),Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3703⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R u101 Z1901 101),(R u62 Z2771 62)⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,Z1226,(R Z2062 u100 100),(R u121 Z2934 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u85 Z1493 85),Z2333,Z3327⟩,⟨(R u21 (R u1 Z847 1) 21),Z1634,Z2486,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u101 Z1939 101),Z2824⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1277 121),(R u106 Z2155 106),(R u57 Z3118 57)⟩,⟨(R Z694 u142 142),(R u62 Z1520 62),Z2385,Z3506⟩,⟨Z925,(R u101 (R u65 Z1698 65) 101),Z2583,Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R u101 Z1987 101),Z2859⟩,⟨(R u106 Z492 106),(R Z1336 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z745 15) u143 143),Z1558,Z2409,Z3635⟩,⟨Z970,(R u36 Z1775 36),Z2626,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1041 u92 92),(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z288,Z4088,Z288,Z288⟩,Z1214,Z2031,Z2910⟩,⟨(R u15 Z530 15),Z1447,(R u37 Z2287 37),Z3310⟩,⟨(R u12 Z794 12),(R Z1600 u79 79),Z2466,Z3747⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4020 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1073 85),(R u37 Z1907 37),Z2795⟩,⟨⟨Z401,Z4129,Z401,Z401⟩,Z1231,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨(R u15 Z631 15),Z1503,(R u62 Z2345 62),Z3390⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1653 u92 92),Z2511,Z3896⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1111 85),Z1958,Z2837⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1294,(R u106 Z2160 106),(R Z3155 u126 126)⟩,⟨Z706,Z1532,(R u15 Z2389 15),Z3524⟩,⟨Z929,(R u36 Z1724 36),Z2590,Z3917⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z2875⟩,⟨(R u106 Z504 106),(R Z1340 u92 92),Z2203,Z3239⟩,⟨Z777,Z1562,Z2416,Z3645⟩,⟨Z981,Z1808,(R Z2642 u123 123),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1049 21),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z293,Z4092,Z293,Z293⟩,Z1218,Z2047,(R u57 Z2925 57)⟩,⟨Z558,(R u21 Z1458 21),(R u101 Z2311 101),(R (R Z3316 u124 124) u126 126)⟩,⟨Z818,Z1608,Z2473,Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4026 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R Z2804 u126 126)⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,(R u57 Z1245 57),(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1511,Z2359,Z3488⟩,⟨Z903,(R Z1657 u92 92),Z2548,Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u37 Z1969 37),Z2841⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2167 106),(R u62 Z3178 62)⟩,⟨Z721,Z1543,Z2394,Z3547⟩,⟨Z936,(R u106 Z1756 106),Z2594,Z3944⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4070,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1170 85),Z2009,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1358,Z2214,Z3251⟩,⟨(R u15 Z781 15),(R u15 Z1569 15),(R Z2432 u79 79),Z3663⟩,⟨Z985,(R Z1814 u100 100),Z2674,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),(R u101 Z1894 101),Z2766⟩,⟨⟨Z333,Z4096,Z333,Z333⟩,Z1222,Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u12 Z567 12),(R u85 Z1482 85),(R u101 Z2322 101),Z3321⟩,⟨(R (R Z825 u76 76) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2482,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4030 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u101 Z1935 101),Z2813⟩,⟨⟨(R u1 Z414 1),Z4141,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1265 121),(R u121 Z2109 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z671,(R u62 Z1515 62),Z2370,Z3496⟩,⟨Z921,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R u37 Z1974 37),Z2852⟩,⟨(R u12 Z471 12),Z1322,Z2181,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u15 Z731 15),Z1553,(R u15 Z2400 15),Z3598⟩,⟨(R Z959 u20 20),(R u36 Z1770 36),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨Z179,Z4074,Z179,Z179⟩,Z1191,Z2019,Z2896⟩,⟨(R u15 (R u12 Z518 12) 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2221 u123 123),(R Z3258 u123 123)⟩,⟨(R u15 Z785 15),(R u15 Z1573 15),Z2450,Z3670⟩,⟨Z1022,(R u36 Z1825 36),(R (R Z2694 u100 100) u124 124),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3997,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1038,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z284,Z4085,Z284,Z284⟩,(R Z1203 u20 20),(R u36 Z2028 36),Z2907⟩,⟨(R u15 Z525 15),(R (R Z1391 u92 92) u123 123),(R u37 Z2278 37),Z3298⟩,⟨(R u12 Z790 12),Z1588,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩⟩,⟨⟨⟨Z35,(R Z4017 u20 20),Z35,Z35⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),Z2776⟩,⟨⟨Z359,Z4126,Z359,Z359⟩,Z1227,(R Z2063 u100 100),(R u121 Z2939 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1496,(R u62 Z2339 62),Z3328⟩,⟨(R u21 (R u1 Z849 1) 21),Z1636,Z2487,Z3854⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,(R u85 Z1108 85),(R u101 Z1940 101),Z2829⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R u106 Z2157 106),(R u121 Z3143 121)⟩,⟨Z698,Z1521,(R u15 Z2386 15),Z3517⟩,⟨Z926,(R u101 (R u65 Z1703 65) 101),Z2586,Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),(R u101 Z1988 101),Z2862⟩,⟨(R u106 Z495 106),(R Z1337 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z746 15) u143 143),(R u15 Z1559 15),Z2411,Z3639⟩,⟨Z971,Z1782,Z2630,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4001,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1044 21),(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z290,Z4089,Z290,Z290⟩,Z1215,Z2035,Z2911⟩,⟨(R u15 Z531 15),(R u21 Z1449 21),(R Z2299 u173 173),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u12 Z795 12),(R Z1603 u79 79),Z2468,Z3749⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4021 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),Z2798⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,Z1235,(R u57 Z2083 57),(R u121 Z2943 121)⟩,⟨Z651,(R u62 Z1504 62),(R u62 Z2349 62),Z3415⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1654 u92 92),(R u121 Z2516 121),Z3898⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),(R u37 Z1959 37),Z2838⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1296,(R u106 Z2164 106),(R u62 Z3166 62)⟩,⟨Z718,Z1537,Z2390,Z3525⟩,⟨Z930,(R u36 Z1728 36),Z2591,Z3941⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4065,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u106 Z505 106),Z1341,Z2205,Z3240⟩,⟨(R u15 (R u12 Z778 12) 15),(R u15 Z1563 15),Z2420,Z3649⟩,⟨Z982,Z1809,(R Z2644 u123 123),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1052 21),(R u101 Z1890 101),Z2753⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1219,Z2051,(R u57 Z2926 57)⟩,⟨(R (R Z559 u76 76) u79 79),(R u21 Z1462 21),(R u101 Z2316 101),Z3317⟩,⟨Z819,Z1609,Z2478,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4027 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u101 Z1932 101),Z2806⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,(R u57 Z1248 57),(R u121 (R u106 Z2100 106) 121),(R u121 Z2981 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1512,(R u106 Z2362 106),Z3489⟩,⟨(R Z904 u20 20),(R Z1658 u92 92),Z2560,Z3902⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4049,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),(R u37 Z1970 37),Z2849⟩,⟨⟨(R u12 Z460 12),Z4164,(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2168 106),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z722,(R Z1548 u126 126),(R u15 Z2395 15),Z3551⟩,⟨Z954,(R u106 Z1758 106),Z2606,Z3945⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4071,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1171 85),Z2011,Z2887⟩,⟨(R u12 Z515 12),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2217 u123 123),Z3252⟩,⟨(R u15 (R u12 Z782 12) 15),(R u15 Z1570 15),Z2435,Z3665⟩,⟨Z988,(R Z1815 u100 100),Z2677,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4009,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),(R u101 Z1895 101),(R u62 Z2767 62)⟩,⟨⟨Z336,Z4101,Z336,Z336⟩,Z1223,(R Z2058 u100 100),(R u121 Z2931 121)⟩,⟨(R u12 Z576 12),(R u85 Z1487 85),Z2325,Z3322⟩,⟨Z830,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2483,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4033 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u101 Z1936 101),Z2814⟩,⟨⟨(R u1 Z415 1),Z4142,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1268 121),(R u106 Z2147 106),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z674,(R u62 Z1516 62),(R u106 Z2373 106),Z3500⟩,⟨Z922,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1141 21),(R Z1983 u167 167),Z2855⟩,⟨(R u12 Z473 12),Z1331,Z2183,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z734 15),Z1554,(R u15 Z2401 15),Z3601⟩,⟨Z967,(R u36 Z1771 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4075,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1192,(R u36 Z2022 36),Z2897⟩,⟨(R u15 (R u12 Z519 12) 15),Z1381,(R Z2222 u123 123),(R Z3259 u123 123)⟩,⟨(R u15 Z786 15),Z1580,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨Z1027,(R u36 Z1831 36),(R (R Z2697 u100 100) u124 124),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1039 u92 92),(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z285,Z4086,Z285,Z285⟩,(R Z1205 u20 20),(R u36 Z2029 36),Z2908⟩,⟨Z528,(R (R Z1392 u92 92) u123 123),(R u37 Z2281 37),Z3299⟩,⟨Z792,Z1592,Z2462,Z3745⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4018 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),Z1905,Z2791⟩,⟨⟨Z360,Z4127,Z360,Z360⟩,Z1228,Z2064,(R u121 Z2940 121)⟩,⟨Z618,Z1500,(R u62 Z2343 62),Z3384⟩,⟨(R u85 (R u65 Z862 65) 85),Z1641,Z2488,Z3866⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u85 Z1109 85),(R u101 Z1941 101),Z2830⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1282,(R u106 Z2158 106),(R u121 Z3144 121)⟩,⟨Z699,Z1527,Z2387,Z3519⟩,⟨Z927,(R u101 (R u65 Z1704 65) 101),Z2588,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),(R u101 Z1995 101),Z2863⟩,⟨Z502,(R Z1338 u92 92),Z2200,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z747 15) u143 143),Z1560,Z2413,Z3641⟩,⟨Z972,Z1785,Z2639,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z291,Z4090,Z291,Z291⟩,Z1216,Z2045,(R u57 Z2923 57)⟩,⟨Z532,(R u21 Z1452 21),(R u101 Z2304 101),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u12 Z796 12),(R Z1605 u79 79),Z2469,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4024 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u37 Z1910 37),(R Z2801 u126 126)⟩,⟨⟨Z403,Z4133,Z403,Z403⟩,(R u57 Z1239 57),(R Z2086 u42 42),(R u121 Z2944 121)⟩,⟨Z654,(R u62 Z1507 62),(R Z2351 u42 42),Z3417⟩,⟨Z883,(R Z1655 u92 92),Z2537,Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,(R u37 Z1960 37),Z2839⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1305,(R u106 Z2165 106),(R u62 Z3167 62)⟩,⟨Z719,Z1538,(R u15 Z2391 15),Z3545⟩,⟨Z932,(R Z1737 u42 42),Z2592,Z3942⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4066,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z506 u76 76),Z1352,Z2207,Z3241⟩,⟨(R u15 Z779 15),(R u15 Z1565 15),Z2425,Z3651⟩,⟨Z983,Z1811,(R Z2645 u123 123),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1057 21),(R u101 Z1891 101),(R u62 Z2764 62)⟩,⟨⟨Z300,Z4094,Z300,Z300⟩,Z1220,Z2052,(R u57 Z2927 57)⟩,⟨(R (R Z560 u76 76) u79 79),(R u85 Z1475 85),(R u101 Z2317 101),Z3318⟩,⟨Z823,Z1614,Z2479,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4028 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1933 101),Z2811⟩,⟨⟨(R u1 Z408 1),Z4137,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1251 57),(R u121 Z2102 121),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R Z669 u69 69),(R u62 Z1513 62),(R u106 Z2366 106),Z3491⟩,⟨(R Z906 u20 20),Z1659,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1132 21),(R u37 Z1971 37),Z2850⟩,⟨(R u12 Z462 12),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2169 106),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z723,(R Z1550 u126 126),(R u15 Z2398 15),Z3557⟩,⟨Z956,(R Z1761 u100 100),Z2610,Z3946⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4072,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1180,(R u36 Z2016 36),Z2889⟩,⟨(R u12 Z516 12),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2219 u123 123),Z3253⟩,⟨(R u15 (R u12 Z783 12) 15),Z1571,Z2437,Z3666⟩,⟨Z1016,(R u36 Z1819 36),Z2680,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),(R u101 Z1896 101),(R u62 Z2768 62)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4102,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1224,(R Z2059 u100 100),(R u121 Z2932 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2329,Z3323⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2484,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),(R u101 Z1937 101),Z2815⟩,⟨⟨(R u1 Z421 1),Z4143,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1271 121),(R u106 Z2152 106),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z677,(R u62 Z1518 62),Z2382,Z3501⟩,⟨Z923,(R u37 (R u1 Z1678 1) 37),Z2577,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z2856⟩,⟨(R Z484 u42 42),Z1334,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u15 Z736 15),(R u15 Z1556 15),(R u15 Z2402 15),Z3613⟩,⟨Z968,(R u36 Z1773 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3952⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4078,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1196,(R u36 Z2023 36),Z2902⟩,⟨(R u12 Z520 12),Z1384,(R u106 Z2250 106),(R Z3260 u123 123)⟩,⟨(R u15 Z787 15),Z1583,(R (R Z2457 u44 44) u176 176),Z3694⟩,⟨Z1028,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R Z2698 u100 100) u124 124),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3999,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1040 u92 92),(R u37 Z1874 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z287,Z4087,Z287,Z287⟩,Z1213,(R u36 Z2030 36),Z2909⟩,⟨(R u15 Z529 15),(R Z1393 u123 123),(R u37 Z2284 37),Z3300⟩,⟨Z793,Z1597,Z2463,Z3746⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4019 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1069 85),(R u37 Z1906 37),Z2792⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,Z1230,(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨(R u15 Z622 15),Z1501,Z2344,Z3388⟩,⟨(R u85 (R u65 Z868 65) 85),Z1642,(R u57 Z2490 57),Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1110 85),Z1957,Z2832⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R u106 Z2159 106),(R u121 Z3150 121)⟩,⟨Z702,Z1529,Z2388,Z3521⟩,⟨Z928,Z1712,Z2589,Z3914⟩⟩,⟨⟨⟨Z139,Z4061,Z139,Z139⟩,(R u85 Z1159 85),(R u101 Z1996 101),Z2869⟩,⟨(R u106 Z503 106),Z1339,Z2201,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z749 15) u143 143),(R u15 Z1561 15),Z2414,Z3644⟩,⟨Z980,Z1791,(R Z2641 u123 123),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1048 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z292,Z4091,Z292,Z292⟩,Z1217,Z2046,(R u57 Z2924 57)⟩,⟨Z554,(R u21 Z1456 21),(R u101 Z2310 101),(R (R Z3313 u124 124) u126 126)⟩,⟨Z817,Z1606,Z2472,Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4025 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u37 Z1911 37),(R Z2803 u126 126)⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,(R u57 Z1242 57),(R u121 (R u106 Z2093 106) 121),(R (R u121 Z2945 121) u123 123)⟩,⟨(R (R Z665 u69 69) u79 79),(R u62 Z1510 62),(R u106 Z2356 106),Z3420⟩,⟨Z901,Z1656,Z2541,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u37 Z1961 37),Z2840⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2166 106),(R u62 Z3168 62)⟩,⟨Z720,Z1540,(R u15 Z2392 15),Z3546⟩,⟨Z934,(R u106 Z1755 106),Z2593,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4069,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u85 Z1169 85),(R u101 Z2000 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z512,Z1353,Z2211,Z3247⟩,⟨(R u15 Z780 15),Z1566,(R Z2430 u79 79),Z3661⟩,⟨Z984,(R Z1813 u100 100),(R Z2646 u123 123),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),Z2765⟩,⟨⟨(R Z323 u5 5),Z4095,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1221,Z2053,(R u57 Z2928 57)⟩,⟨(R u12 Z566 12),(R u85 Z1481 85),(R u101 Z2320 101),Z3319⟩,⟨(R (R Z824 u76 76) u79 79),Z1620,Z2480,Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4029 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u101 Z1934 101),Z2812⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1256,(R u121 Z2106 121),Z3105⟩,⟨(R (R Z670 u69 69) u79 79),Z1514,(R u106 Z2368 106),Z3495⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),(R u37 Z1972 37),Z2851⟩,⟨(R u12 Z470 12),Z1319,Z2170,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z730 15),(R Z1551 u126 126),Z2399,Z3559⟩,⟨(R Z957 u20 20),Z1765,Z2613,Z3947⟩⟩,⟨⟨⟨Z173,Z4073,Z173,Z173⟩,Z1182,(R u36 Z2017 36),Z2893⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2220 u123 123),Z3257⟩,⟨(R u15 (R u12 Z784 12) 15),(R u15 Z1572 15),Z2439,Z3668⟩,⟨Z1019,(R u36 Z1822 36),Z2686,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u101 Z1898 101),(R u62 Z2770 62)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4124,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1225,(R Z2060 u100 100),(R u121 Z2933 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1490 85),(R u62 Z2332 62),Z3325⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2485,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4035,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u101 Z1938 101),Z2823⟩,⟨⟨(R Z429 u137 137),Z4144,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1274 121),(R u106 Z2154 106),(R u57 Z3117 57)⟩,⟨Z687,(R u62 Z1519 62),Z2383,Z3505⟩,⟨Z924,(R u101 (R u65 Z1692 65) 101),Z2579,Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R u101 Z1986 101),Z2858⟩,⟨Z491,(R Z1335 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨(R u15 Z743 15),Z1557,Z2403,Z3632⟩,⟨Z969,(R u36 Z1774 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3953⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4083,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1197,Z2025,Z2903⟩,⟨(R u12 Z521 12),(R (R Z1389 u92 92) u123 123),(R (R (R Z2274 u76 76) u100 100) u124 124),(R Z3262 u123 123)⟩,⟨(R u12 Z788 12),Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3701⟩,⟨(R Z1036 u92 92),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R Z2699 u100 100) u124 124),Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
