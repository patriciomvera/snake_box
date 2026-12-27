import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2671181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (lf 3288703013) (lf 7449731087) (lf 1859763)) (node (node (lf 11342651529) (lf 16643981408) (lf 11342651529) (lf 11342651529)) (lf 12550824083) (lf 9076798002144061571270) (lf 69827243532351)) (node (lf 14295670933) (lf 69823350956091) (lf 17114587351) (lf 3195179)) (node (lf 12953329809) (lf 12027664488512300269574) (lf 13429720636300764741676) (lf 3277179))) (node (node (node (lf 4630585349) (lf 125357211287616) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 1712335) (lf 16712130775)) (node (node (lf 927837190414786694) (lf 16912449643) (lf 927837190414786694) (lf 927837190414786694)) (lf 12752142502) (lf 1117012018962530456) (lf 17249067261)) (node (lf 118757524668552) (lf 1564847) (lf 1876069) (lf 3211583)) (node (lf 99517145063557) (lf 14027382921) (lf 69826438094895) (lf 139647641436176))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 14295916691) (lf 8523849851)) (node (lf 3422724115) (lf 12819325083) (lf 68725718605909) (lf 3293443)) (node (lf 14832607387) (lf 1153027620231151776) (lf 1062975421309026468) (lf 3244363)) (node (lf 15503532199) (lf 1695949) (lf 17248936145) (lf 139648178307096))) (node (node (node (lf 1188959098322862084) (lf 15772319828) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 106114751766673) (lf 119311307415701) (lf 68726792364093)) (node (lf 10182836929063844724740) (lf 139101174472891) (lf 1826911) (lf 3227927)) (node (lf 104464343318670) (lf 55531042021381) (lf 1108016365720617126) (lf 3211615)) (node (lf 385069) (lf 14027432133) (lf 811059) (lf 12080971828)))) (node (node (node (node (lf 286727) (lf 125356405981236) (lf 286727) (lf 286727)) (lf 7315234853) (lf 16040730831) (lf 16712114405)) (node (node (lf 11611021453) (lf 15301697636) (lf 11611021453) (lf 11611021453)) (lf 33538661720085) (lf 1108007568621101254) (lf 69827176415294)) (node (lf 1252013892092182534) (lf 12953575611) (lf 53332690051105) (lf 3326251)) (node (lf 319523) (lf 13893165191) (lf 15906676909) (lf 11275468816))) (node (node (node (lf 4630683653) (lf 136352327729216) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 14027432081) (lf 2089207)) (node (node (lf 2951623176328392572936) (lf 138555109113976) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16510337190) (lf 8255152219) (lf 17249067201)) (node (lf 155037179789339) (lf 1581121) (lf 59930430971973) (lf 3350935)) (node (lf 125906229502117) (lf 14564237449) (lf 16040911055) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 1925315) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 8043744303020015894674) (lf 8523833403)) (node (lf 3025491222364862709779) (lf 35738222026805) (lf 68725718556749) (lf 3178761)) (node (lf 14832607373) (lf 1597507) (lf 1892455) (lf 3178833)) (node (lf 15503515783) (lf 1794255) (lf 15906513073) (lf 548899))) (node (node (node (lf 92919001325703) (lf 14362083414) (lf 92919001325703) (lf 92919001325703)) (lf 12953460905) (lf 9002984002601856041108) (lf 563017030879117372)) (node (lf 117108257235091) (lf 106115557138605) (lf 69825498701911) (lf 3195163)) (node (lf 122058542678158) (lf 15369609413) (lf 893035) (lf 3342697)) (node (lf 483375) (lf 15906480325) (lf 2056437) (lf 14228455508)))) (node (node (node (node (lf 1204357) (lf 136351522422836) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 16040845519) (lf 16980549845)) (node (node (lf 918828891648401540) (lf 139653278580836) (lf 918828891648401540) (lf 918828891648401540)) (lf 32988905898004) (lf 119311441764505) (lf 141304358756543)) (node (lf 13745439023113) (lf 1581247) (lf 436900847076114464) (lf 3227955)) (node (lf 29140078338053) (lf 127008023109831) (lf 139104127590605) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 5839167571) (lf 2039929)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 16846135515) (lf 17249018049)) (node (lf 14698111123) (lf 35738289143856) (lf 486445941139456036) (lf 3342661)) (node (lf 1026919682362613892) (lf 114362498449544) (lf 16040714415) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 50583239802948) (lf 16980598971)) (node (lf 1220629) (lf 68723839311925) (lf 139103053766869) (lf 3326217)) (node (lf 990895282853200012) (lf 811075) (lf 495453140528414790) (lf 3293521)) (node (lf 97318121824393) (lf 1053962173398220994) (lf 130857723101360) (lf 786467))) (node (node (node (lf 92918464454789) (lf 15772336214) (lf 92918464454789) (lf 92918464454789)) (lf 3959857203) (lf 52232641470535) (lf 9445872513900345131196)) (node (lf 10268876933) (lf 139101174472877) (lf 12913153249393756520526) (lf 3227941)) (node (lf 53328528744465) (lf 15369543813) (lf 1941739) (lf 3342701)) (node (lf 10994736881380318609442) (lf 1695823) (lf 2056439) (lf 15436415078)))) (node (node (node (node (lf 106662426886276) (lf 13087801408) (lf 106662426886276) (lf 106662426886276)) (lf 11611185293) (lf 1712209) (lf 16443416757)) (node (node (lf 13892722831) (lf 138553901154406) (lf 13892722831) (lf 13892722831)) (lf 1098981675319574676) (lf 16711885013) (lf 9445881521099197104318)) (node (lf 17593863929864) (lf 17114341567) (lf 6913040483) (lf 3277117)) (node (lf 10773348923200854310916) (lf 14027382981) (lf 1957999) (lf 126453501706256))) (node (node (node (lf 13221666949) (lf 1597536) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 5839151123) (lf 136905708437720)) (node (lf 7674638256168252833928) (lf 8254906427) (lf 9224371956933029675162) (lf 3195139)) (node (lf 10805797013) (lf 35738154827808) (lf 130307497681061) (lf 3293511)) (node (lf 11745435815) (lf 745549) (lf 9372022478413690945710) (lf 10201423896))) (node (node (node (lf 891803995215036551) (lf 14227865684) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879702673) (lf 50583239688212) (lf 9372081034554964132026)) (node (lf 29138736029701) (lf 11658900736126696767532) (lf 14832804045) (lf 3227925)) (node (lf 14966595727) (lf 1859779) (lf 131407143297191) (lf 3178845)) (node (lf 792726454291169416) (lf 7315529805) (lf 1007715) (lf 1925155))) (node (node (node (lf 11342520453) (lf 15301640288) (lf 11342520453) (lf 11342520453)) (lf 12550840499) (lf 47834259308566) (lf 9445872510601273245884)) (node (lf 117108257235077) (lf 16980091061) (lf 14967070935) (lf 3227943)) (node (lf 1319057) (lf 8412670172895966150788) (lf 1941613) (lf 3342703)) (node (lf 1925295) (lf 6375989319) (lf 2056419) (lf 16912810108))))) (node (node (node (node (node (lf 155653) (lf 116560312827956) (lf 155653) (lf 155653)) (lf 4094042157) (lf 4058707078566841466894) (lf 1728691)) (node (node (lf 1207006484530044932) (lf 16912449632) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1482805) (lf 999917878962176198) (lf 69826438225983)) (node (lf 117110136283269) (lf 69823350956079) (lf 17114587343) (lf 3244331)) (node (lf 10805780625) (lf 12027736546106338197510) (lf 13429788191944845393964) (lf 3309947))) (node (node (node (lf 1409392645) (lf 126456722931776) (lf 1409392645) (lf 1409392645)) (lf 1433647) (lf 14027448465) (lf 2040055)) (node (node (lf 1187857) (lf 16913358972) (lf 1187857) (lf 1187857)) (lf 135252682358950) (lf 1794139) (lf 141304359002305)) (node (lf 118757994471560) (lf 17114325167) (lf 59930162520133) (lf 3277119)) (node (lf 125906229469349) (lf 14564253833) (lf 13503516619794991923246) (lf 10200834072))) (node (node (node (lf 2617319431) (lf 876611) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 14698602707) (lf 8389615707)) (node (lf 5570207763) (lf 16845889723) (lf 53332555767885) (lf 3318163)) (node (lf 14832377997) (lf 9445602264933595480224) (lf 1099004218327990436) (lf 3260747)) (node (lf 127004935774343) (lf 1679555) (lf 17248936113) (lf 1376291))) (node (node (node (lf 84122371432583) (lf 136353669906516) (lf 84122371432583) (lf 84122371432583)) (lf 12953460909) (lf 9003002018649834406084) (lf 68727664902236)) (node (lf 10182981044251920580612) (lf 12685107381) (lf 53332690034775) (lf 3277079)) (node (lf 122056529363086) (lf 11953868503918561476612) (lf 66527500755045) (lf 3244383)) (node (lf 368675) (lf 14832771277) (lf 679987) (lf 12886278208)))) (node (node (node (node (lf 548871) (lf 126455917625396) (lf 548871) (lf 548871)) (lf 4094009357) (lf 14966972615) (lf 16712114389)) (node (node (lf 13758505101) (lf 15772450916) (lf 13758505101) (lf 13758505101)) (lf 32988906012708) (lf 1108007568553951430) (lf 69826371108926)) (node (lf 1252047976952643590) (lf 12953575611) (lf 53332689952801) (lf 3211569)) (node (lf 417827) (lf 15503909063) (lf 16980484301) (lf 98965710602256))) (node (node (node (lf 4630814725) (lf 138551351017536) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 14027432081) (lf 16577781975)) (node (node (lf 2951695242168969052172) (lf 139654620758136) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 135252682358950) (lf 6376087635) (lf 17249050873)) (node (lf 1269907) (lf 35738356260913) (lf 57731139018789) (lf 3178821)) (node (lf 125906229436549) (lf 14564335753) (lf 16040911023) (lf 10201096216))) (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 35737416605713) (lf 1744981) (lf 114248139091603012690067514)) (node (lf 10403094675) (lf 68723839311931) (lf 12839366271999406669900) (lf 3211529)) (node (lf 846764701211852940) (lf 565315) (lf 61029942616135) (lf 3211601)) (node (lf 1035923583082487942) (lf 1925327) (lf 17248690353) (lf 1597475))) (node (node (node (lf 10268778631) (lf 125358687682646) (lf 10268778631) (lf 10268778631)) (lf 11879653521) (lf 9003002017000365523092) (lf 68726725247036)) (node (lf 12147925139) (lf 12953559221) (lf 69825498701903) (lf 3293467)) (node (lf 122058542629006) (lf 13758931077) (lf 909419) (lf 3178861)) (node (lf 876591) (lf 13758931085) (lf 2007267) (lf 14362673238)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 14966972559) (lf 16980549813)) (node (node (lf 1216014783430647814) (lf 15435915366) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 103915996881045) (lf 16711885015) (lf 9445881521099734106334)) (node (lf 17593863946260) (lf 17114341567) (lf 53332622835744) (lf 3277107)) (node (lf 55528894341157) (lf 118211393151111) (lf 139104127590573) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 14362001475) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 6107603027) (lf 141303956283609)) (node (lf 7674566190327676371080) (lf 4094124059) (lf 14832853147) (lf 1157564759124410560)) (node (lf 14698373275) (lf 35738289143840) (lf 468429893160960036) (lf 3162439)) (node (lf 1026919682631049348) (lf 118760544960648) (lf 140203773452463) (lf 10201333784))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 11208351879) (lf 11208351879)) (lf 11879702697) (lf 50583239802900) (lf 17114816731)) (node (lf 29138736029715) (lf 68723839311917) (lf 14832853205) (lf 3326221)) (node (lf 990895282450497676) (lf 1614019) (lf 495453140528414758) (lf 3162451)) (node (lf 97318121808009) (lf 1679437) (lf 1153052362329948336) (lf 15301640227))) (node (node (node (lf 9731907717) (lf 136353804124246) (lf 9731907717) (lf 9731907717)) (lf 3557187603) (lf 52232641372183) (lf 9445872513900345000124)) (node (lf 12147957909) (lf 16980123837) (lf 12913288357932669026382) (lf 3309861)) (node (lf 53330676293657) (lf 125908377247941) (lf 1958123) (lf 3211631)) (node (lf 1433773) (lf 5436465223) (lf 2023651) (lf 1376363)))) (node (node (node (node (lf 1089541) (lf 116561118134336) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 53331750412305) (lf 9298276040562678857908)) (node (node (lf 11745222791) (lf 139653412798566) (lf 11745222791) (lf 11745222791)) (lf 1098977826827436180) (lf 14564368537) (lf 9445881518900173848766)) (node (lf 87971199090824) (lf 1564859) (lf 106993846205060452603936802) (lf 3309885)) (node (lf 99517413531813) (lf 14564253893) (lf 69826438291535) (lf 15771762704))) (node (node (node (lf 13221798021) (lf 15301640259) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 102157552558725185994768402) (lf 140754200477912)) (node (lf 1204243) (lf 12819341499) (lf 1810525) (lf 3227907)) (node (lf 10403094669) (lf 106115691323553) (lf 130307497435301) (lf 3342663)) (node (lf 96218610196615) (lf 745551) (lf 17248936173) (lf 15771828248))) (node (node (node (lf 1122313) (lf 125358553464916) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 121510599237843) (lf 2072701)) (node (lf 46730922074117) (lf 11658900734477227950124) (lf 16980353237) (lf 3277077)) (node (lf 14966841505) (lf 1613893) (lf 1108016365720846534) (lf 3277149)) (node (lf 92919873962120) (lf 6241755205) (lf 1007699) (lf 16643981347))) (node (node (node (lf 92919001391241) (lf 15435874400) (lf 92919001391241) (lf 92919001391241)) (lf 12148170899) (lf 51682885550102) (lf 2089087)) (node (lf 117110136316053) (lf 16980091053) (lf 17114587355) (lf 3309863)) (node (lf 1581217) (lf 1630279) (lf 68726792429645) (lf 3252619)) (node (lf 1925307) (lf 7449731143) (lf 2056403) (lf 17047027838))))) (node (node (node (node (node (lf 286725) (lf 117659824472116) (lf 286725) (lf 286725)) (lf 7315267629) (lf 14027448519) (lf 9224480056518695862450)) (node (node (lf 9731940485) (lf 17046683744) (lf 9731940485) (lf 9731940485)) (lf 33538661834789) (lf 1108007568621101266) (lf 69827176546398)) (node (lf 47830433718291) (lf 1432179870104240174) (lf 1144036915530088654) (lf 3260715)) (node (lf 12953329817) (lf 14430101703) (lf 16980484325) (lf 83572547584016))) (node (node (node (lf 4630618117) (lf 12885778496) (lf 4630618117) (lf 4630618117)) (lf 3288719399) (lf 14027448465) (lf 17114783975)) (node (node (lf 44533509398537) (lf 17046683755) (lf 44533509398537) (lf 44533509398537)) (lf 16510337202) (lf 6376104027) (lf 17249067257)) (node (lf 972865490711117960) (lf 2089151) (lf 59930162520101) (lf 3309887)) (node (lf 125905424130181) (lf 14564335813) (lf 13503584176538449985582) (lf 11275534360))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 14430134419) (lf 8389615675)) (node (lf 3422740499) (lf 9224227824150620029082) (lf 68725987057749) (lf 3326211)) (node (lf 12684796045) (lf 1153027620231053472) (lf 9003074083391570215076) (lf 3293515)) (node (lf 11745419399) (lf 1794253) (lf 17248919761) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 138552693194836) (lf 92918464454791) (lf 92918464454791)) (lf 11879686289) (lf 8117540287063797563540) (lf 68727664902204)) (node (lf 10182981059645083369476) (lf 139100906021045) (lf 69825498701915) (lf 3293463)) (node (lf 122058542678170) (lf 11953940561512599404548) (lf 197920146923622) (lf 3318163)) (node (lf 483373) (lf 15906513101) (lf 67076786634802) (lf 1376323)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 16040714439) (lf 16712114357)) (node (node (lf 13758472325) (lf 136354743648356) (lf 13758472325) (lf 13758472325)) (lf 32988906012692) (lf 14564384981) (lf 141304358985919)) (node (lf 1253401) (lf 140200686117051) (lf 53332622934096) (lf 3162419)) (node (lf 811043) (lf 14430036103) (lf 16980484269) (lf 105562780467216))) (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 1712273) (lf 2023655)) (node (node (lf 97316510998665) (lf 139654889193596) (lf 97316510998665) (lf 97316510998665)) (lf 1531963) (lf 4501428942933745877018) (lf 141304224751809)) (node (lf 1532059) (lf 35738356260897) (lf 59930162274341) (lf 3227973)) (node (lf 810742502202318980) (lf 118761216065732) (lf 17114718415) (lf 13087473688))) (node (node (node (lf 4765048839) (lf 16644595832) (lf 4765048839) (lf 4765048839)) (lf 1369121227842879504) (lf 51132995624981) (lf 17114833147)) (node (lf 14161191059) (lf 68723570860085) (lf 12839492374438441861196) (lf 3227913)) (node (lf 990879889287708812) (lf 581699) (lf 61029808365639) (lf 3244369)) (node (lf 97318121824421) (lf 1794243) (lf 140753462198480) (lf 14227767331))) (node (node (node (lf 11342520455) (lf 126458199326806) (lf 11342520455) (lf 11342520455)) (lf 12953460881) (lf 9003002018649834291348) (lf 141304224653533)) (node (lf 14295408787) (lf 139101174472885) (lf 69825364451415) (lf 3178789)) (node (lf 1318945) (lf 15369674949) (lf 876643) (lf 3244397)) (node (lf 483363) (lf 15906611405) (lf 2007251) (lf 1376352)))) (node (node (node (node (lf 1597575) (lf 139650057355316) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 16040714383) (lf 16443547861)) (node (node (lf 9731956871) (lf 15772467302) (lf 9731956871) (lf 9731956871)) (lf 846776247694688404) (lf 14564384921) (lf 9445881521099734106302)) (node (lf 13745371906056) (lf 12953575599) (lf 53332488618016) (lf 3309875)) (node (lf 55528894275589) (lf 127008023044231) (lf 139104127393965) (lf 9664462864))) (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 5704933395) (lf 1153058410315284696)) (node (lf 7674638256168252850316) (lf 8254890043) (lf 14967070931) (lf 3162371)) (node (lf 12550627475) (lf 292768064666468384) (lf 486444291670442020) (lf 3211591)) (node (lf 1368103) (lf 118761216065672) (lf 131407143362735) (lf 125354526933016))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (lf 106114751783057) (lf 46734747664404) (lf 17114816699)) (node (lf 46730922074131) (lf 68723570810925) (lf 16980353243) (lf 3326223)) (node (lf 990895282853150860) (lf 1630403) (lf 468430992672604198) (lf 3277139)) (node (lf 792726454291169416) (lf 5436448837) (lf 140753461969072) (lf 15435874339))) (node (node (node (lf 92919001325701) (lf 138552827412566) (lf 92919001325701) (lf 92919001325701)) (lf 11289668610479358230546) (lf 51682885648454) (lf 9445872513899808129212)) (node (lf 14295441557) (lf 12685058221) (lf 12913288357382577635406) (lf 3326245)) (node (lf 53330676293649) (lf 117111747289221) (lf 1925347) (lf 3285391)) (node (lf 1532077) (lf 6376005711) (lf 2023635) (lf 1925288)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 53331750395921) (lf 17114800375)) (node (node (lf 13892706439) (lf 16643981419) (lf 13892706439) (lf 13892706439)) (lf 9002857884217955877012) (lf 136903762026649) (lf 9408965512754617893054)) (node (lf 972865490711117960) (lf 17114325179) (lf 15504023779) (lf 3326269)) (node (lf 95119098552453) (lf 13356277897) (lf 69826438291503) (lf 136349106503696))) (node (node (node (lf 7231862348606289805445) (lf 15302418532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 14430150867) (lf 140754200461528)) (node (lf 1543675923) (lf 12685107379) (lf 53332555817045) (lf 3252619)) (node (lf 12684845197) (lf 869299194305052832) (lf 1099008066820260036) (lf 3162443)) (node (lf 127005338443943) (lf 745539) (lf 16040960209) (lf 136349643374616))) (node (node (node (lf 13745036271623) (lf 126458065109076) (lf 13745036271623) (lf 13745036271623)) (lf 97318390276241) (lf 119311307530389) (lf 68727732019293)) (node (lf 46732801155093) (lf 106115557187765) (lf 16980353229) (lf 3326229)) (node (lf 14966546575) (lf 55531042086981) (lf 1108016365720846502) (lf 3293533)) (node (lf 96768366002312) (lf 7315497029) (lf 1007667) (lf 16912449571))) (node (node (node (lf 10268844169) (lf 876640) (lf 10268844169) (lf 10268844169)) (lf 1532083) (lf 122610110881991) (lf 69827243663455)) (node (lf 12147925125) (lf 9298023808194401697964) (lf 140202699579599) (lf 3326247)) (node (lf 10805780625) (lf 56630687948871) (lf 68726792429613) (lf 3187075)) (node (lf 128655344124076) (lf 5302181903) (lf 2056371) (lf 105565196386356))))) (node (node (node (node (node (lf 155655) (lf 12080382004) (lf 155655) (lf 155655)) (lf 4094009381) (lf 14966989007) (lf 16980582645)) (node (node (lf 112709673787525) (lf 126459138850916) (lf 112709673787525) (lf 112709673787525)) (lf 29140480991253) (lf 1108004270019068102) (lf 69827176546366)) (node (lf 47830433718279) (lf 1432213954964701230) (lf 53332690051153) (lf 3309867)) (node (lf 303139) (lf 15503843527) (lf 15906676941) (lf 9663963152))) (node (node (node (lf 2483200005) (lf 15772155968) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 1712333) (lf 17114783959)) (node (node (lf 1771031555610981269512) (lf 17047576702) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 16510238886) (lf 6241869907) (lf 141304358969537)) (node (lf 155035032051730) (lf 17114325167) (lf 55531981545509) (lf 3326271)) (node (lf 99517413499013) (lf 14027366537) (lf 17114718439) (lf 98966247473176))) (node (node (node (lf 1543626759) (lf 1597547) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 14698569875) (lf 8523833435)) (node (lf 5570224147) (lf 1548349) (lf 68725987057741) (lf 3350935)) (node (lf 14832607381) (lf 1153027620096835744) (lf 1099008066820014244) (lf 3342667)) (node (lf 15503581351) (lf 1695939) (lf 17248919729) (lf 12885426211))) (node (node (node (lf 9731907719) (lf 139652204838996) (lf 9731907719) (lf 9731907719)) (lf 106114751733905) (lf 9003002018649834406036) (lf 68727664771132)) (node (lf 10268876947) (lf 16980091067) (lf 53332690001999) (lf 3326231)) (node (lf 999903581619568782) (lf 14295867589) (lf 1925227) (lf 3309923)) (node (lf 385059) (lf 14832738501) (lf 2023669) (lf 1597608)))) (node (node (node (node (lf 1106053) (lf 15772057652) (lf 1106053) (lf 1106053)) (lf 3984766962290204639244) (lf 13893165199) (lf 16980549861)) (node (node (lf 13758734477) (lf 138553766936676) (lf 13758734477) (lf 13758734477)) (lf 29140413874196) (lf 136903762043093) (lf 141304358887615)) (node (lf 18143619768341) (lf 12953575599) (lf 53332622934048) (lf 3195187)) (node (lf 1351717) (lf 15503777927) (lf 15906480301) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (lf 4228243471) (lf 1728595) (lf 2023639)) (node (lf 114908697043081) (lf 4228358203) (lf 14967087323) (lf 17249050817)) (node (lf 1794203) (lf 35738356162593) (lf 486445941139456068) (lf 3293509)) (node (lf 1026915284316102788) (lf 972891882010476680) (lf 17114718383) (lf 116558433779736))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 106114751783081) (lf 51132995510293) (lf 16980599003)) (node (lf 945853788618653843) (lf 35738221977645) (lf 12839492372788973043788) (lf 3293449)) (node (lf 990895282853200020) (lf 680003) (lf 61029808136231) (lf 3260753)) (node (lf 92919941079177) (lf 1925339) (lf 140753462198448) (lf 14362001443))) (node (node (node (lf 84122371432581) (lf 14362173526) (lf 84122371432581) (lf 84122371432581)) (lf 1466419) (lf 1761367) (lf 9445872513900345131228)) (node (lf 117110136283283) (lf 12953559213) (lf 69825364418639) (lf 3195173)) (node (lf 35736342700049) (lf 14295801989) (lf 1007723) (lf 3309933)) (node (lf 876603) (lf 8707854109071898083468) (lf 2007219) (lf 15302197348)))) (node (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 8781650092566125265038) (lf 16443547829)) (node (node (lf 11745239183) (lf 136354877866086) (lf 11745239183) (lf 11745239183)) (lf 1098981675319574692) (lf 136903762043033) (lf 9445881521099733975230)) (node (lf 17593863946248) (lf 140200686117039) (lf 1859683) (lf 3178813)) (node (lf 10773132750418740527108) (lf 8486466157489704943750) (lf 9298226494919463764140) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 786499) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 6107619411) (lf 140754200477940)) (node (lf 7674638256168252850312) (lf 4228341811) (lf 14967070875) (lf 3187075)) (node (lf 14698373275) (lf 35738289045536) (lf 486445941139210276) (lf 3227975)) (node (lf 1324083581831888902) (lf 118761216049288) (lf 140203773255855) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 117661971955796) (lf 13356032135) (lf 13356032135)) (lf 12953460911) (lf 414377900465750036) (lf 16846119099)) (node (lf 46732801122323) (lf 11658630518499585720364) (lf 139103053717709) (lf 3178773)) (node (lf 14966595739) (lf 1728707) (lf 495452590436827174) (lf 3342675)) (node (lf 96768366002340) (lf 6241787981) (lf 140753327751344) (lf 876579))) (node (node (node (lf 10268778629) (lf 139652339056726) (lf 10268778629) (lf 10268778629)) (lf 1482931) (lf 51682885648406) (lf 9335178535360133824700)) (node (lf 99516071190661) (lf 139100905971885) (lf 140202699612375) (lf 3211559)) (node (lf 1319065) (lf 125908377182341) (lf 2056427) (lf 3309935)) (node (lf 1532079) (lf 7449747535) (lf 2023603) (lf 16644374648)))) (node (node (node (node (lf 2483101701) (lf 12885688384) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 1513254010252525584) (lf 16712130791)) (node (node (lf 13892968591) (lf 16644923512) (lf 13892968591) (lf 13892968591)) (lf 1098981675319459988) (lf 16711884953) (lf 141304359002361)) (node (lf 118757994471572) (lf 17114325179) (lf 1053968771944571074) (lf 3162431)) (node (lf 125905692598437) (lf 14564335815) (lf 61029808201775) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 12819226767) (lf 14698586323) (lf 2056315)) (node (lf 1812111379) (lf 16845873339) (lf 68725987057755) (lf 3260675)) (node (lf 14832328845) (lf 1153027620231151792) (lf 1099008066820260004) (lf 3195211)) (node (lf 11342766215) (lf 12175328519692063703106) (lf 16040960177) (lf 138548666662936))) (node (node (node (lf 13745036271621) (lf 14227955796) (lf 13745036271621) (lf 13745036271621)) (lf 11879686313) (lf 121510599237781) (lf 68727732019261)) (node (lf 46732801122309) (lf 12953559227) (lf 1135028616763703500) (lf 3211543)) (node (lf 14966841487) (lf 46734412128261) (lf 1108012517094375590) (lf 3342685)) (node (lf 96768365985928) (lf 7315628109) (lf 811091) (lf 17046683683))) (node (node (node (lf 11342585993) (lf 1925216) (lf 11342585993) (lf 11342585993)) (lf 1466515) (lf 135804250415303) (lf 69827243663423)) (node (lf 14295408773) (lf 1564735) (lf 14967038159) (lf 3162411)) (node (lf 12953329817) (lf 56630687883271) (lf 13429788191944845590604) (lf 3219847)) (node (lf 1417261) (lf 7449862223) (lf 1859795) (lf 12080144436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11d2325c56f0c95 0x19da457c37d09ce 0x17dc15448b189b6 0x17bc14f42a18542) (w 0x69c17a8295852a 0x9dc15242a981fa 0x3f40d082949167 0x22de3208688916b)) (q (w 0x114245cc43108ed 0x7f245dc6630bb6 0x1a22186c30d062e 0x17a433a43178bb6) (w 0x37414646758cf2 0x22f617582988cf3 0x22fe31384fd0901 0x54a460c4c70a1d))) (q (q (w 0xaaa1f5c3eb07ce 0xc8c34a88c3847a 0x19d417382fb03fa 0x15042f58546918b) (w 0x151e0e8833c8a83 0x1572463c2430141 0x11da464c5f70c02 0x17b423248cb8bc6)) (q (w 0x1934337446588da 0x114a466c61108db 0x189c24248cf8862 0x4ac075814a91a3) (w 0x120c2fa848891a7 0xa6246ac3850907 0x1a7c23648d78bce 0x1614404446d8c0e)))) (q (q (q (w 0x161442d48d99026 0xc540fe48db90ca 0x5fc09148dd8616 0x238628c855091bf) (w 0x238e40884991005 0x239641484991035 0x239e24f849b10c5 0x239c3de84990f5d)) (q (w 0x1ecc24f888091d3 0x23b624d880291d7 0x23be32686a30ce5 0x18f631e85e70c75) (w 0x19ca478c77f0e7d 0x10c423a48f38c9a 0x23de305863491eb 0x216247cc69f0c79))) (q (q (w 0x177c23a48fb8936 0x23fe19282a091fb 0xc9415249018382 0x161429e49038c52) (w 0x241e1c5855e920b 0x121a484c9031059 0x1904342490b8716 0x11d42ed8684921b)) (q (w 0x24461b38462921f 0x1a1a489c43108a9 0x193433849158c82 0x246613b8902922f) (w 0x189c280838d0911 0x68c44581fc8913 0xe34241491b8336 0x247e2b18878923b))))) (q (q (q (q (w 0x48a374c77f0dd1 0x1b7c084492182ee 0x24960bb81609247 0x46a493c19b03f9) (w 0x96c0fe492982ee 0x24b61b384649257 0x58a497c269068d 0x181c409493182ee)) (q (w 0x188c31c49338c1a 0x24de2c28674926b 0x218a361c6c30dc9 0x200a372c6070c22) (w 0x1d1249cc6130c22 0x7c41df87070eca 0x24f62d781fc9277 0x6fc153493f8ae6))) (q (q (w 0x250e30687e09283 0x243a4a2c27b0531 0xcfa1fec3fd0802 0xe3400c440184d2) (w 0x251e0cd8294921f 0x19ca4a4c2ff0549 0xd124a5c61305da 0x19ca4a6c17f0632)) (q (w 0x1c224a7c4bb058e 0xa92384c1f10d8e 0x6fc15049518c52 0xa924aac31112a7) (w 0x184c339495784fe 0x1404468495985f2 0x25760bb811c92b7 0x200a370c77b0dc1)))) (q (q (q (w 0x119a4afc0f301ea 0x258e26d89618c22 0x12124b2c2770531 0xf841da496782b6) (w 0x1b1c37349698766 0x7f24b5c1090dcf 0x213400c496d8422 0x13742c58674909b)) (q (w 0x125424f887292df 0x25ce1c6848692e3 0x25d613f812b019d 0x9fc00c497781da) (w 0x25ee316856092f3 0xbe414c497d8382 0x26060dc82a092ff 0xa924c1c31d03f9))) (q (q (w 0xd5448749858622 0x9a43578346921f 0x262607a87e8930f 0xa9a4c5c6470d11) (w 0x12e24c6c5f50c06 0x39c00c498f8c9e 0x264e31482a69323 0x7c24cac5e308a9)) (q (w 0x70c0ee47078e0e 0x266620685b8932f 0xa9a4cdc3e90b99 0x704316838f12f2) (w 0x23142f7866e92f3 0x111c09884b8918b 0x267e12f81de933b 0x175a4d0c2690689)))))) (q (q (q (q (q (w 0x11da4d1c58d04be 0x184c4bf49a5862e 0x9a40ee497f84ee 0x26a626c892c934f) (w 0xeda4d5c1c10fd5 0x26424d6c41900b6 0x3c4092499181e2 0x26c60e087e8935f)) (q (w 0x102c25bc4b70a09 0x150a282c16902c2 0x195c30249b386da 0x26de2f1828c936b) (w 0x168c1df88f10ee5 0x1a4a4ddc3031373 0x1dec35d49bd8c9a 0x27060068703137f))) (q (q (w 0x270e17282f703f9 0xefc00689bf0e81 0x27162fe869c937f 0x1e92493c9270535) (w 0x1dec3a049c78382 0x272e2ec85309393 0x11d24e6c2770535 0x5d428a49cf89d2)) (q (w 0x4bc26a84b893a3 0x27562c8853c93a7 0x275e17382fb03f9 0x33a362c6c70d89) (w 0x194c30246c784f6 0x11442ef852e93b3 0xc6c10b81fc93b7 0x9dc459829b0532)))) (q (q (q (w 0x277e075801893bb 0x2786228835b0a79 0x25fa4a2c0eb1289 0x9f40fe49e381d6) (w 0x279e07e897e93cb 0x198a05fc0bf024d 0x190433349e98c82 0x27b60c7828e93d7)) (q (w 0x17324f7c1730a1d 0x18d24f8c5d5042a 0x27c42cb49f38932 0x19540fe45978b9a) (w 0x27de168833893eb 0xd1c1a282ef11b9 0xd024fdc17b13f3 0x27f60fe88dd05be))) (q (q (w 0x324ffc60d0c6d 0x14f235dc6bd0d76 0x7043fd46bd8c12 0xa3c2f184529403) (w 0x281609681649407 0x23d2503c2c70ccd 0xb443334a0989d2 0x283638487789417)) (q (w 0xa92507c3dd0cc5 0x1162508c1c713ca 0x9dc14b4a1381a2 0x285e0de81fc942b) (w 0x7c250cc2ff0d0d 0x6a450a49c19382 0x28762ee828c9437 0x282e50582d101ba))))) (q (q (q (q (w 0x7c250fc7e30fc2 0x176c33147038e06 0x17642974a2188a6 0x1d063a083be9447) (w 0x7f216ec2dd03f9 0x209c171c2f505c6 0x17f415f8926944b 0x176c33342bf8aee)) (q (w 0x1aac456492788a2 0x4bc25c4a278d4a 0x28ae32984fb1453 0xa62516c1790171) (w 0x85c14c4a2f806e 0x28ce06e828e9463 0x14fa51ac12d0589 0x17743444a378b26))) (q (q (w 0x1adc35a800c9473 0x1ade0e087f88d6b 0x277a51dc3110679 0xb8c50a8299006e) (w 0x37446749df84ee 0x250c51fc4c5147b 0x250e0e087eb0382 0x1f824fac57713e9)) (q (w 0x277a520c1c11232 0x29044538815038e 0x273c4a1805706aa 0x28ca4a1c43106f6) (w 0x250a4efc1870316 0x250e4d584c5147a 0x1ada520c4e10a1d 0x1ade4e3838b1286)))) (q (q (q (w 0x28024a1c1c10fc5 0xdec21889cf0d3e 0x280613e82c4938f 0xe2c35b89c71355) (w 0x271e32686949357 0x181c521c61f0c6d 0x283235bc6b71356 0x1a2411885a30602)) (q (w 0x1adc4d849ab8d0a 0x26c624c86388d6f 0x2762506c3770a85 0xc9434e49d9888e) (w 0x291e2f782a4948b 0x53a524c0d90231 0x22405a4a4b8256 0xa342ee8666949b))) (q (q (w 0x294613782a4949f 0x1fea529c37708c9 0x181252ac7eb09d2 0x25da52bc44104fe) (w 0xc7c34e49778882 0x182c30f89b094b3 0x18e235bc6b714b7 0x182c31c4a5d893e)) (q (w 0x1ec05b449d893a 0x2986097814e94bf 0x18f231dc49f0c75 0x5dc08f4a63893e) (w 0x58a4c8c99114cb 0x18cc4c84a678196 0x264635b805706aa 0x2972534c4970fd5))))))) (q (q (q (q (q (q (w 0x264435b8a6b8c3e 0xefc47887609323 0x195452c44f589ea 0x23c611d80a08cab) (w 0x296624f80810249 0x2962536c4e11489 0x27144814a6f82ee 0x183431c49c5864a)) (q (w 0xb7617482dc94e3 0x29c252fc26b14bd 0x187c31d4a73893e 0x1fb231dc9910d6e) (w 0x1dc1db46b78382 0x29d621e84689323 0x26c235bc63b0d6d 0x123c31c49b18c16))) (q (q (w 0x84414b4a778c16 0x85610a86710bfa 0x9dc50a803711ad 0x25c05b4a798bce) (w 0x28be5178a1494f7 0x18bc53ec445090d 0xb7c17781fc94ff 0x2a0e28c85529503)) (q (w 0x7d413c81af052d 0x2a1e02b82a6950b 0x2a262cd859d1275 0x48a545c2390395) (w 0x2a1c5454a8d809e 0x2a1e24382a7054a 0x27e4131825713f9 0x115e1ae845693f3)))) (q (q (q (w 0xd041a3826311b9 0x26be03b89ae93fb 0x2372545c6090c71 0x2a3e1a0834704c2) (w 0xa62548c0970489 0x71c1514a938bfa 0x18a418982a2952b 0x2a662c28670952f)) (q (w 0x157a4b6c23512d9 0x9e44b64a9b80a2 0xa7e1a38299053e 0xa6a54ec09b02d1) (w 0x3254fc5eb0c02 0x72415346c58d8a 0x2a8e04b81689543 0x260a552c095016d))) (q (q (w 0x6ac14d49838646 0x8e41534aa78c2e 0x22ca554c2771166 0xe3c1da4aab8c5a) (w 0x28c6518829a955b 0xc84150823b02d1 0x2abe28c85548477 0x2772558c63f0ced)) (q (w 0x18a445949dd9552 0x26420b4ab38626 0x2ade4fa8694956b 0x2ae602780530161) (w 0x2aee2c383690a79 0x2af617882e103f9 0xa8255fc51d0ab5 0x16bc4fa4ac18622))))) (q (q (q (q (w 0x1cb2561c69b0d2e 0x27261b283bf1392 0x151633785f90a89 0x27d40fe831f0d2d) (w 0x17f42b88670958b 0xbb41a08299053e 0x1a642f8869a853f 0xd410c81ae8d33)) (q (w 0x231e20a88c68d37 0x1962478c05311e1 0x15cc2dc46598aee 0xe5e1aa83968b73) (w 0x112228fc3590a3d 0xd4c1bc444986ae 0x26662b9899886f3 0x22ca563c60d1429))) (q (q (w 0x18344e64ac98c46 0x27fe31189fe939b 0x22f253bc62114ed 0x15a42bf4acb81e6) (w 0x160e2b485828aff 0x235a2c0c5690b01 0x6240db48d78bee 0x9d60c58274836f)) (q (w 0xd9221dc34f0875 0xd341c043658696 0xe0e1a683828703 0x16920cbc187032d) (w 0xd2c1b145a58ad6 0x168e2b585a286c7 0x66228dc56d0a35 0x1b44cb4199830e)))) (q (q (q (w 0x26ce30a89b2932f 0xa9251bc60f146d 0x18545064acd8c46 0x291e3118a46941b) (w 0x8522a2c60f0a89 0x18b4508421585ee 0xafe2f482be9423 0x115a547c181151d)) (q (w 0xd544bc44578992 0xff627783fc92f3 0x2312544c56b1511 0x1b0400648c58c9a) (w 0x1ae635c800c8d83 0x7c2006c6bf0019 0x1c040f846bf8dfe 0x7c638281f08dff))) (q (q (w 0x9d2380c71104e9 0x1c3c13a47058e26 0x1c4638a82748e1f 0xefa13ac70d04e9) (w 0x1cfc1df470d8e7a 0x1c563a183be8e27 0xefa39ec745077d 0x1d5421d43bf8e8e)) (q (w 0x1d0e3ab843a8e7f 0x146a21dc7530875 0x1e04325451b8ece 0x192e3c1864a8e8b) (w 0x1cca38fc77d0e3d 0x1df435f47338efa 0x9d63be82748d7f 0x10ea386c77d0e19)))))) (q (q (q (q (q (w 0x1dfc377443b8efa 0x1ae63bf86b88ddf 0x1c3a37fc77f0dfd 0x1dfc389470f8efe) (w 0x1b363bd86cc8e27 0x1bc236cc77b0db1 0x1dec37c46f18ef6 0x1cb63bd872c8df3)) (q (w 0x1c0239bc77b0e6d 0x1dd43a747018ef6 0x363ba800c8e8f 0x1c520f8c77503e1) (w 0x1d9436747158eea 0x1bae3b286ea8d9f 0x1ce2397c7650e5d 0x1d943a847398eca))) (q (q (w 0x1d463b2875c8e9f 0x1cf2360c7650d81 0x1ca4393473d8eca 0x1b5639486d48e4f) (w 0x1bf237ac7290de9 0x1ca436846fd8e52 0x1b7639486dc8da3 0x1b4a38ec7290e39)) (q (w 0x212400c46d38e52 0xf1e1e380188e53 0x621abc3570031 0x1f2c00c435386a6) (w 0x1d5642380188ea7 0x621a4c3490031 0xd6400c435586aa 0xf0e1e1801886b3)))) (q (q (q (w 0x621e6c3cd0031 0x20f400c47578fce 0x1d9641880188ebb 0x623b3c8190031) (w 0x215400c477590a2 0x1df641a80188ef7 0x623bfc8410031 0x20e400c47818f5a)) (q (w 0x1eb640080188f07 0xf4200cc78f0031 0x4c1e84017802e 0x5600a83d08027) (w 0x8521e8c18d0a35 0x284415042158c26 0x1e3e3178a868a37 0xa3a3e5c6291189))) (q (q (w 0x9c44e047e78bc2 0xbc0d7480184e6 0x213240cc29b1462 0x227c0098015002e) (w 0x704316855e9063 0x20e610f8672906b 0x265c0ed82110365 0x260c4a8483d8386)) (q (w 0x211e0d0829a9083 0x6fc1ab484984ee 0xc744b64851931a 0x23240ee81db0546) (w 0xc760e086290b4e 0x157242ac5a71191 0x28462d388c58382 0xd12543c6290a3a))))) (q (q (q (q (w 0x2ae41534acf861e 0xdc14b4ad18c5e 0x8d40fe8a8504f2 0xa7c1a38341042a) (w 0xa7e3958362842b 0x2a1629885d90cc5 0x2b4e21a8433137d 0x177c14a818f0a65)) (q (w 0x2b5622c845101a2 0x1a5a56bc9950519 0x184c10a4ad98c9a 0x86c0d7421585da) (w 0x17f414b8299006e 0x7f256dc6750ce6 0xcf212ac26104aa 0x13740a8426185fe))) (q (q (w 0x262e272898a95bb 0x121a56fc0eb0ec9 0x9e451a4ae18bf6 0x13e422189d295c7) (w 0x111406749d38c9e 0x3ac095827b15cb 0x42c00686e295cf 0x2bae25e845095d3)) (q (w 0x2bb625e84e50a1d 0x1792577c62715b1 0x7c438c45238a46 0x3436d4af185b6) (w 0x2bce10881ae8db7 0x40457ac48d08cd 0x2be61f6867295ef 0x244245fc385117d)))) (q (q (q (w 0x13e4418491189ae 0x5c3b34afb89fe 0x1dea57ec013002a 0x2bfe4538013002a) (w 0x2c0604280730171 0x2a92581c6a315b1 0x12ec2294aa580ce 0x2c1e18c8342960b)) (q (w 0x1cc00984230171 0x2240584073810a 0x14c43e94b09812a 0x1452585c187031a) (w 0x19944504b0d898a 0xb5a587c5690ade 0x15bc3314b118e2e 0x10f430c8af69627))) (q (q (w 0x2c5627f848295ef 0x213258bc6450ccd 0x1a1a58ccb01154a 0x114258dc2270452) (w 0x1a2a58ec34f0696 0x245a58fc2270452 0x34408c4b218d46 0x2c9613b829c9647)) (q (w 0x160a593c17b160d 0x2ca62b4870d0ed6 0x1aa45834b2b840a 0x14642d18684960f) (w 0x1c343a44b2d8bb2 0xe2c2404b2f883e 0x8142c14b318c56 0xd8c36287309667)))))))) (q (q (q (q (q (q (q (w 0x121259ac34b0052 0x2a4259bc43d091a 0x1a844de4a918642 0x2cee1928ad89673) (w 0x1c0a59ec6a115dd 0x270a59fc2b70e02 0x2b0a5a0c573047a 0x1aa4189833f05d2)) (q (w 0x2c4e2b48b129687 0x2c5a5a2c2030cd5 0x288c3314b478596 0x392511c57b07aa) (w 0x5ec58346db8db6 0x2d2e02585549693 0x2d3611482251505 0x2b4a5a7c5190a61))) (q (q (w 0x2c74229845906ba 0xfe41ff855096a3 0x184c176896496a7 0x1260248b4a96ab) (w 0xc9431385010d2d 0x2d2e415882d0c9a 0x14ba5abc3d506c5 0xbb450a4b598a32)) (q (w 0x2acc4564b5b8c26 0xee420f4b5d96b6 0x3542674b5f8776 0x1d0438a86bb0eb6) (w 0x129c061843a96c3 0x10f457a443b889a 0x2bd62c688dc889b 0x2d8e14e85fd0ce5)))) (q (q (q (w 0x1dc2595c3df1655 0x2cce2b48b330e12 0x2d962b7856b0d09 0x2d9e18086490d11) (w 0x2da635086af1059 0x2da441586a91159 0x2db61ef852e96d7 0x17425b1c61316c5)) (q (w 0xe2c2ad4b6f885a 0x1225b9c5a716e3 0x10b41d84b758a32 0x144c1fb868496ef) (w 0x80c3324b7989d6 0xc041994b7b8afa 0x197429285e496fb 0x2dfe01d83528a4b))) (q (q (w 0x272e2be89cb16f5 0x2dee06a80c708a5 0x4c00b80150eb9 0x2d161028b449703) (w 0x1a725c1c3d508a1 0x12344854b858b4e 0x169c2b04b87887a 0x4042354b898c4e)) (q (w 0x2e3617f86889717 0x276a57ec82715f9 0x25924edc3d507b2 0x13ac3444b8f85d6) (w 0x2e4e32486869723 0x184c17b858d122d 0x28662cc8a18972b 0x184c479c6a111e5))))) (q (q (q (q (w 0x2e660da82aa972f 0x22ea5cdc01706a9 0xd0a5cec3d507b2 0xc640bd8ac304c6) (w 0x1dbc2c04b9f8d52 0x1de42d14ba18e7a 0x2c04552875c9747 0xb4c4e04ba5885a)) (q (w 0x2e960bc8ba49383 0x2bd61a18af50bad 0x2df25d3c5a70ab9 0x71c2ae4b7d8596) (w 0x1a845ca4ba98b56 0x2d0c1318ac29757 0x2d0e35486290626 0x5c00980150ef9))) (q (q (w 0x5e458c4bad90e2 0x2ebe39183069633 0x169c24585ff0ab5 0x17e434e4bb18716) (w 0x2ec63158bb09767 0x1a5a5dac62f12e5 0x19343508b951306 0x2ee65b3893a976f)) (q (w 0x19da5ddc43308a1 0x11c0534bbd8ca2 0xc3456140478416 0xc3455b40a78d52) (w 0x2ade354826304ae 0x168a5dfc10112c9 0x60457a4bc18eee 0x2bd6357826d085a)))) (q (q (q (w 0x2cc6246843d1661 0x157c2ad823d03f9 0x19cc2c685f90ca2 0x109c4184bc38cea) (w 0x5e40594bc58842 0x19c25e3c099084a 0x14a43314bc98ca2 0xfd42874bcb88a2)) (q (w 0x26f41208ac4979b 0x1582577cb9515de 0x545bf4bcf8b56 0x13ac272873c97a3) (w 0x13ac272874097a7 0x2bae2198aea97ab 0x2bfe453801715fd 0x2f5e21e848f08cd))) (q (q (w 0x143a5ecc69f122d 0x107428a4bdb898a 0x98c12b81fc97bb 0x2e565ca830c97bf) (w 0x2f8624585ff0abd 0x2e6a5f1c2eb0529 0xeda5cdc385071a 0x13fc2404be586d6)) (q (w 0xde41d94be7870a 0x15d428f496992d2 0xed401883ac8a3f 0x2fae077846897d3) (w 0x2f625f6c2c70cd5 0x135c4664af995f2 0x25c05a4bd98b16 0xc9c34a4bef84b2)))))) (q (q (q (q (q (w 0xc8454a4bf18b5e 0x4041718298952b 0x1874352863497e7 0x2fde20c851497eb) (w 0x20ba5fccb4d066d 0x2d4c2894bfb963a 0x2ff6026838096a7 0x16041b2872f0edd)) (q (w 0x114c106802917ff 0x15ec1ae88ba9803 0x2f365e685149177 0x1542601c05b03b1) (w 0x2d4c602c3f707e6 0x254042876696a7 0x1d9a603c0b70172 0x1692038c06500e2))) (q (q (w 0x169c2e84c098ee6 0x303612583389817 0x19aa607c1b90545 0x7045c44c118af2) (w 0x8240cb4b898716 0x30562d3855a9827 0x11625b9c62716e5 0x157260bc36101b6)) (q (w 0x1ade30e855b0d6e 0xa6260cc2d10cc9 0x1b8c0844c1b85da 0x1ac431e4c1d801a) (w 0x58c11f80a0983f 0x102c1cb40a182ca 0x308e03587569843 0x19ba612c629138d)))) (q (q (q (w 0x2f7c5674c278b0a 0x27f64fe82e1157a 0x2a82614c12b0ead 0x169c55b4aa18c5a) (w 0x15ec3344ab78c4a 0x30ae2bc85408cd3 0x175a54dc04f1535 0x16fc5904c2d8b0e)) (q (w 0x271c2d78abd067e 0x8f42ac81ca9643 0x1a8c4e3455980ae 0x27f635789fc985f) (w 0x18f2618c98d090d 0x1ac1ab4c338d4a 0x30de13d8756986b 0x2f2a037c06f0ead))) (q (q (w 0x2a7c2a14bcb8c82 0x1ad43958364953f 0x231e463869c9873 0x11aa61dc5930ced) (w 0x17f44634c3d887e 0x30fe30c8298918f 0x1d5a620c1af0529 0x1572621c0e701e2)) (q (w 0x2b3231dc55b0c76 0x147429f4acd8642 0x311e28e86bc988b 0x121a461c2411185) (w 0x3ac3ab4c49887a 0x313635586369897 0xb7e16f825513f5 0x313e17984db11dd))))) (q (q (q (q (w 0x2ca2628c0dd08a5 0x100a629c5330412 0xe2c1d643fd87fa 0x10f423144038926) (w 0x315e249863898ab 0x2a0216fc2df151d 0xc641a08699046e 0x72a547c9fb02f6)) (q (w 0xbd450d4c598466 0x312e07e8c4a9437 0x2d161698b450671 0x316e25284ab08a5) (w 0xd2c1a780dd08a9 0x161429a883a98bb 0x2d8c33a818f0af2 0x2d8e1a8834b0d5e))) (q (q (w 0x2d8c42784c5106d 0x115425d80d105d6 0xd2c1a7844b17f6 0x17925b1cc5d0ffe) (w 0xe42334bfb8c82 0x31863058c5f88c6 0x2dfa631c4c51639 0x319614a829904f6)) (q (w 0x11aa633c1730225 0x16bc34c4c6598ca 0x90e121816898d3 0x31ae07f836f08c9) (w 0x1d12636c36d1075 0xe1c2ad474583e2 0x18942d3869298df 0x10f4248895a8d27)))) (q (q (q (w 0x31ce3158b7098e3 0xd2263ac0810fc9 0x11a263bc0170026 0x86c0d64c7986da) (w 0x2536134894c98f7 0x242a63ec0810241 0x68c14a490b8c56 0x3206557883e98ff)) (q (w 0x320e2d685030d31 0x662458c6111161 0x14744d94c858de2 0x32261b68540990f) (w 0xd02645c64d17e1 0x123c2424c8d82fe 0x1ec08d4c8f8c42 0xf9c2344c9182fa))) (q (q (w 0x31d40904c9388ce 0x325e2c2853e992b 0x175264cc36d0a79 0x23d44174c9b84d6) (w 0x31e630a8c78993b 0x1234488c6111221 0x237419e4c9f887a 0x328e21083b69943)) (q (w 0x309a631cc63109d 0x3ec64e4c278c1e 0x32961758c7e993b 0x119a653c2690bad) (w 0x11042334ca99646 0x31de00a8c769957 0x31da5e4c5851791 0x8d42e94c77908a))))))) (q (q (q (q (q (q (w 0x32be2208c78995b 0x2a62658c51d0a85 0x18446274a998c1e 0x32ce04083b4989f) (w 0x32d6315838b0ac1 0xa2a65bc0e90691 0x3e465b4cb985a2 0x10ac04580b8996f)) (q (w 0x193417c8a989977 0x32fe21085d4997b 0x10242e74cc18b62 0x1a846454cc38bae) (w 0x2bba662c6271917 0x26b428a4aef8d42 0x136c23149ad8232 0x33262708512998f))) (q (q (w 0x332e1e3806b0765 0xe14210836d0759 0x333e0c78540999b 0x1142668c5b10b9d) (w 0xdb462a4cd3898a 0x31dc53f8cca98ab 0x1212665c8451736 0x332c66ac44309f2)) (q (w 0x109c1db4ccb8c5e 0x31d663a8ccb19af 0x482665c4430909 0x31d663a807701e2) (w 0x13c2a1802f0691 0xa842f7860104fe 0x9fc1534cd9854a 0x150c63d853c99b7)))) (q (q (q (w 0x27b263dc5ed0bfe 0x1804090854301a2 0x240c66c826f0bde 0x273c4298629064a) (w 0x31d4419834f069a 0x13a448c885299b3 0x68c64e829a99bb 0x9dc30b8cdd0fca)) (q (w 0x20cc1a68cd90ffe 0x76a63ac83718ea 0x3a46574c9d8382 0x21144c1851a995f) (w 0x33760e087e499b3 0x337e1a7834d139d 0x19ba670c62f0555 0x183c32685850d42))) (q (q (w 0x339611685a499c7 0x14f2522c6291489 0x180434b869d0b76 0xc9448185fd0bde) (w 0x11d442984e10c52 0x20cc1a7834d139e 0x31d663a8495106e 0x18e2673ca0910a5)) (q (w 0x7046404ce98c0e 0x169c4e24c81836a 0x18b427084e910a6 0xd3c1a6883f08ea) (w 0x214c0da88fe938b 0xd3c1a689cf155e 0x27164e28ceb8ac6 0x127c31e86a519cd))))) (q (q (q (q (w 0x188c1a6849d105e 0x31363038c4c99cf 0x20ec4e28ce71095 0x2043c749c598ea) (w 0x32dc23481210bde 0x10f42488bb51216 0x32523c7c9c51066 0xd2c1a7845501a2)) (q (w 0x337441f4c75905e 0x125463a4c958ac6 0x1e3e4e288330f1e 0x20da4e2c081076d) (w 0x704153478f8f1e 0xc401c812098eb 0x13c0288c308063 0x188c24e4cb78c5e))) (q (q (w 0x32061a68c8099bb 0xa82673c601054d 0xdb441d87e51902 0x31da640c3250f1e) (w 0x121427c84ff06ce 0x273c419862f087a 0xd3c1a68c8110a6 0x31de24d88370f1e)) (q (w 0x1f9430089790abd 0x32542b182a7107e 0x212c1b6836f1076 0x320663b878f093a) (w 0x212c41f856318d9 0x1e3c64086230c5a 0x188c5454c6d98ee 0x19da63bc49f1517)))) (q (q (q (w 0x185c14d4c818976 0xea408d4c9584ee 0x5dc3c78ced823e 0xd2c1a7845501a2) (w 0x48a3c7cc6d105e 0x8640d64c6d8102 0x111c09880ce99df 0x14f410d8cd88263)) (q (w 0x1d1266cc51d0a86 0xad416882cf0446 0x9f42f2828b03fa 0x1f241a7884504de) (w 0x25441de83511086 0x150c29e818f0436 0x6d42ab42b590a6 0x1a7415585990e8b))) (q (q (w 0xd441a685f90c02 0x336441f82b50c52 0x273c429836d064a 0xd341a7847509c2) (w 0x20bc41b86151066 0xad63c787ab18ba 0xc9442ac8550555 0x70441b89cf10a6)) (q (w 0x1f941a6834f0c5a 0x43c15c833299b3 0xb24138828d0bca 0x64c0db86f70dfe) (w 0x2abc2a88533045a 0x20ec66c883f0ac6 0xd3c1a68479056a 0xd2c00588430f92)))))) (q (q (q (q (q (w 0x20cc3c787ab06a2 0x214c2748836856b 0xd3c1a684751206 0xad43ff82771066) (w 0xae613b82a6856b 0x325215ac48d0569 0x25fc63148438346 0x34462e87ff106e)) (q (w 0x1eac1a7834b08aa 0xad615a882f0f1e 0x9fc4d981a50691 0xc444a889550c02) (w 0xd3c1a689cf10a6 0x123441988370fca 0x22f2631c2b5102e 0x115445ec27701a2))) (q (q (w 0x20bc62e87ff0c2e 0x1eac1a5834f18c6 0x318e15a88170f1e 0x2d8e3c78b630f55) (w 0x273c41f890110a5 0x1234419883719d6 0x20ec5b1882f0fca 0xd3415a881718c6)) (q (w 0xb4419942b5869e 0x2fa41f4837898c7 0x5c3b24c95875a 0x336643080150026) (w 0x1d92571c31f15c5 0x2822675c0e701e2 0x93c4954cf186fa 0x16ac12985ce9257)))) (q (q (q (w 0x772679c67513ae 0xa8a67ac1bd04a6 0x10c423c4cf78c5a 0x1034028839699f3) (w 0x156a67dc3ad076e 0x18ac5c34cfd8c4a 0x169c3128560970f 0x33fe01d81ac8ac3)) (q (w 0x17e429f86bd042e 0x1aac2c289370cde 0x155411681b69a03 0x147441a4d038aa2) (w 0x2ad62118ab49a0b 0x341e17986af0ce9 0x2ef60fe89d71779 0x342606b80df0d89))) (q (q (w 0x1e02493c4c5124d 0x1eec0098015002e 0x110407786c69a17 0x270c61d81fc8d8f) (w 0x309261dc3210636 0xaec0fe4c259306 0x19cc337821f1a1b 0x2006400828c9a1f)) (q (w 0x199a62ac61518a9 0x126c0924d1185aa 0x1f408d41258102 0xf641f98b2e9a27) (w 0x19ac23a850d0c86 0x345621884c50cce 0xa44139802b1839 0x1c0a60ec44f051a))))) (q (q (q (q (w 0x8243354c85990a 0xe0a68bc2d50516 0x62c65c4d1987e6 0x39c3a94d1b830e) (w 0x192a68ec11f135e 0x2043e1464b8e7a 0x347e24f80d10242 0xcca690c0fd0ea5)) (q (w 0xc3c6074d2385fe 0x34963118a72861f 0x211e30c8103108d 0x77a54ac62d1529) (w 0xb8c14a4d278102 0x34ae2f680ce9a53 0xa9c0df80eb1a41 0x5c42894d2184ee))) (q (q (w 0x34be3ec82e29a5b 0x9dc69085e7052e 0xa8411a81d69a63 0xa82698cd310372) (w 0x34d60dc8d338642 0xb140df80cb0ea5 0x34d40fe831b0542 0x34c401b82930336)) (q (w 0x9dc3ec8d210be2 0x1f742188bfa858b 0x62c30c86130f9a 0x34d46974bfb831a) (w 0xb1413b8bfb0532 0x34860d08d2897f7 0x9dc5fd89030fbd 0x34be3178aa897f7)))) (q (q (q (w 0x34bc16287d91a41 0x34a2690cbfb0f9e 0x33c16081fd0336 0x22cc6908753088a) (w 0x1f3c31789411a5e 0xb1413b87d917f6 0x16645b742c18f86 0xb160c681890aa6)) (q (w 0x4c00a80170ea5 0x2dbe0d48a368ea7 0x2fee21e848d18f1 0x34862d38625138d) (w 0x1cfa5b8c51d16e1 0x10c42f2473f8e2a 0x1a12694c18d0316 0x233a697c64109d2))) (q (q (w 0x16043324d31898a 0x34e604089289a6f 0x32825e7c1bd179d 0x15ec1b14ca182fe) (w 0x61c00285330a62 0x4943e14005831a 0x1f1416887c7030a 0x34ee3e680f50582)) (q (w 0x61c160828b0f89 0x268269dcd3b0316 0x1a408d4d3d8626 0xb0468d87c49a7f) (w 0x350631189b09a37 0x11c43c381710a1d 0x14743ea8555058a 0x1f4433185790a7a))))))))) (q (q (q (q (q (q (q (q (w 0x18541b6846b0976 0xb16217818d0312 0x1f6426c84d30ea5 0x350e087847a8f0f) (w 0x139c286850f07e6 0x1984395870d0fa2 0x1f4c585857b000a 0x1f243e18269058a)) (q (w 0x6342f284370fae 0xa2c0688d1b0f8e 0x1f140c3818b051e 0x34ec3d187cd0582) (w 0x20d41d189a6858b 0x158c3ea87c30382 0x11942f586150fa6 0x17ac2334b0b88d6))) (q (q (w 0x269c1ce83a9106a 0x158c3ea87c30382 0xe76585836d0fa6 0x1aa42cc8d2f0fbd) (w 0x1f0c13485d70ba2 0x1f4421086630af2 0xb141ce84bb0f0e 0x1f1c0c685e5085e)) (q (w 0x62c14780d11a36 0x1f6c16087c5030e 0x11aa162c7cd1a82 0x2d221cec61506da) (w 0x62c134828b058e 0x1f7c16087c5030e 0x2c2e68d87c70c82 0x1f0a65fc5ad197d)))) (q (q (q (w 0x1ada162c2c51616 0x9f415146b78b4e 0x1f7c35483409617 0x61469486410622) (w 0x346c14587c7058e 0xb043e281870316 0x277c3e24d29858a 0x35163d18d3b8582)) (q (w 0x114a162c2c51a52 0x20408d4d29898a 0x34ec3d187c31a8f 0x61c0c5828e9a93) (w 0x3446a5c2c10f8a 0x1e8c0bb8d491a9b 0x188c31b4d499a76 0xa3c68f87a29a9f))) (q (q (w 0x1f140c3818b13be 0x188c52e4d1f8582 0xb1c26d86729aa3 0x35561bd89ce9aa7) (w 0x2af26a9c6111aa5 0x94453d4d578b5e 0x4940bb87a29ab3 0x352c0688d490f9a)) (q (w 0x191c2f241258f46 0x6340c584371ab7 0x357e1eb84ce9abb 0x27ba092c1250f85) (w 0x4943e88d6189d2 0x1c7c18283169ac7 0xb64087871708ee 0x13a46a5828b0a1e))))) (q (q (q (q (w 0x61c0c58d630fa2 0xb140f681e703c6 0x358e09282c10f8a 0x144c08783051349) (w 0x1c6c38f87511abe 0x79c0f182d90e2e 0x13a46a482c503da 0xfcc2ed89ce83c7)) (q (w 0x1d6438681e796f2 0x5cc2898d5f07ae 0x352c6ae828b03c6 0x1f240c3818b09d2) (w 0x1f146a482c50fae 0x1f446b181250582 0x78e163828a824b 0x144a0f6c27d1469))) (q (q (w 0x1f26270871f8832 0xb1c26d86a10ce5 0x4943ef864d0516 0x1f3430881870316) (w 0x1f1416287dd1a92 0x124c31e41258582 0x1f461bd83b2858b 0x1f3a3ebc60b1269)) (q (w 0x1f326a4c12514ee 0x1d4a68fcd491a3e 0x34408f47538fb2 0x1f3c24a81771a96) (w 0x277c3e64d49824a 0xb043e284db13bf 0x16c41f087529abb 0x6b412985cf0bae)))) (q (q (q (w 0x275c29f853d0076 0x24dc2fc864f05f6 0xb043ec8585184e 0x62c0f147d98c1e) (w 0x78e16087c5030e 0x35243d18d5d0fb1 0x11ac1ad85348fb3 0x3743e6843d0c22)) (q (w 0x6340c38d4b01a2 0xb043e281250f9e 0x1f4c0f186750af2 0x35243d18d5d0fb2) (w 0x78e24a890a831b 0x25ba0c6c18d0fb9 0x346c0c647d985e6 0x63449787c6831b))) (q (q (w 0x6343e387c302f6 0x1f140c3828b058e 0x34120c3c18b0582 0x277c3d1418b8716) (w 0x4943e78495091a 0x34720c6c2c10f8a 0x6340bf8123196e 0x1caa4efc1250f9e)) (q (w 0x141fd83810e66 0x6242b18a83155e 0x347c3ed81250012 0x145c387d4800b) (w 0x10f40c68c790fa6 0x37409287cf0f9a 0x277c3d18d4b01a2 0x163ee82c10f8a)))))) (q (q (q (q (q (w 0x3440028d5d12c1 0x34ec3e6843d1a96 0x4943e789df0f46 0x63463e4005831a) (w 0x119c30886b28013 0x1214243840b0f0e 0x19ec0c681870c5e 0x347c69d87cd087a)) (q (w 0x243d181250f9e 0x166a5800501a2 0x2603a8d4d0241 0x1f3c222818d10a2) (w 0x10f43e68d45024a 0x1f1a0c4c1250f9e 0x258c3ee8d1b0d52 0x6340c38d4b01a2))) (q (q (w 0x1f340c480050fbe 0x241e142c19a76 0xa843a9827f037e 0x1a4427b84fd12a2) (w 0x62416087a311a2 0x6340c381250f9e 0x163e180050fbe 0xf42004c78f0f55)) (q (w 0x182c5eb412586a2 0x62621e8c8e830f 0x34820c6cc5d0011 0x123462a42c18d42) (w 0x1cce24d8cae87a3 0x2aba3a9c6af0fb1 0x158c54147878ac6 0x1e8e2b18b748f1f)))) (q (q (q (w 0x284231dc61f0c75 0x187c62b47ab8c4a 0x1f1630b8a1a8f87 0x31223e3c60f1791) (w 0x18bc4a047cd8c5e 0x1f4e3508cbc8f9f 0x2d3a3eac48d1999 0x132445d47d98ac6)) (q (w 0x1f763178c308fb7 0x20f23efc64d15f1 0x18a45db483d801e 0x254630c8bf29177) (w 0x2e524b0c61315b5 0x186463249df8d52 0x286e3048d009423 0x301a4e5c2011395))) (q (q (w 0x18945c24aaf82f2 0x2be63518b2095b7 0x20f23efc69f0fbd 0xf5c4ed483d80da) (w 0x288e1eb8a2293b7 0x2bba590c4c91739 0xe44b44aef8c4e 0x1fc3ce40398766)) (q (w 0x1b44264b4f8fee 0x66c5ad4b758fee 0x12f426183be970b 0x2e7600b8bd0972b) (w 0x40417c8a9312b1 0xa3a5dbc61109b6 0x1461c4bc9832a 0x193c26a895897a3))))) (q (q (q (q (w 0x2fce35589fe97af 0x1dba603c51f0c09 0x41423c4c318e9e 0xc9434b4c398872) (w 0x2cee3148b3a9893 0x18125c0c88b1701 0x315e3268c558c52 0xbde2c682f70ce9)) (q (w 0x46408b80bd1669 0x41423b4b35800a 0x1a40df81da98bb 0x4141be89be98cb) (w 0x26fe00288b908ea 0x13ce389876109e5 0x119a3b0c853114a 0x283c2284c8f8736))) (q (q (w 0xa44e04caf8992 0x1422984510cce 0x1ad436b80e09383 0x8242c140e1800a) (w 0x177c2c1c5330a5e 0x32f60e08a96996f 0x3032666c2d30ccd 0x8746864d0182de)) (q (w 0x24c40a6814f047e 0x13b4342421d82ca 0x1cec1c1423f8c8e 0x13b4277893a9263) (w 0x9c433c4d0d800a 0x17ac2ff846a9a37 0x144c1eb850e9a3b 0x33a63108ce887af)))) (q (q (q (w 0x2a224d5c0051355 0x1435a4a89800a 0x36002800c8d6b 0x2b4a35cc0050d71) (w 0x143624ad3800a 0x1aee00286ba8d8b 0x1c1a360c0050d81 0x143844707800a)) (q (w 0x1c0e00287028e13 0x1bfa35fc0050d7d 0x140f846ff800a 0x2d460028b5083e3) (w 0x2ee2574c00515d1 0x1449d4bb9800a 0x2cfe0028b3e9277 0x2d82578c00515e1))) (q (q (w 0x1436d4b61800a 0x2cce0028b328db7 0x200260ec0051839 0x146844801800a) (w 0x160028c849a13 0x321612384190bad 0x27aa68fc0ed0ead 0x6fc0ee4d2185a2)) (q (w 0x21326a2c0691a77 0x1d6a6a4c0e701e2 0x35366af8d4b8e2a 0x24ea6aec6c10e0d) (w 0xf5c6afcb2f0496 0x188c6264d638a26 0x359e46482a69acb 0x17426b4c51d1189))))))) (q (q (q (q (q (q (w 0x6e41534d6b8b72 0x19dc5de85f10bfa 0x86c10885d09adb 0x18435a86c89adf) (w 0x1c0c37c81b68d93 0x35ce277868a9ae3 0x143a6bac4931269 0x12a43254d7789d2)) (q (w 0x143a325c5e516a2 0x1a2a6bcc4e3097a 0x543c14d7b89d2 0x35f643f80170026) (w 0x35fe2c584270b99 0x342a6c0c6c5077d 0x1e926c1c4dd09aa 0x1a8c3dd89df0802))) (q (q (w 0x18bc24249df85da 0x1efa6c3c4451b0b 0x362625d84c50cee 0x55e0a9815702a9) (w 0x75a6abcd57185d 0x25ea6c5c1dd005e 0x17d41524d8d942e 0x1d642654d8f8c06)) (q (w 0x1ae44914d918e1a 0x364e05e80e09247 0x365627384e30e81 0x27926cbc2290b45) (w 0xa8415289e58372 0x27944204d998c46 0x260c34e49e58542 0x31d63168c749b37)))) (q (q (q (w 0x3e46cec49b08c9 0x40c2354d9f86de 0x18b46b441038c32 0x131433a88a29ad3) (w 0x32626d0c5710976 0x32662ba85710c2a 0x222a6d1c0f5023d 0x7043fa4da59932)) (q (w 0x1d0439b83829b4f 0x36ae06e81149b53 0x15726d6c2690fe9 0x15cc2ba862d1b4e) (w 0x24c636289309b4f 0x23126d7c8b11145 0x14f2462c5730aea 0x179267fc53f19fe))) (q (q (w 0x3c408d4db18872 0x255e4ab87289b67 0x1452617c625185d 0x15dc5364db58976) (w 0x39c1aa4a6d8ae6 0x60e0c1811d01e2 0x7e4445891b0a7d 0x7ee2ba857103f6)) (q (w 0x1e6a48dc98d0909 0xa824c6c17504d6 0x3cc08d4db785fe 0xb446d74db98102) (w 0x36be2b88577058e 0xa8a6ddc4bb08a1 0x172c1db4dbd84de 0x3743dd84950102))))) (q (q (q (q (w 0x228c3388daf10c2 0x15dc163857105a2 0x36fe1ad8dad104e 0x2043dd81731359) (w 0x1e8c5694dc1876e 0x1eec0b9811316a6 0x172c6e084951b87 0xd841ae8dbf08a6)) (q (w 0x158c422856706b6 0x21846d388950a32 0x19dc25d86711b5e 0x15c416888a310fe) (w 0x36b44138577058e 0x14cc14484589b7f 0x15dc33b84bb1b7e 0x222c28c85630ae2))) (q (q (w 0x228c1638da7112a 0x209c6d7886105a2 0x370c43f4dbf9b5a 0x209c4228567092a) (w 0x225428c85631b5a 0x256c4534dc19b4e 0x209c5a9832d1722 0x370e6d388951b5a)) (q (w 0x371621988451651 0x37046e28dc310fd 0x115422c85db07be 0x14cc2978289032a) (w 0x369c44a85190ac6 0x36bc43082d1059e 0x27426e0cdad104e 0x9ac2e6879b0832)))) (q (q (q (w 0x36b441385710ae6 0x91c4c683369b87 0x36dc43f8dad104e 0x222c30b81fa9b8b) (w 0x371e013819683f7 0x3726103820d0a61 0x91c19c82c71429 0x36926e5cdad104e)) (q (w 0xb3c3844da58ac6 0xcc0a74dcd8592 0x1f41da403382a2 0x37462628a0a9b9f) (w 0x1fd26e7c4951b9d 0x5cc19b4dc59b8a 0x375607387289ba7 0x198a6ebc0e71921))) (q (q (w 0xa5a6ecc6430982 0x1eea14bc5e70bee 0x376e24a887f02e6 0x74602781d10395) (w 0x1f360e580570f99 0x15d42b881cd0a7d 0x377e30a8ddd9b8a 0x8c42d287090ef1)) (q (w 0xce419b82af1b92 0x91c2b3879b02ea 0x1e1c54183fb0a32 0x36946d6882710fe) (w 0x22543fa8ddf1116 0x37866e281b51b4e 0x36bc40786191429 0x1eec0b98339058e)))))) (q (q (q (q (q (w 0x209c0e682470936 0x36be6e287f51b5a 0x37863fa826b1bc1 0x2a2459482cb0669) (w 0x82425283df0d06 0x14cc29785150a26 0xecc1da835b0832 0x91c4228daf02ea)) (q (w 0x166c28c81f903a2 0x9ac3cd878706f6 0x36946d688271506 0x377c4458dc5036a) (w 0x1fd46d388951bc2 0x7342a04daf90fe 0x228c16889269bbf 0x377c407860f06b6))) (q (q (w 0x14843fa81fb1bba 0x36bc4308dc50ae2 0x37766d6882710fe 0x3704144891310e1) (w 0x14646d788610a66 0x22546ee888b0ac6 0x36846e14dc19b4e 0x21fc6d788610b96)) (q (w 0x37042e5c35b0762 0xdec0fc81d1058e 0x369c44a888b0f0e 0x37742f68dc5036a) (w 0x26364c683389b43 0x209c43f82471b42 0x91c4c64da19b5a 0x26366d6882710fe)))) (q (q (q (w 0x1aec20c8d950a19 0xd841ae80d70762 0x12ec228845306b6 0x21c433b843106fe) (w 0xb1c1688dbf1146 0x159c2bb8da1131a 0x7e40e888450ae2 0x1e1c1bd8daf10c2)) (q (w 0x222c6d6882710fe 0x6d46d388951bba 0x1eea4c6c7f51b8a 0x21fc0b681731b72) (w 0x172a6d0cdad104e 0x1e1c1bd81f903a2 0x369c44a8ddd1116 0x372a2e5cdc5036a))) (q (q (w 0x13146ed88a30c26 0x172c4898ad510e2 0x21840fc81d10072 0x158c3c3837b1b5e) (w 0x222c6d6882710fe 0x6d46d388951bba 0x2634407829501a2 0xce22e5cdc5039a)) (q (w 0x91c2e582c71b42 0x26344078dad104e 0x35d422445cb8fea 0x2734302845d019a) (w 0x15dc311893504ee 0x18340e68575079e 0xf3e6e285cb113e 0x48c2f68967148d))))) (q (q (q (q (w 0x369c0e88497126a 0x227c3118dc503f2 0xe409044498b96 0x188c24e81f903a2) (w 0x369c0df8449072e 0x227c6e28a8b0796 0x172c44f849f0b96 0x21846e8887e8073)) (q (w 0x7e6303860b1146 0x172c44f8dad104e 0xe43dd83cf101e 0xf2e2e5889f1a9e) (w 0x11262e58493113d 0x1eec1e78c51101d 0x112443884310072 0x19dc16383388893))) (q (q (w 0x112425d84c51146 0x18cc12385710aee 0x5cc1e585cb113e 0xe43dd8dad104e) (w 0xf2c24c88608797 0xf2e43f85cb113e 0xf2c2e58935113d 0x203c01c87bb03f2)) (q (w 0x227c6d68827079e 0x123c3e640398b96 0xe601c87f483f3 0x173a1e5c6410cc9) (w 0xf3e2b985710072 0xd844df44498d62 0x1f3635583ce8b97 0x1fd24b3c61d14e5)))) (q (q (q (w 0xb4452780d114de 0x1f344518449104e 0x127443084c5101e 0x1f3445189670c3a) (w 0x259e26289ea893b 0xb446a8860b10c2 0x112441387cd1146 0x3494407849d114e)) (q (w 0x1b0437d449d90fe 0x17424c6c1051a06 0x15cc0b984c517ee 0x112441380390ae2) (w 0x1f34451849d0f76 0x188c43f89b110c2 0x127625f8a888893 0x14323e6c18f0521))) (q (q (w 0x1aa41e749cd89d2 0x21c43178b3694df 0x131427084e910c2 0x1e6c0b885150a26) (w 0xe42e88419085a 0x29bc45385710ae6 0x209c35788a310fe 0x1d0e362874294df)) (q (w 0x14ba539c0d91791 0xa2a56ac5331826 0x166c3424d2584e2 0x29bc1e74da189d6) (w 0x13045dd43cf8f76 0x369e35f876a94df 0x1a7440782ff18c5 0x15cc2bb862715ee)))))))) (q (q (q (q (q (q (q (w 0x1e8c2398d028aef 0x34c6094dad8a32 0xd8c36285330a5e 0x45c089801d00ba) (w 0x1cb42bb88711b5a 0xefc3a086f30df6 0x222c28c8b530e7a 0x13844308da51932)) (q (w 0x12ec25f84c5098e 0x21142b385150a26 0x15de224889f02e6 0x15dc44a86251189) (w 0x10b443f86b30f36 0x15c42b985d10832 0x112432d83290072 0x231627783be8aef))) (q (q (w 0xf3c3dd85770fe9 0xe42b885730b9e 0x2d843d181fa8aef 0x159c06e80db101e) (w 0x304e224889f108a 0x304a226c6110899 0x34422688610986 0x12ec45181170232)) (q (w 0x15cc2ba8c73112a 0x2cdc22a88609827 0x340c28c862f06ca 0x1aec0898381018e) (w 0x2d8437c872d0e6e 0x1294422856717aa 0x13a443884eb09c2 0x32645ac888a8e5b)))) (q (q (q (w 0x130c1ed83df10c2 0x304c02f805d0e5a 0x13a44388c73112a 0x144c3cd84a509d6) (w 0x174420c842d0a2a 0xe42ba85710ae6 0x21fc0b986a1114e 0x272422a472d9146)) (q (w 0x130c5ca8ad31a12 0x36940fd8861101e 0x17c02e88950ac6 0x10b46098c730f36) (w 0x227c42285750ace 0x15cc01c85d10892 0x13ac27488710ae2 0x106428a8513094a))) (q (q (w 0x21fc0b9872d0ba2 0x15c42b986a1114e 0x1fd42e788a30072 0x15c42b983cf0aee) (w 0x2b5a0fdc7bb0072 0xc045c943cf81ba 0x159e11687088893 0x15d645c810f119d)) (q (w 0x15de08281070d89 0x1cb632282cd0cc9 0x1eee262857517b5 0x1332422c17318c5) (w 0xf6c3adc7150eb6 0x229c3148a6c9117 0xbac51d489589d2 0xc0c1808706913f))))) (q (q (q (q (w 0x304e3d18cf894db 0x7ea631c431195d 0xefa394c72901ce 0x2a343944c9987f6) (w 0x7ec15089af023e 0x294e07f8a528e53 0x1e6a546c6fd036d 0x1064216851302ea)) (q (w 0x15c42b985d110fe 0x17642a945718072 0x21fc27485708ae7 0x126c394479b914e) (w 0x228c4f584c510c2 0xcf41a282c70d5e 0xc440fd887f0072 0x209c45381fb02fe))) (q (q (w 0x15c441347298f36 0x36ca2b8c87f112a 0x25544ab879b80ea 0x15c4189817f0fea) (w 0x15c639481fb0c52 0xefa394c4c717b9 0x8c42a9482789c6 0x3e409048618456)) (q (w 0x225624a8c7c90ff 0x1f3c0ea826f13d9 0x7ec0348039037e 0x1f3e22289748073) (w 0x31b2451c419075d 0x6146d148a7892a 0x7ec0788dd492af 0x7ec079889493db)))) (q (q (q (w 0x2f763fa857110e2 0x2254068803913d9 0x1fd42b8887103f6 0x1d7201ccbdd101e) (w 0x364a0fdc0fd01d6 0xdfc23c45718096 0xcc23fac5770d8a 0x203e38882b70562)) (q (w 0x65c2f2865f0fb1 0x1bcc38d880f05b6 0xce436082af1b92 0x146408787a3066e) (w 0xd745b684508cbf 0x7bc38285e4901f 0x12a42f241ef8ade 0x21c61fd890c8e0b))) (q (q (w 0x304a44ac4ef08ea 0x5bc03049ed86fe 0x103c04a839696db 0x13325eec3b1016e) (w 0x11d42bb8c5b0ebe 0x11541ed834b08f2 0xeca609c43108a6 0xeec1c14c7d8942)) (q (w 0x15dc39d875f099a 0x31f402d8115020e 0x32be086846f06f6 0x144c6d1cd1908e9) (w 0x1cec1df8d95115e 0x41408385770d76 0x1fb40b984bd0226 0xd2c1ed83610fe6)))))) (q (q (q (q (q (w 0x3696218845308aa 0x7ba6d6c3250581 0x190c33341ef8ada 0x12f43a04daf8982) (w 0x11d41eb850f07e6 0x14526dfc4310a26 0x36544edcb9513b6 0x340f78dbf09ce)) (q (w 0x10c408385770d76 0x15f4332400d82e6 0xefc1ae845083df 0x139c27186c5172a) (w 0x45c45c8479008a 0x1fcc3f68173001a 0x369406d80d50fca 0x1c426d2c2830862))) (q (q (w 0xc444594dc1856e 0x370e44c882b0c5a 0x371615182eb11ad 0x304c3ac83f90e19) (w 0x11541ed8c5b099a 0x2e523acc43108a6 0x139c0898c138aee 0x316e21884530a12)) (q (w 0x14cc068818f17c5 0xd2c1a8881708aa 0x15dc5ca87ec97c7 0x10c4229845506c2) (w 0xdf445e87f30fca 0x22cc2f3862d0fe2 0x10c445c84750622 0x295245ecda50fc6)))) (q (q (q (w 0x22f427087ed1686 0x22f66d287e308de 0x369633b863f0d09 0x223a6e5c6450cc9) (w 0xf6c5e84dd596aa 0x37760108bd09bb7 0x377408c81730fd9 0x22f445c8105020e)) (q (w 0x114c22a83db0fca 0x844e44de18862 0x378e23c811507f2 0x14246f2c0210231) (w 0x10c422a845318b6 0x1f946f087ed18b7 0x4b40b04de18fe6 0x312c119805303fa))) (q (q (w 0xc4451d82a10f8a 0xe4175861712ca 0x1fbc6f087e302f6 0x2e0c28a4053917a) (w 0x139c6ca8b83972a 0x15dc35d87ed1b7e 0x1f942188107021e 0x14c06a80db0fe6)) (q (w 0x2e0e5c183be9bc3 0x138c08b80450d8a 0x1f943f187ed02e6 0x14c06a80db0fe6) (w 0x22e4218847907f2 0x14c0688b8f1bc2 0x14e45e87ef0c2e 0xa4245ec9031029))))) (q (q (q (q (w 0x7c438c4b8f8cc2 0x1b043884de185b2 0x2e7c1778ac28e23 0x190463183be973f) (w 0x2f426f3c4ed09de 0x37a61a68107020a 0xa426f5c1730a29 0x32626f6c2cf0326)) (q (w 0x29b4344868b0952 0xd846f685770d82 0x41c08283db01ba 0x44c0228b6c9933) (w 0x1b442bb8479022a 0x36fe0b98dbe96db 0xc1414681e105b1 0x1a146b985dd0c92))) (q (q (w 0x37bc16087fa9bdf 0xfec6df87e30622 0x2e54390871b0fe2 0x1ae436086bb137e) (w 0x11541ed83610aee 0x13143fc8475097a 0x41c082843108a6 0x3743f68c5b1172)) (q (w 0x14c3f287f30fc2 0x37be39383049b7f 0xfec6f8c231077e 0x23bc3fd86851472) (w 0x1f8c2ee8271058e 0xac0b98a330522 0x37746f4860f0232 0x4140838dbf0fde)))) (q (q (q (w 0x131445c84750ff2 0xf6c3f68c5b097a 0x37422984550976 0x14c3f087e50fe6) (w 0xb4c0f740538862 0xe0c2a685e483df 0xe0e1dd84a9047e 0x309a1ddc0f312fd)) (q (w 0xb2c6e54dbf8c9a 0x25642e283ac9bd3 0xbe430984bb1b12 0x4224acc4c50f7e) (w 0x2e544e486e70006 0x18fc34283fb1b13 0xf6c1ad800912b2 0x37ce25e804b06f6))) (q (q (w 0x12f41ed80091b11 0x37d61fd8da89b13 0x1e9c3df89df0f81 0x37de0e4855e93bf) (w 0x17c431f8b8d0549 0xe446e82a49bf3 0x37f632383be9bf7 0x1a2c32383fb0eb5)) (q (w 0x25402c4dff8d12 0x380e5aa87a69c03 0x1a146e083fb0e79 0x37065b285dd1472) (w 0x381632482af0d11 0xaaa703c3f30a25 0xe44c14e098c52 0x132426087409c17))))))) (q (q (q (q (q (q (w 0x383e2c285409c1b 0x1152692c2cd1a49 0x24a6edc4531bb6 0x1774331422f845e) (w 0x20ac6df88209c23 0x11d401485709c27 0x2421888b908a2 0x20b42b088228ae3)) (q (w 0x18a44c18ad89c2b 0x183c326866f0b26 0x2cea4c1c6a10072 0x1f342a24e178d42) (w 0x1f362c28937058e 0x2b0c4de82bb1279 0x383c29e82170be6 0x193454c85850c1e))) (q (q (w 0x1abc40f493d8072 0x386e59d88849c33 0x2c0a01ac03519dd 0x2312581c6290626) (w 0xc4c34b48c589da 0x29b45c94cef8c52 0xd9439786f29c3b 0x38862fc853c9c3f)) (q (w 0xc32711c51d0a79 0xe40fe430d8072 0x1f2e01c87ca83fb 0x146a46ec03911b9) (w 0xe44ee451b8072 0x27ee01c89fa93bb 0xb8a4ebc03913ad 0xe416e42e38072)))) (q (q (q (w 0x2a0601c8a8085bb 0x25b22cbc0390b2d 0xe455e496d8072 0x270e01c89c2957b) (w 0x2102562c0391589 0xe418e48418072 0x4e01c8012863b 0x95210ac0390429)) (q (w 0xe400a42558072 0x5e01c8016802b 0x22ea57ac03915e9 0xe457748bb8072) (w 0x2f0e01c8bc295df 0x29a039c03900e5 0xe44a840a78072 0x2be601c8af892a3))) (q (q (w 0x2ada5efc03917bd 0xe44fe4ab78072 0x27e601c89f893fb 0xb7a5cdc0391735) (w 0xe454742df8072 0x30ee01c8c3a951f 0x3092687c0391a1d 0xe44954c258072)) (q (w 0x33ce01c8cf29257 0x8725dec0391779 0xe4650421d8072 0x2e7601c8b9c9943) (w 0x35b26ccc0391b31 0xe46cd4d6d8072 0x363601c8d8c9b37 0x355a50bc039142d))))) (q (q (q (q (w 0xe44f24d578072 0x38600480e08073 0x1f024f2cb131141 0x2f44914e258236) (w 0x24644424e278012 0x38ae00987ac9c53 0x2c42291c65d0a45 0x16ac548465d8d7e)) (q (w 0x38b60e382591623 0x1dfa717c0170ee9 0x38c60098017002a 0x1ea2719c0530f49) (w 0x1fd41df4ab39566 0x114458e80d506ba 0x38d62188c1708a6 0x32f25a1cb431045))) (q (q (w 0x250c70a4cbd84ee 0x11e41bd8b43197a 0x38d41ae83bf0aee 0x10c45f18c1708a2) (w 0x2acc27184e709c2 0x38d444d4ab39c66 0xc440688dc50382 0x22b44168d3104ee)) (q (w 0x139c7198ab30f82 0xa52559ce2909c6 0x19aa5a1c0d1144a 0x1aa454742898512) (w 0x268635489a0951f 0x213c62d4be382f6 0xc445f14cbd9a62 0x37465e4be39c66)))) (q (q (q (w 0x2acc5f187fd0f52 0x32f606e880697c7 0x2f8c55987b3119e 0x1ff462887a897c7) (w 0x205462887c09b8b 0x10c45598be31c2b 0x2f8e2708a8e9567 0x34c471bc0d11a71)) (q (w 0x207c41587e31566 0x2047124be397c6 0x1fec0868d3101a2 0x22b4416888502fe) (w 0xc32559cab317c6 0xba61a2834705d2 0x96c16e830d0681 0x34f216ec2e9049e))) (q (q (w 0xa2454242e98d52 0x68c30b8a9e8513 0x1aa40bd82dc8683 0x3441a042dd9c66) (w 0x22446698d3106b6 0x2acc21882dd115a 0x329443c42dd9c66 0xb745598e3301a2)) (q (w 0x16bc54042dd919e 0x9a434c8a859692 0x38cc54fc3190d52 0xb742188e1509c2) (w 0x5c00a8e2a85bb 0x67c2c4853e9693 0x2c1c2df853c97c7 0x179c2f985af1502)))))) (q (q (q (q (q (w 0x1aa418c8b9f0d32 0x11440c2835b09c2 0x2acc21887fb0fde 0x28144954b9f85ba) (w 0xc640c28ca5867a 0xbbc18c80389a7b 0xb745cf84e11a7a 0x67c2c485409a7b)) (q (w 0xf7468b893a9c57 0x19ac11185dd0c8a 0x32841638a810cce 0xd6c1a088151c56) (w 0x10c427384e319a6 0x9a4068810d0012 0x2e7c45688851122 0x233c69e8ab305ba))) (q (q (w 0x2e7e192803885bb 0x334c1ad8e2b0fc6 0x208441587e30862 0x34f67058ac299a7) (w 0x231c0b44e398c52 0x34fc19289031922 0x334c40f48c78c52 0xb7655982dd105a)) (q (w 0xcf2559c4e11606 0x5ec46e8c919256 0xa5414c819b04f2 0x184c17688cf01a2) (w 0xb742188ab31c2a 0x5c3ab4cd39c66 0x151c1504d3f8026 0x5fc08683111c4a)))) (q (q (q (w 0x233c3fd80d105e6 0xc26184892a9c4b 0xb8455e892b159d 0x2acc7124acf925e) (w 0x25fa559c2dd19a6 0x10c46e28cd381a2 0x38ee03f83b29c4b 0xb745598e25119d)) (q (w 0x2b165f88ac485bb 0x231a5f8c32718d1 0x1f8c0688c6982ee 0x2acc27088cf105a) (w 0x27b43db42dd85ba 0x27b606e8d090f6a 0x2b6c559ccfb0d39 0x18c423784a106b6))) (q (q (w 0x3543fa4e258896 0x38f621887a71016 0x1e1403f842d076d 0xd6c6f5851502ea) (w 0x73c1db4e3f88a2 0x106413b8e0b0546 0xa5446b819b1c7e 0x10c4228835b01a2)) (q (w 0x11bc2508e33119e 0x27d2720c44b0c62 0x18a471285fd181e 0x27b471e4e438832) (w 0x38ac71285f90f56 0x10641ea83bf1c86 0x38fc314802906b6 0x138c27384e1064a))))) (q (q (q (q (w 0x233c2188451163a 0x18c423784a11c66 0xafc55949ed8896 0x11bc15181b90382) (w 0x18a413b841906b6 0x38fc163850b1a46 0x34427089ed1c82 0x38cc467843108a2)) (q (w 0x112c318846f0942 0x142e0248d02857f 0x1bc44f6c52d0331 0x17746ca828b1a2e) (w 0xb44335866707ba 0x31a2559c7f90fc2 0xa455980d109c2 0x10c42288b1d119e))) (q (q (w 0x348e168866a9567 0xb7415f89191565 0x1b140228478857f 0x5cc06a8577022e) (w 0x17741454ab38862 0x2acc1ea83be9c4b 0x11440148b1d1bd6 0x1f026f5c8cf0862)) (q (w 0x34415f87fb1a72 0x139c2718deb119e 0x5471742bf85ba 0xb3c3834deb8026) (w 0xafc7144e2f8592 0x32f665e87b29c53 0xa2a42ac1c110a9 0xafc65e4e3d999e)))) (q (q (q (w 0x199a71fce29119e 0x390e2968e419c4a 0x39164038d2305a2 0x15e433385dd1c79) (w 0x1fbc69182d11c7b 0x38a4722835b0fc2 0xb7415f843108a2 0x138463488149c8f)) (q (w 0x391c46780d11c52 0x387c0cc4e3f9c7e 0x199c2ee8d170516 0x38fc69182d107ba) (w 0x11440148e291c8a 0xafc16e8431119e 0x270a15fc2bf1106 0x334c22942dd8b5e))) (q (q (w 0x14ca714c2bf0862 0x1a8449e4e3f8a32 0x202406e87b4927b 0x391e2708e169c8b) (w 0xafa724c2cf1275 0x38dc22942bf9c8e 0x38a415f87fb1c2a 0x36c55942bf8862)) (q (w 0x2e5e17c8b969567 0x2a760fe83271539 0x772714cd470fd9 0x382c6074e4b84d6) (w 0x18a413b82f5144a 0x382c1718946944b 0x132427943238646 0x2c2279c4a5098a)))))))))) (q (q (q (q (q (w 0x2acc62d4947812e 0x131470b88129c9b 0x393e48c82bf09c2 0x201a728c05d022d) (w 0x2002727c9191c9e 0xb4419c8d010492 0x5ec0bc881f0f2a 0x44c08c81070042)) (q (w 0x21ea729c83702da 0x17844c985510382 0x207c168828d04de 0x13cc1fc83ff05d2) (w 0x1ecc65e84551ca6 0x20dc72782830862 0x13ce15f84c50fda 0x394e07380f10f05))) (q (q (w 0x3956129825f03f9 0x254c7294e5783b2 0x1fb42798c69064a 0x13ce15f84e1098a) (w 0x374634ce170f7d 0x396462d8c689cb3 0x31a6727818d09c2 0x1d641b0898310f1)) (q (w 0x115444184bb09c2 0x1ecc65e88370862 0x393c14182bf18d2 0x231c3fc475989e6) (w 0xa34164864a918f 0xd8428c86bb04e6 0x4b40fe464b88aa 0x5540a780891307)))) (q (q (q (w 0x3c43ba4c6993ae 0x240c463895304fe 0x385c3fc8177064a 0x13ce27084f30eb2) (w 0x1f8a3acc6a11c35 0x2852463c7f91606 0x37ea70dc6170346 0x393e14a88d70336)) (q (w 0x3966190831b03f9 0x13cc15f84c51109 0x397604089209cb7 0x28bc4aa89e30ef5) (w 0x2054309827705da 0x2212517c82d115a 0x1fec51780dd18b6 0x13cc3e08e5b10a6))) (q (q (w 0x139c7268b94945f 0x13cc15f8853110a 0x28be27987c1145e 0x594179812d1921) (w 0x20b4270831102fe 0xcdc1238d4498b7 0x39c3bd895305fe 0x316c2848d3901e2)) (q (w 0x1fec72d88ad145e 0x13cc44282bf09e6 0x13ce4ef87a8857f 0xa402585751245) (w 0x114458e84750a1e 0x10c445c88cf017a 0x1a8c17984008aeb 0x1ff440984018626))))) (q (q (q (q (w 0x15d42628e331232 0x15dc6f2845493bf 0x1efa517c4311566 0x2e52559c7a7172e) (w 0x2c76517851307e6 0x11d41a68ab302e6 0x12ec26289df1172 0x15d615f84310aea)) (q (w 0x38cc5ed816d05d1 0xcfc12d803893bf 0x10043df40398626 0x37144ef8c511567) (w 0x277e1418e330862 0x144a559cab30f51 0x15dc4df873b1a32 0x41c0b681190042))) (q (q (w 0x26fa5cbc43108ea 0x70451988230056 0xba448488ff04de 0x41c0c68455172e) (w 0x10c455980dd1172 0x130c26284bd1c66 0x242615f857513be 0x464289805b1145)) (q (w 0x277e06f8e269147 0x11d40258d311ba2 0x233a559c8b90862 0x10c423a804b13be) (w 0xd6c1d64b979172 0xfcc5ca8d091226 0x11bc25085130832 0xdec0c6844b0c62)))) (q (q (q (w 0x38ea62dc43108ea 0x1e144ef891306b6 0x38cc5cb8c5b02ea 0x112c318846f0942) (w 0x10c423a804b06f6 0xafc2ba89091172 0x5cc58e8c5098b7 0x22e40c6847518b6)) (q (w 0xafc21885751212 0x10c42b884528aeb 0xdec04083b09213 0x351a58ec41906b6) (w 0x233c068850f02da 0x324626a8afc98b7 0x3716350858d0f95 0x2c742864e3b973e))) (q (w 0x36e60bb8db89c9b 0x396e27d850315f9 0x270c72a85af0ba5 0x19bc33883e305ca) (w 0x174e309864d0b16 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(4,548888),(6,1159776240518482691496475560653879871967215620),(9,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(24,118760477499525),(25,990895282853200005),(26,98967322140813),(28,1153061705292939433),(35,151043193563002863555249766407),(36,468430992672219143),(41,756661917842055193),(55,6198795139783477764230),(56,7084310912915574169664),(57,8043699247229109936261),(80,8191282198221545406598),(83,1148553159809441964),(95,155035032051733),(112,1918569481602930360324),(129,8117526774614708363397),(146,222108194734179),(152,120408469831827),(171,1004423675800354956),(193,7969889740290744451206),(195,1121517267924459668),(196,136904097587413),(197,127008962699433),(198,5704802357),(203,1315079681447600132),(204,1315106069726666756),(219,161631296610310),(232,1035925232752582793),(241,127008023134361),(243,4685909891720273322016),(246,137451705696443),(247,563017030409134125),(248,1806001728584532012),(252,75264118741675602070536359),(253,1026920230843105380),(254,12483674284),(266,77380587534764394274947232),(270,8191345248616328667284),(279,1216014784571498502),(285,14899601568),(287,69826371084375),(289,1076482369484349600),(298,106115355779217),(304,869298093987987519),(314,1751932144374407186),(324,37782916828106975730901013),(330,103366241058964),(331,135802303979684),(335,1747442840008957956),(336,1556646),(340,12148121733),(346,14563614787),(348,16510263462),(351,38085627907365398196707413),(352,140204712976574),(354,17181909207),(366,1148557009240957109),(367,17181450385),(369,12685058222),(372,140200685936800),(379,1153060607593193645),(388,106115691323561),(390,140200686117036),(391,1107991623152033961),(395,69825297276990),(398,140203236073608),(401,1148522920488018068),(416,1031432078955454612),(420,80273342496835),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(433,1459212463857246212),(434,1459221259950268420),(444,1026937276964839556),(448,1468220762757849094),(449,6612379995671306050116424070217734),(459,1035945575865442438),(462,1031445275242807444),(477,16980025497),(479,15053020595190753755202),(481,112709740839044),(483,113809252466820),(485,69827377856572),(486,120406322233476),(487,382843355748802585),(488,125908847091925),(491,53332622811168),(501,923346238124015764),(510,38387453479846891496267846),(512,140204712665257),(513,1121523315238371524),(541,1751951388109856789),(548,69826370871355),(550,1139531666433941652),(555,4612140928724500062228),(562,990910679573102740),(566,1148557009912430812),(577,122060287959238),(580,140202229817479),(590,21104030009139818081447655068085469228),(603,1144036915261587611),(633,5608377720134768689176),(634,311992929939422362203222278210),(642,9371909869178868465806),(645,10847153946333888954391),(653,15503704236),(655,15436906723),(657,37782953708079925550424114),(658,37782953708079925550268453),(672,129757741613220),(674,77380587570812985120686244),(675,58337681405923517195878537),(684,131404995559591),(688,140203236311206),(691,15089936610131060293671),(696,28413151353713248478363669),(697,554003234286264358),(698,5172390820788746621075516742623317),(699,15089828501747556081668),(703,1639378441399468108),(704,1639370194458083372),(705,110016824845891428028088388),(715,9445868003702574022860),(721,1648378493358686254),(722,1648386740299874350),(732,1144045712428351662),(741,9683596973184652650833104695131647004783415599110),(745,9445881522746249617577),(797,1121527164602957921),(798,17181909208),(805,2433697214616478767305252373416971586554587619451274952710),(810,1148553160883421371),(812,1144052860663316666),(814,32038895677780574549164076),(815,90552450345192613884011914413332137122607663589507076),(820,4612235513113438953532),(826,1153060608667254972),(828,382838957232504857),(841,1153061709118496990),(844,1153061708313116862),(845,125355601207437),(858,1751936540138848260),(859,140204444541154),(860,1769950938648330244),(861,1787965337157812228),(862,1121526064957112516),(863,1751958533056086060),(864,1823994134176776196),(865,3318039),(866,1842008532686258180),(867,117110136324243),(868,2435051291319650533380),(870,3252489),(871,3318025),(872,3350793),(873,3350797),(874,3350799),(876,3252501),(877,25389877416323669033009156),(878,3350805),(880,3252503),(882,139104663568468),(883,3350807),(884,3219739),(885,3318043),(887,3219749),(888,3252517),(890,3350821),(892,3252519),(894,3350823),(895,1769972931565568044),(896,1787960941393371154),(897,1783483730447679532),(898,441403896880578610),(899,1819512527466643500),(900,1842030525603495980),(902,14352044320389790793794),(903,1769946542883889170),(904,19949416080169151068422148),(905,14499618272979467206722),(906,14794766178158820032578),(910,3350845),(911,114905475432480),(915,3350847),(916,563003284902903825),(918,68726724976693),(919,3318085),(921,125908376821907),(923,3252551),(924,3318087),(926,14942340130748496445506),(927,2150158273189152981948456065581074),(928,14610298737421724516418),(929,222855202075917003446466691076),(930,752161617823416390),(931,3285329),(935,3318097),(936,3318109),(937,16980222145),(938,80273342496875),(939,92368775725188),(940,1148557008099590240),(941,307041169819187842248950251586),(942,1026900988382969956),(944,76771438557433324471173196),(946,954843394345042004),(947,864771401797632064),(954,1134987379439861884),(957,1143994578694602878),(958,963850593599782998),(959,1035908187637710950),(960,684627416702812184),(961,80273342496864),(963,544992186539229222),(967,544996034964398118),(973,92919471218821),(977,544992186538844167),(981,140203236540585),(982,810728206269186100),(989,4612122919274128515097),(993,136905574113495),(994,15369412781),(995,1153060608197230779),(996,122609573044256),(997,1153061709319864540),(998,77380587539282838314983444),(999,14429618323),(1000,118760410251335),(1001,140204712960181),(1002,125908511531215),(1003,16711876821),(1004,544994935452770340),(1005,68726255427661),(1006,118761685827750),(1007,9408979025203169960124),(1011,54429382639636),(1018,1012666085185398941849200246788),(1024,2150098844208105591415719610859524),(1031,3837377684775725842509),(1036,73752887527039391577047177),(1043,1010191112170186332089059213378),(1048,1117012568181407864),(1050,127008761233577),(1052,77380587633871627382128813),(1054,1040456870329131143),(1056,17114218668),(1057,125906229469332),(1058,4612122903329531928601),(1059,959366238378991749),(1060,1098977826223325317),(1062,1116972980930379896),(1064,116009819324548),(1066,1148553160413397161),(1072,468430992672546863),(1080,572025878461669447),(1087,972894627769155717),(1093,307041169819187842248950194242),(1098,572025877991931983),(1103,106115020226720),(1105,534849946030915780637762986004),(1107,118208842694809),(1111,463924093772251215),(1112,1139548160517644476),(1113,16510337205),(1114,103366241099909),(1115,69827377741886),(1116,51682885672982),(1117,140204712902837),(1118,98967992909876),(1119,1148536666665402575),(1120,563003286044123168),(1121,135255970693295),(1122,123315119551120691188826178),(1123,1148539962045464640),(1124,130857387319462),(1125,51682885394454),(1126,9445881522748330311893),(1127,50583374045204),(1128,1148539965267435730),(1129,846776246486589580),(1130,122060287959247),(1131,135802303979668),(1132,1067452076055625780),(1133,1067469668241670228),(1134,12953575596),(1135,118760209064072),(1136,495453140528439366),(1137,977380083239649332),(1138,977386680309416000),(1139,119307280253012),(1140,119305065365528),(1141,119305065463832),(1142,977380085454241844),(1143,9408979022452780179644),(1144,113260906021007),(1145,1148557009576755388),(1146,51682885673030),(1147,1153058410315055317),(1148,140204713124056),(1149,119307280056404),(1150,54432134520902),(1151,2089126),(1152,17114652841),(1153,2089138),(1154,1139544861513105604),(1155,1108012517094514854),(1156,3468402264857574277144),(1157,127008090284242),(1158,69827377872990),(1159,118210855846020),(1160,1139529467276443853),(1161,47834460618772),(1162,69827377872958),(1163,9445881522748867313852),(1164,2089141),(1165,1108007568621101222),(1166,122060287959175),(1167,1026887242541228128),(1168,14496768136),(1169,2435078316766309433348),(1170,104463940657294),(1171,563003285440069692),(1172,10268868744),(1173,106115355779241),(1174,990910679573176468),(1175,1153027620096778400),(1176,30830486412040401280090116),(1177,136905640345652),(1178,16712106200),(1179,1153060608197492924),(1180,139104663273524),(1181,262470492037476332793191841836),(1182,1148557008570138820),(1183,140203773083820),(1184,135251876978823),(1185,127006479278144),(1186,134153036538003),(1187,6494042131851214160008),(1188,16510238783),(1189,9445872513898734166197),(1190,1153061705292783769),(1191,9445872513900343959613),(1192,117110136520878),(1193,12752068743),(1194,12953395335),(1195,118761551569049),(1196,41542756359036509389633204088426111000),(1197,140202229817554),(1198,118757524668552),(1199,84122639433780),(1200,77380587534779238151790760),(1201,1139529467276443796),(1202,134153036538004),(1203,572025878663045180),(1204,8412688191692588777604),(1205,1841985443277717510),(1206,105015844151461),(1207,140754468577468),(1208,119307280253014),(1209,1108004270019068039),(1210,14094074003),(1211,1745043),(1212,127006949056644),(1213,130857387475110),(1214,130857387475113),(1215,16980025492),(1216,12752117929),(1217,11678351515),(1218,16510361778),(1219,1139516821214666912),(1220,92369245610068),(1221,69825498669118),(1222,17282053276055626889155732055487725572),(1223,9335052421375286984858),(1224,972891881875906693),(1225,17114218662),(1226,46733808001044),(1227,127005405552775),(1228,1144045712428294318),(1229,1153052360450875589),(1230,1126021967399051411),(1231,95119098544264),(1232,1148524020603625632),(1233,1153060606787821737),(1234,572008835561537558),(1235,106114214838408),(1236,118761551667348),(1237,314473646127153998484904353836),(1238,65289225819766613115871252),(1239,118757994471557),(1240,16712122581),(1241,125909249728676),(1242,74357940935341590908985522),(1243,45633759518740),(1244,274854729019115366590001463342),(1245,21103746043025664075431042373938323519),(1246,9445881522749001547998),(1247,1182079707477549035912689670677829907248103428),(1248,1393962650317358500624415881583126218140696582),(1249,139100905971886),(1250,972891881876037785),(1251,9445881522749001547966),(1252,262473514794756239832709087236),(1253,563007134804353069),(1254,572010485164728400),(1255,572010484829143110),(1256,436899746759057425),(1257,16980336855),(1258,9335151505515361181892),(1259,16980091054),(1260,77078097897519443577553043),(1261,67792777977970753722514664202713972768),(1262,135256306262164),(1263,3136185196506557620230),(1264,73753182891143736221933650),(1265,16980025491),(1266,16912310364),(1267,16980025477),(1268,69827377856604),(1269,69827377725500),(1270,10773389469341865779204),(1271,436900847075991577),(1272,140753461969069),(1273,1153058410315284693),(1274,140204578291884),(1275,562985691106377760),(1276,17181450400),(1277,17181450416),(1278,16980123808),(1279,17181909173),(1280,1126004373065261210),(1281,414377898519330836),(1282,122058542899360),(1283,103912238432348),(1284,572010484829167686),(1285,4612100396326712680473),(1286,1031448573777313925),(1287,563017029805252677),(1288,66498779337639292866560134),(1289,81919790981188),(1290,134153036538020),(1291,1040433780048076967),(1292,131404458352762),(1293,9335174023513095176360),(1294,67623992074260),(1295,58035080926042198874169369),(1296,563009333223923732),(1297,563007134804615245),(1298,9408704272636323373120),(1299,141303955308668),(1300,1126021967399051474),(1301,140202498285778),(1302,936845489248239752),(1303,8295745714558427387551783061757975),(1304,1098977826827509908),(1305,382835108740366361),(1306,1126004373065261234),(1307,1139536614974136484),(1308,69825297104947),(1309,106115489988768),(1310,414379000178581529),(1311,4612122915425703338009),(1312,122602056810528),(1313,140754200461543),(1314,140204511707358),(1315,16712114366),(1316,238708374114467845),(1317,990895282853150867),(1318,7674638263316085088398),(1319,563000534983155732),(1320,16510337075),(1321,1031445275444158597),(1322,1144031964371361887),(1323,9224480056518695886995),(1324,1121489226686472340),(1325,16711999701),(1326,136905708437657),(1327,7674606730971398152334),(1328,990912327162527892),(1329,17181909145),(1330,14496768148),(1331,999887088206897294),(1332,1121515615502409814),(1333,136905574113433),(1334,14905541226988472623148),(1335,68725584339012),(1336,136905708208309),(1337,454892702778204165),(1338,9002984003701568995476),(1339,16711868629),(1340,135802303979653),(1341,7674638264415596716168),(1342,1108004270018969747),(1343,118761685827731),(1344,12953559214),(1345,495453140528439334),(1346,140203773141168),(1347,140203236565161),(1348,314470321470415540720478142508),(1349,16711983320),(1350,224853215207430),(1351,17114579137),(1352,1071953480082833553),(1353,1130537659506532500),(1354,15503605935),(1355,140200686010534),(1356,1153060609606852796),(1357,1108012517093875847),(1358,9408839378975272992903),(1359,140202632290473),(1360,15503605895),(1361,999903582626250897),(1362,936845490254913671),(1363,1031423832416747653),(1364,16510263471),(1365,15503704245),(1366,1040450275138142343),(1367,62871226962398830050476096),(1368,9335151509363249086587),(1369,37782510954693660796002357),(1370,1071978770998018193),(1371,140203236270257),(1372,6494006103054195196039),(1373,134155788370125),(1374,139101174472878),(1375,1108016365720871110),(1376,1581222),(1377,9445881518899099844780),(1378,9445881521099733975212),(1379,136901815607460),(1380,16711663797),(1381,1098984424098644121),(1382,16711565487),(1383,1153060605781156000),(1384,64986330637898063820193927),(1385,262468981064678267941168398340),(1386,88255422209552704338296836),(1387,382843355748802580),(1388,9445881522749001416894),(1389,1148555359436914878),(1390,9334975842585475760268),(1391,7822234720708013883476),(1392,1130538760897487046),(1393,1148555356550946997),(1394,968371786755506323),(1395,14429888659),(1396,3173137230899041058820),(1397,53332421550148),(1398,572010485097603104),(1399,1148557008100319413),(1400,37480611392548597437677612),(1401,1026918033095172228),(1402,139101174464657),(1403,120960709206197),(1404,9408979023553902420158),(1405,1117015317564457080),(1406,981897982156210240),(1407,1144034165945630846),(1408,936845490254913669),(1409,140204712902849),(1410,121501739794452),(1411,1148524020469465248),(1412,6494033124651959386247),(1413,135252682432678),(1414,563003285440167968),(1415,16912310332),(1416,1040428282691240081),(1417,8389484636),(1418,118761685901510),(1419,68725651243067),(1420,9150521906049252991096),(1421,69827176046639),(1422,761192455101538373),(1423,69825296998447),(1424,68725181653069),(1425,81915763957768),(1426,1098981675319459988),(1427,1153061705292939440),(1428,37480722203628425615786028),(1429,37480722217145821701881905),(1430,110621398422651286210592814),(1431,32039854998555396720312336),(1432,127008492937429),(1433,37480722140567033904218156),(1434,25390246427772384673071110),(1435,135254830145749),(1436,1148557009711120606),(1437,140754603188446),(1438,1148557008100319422),(1439,32038858743756181790359570),(1440,1139542110049312935),(1441,7084364971505539874837),(1442,563000535318634528),(1443,68725651284027),(1444,981897982156111924),(1445,9445701345220748083264),(1446,468430992873758767),(1447,136348636741648),(1448,262473817100029646078455365636),(1449,3837386691975785865248),(1450,139101174407316),(1451,1459212464192790532),(1452,486445941273698372),(1453,139101174407332),(1454,869294244891705468),(1455,184724061036560),(1456,168797668150216573936684183442075429158916),(1457,12952707139),(1458,8523702366),(1459,69825297129531),(1460,141304223744064),(1461,141295700901952),(1462,1012661249297580984451612180484),(1463,1139536614974202029),(1464,1108016365720871127),(1465,140203236540631),(1466,1116972981131706488),(1467,108864805675144),(1468,572024229395554336),(1469,414377896640176147),(1470,572025876515348512),(1471,108312969494662),(1472,1026940575633997924),(1473,8275485590897981956027835883208736),(1474,1139516820744937641),(1475,15503909077),(1476,140203236450473),(1477,9003002017000365523125),(1478,105011884277854),(1479,4612176961917619044372),(1480,572024229395554366),(1481,69826370846779),(1482,123314344747336099095494722),(1483,3468402264857574285336),(1484,135252682358823),(1485,981902929958592644),(1486,981897982156251301),(1487,17114169513),(1488,269902968788186869195566759980),(1489,1837529677708247086),(1490,1026917481862799460),(1491,1148553160413692070),(1492,135255434215599),(1493,140204712566957),(1494,981902380337037398),(1495,1801509124409081902),(1496,140203236507863),(1497,9408947493957323702462),(1498,118761685926023),(1499,140754468642997),(1500,21103644601263457654040081686669410348),(1501,50583642480708),(1502,9335151509363248971948),(1503,134154714316981),(1504,1819515279198765102),(1505,633901773749102415626188144828),(1506,136354073288824),(1507,113809185407112),(1508,454892702778163205),(1509,38388006931716396070641746),(1510,53332488609824),(1511,1108012515215138985),(1512,30225949706249592599789572),(1513,122408425186410819356295234),(1514,119688342092277903713206338),(1515,140754468692149),(1516,1153061709319676109),(1517,563003286044188704),(1518,569517103277352646072343863432),(1519,12953534641),(1520,9076838537839242690726),(1521,1099004218327802025),(1522,972891882479747205),(1523,1108004270019068111),(1524,118761216065669),(1525,73752444949314404689027219),(1526,103912238317660),(1527,936844940499099788),(1528,140754602934447),(1529,16980582581),(1530,140204444647640),(1531,114905475416096),(1532,31435871794158843363450912),(1533,125908511531156),(1534,1468220762757849127),(1535,4021840609817492029444),(1536,269901155104287026273338302525),(1537,792726454291169289),(1538,468430992672694351),(1539,75566940623003356736667826),(1540,1765480330611507246),(1541,1148547662855405744),(1542,292766964148076561),(1543,1107989973884592297),(1544,130300517253180),(1545,17614238568164834107961725334996574212),(1546,1148553160413692102),(1547,454914145603756037),(1548,563017030878896181),(1549,9335151485721131761812),(1550,1886474563802689492889026456379398),(1551,16711876801),(1552,1035950524204638342),(1553,756688859836784772),(1554,1153061709319880876),(1555,1153060609606852828),(1556,92369379704964),(1557,125907236061293),(1558,1153047412648550576),(1559,9408979019154983493822),(1560,2990417),(1561,17114800344),(1562,950343643813716100),(1563,815249950120132740),(1564,47833453633555),(1565,76473782561666368001269941),(1566,9003002020299101733012),(1567,959370086871089300),(1568,68915708509051679579209860),(1569,92369245610118),(1570,1099008066954502308),(1571,1121526065091354820),(1572,1153061709118619870),(1573,99517077823622),(1574,16980582646),(1575,140204712829121),(1576,414377900465627161),(1577,20605244974835051226356791550004461634),(1578,9408965511654300860594),(1579,9408979022453182972082),(1580,1035925232349929606),(1581,51082761019305484830302293),(1582,423386199231766547),(1583,9003002018649834406021),(1584,9187469459386929922181),(1585,563017029469773901),(1586,92919739654279),(1587,436884899660742676),(1588,9335043388883304874129),(1589,120960776315013),(1590,118758598508697),(1591,1108016365720846543),(1592,140202162692249),(1593,130857387704535),(1594,15503605929),(1595,16711983257),(1596,1031443076219551892),(1597,8449559153044570308740),(1598,74961296977442542328152200),(1599,1031427680908943508),(1600,9335178535360133562461),(1601,140754602811582),(1602,140753326710833),(1603,127008962683044),(1604,129757741752484),(1605,140204713099439),(1606,1153027620231151769),(1607,73752592523266994566897812),(1608,9335047910078071439424),(1609,9002984002601856114836),(1610,8744783630414852522182),(1611,1139544861513105572),(1612,95042366040467542734908474590808709660651551459581975),(1613,1153052360450580625),(1614,127004935749768),(1615,139102651064525),(1616,869298093988085913),(1617,118761148940424),(1618,8191223667921345912992),(1619,1153051260939149481),(1620,604181238061297200769406279688),(1621,9003002018649833898131),(1622,9445804952206936891567),(1623,185594998984065189865095425354166655745147049743646724),(1624,1099005318040944804),(1625,972891882010255513),(1626,130857387614374),(1627,110016824845891427021455428),(1628,562985691106394148),(1629,923334691372802184),(1630,810731502253547541),(1631,140754602811568),(1632,140751381332143),(1633,140753327743152),(1634,140204712845487),(1635,9335151498367663227076),(1636,122602056712224),(1637,1108007568822436055),(1638,563017029805154349),(1639,129757741613093),(1640,1153051260871901359),(1641,16980025365),(1642,135254628827351),(1643,118761014722696),(1644,981901280825409620),(1645,16510140563),(1646,16711852185),(1647,69825498636355),(1648,118210252128422),(1649,140204712960220),(1650,1648386740299874343),(1651,16510640294),(1652,139104932790487),(1653,954847243642388564),(1654,108312634007700),(1655,1153061709118423233),(1656,4685936918815998386255),(1657,9445872506202891190441),(1658,127005338443912),(1659,127006345150630),(1660,47834460635158),(1661,8818579613909079687364),(1662,1148548762367180998),(1663,73753182891143742128226472),(1664,292766964148019217),(1665,10847153946333888954374),(1666,127008962560169),(1667,139104060408001),(1668,15089819494550180372486),(1669,981897982155882520),(1670,2576128491667288936085707345477676),(1671,77380587633871626241040558),(1672,563017029805056045),(1673,87971199090833),(1674,2535563673064706809012201162506256),(1675,563000534513369133),(1676,1468229559052197894),(1677,382838957635182617),(1678,1022438075987951764),(1679,959359089606967428),(1680,572025878327337013),(1681,563009333223759925),(1682,68723436593188),(1683,96768365985945),(1684,563003285440184340),(1685,1103479775576621203),(1686,436900846270357521),(1687,572025879535558743),(1688,563003285574426644),(1689,1433766),(1690,1433769),(1691,110016861820443817507520556),(1692,11342651540),(1693,96768365756551),(1694,1153061708849987756),(1695,981897982156013702),(1696,2040021),(1697,3468379737510098706453),(1698,96768365895815),(1699,92919471218836),(1700,1116976830227726456),(1701,12876304794493026664514),(1702,2515281262251981731508037960171586),(1703,17181909236),(1704,16712106137),(1705,1153060609606721597),(1706,896286151345365074),(1707,9408979023550479843517),(1708,7674633757517434462344),(1709,572011034853392434),(1710,262463237744553761983627837444),(1711,17614096561584327188230061121174118446),(1712,4685909894469454929945),(1713,144295842370696156140246925981062556663840),(1714,2072825),(1715,135255904018598),(1716,130857387729065),(1717,76775497444674020832575662),(1718,76473561164703736517722281),(1719,130855843766437),(1720,3910970977696532979718),(1721,572017631654699070),(1722,16712106199),(1723,572010485164728352),(1724,436899197473169440),(1725,572017632325853246),(1726,119860593524832),(1727,140754468847821),(1728,262470492037476332790507159556),(1729,1139532215585275928),(1730,122060287959250),(1731,122060287959187),(1732,17614299425298978765985462968905818118),(1733,96768366002309),(1734,8781690619463803961513),(1735,1728702),(1736,262472305979671137239970709570),(1737,19949194593124084025966596),(1738,119687567288493311217205314),(1739,1648378493358686257),(1740,136901949751465),(1741,9408965512754617893036),(1742,990909029164458132),(1743,120960574496901),(1744,572024229798355023),(1745,98531217857769513719308294),(1746,626471413061253009550160543838),(1747,1643872141999194156),(1748,262474119257666047147430658054),(1749,382835107062530056),(1750,17114833127),(1751,68725584339004),(1752,549493036447842323),(1753,87971198992517),(1754,121502545084448),(1755,1359935),(1756,12148088985),(1757,121501739794500),(1758,135252682260531),(1759,1153061709319807196),(1760,2576098779594782961553203148513298),(1761,1135006620222013504),(1762,140204712886445),(1763,1315079681447600149),(1764,468429893160902701),(1765,68726724984891),(1766,15089914069593136472110),(1767,968388282382753937),(1768,4612122914324849532953),(1769,436884902143983641),(1770,8412584591855373484132),(1771,92919001407633),(1772,68726725238869),(1773,247613700556306142509884555268),(1774,30225949706249592599814150),(1775,8707894634869595381927),(1776,37480611406061045989883948),(1777,1182075624255299484123335678538351554777497620),(1778,310765968152494085),(1779,1010197460063806521014512951362),(1780,68726725025851),(1781,1135026966690889852),(1782,454899300049461268),(1783,1842007436194955310),(1784,2251609936497372893390938487382074),(1785,161646924008001037514266712999864550303097667711074327),(1786,274854729019115365490154291206),(1787,1108012517094375559),(1788,138000655704158),(1789,135252883685548),(1790,123315119627687931564097602),(1791,21104009714348698306058638328865505342),(1792,891803995416363143),(1793,9334921779597931872280),(1794,69825297096763),(1795,436900846203625504),(1796,140200484683942),(1797,17114325164),(1798,119688268305299409180672066),(1799,139103590449316),(1800,68726725247027),(1801,77380661285711338512613440),(1802,76773431058011906800001106),(1803,17114833118),(1804,141304223498304),(1805,125906699329705),(1806,122106193749526506361020460),(1807,1319609671501783044),(1808,1130537662728151236),(1809,1099008066954502340),(1810,67623992074276),(1811,108099036849946628),(1812,87971199090784),(1813,125907236135081),(1814,15503581329),(1815,14905446628856040955950),(1816,1035947774888738918),(1817,756688307261988949),(1818,2150190464163941404825787998781465),(1819,11342651413),(1820,140754602934444),(1821,140204712886441),(1822,69218234859624297375694901),(1823,468430992873914404),(1824,563000534983155748),(1825,37782953708079374922121269),(1826,8412526029114077519893),(1827,17114832991),(1828,17614096554156082120668584884350394414),(1829,92919873806472),(1830,51082761019305484830171205),(1831,7121289988699581653140),(1832,144128933447737351),(1833,84122639843424),(1834,12483698857),(1835,837762450564874376),(1836,1564844),(1837,1148540514217754688),(1838,14496899225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2671181,get4 s2671181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2671181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f82484cb971211 0x66c50a4b978776 0x5d4216878a9cbf 0x1f644474e618762) (w 0x22bc0c7819f1652 0xc7412f889903be 0x4340048b9f03fe 0x131425e87f90102)) (q (w 0xafc48484310986 0x2e62731c575021a 0x1fc40fe8a8304fa 0x309416085990b5e) (w 0x36fc6e287ef1c16 0x242425d86290d42 0x398c2ba82bf021a 0x11d402589de9733))) (q (q (w 0x38ea732c4311b7f 0x43415f89090976 0x15d65cc8e630aea 0x192e3a0864b1b11) (w 0x2e66403884310f1 0xcd210ec12b0439 0x3f43c04b4d969a 0x24644034e3b81d6)) (q (w 0x190c2564e638aea 0x13ec2818d7c9ccf 0x1aec70688829cd3 0xdf4163802b11de) (w 0x17bc43d828d051e 0x2b0448181c104de 0x12ec3f68837103e 0x23be218845518a2)))) (q (q (q (w 0x1fc08c816f0f29 0x11541ad83b300b6 0x21ec68288789cd7 0xdec73588ee9cdb) (w 0x22e4083810508ea 0x112c25087b3197a 0xafc318843108de 0x15d43f68e630506)) (q (w 0x39ae7298d4691df 0x207c1898953030a 0x4344ef4e6f8fda 0x19942968dda9ce3) (w 0x11542ee82730056 0x39ce218828d0522 0x12c41b82d11ce2 0x35f42ca86769ceb))) (q (q (w 0x13ec28182c70bde 0x20dc3ac8c1d1206 0x12ec5cf864d021a 0x220c738845308aa) (w 0x10c423a804b1cea 0x23bc73788b90fda 0x15d615f8e630aea 0x165616781930515)) (q (w 0x12c3acc0dd13bd 0x398e13f8c7491df 0x39be2d3825f0b9d 0x25a269fc0151a7d) (w 0x2d740e781a30342 0x11d43dd8ac106f6 0x1eee3fd84310896 0x2b040bd85470765))))) (q (q (q (q (w 0xc441ad837b0a8f 0x22b4179845508ea 0x385440a84c501ba 0x112c44284a10f76) (w 0x1f04318843108de 0x20b42ba87fb057e 0x5fc41647bb8aea 0x39c4aa877a96bb)) (q (w 0x1fec5ae8d4701e2 0x1eee3dd8575105a 0x5cc2878a2f1729 0x226c1be8885145f) (w 0x1fec40a827718ea 0x1eec45c843108ea 0x2d762ba82bf10a6 0x221425081731145))) (q (q (w 0xdec318846f0896 0x37422a835b08ea 0x1f045ae84310f82 0x2d763dd8575057e) (w 0x1fea70ac27718e9 0x3cc2ba8b5d1a72 0x4347324e7196ba 0x39c440a88b916ba)) (q (w 0x192a732c2bf0aea 0xf6c025885306fa 0x10c422984bd08aa 0x31d430088348c97) (w 0x434559864a9ceb 0x2d7473a889b1cca 0x22e4218847506f6 0xafc3dd8e71102a)))) (q (q (q (w 0x15d444285750ff6 0x15c62628570857f 0x15c43fc86131835 0x1dc035875704f6) (w 0x14c274817f0236 0x1fb406887e11c66 0x1dc0358c368aeb 0x3cc0c2811b1596)) (q (w 0x38cc69887f90c26 0x1f8c3f085750fda 0x380c3df4575857e 0xfcc1df464b8f52) (w 0x144c57683d70aee 0xd34274810f01b6 0x15c627485708f77 0x2374559c6af067d))) (q (q (w 0xa5413c819b1256 0x1efc30982ed0532 0x1eec3d387a90ae2 0x13a445c857501a2) (w 0x15c621882bf139e 0xd844df8b551b85 0x10c41758c7f1baa 0x2b2c4bf882a9597)) (q (w 0x15e4298464b8c96 0x35b428c8acb831e 0x1ed43098b5b170a 0x386c70a87bf0f6e) (w 0x172c4474b5585d6 0x252a2e5c4311b86 0x37e45aa85cb0d5e 0xafc17582771c36)))))) (q (q (q (q (q (w 0xecc03687668b97 0x172c41589e701d6 0x11bc250864b06b6 0xdec1a6844b0c62) (w 0x13a445c89cf0096 0x12ec22a83db1a62 0x10c42b88453097a 0x151a2e5c575057e)) (q (w 0x1ff440982f30622 0x11bc25085750b96 0x273c1bd844b0c62 0x15c422a835b1a62) (w 0x1dfa2a3c2bf0862 0xbac7274571906a 0x9a451d45cb84ee 0x207c0bd857505d6))) (q (q (w 0x6e4560464b8a8e 0x2d6e6528a8116ab 0x151e2a3864b100d 0x235c0cd82771bf5) (w 0x6e40fe464b852a 0x259469a89c296bb 0x15340924c1b8c26 0x372c15b85230bca)) (q (w 0x49632086851c0a 0x1a141fd834b1be1 0x1cf4092843108ea 0x11d4342834b07f6) (w 0x233c26484c108aa 0xafc2188641116e 0xbb4549894a8a47 0x39644c0494b8c26)))) (q (q (q (w 0x77261bc9c31527 0x5fc7144c7f9caa 0x151c07982bf09d2 0x329615f84e9103e) (w 0xc266468309068d 0xafc2748ca5100d 0x151c6dc8574991b 0x36e60c287fc994b)) (q (w 0x32942ba85471a8e 0x36e44fe87fc8aeb 0x34429188130a8e 0x148e6528c8d0aea) (w 0xafc2a3c4e90fd9 0x13145cb87f88aeb 0x1fb471980531212 0xd845b645758aea))) (q (q (w 0x65a484c431089e 0x14bc29980db0afa 0x38d428c890908aa 0x379c37a8e1510f6) (w 0x13bc27685230862 0x13a42ba8b99106e 0x28c461b4197857e 0x220a5b6c61312ca)) (q (w 0x13a42ba8c1b032e 0xafc27487b3057e 0x35406d86c4832f 0x233c4848de2972f) (w 0x11e41a68de709da 0xafc3208c630862 0x15c61ac85709213 0x2db613b8b6d0f7d))))) (q (q (q (q (w 0x38545ccc97f1131 0x30de4bf888e9837 0x2426218890908a9 0x7ec03f81bf1c95) (w 0x19920fdc3610f2e 0x68c70d82c71856 0x8408c816f03f6 0x19043d989090aee)) (q (w 0xf6c1df835b09d2 0xd2c27784ed119e 0xafc21880d108aa 0x233c1ed84e90eb6) (w 0x11541a584ef09da 0x65c15f843101a2 0x15d20cbc5750a46 0x24260cb81fb9a72))) (q (q (w 0x386a615ce590541 0x323644388991386 0x270c50a819b1cb1 0x65c0798908994b) (w 0x1b8470689c0832f 0x190445b81090606 0x11d4025834d16ce 0x1b8615f88b90862)) (q (w 0xcd2484c96b1729 0x16745448d631b92 0x2a0a19ac5190d16 0xcd4181867f036e) (w 0x362406285190bca 0xcd625e83db0212 0x15da0fdc0f303f5 0x1b8426083bf01b6)))) (q (q (q (w 0x11d41a6864118c6 0x10c422a80bd08a2 0x24341fd82bf1172 0x1b8615f843108ea) (w 0x14641c18b2b0a5d 0x30dc39d837d0cbe 0x36c5cb8b990e22 0x2d9c4218b6d1c2a)) (q (w 0x114423a804b069a 0x10c422a80bd01a2 0x1464407452f9172 0x7ec29785748cbf) (w 0x148c0cb86e1057e 0x2f422789c08a5f 0x17940628dc08dc3 0x233c2608da90a9a))) (q (q (w 0x318c18183fb0dc2 0x2d9c32088b7121a 0x10c423a804b069a 0x31615f85231172) (w 0xdf428c8d5b1c69 0x10c44218c1b186e 0x113c068804b1c4e 0x22e421884750052)) (q (w 0x2f40148711057e 0x12c1a68b670aea 0x148c45c843108ea 0x65c29780c5057e) (w 0x185c61d89808dc3 0x38544438899191a 0x1ed417c8e1a901f 0x83a4b5c3610f7e))))))) (q (q (q (q (q (q (w 0x9d459f876b0afe 0x191c11f854d0bca 0x1d6c181832d065e 0xdf44b581191bfe) (w 0xd840158025101e 0xd345b384310042 0x9dc6fc83db0976 0x1d7c1c184cc804b)) (q (w 0x2d9c36287110e76 0x10c423a804b069a 0x11d40128574841f 0xf6c10781fb0862) (w 0x22e406286e1119e 0x14bc15f8523032e 0x9408287b2804b 0x960cb81fb1172))) (q (q (w 0x10c46ed800d1245 0x3160b98118801b 0x83e01083611be6 0xdec13b8df912b1) (w 0x11bc250843108ea 0x3213ac44b0c62 0x128413a8105041e 0xd6c37088cf004a)) (q (w 0x11bc22581fb0a5e 0x11d4025834d0c62 0x148c0cb88b90862 0x13a4403400d857e) (w 0x65e00682bf004b 0x202c4038cf11211 0x1f843ff810d1cea 0x2f423a804b06f6)))) (q (q (q (w 0xafc22888b908aa 0x7ee00681970862 0x7ec3d387bb100d 0x10c423a800d08aa) (w 0x7ee15f81971172 0x1f842278c5b100d 0x2d9c7308334841f 0x1bf4040810d0096)) (q (w 0xd6c4038b950dce 0xdec73a880b06fa 0x83c46787ff1172 0x7ec3f0843108ea) (w 0xafc291800d032e 0x28bc0b98e0683f7 0x201c107c43108ea 0x65c45c81fb0f4e))) (q (q (w 0x3600687ff0a46 0x20422a80d11251 0x9f463f41978862 0x70473a8c750746) (w 0x9d6104828a83f7 0x65c1418cbd08a9 0xafc274800d0862 0x65e15f84e90fda)) (q (w 0xcbe72c8a0503f9 0x39ca19acb1b0661 0xfc4aa881f05a2 0x5dc6a380d11ca6) (w 0x13a40cb834b001a 0x13b44454383857e 0xafc274834b09de 0x133471b88ce899b))))) (q (q (q (q (w 0x27ea1c1c1970706 0xac4f6452384d2 0xb4433282910412 0xc440bd8b5a8a5f) (w 0x1384227852f103e 0x1bd4006864109d2 0x65c1a582bf1bce 0x15fe62887b28aeb)) (q (w 0xafc1c184e90aea 0x65a2bac431001a 0x90a0cbc575099a 0x65c2bf42438642) (w 0xafc274800d0862 0xafc27487ed0706 0x37c35d8e0c832f 0xe0e22a845101ae))) (q (q (w 0x1c84092852f0609 0x3834389873d0de2 0x1904631844f0982 0x24341fd83830462) (w 0x10c40c684750096 0x35c06f8d5c824b 0x27ac2298d111c0a 0x24340258231024a)) (q (w 0x22dc0c688b908ea 0x3415f84310c82 0x12c4914125832e 0x11d406e80d701be) (w 0x10c40c688b908aa 0x38821c1c197001a 0x133661385850c1e 0x464015832d0521)))) (q (q (q (w 0x32640828ddd1bb6 0xf6c227834b0862 0x1c84182452f8096 0x6cc0eb45758dfe) (w 0x25e473a457f9b16 0x1b9e289887a8dc3 0x1bd64fe8e7502da 0x29b4407ca890d15)) (q (w 0x222c1678c1c9117 0x222e1ed834b0e7a 0xbfc0bb89531cd5 0x222a484c4bd1bfe) (w 0x1b9a445c04b06fa 0xa34150832d0382 0x1a1434585dd05fe 0x222c6d483f307f6))) (q (q (w 0x113c1a58b671212 0x1b9e025810d07b6 0x2264484c18513f9 0x25b2491ce751046) (w 0x31946a289298636 0x39c1e6895992a6 0x109c6a38afd01e2 0x144c1d8816d0842)) (q (w 0xdec1ad881f163a 0x39c3ba496b8102 0x351c4fe803712f3 0xec420c851302da) (w 0x20413481df1a8a 0x2424441475b8eb6 0xdf44b5875b097a 0xf6c1a5835b1246)))))) (q (q (q (q (q (w 0x22e423a86e706f6 0x65c00682bf0862 0x37fa373c383024a 0xf6c1a587b30a5e) (w 0x1a2c1968c1c8a5f 0x36a41f983fb0a26 0x12f4107875b9116 0xf6c1a58b670a5e)) (q (w 0x22e421884750096 0x2af41348ab2841f 0x207c297c3111302 0xfcc37a488b9106) (w 0xdec6d488231132 0x5c403f878c8deb 0x112c3d488a318fa 0xdec1ad863108de))) (q (q (w 0x1c7a491c43108ea 0x27f42c28c9502da 0xc124b5c7bf1a0e 0x17841388a3910c2) (w 0x25ac4df802b1466 0x1bd41be8b950e4e 0x12c1a584bb1cea 0xdec44584bd1246)) (q (w 0x83c45c843108ea 0x11bc25082bf024a 0xf6c373844b0c62 0x340cb8383089e) (w 0x83e3e88474824b 0xf6c1a58b670eb5 0x22e2373c04b097a 0x114c62881971b7e)))) (q (q (q (w 0x49600681250862 0x66237ac9df08a5 0x1f8a393c28d040e 0xe0c3fc86e71212) (w 0x38cc02982bf098a 0x1fb40cb88b908ea 0x1bd4092800d0862 0x11d40258053001a)) (q (w 0x65c09288b90862 0x14e5ef8342801b 0x6d40e085531125 0xa9c092c56d0ad6) (w 0x22920cbc00d0fe6 0x49443e84e91326 0x15bc2f2826f0fe6 0xafe00684310ada))) (q (q (w 0x1a140cb86291149 0x1794137856b057e 0x342b684310ade 0xb8c72c8c0e801b) (w 0x188c30682991462 0x2204403819784ee 0xafe274800d01a2 0x22ac31483231165)) (q (w 0x2a0a1c1c1970647 0x1a7440486e78b32 0x3440885e90c12 0x1a946a746f59016) (w 0x6d40e086f50eb7 0x205419286230546 0x1a5a37ac00d1022 0xc9437a85fd0d4a))))) (q (q (q (q (w 0xe0c40888150c46 0x34415f84e1001a 0x5cc6a387bc857f 0x22a44408bdb02da) (w 0x3415f80d112fe 0xe0c06881968707 0x5cc52c87a68707 0x1bd60688bdb02da)) (q (w 0x1f460068d511021 0x10c445c87bb08e9 0x24cc3e887a70f77 0x204415f88070dea) (w 0x2f6a1c1c00d0706 0x2aa417146f582e6 0xc8c311860d0532 0x1f460688277001a))) (q (q (w 0x2974445c5ef1179 0x242600688110c46 0x204a491cbdb1265 0x248c6a7869f17b6) (w 0x201c48487a702e6 0xe0c3e88811102a 0x277215fc00d057e 0x20a21c1c6230c1a)) (q (w 0x3441c180d10b96 0x24260c28a588fa3 0x8c432ec20d0cb9 0x1ab44998d4e9247) (w 0x1eec40346ad9026 0x34401289090f4e 0x963e888110ffa 0x20b23e8c0d10645)))) (q (q (q (w 0x183414c82eb144a 0x1f4606882770fa2 0x1ff440a86a70a45 0xafc01287d11022) (w 0x13146bb4025801a 0x22043e8c173057f 0x25fc4548d390f7a 0xb8c72f4909801a)) (q (w 0x179c4b5c3211cb2 0x21340df82a70542 0x9dc48480eb01fa 0x25044264909801a) (w 0x9dc19180eb01fa 0x3448488ab0c52 0x18344b58ac88647 0x66c46e43238646))) (q (q (w 0xa9c15082971213 0x192c075884d037e 0x3441482eb116a 0x24243b3464b84ee) (w 0xa9c17181bf158e 0x3ac07e8ac91552 0x9dc3258623032e 0x23744c041978646)) (q (w 0x201c69488128647 0x7ec31c464b8d3e 0x1f4440341fb8c46 0x127c63649098f4e) (w 0x2f6c3d3816d12d7 0x24cc40384e90fa2 0x24223e8c00d1022 0x34408862314ba)))))))) (q (q (q (q (q (q (q (w 0x35944094909832e 0x20443e889091383 0x353a3e8c197001a 0x1f4440a888b0c96) (w 0x65c40880250862 0x34a4356464b801a 0x1ab63fe8431100e 0x1ab23e8c6b11a9d)) (q (w 0x940cb88110c96 0x67c51b4025801a 0x192e2d5855c832f 0x1ab60fe89f515c5) (w 0x3ac0958d2b0531 0x6ec0ee488b84f6 0x13ec41841bb84a6 0x1960328b089213))) (q (q (w 0x1ab24efc59303f9 0xb8c14a46ad85c6 0xde41db49ed81e6 0x27d64b483c1080a) (w 0xa5413c819b03f9 0x97403249fb8532 0x3f4075877480cb 0x2896095816684bb)) (q (w 0x28be4df836108a9 0x10c46bc84e90986 0x16b44184a3782e6 0x16de2db869c94b3) (w 0x2ace1be84ef08e9 0x1502571c1bf1099 0x2422584c58706d2 0xc0c19a49098a06)))) (q (q (q (w 0xb4450e8c18866b 0xedc2028396963b 0x17bc63a4b2b8766 0xea44cf41fb83f6) (w 0x15024cfce2b033e 0x2b5a5adc1a506e2 0x39646cc4b6d8056 0x179c2f985429733)) (q (w 0x35bc2238bc4981f 0xa94346868f0c0a 0x147c0ce884d04fe 0x20418e8d4503be) (w 0x186c3148b9f04be 0xca435982830896 0x944548dd10f7a 0x349a346c00d1102))) (q (q (w 0x306e5cf825f033e 0x1acc6e887bd0d1a 0x9400688a91102 0x127c72e468d8652) (w 0x30de2628d20983b 0x232261dcc1d0d19 0x70463a82a10d1e 0x7fc5448a8298b7)) (q (w 0xa9c15281b51cb2 0x14642f2826f04e2 0x22140fd864110f6 0x1a9463ec623106e) (w 0x282c26084c90862 0x21e43d980250d1a 0x1a943e04c7f9876 0x946e882d112ce))))) (q (q (q (q (w 0x31fe3468c3b18fe 0x28de0898107146d 0x143c0b9802501ba 0x7ec2748899191b) (w 0x5cc447884f115a 0x31fc4418c3b0f7e 0x1b9c34e4c958d1a 0x23fc48181b50bfa)) (q (w 0x26fa373c4e1064a 0x254c13f87750036 0x44c08383251206 0x35e442784c30dce) (w 0x5cc012843101ba 0x325462d889908a6 0x223c34684310c46 0x30ec3df802501ba))) (q (q (w 0x2e62373cc7f1106 0x267e3048935133e 0x1b9a4dfc0430aa9 0x1e6a346c68d133e) (w 0x1ac440f46e782ee 0x267e346800d1102 0x982293c52708a9 0x3442294261858e)) (q (w 0x13140c284311a8e 0x20a44cf87bd1152 0x314261dc00d0d1a 0x30ec21888a9098a) (w 0x30ee0068025133e 0x1ea262dcda70b01 0x31fe3468c3b183a 0x20ac2628a3d0049)))) (q (q (q (w 0x1ac43468c7f133e 0x34440468d9876 0xc7e18f8a04933f 0x281616889671155) (w 0x175c13f89d91789 0x35140ce821b109a 0x97c30d851f03be 0x18a45cf8c1b063a)) (q (w 0xa0c040800d0896 0x143218ec0250d1a 0xc74502461b9b46 0x22a441487bd133e) (w 0x306218ec025001a 0x37444cf49d98af2 0x22a40128829063a 0x1a34291431d801a))) (q (q (w 0x175a18ec31d140b 0x18246a74a3d884e 0x306e097814c973f 0x1f0461dc5ef1205) (w 0x298c6a788eb186e 0x1a34012800d0c7a 0x298c3d448eb863a 0x23ae346831d11d6)) (q (w 0x115c50584c118f9 0x946e880dd0862 0x1a3418e8d4f1876 0x2e7c0128dd110f2) (w 0x207a22bc68d063a 0x23ac06e84571a52 0x18da22bc0250862 0x298c3df48eb8c12)))))) (q (q (q (q (q (w 0x298e22b831d0d1a 0x31f60b984e91919 0x213c4418c3b115a 0x1a346a7882b14c6) (w 0x772531c31d08ae 0xa8c1d18c9d1252 0x22640e08c7f906a 0x353c2f585ef14c6)) (q (w 0x115c34686230c7a 0x2e7c4474a63863a 0xc74346845714c6 0x20d41d181dc863b) (w 0x281418e44578382 0xdfc1be8d80863b 0x39c4ac884c8d1b 0x1e6e0bb8d470f36))) (q (q (w 0xac22a4959801a 0x2722502c28f1bb6 0x114c0018a638986 0x1ef2646ca0508aa) (w 0x2da4acc00d12b2 0xb3c0cc4c958132 0x298a64cc28d051e 0x3740894a638002)) (q (w 0x304a690c17319e3 0x10c422a845306c2 0x13a435088aa9827 0x349e006831d133e) (w 0x1a2a695c0dd1825 0x29b416487070b42 0x168606e8ded051a 0x1682451c37b1145)))) (q (q (q (w 0x10c422a83610d82 0x34ac08381051156 0x5cc18e86a10226 0x2564693899f01ba) (w 0x1686012800d1096 0x34ae15582ff1471 0x31f444b862d0382 0x1a8445585a104de)) (q (w 0x349c4cf884b063a 0x20a22d0c00d12b2 0xc742d0852f8a5e 0x4146ee45a1801a) (w 0xf6c4258119020e 0x3740b9845508a6 0x354645c8d398862 0x349c4cf85a10a5e))) (q (q (w 0x3418e802512b2 0x61417983088a5f 0x169c6bf89088613 0x33422d0c64d0d26) (w 0x334617389d71caa 0x2922693c05f0aed 0x192c0fe4d5b80be 0x3964155860104fa)) (q (w 0x16346794d638c5a 0x225c0e08d630976 0xc742188c7d08a6 0x9406e852f1096) (w 0x31f64ac800d133e 0x1f2e26e858b0f95 0x31f44558b3b1212 0xc76006852f063a))))) (q (q (q (q (w 0xc744cf8d391a41 0x960128959001a 0x378218ec5ed0971 0x2b3a297c2af040e) (w 0x237419f495982f6 0x2f724cfc2690b1a 0x275c5e14c7d80fe 0x17dc0674cf3979e)) (q (w 0x34e64eb86729a43 0x2bfa3efc9d70fbd 0x253c1464d8189ba 0x324626e8c90929f) (w 0x2b626c4c17b125d 0x362e32686950822 0xa426ccc2ed0fc1 0x16a44bd4da3858e))) (q (q (w 0x36e62c6830c9b4f 0x358a6dfca3503f9 0x14ac22a4dc1838e 0x356603f8d589b87) (w 0x1e926eac3090fe1 0x16a42ea4de3893e 0x37c625788309bcf 0x1fda6d9c0771b65)) (q (w 0x1abc6b287bd0612 0xb046dc85ce9be7 0x150a55bcab70b4e 0x1e926dcc3710356) (w 0x342439d4dff92b2 0x186e21884530c36 0x16fc2f385eb0ab5 0x18fc0b683430ce6)))) (q (q (q (w 0x35cc342851305fe 0x19d46d483fb07e6 0x186c25d84c3097a 0x273c45c837b0096) (w 0x2e722dfc43109d2 0x193c5ef83691986 0x325a5cec53f0a7a 0x16fc3f64c978c1e)) (q (w 0x37fc18482f30012 0x24ae49581dc9987 0x2a643e385f91739 0x37525cec5850c1e) (w 0x1fea661cdff1986 0x16cc6174ab7956e 0x16ce2d9855c985f 0x34266ea8309156d))) (q (q (w 0x1fb2661cdff1986 0x25840b684bb1aee 0x330c5ce87e1042a 0x1e9a10accc31b32) (w 0x38ec4a549618612 0x265c3d98d770976 0xc24134892f02da 0x252e10a8cc312c2)) (q (w 0x285c3d380811255 0x252c17882e105da 0x1eda10accc3042a 0x13ca10ac2151baa) (w 0x196c66182151a12 0xc243f942158d5e 0x85635782150f72 0x1fba170cb9d0f69))))))) (q (q (q (q (q (q (w 0xb8418482ed973a 0x37cc00685630d5e 0x280210ac2f3042a 0x1fda170c12d0ca2) (w 0x30ba184cd6512b2 0x13ce55e82f1061a 0x2372184c6af0611 0x9a419f892b970a)) (q (w 0x6341398dda9297 0x12f46fa868492b3 0x114c2ee89cf06be 0x6344898a051bb6) (w 0xd3447a435f8862 0x258646e805291eb 0x265e06e880d0f75 0x16fe2df899f0fe1))) (q (q (w 0x16fc2b1899f05d9 0x12ec33a8b63001a 0x16fe218845316ca 0x265c2df85230fc1) (w 0x265e2188b048b7f 0x16fe2df8d890fd9 0xdec25d862d1785 0x1fc43dd89cf08a6)) (q (w 0x10c43f982ed0ac6 0xbdc46e4a01801a 0x24bc0b6850f0976 0x184c5008269067e) (w 0x16fc4a585bf0fda 0x16fe2b187f085ef 0x346c482ed156e 0x36242a342ed85ee)))) (q (q (q (w 0x231c3fd42f785da 0xbdc17684e10cb6 0x8566c482150612 0x1332176c1b90afd) (w 0x10c4489835b160a 0x856179821485ef 0x1a142a5835f1cd9 0x4141bd8a050bba)) (q (w 0x22e423a8b65020e 0x3740c6800d0862 0x85635782148613 0xd7e0ee825f1855) (w 0x342b188230382 0x1084648457f8102 0x161449b8e550bae 0x1f8c2bf88210f8e))) (q (q (w 0x8546b288290f52 0x28cc1378d2a8f8f 0x3427489130a56 0xe1c6d3452b81ba) (w 0x18b4295881e918f 0x158c411892f9286 0x3594414800d0ffa 0x20824a5c7c7042a)) (q (w 0x1f1c06e894b05ee 0x33da3e3c2150ffa 0x77472a82bd0576 0x1f8c3d480811286) (w 0x342b188230f8e 0x252e10a8d651052 0x252a500c9a31ac5 0x1ff42b18823125e))))) (q (q (q (q (w 0x8546b28829001a 0x252e0dc81dc925f 0x1f1c502c9d704a6 0x8543f187a90102) (w 0x1f1c06e82f68f8f 0x8543fe892f1042 0x169c6bf8e5a85ef 0xbdc416864d0d26)) (q (w 0x334464847c7842a 0x208470985851532 0x196c3e388230ac6 0xbdc416864d0fc6) (w 0x8546b28829001a 0x1f1e2c68e6e85ef 0x18940fe8a170b65 0x24be1b489d48b67))) (q (q (w 0x17540de81cd1685 0x2bf421085a9118e 0x379a0decbd712de 0x162c2eb41cd8842) (w 0x39540e68afd084e 0x19ca4eac64f0ca2 0x275430981bd132e 0xbdc3f185631046)) (q (w 0x8546b28829001a 0x395a0dec2f705f2 0x173c2eb8b41074e 0x2a644e182e504a6) (w 0x68c707853f0bf2 0x6f441085850fc6 0x6f617b8613042a 0x7f450b85b50ab9)))) (q (q (q (w 0x17c4327865115fa 0x1f8c2bf87a885ef 0x18b429543a79052 0x342b188231286) (w 0x196c5b58e19074e 0x1ff40de8d651052 0x10c422843a7842a 0x17441cc8d8c8a57)) (q (w 0x275c17385ab04a6 0xbdc29584bb0cee 0x65c29e835b06d2 0x20842c2860f0a3a) (w 0x1142173c2150fc6 0x152c6d284bb1c9a 0x20a40068431139e 0x38642748d65042a))) (q (q (w 0x183c32d81bd16d6 0x208c3f188210b0a 0x281410a83a705ce 0x20a418487a90102) (w 0x13a41d387fd1aca 0x196c0de8b6b1c32 0x17420dec2150fc6 0x38543f142e784a6)) (q (w 0x3441085631046 0x8540de8d651052 0x68c17c8a1485ef 0x1f8c0de861305ee) (w 0x16a457f41bd842a 0x16340fe42158b4e 0x19445d4867505ef 0x29ea184c6730bf2)))))) (q (q (q (q (q (w 0x18b46b3439984b2 0x17a409984b8874f 0x16a463741338bda 0x7b60f681fc8aff) (w 0x16d632683251916 0xaac11e82330ba9 0x2d224a1c1fd1cb2 0x16bc61249978842)) (q (w 0x1a5a4eac9d705f6 0x309470585ad1be2 0x245c339858d0b16 0x245e31486a10c9a) (w 0x175a502c9091675 0x33fc29f83a50422 0x33fc10b853e874b 0x183c2f885f31532))) (q (q (w 0x1af250bc6ab0b0a 0x275454c43a5874a 0x193c26a86768d7b 0x140c3ef8d3e94f7) (w 0x188c59d8c8b09f6 0x250a3efc6070d56 0x193c3288d3f0842 0x250e2c5858d0bfa)) (q (w 0x27bc06e8173146d 0x37043f84a37837a 0x250c33989d7146e 0x12ec3f287f30b1a) (w 0x1fc24a1c1bd13de 0x17e44eb8ba9146e 0x12ec4a1866f0cea 0x1f7c3fd8a5513de)))) (q (q (q (w 0x11bc31186351bc6 0x181c3f287f3037a 0x1f7e3f787e10d56 0x12ec31a8c511bc5) (w 0x1fb43ef8a1b142e 0x1fdc3f086070d56 0xc0454447df8862 0x7f24a1c6890d0a)) (q (w 0x285e2fc86511752 0x144a28dce590a35 0x19444ef4a1b8836 0x28de7348b3a93bf) (w 0x19dc2c98e5903d9 0x114c531845483db 0x13ec69f4a63991a 0x2c16138893a956f))) (q (q (w 0x275c33989df0ce9 0x10a404583ee93bf 0x2d062c8836909ba 0x2b5a5a1c32d0a1d) (w 0x8cc0e84b6386b6 0x2e1607a8cea83a3 0x2dc2423c277108d 0x185c6dc4b718c56)) (q (w 0x2ea63168ba89787 0x2bba569c34f15a5 0x8145994aef8a02 0x2f461a58bd09667) (w 0x2f825ebc6291b35 0x18bc48d4be18c56 0x30be0048d929237 0x3772498c34d1261))))) (q (q (q (q (w 0x1a842e94c51869a 0x275635089d48ba7 0x27224efc60f13bd 0xd346d449c98696) (w 0x1a361a6868c98df 0x37e24cfc6af133d 0x1a8c01c4c8b8bfa 0xe9630483a48d47)) (q (w 0x26aa0f6c60f03d9 0xea40dd49ab96ca 0x6bc13c81fd08ce 0x14ec508800f0436) (w 0x17f433b860308d6 0xa5430984db0532 0x314213cc2f90202 0x5e4032453b808a))) (q (q (w 0x876073821c80cb 0x1f7a0f6c9d703d9 0x194417b4a1197e6 0x275c5f9c6730cea) (w 0x130c6bc8a2e98a3 0x44c083843113de 0x7f2517c4e902e6 0x7b42fc8651032e)) (q (w 0x330e1c483b0991b 0x162c67d83e70cdd 0xc9450289c7084e 0x18a432686a10b42) (w 0x15922d0cd6508de 0xd842bb8769145e 0x13a408984551aa2 0x212c21885a11156)))) (q (q (q (w 0x5cc6b2889d004a 0x35544554025837a 0x22aa2b2c7ab106a 0x159444b8a2f1206) (w 0x6f444e884b0862 0x183c44685ef0bd6 0x22042508d65004a 0x35943de846f0896)) (q (w 0x966b288110fbe 0x159615582ff0d15 0x16864bd86010b32 0x1da62f885fd0555) (w 0x943ef8d650f35 0x1f7e5f88c50804b 0x271e25d85f90ced 0x12ec1ad8e210ced))) (q (q (w 0x28be1dd8024940b 0x35b40ee85c718a1 0x21340cd81bf0376 0x22d44a28a1516ea) (w 0x184c28784bb05f2 0x35943fb802509d2 0x220451787bd02e6 0x6ee6b288ab037a)) (q (w 0x171e72c8aa3065d 0x184c48b82dd1849 0x940dd8bab0d42 0x28443fb40259aca) (w 0x45c02d83b08377 0x140c19385b685bb 0x16de2168d58864f 0x6ea45accd30049))))))))) (q (q (q (q (q (q (q (q (w 0x204406e87bd0f36 0x252a012cd65004a 0x259417289c31caa 0x22d401241bb8c26) (w 0xb964e189fa804b 0x114a2dfc5bf0fdd 0x1e6e2188913140a 0x13a44e781731145)) (q (w 0x1eea451c7ed0f4a 0x287245ac4e916ca 0x1a143458759065a 0x12c1f983fb0a26) (w 0x10c42748477139e 0x130c25e8c6e922f 0x10c423b804b0c36 0x13a44e78917128b))) (q (q (w 0xfec4d5494b8862 0x10c427489cf1b4a 0x27ee33b863f037a 0x17c4327857f15fd) (w 0x183c6dd8676940b 0x1a8435e4a118b0a 0x1d6453146bd8c9a 0x152c11f86850bba)) (q (w 0x273c48b88b90096 0x245e006843109d2 0x28562748b651295 0x183c25d866d13c1) (w 0x2f408780e08cdb 0x114c30d850f0052 0x17ac68784bb08a2 0x12c2b08cfd0472)))) (q (q (q (w 0x11dc23a834d06f6 0x169c16085490862 0x1934350869309c2 0x1fb4012800d0b7e) (w 0x7241a988a281c3 0x279c25082a701a2 0x18b44f1827712fe 0xd344a587e10776)) (q (w 0x1fb427489cf16ca 0x18c4218844b08de 0x6f400685bf0a92 0x38607087fb004a) (w 0x2dbc4e18a171421 0x1614307853d06b6 0x186e28e8ba90c5a 0x2f402583d517a1))) (q (q (w 0x138423b84750a1a 0x1144014835b127a 0x1fec67184bb08a6 0x38429084310fda) (w 0x85c4fd87ec817b 0x12ec622854903fe 0x147429e835b08a2 0x10c407085850c1e)) (q (w 0x186c0704693817a 0x14743498cff0862 0x186e07085850c1e 0xfec2a589451015) (w 0xa921fdc34d001a 0x2842349c5f30c02 0x14fc67f835b042e 0x183c64586930a7a))))) (q (q (q (q (w 0xfec34582ff0b0a 0x13a45b289cf01c2 0x10c405e861b0fda 0xa4c3cd43fb804a) (w 0x14f42f989dd01a2 0x3842c2860f1c1e 0xbe4508461b87f6 0x322c30d879b86b6)) (q (w 0x2f43f684e901c2 0x285205ec3fb0862 0x3441f540e1831a 0xf0c1ad812b08aa) (w 0x137404783ef06d6 0x29ea1f5c58d084e 0x85426a812f063a 0x358c2c683eb140a))) (q (q (w 0xe3c23a84e113ae 0x20d45d4855d06f6 0x70431684310f56 0x7046b14215817a) (w 0x29ec6c08676863b 0x2f418e858d05f6 0x2f40e088c71b5a 0xb043e38e0a863b)) (q (w 0x17ac18e43eb8d42 0x226a10ac2150bf2 0x16d218ec8910ac6 0x114c25d8dc513aa) (w 0x11d402586290eb2 0x1a8459d84e108ee 0x158c40543fb8862 0xfec18e45b59012)))) (q (q (q (w 0x9400682150b6a 0xfee48f887a842b 0x33e423a85771189 0xd6c1ed8361195e) (w 0x112c06e891308a6 0x186e0c686310862 0x186c3d9808106bd 0x7042a480e110fa)) (q (w 0xdec2d0855e81c3 0xd7e274862d139e 0x16860e08431100e 0x1684070835f10f1) (w 0x2f432d84310382 0x38601281bd042a 0x158c449894b10f5 0x3407085b5031a))) (q (q (w 0x168601281bd042a 0x221c444891710f1 0x3842da85a1031a 0x940de8215001a) (w 0x12ec5498c8c81c3 0x65c29e835b08a2 0x2f42c2860f0862 0x275c1ad8a10842b)) (q (w 0x1a4c72c83211c56 0x2f421882150bf2 0x152c23a40e181c2 0x104425a8e30842b) (w 0x1a8445d85d3184a 0x12d45c045a19756 0x22ec2e98c250822 0x1a845d585a10ac6)))))) (q (q (q (q (q (w 0x385428f831d18ae 0xb922d0c61304ee 0x158c3db42e58c26 0x168400645d38f6a) (w 0x168607080bd004a 0x186e0708e150179 0x1d66172808119e9 0x144c29d83f31825)) (q (w 0x130c08c89cf16ca 0x244c089850f020a 0x13a447a843102e6 0x14ec1dd85d28a77) (w 0x9400683fb037a 0x186c2d080e119a6 0x383c2fc879a804b 0x10c401281a3192e))) (q (q (w 0xd62012c0e1017a 0x2f600a80170026 0x386300827d0b65 0xc5c3428b791375) (w 0x136c7168c50837b 0x9cc147453b8f2a 0x16ce08281128b43 0x37b414881951001)) (q (w 0x11d23cdc3030c37 0x1ce439e8d19094e 0x228e08384768f8f 0x22ee39e87c7094e) (w 0x19ba462ca6d0665 0x135c69f466f8c9e 0x19c70048f589a2 0x1f02033c1c9071e)))) (q (q (q (w 0x245e27084e91606 0x219a48fc03708c9 0x18b418449459b5a 0x252e2748c8a8613) (w 0x184432688391199 0x275c2c686769073 0x136c3f448cd8a36 0x17f4466497f804a)) (q (w 0x23324ddc51b03e6 0x240c3fd88cd9296 0x943f486111376 0x29424a5c51b03e6) (w 0x26ee199828d05fe 0x144a4a5c97f1295 0x1abc3f1497f83ce 0x23740e38dbc9387))) (q (q (w 0xb1c1788abd051a 0x1a8444249e38c5a 0x252e4a587ec93cf 0x2da4fdc09902d1) (w 0x281604c8169080e 0x2eba508c0451261 0x8d40fe41f183e2 0x19c410d81d6942b)) (q (w 0xa842fe833b11ba 0xcee56781c118ea 0xa345bc83031c91 0x178c2ed8437062e) (w 0x13a41af8b6707ae 0x9bc4a7850e8ce3 0x193459d899309c2 0x206c0b9867110ce))))) (q (q (q (q (w 0x20bc42f880310b2 0x136c184494f804a 0x300a184c1c1129e 0x285e19c8119048e) (w 0x285c0b9816f0a75 0x14ee0e08291031e 0x13a428984191401 0x14ec403881502e6)) (q (w 0xd7a29dc3eb0382 0x1ff440f882d136e 0xfac18482c70a76 0x19c2184c1c1129e) (w 0x217c42c894502e6 0x20d229dc025105e 0x6742fc877b071e 0x97c2c681d90cee))) (q (q (w 0x253e0e08d6312ee 0x2d941af834f0ce1 0x136c4a7467189d2 0x19c408c805b0a76) (w 0x15724a7c1c102e6 0x17e431f87691432 0x18b46b1858d0cee 0x70429d84db1403)) (q (w 0x14ee350894f13ce 0x1e544eb826b1621 0x63c50b817302de 0x70429d82c70522) (w 0x176c21b81bc8a77 0x5cc27483d706be 0x20343ff8807102a 0x7042a486a10a76)))) (q (q (q (w 0x14ee0d28a0c837b 0x6f4184494f8a3a 0x232415541bd9296 0xc5c34282ff0b32) (w 0x18b4274835f0bb6 0x207c0e08b6906bf 0x6f64a58309037a 0x5cc338899310cd)) (q (w 0x184449c88591036 0x70401281bd0bde 0xd5441a41bd9296 0x38bc30d430986b2) (w 0x10dc32384ac8ce3 0x17bc19d48c989da 0xcee3578c7513c6 0x2052279c4f30d45))) (q (q (w 0x70419d880706be 0x6f64a581bd09e6 0x28d219dc0210a65 0x1ba409444f385fe) (w 0x1a8e0e0835e8253 0x1f0249cc2710519 0x252c3d986a307d6 0x3b43d641bd837a)) (q (w 0x252e0768a4a87d7 0xce24f1c0ed1099 0x283616782910402 0x34e250bc07f1929) (w 0x347250cc61109b6 0x2ea450ec5ff191e 0x18b43088cf318a2 0x17f467b4a2f89b6))))))) (q (q (q (q (q (q (w 0x146a525c63f171a 0x5c1a94a5185f6 0xdce1bb8373002a 0x19ca1bbc1c718a1) (w 0xcca525ca4b14a2 0xddc5254a5182e6 0xd3c23a437789d2 0x17fc41a434d869a)) (q (w 0xbec6b14a4b871e 0x136c30881c11402 0x28063f6802510b2 0x15744eb85bb0ced) (w 0x192e2fd85ff0c96 0xd7c0e384db1199 0x280435187e90c22 0x10bc23b435f804a))) (q (q (w 0x280635187e0919b 0x136c327843f1451 0x2a4e4ce801694c7 0x11dc23c84e71421) (w 0x275c2dd8a7a9423 0x231c5e7897b15fe 0x258c235839b06ce 0x18440e08a2f0c96)) (q (w 0x1fec26d8dad0c5a 0xd7c6d681bd01a2 0x6f61af8025128a 0x192e26884d71691) (w 0x38a4a2c43708ed 0x2435a86d78dae 0x2a8e0bc8c68945f 0x28bc713843908ed)))) (q (q (q (w 0x3a407c8782945f 0x2ce04a80b281f3 0x2b3e1f084090029 0x2e8a581c44108d5) (w 0x16344b04b118e12 0x258633986750ca2 0xcfc2eb858d11b9 0x72e0e582a0867f)) (q (w 0x1844268843f08c5 0x396c5f88a1889a3 0x2866627864d17b2 0x25825b4c081134d) (w 0xbcc30884db02f6 0x58425b816892c3 0x355a25bc097140a 0x273a178c2f1061a))) (q (q (w 0x193c1b94a058bc6 0x309a1b9cc27099a 0x3443e644cd8c9e 0x28da3e6c61108d6) (w 0x2af45f94a3797b2 0x9a4210833e96df 0x2e3624d8910867f 0xd5a5d1c1b91579)) (q (w 0x27420b4bab802a 0x2fc62818ab6975f 0x35c25f9c64d1aa5 0x304e2f18c038b2a) (w 0x119c08e84411869 0x31164b087e2984b 0x309624d8d9f1849 0xc9459d8c83156d))))) (q (q (q (q (w 0x1f6255bc7fb17b2 0xce430d8b33050e 0x19d42bc87d8850f 0x12c14382c7050a) (w 0x191c4e784770bca 0x14645a98d4d086e 0x2d9466f80250cb6 0xf5c287851316ce)) (q (w 0xddc2df87f109d2 0xa163088c510446 0x1e94143c0f51849 0x1844142816d02e6) (w 0x2edc3f0428589b6 0xa166228ab7050a 0x1fba143c177050d 0xdbc0814285850a))) (q (q (w 0xa1614287ec8207 0x309c2fd836d0f99 0x1514149846a86ef 0x16143f0836d0c22) (w 0xddc49b8c270bf6 0x7f2142c28509b6 0x15e429e429384b2 0x151624d8c7886ef)) (q (w 0xa1a3e6c9c30509 0x2d7a143c4db0c22 0x1d3c36089379ab6 0x262c18181731c5e) (w 0x1d3e21b8477020a 0x6bc3ec801b1261 0x2c940ff8207041a 0x1d3c3f08af10202)))) (q (q (q (w 0x2d9c3f987e5058e 0xc0c0b9851303ce 0x4144e7804b1316 0x1e943f7843708ee) (w 0x1fc459a8b58835f 0x9430d835f0222 0x1e940b987f30fca 0x2cd401089308223)) (q (w 0x2c940c785370fb2 0x4443f082f90202 0x18440d783391666 0x12c4c5830316ce) (w 0x10dc23b8105139e 0xf5c28981e71a9a 0x1f346b087f302e6 0x196c01287e50ff6))) (q (q (w 0x11bc14286a114aa 0x44614387a50fde 0x4442b187c71781 0x273c23b83030096) (w 0x353421b898b047e 0x35841eb851303ce 0x295414387a502e6 0x11bc32d86a10ff6)) (q (w 0x1fcc3f28285004a 0x1d5a088c7cd0fde 0x6be0bc8b01154a 0x22920f3cd4b099d) (w 0x22ec5e0435f96ca 0x14de274897e899f 0x1f1e34282310b45 0x11d423b804b18dd)))))) (q (q (q (q (q (w 0x270e07a84649263 0x34fa084c2730211 0x270a214c4290846 0x4441b6849b09b6) (w 0xdec23982dc956f 0x14740e882aa85bb 0x17441d885f30c02 0x16641bd836d0a7a)) (q (w 0x262c11f847505fe 0x1fec29b8d4d086e 0x196c3f986a10b0a 0x4441428611004a) (w 0x143c1eb8419069a 0x1a8452a41118a26 0x446088828508de 0x36720e8c259096d))) (q (q (w 0x2adc3d2428586da 0x4463e6811102e6 0x1d1c7178c0d16bd 0x1b7c37186c30dfe) (w 0x6ee07d81ba8dbf 0x329a371c49b18d9 0x126c1db47cd8d5e 0x126c4e24ab786da)) (q (w 0x36d41b949c586da 0x1f342e784190812 0xdce2c286af04d2 0xce2204c16d0dc5) (w 0x12ec1638515190a 0x193467186a11532 0x135c57e4af18b0a 0x2cce2ff892e89af)))) (q (q (q (w 0x26ea59dc4db19c5 0x26ee314812101a2 0x1b8e08881770dc5 0x19ec32d8b6b1431) (w 0x36406986c49433 0x2f062118c94976f 0x25823efc6a10fbd 0x303632d882d16d6)) (q (w 0xbb2613cdc91a01 0x1abc1348b6f1346 0x12ec176c61106e6 0xdce289850f0832) (w 0x4443d489170506 0x254c3c049178dc6 0x380c495884701de 0x1b8c08887a90f4e))) (q (q (w 0x245c0b689fc9257 0x245e37187a91256 0x1844495c9d511e5 0x31161b683b09347) (w 0x31b628784bb1345 0x12c36f81090bc9 0x11dc23a83030a9a 0x10dc254898b047e)) (q (w 0x143c28980091a9a 0x1f045b3897f07ae 0xa0c0de87b718da 0x1b8c3dc80250cb6) (w 0x9e43d34109922e 0x1542084c6e30212 0x1f0236fc5df08e2 0x1b8c08484e91c8e))))) (q (q (q (q (w 0xa2c0138a2e8213 0x136c4d14a2f851a 0x28be1968a2e98db 0x232c23d89a506fe) (w 0xed42308aa298df 0x1fc2db842d0762 0x28ba230c4db06f6 0x178c2ef83170092)) (q (w 0x118423a431798de 0x1edc63687c1062e 0x44401281bd0f4e 0x4240ba878502da) (w 0x1f02084c6e3122e 0x9e408484e91346 0x1b22084c6e309b6 0x44c08b843901b2))) (q (q (w 0x11ec1bf834d08ee 0x10dc06c8b60862f 0x143c1a684770226 0x1d1c49b446187ae) (w 0xc1439087230d72 0x41c08285e504e2 0x11dc23a82310a9a 0x10dc254898b047e)) (q (w 0xf5c606897f1a9a 0xd341af85130a1e 0x42450c865b004a 0x1ff41b981108a9b) (w 0xbb441143738a9a 0x12ec28984190222 0xdcc37181bd0a1e 0xdce0098baa85db)))) (q (q (q (w 0x7f415e84fb0c0a 0x2b6434a8d8b0b5e 0x147c5288a5705fe 0x23cc6718839058e) (w 0x6f430886a117b2 0x18a432681090dc6 0x106c02284608a3f 0x144c18b811708f6)) (q (w 0x10dc5a98d4c862f 0x12ec28f44618bbe 0x1b6a28fc2ed0a1e 0x11ec00e80450872) (w 0xd3408b811308ee 0x1b6e0db878e8a9b 0xcee52481950675 0x1cc43b88b570b05))) (q (q (w 0x160e28c833b0d8a 0x29b4391ca490d81 0x2e943cb8d01014a 0x1d3c4bb8339048e) (w 0x144c1a688911316 0x17cc673473186be 0x31142a0853d039e 0x1844398858506da)) (q (w 0xdec08385830832 0x44418b81051a9a 0x144c1eb835f069a 0x941be81090a1e) (w 0x196c23084750cb6 0x144c1eb834d004a 0x2d7a0e7c35f0a1e 0x2cfc3a68dc91a02)))))))) (q (q (q (q (q (q (w 0x323218bc5e50e02 0x196c40488d905ce 0x10dc28c831685cf 0x8fc181859905ce) (w 0x10646a684a91316 0x14dc28784bb0a26 0x942a6810516ce 0x20541a683d70cb6)) (q (w 0x44428f835f039e 0x168a0e7c10905da 0x35344c5823f0606 0x226c29b88bb0eee) (w 0xf5c0e788930a3e 0xbb41a685130a1e 0x6f408480250cb6 0x1f9c28541cf8dc6))) (q (q (w 0x4642398577003e 0x1fd2173c6fd0226 0xb9e17380d901a6 0x1552176ce47039d) (w 0x177c23886df19ca 0x1c4c1df877305ce 0x16c404f8244862f 0x32340dc82530642)) (q (w 0x298c57f8b591122 0x145425d83db07be 0x73c27484e10222 0xdb45ee424587a6) (w 0x1fc0bc889108c3 0xf543d08b5904d6 0x91420c841d07b2 0xbb44528853062e)))) (q (q (q (w 0x1b8c0de811108de 0x73c27184e709d2 0x385c40a42458212 0x73c27484e1048a) (w 0x91470b889a848b 0x6f40e784e109d2 0x254a0e7c2790dc6 0xbcc4c342459cb2)) (q (w 0x5b42db42ed82da 0x1942e28bbc862f 0x3b43b38071155e 0xc5c6348c5101fe) (w 0xbb43c684db04d6 0x5cc0b681110c22 0x1c608481cf02e2 0x79c2ea8599047d))) (q (q (w 0x144c28783d70832 0x426274897f06be 0x73e1f283e10a79 0x10dc11f854b139d) (w 0xc5e07d875885db 0x12a641185631041 0xe5c00a8b331719 0x271426883b3080a)) (q (w 0xdb4308849b0102 0xcfc2dc85ce8a3f 0x313c0dc8abd133e 0x2044d382690d5e) (w 0x147c08880710952 0x42219fc11108de 0xc740b684e9069a 0x9a43578c4f13fa))))) (q (q (q (q (w 0x444012865b0952 0x2e8c5ce410980e2 0xd3635788dd0546 0x147e21b8215047d) (w 0x79e28783d703cd 0x7b22a6c4e912fe 0x5c43c684db0b6e 0x13a428f854d02da)) (q (w 0x208c3d48b3b105a 0x18041a68817104a 0x38ac29e85f30bf2 0xcfc084858506da) (w 0x44430880250cb6 0x134426b410980e2 0x20f43b38b7f1b3e 0xc5c4638b69193a))) (q (q (w 0x704731849b0102 0x7b470a81bc83db 0x1b820f6c1110212 0x4240f68317929e) (w 0x2fcc4dd41098222 0x97c0d941ed8d42 0x3a41a98d4518ca 0x10646cf8121076e)) (q (w 0x13a428785130976 0x4242da81ed063a 0x1c420480810936 0x44404081bb0222) (w 0x147c18184ce81d3 0xf5c2a6898b047e 0x2d9466f8d610a26 0x31b418e84e90a6e)))) (q (q (q (w 0x174c0b980250cb6 0x1c6084807101d2 0x347433b80d11b45 0x1a4a074c5f90c22) (w 0xdb4715853d1cb2 0x1c4084c5850c22 0x67461540718222 0x20f40408309193a)) (q (w 0x1c40e081bd1cc6 0x1c418b82790222 0x63c07440718222 0x6ee03887ec8223) (w 0x21820f6c49b1385 0x10fc51543178bc2 0x38644b0881e867f 0x9cc35c434d80e2))) (q (q (w 0x1a040db85e50dee 0xa1c3d9440990c2 0x28dc44244cf80e2 0x1e52268c07113ce) (w 0x29b4717842d1a02 0x4141bd86c10762 0x20dc23b84750f46 0x102223bc30310fa)) (q (w 0x1a0c54188e106fe 0x135e28c883708ee 0x135c21780ff08d5 0x135e00d807906de) (w 0x1a141bf85dd1805 0xc0c1808a8311c2 0x11d43d18c128a3f 0x16ca2a6c54f08f6)))))) (q (q (q (q (q (w 0x5bc19d86c101a6 0x1e0c0df8e010f2a 0x11da19dc83712ee 0x3642f1853306b6) (w 0x29b433885950326 0xdfc1bd88370676 0xc0c28f854d0aaa 0xcee28c887d0602)) (q (w 0x1b41d48b030f05 0x35c406c8dec8753 0x238436f837f0812 0xc0428c86831506) (w 0x5bc08c44098606 0x1fc1d4879501a2 0x135c204833b00b6 0xb921d4c87d106e))) (q (q (w 0x254c3c1898101de 0x5bc65442e5908e 0x1fc3c187950882 0xea419d805b00da) (w 0x20dc43e840909ae 0xbfc172880709b6 0x357219dc0710c22 0x16742ca87a3020a)) (q (w 0x1a2c5b38a39134a 0x108421380128753 0x11e43d1898c8813 0x10fc20483b106f6) (w 0xdbc00d8519085e 0x1e41b780ff08d6 0x28e453983a888ef 0xb9c1e983be8753)))) (q (q (q (w 0x1e5404e816f002a 0xdec2388e0100b2 0x2eba173c87d106e 0xf4c6be83890842) (w 0x340c2cc86f70e26 0x13b453182e711c2 0x6fc1d484e109de 0x25dc3c1803f00da)) (q (w 0x21f441b861108ee 0xb9e19d80710a32 0x184417283211949 0x201c26d82e685cb) (w 0x1c443c84d105ca 0xfec1a684cf0376 0xdfc23d42e580e2 0x10e462e42e7820e))) (q (q (w 0x916122877a8677 0xb921a6c6930a79 0x21ea084c1bb0212 0x59a038c10900e2) (w 0x6f2084c40b081e 0x1c613c8071050e 0x20a20ddc1c90555 0x2ac213cc6ab0d5e)) (q (w 0x2e244374287858e 0xb963f988a51126 0x12ec26283d110bd 0x21fa1d4c8a113ca) (w 0xc4c57c443980ee 0x2bc2189c8a5104a 0xea4307831302e6 0x23fa189c8a50c5e))))) (q (q (w 0x22242b187f3024a 0x2294172887d0626 0x1314333412590de 0x2094353863c8627) (w 0x124c47c88a11ba2 0xea64528a7710be 0x21f41d489191019 0x22944378125113a)) (q (w 0xe04546873a824b 0xea62a88553009a 0x1d12092c1250f71 0x15ac241891b06f6) (w 0x49424a85010ada 0x49643788a505ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,32040223829836485148057604),(4,548888),(6,66527433515093),(9,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(18,16979255381),(24,118760477499525),(25,990895282853200005),(26,98967322140813),(28,1153061705292939433),(35,151043193563002863555249766407),(36,468430992672219143),(41,9445602264933595562144),(50,95119098388615),(51,15503335559),(55,6198795139783477764230),(56,139102516093015),(57,8043699247229109936261),(80,8191282198221545406598),(83,1148553159809441964),(89,7674566190327542120583),(94,124809201172684),(95,155035032051733),(98,436884899660726280),(112,1148544910586380457),(116,626468994877572400713564594212),(124,959350843269759072),(129,990909030104211589),(132,932354537024651418),(136,626468994877572400713565511733),(146,8456593494),(148,216060075130907),(152,120408469831827),(153,1103503969262198971),(171,1004423675800354956),(193,7969889740290744451206),(195,1121517267924459668),(196,136904097587413),(197,127008962699433),(198,5704802357),(203,1139536614974136489),(204,1315106069726666756),(215,936845490791792785),(219,161631296610310),(221,1108012514678292615),(222,1139537711398584407),(229,1035932379578171526),(230,140752992198832),(231,1099004218328096973),(232,76774685607772647488364680),(241,127008023134361),(243,2515281263461055152098503842873376),(246,120960574849177),(247,563017030409134125),(248,4649056922773817245740),(252,75264118741675602070536359),(253,16711999657),(254,12483674284),(263,7969876220142590550098),(266,4095650118955552137298),(270,999920074293977235),(279,1216014784571498502),(285,14899601568),(287,69826371084375),(289,131406539120800),(290,9371720701498891468926),(298,106115355779217),(302,1135006621899997308),(304,869291495843684413),(314,490925348289396781),(316,141304223694912),(322,1031445275242340500),(323,9335151509363248554045),(324,37782916828106975730901013),(329,102266461061265),(330,103366241058964),(331,135802303979684),(335,1747442840008957956),(336,1556646),(340,12148121733),(346,14563614787),(348,16510263462),(351,4686035998007800537120),(352,140204712976574),(354,17181909207),(366,62871374171527409349951513),(367,17181450385),(368,139100973138107),(369,12685058222),(371,463922444504342535),(372,140200685936800),(374,4685945929314459148375),(376,1148557009710751933),(379,139104127238318),(388,1040424432454123652),(390,140200686117036),(391,1107991623152033961),(393,563017030140862524),(395,468430990323638319),(398,9371981942711529709673),(399,140202632241312),(401,106114617540777),(403,1148555360443424943),(407,122057469034656),(410,572024227247915055),(413,51682885181459),(415,140202498285781),(416,1031432078955454612),(420,80273342496835),(422,1099008066820014270),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(431,17046528094),(433,1459212463857246212),(434,1459221259950268420),(441,981900731069595794),(443,1099004218327990381),(444,1026937276964839556),(448,1468220762757849094),(449,16711590036),(459,1035945575865442438),(460,936844940499099784),(462,1031445275242807444),(466,633900564454280362779431305384),(467,15973802150),(468,33249297426094277352079406),(477,16980025497),(479,15053020595190753755202),(481,112709740839044),(483,113809252466820),(485,69827377856572),(486,120406322233476),(487,382843355748802585),(488,125908847091925),(491,53332622811168),(501,7859123705255805616180),(509,1035953266741813344),(510,38387453479846891496267846),(512,140204712665257),(513,1121523315238371524),(516,14631444613),(532,119860794556561),(540,118761551241349),(541,1751951388109856789),(548,69826370871355),(550,1139531666433941652),(555,1040455773300588713),(560,4665521250063267500877322965360776),(562,990910679573102740),(566,1148557009912430812),(577,122060287959238),(580,140202229817479),(590,21104030009139818081447655068085469228),(596,8486529200182671515712),(603,628938224498878040071654744200),(614,1153060608197492955),(633,1126003273486450751),(634,311992929939422362203222278210),(642,9371909869178868465806),(645,10847153946333888954391),(653,1892524),(657,17181450409),(658,37782953708079925550268453),(659,3726688205987186515988),(661,50583374045252),(663,37480611406062145702838309),(667,572010484829118496),(669,1031448573777354885),(672,129757741613220),(674,1031441426750316692),(675,92367500337239),(684,131404995559591),(688,140203236311206),(690,9076599816266760175710),(691,15089936610131060293671),(696,7305671841799350550630),(697,554003234286264358),(698,3910998008641085620268),(699,15089828501747556081668),(703,135255434215631),(704,1639370194458083372),(715,9445868003702574022860),(720,29139474219027),(722,1648386740299874350),(729,391830761445163027),(730,8486529193585601749044),(731,96218610139281),(732,1144045712428351662),(735,1035953269896061033),(739,122057334718609),(741,106115020169364),(745,8486529178192438960152),(781,2150185501824687082370019671310342),(797,1121527164602957921),(798,17181909208),(805,9335047913926496256052),(810,1148553160883421371),(812,1144052860663316666),(814,32947139582506186584784942),(815,3837386693624248025165),(820,4612235513113438953532),(822,77682818994189795821527122),(823,9445872510601273245915),(826,1153060608667254972),(828,382838957232504857),(838,262474421489161483201370275844),(841,1859774),(844,1153061708313116862),(845,125355601207437),(849,1040424431178752087),(854,140199880671404),(858,1751936540138848260),(859,140204444541154),(860,1769950938648330244),(861,1787965337157812228),(862,17114833125),(863,1751958533056086060),(864,1823994134176776196),(865,3318039),(866,1842008532686258180),(867,117110136324243),(868,2435051291319650533380),(870,3252489),(871,3318025),(872,3350793),(873,3350797),(874,3350799),(875,14315051716762860142596),(876,3252501),(877,88860512349193672690352134),(878,3350805),(882,139104663568468),(883,11342651525),(884,3219739),(885,3318043),(887,3219749),(888,3252517),(890,4612122919273994133529),(892,3252519),(894,3350823),(895,1769972931565568044),(896,1787960941393371154),(897,1783483730447679532),(898,441403896880578610),(899,1819512527466643500),(900,1842030525603495980),(902,14352044320389790793794),(903,1769946542883889170),(904,19949416080169151068422148),(905,14499618272979467206722),(906,14794766178158820032578),(910,3350845),(911,114905475432480),(913,1002751381052680664796064972806),(915,88255274419400942188396548),(916,563003284902903825),(918,68726724976693),(919,3318085),(921,125908376821907),(923,3252551),(924,3318087),(926,14942340130748496445506),(927,2150158273189152981948456065581074),(928,14610298737421724516418),(929,222855202075917003446466691076),(936,3318109),(937,16980222145),(938,80273342496875),(939,92368775725188),(941,17114800372),(942,1026900988382969956),(944,76771438557433324471173196),(946,954843394345042004),(947,864771401797632064),(948,16845881510),(954,1134987379439861884),(957,1143994578694602878),(958,963850593599782998),(959,1035908187637710950),(960,684627416702812184),(961,80273342496864),(963,544992186539229222),(967,544996034964398118),(973,21103644618587364169443821749264351238),(977,544992186538844167),(981,140203236540585),(982,810728206269186100),(989,314468810091798113996593373205),(993,136905574113495),(994,15369412781),(995,110621398517228527652814911),(996,122609573044256),(997,140754603188429),(998,1139540462057037993),(999,14429618323),(1000,16712106177),(1001,140204712960181),(1002,125908511531215),(1003,16711876821),(1004,544994935452770340),(1005,68726255427661),(1006,118761685827750),(1007,1148557009576771804),(1018,1012666085185398941849200246788),(1024,2150098844208105591415719610859524),(1031,2576121063724932449364843182899244),(1036,73752887527039391577047177),(1043,1010191112170186332089059213378),(1048,1117012568181407864),(1050,127008761233577),(1056,17114218668),(1057,125906229469332),(1058,4612122903329531928601),(1059,117110136447109),(1060,1098977826223325317),(1062,1116972980930379896),(1064,116009819324548),(1066,1148553160413397161),(1072,468430992672546863),(1080,572025878461669447),(1093,12617949331),(1098,572025877991931983),(1103,106115020226720),(1105,423386199231766535),(1107,118208842694809),(1111,463924093772251215),(1112,1139548160517644476),(1113,16510337205),(1114,4685909891720541315093),(1115,69827377741886),(1116,51682885672982),(1118,98967992909876),(1119,1148536666665402575),(1120,563003286044123168),(1121,135255970693295),(1122,122106193731489567527501856),(1123,15503843494),(1124,572007736318550042),(1125,51682885394454),(1126,116004785676310),(1127,50583374045204),(1128,1148539965267435730),(1129,846776246486589580),(1130,122060287959247),(1131,135802303979668),(1133,1067469668241670228),(1134,12953575596),(1135,118760209064072),(1136,495453140528439366),(1137,977380083239649332),(1138,977386680309416000),(1139,119307280253012),(1140,119305065365528),(1141,140754200477925),(1142,977380085454241844),(1143,382845004546236437),(1144,113260906021007),(1145,1148557009576755388),(1146,1139532216055480488),(1147,1153058410315055317),(1149,119307280056404),(1150,54432134520902),(1151,2089126),(1152,17114652841),(1153,2089138),(1154,1139544861513105604),(1155,1108012517094514854),(1156,1148554259388268664),(1157,127008090284242),(1158,69827377872990),(1159,118210855846020),(1160,1139529467276443853),(1161,47834460618772),(1162,69827377872958),(1164,2089141),(1165,122060287959206),(1166,122060287959175),(1167,8117540287062857785477),(1168,14496768136),(1169,274855635860936928313903366196),(1170,104463940657294),(1171,563003285440069692),(1172,12819243173),(1173,140204713083100),(1174,990910679573176468),(1175,1139544861513105613),(1176,262474119405294048980687765580),(1177,136905640345652),(1178,16712106200),(1180,32989308690452),(1181,262470492037476332793191841836),(1182,1148557008570138820),(1183,140203773083820),(1184,135251876978823),(1185,2576168108166656024956687278940204),(1186,51683154124822),(1187,6494042131851214160008),(1188,16510238783),(1189,990909028627644563),(1190,1153061705292783769),(1192,117110136520878),(1193,12752068743),(1194,12953395335),(1195,118761551569049),(1196,247613700556247612757293187076),(1197,140202229817554),(1198,118757524668552),(1199,84122639433780),(1201,1139529467276443796),(1202,134153036538004),(1203,572025878663045180),(1204,8412688191692588777604),(1205,136900540367001),(1206,105015844151461),(1207,140754468577468),(1208,119307280253014),(1209,1108004270019068039),(1210,14094074003),(1211,1745043),(1212,9297848145815211638908),(1213,130857387475110),(1214,130857387475113),(1216,12752117929),(1217,11678351515),(1218,16510361778),(1220,92369245610068),(1221,69825498669118),(1223,9335052421375286984858),(1224,972891881875906693),(1225,17114218662),(1226,46733808001044),(1227,981899631423553588),(1228,1144045712428294318),(1229,1153052360450875589),(1230,1126021967399051411),(1232,1148524020603625632),(1235,106114214838408),(1236,118761551667348),(1237,38387896237737305700835372),(1238,65289225819766613115871252),(1239,118757994471557),(1240,16712122581),(1241,125909249728676),(1242,74357940935341590908985522),(1243,45633759518740),(1244,274854729019115366590001463342),(1246,9445881522749001547998),(1247,3837386691973973352455),(1248,136901278269492),(1250,1031441426616230041),(1251,9335151509363718848605),(1252,32040223973969267557703684),(1253,563007134804353069),(1254,572010485164728400),(1255,572010484829143110),(1256,436899746759057425),(1257,16980336855),(1258,17114833085),(1259,16980091054),(1260,1067421839351357493),(1261,67792777977970753722514664202713972768),(1262,135256306262164),(1263,1153060608197492910),(1264,73753182891143736221933650),(1265,9150544409203177455736),(1268,69827377856604),(1269,69827377725500),(1270,99517480599705),(1271,436900847075991577),(1272,140753461969069),(1273,1153058410315284693),(1274,8412688191693192757380),(1275,562985691106377760),(1276,17181450400),(1277,999912929481719953),(1279,17181909173),(1280,8523206479812238172212),(1281,414377898519330836),(1282,572010484829044787),(1283,103912238432348),(1284,572010484829167686),(1285,4612100396326712680473),(1286,292763115857379348),(1287,563017029805252677),(1288,252569087675446006927650267140),(1289,81919790981188),(1290,105015844151468),(1291,7674777876554405118097),(1293,436900846203306001),(1294,9003033546046249164948),(1295,58035080926042198874169369),(1296,563009333223923732),(1297,563007134804615245),(1298,999903581619511438),(1299,141303955308668),(1300,1126021967399051474),(1301,140202498285778),(1302,936845489248239752),(1304,1098977826827509908),(1305,382835108740366361),(1306,1126004373065261234),(1308,69825297104947),(1309,106115489988768),(1310,140753327726768),(1311,4612122915425703338009),(1312,122602056810528),(1313,140754200461543),(1314,140204511707358),(1315,16712114366),(1317,127007754363015),(1318,7674638263316085088398),(1319,563000534983155732),(1320,436884902144081945),(1321,1031445275444158597),(1322,1144031964371361887),(1323,9224480056518695886995),(1324,9408956501705730130040),(1325,16711999701),(1326,136905708437657),(1327,7674606730971398152334),(1328,990912327162527892),(1329,139103120875733),(1330,14496768148),(1331,999887088206897294),(1332,1121515615502409814),(1333,136905574113433),(1334,14905541226988472623148),(1335,68725584339012),(1336,136905708208309),(1338,9002984003701568995476),(1340,135802303979653),(1341,1139544861982810300),(1342,1108004270018969747),(1343,118761685827731),(1344,12953559214),(1346,140203773141168),(1347,140203236565161),(1348,314470321470415540720478142508),(1349,16711983320),(1351,17114579137),(1352,1071953480082833553),(1353,9224371956932157210771),(1354,15503605935),(1355,140200686010534),(1356,1153060609606852796),(1357,1108012517093875847),(1358,9408839378975272992903),(1359,140202632290473),(1360,15503605895),(1361,1139531663681945745),(1362,936845490254913671),(1363,1031423832416747653),(1364,16510263471),(1365,15503704245),(1366,1040450275138142343),(1369,572013783364026447),(1370,1071978770998018193),(1371,1031441426616098952),(1372,6494006103054195196039),(1373,134155788370125),(1374,139101174472878),(1375,1108016365720871110),(1376,1581222),(1377,9445881518899099844780),(1378,9445881521099733975212),(1379,136901815607460),(1380,16711663797),(1381,1067443828376248418),(1382,16711565487),(1383,1076480171736342663),(1384,64986330637898063820193927),(1385,32039670540121858879045636),(1386,88255422209552704338296836),(1387,382843355748802580),(1389,1148555359436914878),(1390,9334975842585475760268),(1391,7822234720708013883476),(1392,1130538760897487046),(1393,9150346260715983110264),(1394,968371786755506323),(1395,14429888659),(1396,3173137230899041058820),(1397,53332421550148),(1398,572010485097603104),(1399,140204712845493),(1400,9408979014198187532320),(1401,1026918033095172228),(1402,139101174464657),(1403,120960709206197),(1405,1117015317564457080),(1406,981897982156210240),(1407,1144034165945630846),(1408,936845490254913669),(1410,2150158270771006118239079124811820),(1411,1148524020469465248),(1412,15369609380),(1413,135252682432678),(1414,563003285440167968),(1415,16912310332),(1416,33551602663459632861003820),(1417,8389484636),(1418,118761685901510),(1419,68725651243067),(1420,9150521906049252991096),(1421,69827176046639),(1422,563009331411722260),(1423,69825296998447),(1424,68725181653069),(1425,81915763957768),(1426,1098981675319459988),(1427,1153061705292939440),(1428,37480722203628425615786028),(1429,8486475169086804394118),(1430,110621398422651286210592814),(1431,32039854998555396720312336),(1432,127008492937429),(1434,25390246427772384673071110),(1435,135254830145749),(1436,1148557009711120606),(1437,140204712960213),(1438,1148557008100319422),(1439,32038858743756181790359570),(1440,139103590523025),(1441,3579091739246523310141),(1442,563000535318634528),(1443,68725651284027),(1444,981897982156111924),(1445,9445701345220748083264),(1446,257522661737749244834262409248),(1447,136348636741648),(1448,262473817100029646078455365636),(1449,3837386691975785865248),(1450,12953444521),(1452,486445941273698372),(1453,129757741392005),(1454,102266125492391),(1455,184724061036560),(1456,168797668150216573936684183442075429158916),(1457,887255859863134228),(1458,8523702366),(1459,69825297129531),(1461,141295700901952),(1462,3136216737647807332357),(1463,9445872510600199282862),(1464,130857387729111),(1465,140203236540631),(1466,1116972981131706488),(1467,108864805675144),(1468,572024229395554336),(1469,414377896640176147),(1470,572025876515348512),(1471,108312969494662),(1472,1026940575633997924),(1473,8275485590897981956027835883208736),(1474,84122639843412),(1475,15503909077),(1477,9003002017000365523125),(1479,4612176961917619044372),(1480,572024229395554366),(1481,69826370846779),(1482,123314344747336099095494722),(1483,15089819494548301324294),(1484,16711516329),(1485,981902929958592644),(1486,1153060608197271740),(1487,17181909221),(1488,269902968788186869195566759980),(1491,1148553160413692070),(1492,15503999151),(1494,981902380337037398),(1496,140203236507863),(1497,9408947493957323702462),(1498,118761685926023),(1499,15089733919008555704326),(1500,21103644601263457654040081686669410348),(1501,50583642480708),(1502,9335151509363248971948),(1503,134154714316981),(1504,932341890627543176),(1505,125909249466501),(1506,136354073288824),(1507,113809185407112),(1508,454892702778163205),(1509,38388006931716396070641746),(1510,53332488609824),(1511,1108012515215138985),(1512,3689691126247949647876),(1513,122408425186410819356295234),(1514,119688342092277903713206338),(1515,1148555359906676908),(1516,1153061709319676109),(1517,563003286044188704),(1518,569517103277352646072343863432),(1519,12953534641),(1520,1040453574143295654),(1521,1099004218327802025),(1522,972891882479747205),(1523,1108004270019068111),(1524,118761216065669),(1525,73752444949314404689027219),(1526,103912238317660),(1527,936844940499099788),(1528,140202699489448),(1530,140204444647640),(1531,114905475416096),(1532,31435871794158843363450912),(1533,125908511531156),(1534,1468220762757849127),(1535,4021840609817492029444),(1536,269901155104287026273338302525),(1538,468430992672694351),(1539,75566940623003356736667826),(1540,1765480330611507246),(1541,1148547662855405744),(1543,135805055565988),(1544,130300517253180),(1546,1148553160413692102),(1547,454914145603756037),(1548,563017030878896181),(1549,990912325283381388),(1550,16711491737),(1551,16711876801),(1552,1035950524204638342),(1553,756688859836784772),(1554,9003002016997009727636),(1555,31435797993671748502102033),(1556,92369379704964),(1558,1153047412648550576),(1559,1918569482702643314692),(1560,2990417),(1561,17114800344),(1562,950343643813716100),(1563,4686035998007666155573),(1564,47833453633555),(1565,2089205),(1566,9003002020299101733012),(1567,959370086871089300),(1568,68915708509051679579209860),(1569,92369245610118),(1570,1031441426616467592),(1571,1121526065091354820),(1572,1153061709118619870),(1573,99517077823622),(1574,16980582646),(1576,1153060609204125870),(1577,20605244974835051226356791550004461634),(1578,9408965511654300860594),(1579,9408979022453182972082),(1580,1035925232349929606),(1581,32947139744644019507281964),(1583,9003002018649834406021),(1584,9187469459386929922181),(1585,563017029469773901),(1587,436884899660742676),(1589,120960776315013),(1592,140202162692249),(1593,130857387704535),(1594,15503605929),(1595,16711983257),(1596,1031443076219551892),(1597,8449559153044570308740),(1598,569517103277352646072947966097),(1599,74357461319994572801384614),(1600,9335178535360133562461),(1601,140754602811582),(1603,127008962683044),(1604,129757741752484),(1605,16845365342),(1608,1139532215585603648),(1609,9002984002601856114836),(1611,139103590695076),(1612,88255274473445787856699396),(1613,1153052360450580625),(1615,139102651064525),(1616,869298093988085913),(1617,118761148940424),(1621,9003002018649833898131),(1622,9445804952206936891567),(1624,1099005318040944804),(1625,972891882010255513),(1626,130857387614374),(1627,110016824845891427021455428),(1628,562985691106394148),(1629,923334691372802184),(1630,810731502253547541),(1631,140754602811568),(1632,140751381332143),(1633,936862535100989575),(1634,140204712845487),(1635,9335151498367663227076),(1636,122602056712224),(1637,1108007568822436055),(1638,563017029805154349),(1639,129757741613093),(1642,135254628827351),(1643,118761014722696),(1644,981901280825409620),(1645,16510140563),(1646,16711852185),(1647,69825498636355),(1648,118210252128422),(1649,140204712960220),(1650,1648386740299874343),(1652,139104932790487),(1654,108312634007700),(1655,1153061709118423233),(1656,382835107532316694),(1659,127006345150630),(1663,73753182891143742128226472),(1664,292766964148019217),(1665,10847153946333888954374),(1666,127008962560169),(1667,139104060408001),(1669,981897982155882520),(1670,2576128491667288936085707345477676),(1671,77380587633871626241040558),(1672,563017029805056045),(1673,87971199090833),(1674,2535563673064706809012201162506256),(1675,563000534513369133),(1677,382838957635182617),(1678,1022438075987951764),(1679,959359089606967428),(1680,1112504567017406611),(1681,563009333223759925),(1682,68723436593188),(1683,123615875086315979421130761),(1684,563003285440184340),(1686,436900846270357521),(1687,572025879535558743),(1688,563003285574426644),(1689,1433766),(1690,1433769),(1691,110016861820443817507520556),(1693,96768365756551),(1694,1153061708849987756),(1695,119860593524904),(1696,2040021),(1697,3468379737510098706453),(1699,92919471218836),(1700,1116976830227726456),(1703,17181909236),(1711,17614096561584327188230061121174118446),(1712,4685909894469454929945),(1713,15503556774),(1714,2072825),(1716,130857387729065),(1717,76775497444674020832575662),(1719,130855843766437),(1720,3910970977696532979718),(1722,16712106199),(1723,572010485164728352),(1724,436899197473169440),(1725,572017632325853246),(1726,119860593524832),(1729,1139532215585275928),(1730,122060287959250),(1731,122060287959187),(1732,140750441906345),(1735,1728702),(1736,262472305979671137239970709570),(1738,119687567288493311217205314),(1739,1648378493358686257),(1743,120960574496901),(1744,572024229798355023),(1746,626471413061253009550160543838),(1749,382835107062530056),(1751,68725584339004),(1752,549493036447842323),(1753,10738671749),(1754,121502545084448),(1755,1359935),(1759,9224227824150016016556),(1761,3874271165776117669908),(1763,1315079681447600149),(1764,468429893160902701),(1765,68726724984891),(1766,15089914069593136472110),(1767,968388282382753937),(1768,4612122914324849532953),(1769,436884902143983641),(1771,92919001407633),(1772,68726725238869),(1775,8707894634869595381927),(1776,37480611406061045989883948),(1777,136903761657880),(1778,310765968152494085),(1780,68726725025851),(1781,1135026966690889852),(1782,454899300049461268),(1783,1842007436194955310),(1787,1108012517094375559),(1789,135252883685548),(1790,123315119627687931564097602),(1792,891803995416363143),(1794,69825297096763),(1796,140200484683942),(1797,17114325164),(1799,139103590449316),(1800,68726725247027),(1802,15503630505),(1805,125906699329705),(1806,122106193749526506361020460),(1807,1319609671501783044),(1809,1099008066954502340),(1810,67623992074276),(1813,125907236135081),(1815,14905446628856040955950),(1820,140754602934444),(1821,815235105438089240),(1822,69218234859624297375694901),(1823,468430992873914404),(1824,563000534983155748),(1825,37782953708079374922121269),(1826,8412526029114077519893),(1832,144128933447737351),(1834,12483698857),(1835,837762450564874376),(1836,1564844),(1838,14496899225),(1843,4612109407376003186714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2671181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb964068c191049 0x1a1a23bc5a9157d 0x18bc2b5856f1292 0x224c1bd8556899f) (w 0x180c0da81c10916 0x15b43f984cf0542 0x15bc34382ff0c5e 0x19ec1af84e10ad6)) (q (w 0x114a092c86f024a 0x188c4c2435f936e 0x30141fa88fc899f 0x135e3208c1889a3) (w 0x147e2f885f71469 0x201202bc0570555 0x1fa22a6c803004a 0x943f5454f80e2))) (q (q (w 0x18bc24345578fd2 0x2eb40128cd88adb 0x16562f88ae08b07 0x44a19fc4d3067d) (w 0x1c0a00ec117003a 0xb722d1cb45168e 0x99405c45cf86da 0x18bc72c82a48ce3)) (q (w 0x4640208b508d03 0x1e2a353cc170226 0x12fc1df46df80fa 0x13a46b083d70dc3) (w 0x1c84183864116f2 0xc1e0b987090dfe 0x114c020802115a5 0x1b8e089811908b2)))) (q (q (q (w 0x45c02180450aa9 0x92459747318f46 0x111413f80ce8e77 0x1d1e006881c8e8b) (w 0x18c44748e5d0fd1 0x1384486474d821a 0x17744ec85408e9f 0xb44148828d031e)) (q (w 0xf041f08d6a8eb3 0x94038885887c3 0x2014038854c8fcf 0x20961ef8d908a9b) (w 0x20e632686a11531 0x35c41ec43508a5 0x284207816281af 0x17646d0487f8906))) (q (q (w 0x22ee5e98a6c9127 0x154246cc4d903d9 0x228a47cc55317fa 0x132c360843709da) (w 0x1d4406c80dd01a6 0x228e02181148ea3 0xd5c1aa8495090d 0x140424548fd8c5e)) (q (w 0x9dc3098c56922f 0x15c62b88756926f 0xd5c1aa8493090d 0x138424549498c42) (w 0x35406d86c0929f 0x25fe04b8a8092c3 0x261e30c84bb1715 0x25024c6c27718a9))))) (q (q (q (q (w 0x30f24a0c5ef0bce 0x6fc0ea499f8c32 0x269601783b09347 0x1ae24dbc0fb187d) (w 0x21845a646b981a6 0x21845fc49bb8a32 0x276649d89c38a32 0x22ac4f2cd4110cd)) (q (w 0x11de1c8847693cf 0x23aa01dc03b123d 0x7f2475c6230d62 0x1dea48fcdfb04fa) (w 0x123421e8bb501da 0x27f64338bfb006e 0x286626c84d30025 0xe342fb80cf0ef5))) (q (q (w 0x12bc2598483090a 0x226c18e8e3e945f 0x224421e818f1216 0x219c4fe848d06b6) (w 0x2e1c18e4a3793ce 0x34451784649493 0x2bfc44281710232 0x10f41d68421084e)) (q (w 0x7cc4cc8d6e945f 0x29de30c8bea94e7 0xe2c1d08a730366 0x1f043d0877b145e) (w 0xbc040807f00da 0x7721d0c43d00b6 0x1dec53b81b30422 0x134c01d47a1836a)))) (q (q (q (w 0x2bfc28c85550f42 0xe2c1c684271136 0xecc1db837b070a 0x2924448843d0742) (w 0x279c4fe87fb146e 0xee433848d10ce 0xe8610682050671 0x9a43d0c17b1475)) (q (w 0x85c1918a8093fb 0x209c287421793fa 0x85e10b87fa8647 0x912413c44114ed) (w 0x17d44ee424581de 0x14cc1ad846b13fb 0xb1c33384bb0bc2 0x205430c824512ca))) (q (q (w 0x21dc03885dd115a 0x91463a831c848b 0x63c40a819b0342 0x9320d0c52104de) (w 0x1b0438581071ca2 0xccc11387070dfe 0x12943b042458672 0x43c465847907f2)) (q (w 0x364122847982e6 0x9cc13882911c82 0x22943fd81a105a2 0x1c4456818f10a6) (w 0x15ec2f1882d10ee 0x219c03888ad0afa 0x279c10b803b10ee 0x11e62f184788343)))))) (q (q (q (q (q (w 0xce4199822703e1 0x39041ef84790742 0x205416882710522 0x68444887fb0346) (w 0x1c4456818f114a 0x20b401d887710ce 0x2efa0d0c9e7042e 0x306416388150c32)) (q (w 0x22b42ee81a10cca 0xec43b886700e2 0x6864f38217105a 0x1fec13b8d3512a1) (w 0x63c0d08cb9102a 0x85c4168071115a 0x219c4f3803b10ee 0x68604087fa8077))) (q (q (w 0x257210bc1770439 0x1f040d080f50936 0x32c201dc8670076 0x134c23341a18c12) (w 0x12dc1198e00843b 0x33a223cc0950a0a 0x80414845338926 0x2c8428a47618406)) (q (w 0x163c51e4965898a 0x28be03587ac93cf 0x28de1c581bd1009 0x28ee5cd83850025) (w 0xf8c5a44a3d93a6 0x121a524c4af080e 0x327c59b84f91476 0x1aac4f94a73887a)))) (q (q (q (w 0x22c2158bee93e7 0x5e42d88b4914ef 0x28e62848a389507 0x2fd2101c2030665) (w 0x17ac31c4a8d8926 0x148a54cc61f0c76 0x1e2a291c8110d62 0x148c3f04aaf82e2)) (q (w 0x2ac627488b68a47 0x52a55fc4271859 0x106c2864ad9825a 0x1dac3b7870d17a6) (w 0xa040674ae18b02 0x11de315847695f3 0x2d2257fc5871c45 0xf443ea842709a6))) (q (q (w 0x2cce0b881189607 0x16c03f87a70f16 0x34458183b7138a 0x27163f0836d17f6) (w 0x27142da843d1215 0x17424e2c807091a 0x18bc2454b03848e 0x1e9c24a8482969b)) (q (w 0x1e2c6da8b5182e2 0x292420c8423100e 0x2d22211c4050a9a 0x108e1f1842309aa) (w 0x2fda5abc17b02c9 0x59a5b4c8070976 0x99c188833d12fe 0x5c43c581730ffa))))) (q (q (q (q (w 0x12cc5b4816d0f4e 0x108c52483e309be 0x36120b3c7e1100e 0x12c617497f892a) (w 0x2da623a88b90052 0x125448e842d10fd 0x10644e6880502ee 0x12cc4038a490976)) (q (w 0x108c1f184df02ce 0x1aa44a687e08847 0x10b43c589d10ffa 0x59c21188150832) (w 0x20520b3c4bb100e 0x29a211c7ab0d46 0x134c0b3487f8c52 0x31220b3c3e3132e))) (q (q (w 0x12c40b388110c3a 0x124c408494d9492 0x29243108ccb02ce 0x4624e8c1671022) (w 0x8e02f80a90046 0x274440284e90a21 0x201c25d841902e6 0x253440a85230ffa)) (q (w 0x125c66540a982ce 0x273440244978c42 0x205405487a7092e 0x292425d8419129a) (w 0x2a60b38811100e 0x1884247843d0901 0x2a447b84de8903 0x20444e0865b07c6)))) (q (q (q (w 0x112c31188e302ce 0x196c1f180a909be 0x2a60b388111382 0x106435289cd1029) (w 0x59c40888070976 0x120426f40a98152 0x12061f183c9080a 0x2d2431084931995)) (q (w 0x196c05488050902 0x29240b388111382 0x138424140a987c6 0x20444e9854c8903) (w 0x28a224bc65b1382 0x2d42288c51309c2 0x2af45ce48f789f2 0x2f3c4eb494d8d5e))) (q (q (w 0x15341c587e10c56 0x196c4e088110b6a 0x193c47b851093a3 0x10b4204878b0886) (w 0x25a440384190152 0x271424a8081076a 0x16d42a6838b0fc2 0x23de32d89c11022)) (q (w 0x2d24221864f0a21 0x106405484270842 0x196c4e088110a9a 0x19dc2dd86728a23) (w 0x17fc63985fb0ce7 0xf9c1d849c58bda 0x1eb45a4867300f2 0x110c525857f18e6))))))) (q (q (q (q (q (q (w 0x17ec2f685ff088a 0x16d41c5862b0fc2 0x196c4e088110a9a 0x15344a7850e87cf) (w 0x5cc32d89c11022 0x17e4339897a929f 0x12ec41a85eb0382 0x5cc28883e7129e)) (q (w 0x27441c5862b0fc2 0x16d42a688f70f4e 0x201c32d89c11022 0x20d64e98b4887cf) (w 0x1abc0e687cd0b16 0x1f841f387fd04d2 0x270440885b50a9a 0x2abc28843e78cb6))) (q (q (w 0x23dc3d383e7085a 0x13345a443e7900e 0x2afc2eb80a90842 0x2d22266c3e70b0a) (w 0x109c2108511892e 0x2d34222885091ef 0x20442a6858516b6 0x1f841f3865b1382)) (q (w 0x125c51d8b490822 0xf9c2c288f70ba2 0x196c4e088110a9a 0x147446185b8892f) (w 0xf0449785f30c02 0x1a8447b85d1092e 0xf9c2c2860f099a 0x13e427f8b4887cf)))) (q (q (q (w 0x395413e8680892f 0xf9c3f084cd84be 0x196c4e088110a9a 0x2044266854c87cf) (w 0x192a266c65b1382 0x20442a683d10faa 0x1f82325c65b1382 0x145c33644cd899a)) (q (w 0xfd434183a90bbe 0x59c28a850f0bae 0x16141f3846f0976 0x192c40184cd100e) (w 0x20442a6818b1016 0x2d720b3c65b1382 0x17e43288769032e 0x161430781670cee))) (q (q (w 0x205418187e105fe 0xce45788337058e 0x2d0451e4167900e 0x1e2c3d3842d1b9e) (w 0x20442a6817502e6 0x62e403865b1382 0x17444cc81770485 0x1454287841909c2)) (q (w 0x109c1b48990832f 0x274c10b8a3b0f5a 0x15341c6849509c2 0x90e32d89c11022) (w 0x2c7c6af88931809 0x130c1218b670a26 0xe2c40581970976 0x2bb42a6880d0ffe))))) (q (q (q (q (w 0x59c1f38af1102a 0x204426688070316 0x192c401865b1382 0x106c36f41978b0a) (w 0x2c7c20c8d5f076a 0x12045b383d70a26 0x20343ff8495032e 0x205457681670a9a)) (q (w 0x200c403818b15e2 0x196c4e088110c96 0x1e2c5a08834832f 0x2c7c6af83f10836) (w 0x1ffc5b383d70a26 0x2bb40b3854d101a 0x201c0c58af1102a 0x2704408864b1006))) (q (q (w 0x10bc5a642438cb6 0x194601489c88753 0xea4228845307aa 0x13ac270880d0a0e) (w 0x113c6f289c88cdb 0x274c5418aa28d03 0x196c4e088110a9a 0x92470e893a8dbf)) (q (w 0x1b7c2e848518496 0x344428878b085a 0x20343ff83a908aa 0x196c4e088110a9a) (w 0x174421389968753 0x274c34083a90b32 0x36d428a84c317a6 0x153440687ff0cda)))) (q (q (q (w 0x196c4e0881115da 0x23e21d4c4eb09c2 0x24bc2e885170b32 0x1cdc4e98a3b084e) (w 0x20343ff84c317aa 0x13ac307854d08de 0x90c1d48a371016 0xf9c57888150f4e)) (q (w 0x1334403818b02ce 0x200c32d89c11022 0x65c29085850c96 0x177c28b89e08cdb) (w 0x10642e885990aa2 0x28dc405866d0a2a 0x1e9c12183a906f6 0x59c5788815032e))) (q (q (w 0x183c29083e70316 0x200c26688070b0a 0x2a433741678c96 0x2afc2eb8cc11692) (w 0x59c3fe86af129a 0x2a63078585099a 0x59e228865108a5 0x28b2026c04d1ae1)) (q (w 0x30d20c5c07f0116 0x2341f7407780ee 0x372419c419786d6 0x12f45b38bb91abe) (w 0x14042878513102a 0x155411680a109c2 0x201c0ba88e116a6 0xdec1f3880d0ffe)))))) (q (q (q (q (q (w 0xe2c4058519070a 0xf4c3c580a91012 0x1d4c3fe8c9f1006 0x13740cb87ad0256) (w 0x274c51d84270b16 0x2704408854d071a 0x2ee460440a18cb6 0x8b628784bd0e26)) (q (w 0x2d62121c6271671 0x2f5459486bb06c2 0x1384121881515da 0x270c2cc8c27045a) (w 0x1e9c39888e116a6 0x2840b68177100e 0x1ff40cb87ad0176 0x327c3a984dd1006))) (q (q (w 0x28ec1e984270b16 0xf9c40687ff13a6 0x202c28c838d06f6 0x2704408854d0716) (w 0x1e2c05488090cb6 0x7f418d8b0a8143 0x8b6317825904ca 0x7621d4c42d1935)) (q (w 0x9ac03f85d11596 0x15542cc81b50fc2 0x14641bd83e711c2 0x20442a6838b1016) (w 0x2a4404865b1382 0xbda050c0a1085a 0x135462886750266 0x9044eb896f1692)))) (q (q (q (w 0x20442a68b3d0486 0x2054350865b1382 0x20442a688150a02 0x1202099c65b1382) (w 0x32dc22a41d9892a 0x1b45cb83b106b6 0x11145a642f7807e 0x7643d382f70f5a)) (q (w 0x1394275876f077e 0x20343ff84e117a6 0x201c05088090a9a 0x270440880a907ce) (w 0x2cb46e441d98cb6 0x357a240c2db03c2 0x1dcc24083390492 0x1c343898b2f0e2e))) (q (q (w 0x62a240c51316ce 0x120420d878b04d6 0x1e9c0b98aed0a26 0x109c1e9880d0ffe) (w 0x62c24a8cb28317 0x1f8426e819703b2 0x109c2c58c9f1006 0x20241f3854d07a6)) (q (w 0x196c4e088110152 0x144409988070142 0x4cc3a987fc8267 0x2704408854d106a) (w 0x16b412141338cb6 0x15340508b4c8317 0x76632d89c11022 0x17a42f788dd1b7d))))) (q (q (q (q (w 0x1abc6838b6f0b1a 0x13fc2a6448193ae 0x196c4e088110266 0x153427f81d8899b) (w 0x4cc32d89c11022 0x14466298b5883b3 0x1eb403c83b106b6 0x1c341df876b05ee)) (q (w 0xbde28c880d0ffe 0x304387874b16bd 0x14342298171056e 0x13944c58aed0bca) (w 0x1f8215bc647097a 0x205432f82b705ee 0x2841f384cd0316 0x1114217842107e2))) (q (q (w 0x201c2a6843d1006 0x146432d89c11022 0x4cc2ff857f1016 0x2a440481d90bea) (w 0x13f4121418b8f4e 0x2bac28842438b5a 0x125403b83af06b6 0x202c28c865f0316)) (q (w 0x111421e857f1006 0x7642fa842f0bfe 0x201c09983f10842 0xf9c05488090142) (w 0x2704408854d0ffe 0x1f1c34440a18cb6 0x4ce03180b28153 0x171a0c5c1730671)))) (q (q (q (w 0x248c48641d982f2 0x22dc4f582af0cc6 0x1aa42dc42b78c82 0x336a17bc5d10bae) (w 0xe2462243e78c5e 0x138c0b344cd80da 0x3b423541678862 0x144630a836d0882)) (q (w 0x19040f28e051a6d 0xd9c26c84628b8f 0x121c24185e7092e 0x192e21e848d071a) (w 0x257232fc0a11025 0x3fc1f5466d92be 0x125a337c64b07d7 0x4d4572468189b2))) (q (q (w 0x1a044968496826b 0x12142598d208d03 0xdbc3d684831476 0x12ce340843d0c96) (w 0x119c325c5e70909 0x12ce340843d0966 0x10f4259864b08d1 0x218434344698d02)) (q (w 0x324c340864a8967 0xc12234c43d08d2 0x8c4702893b05a6 0x1c943208689121a) (w 0x134c514464b8e7a 0x11a633784688d03 0xcf2337c4d31835 0x123423446df9502)))))))) (q (q (q (q (q (q (q (w 0x270c1d0893a88d3 0x272c4ec470f96b2 0x1c963508bd88e2f 0x1a5c68782411379) (w 0x24fc5eb476f8c9a 0x11f423f869c8f8f 0x11fe06c86b888fb 0x2852268c3f309a1)) (q (w 0x2e9a35cc2bb0426 0xd8a41ac5eb0bce 0x177c28543638042 0xfba285c47b08ea) (w 0x37da043c375010e 0x26d2428c62d071e 0xaec14c4447888e 0x185c0668aab04ee))) (q (q (w 0x18141618aaa90c3 0x9dc28e862d10c2 0x3ac14e42c38c2e 0x7f40d4853f043e) (w 0x185c13b851d038e 0x71e31682b90586 0x1d5a15cc51d10a1 0x71c15c82c38612)) (q (w 0x37da0e3c51d1786 0x6ea15cc62d072a 0x1c43f541bb8c5a 0x1ebc01287b08613) (w 0x1fac00687e8872b 0x2044006880490c3 0x9443948939006 0x130473348f790c6)))) (q (q (q (w 0x18541a649238866 0xffc344434d86da 0x16043b5870d122a 0xffc25289b8927f) (w 0xcc434486870452 0x30641ef865b161e 0x253616889eb0c82 0x10e24a7c27d12d9)) (q (w 0xd9c66b44398936 0x89c1ec893a92bb 0x2d1c19c83330cd6 0xabc32e495f968a) (w 0x1e1c67288e08cbb 0xcc410286649323 0x8c4486433185a6 0x4041f54997916e))) (q (q (w 0x4d6140813487d7 0x27ca497c60f125d 0x10fc34049b58c0e 0x26f61888b568d03) (w 0x2c4232ec5690cb9 0xfa41f049cb8ad6 0xfa606985a087c3 0x7ae6af81eb0e75)) (q (w 0x1cc22d0cb130b45 0x2d9432545a38ac6 0x1cc6589895e8c97 0x223a39dc0ed1259) (w 0x348a496c8990ac6 0xb441ad844f1c7a 0x114c5898650889f 0x15a4172465188a2))))) (q (q (q (q (w 0xda61b48afe85cb 0x36bc6ec8c011775 0x257e21883b90982 0x1e22098c27f0261) (w 0x85448649d183b2 0x1f0465f8d0a842b 0x27ce1358a1693c3 0x2eea50ac2d31a01)) (q (w 0x13046ec895f0a52 0x2f2c3284529801a 0x165e4cd8596942f 0x1de41df84ed0151) (w 0xd5c2b6499b9bfa 0x1294333456d86aa 0x163c1f74a298c86 0x14744834a2d811e))) (q (q (w 0x2240a849078c56 0x28de18a88dd1502 0x217251ec0ed1955 0x21c2524c02500e2) (w 0xfd4486487187f2 0x2f8c0fe4a4b87ee 0x260634989811507 0x2a0e300827d1505)) (q (w 0x2602458c9d71161 0x1fe24c0c2a504fa 0x15644c9454f8a9e 0x17ec3018483148a) (w 0x2916280897f092a 0x1e7a4fac9f5072d 0x12bc26f4aab82e2 0x1d6a26fc15102c6)))) (q (q (q (w 0x203c44c4aaf9876 0x22b4274884f03f6 0x22843dd480f9106 0x83a55ec88309d2) (w 0x8426186bb1b2a 0x114c082810700b6 0x244c1ad81130232 0x1284218884f1142)) (q (w 0x220c237844b021a 0xfcc25e8b60841f 0x144c45c850f0096 0x213c450847507ae) (w 0xfce06d88830862 0x15dc3fa8a11022d 0x139c2718b830862 0x83c06d80d507e6))) (q (q (w 0x220c218884f1142 0xfce2f78980841f 0x20ac0b882df0f3d 0x1aa4441820f02e6) (w 0x220c10781731056 0xdec21683ac85bf 0x1284489835b1412 0x1e7c237844b021a)) (q (w 0x2af4441820f02e2 0x220a107c2df115a 0xb7e45687f90d46 0x1b9c4a989791a8d) (w 0x152c6bd82ff02ee 0x343fc88831412 0x226410787bf1152 0x24b2107c8ad05be)))))) (q (q (q (q (q (w 0x2404192890307e6 0x83c454800d0c52 0xb7e0d281de841f 0x220a107c20f0ff1) (w 0x13ec34b43f38a6e 0x25ac10746978ca6 0x1efc0bb87bf0ff2 0xccc164880e9203)) (q (w 0xfcc0ff873d14da 0x35e428784c31732 0x5cc55788ad09d2 0x83c441884f1142) (w 0x133a1f9c9010ff2 0x20ac3e8c7d10bde 0x9721f9c20f07e6 0x188c3fc82a7037e))) (q (q (w 0x83c1f989c104ee 0x24cc4e0862313ba 0x2d32107c20f07e6 0xe7212ec44309f2) (w 0x140c23c43f389a6 0x24062b18b58901f 0x2fd223ec55908f9 0x200c40888e30c16)) (q (w 0x244e23488028ab3 0x20242da835b0e1d 0x1842e782dd0e52 0x7407280071872) (w 0x200c4068113022e 0xfd42718419168e 0x5cc28a87ff0a1e 0xb7636e86d10a92)))) (q (q (q (w 0x166440485b511c1 0x1da42f7869d1506 0xc943d681bf1326 0x11cc00d862912ee) (w 0x1c2411182dd0aee 0x2d143f08803101a 0x1ffc28784e1168e 0x27ca16ec54902e6)) (q (w 0x1ca45a4878b02f2 0x17e421145cf87a6 0x374c40582ff15b6 0x173c1df81eb05ba) (w 0xfd42718419067e 0x2d1c287851509c2 0x200c0b987ff101a 0xb7648988050fc2))) (q (q (w 0x264a211c62910a9 0x18543d68a83037e 0x1e3c36288090036 0x25dc211880b05ce) (w 0x88c17f822b0462 0x20340f5893b1ba6 0x202a115c33b0ffe 0x45c60581070db6)) (q (w 0x372c05285791742 0xb2c72a85a50672 0x285411582ad03d2 0x1bf40b98507165e) (w 0x1cf43bb867b0fc2 0x203426387ff097e 0x9f403287c68457 0x8c4c987690f16))))) (q (q (q (q (w 0x8bc00d87ad037e 0x1b543ff81070aee 0x23b472e4023864a 0x138401187a7055b) (w 0x12fc27383bf0a12 0x25dc26387ff101a 0x11a440280a11026 0x1e3c5d040239006)) (q (w 0x1c242d281b71b96 0x20c055832b0492 0x1c1178061142a 0x45c089801d01ca) (w 0x1b34284867b0046 0x1b546ca86f90db2 0x1cf43bb83bf0da6 0x131c3ff84bf09ce))) (q (q (w 0x1ff415687a7101a 0x15643f084e1153e 0x204c4018469100a 0x118440440078142) (w 0x1e3c03f842d02f2 0x92411482250f16 0x91c16982cb1276 0x203400383370666)) (q (w 0x131c25f85590ffe 0x2a7c3fe84e70a12 0x13844018469100a 0x152405088130fc2) (w 0x1eac2fc8ada800f 0x138400383251016 0x8ac1df40078fc2 0x131c25f87ff101a)))) (q (q (q (w 0x11a440280a11026 0x161c1a6401d8832 0xfc42688b490b6a 0x108c289880b003a) (w 0xcfc15683250f4e 0x200c23488050fc2 0x37241e5401d8ab2 0x12fc15b40238afa)) (q (w 0x13a44cb408389d2 0x146454484b281cb 0x8be2b387788457 0x2e82156c627166d) (w 0xade39e87771322 0x2c3214fc70d053d 0x1314489432b82e6 0x97c4f38b48869b))) (q (q (w 0x1a946418ac30d2e 0x99414944238c3a 0x5cc37387a68527 0x201c31885230ffa) (w 0x201c1a689c088c3 0x201c5208484869b 0x24d42f6834d0c42 0x22dc40a434d88c2)) (q (w 0x291c27082ff0d22 0x17b45da87ad1b0e 0xd344e089350c7a 0xe3403e8182869b) (w 0x109c5f241838906 0x1dc1c68a3b0f5a 0x12142418ccb088a 0xd361a687e088c3))))))) (q (q (q (q (q (q (w 0x17fc63d802f1365 0x30cc15f88148ab3 0x148c3fe81731382 0x1f5c40188070c62) (w 0x14aa1a6c34d100a 0x30743d3452b898a 0x2e821a6c7e1069a 0x16046ec4567999a)) (q (w 0x1e9a2e7c771077e 0x148c3fe849f0dea 0x18c447188071382 0xc942114691869a) (w 0xafc40a869109c2 0x127c3d381730fc2 0xd344718493100a 0x18c429187fd100e))) (q (q (w 0xe841e5434d9382 0xf5c18384bf0c96 0x3945bc88b70a1e 0x13a4320817316fa) (w 0x201c5008814860f 0x148e1c5897c8847 0xe2c409874f17c1 0x70429185990142)) (q (w 0x1a462f78a828a47 0x205421185231009 0x9fc4c944238fc2 0x264a291c1c10846) (w 0x108c0e088510c02 0x67403c8e568da3 0x7d429186d10f5a 0x38470441f58382)))) (q (q (q (w 0x108c0fa8e0b0382 0x12540c140e18fc2 0x1e1c5f188088307 0x246c15281b51cb2) (w 0x180c2ff837b0fc2 0x18bc6c284830bda 0x384405844b1126 0x224c24a834d1022)) (q (w 0x197a0fac34d0896 0x108e0ba850f098a 0x3841358c590459 0x57c03d81ca845b) (w 0x4cc11680b50172 0x1e2c215808b17de 0x125c40381770846 0x38444981f509c2))) (q (q (w 0x2dfa0e5c34d0896 0x2540ef8bdd1bae 0x10b452f826b114e 0x11820fac08102fa) (w 0x125445382a502b6 0x22f415f88050c5e 0x7d43c581750d22 0x1f844098d35100e)) (q (w 0x20440e585b50142 0x27a20adc0e1069a 0x36844b28b451742 0x19040b984c515da) (w 0x1ffc40688070397 0x202c2b1815b0f4e 0xd3440880a11026 0x2ffc57541f581c2))))) (q (q (q (q (w 0x59c06d84f51bb2 0x25945a283f50dc6 0x5cc5ed832b098a 0x28440981f5100e) (w 0x202c3ff880d0ac6 0x20440ad87a701c2 0x17bc29e4167869a 0x7d671586931082)) (q (w 0x14642d187110bc9 0x2044070880b0ffe 0x7d43f0422d869a 0x15e41ad822d1012) (w 0x190c2198dd915d6 0x1b8c27a80db01aa 0x13144b283f5168e 0x20340b98bdb0656))) (q (q (w 0x340ad87a70ffe 0xc9459e88131022 0x59c44988150a02 0x7d6403834d0896) (w 0x1f6c5be8da10e2d 0x5cc57686410396 0x20346e981cb8cbe 0x202c40381670ffe)) (q (w 0x7d40ad87a701c2 0x1ffc40681ca845b 0x201c0b380e11016 0x59e0fa815b0f4e) (w 0x22ea0e5c5ef0ced 0xce432f8bdb05a6 0x7d43ff880d02ce 0x56c3d3880702e6)))) (q (q (q (w 0x259432f4167845a 0x1e9c403817302ce 0x26bc517415b82b6 0x5dc401849b0cda) (w 0xc1c3d3816792ee 0x204c402880d0ffe 0x56c40184690a9a 0x7d6403834d1022)) (q (w 0x56c0b3c1671005 0xb74409422d8f4e 0x20541a688110142 0x1a16ec80702b6) (w 0x205411682dd0a0e 0x1e403815b03ea 0x5cc003801d0a1d 0x7d440a8807045a))) (q (q (w 0xf64331400782b6 0x311200ec4c70a1a 0x20520adc42d00fe 0x11f20fac7e105d2) (w 0x5ec3fe422d8bfa 0x1abc02942dd800e 0x9b42168aa480a7 0x1eb44aa87e0860f)) (q (w 0x25dc00387fd0036 0x28440984c51006 0x176c6d081f48847 0x1b1434683bf08ea) (w 0x2034173833b0846 0x1ff4070880b0ffe 0x12fc26382dd000e 0x204c26281670f4e)))))) (q (q (q (q (q (w 0x2a3c40a41678142 0x1ff40b384e109d2 0x281c5834167800e 0x29c67782630c7e) (w 0x13a440a86290d52 0xb7400387fd09c2 0x98e0b380a11026 0x108e0038a8f0ff9)) (q (w 0x7433380830c95 0x1ffc4068a4b0c82 0x14340508813000e 0x1ff40b3826303ea) (w 0x108a0b3c2dd000e 0x167432e42638a02 0x243445b89e90cce 0x202c13188150c82))) (q (q (w 0x11a440184c501c2 0x204c0038167100a 0x363c4bf42638142 0x25458087ac8847) (w 0x1e2c095826d085a 0x168c569446182e2 0x23e454482b10bca 0x1cdc2b18519182e)) (q (w 0x8345978bd515c2 0x13ac32089e90cce 0x2c3459084c509ca 0x108c3d3846103ea) (w 0x98c270816502d2 0x59c40284691006 0x38440587ff101a 0x1ff4188834d1022)))) (q (q (q (w 0x28440982dd000e 0x2d5434882a4800f 0x38603c82de8143 0x283a003c007100d) (w 0xa414f416787b6 0x7d62f689fc8053 0x7f45c0880f0eb9 0x5a4096812f0256)) (q (w 0x22c0448179124a 0x10fc15e80ce84c7 0x2545c081fd0eba 0xac60b08099012e) (w 0xaf619f85031701 0x22404281450561 0x4f6045813d02f2 0x51627f84f91701))) (q (q (w 0x4f60448e590279 0x164057c0af082d 0x5a41c982390482 0x53c3ae812f002a) (w 0x4f404281791296 0xac60458145012e 0xac416ec13f02c5 0x25c0458179028a)) (q (w 0x14602880ae8563 0x14402c8405016d 0x5a411c8241046a 0x53c3ae812f002a) (w 0x22c0bc82dd1296 0x14604b813d010a 0x2be0bc823508f1 0x2a420a7c4d314c1))))) (q (q (q (q (w 0x2da056c0ad009e 0xac404b80ad015e 0x2e042038411057a 0x22c0bc813d029e) (w 0x25dc3ae405180a2 0x582028c08500a2 0x1440fe812d1cb2 0x53c5c080990112)) (q (w 0x1460458179027a 0x25409d817902c1 0x21402880ed0eba 0x3102028c0891cb2) (w 0x34472282eb0b96 0x94694888e815b 0x14442d88790862 0x2b4045814510d6))) (q (q (w 0x214028885b021a 0x1bd441040ad8112 0x9444784e1015a 0x22c43c814510d6) (w 0x344a028c05110b6 0x3452056c17901e6 0x2224056800705a2 0x223c43c80a31076)) (q (w 0x28e42d886b004a 0x98c09580630eb9 0x22c0a2817902c2 0x18e04280510f6a) (w 0x1d7425a80e715f1 0x2540ae8b8103fa 0x22c0448099012e 0x14604280510f6a)))) (q (q (q (w 0x2240288e5900c5 0xa040a48a3480a3 0x7f43ae8657133a 0x26404b80951702) (w 0x144042808b0112 0x3964028817902d2 0x374444740518112 0xaec0a884d510f2)) (q (w 0x5e446e81fd1042 0x2082031c09700a2 0x223c43c8dd10622 0x1c07387b509aa) (w 0x2b6076885b01d6 0x20ec444893f1831 0x18fc4108a0b0992 0x2a4c51b8891111e))) (q (q (w 0x7fc0568a2b131e 0x5e45c084a300c6 0x57c04c82ff0256 0x1ed4076885b019a) (w 0x18e075800701ce 0x2e4110807f0361 0x2a0412a83e307da 0x208446e830b146e)) (q (w 0x1c02881791ba2 0x223c4eb8adc815b 0x1ed40318879015a 0x3b407380eb10b6) (w 0x25c095805102f2 0x27ac192889080c7 0xb1c4eb84bb111e 0x25c031814b029a))))))))) (q (q (q (q (q (q (q (q (w 0x18e095805102f2 0x2d41f184071701 0x52c0a686b9095e 0x137c012886a815f) (w 0x5e40b18051028a 0x8d405640cd90b6 0x137443c80b5111e 0x2bc0a380cd07c6)) (q (w 0x216c0bc805102c6 0x16c0628878815b 0x28dc35c88210162 0x3ac3da80ad02a2) (w 0x2bc06880ed01ce 0x1440bc806302c6 0xc5454040638256 0x1ed43a280a2815b))) (q (q (w 0x21e426c885b1ba2 0x13840a384af1702 0xb8c003809902ca 0x58404b89d7111e) (w 0x21e2051c1790256 0x39c42d87b51ba2 0x223c051814d01da 0x25c17189d7000e)) (q (w 0x4ac028817902c2 0x25c0b040a380c6 0x5e405188211502 0x21aa04bc0630256) (w 0x292c28640a3919e 0x114c2198a211742 0xb5405185011122 0x138441d8889149e)))) (q (q (q (w 0x223c43c8b8107a6 0x2645c0885b09ba 0x12bc00380d101da 0x52c0b281610976) (w 0x18c04b815111a6 0x14602881790256 0x24c2031c2b51095 0x219204bc4e9112a)) (q (w 0x2b92051c875041e 0x3b40958b370bee 0x2c61ee8bfe815f 0x332a066c03f17a1) (w 0xeb209dc62709ee 0x2f34353413d8712 0x51e00f86c8828b 0x286a0a5c48d14e5))) (q (q (w 0x2d320aec3bf1b2a 0x104c0b0415f89fe 0x9cc6d8416382ca 0x88617f88b68363) (w 0x280a11ac5b90ba9 0xd6c667423981ba 0xa8212ac5790483 0x8241484263809e)) (q (w 0xac616a83cb0503 0x160215ac8b51a61 0xaee1ec841f1862 0x22ca15ec17b113d) (w 0xbac15e8bdf0a3e 0xc1215ec0070622 0x9844f542dd8b8e 0x12ec1ce4261916e))))) (q (q (q (q (w 0xbae51d848a85bf 0x21a2185ca4910d9 0x18bc0a5434d8fce 0x5ec17080528297) (w 0xd8a029c2f30622 0xb863ec8e3f07ba 0x22da1b1c4c70939 0xf8e27480e50aea)) (q (w 0x2a2a1f6c2c91a35 0x2e7c2e187f908ae 0x115a208c51d0c76 0x104e28e8b9f0b86) (w 0x71c003826f1971 0xbfc4224423831e 0x14fc2118457854a 0x18ec304861f0b76))) (q (q (w 0x108e0e380070a3a 0x18ec0e384130749 0x111c00b44618a3a 0x111c1b88352888f) (w 0x11842c4858703fa 0x16a45d486090c3e 0x1474428851d0c76 0x135c01d44478846)) (q (w 0x111c62381a10af2 0x1c6e8851d0d6e 0x16241d241a1838e 0x108c0d0827d03fa) (w 0x147431d84131752 0x1d343d741a1838e 0x31dc69787c0874b 0x147435b863b0b32)))) (q (q (q (w 0x104c0d087a48847 0x29a4208851d0c76 0x18ec20981a10846 0x39020d0c4110a3a) (w 0x684545441185a2 0x104c54541a19aca 0x147431d87e30827 0x6863f688eb0342)) (q (w 0x6860d084131ad1 0xa62209c2d30e11 0x1fb2211c0d105c6 0x17bc63f444783f6) (w 0x7046a7863d0bd6 0x34c440e44618c3e 0x1fa4234cdd101ba 0x27fc00387d10f4a))) (q (q (w 0x182c051844708c2 0x30dc3fd44798c0e 0x11e43a684cf0fc6 0x17bc23089ff000e) (w 0x28c22385eb0d6e 0xb1616286070c16 0x118626a84dd19b1 0x25ea162c2c51485)) (q (w 0x100a1c8c5a90722 0x2bf42e0876706d6 0x110c31d82b90afe 0x1ac4223861f0bfe) (w 0x124c1c58a7f058a 0x2fa42e08a988807 0x29fc2018bb50ece 0x1ac422384930716)))))) (q (q (q (q (q (w 0x8844594403858a 0x206c2748a3f000e 0x111c355882b0c3e 0xb143588403103a) (w 0x166469742219a82 0x100c54c881d08f3 0x111c11087a9093e 0xb1435886ab1056)) (q (w 0x100e07e8ade8443 0x295471d817317b6 0x111c0fd89dd1542 0x187c13b82210d4a) (w 0x1aac3e180a314d6 0x91223eca5b058a 0x186a24bc0d901a6 0x125c08c81130082))) (q (q (w 0x7bc42283030602 0x217c417885b02e6 0xb443208857074a 0x19041688313092f) (w 0x111c0d08d750146 0x1c11082c50d56 0x1d5a23eca5b08fa 0x30dc110449d92ee)) (q (w 0x182c1d2860d000e 0x242c051847d088e 0x18cc30585ed0d56 0x125a1d2c2c508fa) (w 0xe9448580a308d2 0x18343058633000e 0x684110847d0bda 0xb1435886ab088e)))) (q (q (q (w 0x6840fd87fa8343 0x83a0d0c2c50d4a 0xa720fdc0251a62 0x2512110c27b01de) (w 0x10fc10e427b89c6 0xb164f88e0a843b 0x2ab2099c17d0265 0x1a7c3b743a59536)) (q (w 0xe3c54d83b2888f 0x206c012881c88d3 0x125e24987ea88fb 0xd4a25acdd110ad) (w 0x118c62f84b90196 0x135e2638668899f 0x9d616a82750cc9 0x16e226fc4310429))) (q (q (w 0x5c43c683a90b6e 0xf5c544451f82da 0x153657780068a47 0x1fea2d4c247035d) (w 0x139c28645b58a02 0x1364246873a8b6f 0x17064c380068b73 0x34fc3ab812b02c5)) (q (w 0x4744d489af00d6 0x27e22e1c0f50936 0x176e35485cb82f6 0x1fea303c50313f5) (w 0xbcc57a461f8bb6 0x259420e87f90f12 0x37415e46338fda 0x1fcc28a86330dc6))))) (q (q (q (q (w 0x14c3fc46338fda 0x18cc31ec4c50c77 0x1fb43d287e907e2 0x299c09a81fc8caf) (w 0x6bc6608a4d026b 0x5c43c4826d0132 0x16fa32ec4210fda 0x195a32fc7d51662)) (q (w 0x197c0bd87a50cba 0x4d232bc7d10fee 0x2ad40d78a4d0b62 0x5c43c4826d0132) (w 0x4d61c284210fda 0x1abc3fc84c50c66 0x5ec32f87e90cae 0x1f443fb87a507e2))) (q (q (w 0x1eec0fd46578fda 0x1c843b582dc8cbb 0x26e4389870d0ac6 0x34bc28783d7097e) (w 0x6ba32fc8b701ca 0x1e241368099144a 0xbfc32f816d02e2 0x295432e854f116e)) (q (w 0x1f943d286570fd6 0x1fb433d83290fe6 0xfc430f87d10fee 0x5fc2e146578842) (w 0x1fa42a788b705fe 0x19ec52a86570792 0x1fdc3f6861f0fd6 0x14a450b46698fa2)))) (q (q (q (w 0x19b6262864118c6 0x1a4601284310ff2 0x1fdc3f687eb0cd2 0x19a61f8861f0fa2) (w 0x195c334849511a9 0x6ba334c4ff0caf 0x1e240b1826d0256 0x197c17f816d02e2)) (q (w 0x1f9432e854f116e 0x10841f883290fe6 0x19a43f5865709c2 0x1f443fb87ed0c3e) (w 0x170e17f85c28cbb 0x1fa432fc54f116e 0x5fc3e887f70c3e 0x1fac32e87a50d22))) (q (q (w 0x1fb432b84e10cd2 0xf2430f87d10fee 0x125458a465787e2 0x1fdc00687eb070a) (w 0x2c5232ec6570fa2 0x295432f4669870a 0x126c0bf86690fd6 0x1fb433d865d0fd2)) (q (w 0xf2430f87d10fee 0x171c0ca8d248cbb 0xb9c18286c5057a 0xefc4dc87210ed6) (w 0x1fcc3f287130e1a 0x7445b833b0652 0x39469784e90c82 0x1f443fb800d0a9e))))))) (q (q (q (q (q (q (w 0xacc1f145c78c3e 0x12fc4648d1113d6 0x153c32085c70106 0x1fdc19487f3001a) (w 0x1fa2041c61f0fa2 0x8ac3f88b310c66 0xf642728ba11276 0x5ec09a85150a1e)) (q (w 0x13fc3f987e5059a 0x19041f880830fd6 0x195c4f589e9041a 0x1fb432e87a50c3e) (w 0x8ae2468482826b 0x4d631d81350579 0x2bc635891d0ead 0x18f43f440af891a))) (q (q (w 0x20c3f584ff015e 0xfc432b865d0f4a 0x2be09a84bb0fda 0x18ea09ac9d31a7d) (w 0x4d2159c61f116e 0x2fc69441358ea6 0x24ec37584331246 0x74702820d0e0e)) (q (w 0x1fe426289e90626 0x1f94159867f026a 0x166c3f680af0fe6 0xaf205fc61f0b3a) (w 0x13943f28a89059a 0x27a433e8313041a 0x26f2159c61f098a 0xacc1e98d3f025e)))) (q (q (q (w 0x1fb405f80af09c2 0x2fc09a87f8817f 0x14b422c40bf815e 0x1e9406e82390567) (w 0x13144f482bd03c6 0x1fb405781350ff2 0x17fc5b887ef0c3e 0x18ac1c585990ab6)) (q (w 0xb5a05fc0bf0fe2 0x1c5429687190472 0xb5e10681671742 0xb5e16b80dd08b1) (w 0x26bc48e8c2902c9 0xaf416b87a5092a 0x13ac27282af05fe 0x2434189891509c2))) (q (q (w 0x1fe4262864113d2 0x1f9405f817b026a 0x1fb405783290fe6 0x21c433640bf8c3e) (w 0x3450484310ff2 0x112c05f87eb0aae 0x187c3e887f70fda 0x74702893a817f)) (q (w 0x1f943f58a5501ca 0x199c106867b0fe6 0x4d630f86410cc6 0x53c30c8c931a7d) (w 0xb3400383eb02f6 0x16fc28c88f91512 0x1384598891d0fe2 0x1c4c29087350c96))))) (q (q (q (q (w 0x1fdc3f987e51742 0xb1c057861f0fa2 0x123421e846f041a 0xf4216bc0bf0fd2) (w 0x15ec69f87ef09a6 0x2bc09a82d707a6 0x198c33380bf0fd2 0x4d630f86410fda)) (q (w 0x2d7c0b888d90f49 0x8c41b386ff0e96 0x2434287850d1c0a 0x128c272898b1a7e) (w 0x2fc3f480af0fe6 0x1fb43318667041a 0x1432118c61f0c82 0x8c409a8a4b09d6))) (q (q (w 0x6ba09ac61f0fda 0x1e940b8878904da 0x1fb4213836703da 0x1e22118c0bf0fd2) (w 0x1e943ab8171060e 0x34fc0a780f501fe 0x2bc3f6894b0462 0xb5e0bd80bf0fd2)) (q (w 0x5c43d2849b12ad 0x15e42e8842d0f12 0xb1c540866504ae 0x2de4486859905ae) (w 0x190405f87e909d6 0x1fb409a84bb0c3e 0x4bc067875684af 0x34fc2f685ef00d6)))) (q (q (q (w 0x3d41b38c25023a 0x7b624d8d9f03da 0x3b451e85ef019d 0x19bc1778090819f) (w 0x2461e2817b029e 0x17c2bb8bb50fd5 0x24406881190226 0x1d5c183878902e2)) (q (w 0xefc21f812f019e 0x131c3f284bf04ae 0x5ec0f687a50fe6 0x1fa409a84bb0fda) (w 0x1412048c0af017e 0x16c1d78055071a 0x1d5c06888dd0232 0x1cec4d48a2d0462))) (q (q (w 0x24469f842706ce 0x7b43d2861f0cf6 0x1fa409a84bb02f6 0xb7202ac0af017e) (w 0x39404180a90ac6 0xca43f58a55116e 0x1f443fb86410cf6 0x31ac02a40838c3e)) (q (w 0x7b43d28083091a 0x1c3439087730ed6 0x131c0bd82570e26 0x1f9409a84bb097e) (w 0x1fa405787ed0fe6 0x24742674055817e 0x113469f864f09f2 0x1fac21e848d193e)))))) (q (q (q (q (q (w 0x1fe42a788f50c22 0x2bc05f80550fd2 0x28ca02ac7d10fee 0x3742f085df0a4e) (w 0x24606e86e28107 0x1a054ca290e61 0x22bc59740af838e 0x14a43f181751642)) (q (w 0x10c43f987e500aa 0x1e92067c0250ff2 0x15424d87e302e6 0xffc28987ec825f) (w 0x1f9415b88e107ee 0x6c209ac67b0fe6 0xdf4346893b0c8a 0x26ec71f8195026a))) (q (q (w 0x1464480857d0af6 0x1fcc3f287f10b7e 0x1e9209ac2d10fde 0x40400341c781ea) (w 0x8c63f182d10203 0x95e2d78cad0d29 0x124c54685ed12b5 0xb5e2808d3c856f)) (q (w 0x7dc5848659180d 0x63c1378ce103f2 0xccc17f8291051a 0xb4431083c50342) (w 0x1f443f187f9056e 0x182c21e8c9301a2 0x5cc0e341f9891e 0x123c21e8c9303f2)))) (q (q (q (w 0x71e3e887e30c16 0xb440e389670fd1 0xadc3fd87d10fc6 0x188453841c78ff2) (w 0x11bc0e38497000e 0x7e624c89a8838f 0x10a40d7426f8202 0x1f9435d805f0f12)) (q (w 0x22c0bc80b2835f 0x144c20c80a50f12 0x1f9412381af1b2a 0xfc1e283d30fe6) (w 0xce4059c05b020a 0x1f443f182d102e6 0x3b43ab81130232 0x5cc0fc80d101fe))) (q (q (w 0x7e20d7c7d10fc6 0x1fac0d787a501ea 0x6be0e387f904de 0x7e60868de314c9) (w 0x7e43d28383143d 0x1fe4137c4c50fa2 0x1faa15bc1af0fd2 0x3cc00342dd83f6)) (q (w 0xf161688a4e85df 0xb72079c0f3000e 0x6bc3f482b701a2 0x131407941af838e) (w 0x3443e887e30ff2 0x13e469f40f39312 0x19a469f41c797ce 0x120c1c98c4a856f))))) (q (q (q (q (w 0x1c66a8d3f09fe 0x1e940d787f91ba2 0x18843e887e301e6 0x18840e381888727) (w 0xe4c3f481af087a 0x71e56480068313 0x34416e833f0fd1 0x5ac09c81688727)) (q (w 0x3b43ab809d064a 0xe4c69f850301fe 0x4e606882dd0fd2 0xc0450683631a5d) (w 0x1fec08088451aee 0x1fac16e87e90272 0x3440d087f10fca 0x4e63e887e302e6))) (q (q (w 0x4e423784970311 0x6bc3fc80f30f4a 0x4e666a82b681e7 0x5a60d784930c42) (w 0x2fa20c4c4ff1a7d 0x27bc3d243938932 0x13843e887e300d6 0x101c2058499076a)) (q (w 0x102c25d8393093a 0x6bc2578d3f080e 0x119c2fa86388727 0xa321e8c4990c16) (w 0xce41138a0d160a 0x12fc28743e38666 0x3cc1c983d087d7 0xe0e1c180068727)))) (q (q (q (w 0x1fe41c9826f0fd1 0x11e420b426f81e6 0xe245fa84210ff6 0x28f43ab8d3f013a) (w 0x6bc24c8c6b043a 0x3cc0b487eb04de 0x13143f4860b0976 0x127c08e43938ff2)) (q (w 0x1e240b6807d0f4a 0x1f8c0b987a502ea 0x19aa1e8c0f30fa2 0x194c34e44078af6) (w 0x143c19088c314aa 0x287c30682770846 0x188c3d287d105ba 0x1fa4305821c85bb))) (q (q (w 0x1fa2211c1f905ba 0x7e4211849905ba 0xb1464141f99a7e 0x29542d686a50842) (w 0xe4c1e881f90a1e 0x6bc079816904de 0x1a9464140f38ff2 0x21c04a875682d3)) (q (w 0xbf4109821f149a 0x2a8c095812d1502 0x21e045814d02aa 0x4b40a886b902c1) (w 0x1d5c04a80b50526 0x2fbc04380ff01da 0xc9434b40878116 0x2284038885e8117)))))))) (q (q (q (q (q (q (w 0x4a609486ca812b 0xce460c82011c49 0x1a0a6c2cf0742 0x69c003415185ea) (w 0x66e0cd800682c3 0x1a0d3c29b000d 0x22cc00341af8552 0x84e14c800683f3)) (q (w 0x1a07dc0fb000d 0xa54003426f853a 0x3f607e8006852b 0x1a075c0eb000d) (w 0x3dc00340ef81de 0xa66306800681ef 0x1a14dc613000d 0x185c003429d8c32))) (q (q (w 0x9de13b80068553 0x1a0d1c1a3000d 0x6ac00341a98352 0x6b614181ac8357) (w 0x1a0d9c2830365 0x2b1c00342c585f2 0xbd64ee800685bb 0x1a171c2e3000d)) (q (w 0x246400342f994f2 0xe4e518800685fb 0x1a1d0caa9000d 0x2b9c00343d1954e) (w 0x10a640c80068847 0x1a23ccb25000d 0x2bdc003449792a2 0x133e6258006893b)))) (q (q (q (w 0x1a27fc7c5000d 0x1b1c00345058fa6 0x16be1418c7a8a4f 0x1a2e3c843000d) (w 0xa5c003460d908e 0xeee1dd8006852f 0x1a309c2831979 0x385400346179c76)) (q (w 0xd061a080068c33 0x1a319c6ad000d 0x386c003463b9116 0x192e46b80068c7b) (w 0x33fa32bc9ed000d 0x2f0c00346598506 0x6f614181bc8cbb 0x1a32fc9b7000d))) (q (q (w 0x209c003466d931a 0xd614180348cdf 0x1a33ec99f000d 0xa0c172467f926e) (w 0x1566141855885cb 0x1a348c849000d 0x88400341f583ea 0x40e08180068443)) (q (w 0x21a003c403000d 0x26545e440878506 0x178c519428386c2 0x8400f836188aa) (w 0x10ec06186d68807 0x218c0d0885c8187 0x37c5b682908877 0x10ec012886c81bf))))) (q (q (q (q (w 0x1a7e511893a8877 0x120a209c2cb0825 0x31ac4f146ad8a02 0x1ade0a588588d63) (w 0x83a35cc7e71105 0x17dc0d3420f804a 0x125408e41a78bce 0x39c1e1406b80d6)) (q (w 0xb1c3d045f781e2 0x86e10d81ac8d8f 0x1b4616884db10e9 0x199c60c83df0b01) (w 0x2de449d458185a2 0x1b5e0d185408da7 0xee61dc8bff1bb1 0xeda36dc4c510d1))) (q (q (w 0xf841bc46dd8812 0x2b345cc803104be 0x17bc4a08b2b1866 0x31dc52e89b10102) (w 0x21cc31181a112e2 0x113c49343798fd6 0xf1626283c505a2 0x5fc18c89a10fd5)) (q (w 0x9a4542417f903a 0x106469643e1903a 0x13841d485d50f26 0xf8443483190d32) (w 0x1ec440e86a904d2 0x15120bfc7eb02fe 0x1b4440e431981ea 0xf862ee86648753)))) (q (q (q (w 0x113e3998077156d 0xecc1f2840506e5 0x126c1b686150a7a 0x1ccc03b843f0bfe) (w 0x31e218cc319089e 0xdb403c802d0ab2 0xf041b4839687cb 0x1b465180148783)) (q (w 0x10fc2d783571576 0x118c5298a3d0bfe 0x1332202c36d0c2a 0xdcc2d783570842) (w 0x4f2227c36d0882 0x26b209ec0150842 0xeb4216801902e2 0x3b41aa87810f06))) (q (q (w 0xc642278c7901a2 0x1364269813d0976 0x1b72231c36d080a 0x1014269846307ca) (w 0x19741e343e586da 0x8742ff8373027a 0x185408089a918f2 0x4f61b683e50cde)) (q (w 0x14521f2c10107e5 0x40433e4405825e 0x4be097813c88c7 0x4bc289833f14a9) (w 0x4be09e848d0832 0x2f44d9821b0a79 0xdb430a812f0812 0x1702097c421084e)))))) (q (q (q (q (w 0x102400a801706ae 0x4bc2318421084e 0x4f41b684050976 0xe7c682412f8832) (w 0x207210dc12f027a 0x1ea21cfc4e91b12 0x144c0b683470a3e 0x19ec2108419073e)) (q (w 0x190460c85c50b92 0xc642bc83cb058e 0x68c09e848d0436 0xac41b14347825e) (w 0x34740b880d10f32 0x13a469784bb0a26 0x3324340439f939a 0x34941cf879302e2))) (q (q (w 0x344158439f8bf2 0x134c1b18d1d080b 0x1ec43db89cd1a5e 0x14f405e8d25073e) (w 0x123418c8615068e 0x1084213842d0832 0x1264031821b06da 0x4bc0d1818f027a)) (q (w 0x390406882de80c7 0xdb416887590437 0x86e10d829085bf 0xe21a3ca2b15f9) (w 0x134c1a340398d52 0x86c163803915fa 0x63c210842705be 0x18c01d812f0346)))) (q (q (q (w 0x17240ef40398896 0xeac01c854100c7 0xe609e836d025e 0x1e4a1cfcaab0f7d) (w 0xe7c03887b102e2 0x1b5c088853c88c7 0xdb430a85851c1e 0x13a419f88ac8223)) (q (w 0x12ec08888751bd6 0x109c20c85150a26 0xe4231812f0842 0xc6409e848d085a) (w 0x110421f83728073 0x3840df87828223 0x1d6440f8269134e 0xdce06883f2825f))) (q (q (w 0x35f41d5836d025e 0x44401c834d1106 0x4f424684270842 0x68c03186d687e7) (w 0x4f41d5836d07e6 0x44401c87ec80c7 0xe721f9c4270842 0x18c266c4d301da)) (q (w 0x44401c8d7d07e6 0x4ba01cc4270842 0xe7407f878300da 0x220c1b984d3099a) (w 0x4f41b6848d069a 0x6387ca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,954845043612090420),(4,548888),(6,66527433515093),(9,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(14,563017030140936269),(17,4686036001857030864941),(18,16979255381),(20,262470492258846274375257702421),(24,118760477499525),(25,990895282853200005),(26,92370050850869),(28,125908377280633),(29,139649050722388),(35,151043193563002863555249766407),(36,468430992672219143),(38,3911029531088892821543),(40,1026901538876981348),(41,2072769),(42,1581224),(43,1107994922492248199),(49,69219083806223985728757856),(50,95119098388615),(51,15503335559),(53,968361891083747463),(55,6198795139783477764230),(56,139102516093015),(57,8043699247229109936261),(59,116008745582729),(65,454917993894682649),(67,544758000260230664915667525685),(69,140754603131099),(72,262471096758649569836190138393),(74,558512881428783188),(75,2576175536713881281387383289954380),(80,1108011415368089769),(81,138552828133500),(83,1148553159809441964),(84,2535536436872205600239108391141408),(86,12953575613),(87,15504023604),(88,490947339595644932),(89,279059457624647098536710172430395825643529),(94,124809201172684),(95,12953387093),(97,28110698524368806397255684),(98,436884899660726280),(102,4981071301650388500484),(103,415984427006397291081123897377),(107,50583239565331),(111,46733271146501),(112,125905893924997),(114,572025878663061551),(116,626468994877572400713564594212),(117,10000425012),(119,117107988783156),(121,138555176583265),(123,84122639835188),(124,959350843269759072),(125,117108257234996),(126,10000310324),(128,14295408692),(129,990909030103818292),(132,932354537024651418),(136,117112150016204),(146,876630),(148,145691330953243),(152,14698053779),(153,936832844864520327),(154,2843658110476627348137289390985422755347210272),(156,1108004270019018920),(157,140202431152343),(158,15369699541),(162,262473817284528615862038634516),(163,2435136860812551987206),(165,16980304085),(166,562985691106353184),(167,986405429000274068),(168,12684992564),(171,1004423675800354956),(173,1031441425945141393),(174,67798659881706363680014104443079622673),(175,118211594543302),(176,95118829854772),(177,113812205469850),(179,68727664648261),(180,140204444344510),(191,140202094542912),(193,122060220342417),(195,1121517267924459668),(196,1004422578101125288),(197,436884902009765913),(198,5704802357),(203,1062970472298815621),(204,1315106069726666756),(205,95119098552372),(208,2040039),(209,125905424130100),(211,135800693096500),(212,125905692565556),(213,125905155432500),(214,774711505958502453),(215,11610923060),(216,549493036447866899),(217,1026915284114505781),(219,161631296610310),(221,127006345150599),(222,1139537709519003701),(227,16711663668),(229,9335178530961013309619),(230,140752992198832),(231,1099004218328096973),(232,76774685607772647488364680),(236,14899576977),(241,127008023134361),(243,2515281263461055152098503842873376),(245,2150158271677774314969489882955825),(246,8117526772413805887641),(247,563017030409134125),(248,4649056922773817245740),(250,14161182772),(252,16510337076),(253,53332153114644),(254,12483674284),(257,292768063928246304),(263,8322211925),(265,1098981675118002228),(266,38388006931717495716503634),(267,122060555886739),(269,69218862431737565772423204),(270,1098998720098902164),(272,9002970478055991173172),(277,122060220833990),(278,631415012194254306317853589671),(279,13540410107939457957927),(280,7859177758897701101629),(282,77380624437267988963786926),(284,414377898519330841),(285,14899601568),(287,69826371084375),(288,129757740572709),(289,140204712845519),(290,144294180267732053650733324577071138226180),(298,125901396811813),(299,77380661420849021664755887),(302,14698602694),(304,58337164770965571198763100),(305,12751806599),(311,9002857882567748780084),(314,563017027187785773),(315,1466420),(316,141304223694912),(317,53332421566486),(320,490925348289355796),(321,454910295165534213),(322,1031445275242340500),(323,9335151509363248554045),(324,37782916828106975730901013),(329,12483698833),(330,103365100077108),(331,135802303840308),(332,16712114228),(333,16980549684),(334,16443416628),(335,262470492258846274375257702404),(336,1556646),(340,16443547700),(342,140202632470741),(344,572025875709927444),(345,4021845122214286106644),(346,4686035998007800537113),(347,981903480452645032),(348,127008761372807),(349,4021840612566875078672),(350,1581108),(351,4686035998007800537120),(352,140204712976574),(353,127003392000132),(354,16980090932),(363,1153061708849930412),(366,136901815468084),(367,69218862431737566107967524),(368,802221719300356454291347898377),(369,12685000756),(370,864759856120029237),(371,463922444504342535),(372,140200685936800),(373,9076798003243573199052),(374,4685945929314459148375),(375,10268876852),(376,1148557009710751933),(378,135256305991732),(379,71335109796399012845584558),(380,135802303586356),(382,2089012),(387,106113610686599),(388,1139528367764471929),(389,1139537163924217958),(390,140200686117036),(391,1107991623152033961),(393,563017030140862524),(395,468430990323638319),(396,15369674905),(398,9371981942711529709673),(399,140202632241312),(401,8275485590898055752009130818682912),(403,1148555360443424943),(405,4612122914325856264217),(407,122057469034656),(408,563017027993190445),(410,572024227247915055),(413,51682885181459),(415,17114554581),(416,1031432078149976116),(419,77077138513694227227476032),(420,80273342496835),(422,139102583201888),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(431,414377898989232148),(432,3136252766444759228436),(433,2576175538225075449395465035399212),(434,1459221259950268420),(436,134155922612429),(443,1099004218327990381),(444,117658012811350),(448,1468220762757849094),(449,16711319604),(456,127008023109798),(457,1098976177224319028),(458,1139528367697231896),(459,1035945575865442438),(460,936844940499099784),(462,1031445275242807444),(463,9297843639466133823521),(464,16510214196),(466,9076838540038333137031),(467,15973802150),(468,66801047699544089108652085),(476,37782621621646203585658884),(477,16979796020),(479,15053020595190753755202),(480,9003042549946432151686),(481,112709740839044),(482,8449171789044414685237),(483,113809252466820),(485,69827377856572),(486,120406322233476),(487,382843355748802585),(488,1031422181135917108),(491,53332622811168),(496,68726724984883),(497,17614096554156082120668584334258864148),(499,14429765779),(500,29139474259987),(501,563003286044237856),(502,382841706414252057),(509,1035953266741813344),(510,38387453479846891496267846),(512,140204712665257),(513,3136185197056112009221),(514,671106171855609901),(515,563005484933161020),(516,14631444613),(520,563000535318700068),(521,15089999660526313381934),(529,14429610036),(532,73752887513523093794529332),(540,14295441541),(541,9335088446873300566118),(547,77078356174465470442488028),(548,69826370871355),(550,1139531666433941652),(551,69219046912736390414368821),(555,74355505510193218942574617),(560,1139532215988371540),(561,529902717722496021592265203745),(562,990910679573102740),(564,9076838540038333038727),(566,1148557009912430812),(571,127008962699471),(572,1098981674178478132),(574,1139528367697559616),(575,14499438108649850052614),(576,139102986444974),(577,122060287959238),(580,140202229817479),(587,117109935161396),(590,120960709206068),(596,8486529200182671515712),(601,38387896273771601955930159),(602,529902414494705247877689942041),(603,628938224498878040071654744200),(615,92368977051700),(616,468430991934496847),(619,4612235513113774497852),(623,38388006931717495716503637),(633,1126003273486450751),(634,311992929939422362203222278210),(639,15369347124),(642,140204712960052),(645,10847153946333620658246),(648,125908847075475),(653,1892524),(657,21103746035596512830072232725184872480),(658,37782953708079925550268453),(659,117108324327476),(660,563016479982411861),(661,563003285574426692),(663,37480611406062145702838309),(665,16980582615),(667,572010484829118496),(669,1031448573777354885),(672,129757741613220),(675,92367500337239),(678,140204712845364),(679,756672915240050772),(683,139102583947432),(688,140203236311206),(690,9076599816266760175710),(691,170161456398450072011649760244226828288065),(694,972895726811005060),(696,891792999561855078),(697,554003234286264358),(698,3910998008641085620268),(699,15089828501747556081668),(703,135255434215631),(704,110016861820443816769265708),(705,9335034403677772824780),(714,138003206561990),(715,9445868003702574022853),(720,14610384306913283522592),(721,36573806527539157284364295),(722,1648386740299874350),(724,936841091268878385),(729,391830761445163027),(730,122609976279166),(731,436899747228942415),(732,118211795853459),(735,1035953269896061033),(736,959382182504931380),(737,8043739775227709825087),(739,125905423990836),(741,2097345),(743,8275532635339926829490472726577196),(745,8486529178192438960152),(749,2089153),(763,112710210723974),(771,1148531717184946321),(774,117109330845748),(777,684599925623136277),(779,684629065969598488),(780,15503532084),(781,2150185501824687082370019671310342),(783,12953387134),(793,140199410892852),(797,12617670708),(798,125906699231284),(805,135802303709236),(808,309515236361441714717917298764),(810,1148553160883421371),(811,95668518723636),(812,73753182891143741591322677),(814,125909249073204),(815,959370086669557812),(820,14497276111),(822,9408965511654300860468),(824,7674624745369370722440),(825,9335178535360335151292),(826,1153060608667254972),(828,382838957232504857),(831,1148557008368713780),(838,262474421489161483201370275844),(840,1098971227744149556),(841,1859774),(843,1153061708849963198),(845,125355601207437),(847,170158797841034071738532315251632666689580),(849,1040424431178752087),(851,262473817100029646079260827668),(854,140202229817542),(856,74961518356394068535197816),(858,1751936540138848260),(859,139102650105940),(860,68177841881175),(861,1787965337157812228),(862,17114833125),(863,1751958533056086060),(864,1823994134176776196),(865,3318039),(866,1842008532686258180),(867,12953452605),(868,2435051291319650533380),(870,3252489),(871,3318025),(873,172883715272948064964789656042571206852640),(874,3350799),(876,3252501),(877,963839045975851093),(879,869299193499730080),(880,1010196854899879905402200621122),(881,262471096758649569834780794900),(882,139104663568468),(884,3219739),(887,3219749),(888,3252517),(890,4612122919273994133529),(892,3252519),(894,3350823),(895,1769972931565568044),(896,1787960941393371154),(897,1783483730447679532),(898,441403896880578610),(899,1819512527466643500),(900,1842030525603495980),(902,14352044320389790793794),(905,14499618272979467206722),(910,3350845),(911,114905475432480),(913,1002751381052680664796064972806),(914,140204712829133),(915,88255274419400942188396548),(916,563003284902903825),(918,68726724976693),(919,3318085),(923,3252551),(924,3318087),(926,14942340130748496445506),(927,2150158273189152981948456065581074),(928,14610298737421724516418),(929,222855202075917003446466691076),(931,7896071221203576725568),(936,67294743390343628106073905321132367893),(937,16980222145),(938,80273342496875),(939,92368775725188),(940,8449491560009778503700),(941,17114800372),(942,1026900988382969956),(944,29140346839060),(946,954843394345042004),(947,864771401797632064),(954,1134987379439861884),(957,1143994578694602878),(958,963850593599782998),(959,1035908187637710950),(960,684627416702812184),(961,80273342496864),(963,544992186539229222),(967,544996034964398118),(973,21103644618587364169443821749264351238),(977,544992186538844167),(995,1148555358832640172),(996,122609573044256),(997,140754603188429),(998,1139540462057037993),(999,14429618323),(1000,2040001),(1004,544994935452770340),(1005,68726255427661),(1006,118761685827750),(1007,1148557009576771804),(1018,1012666085185398941849200246788),(1024,2150098844208105591415719610859524),(1042,269902968640626434002379194434),(1048,1117012568181407864),(1050,140204176105638),(1052,140204712960188),(1054,50583239294995),(1056,17114218668),(1058,4612122903329531928601),(1062,1116972980930379896),(1064,15503999111),(1072,963886879765110888),(1080,69827377619015),(1087,140202632290476),(1098,572025877991931983),(1105,175654130839355399),(1111,463924093772251215),(1112,1139548160517644462),(1115,69827377741886),(1116,51682885672982),(1119,1148536666665402575),(1120,563003286044123168),(1122,122106193731489567527501856),(1123,15503843494),(1125,51682885394454),(1126,116004785676310),(1128,1148539965267435730),(1133,1067469668241670228),(1134,12953575596),(1135,118760209064072),(1136,495453140528439366),(1138,977386680309416000),(1139,119307280253012),(1140,119305065365528),(1143,382845004546236437),(1144,113260906021007),(1145,1148557009576755388),(1147,1139547059529613432),(1148,98531513050719486512644174),(1149,119307280056404),(1150,968358042323173508),(1151,2089126),(1152,544994935452770372),(1153,2089138),(1154,1139544861513105604),(1155,127008962699430),(1156,1148554259388268664),(1158,69827377872990),(1159,118210855846020),(1160,1139529467276443853),(1162,69827377872958),(1163,1148553159339819206),(1166,122060287959175),(1167,135252883652780),(1168,14496768136),(1170,104463940657294),(1171,563003285440069692),(1172,12819243173),(1173,140204713083100),(1174,9298194966416557285481),(1175,139103590695117),(1180,32989308690452),(1181,262470492037476332793191841836),(1182,1148557008570138820),(1185,2576168108166656024956687278940204),(1187,6494042131851214160008),(1188,1121514514514231428),(1189,990909028627644563),(1190,38388006918186353922916405),(1191,105015374389413),(1193,12752068743),(1194,12953395335),(1196,247613700556247612757293187076),(1197,140202229817554),(1198,118761551667336),(1199,563004935110320213),(1200,14942245541958624911366),(1201,1139529467276443796),(1202,563003285440143392),(1203,572025878663045180),(1204,8412688191692588777604),(1206,105015844151461),(1207,140754468577468),(1209,1108004270019068039),(1210,14094074003),(1211,1745043),(1213,130857387475110),(1215,122060220809369),(1217,11678351515),(1218,16510361778),(1224,906210194384796718875747663942),(1228,1144045712428294318),(1229,1010197459362812227416389943362),(1233,792726454156722311),(1234,936857587298902149),(1235,106114214838408),(1237,38387896237737305700835372),(1239,118757994471557),(1241,125909249728676),(1242,139104933036245),(1244,274854729019115366590001463342),(1245,31435871794158843229233184),(1247,3837386691973973352455),(1249,3837386693622905561120),(1250,9335092953771664892092),(1251,9335151509363718848605),(1252,32040223973969267557703684),(1253,4095636594410358423596),(1254,572010485164728400),(1255,572010484829143110),(1256,122057334784016),(1257,16980336855),(1258,17114833085),(1259,16980091054),(1260,1182081070102621328855738443689696616910258208),(1261,67792777977970753722514664202713972768),(1263,1153060608197492910),(1264,77379296154583495754104856),(1266,139654687866964),(1267,140751247114413),(1268,69827377856604),(1269,69827377725500),(1273,936862533289246865),(1274,4665518774787688751439276456067204),(1275,562985691106377760),(1282,572010484829044787),(1284,572010484829167686),(1285,4612100396326712680473),(1286,292763115857379348),(1289,81919790981188),(1290,562985690569318417),(1292,121510330744965),(1293,436900846203306001),(1294,9003033546046249164948),(1296,563009333223923732),(1297,563007134804615245),(1299,141303955308668),(1300,68725852823612),(1301,140202498285778),(1305,382835108740366361),(1308,4685909895017532907553),(1309,119861197504711),(1311,4612122915425703338009),(1314,140202162323609),(1317,69827377635407),(1318,7674638263316085088398),(1320,436884902144081945),(1322,1144031964371361887),(1323,9224480056518695886995),(1324,9408956501705730130040),(1329,139103120875733),(1330,14496768148),(1334,14905541226988472623148),(1335,68725584339012),(1338,9002984003701568995476),(1339,112711687209105),(1341,1139544861982810300),(1342,1108004270018969747),(1343,118761685827731),(1344,12953559214),(1347,140203236565161),(1348,314470321470415540720478142508),(1349,16711983320),(1354,15503605935),(1355,140200686010534),(1358,9408839378975272992903),(1360,15503605895),(1361,1139531663681945745),(1367,2089209),(1368,572025878663061566),(1369,572013783364026447),(1372,6494006103054195196039),(1373,134155788370125),(1375,140752857964720),(1376,1581222),(1378,9445881521099733975212),(1383,1076480171736342663),(1384,64986330637898063820193927),(1386,88255422209552704338296836),(1387,382843355748802580),(1388,846779545021481100),(1389,1148555359436914878),(1393,9150346260715983110264),(1396,3173137230899041058820),(1398,572010485097603104),(1400,9408979014198187532320),(1401,1026918033095172228),(1402,139101174464657),(1405,1117015317564457080),(1406,981897982156210240),(1408,936845490254913669),(1409,130857723101233),(1412,15369609380),(1414,563003285440167968),(1415,16912310332),(1417,8389484636),(1419,68725651243067),(1420,9150521906049252991096),(1421,69827176046639),(1422,563009331411722260),(1424,68725181653069),(1425,81915763957768),(1427,1153061705292939440),(1429,8486475169086804394118),(1431,32039854998555396720312336),(1433,436862909092601864),(1434,25390246427772384673071110),(1437,140204712960213),(1438,1148557008100319422),(1439,32038858743756181790359570),(1441,3579091739246523310141),(1442,563000535318634528),(1443,68725651284027),(1445,9445701345220748083264),(1446,122060220809414),(1447,136348636741648),(1449,3837386691975785865248),(1456,168797668150216573936684183442075429158916),(1457,887255859863134228),(1459,69825297129531),(1460,232759024658543935502294384661),(1461,141295700901952),(1464,130857387729111),(1465,140203236540631),(1466,1116972981131706488),(1467,108864805675144),(1469,414377896640176147),(1470,572025876515348512),(1471,108312969494662),(1474,84122639843412),(1475,15503909077),(1479,4612176961917619044372),(1480,572024229395554366),(1481,69826370846779),(1482,123314344747336099095494722),(1488,269902968788186869195566759980),(1496,140203236507863),(1497,9408947493957323702462),(1498,118761685926023),(1499,15089733919008555704326),(1500,21103644601263457654040081686669410348),(1501,50583642480708),(1502,9335151509363248971948),(1504,932341890627543176),(1506,136354073288824),(1507,113809185407112),(1513,122408425186410819356295234),(1514,119688342092277903713206338),(1515,1148555359906676908),(1517,563003286044188704),(1518,569517103277352646072343863432),(1519,12953534641),(1520,1040453574143295654),(1523,1108004270019068111),(1524,118761216065669),(1526,103912238317660),(1528,140202699489448),(1538,468430992672694351),(1543,135805055565988),(1544,130300517253180),(1546,1148553160413692102),(1547,454914145603756037),(1548,563017030878896181),(1551,16711876801),(1552,1035950524204638342),(1553,756688859836784772),(1563,4686035998007666155573),(1569,92369245610118),(1574,16980582646),(1580,1035925232349929606),(1581,32947139744644019507281964),(1583,9003002018649834406021),(1584,9187469459386929922181),(1585,563017029469773901),(1587,436884899660742676),(1589,120960776315013),(1592,140202162692249),(1598,569517103277352646072947966097),(1600,9335178535360133562461),(1601,140754602811582),(1603,127008962683044),(1604,129757741752484),(1605,16845365342),(1608,1139532215585603648),(1611,139103590695076),(1612,88255274473445787856699396),(1616,869298093988085913),(1624,1099005318040944804),(1626,130857387614374),(1628,562985691106394148),(1629,923334691372802184),(1631,140754602811568),(1633,936862535100989575),(1634,140204712845487),(1635,9335151498367663227076),(1642,135254628827351),(1645,16510140563),(1646,16711852185),(1647,69825498636355),(1648,118210252128422),(1649,140204712960220),(1652,139104932790487),(1654,108312634007700),(1656,382835107532316694),(1659,127006345150630),(1664,292766964148019217),(1665,10847153946333888954374),(1669,981897982155882520),(1670,2576128491667288936085707345477676),(1672,563017029805056045),(1673,87971199090833),(1675,563000534513369133),(1677,382838957635182617),(1678,1022438075987951764),(1679,959359089606967428),(1681,563009333223759925),(1682,68723436593188),(1683,123615875086315979421130761),(1684,563003285440184340),(1687,572025879535558743),(1689,1433766),(1690,1433769),(1693,96768365756551),(1695,119860593524904),(1696,2040021),(1697,3468379737510098706453),(1700,1116976830227726456),(1712,4685909894469454929945),(1713,15503556774),(1714,2072825),(1719,130855843766437),(1720,3910970977696532979718),(1723,572010485164728352),(1726,119860593524832),(1729,1139532215585275928),(1730,122060287959250),(1736,262472305979671137239970709570),(1738,119687567288493311217205314),(1739,1648378493358686257),(1744,572024229798355023),(1746,626471413061253009550160543838),(1749,382835107062530056),(1753,10738671749),(1755,1359935),(1761,3874271165776117669908),(1763,1315079681447600149),(1765,68726724984891),(1766,15089914069593136472110),(1768,4612122914324849532953),(1769,436884902143983641),(1775,8707894634869595381927),(1776,37480611406061045989883948),(1780,68726725025851),(1781,1135026966690889852),(1782,454899300049461268),(1783,1842007436194955310),(1797,17114325164),(1799,139103590449316),(1800,68726725247027),(1807,1319609671501783044),(1809,1099008066954502340),(1813,125907236135081),(1815,14905446628856040955950),(1820,140754602934444),(1823,468430992873914404),(1824,563000534983155748),(1825,37782953708079374922121269),(1832,144128933447737351),(1836,1564844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2671181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4be1b681010681 0xf1c1a0c06d1985 0x3fc07683c686e7 0xf961b680390682) (w 0x207c13486a90ba9 0x22142d68d2307e7 0xf941ce84bb13d2 0x2c242a08d7d0af2)) (q (w 0xd34441803906da 0x4f40978063091a 0x16b416f83f287cb 0x12341a688830072) (w 0xf940c7813d025e 0x133627981fc87e7 0x18042cc85b1122a 0x15e429e85d10bf2))) (q (q (w 0x3b41ce84bb13d2 0xb7c163881f04d2 0x220c30a88850436 0x4bc715848d069a) (w 0xd041e3818f027a 0xf940d2836d0072 0x1aa455f43f387e6 0xc3c17b44f384d2)) (q (w 0x180416f881f04d2 0x2aec1b485870be6 0xf940c783f31afa 0xe430a8063025e) (w 0x4f4246834d1106 0x14ec22781a280c7 0x17fc21f89b31576 0xaaa031c61500c6)))) (q (q (q (w 0x1fb2097c3b1009e 0x27c0fe406380c6 0x16b428184170caa 0x16240d48540813f) (w 0x2b142dd869c8557 0xbde3fd8bf11c16 0x113a187c5f31765 0x30442a04369887e)) (q (w 0xdb416f82d1031e 0x1c43df845b0976 0xc6409e848d0f62 0x1aa427989e087cb) (w 0x9a418c867b09a6 0x143c0b6826087e7 0x9a41f987c109d2 0x1c43df83e50f52))) (q (q (w 0x4f424683190f62 0x199a130c4bb00c6 0xf9613486410d8e 0x143c0b68c7d073d) (w 0xf9443a84e90d46 0x303c05043e584d2 0x112c1f2803b11ba 0xe409e848d0632)) (q (w 0x2861b68e2b00c6 0x9a433582c7164d 0x134c6f543e58d52 0x175c65f857907ca) (w 0xe405086a909e6 0x1f32050c2690976 0x28601c80a10b0a 0x74c12989990761))))) (q (q (q (q (w 0x74e35985d70b9a 0x2f21f2cddf0545 0xf942e885ad09b2 0x18040e98e0b09a6) (w 0x14f471185410be6 0xdb471580390c2a 0x4f424c80a109b6 0xd044bb877483a7)) (q (w 0x18fc25886631bd6 0xb7c57e43e58976 0x295c1b984d31bd6 0x63c1f285390c2a) (w 0x15e42c381a508b6 0xe426d80a103a6 0x20aa1f2c36d027a 0xec4f488751ac2))) (q (q (w 0x123422583e50c52 0x136c130813d0976 0x74c2bc80a100c6 0x4fc0a181088143) (w 0xd6403c803d0762 0x2f2084c34112ee 0x117c72c810909a6 0x74c2c380a11366)) (q (w 0xe409e836d1c56 0x16b42818bd68143 0x17e4084c4d3017a 0x4fe25d89e90ff6) (w 0x134c4bb807306b1 0x5b41cf826d060e 0x13a46b0850f1056 0x42445641438976)))) (q (q (q (w 0x123409f88750286 0x15e42c487a50bf2 0x2c2470789b30a82 0xc64050806306da) (w 0x23741514109827a 0x17cc3008c590d66 0x4fe29e85d10b9a 0x13a45e384630a1d)) (q (w 0x4fc2bc89e910ea 0xd430a8387081a 0x6b401783b1001e 0x284246803906da) (w 0xec25d84990632 0x4f4031844b0212 0x28408481ad1432 0x15e433187f8806b))) (q (q (w 0x1a74187863f0a7a 0x134c009840d0816 0xf0401a8e0b0c52 0x6b4007802f0762) (w 0xe4246836d0c2a 0x284084813d0976 0x4fe34782a4806b 0x180409f89850d65)) (q (w 0x35bc29e85d70be6 0x185401a85890422 0x4f424c803906da 0x4f424683090212) (w 0x133434340358142 0x17342fc82370b32 0x15e4163853d0bae 0x12ec32089e90cce)))))) (q (q (q (q (q (w 0x15e45f640a18ff2 0xec456854108f2 0x1acc15584bb0142 0x4262cc8b028143) (w 0x171c13b83090141 0x123430a844b057a 0x4f422f80390932 0x1dd2050c36d006a)) (q (w 0x37ac4bb809f00ae 0x197431f84b10cc6 0x116c25d86150cda 0xaac7058277027a) (w 0x2cec01a862906da 0x161c2bc80390142 0x74e2fc82f68287 0xaac314867b0286))) (q (q (w 0xd4050845f0b8e 0x50e2c3836d027a 0x136426983270179 0x50c29e85f90c66) (w 0x18a41b682ab0c2a 0xd1a01ac0a1006a 0x5aa050c38912aa 0xd54610840f0196)) (q (w 0xc9454380a1072e 0x26cc0e985408143 0xdb43ac80a1035a 0x11740688035091a) (w 0x286314867b027a 0x37aa065cb3b0ff1 0x32c4bb833f06e6 0x28401c8b3b06da)))) (q (q (q (w 0x32e19f8d0a8143 0x13ec0d680bd1365 0x5b41a3887f05d2 0x117401a81190eb2) (w 0x32c1b683b100b6 0xe431480a1013e 0x2f618c813d01a2 0x13ec25c81370f8d)) (q (w 0x27c6f540cb8ca6 0xe459d80bd0142 0xd409e845d0196 0x1a4c55d409f8c52) (w 0x27e1928615013e 0x4c61085ad061d 0x321c58489b30762 0x27c0078037005a))) (q (q (w 0xe4246836d0196 0xc9409e845d006a 0x35bc09f85d6805b 0x14f42a086010422) (w 0xe41b686150b12 0x4ba016c02d0c52 0x2ccc00c405780ae 0x2814147409f8f02)) (q (w 0x56c02d809e8143 0xc6407683550762 0x6b403180d10072 0x18541b6853d0b12) (w 0x207204fc9b3006e 0x28443a82df134e 0x6fc03683b106f6 0x16142c481ad013e))))) (q (q (q (q (w 0x14f40c780370076 0xdb430a844b1366 0x117406880630072 0x27e09e848d005a) (w 0x1df440e831100ad 0xe443a80ed05be 0xdc30085f308ba 0x63c09e848d01d2)) (q (w 0x27c29c803506da 0x1a2417f8692806f 0xa3c2ee803709d2 0xec0c7809f01a2) (w 0xb6031844b005a 0xd6401bce5900ad 0x3fc30085f301da 0x27c01685410b12))) (q (q (w 0x1faa016c03906da 0x10345eb803b139e 0xbc1d8837b1842 0x6942c4857f001e) (w 0x17ec217811106d2 0x26cc29e8abb0bea 0x112c0168d1d073a 0x4f4246836d0c2a)) (q (w 0xb601a80630072 0x17d4220803706ad 0xe468e839d0cba 0x9dc1b682ab006a) (w 0xb60168101005a 0xdb460782ab006d 0x213201bc9b30c02 0xe62e3860d01de)))) (q (q (q (w 0x3bc68e81410a4d 0x1fda02bc84d0442 0x126401680370072 0x28640814037827a) (w 0x15c4d187f68073 0x10841d585c90072 0x26cc2a085ff006e 0x4f424c802d0c2a)) (q (w 0x68c3fb403786da 0xb409e8499006e 0xe62bc8d22806f 0x29c34a84af14b1) (w 0x2c6202bc30d0d52 0x5c43ce826d12ee 0x13a4286850f0832 0xe441480571156))) (q (q (w 0x26cc2a085f90b12 0x23a41b68c0f1612 0x123443988810896 0xb426d88a90976) (w 0xe601b813d0932 0x27cc13680730359 0x2f140b681710f3a 0x1e7202bcd771062)) (q (w 0x10540b68171016a 0x8446b782190a1e 0x13645e2883100ae 0x12ec45584e909a6) (w 0x32fc13487f680af 0x1aa426984d91062 0x220422588e900ae 0xb401b848d10e6))))))) (q (q (q (q (q (q (w 0x15e01c813d0932 0x63c02b841111c9 0x12ec26d88a90072 0x4f424c802d0896) (w 0xddc3324039806e 0xa2c10d85dd0bfe 0xb4401b836d0c2a 0xb422588e5006e)) (q (w 0x3a429e4057827a 0x185402b88a90b0a 0x4f424c802d06da 0x18e0c78039006e) (w 0x14444268b751a75 0xe403181a504d2 0x1fdc09e8499005a 0x18e09e8499005a))) (q (q (w 0x1fda039c30d0d29 0x27e09e8499005a 0xdc2258b1d11c9 0x12640168e0f1152) (w 0x3442a08579027a 0xdb403189b31a3a 0x144457140378072 0x126446e82a301c2)) (q (w 0x1804607802d027a 0x15042c480391366 0x27c134836d00c6 0x180c1524037806e) (w 0xe61928629073a 0x1fe43f185a913ed 0x27e2fe890280c7 0x1c4a050c32515b6)))) (q (q (q (w 0x104c5a384d7097e 0x16943b987790dfe 0x166434e863f03de 0x14643c789c316a6) (w 0x1f943f980a10fe2 0x1fdc3f5844b0a9e 0x1f8c3f687a502e6 0x18a419282a1036a)) (q (w 0x1d5a053c67b0c3e 0x46408989f70166 0x5cc068810101fe 0x186a059c44b0a9e) (w 0x1fbc09a841b0052 0x18c01c82270f12 0x1fcc168884513ee 0x12fc26c83d30fca))) (q (q (w 0x1064225854f0a1e 0x25dc05981730a26 0x187c3f18bf100e2 0x13843f882e70cf6) (w 0x1fb43fb85010fd6 0x18cc04781568053 0x6c3ab81c505c6 0x19b421784750d1a)) (q (w 0xd9c68e8029053a 0xf4c19282a10fe6 0x143c25f833b09b2 0x112c2a7817309c2) (w 0x1fac4bb80b3013e 0x1fb43d28bf10a02 0x19ec30f87e30fee 0x87c28d40298fe2))))) (q (q (q (q (w 0x2341ba815707de 0x2cc01481c90eae 0x25dc26c85130832 0x13842808bf10fd6) (w 0x5cc19282a10fee 0x187c3f187ed0f4a 0x158c05340298cf6 0xe605087f10fee)) (q (w 0x1fb2031c0550fc5 0x1f944a182050316 0x190433383cb07be 0x23e107854e811b) (w 0x23c04fc547116d 0x1fb41b18d608143 0x218401b87ef03de 0x190423787e50a96))) (q (q (w 0x2860508301011e 0x29e0478d2f0fd9 0x15540c780570b7d 0x8c414e8d7108f2) (w 0x23416382d105a6 0x177c21884370fd2 0x1a0c05082e708ea 0x1fcc1818301014e)) (q (w 0x27c04785490652 0x18543f74057811e 0x27e6f7899a811b 0x358402b84bf1371) (w 0x1fcc43880550fc6 0x740728d2f0fca 0x23c32087ed09d2 0x15c29b89b88143)))) (q (q (q (w 0x34bc3f287f302e6 0x1904274801d01ca 0x273c21b8063011e 0xe202bc7ed0142) (w 0x18c401b87ef0052 0x15c3fd810d08de 0x17040bb8cec8053 0x7d442087fb13d6)) (q (w 0xa741c9865f058e 0x1e9413b808f01f6 0x170c19940398052 0x1e940bb87ed02ea) (w 0x1f8c168833f0052 0x23c01c867b0c3e 0x1364215808680af 0x382c1498a4c810f))) (q (q (w 0x2642128607063e 0x1e240438d3f17e2 0x1e940bb803900ae 0x1fba02bc33f0052) (w 0x1fcc5dc81ef050a 0x12ec00e80290f4a 0x190416889eb097e 0x23c3f680e50072)) (q (w 0xfc40f640878fca 0xb444f584bb010e 0x15c3fd8a5500c6 0x1fb4047846f02ee) (w 0xa43d280f50072 0xa463887ea8053 0x121411682a08073 0x189c2808903169a)))))) (q (q (q (q (q (w 0xe43d2884505fe 0x1fb43fd861f0fc6 0xe601487eb087a 0x12fc1028b7d0da5) (w 0x5cc19a8339098e 0x190416889eb1832 0x1fb401c806300af 0x622043c7f30fca)) (q (w 0x1494046408f89f2 0x12ec01380c308ce 0x9c46928667051a 0x10f422582cd1b96) (w 0xa43f584910c82 0xe404387a501ea 0x2a240f187f0811b 0x15f46c284e1121a))) (q (q (w 0x131c04687e50796 0x119c30a87ef097e 0xe407a843d0976 0x21c3d284910fda) (w 0x18a043c0290fd6 0x21e043806385a2 0x190404380630ccd 0x136424e40398072)) (q (w 0x8aa031c0290fd6 0x1fac031808f1476 0x1272031c0390052 0xa43f5806309a6) (w 0x136c3fc40398072 0x247468f40638072 0x18c2268c5f011e 0x1fe4308848d1222)))) (q (q (q (w 0xa43f5843d0072 0xe630e84468053 0x1fdc031c6231369 0x3cc3f640878052) (w 0xa601487f7010e 0x1a22043c2c91271 0x1fb418984c51686 0x23601487e90c82)) (q (w 0xcb46d28aed0a45 0x7aa050c2c7059e 0x29e3f287f307ee 0x177414582010009) (w 0xf5c19c80a70d0a 0x2d9c3f98aed0a26 0x23a053c0290fd2 0xbec4eb81d914ee))) (q (q (w 0x1fa410787eb0ff2 0x322c33b408f8052 0x29c0ba8789011e 0xc0c1dd80a101be) (w 0x1fa40bb8b670ff2 0x1e22050c7e50052 0xb1c1998175011e 0x284344863f0cee)) (q (w 0x1fb43fc87a502ee 0x2343fc860f0b0a 0x1bd43f6408d8a42 0x23401487e90ff2) (w 0x2ef411985d08143 0x183c2cc8a8903fe 0xf5c5768b670b0a 0xa840b985130832))))) (q (q (q (q (w 0xbfc3f280290fd2 0xb12053c0a1011a 0x36942ee82c70cf2 0x80c6e940b38d0a) (w 0xf5c0598a89014e 0x183c3f2817315da 0x2340508b670b0a 0x2363f680290fd2)) (q (w 0x234050c0bf0fc5 0x2e2046c0290fd2 0x1d5a037c13300de 0x1bc0428089153a) (w 0x140410b831f0526 0x1bc06787ea80df 0x5cc0ba87a50f12 0x1434287841902da))) (q (q (w 0x1fec67187f9098a 0x1fa4046861f0fc6 0x3741f1406f8052 0x34fa053c2c7058a) (w 0x11b427e84f70b22 0x182407980390aae 0x1fec014806f0fee 0x1fa201cc7ed011a)) (q (w 0x34a2037c0290dea 0x1bc1e2852b16d2 0x1fac10784310fda 0x2363f180290fd2) (w 0x11dc2dd8a7b1a7d 0x2dc411e89df13ae 0x183c02a808d120e 0xe43f8851d125e)))) (q (q (q (w 0x2e62048be8816b 0x1d5c2348acf0749 0x18ac28e8a7f0172 0x1fe205cc38b16e2) (w 0x12543d2806f016a 0x2343f687e30172 0x97401c87f100aa 0x1fc402a808d0716)) (q (w 0x2e3c11c40398072 0x63c1b0406f81ba 0x37429e853f06b6 0x2c6c1128572811b) (w 0x1e940c18788816b 0x274205cc17302ea 0x27a205ec1ff0496 0x190426289650ace))) (q (q (w 0xcdc0848686817f 0x193c55d82ea8187 0x32e30785f90bf6 0x10743c48179011d) (w 0x19dc163833903d6 0x183c180862f0196 0x2e405f87f90b0a 0x13843f684e509d6)) (q (w 0x148402a87e30072 0x1fcc3f280290fd2 0xccc14380c2811f 0x16143078419011e) (w 0x13ac05c80bf0ff2 0xe427087ed09ca 0x1fa429080550fc6 0x23e3f987e50052)))))))) (q (q (q (q (q (q (q (w 0x25fa061c5f10195 0xb143d286590bfe 0x30c33b80a705f6 0x161404785150986) (w 0x2e405f87f90c1e 0x1f8c3f684e509d6 0x1fa43f287f300aa 0xe427085210052)) (q (w 0xedc0e78a3a811f 0x17b42a1802f0766 0x2fe1b884430bfe 0x111405f891d06ad) (w 0x1384468803909c2 0x2fe04787fb0072 0xcac061cce30ff1 0xa43f487fb0197))) (q (q (w 0x1e94047861f0fc6 0x33e05f84950fda 0x2d1427a83b914dd 0x1fcc49e87f912ca) (w 0x1fec27085210fca 0xa43f4861f0fc6 0xdc406783f50a0e 0x1f8c0b9846f0036)) (q (w 0x1fb43d2808f0c3e 0x33e01c80bf092a 0x35406d80cd0ead 0x13d437184231776) (w 0x1fa43f287f30122 0x30a048c46f0052 0x148428380911642 0x5cc01487e90ff6)))) (q (q (q (w 0x1e94047861f0fc6 0xe405f84950fda 0x12f426184f48123 0x1f943f980910a2a) (w 0x1fb40b9846f0072 0x1e94047861f0fc6 0x2fc01487e9092a 0xfd40654091819e)) (q (w 0x1f8c01487e90ff6 0x1fb43d2808f0c3e 0x24401c80bf092a 0x1f42168bdc811f) (w 0x7dc3d287890526 0x18cc195816d02ea 0x19441558b2112ca 0x131421885210a92))) (q (q (w 0x1fb4295835b078a 0x1fac01487e9041e 0x1f405787f080fb 0x138c30f87e3078a) (w 0x1fb42748a5509ce 0x23c3f5820f0072 0x345a01cc0290fd2 0x27402c408f8bba)) (q (w 0xf5406d89c88123 0x9ba04ec45108a6 0x1d5c0d5803d0292 0x3744ba82a904ee) (w 0xe401487e901a2 0x11641ea86e2807b 0xe341d1803c817f 0x18bc5a684850736))))) (q (q (q (q (w 0x13ac04e842f017e 0x2bb428787eb09c2 0x14843f98d610a2a 0x1fa40b980390976) (w 0xbbc17a403d8052 0x1fe44f582d10552 0x1254317813909ba 0x316a04ec0390976)) (q (w 0x27ac16989e91642 0x83c07289cd16ce 0x1fcc04e87eb14aa 0x12ec29080290fd2) (w 0xf43d2867b0072 0x108c0358756807b 0x5dc24a89af05de 0x27601e85b480d7))) (q (q (w 0x2a61fa82d10151 0x135426e82431a7d 0x143c3f280a90ff2 0x2e401c84bb0a2a) (w 0x2a601e87fb013a 0x6a41ad8a1304dd 0x88c17186330556 0x2d145a385cf0e12)) (q (w 0x9dc28287f912ca 0x14541fa80a90552 0x1fcc04e80b90a1e 0xe425d85210fca) (w 0xa43f4803d0ff6 0x22bc4af807c8073 0x10c41e280af0fe2 0x1fa401c87eb041e)))) (q (q (q (w 0xf43fd85210052 0xe601487e90142 0x83c2188c630ca1 0xe601c87ec807b) (w 0x2d8a03ec495135d 0x4741d782c701a2 0x17b422280770cee 0xe344b984950b2a)) (q (w 0x1f3c3ab4077892a 0x162c31780771886 0x1fe44e98d3f084e 0x1ac3348c37135e) (w 0x1fb424a80550fc6 0x25a203bc0290fd2 0xe40148a7d1846 0x11144ad409d892a))) (q (q (w 0x1f404e838d0eae 0x1dc3fd8627092a 0x348c721892680ef 0x275a03ec4c505a2) (w 0x109c2c5896f04ae 0x28629980f2813b 0x1da054c5a511f1 0x137415b407782ee)) (q (w 0x2e603b849509aa 0xb444f58a450ff5 0x1f8c05c87f900d6 0x1ae03b84bb00aa) (w 0x1aec2a685a10ff1 0x5142d180dd01aa 0x16fc28c89c3182e 0x1fcc2808bb10fe2)))))) (q (q (q (q (q (w 0x5cc01c87ef0fca 0xa43f480550fc6 0x374a03bc0a10fee 0x2f4c05cca6d03d6) (w 0x14543ed8b45168e 0x5cc28784eb15da 0x1d5c5bf89a4817f 0x1fcc5ea86bb007e)) (q (w 0x14d2061c4190fca 0xd741ec84510bbe 0x28ec23c818f0186 0x135426e82c50536) (w 0x35421180bf0ff2 0x143c28a80d101ba 0x1dc3fd8c17028a 0x1fbc3f287f30976))) (q (q (w 0x1543f181730072 0x1ac3d280290fd2 0x1fc43d181168197 0x30c35d838b00ba) (w 0x5e43c4841d17aa 0x108c23c869b02aa 0x37406a82c50536 0x143c28a87f901a2)) (q (w 0x1fcc05f8c17028a 0x5cc01c87ef0fca 0x1e9406580550fc6 0x1fa405087f700d6) (w 0x11c16d40bf8052 0x17438e818b022e 0x106c5b08b9503d6 0x1a6c0aa81790f12)))) (q (q (q (w 0x1fcc06880db08f2 0x1f8c0b980390fca 0xa6c16284c30f4a 0xa43f484c50ff2) (w 0x30e54a87f0808f 0x7fc13b878703fa 0xb6c18181b70702 0x374c37e871d0e6a)) (q (w 0x2945ca87130316 0x5e409687890836 0x11e434d815502a6 0xe43f787e50fe6) (w 0x2d9c261817315da 0x1f8c3fb87a50a0e 0x13143fc829b058a 0x1fc2052c0290fd2))) (q (q (w 0x81c10681bb0fb2 0x374c16d82ff04ee 0x2e540f5871d0316 0xe43f787e50fe6) (w 0xa43f484c3098a 0x34fc2c580b2819b 0xa43f483f107ee 0x10405284cf019a)) (q (w 0xa6c02381130232 0x13143fc817315da 0x1fdc3d2850716ce 0x11e3f180290fd2) (w 0x29b2052c73d0171 0x106c34580610d9e 0xa0c02080a507ee 0x37467881191bda))))) (q (q (q (q (w 0x1fcc2838b67008e 0x2bb401c87ef0fca 0x130c3d287e302e6 0x374a023c0290fd2) (w 0x29b46e680a58492 0xa0c1f1804100c2 0x37467881191bda 0x365a059c17315da)) (q (w 0x7a422481b70f0e 0x29b46e9833305b6 0x5cc01c87ef0fe6 0x2e63bb871b0df6) (w 0x1e240c5820b0155 0x78404981d9017a 0x1041c080b903fe 0x1cdc27081130232))) (q (q (w 0x2f5436680b30daa 0x144c2758bd3172a 0x13143fc89d3008e 0x130c0b9846f0196) (w 0x1f8c05087f7017e 0x1fbc03587a500aa 0x1f9401487e90072 0x9dc06140938fe6)) (q (w 0x7f402e81170f46 0x5840bc812d0f12 0x1a6c3ab815502a6 0x36c5b08479007e) (w 0x108c14d809301a2 0x2e5405386cd0166 0x144c2758bd317aa 0x130c3fc89d3008e)))) (q (q (q (w 0x1fcc57680bf098a 0x11bc01c87ef0fca 0x1fa402a87e302e6 0x1fdc03587a50052) (w 0x34fa023c0cb0142 0x90c35089d712de 0x13143fc89d3198a 0x1fa402387fb00ee)) (q (w 0x1fb403587a50052 0x1ae3308458808f 0x25c03e82fd0ff5 0x15429487db0fc6) (w 0x3cc3fb88610ac6 0x155c10784310fda 0x1fbc3f980470fd6 0xa601487e90072))) (q (q (w 0x189c16b4039849e 0x15630c87a4808f 0x125c3c0832112a5 0x9dc014860d12ee) (w 0x166c27783fc80ef 0xb1c18940939496 0x1e942e987b30c7a 0x15403b87af001a)) (q (w 0x1563e087bf0c82 0x11bc02a80710729 0x1de0cf802880ab 0xb4404bc6190051) (w 0x1ea432087b30626 0x30422940a18622 0x2a2425585e50e02 0x15f416882cb0e06))))))) (q (q (q (q (q (q (w 0x27a44f5859d0af6 0x1edc28c88b7122a 0xbfc3dc80090142 0x28632083110f52) (w 0x28605084c50f65 0x242a4894d015d 0x59c5098478814f 0x16741548c5b0352)) (q (w 0xb4416582d31cb2 0xc4c4f48915058e 0x29c3db87b3098a 0xbfc3dc80a10f6a) (w 0x28632083110f52 0x9dc14e81010425 0x1ea433382c705a2 0x2843d786410622))) (q (q (w 0x152401685d2814f 0xb2c1b187b2805b 0x3642055c7a90012 0xccc1e583df0a12) (w 0x166c05384a50156 0x2445b89150662 0xc443d482ff0f72 0x25a050c0a10c82)) (q (w 0x1edc3d48009129a 0x28618882ff0142 0x1f02053c75f0995 0xa2050c0a1064a) (w 0x131451040ab8382 0x219c0128876815f 0x1ee03d80288167 0x5dc0b188f11249)))) (q (q (q (w 0x1e4401287928173 0x42c0018060817b 0x30620483ae817f 0xa2061c1df0051) (w 0x1a401440cb8336 0x3360e1802880d3 0xa2067c1a30051 0x14ac10740d583aa)) (q (w 0x3a60ed802881c3 0x2e4a077c9a70051 0x16ac65a40f3855e 0x40e1ff89ca81f7) (w 0x396415385e70725 0x13e13b8263009e 0xbc0d383a10cad 0x3de0b680f70236))) (q (q (w 0x7d402789750f05 0x3dc0b682ef0236 0x13c4ba80188213 0xbbc08d81f51a26) (w 0x3dc0b6810902ea 0x15602a87b0809f 0x3de3c281730f29 0x4260b781750f65)) (q (w 0x1e04088c26515a1 0x4443c1412f84ee 0x6bc044812f02e6 0x18bc21181f91cb2) (w 0x42407b816d04ee 0x1943f64111809e 0xb8c0d7863b0f06 0x4be0fc83a11cb2))))) (q (q (q (q (w 0x3964171842903a1 0xf440d782f90d22 0x4ce2f3827701fa 0xc843c18263096d) (w 0x216424b897704b2 0x4bc0998277001a 0x44402a817310d2 0xbf4027810901ee)) (q (w 0xb8c31e413382da 0x4cc1fd87ed1a6a 0x1540b9812f0c5a 0xbf408480f70222) (w 0x25b455c4055809e 0xb8c044878305ba 0x396418d80fd01d6 0x71c1c182a70742))) (q (q (w 0x44613b88810c46 0x19455c8af305b9 0x185c17184ff0112 0xa9c1d08e5901fa) (w 0x1ef431181c70706 0x5b413b811102e6 0x13c08480f700aa 0x1560df8028809f)) (q (w 0x254c0144065854e 0x15ec0b389008223 0x4ce1aa8b4c825f 0x241209ac4db08c1) (w 0x28a41f541378c1e 0x4f635180288273 0xf1c03880631061 0x18e3ba83c3079a)))) (q (q (q (w 0x18c3be848d198d 0xd5c3ba83530c22 0x5c457a801880c7 0x4dc3ae8755028a) (w 0x1d9406e835906a6 0x1d9a09fc77500c6 0xb1c0a2813f02e6 0x4dc3ae875506be)) (q (w 0x1d9406e835906a6 0x160a09fc77500c6 0xf0c1e6806311fa 0xf8a0a0c775078e) (w 0x130c0a1c73d1c5e 0x4fc5768b531386 0x1d542b1878302e6 0x1d7404180dd0692))) (q (q (w 0x1e041ac8353026e 0x14cc42687650282 0xf0c1e680630b06 0x1d9c2b88775078e) (w 0x20e3ba835500a6 0x5043c0813f0f05 0x2d4c4e18142827f 0xa4200876702e6)) (q (w 0x158c09f84c3097a 0x2dcc3bf87830a32 0x1e0406e80830ef6 0x14cc3ae884d0282) (w 0xd241ac8755026e 0x1dd41e6858306a6 0x18c3b283c70786 0x4de31389168107)))))) (q (q (q (q (q (w 0x1a04ac20f0129 0xc2c21d40078202 0x22e314808a8203 0xb9207bc10901ed) (w 0x60418341098ade 0x50e51f820e827f 0x1420a4c2bf041d 0x318c10740118022)) (q (w 0x54e2b48c5a80a3 0x83a0aac60f1961 0x15ac4dc41578a52 0x5862b48ba082b7) (w 0x2d20b1c34b053d 0x158c4c840b58452 0x60e320833482d7 0x83a049c37d0125))) (q (q (w 0x36c2014189856a 0x66e28c85a281b7 0xa20cfc25b0051 0x67401441a384be) (w 0x6961338028833b 0xa20d3c2690051 0x94c01441a984d6 0x6b612880288357)) (q (w 0xa203fc07f0051 0x1d401440818102 0x1b6036802880eb 0xa20d7c1b90051) (w 0x75c014407980f2 0xa60ee8028836b 0xf1c1e681330b05 0x1dd41ab83c300c6)))) (q (q (q (w 0x4cc2708c8a8267 0xf342c1862f0c0a 0x9dc1e18063078e 0xd6433f877b0536) (w 0x18e3ba808306ae 0x20e15480cf0a85 0x8e41638ca10f01 0x18c0c780771c82)) (q (w 0x15e43b38541034e 0xd4c04189e9078a 0x4ce03184c506b2 0xd5409981370ef5) (w 0xdc3b2413386ae 0x1d9a099c7830266 0x2ac2af41b9878a 0x6fe04083b28377))) (q (q (w 0x2c8c53a41c1892a 0x70c2f384868387 0xd541a98b0d0eca 0x122a0e1c06306ae) (w 0x1384317835506ae 0xeb4246876517b6 0x35f403185150832 0xd541e183c7079a)) (q (w 0x1fc5bb41c586a6 0x16c20c81c2838f 0x1d9424683b3075a 0x640b881c5098a) (w 0x35f40e08781038e 0xf0c1aa806306a6 0x12ca0e0c3c7079a 0x18542a141c38b3a))))) (q (q (q (q (w 0x61446e86de838b 0x1dc0d781b90393 0x20406180290f06 0x18c2b1875d0106) (w 0x6e63b2835906a6 0x21320e7c49f12d1 0x189460a41d19a82 0x158c4e1869e83a7)) (q (w 0xd43ae81d30efe 0x139c271800708d6 0x2d1c5a2850f0a2a 0xd643aa834902e6) (w 0x170414e844b06aa 0x1e0c1a9806306ae 0x9c40f84007909a 0x32e40c58a510492))) (q (q (w 0x6cc0ff81c70032 0xd4c3aa8d0b006e 0xf341e18355031e 0xb4433d8783078e) (w 0x126c0df401980c6 0x704006877c806b 0x7563ae8563038f 0xf143b381a70371)) (q (w 0x754099877d001a 0xd5401a876500c6 0x4dc3be413386a6 0x1d742b18137801a) (w 0xd43b28133019e 0x74c3bf835706a6 0x4da067c35906aa 0x1d72099c35506ae)))) (q (q (q (w 0xd4c09985630106 0xd641aa81d30efe 0x17142de80728267 0xec43b385e90b12) (w 0xf142a18541181e 0x18c2b1875d0102 0xd540e9877f06a6 0x71c09980cf06b2)) (q (w 0x1cc01a876480e7 0xd2039c35506a6 0x273201ac35306aa 0x1cc1d8877b0832) (w 0x13141aa83530102 0x1d940e0877d00c6 0x18b40dd4035806a 0xd601a8782819f))) (q (q (w 0x127c1a98355037d 0x156a01ac035109a 0x1dec1ac85a706aa 0x14b403583ce8267) (w 0x14c2035c0dd00de 0xa3c14885e10cc2 0x6e60d78a80826f 0x6ee18882a1067a)) (q (w 0x23120dfc1a70689 0x9d20e3c16f142a 0x11fc37f81071196 0x39432083050e42) (w 0x15d20eac4e9116e 0x34940ea81d78562 0x1dec27488b701ca 0x1df43c187670bb6))))))))) (q (q (q (q (q (q (q (q (w 0x18c01a87810382 0x232a0eac3490eaa 0x7661468801020e 0x11942e883ab0185) (w 0x12ec2bc81d901a2 0xcf416389eb0796 0x7143ae8193032a 0x3941ac8353034e)) (q (w 0x22dc17f8d2f0b32 0x176c3bd84e902f6 0xd243aa81c10efa 0xd43c0878300c6) (w 0x7563b381d5031e 0x168412684c702b9 0x11fc35d86c50e16 0x4e430d80d901a6))) (q (q (w 0x2114113817305a2 0x4ce312813282bb 0x1d740ae819b0efe 0x1dec00c814d038a) (w 0x3504426805713ee 0x1d541a481d502e6 0x1e0c1ac835300c6 0x7043be80350f02)) (q (w 0x1e040a187828033 0x1d940e0877d006a 0x5243bd40198032 0x5cc00c82990eb6) (w 0x1e043c187d10ece 0x7443b241c5806a 0x1df20e2c84d038a 0x71642681c51292)))) (q (q (q (w 0x66c4e186bb0b41 0xd641a9808283a3 0x4cc3bd41d58032 0x158c3bf81890267) (w 0x343c181d50eba 0x1df40e280350f02 0xd5406741d58382 0x7141ac85630efe)) (q (w 0x58e0b18ad483b3 0x13e15e804f0ecd 0x646e3801f0232 0x2cd20edc0350f02) (w 0x76c71f82e1009e 0x1bcc39581630002 0x1d541a4873d0e1a 0x146401181d50032))) (q (q (w 0x1dfc0498641025e 0x1df403181d90586 0xd43c081c50382 0x22dc19d8b3e809f) (w 0x8fc27685e50b3a 0x1904011804f086e 0x1dfc28c80190eaa 0xd43c081d90586)) (q (w 0x13e0e0877d00c6 0x1dec15e80070ecd 0x6401a8781009e 0x7043be81c50c62) (w 0x20c3ae81d50eca 0x1e1a983590032 0x223a008c0110f2d 0x7c14740358f1e))))) (q (q (q (q (w 0x352027c0d9022a 0x396467040638156 0x68c03b80d48107 0xbc1f381c0825f) (w 0x58e2f18958805f 0x76622a83db06c9 0x3a467b819d11b9 0x1e8c0218daa83b7)) (q (w 0x12f45a989d88087 0x14640b981450986 0x6960d281ba828b 0x7764b0883d0d81) (w 0x10400f8a0d1001 0x37467882910232 0x275c16288290446 0x77e44e82c705e6))) (q (q (w 0x1f4441585331039 0x68c0d581fc83c3 0x78e2628d228357 0xe340f5c0550fb9) (w 0x20424a81211a92 0x476040811c83db 0x12344b18bb50d61 0x1f2a0f7c43d09b6)) (q (w 0x2ac54b41f58d42 0x1efc03887ae83ef 0x6f403881008403 0x9c0cc420388de) (w 0xb341388d25051a 0x1a102c6ef0dfe 0x452103c0ff01da 0x31aa022c0450096)))) (q (q (q (w 0x6ac2e8404b9432 0xe3c066897a8357 0x7f413e81da819b 0x3a40cf80390366) (w 0x4820d9c0ab0052 0x7aa0edc05501f2 0x1a407c41eb921e 0xa207cc11f0246)) (q (w 0x82e15082a7129e 0xa84106c1af03f9 0x8464208e0b04fa 0x23fc13f80550389) (w 0xc459542139206 0x2040d0846f001e 0x27d40e74031893e 0x684545805519ba))) (q (q (w 0x3a40e7c49f0102 0x73c10542198102 0x20401882190c46 0x5dc07c403188de) (w 0x2204006885911f6 0x76c01440f98062 0xcbc02a812e839f 0x36cc10b823b0f06)) (q (w 0x138401e84bb02ee 0x19040ab82150126 0x158c237834d1106 0xc6442c84310102) (w 0x220407c854907f6 0x36dc4a6403d8062 0x3e643d80ab106e 0x25e01e809710f5)))))) (q (q (q (q (q (w 0x207c43d80ab1581 0x220c01e809701f2 0xc4440846f069a 0x1d466d8006807b) (w 0x6c4071409780d2 0x3e6166893881c7 0x216447d8081039d 0x4be0188881001a)) (q (w 0x20406180770421 0xa20d8c0ab07f6 0x18a409781b1012e 0xf444280311102) (w 0xf410888848063 0x3a2018c0310346 0x154036803d8416 0xc0c2ce8914812f))) (q (q (w 0x15f40c98530825f 0x6c627482e68327 0xbc20e7c03707f5 0x2746be41db8c4e) (w 0x189c121864d13a6 0x3242105c883069a 0x20e4671824303b6 0x6760ce80d483b7)) (q (w 0x846036805501dd 0x24b2066c5a70199 0x13e42454217806e 0x8bc0b542198886) (w 0x1a0b5c78711c2 0x4e00b80150026 0x183c2c980770a7d 0x1a403a8018802b)))) (q (q (q (w 0x663a3881a802f 0x1db2018c03110d1 0x1c12034c1990de2 0x95422c4075894e) (w 0x131406e8239015e 0x220c350820a8333 0x1a603485808417 0x4a10dc6970025)) (q (w 0x27400940998132 0x1934350824313a6 0x3c40f58072813b 0x1ce24a8a6501ce) (w 0x28ea04ec6270139 0x1ab408e813b0bee 0x4760bb84950912 0x19d427b858d1c71))) (q (q (w 0x1a841218d830026 0x4ee3df81f513aa 0x4ec03e83c50f69 0x88670f8c98843f) (w 0x130c04e8899028a 0x9cc21a883d08aa 0x283406d804115d2 0x37441f68cf10232)) (q (w 0x49410f817301ba 0x2d2a0a2c18d08de 0x208210fc67b16d6 0x1314510819900d6) (w 0x5143d480dd043e 0x82610480b0828b 0x37c1e7829100d6 0x82c035c2d1163a))))) (q (q (q (q (w 0x51440f87b30c26 0xac1104145823a 0x87e22984550986 0x4ee2e983c50275) (w 0x2ba45198435043d 0x44c02080db02c6 0x226442785630232 0x37442808325167a)) (q (w 0x11bc09d817301ba 0x6640ed882a8277 0x4ee09d84a90f52 0x37c148820915ad) (w 0x2cf444182d1163a 0x184c2b18501064a 0x51409d887b103e 0x374035411d823a))) (q (q (w 0x4ee07c81f080d7 0x1a4292819b0e85 0x9c46f48b471a4a 0x34c06c81f10c8a) (w 0x53409c82270276 0x2194168884513ee 0x20bc237867b013a 0x1cc3d7885f02e6)) (q (w 0x54c58e40739036 0x1a4692413b81f2 0x4ec06c81f10c8a 0x814385824d0e52) (w 0x5340c58333044e 0x2162034c2d102e6 0x1ce08e885d00e6 0x36cc073805503a9)))) (q (q (q (w 0x204192811b0542 0x1de4054411d82ee 0x2d4c7178dcd0e72 0x186a054c5191386) (w 0x2bc443580a91386 0x33c408c80a30082 0x1ec40b980dd1ba2 0x21a4436886f023a)) (q (w 0x2a60c6867b001a 0x21ac1e286bd0145 0x22bc1ee89c88277 0x55c07081e30212) (w 0x21aa070c20f0862 0xb4410780a31072 0x38409d4145858e 0x1eca070c14501be))) (q (q (w 0xd34018888300d6 0x3862b180e080d7 0x226403e83c5110d 0x2a403580e10202) (w 0x6643d4406b80e6 0x207c25480a3023a 0x1cc035801908fa 0xa8402a8b8480d7)) (q (w 0x20419281770236 0x320c10d407d80d6 0x18a419286a103ea 0x1a40cd815c8153) (w 0x21940b989f7029a 0x216403e87af0152 0x2174417885f0cf6 0x1cc035881b10ae))))))) (q (q (q (q (q (q (w 0xa3418b81f080d7 0xe04681407381f2 0xbf203ec5190336 0x8471f406b80d6) (w 0x44c69381188153 0x4064f3801281c3 0x1eca035c5db00d5 0x370c10f413b8062)) (q (w 0x169c05583a6828b 0x66606e80ae82af 0x4ce03680790265 0x2260bc80890ce1) (w 0x11620abc15700d5 0x2ba0eac28f0482 0x2c5a057c4c50566 0xab40ab41db859a))) (q (q (w 0x7940b0872c83c7 0x78e28081e283cb 0x5e465d8099016d 0x4a05bc1a90133) (w 0x6a465d8099084a 0x67c01c891e83eb 0x30e03b80c28073 0xcf205cc12d0171)) (q (w 0x3cc6f0412d830a 0x81626e801281e7 0x826146852f051d 0xa840ff827d0419) (w 0x7b43de420d854a 0xac4e4421b8a66 0x8960bc81f48443 0x1e7403d89d303e9)))) (q (q (q (w 0x72a03dc16d02ea 0x1ec3de41cb8bfa 0x37b4110407b82e6 0x1e720facad70522) (w 0x7d204ccb4f0132 0x12f45ca893b1b9a 0x212c44e81f58986 0x2ec003422181ba)) (q (w 0x3384361810b00aa 0x33c40e58a6d0082 0x65c0ef8a0d0232 0x8841f888310b16) (w 0xc0418189d3178a 0x212c44e846f05fe 0x86c06e809d1156 0x2ee25d853300f6))) (q (q (w 0x1a2a0cbc08703e9 0xcdc12385d10b32 0x274c5e288310b16 0x22ac27583f100f6) (w 0x212c44e8197013a 0x14cc10d80dd0176 0x91c124809880f7 0x86c4e98dd3178a)) (q (w 0x1ee29980bb00f6 0x2f145a780b70f39 0x1ec0f788628133 0x1804670407b8a66) (w 0x71204ec0ab019e 0x12346358bb512ee 0x1314431843d0976 0x248205bc07b1152))))) (q (q (q (q (w 0x83453640bb8102 0x25cc0e0419785fe 0x10f4249862101da 0x61e21e818718c2) (w 0x17bc22b41c18926 0x71624986210c72 0x7040e280bb0f5d 0x2dc25d84c50926)) (q (w 0x7f413e82a48177 0x68c08041c19cb2 0x17b445f80471456 0x188451388ad0c6a) (w 0x6aa023c4bb0926 0x3964213858f1332 0xa9400983210636 0x17bc2438be719aa))) (q (q (w 0x18840d086390bda 0x6ae33d81018926 0x1ec05b80bb008e 0x1ee27c8012808f) (w 0x11c0d58aaf1109 0x540d781c0816f 0x220200ac6930542 0x61a023c0b7008e)) (q (w 0x1f4440d40b78976 0x20aa05bc047016e 0x307c05dc81f098a 0x2de0238ce9016e) (w 0x11c237865b03c1 0x1f4405d881a830f 0x11c05b848f030e 0x61e0d68946816f)))) (q (q (q (w 0x6960b681a5073d 0x12040bd83150685 0x9e40d5c1a705e6 0x11c05b88290976) (w 0x252c0568164835b 0x120a056c17b0256 0x123463580ad121e 0x16e45ba895c815b)) (q (w 0x123463580ad15f6 0x4ae0bd81ba815b 0x20a425d80ad10c5 0x220445484c5008e) (w 0x2b60988a3a808f 0x11e05b81ad008d 0xe631780390255 0x2de26c84d30025))) (q (q (w 0x1c0a095c0790339 0x302098c2cd05aa 0x1e41b783c9070a 0x16e4056404b8096) (w 0x2ed4003848701da 0x10f4246804b0c5e 0x17c5bd8ae88097 0x264678811900ba)) (q (w 0x212c023846f13a6 0x374445480dd02e6 0x1ef4414804b10c6 0x5a023c0391102) (w 0x2b6091811f01ce 0x7f2023c1ed008d 0x3060c389d715b2 0x2162076ce590029)))))) (q (q (q (q (q (w 0x374444c411f9416 0x404023416590ba 0x2202023c047155e 0x4cc0d9410189d2) (w 0x19ec0fb827f0267 0x6760a18862830f 0x2c620d6c17b0dbd 0x5c472841b3885a)) (q (w 0x6bc03c80ee8377 0xc444bb81ad000e 0x20a40e2c211034e 0x1ef40238873033a) (w 0x6ce0d9879c833b 0x1f7a0cec19d1101 0x19920e5c7251212 0x77e32089eb104a))) (q (q (w 0x136c08087df1155 0x22a410788f70dca 0x4620f0c4e110e6 0x8422a41ed81ba) (w 0x3740f681130aee 0x282c26483bf0862 0x11c08088728043 0x1aec3948d948203)) (q (w 0xc7c14941ed80be 0x7b43ce81791632 0x4640898107020a 0x138444e884b12ee) (w 0x218c19f8bc502e6 0x1ef40f0819d1ba2 0x11c43981011156 0xefc263840683db)))) (q (q (q (w 0x212c08b857703df 0x138c0b982d1113a 0xdc446887309ce 0x7840ce8dd110c6) (w 0x1ef40f680d9008e 0x1745db81ee83eb 0x7b40fa809903df 0x218c01b833f111a)) (q (w 0x212c27184e71ba2 0xb443de8873113a 0x22ac0ce804703c2 0x1e6a080c8810202) (w 0x212c0898333020e 0x23dc01b888d113a 0x22a43de819d02e6 0x2c620f0c04710e6))) (q (q (w 0x3140ce41ed8352 0x17c36041f58f7a 0x29b42ce868a83ef 0x17c35d86c10e06) (w 0x7b621681ec83fb 0x44c08381fd0f3a 0x4040b985b303ea 0x25dc0f082c9059e)) (q (w 0x225c47b884b113a 0x11c43988a9037a 0x22aa0f0c7bd033a 0x83c37281e11256) (w 0x22a447b84db10e6 0x21120f0c881008e 0x227442588ab0f36 0xb440b98113020e))))) (q (q (q (q (w 0xdc446804710e6 0x7840ce8dd110c6 0x3e412241f58f7a 0xb440b98113020a) (w 0x22740628ded00be 0x7d419f80991096 0xdc446804710e6 0x1ef40f08dd110c6)) (q (w 0x1b040e340c5833a 0x316062888083c3 0x2420fac8cd08d5 0x275c0a740918712) (w 0xe6c02c81590136 0x2444188a63043a 0xd9c1b7835300aa 0x16c0fa805992ee))) (q (q (w 0x5cc0688101022e 0x37443184db0dca 0x6740238873018a 0x340453640918f7a) (w 0x91c0d9409b8666 0x41c36083390136 0x36444e884b0122 0x21cc4bb817301a6)) (q (w 0x218c0ce88ab008e 0x2463de80c501ba 0x10fc04c805d03f9 0x212c02d805908d6) (w 0x1e7202cc4db113a 0x88c6e98aa30492 0x1aec360870314da 0xb2402c8117020e)))) (q (q (q (w 0x22744258091059e 0x34c06c80d10202 0x218c26d86e502e6 0x6f444b80c501ba) (w 0x674455804710e6 0x4f444b40598f7a 0x246346847a80bb 0x34c06c889d00ba)) (q (w 0x21cc45588c107d6 0x4040ce8173008e 0x16445487bd018a 0x17408381e080bb) (w 0x227442581ed0f3a 0xb444bb80d301b2 0x67445580591152 0x374431804710e6))) (q (q (w 0x16644087bd018a 0x218c37284db0395 0x1643de80c501ba 0x34740e9889680bb) (w 0x11ec1b3837b06fa 0x45a0a7c3f11062 0x143c25d814f03de 0xfac068889d1096)) (q (w 0x11c43981730202 0x22a41688037111a 0xcfc04c819d00ba 0x1ef406280dd10c6) (w 0x23041df414f80b2 0x2274425883107e2 0xf4c50d83be82b3 0x2640a7857702b2)))))))) (q (q (q (q (q (w 0xfac06c889d1096 0x11c43981730202 0xcfc0ce805d1152 0x1ef406280dd10c6) (w 0x28742ae405980b2 0x169c0558561106a 0x164440405d8c52 0x16424d88de80b3)) (q (w 0x5e00b811a8133 0x61408d80d103f5 0x11c439809910c6 0x26641480590102) (w 0xcf413680b917bd 0x2e60c283110542 0x3d40bb8977002d 0x5d40a48863002f))) (q (q (w 0x11c43988ab0132 0x7ec473409980b2 0x5f408d812301a2 0x11c43980990f3a) (w 0x84a04cc0590102 0x31604c80590872 0x218c04c811d00b1 0x1ec202cc881018a)) (q (w 0x359443a409986f2 0x3d66a08058818b 0x1a056c1770159 0x76a080c9770422) (w 0x1b4003411d897e 0x12d4434406d80f2 0x5260b2887a8247 0x131c284833b0d19)))) (q (q (q (w 0x1ebc47480ac829f 0x1f4440e415981ea 0x215a0b2c059008e 0x5920bac04701ea) (w 0x11c02c80c50246 0x206a062c1750896 0x59602c87d11a82 0x114a0bac7d100b1)) (q (w 0x37421880250176 0x2ee0b28175018a 0x24606c80d30121 0x4c1cb836b0761) (w 0x10240b4800f00f2 0x68404583250426 0x219422b8858801f 0x313431b85ef0c16))) (q (q (w 0x1e605d80590c46 0x20dc43e8ab30041 0x9422581a10292 0x130402c8dd10862) (w 0x1e410780bb1416 0x3c4424025818a 0x83c6e880470117 0x16405d80c500f2)) (q (w 0x2f0411a4025804a 0x10b403f81a90732 0x19ec0b681a101ee 0x2ec0128059021a) (w 0x1e41078dd10116 0x2ec02c80c5008e 0x11c6a080a2804b 0x1e602c80250d56))))) (q (q (q (q (w 0x22e0d08d410291 0x131c1f5809118cd 0x1a048c4e91aee 0xa94360827f0036) (w 0x4140838097032e 0x3d442f882f0122 0x188c6e8884505fe 0x1aac0458079018a)) (q (w 0x6e02c80bb004a 0x47c26080930041 0x20dc43e8d4110b2 0x1aac05d808b0036) (w 0x1e40628059004a 0x2241cc81c08037 0x5b407b842d00fe 0x188c05d810d0036))) (q (q (w 0x37444f2401b80b2 0x1a9400d8a27110a 0x6e02c80bb004a 0x562010c0370f69) (w 0x259c09d40258036 0x1643e887a905a2 0x6c04c8025041e 0x6e00d87c1008e)) (q (w 0x16400d86a5001d 0x127c056400f808e 0x2262007c00f00b2 0x634417401b8616) (w 0x346c0028290804b 0x15440268552800b 0xcf413e8bde808f 0xa32026c3110546)))) (q (w 0x78c436405987c2 0x5fc43b40799136 0xae43008aa08113 0x69c07781b5005e) (w 0x68c28d402f8156 0x2ba41f4818f00c6 0x22b40f1887480c7 0x117))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17614299395578443004388766031320088580),(3,9798992004),(4,548888),(6,66527433515093),(7,983093),(8,125354191388688),(9,14631420108),(10,139104731570366),(11,14295441461),(12,7896161332229927927872),(13,1035945570361876582),(14,563017030140936269),(16,117108189724696),(17,4686036001857030864941),(18,14227628085),(20,11812520072),(22,7858997589071130058776),(23,15503909057),(24,14362550368),(25,990895282853200005),(26,76170738909532131192266790),(27,1876181),(28,1761473),(29,139649050722388),(30,16510140552),(33,299612623073542241224168251399),(34,39034340671495),(35,272378849014390140124105392172),(36,468430992672219143),(37,1761493),(38,1107991623823048864),(39,238718269719232517),(40,67076048461901),(41,2072769),(42,1368199),(43,314474552821496176064613228569),(44,563009331076177940),(46,1148544913338179732),(49,4685573364128561822003370215391236),(50,16510238855),(51,15503335559),(52,311998672742938943356127322137),(53,140203169316985),(54,1196169),(55,4612176957519572533273),(56,139102516093015),(57,20937876497287605657161592192580812820),(58,53882311630898),(59,15369347237),(60,1035897191648772182),(61,122609976590540),(62,54172004156271720790790975113199353881),(63,1187977),(64,1253513),(65,118209446772902),(67,35738087759892),(68,117656200593472),(69,1134976383652405334),(70,73753182891143735751909401),(71,563017579560869933),(73,572025879065714767),(74,68177841971287),(77,1000293939048362537184489840657),(78,127008023036094),(79,172881056735802094290874000286575810265134),(80,105013562023960),(81,138552828133500),(82,3578961118363446878225),(83,15052975560844552863820),(84,3837386693620959092741),(85,1892519),(87,4612140935321770827796),(88,490947339595644932),(89,1144053407936053374),(90,572014334193311791),(91,14832804046),(92,12953551001),(94,1139528367697166352),(95,84030084731409859696730118),(96,76470904491243965357588616),(97,125905893957768),(101,11611185204),(102,17114652807),(103,15503999174),(106,96768164659336),(107,50583239565331),(109,382835107062423557),(111,46733271146501),(112,123615875086319827846070289),(113,5598247137599339362155264351576068),(114,572025878663061551),(116,11141415048),(117,10000425012),(118,139104731570348),(119,12953370760),(121,314474250737655756293862178860),(123,83572547919905),(124,68723436593172),(125,127008022847654),(126,10000310324),(128,14295769220),(129,4095636603756207259692),(132,105561505751093),(136,1556615),(142,563003285842649141),(145,64685353331867150480482329),(146,876630),(148,145691330953243),(149,96768634437765),(150,869299194305052825),(151,572025879065534511),(152,14610384314609596538926),(153,8523422688881524326453),(154,139103053660244),(155,37782769240639186508480532),(156,563003285842657312),(158,127002116628567),(159,12953198727),(160,689131016330182780),(161,436896998315434009),(162,2129893194443745983889866337067028),(163,2435136860812551987206),(165,16980304085),(166,562985691106353184),(167,170158797820741759521592808424928622878724),(168,12684992564),(169,4021840609816753848364),(170,1139537714687279268),(171,17114497145),(173,33551455035463848864268334),(174,1393940871415209480192124480311017200570015750),(175,118211594543302),(176,32946918338680239438708780),(177,30226281675577079130800132),(179,68727664648261),(181,20937795367649191050651043086161362988),(193,572025876515356719),(195,1148544913874886709),(196,572010484829167641),(197,436884902009765913),(198,5704802357),(201,4612154448320548741165),(204,4612172460519162552345),(205,4464575992126815543303),(207,12953460909),(209,1450157),(210,9298028291448902524961),(211,1581233),(213,140754468700353),(214,106115624206510),(215,1433767),(216,4685936918815997894663),(219,161631296610310),(220,12953559207),(221,436862909226819591),(222,1139537709519003701),(223,140750441922720),(225,4686022491058282971183),(226,1745089),(227,1000293939749523462320833110033),(228,869291496784101529),(230,140752992198832),(231,1035945020404605024),(232,1393961288855806964047076799914599220410204164),(234,71335072380426778801750036),(235,2576175536712479175697799565393940),(236,97926681156481205154250756),(237,68725651234869),(238,122407133819733020384477188),(239,2576175536713659888930002244747324),(241,17114521721),(242,309515236287600690278674423861),(243,2515281263461055152098503842873376),(245,972895726811013252),(248,4649056922773817245740),(251,122406174318798821029650438),(252,16510337076),(253,53332153114644),(256,5608368711287790272536),(257,9334737114967692730421),(258,139103053758670),(259,14295408774),(260,307041168638461093199873425428),(261,140196055031904),(263,8322211925),(266,38388006931717495716503634),(267,9298194958170220077161),(268,135254628819142),(271,2028481146425487631770130080636948),(274,14630920328),(287,69826371084375),(290,144294180267732053650733324577071138226180),(315,1466420),(317,53332421566486),(320,490925348289355796),(324,37782916828106975730901013),(330,103365100077108),(331,135802303840308),(336,1556646),(344,572025875709927444),(349,4021840612566875078672),(352,140204712976574),(369,12685000756),(371,463922444504342535),(374,4685945929314459148375),(393,563017030140862524),(398,9371981942711529709673),(401,8275485590898055752009130818682912),(413,51682885181459),(415,17114554581),(422,139102583201888),(431,414377898989232148),(448,1468220762757849094),(456,127008023109798),(468,66801047699544089108652085),(479,15053020595190753755202),(482,8449171789044414685237),(485,69827377856572),(499,14429765779),(500,29139474259987),(502,382841706414252057),(514,671106171855609901),(550,1139531666433941652),(575,14499438108649850052614),(596,8486529200182671515712),(616,468430991934496847),(623,38388006931717495716503637),(645,10847153946333620658246),(653,1892524),(658,37782953708079925550268453),(667,572010484829118496),(690,9076599816266760175710),(694,972895726811005060),(698,3910998008641085620268),(699,15089828501747556081668),(715,9445868003702574022853),(722,1648386740299874350),(731,436899747228942415),(741,2097345),(745,8486529178192438960152),(749,2089153),(805,135802303709236),(825,9335178535360335151292),(838,262474421489161483201370275844),(851,262473817100029646079260827668),(858,1751936540138848260),(859,139102650105940),(860,68177841881175),(861,1787965337157812228),(863,1751958533056086060),(864,1823994134176776196),(865,3318039),(866,1842008532686258180),(868,2435051291319650533380),(871,3318025),(876,3252501),(877,963839045975851093),(880,1010196854899879905402200621122),(884,3219739),(888,3252517),(892,3252519),(894,3350823),(895,1769972931565568044),(897,1783483730447679532),(899,1819512527466643500),(900,1842030525603495980),(902,14352044320389790793794),(905,14499618272979467206722),(911,114905475432480),(913,1002751381052680664796064972806),(915,88255274419400942188396548),(916,563003284902903825),(918,68726724976693),(919,3318085),(923,3252551),(924,3318087),(927,2150158273189152981948456065581074),(928,14610298737421724516418),(936,67294743390343628106073905321132367893),(937,16980222145),(944,29140346839060),(963,544992186539229222),(996,122609573044256),(1018,1012666085185398941849200246788),(1024,2150098844208105591415719610859524),(1058,4612122903329531928601),(1064,15503999111),(1080,69827377619015),(1098,572025877991931983),(1105,175654130839355399),(1111,463924093772251215),(1112,1139548160517644462),(1115,69827377741886),(1116,51682885672982),(1123,15503843494),(1133,1067469668241670228),(1143,382845004546236437),(1145,1148557009576755388),(1148,98531513050719486512644174),(1155,127008962699430),(1162,69827377872958),(1172,12819243173),(1173,140204713083100),(1181,262470492037476332793191841836),(1185,2576168108166656024956687278940204),(1190,38388006918186353922916405),(1211,1745043),(1213,130857387475110),(1217,11678351515),(1237,38387896237737305700835372),(1245,31435871794158843229233184),(1247,3837386691973973352455),(1249,3837386693622905561120),(1250,9335092953771664892092),(1251,9335151509363718848605),(1252,32040223973969267557703684),(1255,572010484829143110),(1257,16980336855),(1259,16980091054),(1261,67792777977970753722514664202713972768),(1267,140751247114413),(1269,69827377725500),(1284,572010484829167686),(1286,292763115857379348),(1293,436900846203306001),(1297,563007134804615245),(1305,382835108740366361),(1308,4685909895017532907553),(1309,119861197504711),(1320,436884902144081945),(1334,14905541226988472623148),(1368,572025878663061566),(1373,134155788370125),(1387,382843355748802580),(1396,3173137230899041058820),(1398,572010485097603104),(1408,936845490254913669),(1412,15369609380),(1415,16912310332),(1417,8389484636),(1422,563009331411722260),(1431,32039854998555396720312336),(1449,3837386691975785865248),(1461,141295700901952),(1470,572025876515348512),(1471,108312969494662),(1474,84122639843412),(1475,15503909077),(1480,572024229395554366),(1482,123314344747336099095494722),(1499,15089733919008555704326),(1500,21103644601263457654040081686669410348),(1513,122408425186410819356295234),(1520,1040453574143295654),(1538,468430992672694351),(1548,563017030878896181),(1600,9335178535360133562461),(1604,129757741752484),(1611,139103590695076),(1612,88255274473445787856699396),(1626,130857387614374),(1647,69825498636355),(1656,382835107532316694),(1664,292766964148019217),(1665,10847153946333888954374),(1670,2576128491667288936085707345477676),(1672,563017029805056045),(1682,68723436593188),(1684,563003285440184340),(1687,572025879535558743),(1689,1433766),(1697,3468379737510098706453),(1713,15503556774),(1729,1139532215585275928),(1744,572024229798355023),(1753,10738671749),(1768,4612122914324849532953),(1769,436884902143983641),(1776,37480611406061045989883948),(1782,454899300049461268),(1800,68726725247027),(1815,14905446628856040955950),(1836,1564844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2671181 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3c237813d0035 0x25e39f85248123 0x21b404cc0391045 0x245408188b6815b) (w 0x2ee15880f90aea 0xc44062c2230359 0x15ac697887c81eb 0x2ac0ff8d628207)) (q (w 0x15c3a8887b14da 0xf7c1948109129a 0x190460c82d113d6 0x20b40f1881c823f) (w 0x5260f188848277 0x25c0f2415990d2 0x349439681db097e 0xc0c6e9409784e2))) (q (q (w 0x82c44240b5816a 0x78c4294165801e 0xa0402c41699066 0x14245be405985aa) (w 0x368425f8bb91276 0x14640c9416d8c82 0x44c020811882eb 0x4ce1f3813282fb)) (q (w 0x2fa0bfc4db0899 0x2fe089811902fa 0x21aa0c2c0ab12f5 0x208a0cbc89103c6) (w 0x20720cec89900a6 0x6745c381a180a6 0x73409a81aa8353 0x6a440d81a70d5e)))) (q (q (q (w 0xbc41541a9833a 0x6740d481ab90ea 0x130c5c8815a8353 0x3cc06b8649055e) (w 0x36c4008ae91bc2 0x44c08c817d15da 0x28e41af40f381ba 0x3746f08575051a)) (q (w 0x1a1c2cc81848367 0x6cc13886490412 0x1c7a079c0dd01e6 0xd6c38d83b117a6) (w 0xa3422a84c305b2 0x2ba413980c701ae 0x4640be805b01b6 0x8920c2c0dd0226))) (q (q (w 0x2f8427c81b380fe 0x5c402980ab0f1a 0x7a40d0838b030a 0x6ac0d0838b01e6) (w 0x207a079c19d0352 0x3cc434819d005e 0x8643a98012805f 0x18ac0d381cd0716)) (q (w 0x2245b5808b0276 0xbe007802f00f2 0x38bc49d8bd31435 0x3cc18180a481e7) (w 0x9cc06b828d0986 0x36c1128ae90f32 0x44c576817d00b6 0x217406e83ed0232))))) (q (q (q (q (w 0x6c44c804b13a6 0x19ca052c00f02e6 0x17e42f582fb026a 0x33c28d8391196a) (w 0x122a079c38b0156 0xd6c4e283b10f92 0xa3422a84bb058e 0x2ba413980c701ae)) (q (w 0x44c0be805b01b6 0xe2c07980dd0232 0x68c4f3807a81af 0x2ac28d839117c2) (w 0x18bc1c580d70d66 0x214203dc00f0c62 0x4ac45880070bf2 0x2ac0f981a30b1a))) (q (q (w 0x35e05589771ac6 0x5f402d80db00c5 0x215c06e81190226 0x29403d887501ae) (w 0x18e33d832902e6 0x18042cc84e10ac9 0x2ac0678cb517c2 0x81203dc38b0c56)) (q (w 0x21a2052c67309aa 0xbc031887b00f6 0x17ac4eb80a480c7 0xe4407d8cb50bf2) (w 0x1e41c580ab019e 0xea4479407b801e 0x184417f8a51058e 0x1ec43b81570582)))) (q (q (q (w 0x59400780790652 0x3c01780630116 0x2e1c417402f824a 0x18e41f8833031a) (w 0x9cc1f480c70289 0x46402080db15d2 0xba03dc0dd19e2 0x14c40d402f80c6)) (q (w 0x1ee0b9807a814b 0x3dc06bc9d30365 0x3c04886b881e7 0x2dc103805c8123) (w 0x17605588c7019a 0x2460518091115a 0xbc23782030036 0x5fc42e402f801e))) (q (q (w 0x21ea05bc0d101ba 0x1d8404c82cf0316 0x20a04cc899016e 0x7fc05580cf0c02) (w 0x20e01780990716 0x1c04280ff0181 0x552042c17912ee 0xa441ad886b031e)) (q (w 0x215c06e8ad71bda 0x1e4c03f8067010a 0x68416781ff1a02 0x20c00d802f037a) (w 0x24443a402f801e 0x3c041801b005e 0xbe02988208037 0xa340ea82c71901)))))) (q (q (q (q (q (w 0x183c04685f901ba 0x19dc16380de80cf 0xf6c25d84bd1392 0x178c6d0845508a6) (w 0x2342fc80670bba 0x374017860f0b0a 0x1bf439a807c805f 0x1a9c2618b950e26)) (q (w 0x14640928aed16a6 0x5c406b878c80cf 0x3c033802e80ff 0x271a017c0dd024a) (w 0xa340ea808d058e 0x12a40b1860f0b0a 0x36c020802f0ac6 0x14c03f8cf10232))) (q (q (w 0x942a480a501ba 0xbe007801b0296 0x3c01780390275 0x1c4052402f8342) (w 0xbe007802f041e 0x1f203fc0950249 0x9cc64c851916a6 0x1be405f810b00be)) (q (w 0x1b3c36187390de2 0x4640be87070e06 0x3c0438a0d0226 0x38bc04d407d82e6) (w 0x2dfc222815e8107 0x2aec64b80131476 0x6ec02485170a7a 0x5cc04186c1007e)))) (q (q (q (w 0x216c46d860f016a 0x1e4404186c10336 0x36406989d30366 0x5cc05a807d01ba) (w 0x1fc0a5802508de 0xfe00d802f001e 0x17fc0098a3b02bd 0x3b2009cc971612)) (q (w 0x274c009c01300ee 0x158c03d885b0c5e 0x11bc0a58025007e 0xfe007801b005e) (w 0x31c1f489c3043d 0x1ec574807d04e6 0x33c408c80db0082 0x5a40a5886701ba))) (q (q (w 0x11bc0f1807f007e 0xbc0b9800f0036 0x45c0418060807f 0x11fc57486c10d96) (w 0x34c01b886b0336 0x5cc05a807d01b2 0x1de00780711066 0x1dc2b1803710d5)) (q (w 0x1f203bc00f00e2 0x20a042c85701ba 0xed405e805b0e46 0x10dc4e7837b0366) (w 0x144c0f384190946 0x13a40d885370676 0x5cc05a8085041e 0x215a02dc077004a))))) (q (q (q (q (w 0x79a041c02500f6 0x83c274853705da 0x94250805b0106 0xbc0b9863100ee) (w 0x1fc007803f0036 0x136c495402f801e 0x3c038861110ee 0x16c0ab80b280b7)) (q (w 0xbe007803f005e 0x3740b187271465 0x16e029881e807f 0x1cbc0ee80c703b1) (w 0xfc37686f30d6a 0x10c3c3403f81ba 0x10e00780dd008a 0x11c681859b0701))) (q (q (w 0x42c02785e100e3 0x1ce436180030002 0x21c37f86f70e0e 0x228c2aa4001824a) (w 0x1b04001c0450092 0x464c85e104e6 0x49438386bf0dda 0x1b2408a4001810e)) (q (w 0x9cc0c8800315d2 0x5bc14682910bc2 0x60008a0d059e 0x1bdc383873900e1) (w 0xbc35b40038dfe 0x13c439b8762808b 0x191c2a883f911f2 0xc0c343868b0bb2)))) (q (q (q (w 0x37b400140498b3a 0xfb400085190086 0x494024804501ba 0x6c017805b08de) (w 0x5f408281f68003 0xd32001c1130232 0x6017800f0002 0xbc2a481cf10b1)) (q (w 0x10e00d800f0002 0x46406d8041007d 0x3cc01fc0dd0226 0x158c017805b0086) (w 0xd3400d800f0002 0xbc41b802f001e 0x3c0a4834c8003 0x2192000c02f0002))) (q (q (w 0xa2017c0010096 0x25dc0d6806d035e 0x69c000882b0622 0x10600088651056) (w 0xdec01b85970761 0x25dc4e7859900da 0x79c20c8437047e 0x5cc35985370a26)) (q (w 0x213c31880410652 0x13a4432867b1142 0x3c000802f10ea 0x1065808006805f) (w 0x69401f856300cd 0x6c0c480dd1056 0x4427802f001e 0x1ec05a807c807f))))))) (q (q (q (q (q (q (w 0x4450884f007e 0x6c017818901ba 0x20aa017c0011106 0x401788ad0bb6) (w 0x270c0018706807f 0xdc0d9888f0f3e 0x152410b8087141a 0x213c045833f02e6)) (q (w 0x22b400781571142 0x6dc2d280348007 0x2d4c23f86f70ee6 0x223c28c819b1386) (w 0xfc0b98003006e 0x22b40ab8217109e 0x6c000802f0a92 0x60008883001e))) (q (q (w 0x604136813f0081 0x2e1c2e5881c8007 0xbe0e2881c8037 0x215a01ac0ad170e) (w 0x2c201fc81b0072 0x1bc22c80af0056 0xd401f84c50332 0x1aca015c0010562)) (q (w 0x3c318801b038a 0xac06e80ad007e 0x6e33d80010cb6 0x14da015c0f903ad) (w 0xd627488711a86 0xd40ad811d013d 0x34bc45b801d0056 0x337c08184e901ca)))) (q (q (q (w 0x6e00086410036 0x42402b8cdf00c5 0x6e000801b0652 0x3c0f18b8710cd) (w 0x2ac4838132806b 0x55c01b81868083 0x4ec02088770087 0x106007801b00f2)) (q (w 0xd4091805d10ed 0x1e402080011ba2 0x226a01ac00f0036 0x3a2020c8230bb6) (w 0x25dc036805d0076 0xd402081430156 0x55c433403b8036 0xd40a1803b0083))) (q (q (w 0x1e6201dc00f0036 0x5740d981070376 0x20fc44d833f00d2 0xca408481430082) (w 0x5cc0a682d10316 0x1b406a4045801e 0x63c02280ab12ee 0x89c12381f11a4a)) (q (w 0x2114084818b029a 0xec19482d102e6 0x6c01a81430082 0xa00dc00f0002) (w 0x20840088797085a 0x46025802e8007 0x582017c0dd007d 0x2bc22c843302ce))))) (q (q (q (q (w 0x34a4262819900de 0x368401782b1007e 0x4401280010c82 0xe404440118036) (w 0x4600780110276 0x15c012804b1065 0x25a012c3290212 0x65c2b1851916a6)) (q (w 0x131c0c785791912 0x76c692872d01a6 0x3c020816901f2 0x534113802503e2) (w 0x374442281090316 0x4419482d102e6 0x27aa008c01b0002 0x1aec1df8131097e))) (q (q (w 0x7401580d9176e 0x13a402b833b116e 0x337c6d0810301ca 0x1b82012c6410362) (w 0xcec093402b898e 0x138c21b8643095a 0x14240a7847a805f 0x1344289403584f6)) (q (w 0x1784681403b89ce 0x7c289828f08e6 0x3842bb8749083e 0x12fc015870d0dfa) (w 0x44c0838119098e 0x3844147403f8076 0x7e02f801f0576 0x15dc3648729077d)))) (q (q (q (w 0x11cc0b5801f803e 0xfc287851509c6 0x46407c80250076 0x3c0898105020e) (w 0xe01b8002807f 0xa3a022c02b01c2 0x144c2f1841b028e 0x7a024c4e7115e)) (q (w 0x114287851509c6 0x94020803f0ac6 0x41c08280490286 0x7e00781190226) (w 0x1b140018195026d 0x167c37f403f8056 0x142c2ef86f70aa2 0xcec01f837d115e))) (q (q (w 0x94020850905ce 0x7c0b880f90286 0x2a201fc00f00b2 0x4a40644045832a) (w 0x114364806104e6 0x138c2398471022a 0x1ba43a5404586fe 0x288c597841f005e)) (q (w 0x940b580450a1a 0xbe007805901f2 0xbc022cc050b6d 0x10401f80030a32) (w 0x7c0b88143004a 0xa017c00f00b2 0x7c0b8802f0ac6 0x50c012804100b2)))))) (q (q (q (q (q (w 0x15dc0dd401f801e 0xc8a017c0d9176e 0xbe394802f0056 0x15dc2ef89bf022d) (w 0xac3468bb70fea 0x34c06c84c7097e 0x288c001402b8076 0x143c28a84e3165e)) (q (w 0x10401d802f0056 0x7c0078143004a 0x1040178002807f 0x158c00f8143004a) (w 0xa017c00f007e 0xbc27385130836 0x94020803f0ac6 0x1a32017c00f0286))) (q (q (w 0xc0b582890af6 0x3c0ed80d301b2 0x1260478d10807f 0x158c28c8045007d) (w 0x9ec01a80490006 0x3640178171021e 0x50c0128041003e 0x71440b4003801e)) (q (w 0x401280410006 0x3c00d80110286 0xcc0cf89828007 0x134080833d035e) (w 0x12ec163862902f6 0x2c4c58788a50622 0x10432d80030212 0x440078143004a)))) (q (q (q (w 0x1a2001c0010036 0x4240b9802b0ac6 0x179200fc00f0652 0x191400f834f06a2) (w 0x7c413880f903b6 0x4240c5814d044e 0xca41688173108a 0x6c00880250006)) (q (w 0xe440f40038002 0x2212008c00310d2 0x3c43d881f0086 0x207c0d380f48037) (w 0x216200dc01b0176 0x37440f801f838a 0xc000801b004b 0x8540628d0c8037))) (q (q (w 0x7c006843100a2 0x20dc40f81a70622 0x3c02c80f90c82 0x1aa40df401f804a) (w 0x176c442402582f6 0x4400d801f103e 0xc43e80030002 0x178c44a89aa8023)) (q (w 0x47c02c828d1a1a 0x42441b894d0602 0xf7c0c186410652 0x6e16889eb0796) (w 0x55a00fc1b301ed 0x21ec442802b80ba 0xc008800f0036 0xb9c400401b8002))))) (q (q (q (q (w 0x340a017c3bd09da 0xbc49d868d0016 0x9cc0ca86f70ac6 0xa4437f81530bc2) (w 0x4240438059051a 0xf7c049812f0652 0x3c16889eb0796 0x71c0d987948017)) (q (w 0x20dc0ef87510946 0x24c1ef800b01ba 0x42416889eb0796 0xf7c053400b8652) (w 0x9c43968bb700ea 0x3dc12281d10336 0x364069833f0366 0xca4084883705a2))) (q (q (w 0x21e428c81930896 0x22140ab81cf006e 0xc00d800b0a92 0xbe00780010022) (w 0x1cc199833f003d 0x21e428c8193005e 0x22140ab8037039e 0x42400d85490016)) (q (w 0xb441948003001e 0x2162005c0010022 0x37400dc8690096 0x1200fc00b0006) (w 0x2b5c148852d0306 0x37c02c8125163a 0x44001801b05a2 0x56400f800b0002)))) (q (q (q (w 0x600780030016 0x5d426381c302d9 0x1edc2e9851913d6 0x1ebc0108037170e) (w 0x19043dc80090626 0x1ecc00781e30f82 0xe43d440038002 0xe0008003000b)) (q (w 0x1ec400182d10009 0xe2c04e40038002 0x1a0c5ca850e800b 0x174c28c804716a6) (w 0x1ee438480090f6a 0xc0400280150f6e 0x924199862f05fe 0x1e1407b83390496))) (q (q (w 0x52c4e987af0366 0x1efc00781e30f82 0x43d880030f66 0x2e02987a8800b) (w 0x400187bf000a 0x17ac6c18672800b 0x33c4638cb50bf2 0x24ea008c38b0156)) (q (w 0x270c5a9870913b6 0x243da85d30a32 0x1edc00787af0f72 0x18bc00880130002) (w 0x78c3e08aed13a6 0x40a587af001e 0xb1c16782c901ee 0x1efc4e981b3000a)))))))) (q (q (q (q (q (w 0x43d880030f66 0x400187bf0016 0x1600087b28007 0x3a005c003027a) (w 0x400587c10056 0xb440b689ea8017 0x4600087b90012 0x7400881c50f51)) (q (w 0x1464320802301ca 0x112c010802d0402 0x3c000800b0f6e 0x46002800309d2) (w 0x4e10784df0019 0x13a400980110f5d 0x14000800b0f6e 0x38a008c00f0006))) (q (q (w 0x349432286d9004e 0x1ca403981f10e82 0xec19981391376 0xcfc0d9878501ee) (w 0x8428c81930f72 0xb4400587b7005a 0x112c10080090f52 0x400887c102ae)) (q (w 0x940078003000a 0x55c22582010142 0x3c00080110f82 0x20401e40018006) (w 0xe000862d0156 0x13a40fd88ef1171 0x5c00040059412 0x4b40dc82a08017)))) (q (q (q (w 0x6bc06181c88023 0xf1441680ef034e 0x83c0188081063a 0x2c0358867001a) (w 0x36000800f0006 0x62002c00510b9 0x13a4007881b09be 0x250c202811a8027)) (q (w 0x27ac26384bf02ee 0x14040801305a2 0xc086800909d2 0x3432080010016) (w 0xa2002c0010062 0x2615080e91252 0x1540bb8b850235 0x83c00080810012))) (q (q (w 0xbfc0084005800a 0x3400081a71562 0x360008031000a 0x1400680530145) (w 0xc4c43440058016 0x21dc320885705a2 0x3c001800b00d6 0xb1c05c400d800a)) (q (w 0x1b6c000887713d6 0x3c035800d103a 0xc002800b10ae 0x50402a80088007) (w 0x2046d9811b01ce 0xe000800302ee 0x39c07881eb0ad9 0x424a80810242))))) (q (q (q (w 0xe0a880018006 0xa52002c00103f1 0x413b40098002 0x3600082e28017) (w 0x192a007c001052d 0x407540118002 0x5600080fc8027 0x1a000c0010195)) (q (w 0x34ca003c013002a 0x440024013835e 0x32002c111000e 0x1a002c0050026) (w 0xc007800900ca 0x2c0028e590002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h78 h79 h81 h91 h92 h100 h112 h116 h120 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2671181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4037,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u37 Z1974 37),(R u121 Z2943 121)⟩,⟨⟨(R u100 Z187 100),(R Z4138 u112 112),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u121 Z1280 121),Z2217,Z3227⟩,⟨(R u78 Z504 78),Z1557,(R u79 Z2427 79),Z3519⟩,⟨(R u79 Z811 79),(R Z1787 u36 36),(R Z2776 u56 56),Z3870⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R u120 (R u100 Z2043 100) 120),(R u121 Z3028 121)⟩,⟨⟨(R Z349 u69 69),Z4158,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R Z2272 u112 112),(R u120 Z3292 120)⟩,⟨(R (R Z615 u75 75) u92 92),(R u91 (R u79 Z1596 79) 91),Z2541,Z3608⟩,⟨Z923,(R u100 Z1851 100),Z2826,Z3917⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R u57 Z3106 57)⟩,⟨(R u1 Z414 1),(R u85 Z1487 85),Z2335,Z3325⟩,⟨(R u78 Z707 78),(R Z1655 u92 92),(R Z2590 u116 116),Z3665⟩,⟨(R u91 Z971 91),(R u101 Z1889 101),(R u120 Z2893 120),Z3939⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4119,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1222,Z2158,Z3178⟩,⟨(R Z480 u14 14),Z1530,Z2382,Z3425⟩,⟨(R u79 (R Z771 u75 75) 79),Z1732,(R Z2645 u116 116),Z3752⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),(R u57 Z2927 57),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4042,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1083 21),(R u101 Z1987 101),(R u121 Z2974 121)⟩,⟨⟨(R u78 Z287 78),Z4142,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1305,(R Z2221 u75 75),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z533 u15 15) u27 27),(R u91 Z1580 91),Z2439,Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1798 100),(R u120 Z2792 120),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4076,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),(R u100 Z2050 100),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z375 u136 136),Z4165,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u37 Z2284 37),(R u120 Z3299 120)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1606,Z2553,Z3613⟩,⟨Z927,(R u100 Z1859 100),(R u120 Z2838 120),Z3925⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4094,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1190,Z2112,(R u57 Z3118 57)⟩,⟨(R Z429 u137 137),Z1501,Z2346,Z3351⟩,⟨(R u78 Z717 78),Z1659,Z2594,Z3689⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),(R u120 Z2901 120),Z3989⟩⟩,⟨⟨⟨Z175,(R Z4124 u112 112),Z175,Z175⟩,(R u120 Z1226 120),Z2167,(R (R Z3183 u58 58) u190 190)⟩,⟨Z489,Z1537,Z2388,Z3443⟩,⟨(R u79 (R Z775 u75 75) 79),(R u100 Z1750 100),(R u37 (R u21 Z2710 21) 37),Z3800⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),(R u121 Z2931 121),(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R u121 Z2978 121)⟩,⟨⟨(R Z296 u69 69),Z4147,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2253,Z3247⟩,⟨Z567,(R u91 (R u79 Z1585 79) 91),(R (R Z2459 u64 64) u176 176),Z3557⟩,⟨Z900,Z1808,Z2796,Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),(R u57 Z2067 57),Z3052⟩,⟨Z400,(R u21 Z1452 21),(R u101 Z2310 101),(R u120 Z3308 120)⟩,⟨(R u78 Z651 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3641⟩,⟨(R Z933 u81 81),(R (R u100 Z1867 100) u116 116),(R u120 Z2842 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨Z459,Z1513,Z2361,Z3359⟩,⟨(R u78 Z721 78),(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u59 59) u179 179),Z3694⟩,⟨Z1021,(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2908 u116 116) 120),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z179,Z4128,Z179,Z179⟩,(R u57 Z1242 57),Z2181,Z3206⟩,⟨(R u78 Z496 78),Z1541,(R Z2404 u15 15),Z3491⟩,⟨Z795,(R u100 Z1754 100),(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,(R u121 Z2935 121),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4066,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1108 85),Z2011,(R u121 Z2982 121)⟩,⟨⟨(R u79 Z335 79),Z4152,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1337 u92 92),(R u100 Z2263 100),Z3261⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1589 79),(R u57 Z2490 57),Z3602⟩,⟨(R Z906 u20 20),(R u100 Z1845 100),Z2806,Z3911⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4086 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R (R Z3102 u92 92) u116 116)⟩,⟨Z405,(R u21 Z1462 21),Z2325,Z3319⟩,⟨(R u78 Z698 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2574,Z3649⟩,⟨(R u91 Z967 91),(R u37 Z1875 37),Z2858,Z3934⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4115 u112 112),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u120 Z1218 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3155⟩,⟨Z473,(R Z1524 u14 14),(R u78 Z2373 78),Z3415⟩,⟨(R u79 Z759 79),(R u101 (R u65 Z1704 65) 101),Z2639,Z3742⟩,⟨(R Z1038 u116 116),(R u37 Z1908 37),(R u57 Z2923 57),Z4006⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4133 u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3210⟩,⟨Z500,(R u78 Z1545 78),(R u79 Z2421 79),Z3501⟩,⟨(R u79 (R u78 Z805 78) 79),Z1763,Z2753,Z3825⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),(R u121 Z2939 121),(R Z4032 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4039,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1078 21),(R Z1983 u167 167),(R u121 Z2944 121)⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z4139 u112 112),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1288,(R Z2218 u75 75),Z3231⟩,⟨Z505,Z1562,(R u79 Z2428 79),Z3521⟩,⟨(R u78 Z814 78),(R Z1788 u36 36),(R Z2777 u56 56),Z3871⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1129,(R u100 Z2044 100),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,(R (R u91 Z1389 91) u92 92),Z2276,Z3294⟩,⟨(R (R Z616 u75 75) u92 92),(R u91 Z1597 91),Z2547,Z3610⟩,⟨Z924,(R u100 Z1853 100),(R Z2829 u56 56),Z3920⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4091,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨(R u1 Z415 1),(R u85 Z1488 85),Z2340,Z3326⟩,⟨(R u78 Z712 78),Z1656,(R Z2591 u116 116),Z3666⟩,⟨Z972,(R u101 Z1890 101),(R u120 Z2894 120),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z172,Z4121,Z172,Z172⟩,(R u120 Z1223 120),Z2164,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z481 u14 14),(R u78 Z1532 78),Z2383,Z3427⟩,⟨(R u79 (R Z772 u75 75) 79),(R Z1734 u36 36),Z2649,Z3753⟩,⟨(R u21 Z1045 21),(R u101 Z1933 101),(R u57 Z2928 57),(R Z4019 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4043,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1084 21),(R u101 Z1995 101),(R u121 Z2975 121)⟩,⟨⟨(R u78 Z288 78),Z4143,(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2222 u75 75),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z538 u15 15) u27 27),(R u79 Z1582 79),Z2444,Z3546⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1799 100),(R u120 Z2793 120),Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4077,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),(R u120 Z2053 120),(R u121 Z3039 121)⟩,⟨⟨(R Z377 u136 136),Z4166,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u91 (R Z1393 u75 75) 91),(R u37 Z2287 37),(R u120 Z3301 120)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1608,Z2557,Z3632⟩,⟨Z929,(R u100 Z1862 100),(R u120 Z2839 120),Z3926⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4097,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1196,Z2117,Z3129⟩,⟨(R u65 Z437 65),Z1504,(R Z2351 u14 14),Z3352⟩,⟨(R u78 Z718 78),(R u37 (R u1 Z1666 1) 37),Z2600,Z3690⟩,⟨(R Z985 u81 81),(R u101 Z1896 101),(R u120 Z2905 120),Z3990⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4125,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u120 Z1227 120),Z2168,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z491 78),(R u78 Z1538 78),Z2390,Z3447⟩,⟨(R u79 (R Z776 u75 75) 79),(R u100 Z1751 100),(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨(R u21 Z1052 21),(R u101 Z1938 101),(R u121 Z2932 121),(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),(R u101 Z1999 101),(R u121 Z2979 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4148,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1331,(R u100 Z2257 100),Z3258⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u91 Z1586 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3559⟩,⟨Z901,Z1809,Z2797,Z3908⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4083,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1156 85),(R u57 Z2070 57),Z3090⟩,⟨Z401,(R u21 Z1455 21),(R u101 Z2311 101),(R Z3313 u112 112)⟩,⟨(R u78 Z654 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3642⟩,⟨(R Z934 u81 81),(R (R u100 Z1868 100) u116 116),Z2850,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4101,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1215 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨Z462,Z1515,(R u78 Z2362 78),Z3380⟩,⟨(R u78 Z722 78),(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u59 59) u179 179),Z3697⟩,⟨Z1027,Z1905,(R u120 Z2909 120),Z4001⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4130,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1245 57),Z2188,Z3207⟩,⟨(R u78 Z497 78),(R u78 Z1542 78),(R Z2406 u15 15),Z3495⟩,⟨Z796,Z1755,(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R u121 Z2936 121),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4068,Z35,Z35⟩,(R u85 Z1109 85),Z2020,Z2998⟩,⟨⟨(R u79 Z343 79),Z4153,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1338 u92 92),(R u100 Z2264 100),Z3262⟩,⟨(R (R Z612 u75 75) u92 92),(R u91 (R u79 Z1591 79) 91),Z2511,Z3603⟩,⟨Z920,(R u100 Z1846 100),Z2823,Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),Z2086,(R (R Z3103 u92 92) u116 116)⟩,⟨Z406,(R u85 Z1475 85),Z2329,Z3321⟩,⟨(R u78 Z702 78),Z1640,Z2586,Z3651⟩,⟨Z968,(R u37 Z1879 37),(R u120 Z2887 120),Z3935⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,Z1219,Z2144,Z3158⟩,⟨Z474,(R Z1525 u14 14),(R u78 Z2374 78),Z3417⟩,⟨(R u79 Z760 79),Z1712,(R Z2641 u116 116),Z3746⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1910 37),(R u57 Z2924 57),Z4011⟩⟩,⟨⟨⟨Z184,(R Z4134 u112 112),Z184,Z184⟩,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211⟩,⟨Z501,(R u78 Z1546 78),(R u79 Z2424 79),Z3505⟩,⟨(R u79 (R u78 Z806 78) 79),Z1765,Z2770,Z3854⟩,⟨(R u85 Z1073 85),(R u37 Z1970 37),(R u121 Z2940 121),(R Z4033 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4040,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R u121 Z2945 121)⟩,⟨⟨(R u78 Z284 78),(R Z4140 u112 112),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1293,(R Z2219 u75 75),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z516,(R (R Z1574 u15 15) u27 27),(R Z2429 u112 112),Z3522⟩,⟨(R u78 Z815 78),(R u100 Z1796 100),(R u120 Z2790 120),Z3895⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4073,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1130 21),(R u120 Z2047 120),(R u121 Z3036 121)⟩,⟨⟨Z372,Z4160,Z372,Z372⟩,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R u37 Z2278 37),(R u120 Z3295 120)⟩,⟨(R Z617 u92 92),(R u91 (R u79 Z1598 79) 91),Z2548,Z3611⟩,⟨Z925,(R u100 Z1855 100),(R Z2830 u56 56),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨(R u1 Z420 1),Z1496,Z2341,Z3327⟩,⟨(R u78 Z714 78),(R Z1657 u92 92),Z2592,Z3668⟩,⟨(R u91 Z979 91),(R u101 Z1891 101),(R u120 Z2899 120),Z3983⟩⟩,⟨⟨⟨Z173,Z4122,Z173,Z173⟩,(R u120 Z1224 120),Z2165,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z484 u14 14),Z1533,Z2385,Z3428⟩,⟨(R u79 (R Z773 u75 75) 79),(R Z1735 u36 36),(R (R (R Z2672 u20 20) u36 36) u56 56),Z3756⟩,⟨(R u21 Z1046 21),(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4044,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R u121 Z2976 121)⟩,⟨⟨(R u78 Z291 78),Z4145,(R u78 Z291 78),(R u78 Z291 78)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2251 100),Z3241⟩,⟨Z565,Z1583,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3553⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1800 100),(R u120 Z2794 120),Z3903⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),(R u120 (R u100 Z2056 100) 120),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z391,Z4167,Z391,Z391⟩,Z1447,(R Z2299 u173 173),Z3303⟩,⟨(R u79 (R u78 Z647 78) 79),Z1609,Z2560,Z3635⟩,⟨(R Z930 u81 81),(R (R u100 Z1865 100) u116 116),(R u120 Z2840 120),Z3927⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4098,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1205 u20 20) u56 56),Z2124,(R u121 Z3132 121)⟩,⟨(R u65 Z441 65),Z1507,(R Z2353 u14 14),Z3353⟩,⟨(R u78 Z719 78),(R u37 (R u1 Z1672 1) 37),Z2606,Z3691⟩,⟨Z1016,(R u101 Z1898 101),(R u120 (R Z2906 u116 116) 120),Z3995⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4126,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u120 Z1228 120),Z2169,Z3198⟩,⟨(R u78 Z492 78),Z1539,Z2394,Z3488⟩,⟨Z777,(R u100 Z1752 100),(R u37 (R u21 Z2719 21) 37),Z3813⟩,⟨(R u21 Z1053 21),(R u101 Z1939 101),(R u121 Z2933 121),(R (R Z4025 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4049,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z2980 121)⟩,⟨⟨(R u79 Z331 79),Z4149,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1335 u92 92),(R u100 Z2258 100),Z3259⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u79 Z1587 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3560⟩,⟨Z903,Z1811,Z2799,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),(R u57 Z2074 57),(R Z3099 u116 116)⟩,⟨Z403,(R u21 Z1456 21),(R u101 Z2313 101),Z3317⟩,⟨(R u79 Z656 79),(R (R Z1630 u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3644⟩,⟨Z936,(R (R u100 Z1869 100) u116 116),Z2851,Z3932⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4102,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1216,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z463,Z1518,(R u78 Z2365 78),Z3390⟩,⟨(R u78 Z723 78),(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u59 59) u179 179),Z3703⟩,⟨(R Z1036 u92 92),(R u37 Z1906 37),(R u120 (R Z2910 u116 116) 120),Z4003⟩⟩,⟨⟨⟨Z181,Z4131,Z181,Z181⟩,(R Z1256 u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3208⟩,⟨(R u78 Z498 78),(R u78 Z1543 78),(R Z2408 u15 15),Z3496⟩,⟨Z797,Z1756,(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),(R u121 Z2937 121),(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),Z2026,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z344 79),Z4156,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1339,Z2265,Z3263⟩,⟨(R Z613 u75 75),(R u91 Z1592 91),(R u121 Z2516 121),Z3604⟩,⟨Z921,(R u100 Z1848 100),Z2824,Z3915⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,(R u85 Z1168 85),(R u121 Z2093 121),(R (R Z3104 u92 92) u116 116)⟩,⟨(R u1 Z408 1),(R u85 Z1478 85),Z2330,Z3322⟩,⟨(R u78 Z705 78),(R Z1653 u92 92),(R Z2588 u116 116),Z3661⟩,⟨Z969,(R u37 Z1882 37),(R u120 Z2888 120),Z3937⟩⟩,⟨⟨⟨Z146,Z4117,Z146,Z146⟩,Z1220,Z2147,Z3166⟩,⟨Z475,Z1527,(R u78 Z2375 78),Z3420⟩,⟨(R u79 Z765 79),Z1729,(R Z2642 u116 116),Z3747⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1911 37),(R u57 Z2925 57),Z4013⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4135 u112 112),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u121 (R u91 Z1274 91) 121),Z2201,Z3225⟩,⟨(R u78 Z502 78),Z1548,Z2425,Z3506⟩,⟨(R u79 Z808 79),Z1782,Z2771,Z3866⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1971 37),(R u121 Z2941 121),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4041 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),(R u101 Z1986 101),(R u121 Z2973 121)⟩,⟨⟨Z286,Z4141,Z286,Z286⟩,Z1296,(R Z2220 u75 75),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z521,(R (R Z1579 u15 15) u27 27),Z2437,Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1797 100),(R u120 Z2791 120),Z3898⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z3037 121)⟩,⟨⟨(R Z374 u136 136),Z4161,(R Z374 u136 136),(R Z374 u136 136)⟩,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u37 Z2281 37),Z3297⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1599 79),Z2551,Z3612⟩,⟨Z926,(R u100 Z1857 100),(R u120 Z2837 120),Z3923⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4093,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨(R u1 Z421 1),Z1500,Z2343,Z3328⟩,⟨(R u78 Z716 78),(R Z1658 u92 92),(R Z2593 u116 116),Z3670⟩,⟨(R u91 Z980 91),(R u101 Z1894 101),(R u120 Z2900 120),Z3987⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4123,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1225,Z2166,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z486 78),(R u78 Z1536 78),Z2387,Z3430⟩,⟨(R u79 Z774 79),(R u100 Z1749 100),Z2700,Z3773⟩,⟨(R u21 Z1049 21),(R u101 Z1936 101),(R u121 Z2930 121),(R Z4021 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4045,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1102 u150 150),(R u101 Z1997 101),(R u121 Z2977 121)⟩,⟨⟨(R u78 Z293 78),Z4146,(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2252,Z3246⟩,⟨Z566,(R u91 Z1584 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3555⟩,⟨Z883,(R u100 Z1801 100),(R u120 Z2795 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4081,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1143 21),Z2064,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z392,(R u21 Z1449 21),(R u101 Z2304 101),(R u120 Z3305 120)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1614,(R (R Z2562 u58 58) u178 178),Z3639⟩,⟨(R Z932 u81 81),(R u100 Z1866 100),(R u120 Z2841 120),Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1213,Z2135,(R u121 Z3137 121)⟩,⟨(R Z455 u75 75),Z1511,(R Z2354 u14 14),Z3357⟩,⟨(R u78 Z720 78),(R u37 (R u1 Z1677 1) 37),Z2613,Z3692⟩,⟨Z1018,(R u101 Z1901 101),(R u120 (R Z2907 u116 116) 120),Z3997⟩⟩,⟨⟨⟨Z178,Z4127,Z178,Z178⟩,Z1235,Z2170,Z3205⟩,⟨Z495,(R u78 Z1540 78),Z2399,Z3489⟩,⟨Z794,(R u100 Z1753 100),(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨(R u21 Z1057 21),Z1957,(R u121 Z2934 121),(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2009,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z334 79),Z4151,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1336 u92 92),Z2259,Z3260⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1588,Z2488,Z3598⟩,⟨(R Z904 u20 20),Z1817,Z2804,Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4085 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),(R u57 Z2076 57),(R (R Z3100 u92 92) u116 116)⟩,⟨Z404,(R u21 Z1458 21),(R u101 Z2317 101),Z3318⟩,⟨(R u79 Z660 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3645⟩,⟨(R (R Z957 u20 20) u27 27),(R (R u100 Z1870 100) u116 116),Z2852,Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1217 120),(R (R Z2142 u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z469,(R Z1521 u14 14),Z2372,Z3412⟩,⟨(R u79 Z754 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2620 u59 59) u179 179),Z3706⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1907 37),(R u120 (R Z2911 u116 116) 120),Z4005⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4132,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3209⟩,⟨Z499,Z1544,Z2420,Z3500⟩,⟨(R u79 (R u78 Z804 78) 79),Z1758,(R u101 (R u85 Z2746 85) 101),Z3824⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R u121 Z2938 121),(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4070 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R (R Z2034 u36 36) u56 56),(R u121 Z3027 121)⟩,⟨⟨(R u79 Z346 79),Z4157,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1340 u92 92),(R u100 Z2269 100),Z3291⟩,⟨(R (R Z614 u75 75) u92 92),(R u79 Z1595 79),(R Z2537 u81 81),Z3606⟩,⟨Z922,(R u100 Z1849 100),Z2825,Z3916⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,(R u85 Z1169 85),(R u121 Z2096 121),Z3105⟩,⟨(R u1 Z411 1),(R u85 Z1482 85),Z2332,Z3323⟩,⟨(R u78 Z706 78),(R Z1654 u92 92),(R Z2589 u116 116),Z3663⟩,⟨(R u91 Z970 91),(R u37 (R Z1888 u5 5) 37),(R u120 Z2889 120),Z3938⟩⟩,⟨⟨⟨Z152,Z4118,Z152,Z152⟩,(R u120 Z1221 120),Z2156,Z3167⟩,⟨Z479,(R u78 Z1529 78),(R Z2376 u112 112),Z3424⟩,⟨(R u79 Z770 79),Z1730,(R Z2644 u116 116),Z3749⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1913 37),(R u57 Z2926 57),Z4015⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4136 u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 (R u91 Z1277 91) 121),Z2204,Z3226⟩,⟨(R u78 Z503 78),Z1553,(R u79 Z2426 79),Z3517⟩,⟨(R u79 Z809 79),Z1785,(R Z2774 u56 56),Z3868⟩,⟨Z1076,(R u37 Z1972 37),(R u121 Z2942 121),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
