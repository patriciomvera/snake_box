import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2743026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 786518) (lf 57349) (lf 57349)) (lf 15906349229) (lf 7583965201) (lf 3211559)) (node (lf 112710479126669) (lf 1482805) (lf 1044961022799544484) (lf 3359063)) (node (lf 1270064574820999186) (lf 68723570745373) (lf 13503521126143666798638) (lf 105562780467216)) (node (lf 30239724216359) (lf 6912794631) (lf 139104127525053) (lf 1925283))) (node (node (node (lf 4630585349) (lf 131956697071716) (lf 4630585349) (lf 4630585349)) (lf 1071953480082833550) (lf 120960373522580) (lf 3178801)) (node (lf 7674638256168252850312) (lf 1396149973036711974) (lf 1071984270166999238) (lf 3539297)) (node (lf 103914386186381) (lf 139100905971869) (lf 13577312605488510795824) (lf 548888)) (node (lf 127004935774343) (lf 745549) (lf 2105537) (lf 131952670539816))) (node (node (lf 2617434119) (lf 91880723694654925561987088) (lf 53332555702301) (lf 3473723)) (node (lf 15944596496389) (lf 12953526455) (lf 909419) (lf 3211631)) (node (lf 1335331) (lf 175926223028272) (lf 1007667) (lf 10469531676)) (node (lf 101716168335525) (lf 7315497029) (lf 3350935) (lf 12214517814))) (node (node (lf 22541666164741) (lf 132503030800529) (lf 193520556802128) (lf 3293509)) (node (lf 30238247673863) (lf 16845856923) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 55528894275589) (lf 1859779) (lf 17181769912) (lf 12886237248)) (node (lf 1053944579064430754) (lf 16040730831) (lf 3375385) (lf 131954281152576)))) (node (node (node (node (lf 1106053) (lf 1925206) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 131955422773452) (lf 3375401)) (node (lf 11745239183) (lf 1387137825643986964) (lf 61029808365607) (lf 3490135)) (node (lf 12550643867) (lf 139101174472891) (lf 132507192058031) (lf 9664462864)) (node (lf 56627600613383) (lf 127007486173319) (lf 1139548160517701820) (lf 16912769148))) (node (node (node (lf 10000343173) (lf 138553901154406) (lf 10000343173) (lf 10000343173)) (lf 35737416622097) (lf 1540278906820018198) (lf 3391797)) (node (lf 1812111379) (lf 11437260579116744491030) (lf 1071983720075411622) (lf 3424613)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 132507192107241) (lf 15301640216)) (node (lf 8486322024707362447522) (lf 1794253) (lf 141304224686273) (lf 12080144436))) (node (node (lf 13355786375) (lf 97318524493969) (lf 12839492372788972978204) (lf 3277119)) (node (lf 10182836931262867980292) (lf 12953526441) (lf 1958123) (lf 3342703)) (node (lf 811043) (lf 1153027620096901280) (lf 1666398938913718322) (lf 125354795368476)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 3514795) (lf 12214689846))) (node (node (lf 1677860873) (lf 1466419) (lf 15504023779) (lf 3408201)) (node (lf 47832446984199) (lf 35738222026781) (lf 139104396091597) (lf 3416479)) (node (lf 99517413531813) (lf 11953940561512599404548) (lf 2072827) (lf 1597603)) (node (lf 3288702989) (lf 16040714383) (lf 3490073) (lf 786499)))) (node (node (node (node (lf 1335431) (lf 15435874400) (lf 1335431) (lf 1335431)) (lf 3154436111) (lf 1794259) (lf 3506473)) (node (lf 13892968591) (lf 846777897163571364) (lf 1612345298024710182) (lf 3211615)) (node (lf 1286173) (lf 106115557138605) (lf 16040911023) (lf 138548129792016)) (node (lf 88858040197222780681601030) (lf 4765294601) (lf 17181917422) (lf 11274838056))) (node (node (node (lf 13221601413) (lf 16913358972) (lf 13221601413) (lf 13221601413)) (lf 62125695672361) (lf 745499) (lf 3522869)) (node (lf 10403111059) (lf 101167352135830) (lf 16175145191) (lf 3359079)) (node (lf 10738679958) (lf 35738356211759) (lf 141303419347121) (lf 16107044888)) (node (lf 1384489) (lf 1794243) (lf 3195139) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 106114751766697) (lf 14832738461) (lf 3408193)) (node (lf 99516339626117) (lf 4094124083) (lf 68727060930661) (lf 3457393)) (node (lf 1859747) (lf 1597507) (lf 1859795) (lf 138548935098396)) (node (lf 385059) (lf 15906611405) (lf 3293453) (lf 12885450816))) (node (node (lf 92918464454791) (lf 3959873587) (lf 1603340847750594628) (lf 3539273)) (node (lf 100065692762246) (lf 35738221977645) (lf 130307497500845) (lf 3539325)) (node (lf 125906229469349) (lf 15369543813) (lf 16846119099) (lf 1335392)) (node (lf 11879686309) (lf 7583965263) (lf 3293467) (lf 15435874371)))) (node (node (node (node (lf 873787397950718084) (lf 16912449632) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 1728661) (lf 3244331)) (node (lf 6493974569610265067656) (lf 846777897163456660) (lf 131407277777063) (lf 3440993)) (node (lf 88521223397525) (lf 139101174472877) (lf 62129856946225) (lf 11274616856)) (node (lf 96218610196615) (lf 180324605132808) (lf 2105597) (lf 125355600674856))) (node (node (lf 1105927) (lf 35737416572945) (lf 68725987057755) (lf 3473719)) (node (lf 7748434236364146507923) (lf 106115288719541) (lf 15638241449) (lf 3506535)) (node (lf 10805813393) (lf 35738356260913) (lf 9445818464106941382832) (lf 92369446043676)) (node (lf 1333088032240467976) (lf 6241787981) (lf 3260675) (lf 138550545711156))) (node (node (lf 22541666164743) (lf 132504104607917) (lf 6510272591) (lf 3522881)) (node (lf 810733704834072708) (lf 12685107379) (lf 68727060930605) (lf 3359091)) (node (lf 29139809902597) (lf 811075) (lf 2105577) (lf 12080930868)) (node (lf 1417379) (lf 663631) (lf 3178773) (lf 125357211287616))) (node (node (lf 86321394720901) (lf 12148170899) (lf 128108474179749) (lf 3260747)) (node (lf 153933305790484) (lf 68723839311917) (lf 9298226494919463764140) (lf 10939924496)) (node (lf 125906229436549) (lf 6912860231) (lf 1711436586065690684) (lf 15436374118)) (node (lf 12684992677) (lf 62128917192781) (lf 3178789) (lf 16107044931))))) (node (node (node (node (node (lf 155655) (lf 15301640278) (lf 155655) (lf 155655)) (lf 15906218125) (lf 62128917192721) (lf 3227943)) (node (lf 112711552966797) (lf 33538661720085) (lf 1062975421309026468) (lf 3408215)) (node (lf 1270064576834273307) (lf 95507501207548606221221916) (lf 13503516619794991923246) (lf 9664225296)) (node (lf 56628003282983) (lf 56630687948871) (lf 1153060609606910172) (lf 16107044899))) (node (node (node (lf 2483200005) (lf 138553766936676) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 5839151175) (lf 3211569)) (node (lf 7674638256168252833928) (lf 1396149973036711958) (lf 1071984270166999206) (lf 3309923)) (node (lf 121506572230797) (lf 139100905906333) (lf 13577312605488510795824) (lf 1597464)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 17248952513) (lf 138549740404776))) (node (node (lf 4764917767) (lf 91882494582086001678942224) (lf 68725987057693) (lf 3178813)) (node (lf 29139004497941) (lf 12416639145) (lf 876643) (lf 3244399)) (node (lf 303139) (lf 175926223011888) (lf 811091) (lf 13087506460)) (node (lf 6789194545579406164104) (lf 7315628109) (lf 3416479) (lf 12214599734))) (node (node (lf 1677795333) (lf 132504104607889) (lf 1859683) (lf 3342661)) (node (lf 47830433718279) (lf 1126003273486450842) (lf 139104396091621) (lf 3219847)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 2056315) (lf 548899)) (node (lf 1417261) (lf 14027448463) (lf 3408153) (lf 138551351017536)))) (node (node (node (node (lf 1335429) (lf 16107044950) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 1728595) (lf 3408169)) (node (lf 13892722831) (lf 1387141674136010772) (lf 61029808136231) (lf 3539287)) (node (lf 14698127515) (lf 103916399665309) (lf 16175194319) (lf 125353990062096)) (node (lf 30239724199943) (lf 113263053914246) (lf 1153060608667254972) (lf 98967321215016))) (node (node (node (lf 11074084997) (lf 16107044971) (lf 11074084997) (lf 11074084997)) (lf 62126769446959) (lf 1794139) (lf 3424565)) (node (lf 1812127763) (lf 101717107859607) (lf 132506789404901) (lf 3457381)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 141303419363565) (lf 15435874328)) (node (lf 8486285992611741450374) (lf 1695939) (lf 17248952513) (lf 13087703092))) (node (node (lf 11208417415) (lf 106114751783057) (lf 16980353243) (lf 3326271)) (node (lf 99516339626131) (lf 864792845495992488) (lf 1925347) (lf 3375473)) (node (lf 1351843) (lf 1153027620096835744) (lf 2056419) (lf 126454307012636)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 3547567) (lf 15772074038))) (node (node (lf 2751602697) (lf 3691421747) (lf 8634112179769926238370) (lf 3424585)) (node (lf 10256777044238822162438) (lf 68723839311931) (lf 139104396091565) (lf 3441021)) (node (lf 95119098552453) (lf 15369609413) (lf 16980598971) (lf 704547)) (node (lf 7315267629) (lf 1071971074416623758) (lf 3522841) (lf 1597536)))) (node (node (node (node (lf 1597575) (lf 876640) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 1728659) (lf 3522857)) (node (lf 10035389090457605750792) (lf 846777897163571348) (lf 1612349146650951718) (lf 3318163)) (node (lf 51131384569877) (lf 106115557138589) (lf 16040714415) (lf 10469212184)) (node (lf 88859811084653856798556166) (lf 5436383241) (lf 2097402) (lf 13087604776))) (node (node (node (lf 11074183301) (lf 138554572243056) (lf 11074183301) (lf 11074183301)) (lf 35737416605713) (lf 8255135771) (lf 3359031)) (node (lf 14161207443) (lf 828762948696850582) (lf 15638257833) (lf 3408231)) (node (lf 10738679950) (lf 1432179870104240174) (lf 9445818464107210014928) (lf 16912449560)) (node (lf 26940786647049) (lf 1053962173398220994) (lf 3219847) (lf 126455917625396))) (node (node (lf 1122313) (lf 97318390276241) (lf 16980353181) (lf 3440961)) (node (lf 10537312389) (lf 4228341787) (lf 62129722662989) (lf 3482023)) (node (lf 1351717) (lf 565315) (lf 1859763) (lf 11274616867)) (node (lf 483363) (lf 15906480269) (lf 3457297) (lf 13087801408))) (node (node (lf 92918464454789) (lf 3691405331) (lf 1603340847750594596) (lf 3162443)) (node (lf 13745439023113) (lf 35738221977629) (lf 9298240007368016167116) (lf 3383707)) (node (lf 125905424130181) (lf 1026932878448541828) (lf 2072701) (lf 15301640227)) (node (lf 12685025453) (lf 62128917192783) (lf 3391773) (lf 15436636262)))) (node (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 1810629) (lf 3260715)) (node (lf 7674566190327676371080) (lf 1499191) (lf 128108608413863) (lf 3473761)) (node (lf 103914654638235) (lf 139101174472861) (lf 62129722499121) (lf 12080021528)) (node (lf 127005338443943) (lf 180325276237832) (lf 17249050865) (lf 126455112319016))) (node (node (lf 2617319431) (lf 62126769446953) (lf 53332555816989) (lf 3506487)) (node (lf 1220629) (lf 101717107974313) (lf 16175145129) (lf 3539303)) (node (lf 12953329821) (lf 1441187619047702576) (lf 9445818463007429755056) (lf 98966515908636)) (node (lf 1333091880732508168) (lf 7315529805) (lf 3293443) (lf 105565330604086))) (node (node (lf 1677795335) (lf 132503030833297) (lf 192420978049102) (lf 3547567)) (node (lf 1237015) (lf 12685107355) (lf 68726792429645) (lf 3391859)) (node (lf 55528894308389) (lf 1614019) (lf 17248886969) (lf 12214255651)) (node (lf 1532077) (lf 647239) (lf 3227925) (lf 126456722931776))) (node (node (lf 95117487743109) (lf 12550856883) (lf 130307497435301) (lf 3293515)) (node (lf 1261021641035644936) (lf 68723839311901) (lf 1957999) (lf 92368640737296)) (node (lf 6641602578041397330052) (lf 5302181895) (lf 1711436586065559612) (lf 876579)) (node (lf 11611185293) (lf 53331750395921) (lf 3227941) (lf 16107724912))))) (node (node (node (node (node (lf 548871) (lf 15435874390) (lf 548871) (lf 548871)) (lf 8707709976289488437388) (lf 132505178595473) (lf 3309863)) (node (lf 9731956871) (lf 1387141674136125476) (lf 1062977070777794724) (lf 3424599)) (node (lf 1270064576834265106) (lf 106115557187765) (lf 16175194343) (lf 13087408144)) (node (lf 30239321546759) (lf 56630687883271) (lf 1153060609606910140) (lf 16107462768))) (node (node (node (lf 4630683653) (lf 15435915366) (lf 4630683653) (lf 4630683653)) (lf 35737416622121) (lf 5839151127) (lf 3244337)) (node (lf 1204243) (lf 1396146124410372118) (lf 1044962122311188646) (lf 3375461)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 1657386792661942320) (lf 704536)) (node (lf 127005875298439) (lf 1695949) (lf 17249050865) (lf 100067638165556))) (node (node (lf 4765048839) (lf 91882494649641645491191824) (lf 68725718491165) (lf 3211583)) (node (lf 29138736029701) (lf 12953526453) (lf 1007723) (lf 3285391)) (node (lf 319523) (lf 869298094524989600) (lf 811059) (lf 10469687324)) (node (lf 8560118009301034123428) (lf 100344827939109294114897932) (lf 3449251) (lf 125356540198966))) (node (node (lf 2751537157) (lf 8855301943827497320616) (lf 6913040483) (lf 3342663)) (node (lf 47832447000599) (lf 1548349) (lf 132507057823949) (lf 3375485)) (node (lf 88255274378863047984037892) (lf 6778626117) (lf 8389615707) (lf 1597475)) (node (lf 3288703013) (lf 16040714439) (lf 3424537) (lf 704579)))) (node (node (node (node (lf 1597573) (lf 16912449622) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 6107619411) (lf 3424553)) (node (lf 11745222791) (lf 101716973625493) (lf 1612349146651181126) (lf 3244381)) (node (lf 120407060603027) (lf 139100906021045) (lf 16175194287) (lf 126453501706256)) (node (lf 56628540203047) (lf 126457193447558) (lf 17249034479) (lf 100066832859176))) (node (node (node (lf 13221568645) (lf 16108052592) (lf 13221568645) (lf 13221568645)) (lf 62125695688721) (lf 761947) (lf 3473717)) (node (lf 82814444134824463330082835) (lf 100617327796375) (lf 15638257893) (lf 3506533)) (node (lf 8117414157133615890572) (lf 9298023808193998979228) (lf 132507192107185) (lf 876568)) (node (lf 8486322021408760414342) (lf 1794255) (lf 3162371) (lf 12080300084))) (node (node (lf 13355901063) (lf 132504104607919) (lf 14832853149) (lf 3350935)) (node (lf 10537312403) (lf 1531963) (lf 2056427) (lf 3408241)) (node (lf 1368227) (lf 1153027619828400288) (lf 2056403) (lf 10469859356)) (node (lf 8560118009301034107016) (lf 15906480325) (lf 3383707) (lf 131953610063926))) (node (node (lf 2751668233) (lf 3959857203) (lf 1876069) (lf 3457353)) (node (lf 12282159251) (lf 68723570860085) (lf 132507057627309) (lf 3473789)) (node (lf 125905692598437) (lf 13758931077) (lf 2056411) (lf 1335382)) (node (lf 4094009381) (lf 1712209) (lf 3244315) (lf 15301640259)))) (node (node (node (node (lf 1335443) (lf 1925216) (lf 1335443) (lf 1335443)) (lf 4228243471) (lf 14698569875) (lf 3162411)) (node (lf 97316511015053) (lf 828761849185206420) (lf 13208364209366475784230) (lf 3375457)) (node (lf 10478164998020038606868) (lf 139101174472885) (lf 8855513644349823500462) (lf 286744)) (node (lf 88859811120685952352403462) (lf 180325276237892) (lf 2097390) (lf 11274993704))) (node (node (lf 13221798021) (lf 62126769446957) (lf 1126020867820241050) (lf 3408183)) (node (lf 12013756563) (lf 101167352037526) (lf 16175145189) (lf 3424615)) (node (lf 10738647182) (lf 1432179320012849198) (lf 9445818464107210014896) (lf 10469269532)) (node (lf 10920688686960707141640) (lf 1679437) (lf 3227907) (lf 12080472116))) (node (node (lf 13745036271623) (lf 132503030833321) (lf 1135028616763637916) (lf 3473729)) (node (lf 12147990677) (lf 8254873627) (lf 62129722662957) (lf 3506545)) (node (lf 29140078370853) (lf 581699) (lf 1728691) (lf 11275624488)) (node (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 3490065) (lf 12885606464))) (node (node (lf 92368171745412) (lf 12282405043) (lf 1603336999258325028) (lf 3195211)) (node (lf 1261021641035644936) (lf 68723839311925) (lf 8855504637150434525356) (lf 9663873040)) (node (lf 125906229502117) (lf 1630279) (lf 68726792364093) (lf 15302156388)) (node (lf 11879686285) (lf 6510223437) (lf 3490077) (lf 876611)))) (node (node (node (node (lf 872488965) (lf 15301697636) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 1810581) (lf 3309867)) (node (lf 7674638247921714299016) (lf 34638307680295) (lf 127008828350631) (lf 3490145)) (node (lf 121506840682651) (lf 103915996946589) (lf 1657386792662171728) (lf 12214255640)) (node (lf 100616656707719) (lf 180325276221448) (lf 17249050817) (lf 11275165736))) (node (node (lf 4764803079) (lf 62125695639569) (lf 68725718605853) (lf 3522871)) (node (lf 15944596496403) (lf 12416639157) (lf 1080992019110461608) (lf 3178861)) (node (lf 12953329809) (lf 1441187619047702576) (lf 1007715) (lf 100066027552796)) (node (lf 1333091880732491784) (lf 5436448781) (lf 3318163) (lf 12214362166))) (node (node (lf 2751537159) (lf 106114751733905) (lf 192420575363150) (lf 3178821)) (node (lf 30238247673875) (lf 16845873339) (lf 68726792429613) (lf 3252619)) (node (lf 55528088969221) (lf 1630403) (lf 2105529) (lf 12215148598)) (node (lf 1532079) (lf 909391) (lf 3277077) (lf 12885778496))) (node (node (lf 112709673787525) (lf 12282388627) (lf 1062977070778040516) (lf 3342667)) (node (lf 153933305790472) (lf 68723570810925) (lf 62129856897103) (lf 98965710602256)) (node (lf 8412490009117514285188) (lf 6912925767) (lf 14020088513050138345532) (lf 1925155)) (node (lf 15906218149) (lf 7584096337) (lf 3309861) (lf 16912449603))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 876630) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 132505178579089) (lf 3326247)) (node (lf 113809185431687) (lf 1387141674136125460) (lf 1892455) (lf 3473751)) (node (lf 10537361555) (lf 106115557187741) (lf 132507192058063) (lf 9664380944)) (node (lf 56628540153895) (lf 98531217821735768159698950) (lf 1153060609606779068) (lf 16912449571))) (node (node (node (lf 4630814725) (lf 131956831289446) (lf 4630814725) (lf 4630814725)) (lf 62125695688745) (lf 5839052823) (lf 3375413)) (node (lf 1543675923) (lf 1396149973036613654) (lf 1071984270166769830) (lf 3391845)) (node (lf 8117288054694580748428) (lf 9298023808194401697948) (lf 1657386792527724592) (lf 786456)) (node (lf 6715398561535624495238) (lf 1679555) (lf 17249050817) (lf 105565196386356))) (node (node (lf 11208302727) (lf 106114751783081) (lf 12839366271999406604316) (lf 3244351)) (node (lf 10182728842672787832836) (lf 12416622761) (lf 1941739) (lf 3309935)) (node (lf 417827) (lf 1153027620096901296) (lf 679987) (lf 10469769244)) (node (lf 8560081976655523119240) (lf 14027432133) (lf 3482023) (lf 126456051843126))) (node (node (lf 22541666230281) (lf 8855234388183685070992) (lf 106993846205060452603936802) (lf 3375433)) (node (lf 47832446984211) (lf 35738222026805) (lf 132507057823917) (lf 3391869)) (node (lf 88255274414894044026257412) (lf 6778560517) (lf 8389615675) (lf 1335363)) (node (lf 4094042157) (lf 13893165199) (lf 3473689) (lf 1597526)))) (node (node (node (node (lf 1204359) (lf 15301640288) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 5839151123) (lf 3457321)) (node (lf 13892706439) (lf 103915996881045) (lf 1612349146651181094) (lf 3277149)) (node (lf 981886983818403986) (lf 139100906021021) (lf 16040911055) (lf 131951059927056)) (node (lf 56628540137479) (lf 5436399685) (lf 17181917422) (lf 105564391079976))) (node (node (node (lf 11074117765) (lf 16912449643) (lf 11074117765) (lf 11074117765)) (lf 35737416605737) (lf 745555) (lf 3506485)) (node (lf 10134659219) (lf 101167352135846) (lf 128108608659625) (lf 3539301)) (node (lf 10805764239) (lf 35738356244535) (lf 132507192074417) (lf 1925144)) (node (lf 8486322024707295297670) (lf 1925327) (lf 3187075) (lf 12080382004))) (node (node (lf 13356032135) (lf 132503030849681) (lf 16980353229) (lf 3375425)) (node (lf 12147925139) (lf 4228358203) (lf 1941613) (lf 3441009)) (node (lf 1466531) (lf 9445602263833815416992) (lf 2056371) (lf 131951865233436)) (node (lf 876589) (lf 13758931085) (lf 3211529) (lf 138550679928886))) (node (node (lf 79790579942186610048679940) (lf 3557187603) (lf 59930162274341) (lf 3490121)) (node (lf 12282159239) (lf 68723570860061) (lf 139104127590573) (lf 3506557)) (node (lf 99517145063557) (lf 125907840311429) (lf 2056379) (lf 786467)) (node (lf 7315234853) (lf 6510223439) (lf 3277083) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 16107044960) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 1728709) (lf 3195179)) (node (lf 114910844559501) (lf 846776247694688404) (lf 131407277777095) (lf 3408225)) (node (lf 10478164998020038557708) (lf 106115557073053) (lf 1974385) (lf 1335320)) (node (lf 100617059377319) (lf 1477224662940811272) (lf 2048238) (lf 11275075624))) (node (node (lf 7231862348606289805445) (lf 62125695672337) (lf 1810525) (lf 3424567)) (node (lf 14161240211) (lf 100617260679318) (lf 132506789388457) (lf 3457383)) (node (lf 10335993998) (lf 1581121) (lf 8892402629997261095088) (lf 10940022812)) (node (lf 1333091880732508196) (lf 5436448837) (lf 3252619) (lf 131953475846196))) (node (node (lf 1140924423) (lf 106114751766673) (lf 6510305367) (lf 3506497)) (node (lf 12147925125) (lf 94905178124558541550665754) (lf 68727060930637) (lf 3539313)) (node (lf 55528357437477) (lf 680003) (lf 137454121795762) (lf 12080021539)) (node (lf 1433773) (lf 1695823) (lf 3358995) (lf 12885688384))) (node (node (lf 9887652997286160605188) (lf 12550840499) (lf 1603340847750348836) (lf 3244363)) (node (lf 1261021641035644936) (lf 35738221912093) (lf 9298240007368015970476) (lf 85771570872336)) (node (lf 125905692565637) (lf 5839118407) (lf 1711436586065690716) (lf 15435874339)) (node (lf 15906250925) (lf 7583965261) (lf 3522845) (lf 1597547)))) (node (node (node (node (lf 1409359877) (lf 15772450916) (lf 1409359877) (lf 1409359877)) (lf 16040452239) (lf 1613973) (lf 3326251)) (node (lf 7674638256168252850316) (lf 34638307581975) (lf 131407143297191) (lf 3514795)) (node (lf 86322065875085) (lf 139100905971885) (lf 1657386792662171696) (lf 12885426200)) (node (lf 127005875314855) (lf 647245) (lf 2105585) (lf 15771959336))) (node (node (lf 2617368583) (lf 62126769446929) (lf 68725987057741) (lf 3359035)) (node (lf 29138736029715) (lf 106115288719529) (lf 893035) (lf 3309933)) (node (lf 106113677893777) (lf 175926223028284) (lf 1007699) (lf 105563585773596)) (node (lf 97318121824421) (lf 6241755205) (lf 3326211) (lf 13087719478))) (node (node (lf 1140924421) (lf 132504104607913) (lf 6510321745) (lf 3227973)) (node (lf 47830433718291) (lf 12550824091) (lf 68726792233005) (lf 3449251)) (node (lf 55528894341157) (lf 1728707) (lf 1908921) (lf 12885426211)) (node (lf 1532067) (lf 14027448519) (lf 3277079) (lf 15772155968))) (node (node (lf 95118293082253) (lf 6863008549520194945170) (lf 1062977070778040484) (lf 3457357)) (node (lf 153933305774088) (lf 68723570810909) (lf 62129856897071) (lf 100065222246416)) (node (lf 1368103) (lf 5839052807) (lf 1711436585126035516) (lf 1335403)) (node (lf 12684992653) (lf 6510223377) (lf 3326245) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20d607380e9000d 0x20de2f286df0d31 0xa6241cc2750561 0x1a9a41dc0d102de) (w 0x20fe366883d8dd2 0x199c420c6f30d01 0x211637986329087 0x3e415188478bc2)) (q (w 0x1ba4373484984d6 0x1a426c6971097 0x163a427c05900c2 0x21042f048518a9a) (w 0x215613582a290a7 0x1b3242bc5690b05 0x14742bb88599096 0x2176061828690b7))) (q (q (w 0x215a42fc54705e6 0x119424648618b32 0x17ce37485f290c7 0x21962b4859d0b0d) (w 0x1f8a433c6e90ca1 0x19d2434c5a10b32 0x15a42c3486b8dc6 0x21be18a886490db)) (q (w 0x1522438c6f30d29 0x18aa36cc5cd0db2 0x1b4c343462b8dbe 0x1a7c34e48738d6e) (w 0x18a243ac6570d3b 0xb54082487790ce 0xac438e42d58866 0x1c64164871e8867)))) (q (q (q (w 0x21ee2b4858490f3 0x193a43ec6f30dc9 0x5a40f0487f908a 0x85410882a09103) (w 0x85631982a08423 0x220e35886f30d95 0x17d2442c87f0681 0x20fc29345f58b92)) (q (w 0x1874349867a910f 0xa4a444c1d50746 0x62445c0cf04f2 0x170430f488d819e) (w 0x151423a461f83aa 0x22461908586911f 0x18a2449c2750525 0x1a7c31748958dd2))) (q (q (w 0x22660cb82b4912f 0x158244dc5990ac1 0x5340e4489d858e 0x1bcc358489f8296) (w 0x752451c6a51143 0x78c2de861d8c3a 0x6860d081ca8b7b 0x43620a810d0869)) (q (w 0xcfa20ac443022d 0x18cc15248a590fe 0x18ac37548a78b9a 0xbfc2bd82871153) (w 0x1baa455c0c30886 0x22a42bd48ad8dbe 0x223606b888c9153 0x1ca2457c8450dc9))))) (q (q (q (q (w 0x22c626784d108fe 0xcfc433c8670dcd 0x18a4374860a9167 0x56c11d8285036e) (w 0x183436f8652916b 0x22e61e684f6916f 0x1a1245dc8a90509 0x1b7c33546858dbe)) (q (w 0xe6c45fc699117b 0x230e2b4858e9183 0x165231bc6df0c6d 0x1ac37a48c58aba) (w 0x232636e85b4918f 0x13da465c0070c32 0x233623e848103fa 0x13dc0fb81fd0399))) (q (q (w 0xc7e18f81e0919f 0x1b3c468c6df0c19 0x235621b842091a7 0x19da186c30d063d) (w 0xe8c003831f9192 0x235e2a785969193 0x1c8438a88350866 0x9f4158443381b6)) (q (w 0x1184426857a91b3 0x1c4c22182fb11b7 0x237629f8137020e 0x1c7a438c8710c65) (w 0x22bc15248dd91ba 0x1c6c45882f50af2 0x46c2108293006a 0x4dc0878119023a)))) (q (q (q (w 0x15bc158871d026a 0x237400c85970a9e 0x102c38f817f029a 0x1a08dc5470a7e) (w 0x1bd402b85b500be 0x19dc09c83970b6e 0x10841d1871306c6 0x118421b843f0886)) (q (w 0x1cb438a86670d2a 0x220414a40578e42 0x4cc453805680bf 0xa6c07880af0162) (w 0xdc4466405782fe 0xb94148871a823b 0x11cc2bc815302b6 0x1b342e186a70dce))) (q (q (w 0x62440c4d10a4e 0x1ca408e88af81da 0xab438c823b1102 0x46c02b871d033e) (w 0x151c206840f084a 0xd74205853f0a86 0x126c027814d06ea 0x1c94397849d093e)) (q (w 0x1cc41fe871f0e66 0x46e07688d880af 0x165a156c26b0509 0x5b40f088818ade) (w 0x1b9c2bc48dd8e5e 0x19a42cb85c30ac6 0x14c38d839705ea 0x13dc10088cf0532)))))) (q (q (q (q (q (w 0x66c46e88b108fe 0x23341b18733029a 0xe5e39883fd0e5e 0x17240a98611036d) (w 0xe5427b866f08fe 0x1c640d3823b03ae 0x107c00c811b072e 0xd74466811d06c6)) (q (w 0x13c0bf814d06ea 0x1cbc24e849f0936 0xe8a08dc73107fa 0x10a422b8433063e) (w 0xa9a18fc7210e5a 0x185c41a81d5065e 0x140c36085b30b62 0x149c28e82350456))) (q (q (w 0x17342e486cb0c76 0xd9c18f86810d12 0x1c84396871506ca 0xce4150431f87fa) (w 0x149c29e85450af2 0x1a9c37386cf08e2 0x17342e185c50c66 0xe5433386690cd6)) (q (w 0xc7e26883fd063e 0x1c721cbc53d08e5 0xa5218fc17f063e 0x1c6c446843384ea) (w 0x18340db815302b6 0x8ec29386cf0b8a 0x134418f819f0e32 0xff402b811b0e52)))) (q (q (q (w 0x167c399871f0e62 0x23142b085990b42 0xe941d683d707ce 0xdd41ae87250716) (w 0x13c0bf814d090e 0x78202bc49f0936 0x9ac150411b84ee 0xc3c19181e0863f)) (q (w 0xc8e0ad8474861f 0x2e22d9c5c10b7d 0x14c445c45bf84f2 0x11fc0e6848103ee) (w 0x62298c2c702e2 0x9ec2ab45c18196 0x1a9e42086e48b93 0x18ec344c69f0d11))) (q (q (w 0x22c60ad81b6906b 0x1f3245cc84d08c1 0x15ea46ec7c509a2 0x21dc19f48b39166) (w 0x1182470c28711bf 0x7dc29948e387fa 0x4e405048e58a72 0x23a624f859491cf)) (q (w 0x14ce29988e509f1 0x15e2472c56f03c1 0xbd41a188eb90ce 0x23be41a82a491db) (w 0x19ba478c2230685 0x23d630888f38d3e 0xff447bc1bb0736 0x172c2f548f98476))))) (q (q (q (q (w 0xd3247dc0ff0bd7 0x16d400348fd8276 0x173410a48ff8b6e 0x24062f180fe842b) (w 0x13e2481c219068d 0x13e629a85390792 0x2084482c06d11f1 0x4c2483c7990fb2)) (q (w 0xb942bd49098212 0x243603380fc9217 0x15da487c06d0731 0x9d414849118782) (w 0x184e2e586129227 0x6231ec5cb0c79 0xa4c41d891584f2 0x245e0cd81e09077))) (q (q (w 0xe6a48cc4d10f41 0x2476036891b87fa 0x752318c5cb0c61 0xaf421948cb9196) (w 0x248645f8460923f 0x1b43d388f90f6d 0x24961fe83949247 0x11c230cc61903a9)) (q (w 0x19dc1d149278a7a 0x24a618281e08cef 0xc2e18e830b03c1 0x245241dc2c71076) (w 0x245614c829302de 0x17a495c8670afd 0x17e266854f05ba 0x24b61fe806d0f41)))) (q (q (q (w 0x1a6c368c6d30da1 0x1184498c527125f 0xff4490891a9267 0x118445f8394926b) (w 0x24de2cc8822917f 0x24e62cc859f1065 0x15b449dc10b0869 0x24fe02980fe927b)) (q (w 0x250631486e90bc5 0x22c24a1c83d0cd1 0x184c0dc49458476 0x1f84036891b0ce2) (w 0x172c36b49478f1e 0xa4a2e5c6590a4e 0xac03a49498066 0x252e0fc829280eb))) (q (q (w 0x179c4a6c6d30cd9 0x2d605a827e929f 0x1e324a8c94f01fd 0x244a4a9c7bb120a) (w 0x194c1a04955857a 0x1b403486fa92af 0x1b44a8891a92b3 0x3fc41b846092a3)) (q (w 0x16dc2da884e92b7 0x16de15e88388b6b 0x16b62d785ad000d 0x17022d7c1070261) (w 0xc2c4aa82930066 0x155a2e0c275057a 0x1b4c30740b38166 0x10a24aec5e7109f))))))) (q (q (q (q (q (q (w 0x39413588ef91de 0x6405788d892bf 0xaf44aa82930066 0x1334472496184ea) (w 0x5340d185c091cb 0x53441d81a68b83 0x258e07080fc9077 0x54c0ad84810fb1)) (q (w 0x259e36f85e492cb 0x25ae07c89698ca6 0x1f024b6c10701e1 0xe2a4b7c7d50582) (w 0x2414405497186ba 0x250414449738f2a 0x3fa4bbc0ff12eb 0x56c4a3497980c6))) (q (q (w 0x251e3c787a70fb2 0x1f524bdc49f1185 0x4e4096497392e6 0x202a4bfc07f12fb) (w 0x16644bd498187fa 0x1084016801892f7 0xa540e6855504f2 0x223448a816903e6)) (q (w 0x5bc2098018805b 0x46c44682950aae 0xebc41d8455005a 0x17c1c583a5075a) (w 0x67c0cd82c7122a 0x13c446849d0936 0x165a016c35d029a 0x7e408dc1e105ba)))) (q (q (q (w 0x69c13a891f0526 0x1e7c24f804f029a 0x1a447386fa875b 0x1e7e2e685e101fa) (w 0x18ca41dc0e50d02 0x10a42a382a50f3e 0x1d42d083291076 0xd744468375052a)) (q (w 0xf9c46b878d01ca 0x1e541ae838b07be 0x1e7c46b82928f3f 0x75c0ee82190346) (w 0x15c24f817f075a 0xd740a6804f111a 0xeb64bd802d11d2 0x1e7e21485470549))) (q (q (w 0xeb6474855d0759 0x120241dc49f1189 0x151c21448c586e2 0x18cc340879e91cf) (w 0x1e7e03680fc8c67 0x39431985cd0bc2 0x15842d0859f12e6 0x126c0bf83751076)) (q (w 0xeb44bd802d00ae 0xdd42d08952875b 0x20ec2cf87cc9077 0x15c0bf83ad11d2) (w 0xeb60d1897b005a 0xd0c41dc96901f9 0x6d24a9c06d122b 0xebc08d41b5916e))))) (q (q (q (q (w 0x247c14981f90716 0xeb40d382bd04ea 0x5341ae888d005a 0x46e4bd849f009e) (w 0x3fa1d6c0e50c65 0x56c0dc43af818a 0x260e452831e911b 0x4d24c2c04f12e1)) (q (w 0x41c094498781b6 0x8fc46e88ec9313 0x4e400c86ff023a 0x4dc09a8563020e) (w 0x1f343e587cf0b2e 0x24524c5c0db0f97 0x4e437f8069047e 0x1f2c07880b10266))) (q (q (w 0x1f3c17a835d1316 0x1fc04f40b18f9a 0x1f2e2a0857a81e3 0x18a4373898b850e) (w 0x263e34b898d8b86 0x30c4c8c44308c2 0xf9c1fe80b10e7a 0x126c027814d074a)) (q (w 0xbd43e6849d093e 0x167c4c287cf0f76 0x2c64bd80570b42 0x26024c1c2f51305) (w 0x170c34b8461075a 0x15ec37286e70b9a 0x1344483498186ea 0x133c0e687a108fe)))) (q (q (q (w 0x14c0a981b30446 0x3f414283430af2 0x1784313864f0dca 0x9ac07286330b9a) (w 0x16f447241b385ea 0x25cc1d1819b0cf6 0x6cc3f2876b100e 0x260421f84390aba)) (q (w 0xcc419785970ac6 0x5341ba859f1306 0x127424f849b02fe 0x26141eb82f500ae) (w 0x225c14341b38162 0x11fc1b945bd8bd2 0x28404d81bf00f2 0x10dc09c88cf0842))) (q (q (w 0x11843d187110aba 0xf7c1fe890500d2 0x1d444c283a507ce 0x3f442f80bb00a6) (w 0x1784313869501f2 0x39420586330b9a 0x24e428b880d12be 0xdd41ae81b31062)) (q (w 0x15c24e849b02fe 0x23220d9c0b112f6 0x1184062805b087e 0x1a541fe80f901fa) (w 0x116431985cd0bc2 0x257c0728457081e 0x1d7c02b817f06ea 0x25ec3f187dd0fa2)))))) (q (q (q (q (q (w 0x6cc2cf87e10faa 0x3f2058c5a10162 0x1b448e81b3929e 0xff42218920837f) (w 0x225e12d809e9063 0x620dfc0db037d 0xe2c1d2811d11b2 0xdd41ae855d128e)) (q (w 0x1f840df859f0fbe 0x5fc0a683750b3e 0x15c24e849b009e 0x16843c7811b12f6) (w 0x24e20dfc0b1033e 0x6fc0bf8375120a 0x2c40cf87a300ae 0x153c158438b92f6))) (q (q (w 0x10a429b89729193 0xd0c2a384cf0446 0x1b9c32982870af2 0x170c2e286810c52) (w 0x17842f185e50b9a 0x157446480db01f2 0xbd419b817f06ea 0xe2c4c283df0ac6)) (q (w 0x15c058819f037e 0x22ba29bc49b093e 0x117c1ca45c586e2 0xdd42f385c70cda) (w 0x153421b842106c6 0x17161ae85c48b8f 0x1714483806d1231 0x167c2a6842106ea)))) (q (q (q (w 0x15e421b85c701fa 0x36c2b183370af6 0x167c49683948b8b 0x167c49645c786c6) (w 0x171c210843708c2 0x178c334869701fa 0x36c2e286e70b86 0x170e2a682f506ea)) (q (w 0x2ec2e1855d1191 0x13c0bf814d0a6e 0xe2c02b80b1033e 0x1b4446438b837e) (w 0x127c1c585968a6f 0x104c13e85568717 0x2e608380b88b87 0x167c49145c5819a))) (q (q (w 0x5fc19b838b0f16 0xe2e08d805706ea 0xe2c0df85a10f4d 0x23942cb41bf8236) (w 0x1cec09c809b00fe 0x1edc1fe84610886 0x14c034859f0dfa 0x1bcc2f0869501fa)) (q (w 0x1ee43d280e50c66 0x67c0cd80b10f5a 0xdd40a6817f037e 0x46c4bd8057093e) (w 0x127c2ca83e707be 0x2ec47d86a080af 0x13c02b89708163 0x1bbc317898a80af))))) (q (q (q (q (w 0x6fe43a84608237 0x28404c83cb0811 0xf9e37986088717 0xa122e3c10b0251) (w 0x13442bb45cd91be 0xb8416f85568bcb 0x136417e85788c53 0xe8c43586908cdb)) (q (w 0xb6c192445d88ba 0x1b9e11c834285b7 0x10a2435c2ff0e7d 0x1bb2154c2a9106a) (w 0x150430785790da6 0x134417a88b5128a 0x22be1888928906b 0x258444081f90651))) (q (q (w 0xd740a685c1123e 0x17062d0849f009e 0xc9e19381db0659 0x133c268847f101d) (w 0x18cc37986e50af2 0x1ebc3eb80e505ea 0xcb639387c31002 0x21fe1a0887f054d)) (q (w 0x11fa440c2bd0ac1 0x232624088b5879a 0x1ebc41a88cd101d 0x126c07d80bb0b82) (w 0x166440c8815093a 0x183c36985e7074a 0x1a7c337839906c6 0x1bcc1d687c30c22)))) (q (q (q (w 0x8ec03681bb0c12 0x167c40b85a10fae 0x5fc1ba87271002 0xd0a2e0c8e900ae) (w 0x36c2db87af05ea 0x194c1d687c30b82 0x183430486df0de6 0x5fc400806d0376)) (q (w 0x8ec2cc881906ea 0x16843eb859f102e 0xeb602b88e90e4e 0x26122e0c96b0685) (w 0xbec1a143ad875a 0x14fc0a9832c8c1b 0xbd4135895f050a 0x1bcc31387d70f5e))) (q (q (w 0x200439380e50c66 0xdd40bf802d0f86 0x205c2d0849d0936 0x67c2cc88190b3e) (w 0x15c47483ad0f2e 0xcb637986a4805b 0xa241d6c54508e5 0x14e41e485348937)) (q (w 0x6ec4ae80fe893b 0x1b40dd460f80da 0x10a42a1848c8c67 0xd2412588ae8cdf) (w 0x10041cd4835869a 0x2460488132919f 0x237e25684690949 0x1aa2474c51103c1)))))))) (q (q (q (q (q (q (q (w 0x25244aa48ad915a 0xc5c0f048fb84ea 0x21f43584905860e 0x1194268848f0af2) (w 0x124c439842890fb 0x9dc0be8290920f 0x253c07b491983b6 0x250c1cc49238736)) (q (w 0x24e62a184909253 0x1b3a4a2c4690945 0x1ad428f89478dbe 0x1b7c3544949891e) (w 0x15f445684728d53 0x1ab24a7c4dd02ae 0x1b4c35b49618d3e 0xf9e1f386b08d6f))) (q (q (w 0x11da358c4d10af1 0x1b4c355496b8726 0x149c4a3866a8d57 0x19ae0358401073a) (w 0x10a24a3c1a3055d 0x42417149399272 0x25ee1b1847492e7 0x202a4c0c4e30b09)) (q (w 0xcb4340498586fa 0x1a0602484a4865b 0x12a44c5c54b0b21 0x26562a982909327) (w 0x16424cbc5530529 0x16cc00349998436 0x266e12688ae8b67 0x124a4cec1a50565)))) (q (q (q (w 0x22409a499f86fa 0x268e0ee83289343 0x16424d2c1790529 0x87415749a789f6) (w 0x26ae2b485911353 0xa524d6c465091d 0x8e4387494b9296 0x196c32c49af8476)) (q (w 0x26c610c82b48cb3 0x12424d9c4010a4d 0x9924dac37d08ca 0x8f4398426583e2) (w 0x22c1f549b78dea 0x9d44d5830c9373 0x26f647285909377 0x26fe388823d1065))) (q (q (w 0xaba4b0c9610bd1 0x1b7c35a49c18096 0x1b7e20086f48d6b 0x7824e1c21b11c9) (w 0xcaa184c3190612 0x164218cc1d703ba 0x11a4250432b8a9e 0x26c64d8834c938b)) (q (w 0x23924e3c1f708fd 0x27262ca85930a1a 0xd024e5c5630b25 0x266c1a449cd8cb2) (w 0x152c241499b869a 0x27464728592939f 0x52c01781fb02f9 0x6b60a681ac805f))))) (q (q (q (q (w 0x9fa0d4c14d0351 0x132428a41fb829e 0x11ae1b0846a84ff 0x69a1b9c35b06e5) (w 0x5340d741a7829a 0x6ae0a681aa835f 0x13ca1c6c35d0719 0x131c27a44f3898e)) (q (w 0x131e26384f689eb 0x5ea0bec14b02f9 0xb7c05a417b8296 0xb7e15c8838816b) (w 0x642270c4bf09c1 0x5140ca4191828a 0x64e0a28192832b 0xe1a1b4c35306d1))) (q (q (w 0x50c0b1438786aa 0x13de260850082c7 0x119a280c4c10a05 0x50c0b244678986) (w 0x59e0a1816682cb 0x2462281c2bd11f5 0x4f41a4451583be 0x19ae11e866a91f7)) (q (w 0x1a2ddc5bb000d 0x16e400345b18b62 0x2b62eb80ac800f 0x7522dcc61503a9) (w 0x186c0ea45d78c2e 0x185631f82d683ab 0xe8a16bc64105ad 0x19d41d146178ce6)))) (q (q (q (w 0x18fe33c83a28c37 0xe8a320c67b0745 0x19fc1e243a38cfa 0x119e3518466878b) (w 0x2b22a4c6db0a91 0x1bcc30a40ad8de6 0x152637485488c2b 0xf122e9c6d30ba5)) (q (w 0x1a7c2ea43c58da6 0x17a634f85e88bab 0x16e22fbc65b0bed 0x1b8430b45b98dc2) (w 0x16c637185b08c2f 0x186a2ebc6e30bad 0x1b742ed461b8dc6 0x17ee36e85fa8bb7))) (q (q (w 0x197a301c6dd0c05 0x1b14003465b8dba 0x75636281d4800f 0x174231fc6c50c7d) (w 0x1a4c2f845d18d26 0x197e34986608be3 0x19022ddc6930b75 0x193432546418d26)) (q (w 0x17fe32685fe8c97 0x62303c64d0c0d 0xd7c00c43ab8756 0xd6e1ad801886bf) (w 0x62326c7650031 0xd4400c46618fee 0xd761ae801886a3 0x621b0c3610031)))))) (q (q (q (q (q (w 0xec400c43a7874e 0x19ce3c980188763 0x6233ac7ef0031 0x1ffc00c46798fa6) (w 0x19f63fd80188cf7 0x6233fc7e70031 0x1fcc00c46938f7e 0x1a8e39180188d3f)) (q (w 0x62362c7eb0031 0x1c1400c46d38f56 0x663a180188db7 0xeca00bc0170765) (w 0x341d946dd8ed2 0x4e00983b2801b 0x11aa1d9c7810db9 0x53c05a446b82a2))) (q (q (w 0x19360a0864c816b 0xd42330c77f0cc1 0x5441b043518ece 0x119e0a4846686c3) (w 0x19d2339c7550ce5 0x1d8433c46758eea 0x19ee3c4867a8cf3 0x19fa33ec7850cf9)) (q (w 0x1d74349467f8eda 0x1a7e3bc869e8d27 0x1b12351c7170d45 0x1d6436946c58ee2) (w 0x1b6e37c86da8da7 0x14c200cc7370031 0x56c24d45318972 0x4c006835e8937)))) (q (q (q (w 0x1b7620988510a16 0xa12370c15b08ed 0x232a371c15b111e 0x1b8a374c26f04da) (w 0xa12371c895107a 0x1bac31886a9075a 0x56c26885790de2 0x1be60cf84a48de7)) (q (w 0xa4a382c2010b0d 0x153c2b7894b0652 0x8fc26889b28e47 0x7ac1e088888e87) (w 0x1d962398475097e 0x1cea3b4c37d0f65 0x149a3c0c2f505f6 0x100c0de879391a6))) (q (q (w 0x7cc4e147ab80ce 0x1eae11e87aa8f7f 0x14f431686ab08e5 0x13440ad86f3050a) (w 0xa42379c6f30a82 0x145413b87d38066 0x1b441fe85268a2b 0x8ec26883430caa)) (q (w 0x11cc29e85768fcf 0xe723f5c83d1096 0x24841ce47ef87fa 0x11bc30981bc8fe7) (w 0x238c3f989330d42 0x1fde1fe806d0476 0x1fee1e881fd09e9 0x1ffe0c181891195))))) (q (q (q (q (w 0x5f2428c5690b25 0xa44149803303fa 0x24662c585870a9e 0x145613b85150525) (w 0x248612b824b03c1 0xe8a4d9c0dd11fd 0x14721f9c3f307f2 0x30407f49c389a6)) (q (w 0x27560c389ac93a7 0x6ea4b9c27712e5 0xd0a4ebc0fd053e 0x130428f49d98476) (w 0x50c0db49db897e 0x17ac36b49dd828a 0x184c2f589d693bf 0x3ac00385de93af))) (q (q (w 0x1bfc09f873c81d7 0x278607085b28bbf 0x3744f1c2730545 0x279e27d852493cb) (w 0x1cfa4f4c0070bb9 0x3e24f5c7010272 0x18624f6c0dd017a 0xcbc19889d70b6a)) (q (w 0x19641a182f70682 0x17ac4f6861313ba 0x27be0c384908b6b 0x19e24f8c0bd0b75) (w 0x27ce0068013002e 0xe740de846f0a4d 0xa924fac06d07fa 0x167442849f7830a)))) (q (q (q (w 0x27ee03f809893f3 0x1dca4fec3f908c1 0x27fe0a1814908e6 0x23524d9c0e11365) (w 0x3044f04a018176 0x278607f89ed01fa 0x1fb43fe84d108e1 0x20ba501c35306b2)) (q (w 0x281625f84c50af2 0x1922181c6430605 0xcce167833303aa 0x10841e7803106e5) (w 0x15da018c0d5025a 0x146c2304643898a 0x28262b3857a940f 0xff44994a0b85de))) (q (q (w 0x16762ce887a941b 0x6e2507c13b0695 0x168c1a54a1182a6 0x9142dc86209427) (w 0x28562618472848b 0xc461a383111391 0x6e250bc5a30572 0x82c1504a1982ba)) (q (w 0x190e25f86429437 0x28760a281430371 0x282250fc1e70afd 0x27a40644a0985d6) (w 0x284e09d8a1293d3 0x26b2510c0430921 0x1232511c20d0412 0x2882512c3db07ba))))))) (q (q (q (q (q (q (w 0x11942384a218082 0x28a603681b8944f 0x23fc34780bd0891 0x161a224c6770c7e) (w 0xe6a31fc2970a9e 0x12fc50a468f80da 0x13740f38578942b 0x28b649385789457)) (q (w 0x27a2517c3ef0735 0xd41ad4a31814e 0x13741cb8a2a9467 0x258e02c896289bb) (w 0x19d2515c0230371 0x28d600680170026 0x6f250fc1eb143d 0x28c251bc15d00c2))) (q (q (w 0x6ec07e80ff0082 0x35c33d4a3993ba 0x28f64ae81bc9477 0x52c5194a3f81fe) (w 0x184c51b8a389467 0x1f7c4f94a378bd6 0x22c202809e8fbf 0x29062cd886c93e7)) (q (w 0x4ec4e482590695 0x1afc2704a438b46 0x20dc07e4a458c82 0x894117861c948f) (w 0x285c12c89c89493 0x4c33f4a178b46 0x292e4048017001a 0x6ea324c6490669)))) (q (q (q (w 0x452526c341116e 0x17c42dd81050182 0x28242bd8a490aca 0x17dc425896313da) (w 0xbec35086970bd6 0x186450c88fe820b 0x3f419780dd053e 0x17ac309833f12c6)) (q (w 0x27b62bd86f10cb2 0x17ac30985b51471 0x11843f986a106ce 0xcc45264a1980da) (w 0x152c2cb4a398302 0x15a42cd8592949b 0x23064608460949f 0xcfa528c50d1185))) (q (q (w 0x3fa529c9670ca6 0x168c4e44a5592d2 0x29661f381ba94af 0x296e2f3894d0739) (w 0x79c239853d0af9 0x212c41e81eb03ca 0x96412689bc94bb 0xd9c1cc49bd8b46)) (q (w 0x29861f381b894bf 0xd2a531c1870371 0x3fa131c263027a 0x140c0be496192c2) (w 0x6e2532c2bd1226 0xd8c1cc4a6792ba 0x213c508891e94d3 0x29ae00683729423))))) (q (q (q (q (w 0x14142c7854b0945 0x1282536c4b10b3e 0x141402b858f0a96 0x167c2588a6d94da) (w 0x29c631e86ba94df 0x22ca539c31d1391 0xcfa459c44305f6 0x89451c48eb91d6)) (q (w 0x85610a86089473 0x1242533ca6701f9 0x2966232818714b2 0x3f243dc59910f5) (w 0x29d60dd895d92ba 0xabc41c817f01b6 0x13442934a7784ea 0x22f436889f494f3))) (q (q (w 0x27d6329865511a2 0x20d21efc3df0811 0xfec2304835827a 0x96412681e087f7) (w 0x53c0a5829094f7 0x29fe2a7829494fb 0x2a0606a80d70031 0x1c3a541c3130531)) (q (w 0x1f9a542c82d106a 0x4c33e4a8785f6 0xa8a544c82d002e 0x15da545c64f108a) (w 0x24ac1a14a8d8aca 0x2a02495c2f909b2 0x8740d34a81819e 0x255a0d3c4a50942)))) (q (q (q (w 0x132c235495792ce 0x132e3e9829288d7 0x292c202850b0a65 0x14ce4048451089a) (w 0x1f4e09c8a730061 0x1b74547c0810259 0x104406a813914e6 0x1db440485330fa6)) (q (w 0x28e44a789ec8a67 0x1a8408285b48dbb 0xfbc1fa845c820b 0x1b742b2810508c2) (w 0x41603682fb0886 0xde421f843908b9 0xffc11c8a591432 0x4143a285330e0e))) (q (q (w 0x1f943b58281101a 0x22043e0806d100e 0x14ce40184650b3e 0x13a6274844f10ad) (w 0x29bc40288510a65 0x1b5a299c7d50b3e 0x13443e0852713ae 0x16642ae880d14ee)) (q (w 0x1b5c4f385948b6b 0x16d444087c113ae 0xff411d89f50682 0x1b43ea85331016) (w 0x275c3e045339006 0xd0429386d714ee 0xff411d89f509a2 0x16642ad880b101a)))))) (q (q (q (q (q (w 0x28422adc06d0b3e 0x3f433f85e701ae 0x36c07780ed02fe 0x9d415e82b1055e) (w 0x153c2c945b580da 0x1f4e53982930dbb 0x253e1278089013d 0x1f4a4f3c50d0b21)) (q (w 0x1d143b6855f01aa 0x20342da87c1020a 0x156c40387e50ed6 0x12c440284650faa) (w 0x2992082c8030a66 0x16423e9c2bd1376 0x279c186887b0a52 0x1db440481050ad2))) (q (q (w 0x200c3ea85330ab6 0x149c51b86d6820b 0xff403684d1150e 0x21b4406430d8476) (w 0x10dc1a182e5061a 0x202c11d87f713ea 0xa04299855b020a 0x41640187d50fca)) (q (w 0xc3606a830b0525 0x2552294c0850131 0x26ec3e9858503fa 0x14ce15e85990ad2) (w 0xbe0178555052d 0x4142adc2c50ac1 0x14be29789bc8fa7 0xb143b683118622)))) (q (q (q (w 0x20d438347f78b56 0x16ac3fb87d290db 0x168408247d3820a 0x1eac09f87068fef) (w 0xa642aa81530062 0x1d1418980d50526 0x41416284370886 0x200c3e9880b09a2)) (q (w 0x283411e886c90f7 0xb143b6880910f6 0x1f4c40584d1020a 0xe1a3fbc7f71006) (w 0x27841eb89630cca 0x1a843a28a4b0bd6 0x114c227844b1182 0x1b41fe88e3090e))) (q (q (w 0x1f943b581b1097a 0x24642b084371016 0x1fdc40685a7062a 0xb143e985b50f82) (w 0x3f2082c1b1020a 0x136c238438780b6 0xf341b945b586ca 0xd541a983948ccb)) (q (w 0x1fde27b848c8fa7 0x2026198818d0541 0x26cc436c18f0549 0x21ee30e86190b76) (w 0xd0a48cc6c109ed 0x7bc0b149558466 0x26ee27d848e92c7 0x12844f0c02d0945))))) (q (q (q (q (w 0x27d617a857893db 0xad2508c47b0841 0x164250cc17f01b6 0x13445164a3784fe) (w 0x26f628289bc9473 0x28e2340c0470d01 0x14b42ce4a3985ea 0x230c2868309068e)) (q (w 0x87424f81aa8a5b 0xde4246421d809e 0x24bc2304a5989fa 0x11e40be492f8a4a) (w 0x22b42bf4479806a 0x22e645c857e915b 0x299614a894b02f9 0x11fa53bc4110841))) (q (q (w 0x1582543c4e702ea 0x15c2514a918962 0x11a423f40578942 0x2a5625a85609527) (w 0x11a423e4a978b3e 0x2a6e2678a99895a 0x2a7607680ef0ce5 0x2a7e06b80cf0ce5)) (q (w 0x16da550c1a511bd 0x2a52551c2751382 0x12c0d54aa58b4a 0xc1c49088fc954f) (w 0xc6c2298864860f 0x2bc02586729553 0x15a555c2b1055e 0x1582556c4ad08d2)))) (q (q (q (w 0x24841a74aaf895a 0x21cc248434f827e 0xc1e18388fa9243 0xd242ca821b1209) (w 0x239210dc8fd0276 0x23ee2ca85931352 0x19ba558c5a10b25 0x6aa337c8411142)) (q (w 0x1a44674ab38432 0x2ad606889a4919f 0x15fa55bc46508e5 0x135c55cc8e3109a) (w 0x287c1a14abb887e 0x10a255ec2f9143f 0x11a42ab4abf81ca 0x2b0e17a86f29583))) (q (q (w 0xa6414982791465 0x2b1e06180f8958b 0x1e42562cac50841 0x12c425d87f113de) (w 0xd541ca83fd0ff2 0x1adc4a6835906a6 0x2b2e28685949593 0x2b362ca821f0269)) (q (w 0x5ea567c50b0b29 0xd544f74ad183fa 0x114c2c44ad386b2 0x2b5e16284ca95ab) (w 0x3e256cc6310d5d 0x164a429c42910a6 0x2afc3904adb8b32 0x2b7e162829295bb))))))))) (q (q (q (q (q (q (q (q (w 0x11d256dc56915b5 0x1582570c62d0d56 0x2b961648ae38b42 0x1232545ca8b067d) (w 0xb842c94ae789f6 0x2ba64a6839885c3 0x5ea575c90f0f21 0x210c55f4aed89e2)) (q (w 0x1e44390806d0732 0xd4c1ab8355058e 0x15842598aea9087 0x1a1c4a683531086) (w 0x1f941aa8357157e 0x78c4e848438e42 0x18043e8832f0bae 0x24743c881930592))) (q (q (w 0x1d9c28285110ff2 0x121c00287f50ec6 0xa8c1078687129a 0xd5c55f868b0c7a) (w 0x27b2002c0e506aa 0x2bae2c887f58a96 0x1fa45648561000a 0x1c8455f895f0d0e)) (q (w 0xd5442187a904d6 0x280a002c7e506ae 0xd4c1aa83951286 0x199c4208adc9087) (w 0x167c3fc83fd0fa6 0x1f944afc35706aa 0x163f487bd000a 0x2afa501c06901f9)))) (q (q (q (w 0xd5e390835706aa 0x1a2656986b90d12 0x1c0c3fc82610a71 0xfb41ff83fd09f6) (w 0xd4c1aa8395091a 0x253435b8ac906b2 0x1a243c883570d0e 0x143f887bd0fca)) (q (w 0x9ac14340058fd2 0x1fa44af800486af 0x131a002c7bd0fca 0x11a424045398406) (w 0x1c0e10084c68d13 0x14923dec8bd0ca5 0xbd4142495f8476 0x2b4e45084909593))) (q (q (w 0x2b7620380810145 0x2a4a577c59b14a1 0x166c2c14a9382e2 0xaca2c1c56909c6) (w 0x180c0ca4af1833e 0xaec0b8843295e7 0x2bde20f848095eb 0x5fc27d88d7056d)) (q (w 0xcfa46bc491091a 0xc2c4b94af985ea 0x96c12781e111ca 0xf0c21683a2849f) (w 0x2bf601a817a95f7 0x123424882130321 0xaf406a82948323 0x5c3514aff84ea))))) (q (q (q (q (w 0x1cbe397800d0026 0x20b6416800d1511 0xa1a544c451089a 0x27dc0b246e98dd2) (w 0x18642dd85fb01d2 0x7bc2bf4b018c3a 0x87c1f4827e9607 0xbf45818284843f)) (q (w 0x11ca1f4c84b112a 0x51c5644b0389a2 0x35c3264ac98286 0x294e52980f8960b) (w 0x2c14551c2bd1545 0x257450e4b05815e 0x1b45334a1d80da 0x287606d8a1c94cf))) (q (q (w 0x2c1e15e8275055d 0x193402f846b0165 0x2c1c0258197033e 0x28743a98af502de) (w 0x2c1448f82930282 0x17e2db8275057a 0x5240a2837d0921 0x12b458187728167)) (q (w 0x1c52326c0b30eee 0x514514405f80be 0xa40e44a1d8286 0x25ec2104a2982de) (w 0x25160d1894492f7 0xa524eec23b13b9 0x3941524af58aaa 0x2c1625c85609607)))) (q (q (q (w 0x1e7a583c0e50e29 0x2c26152863b0bd2 0xdca585ca1d0ea5 0x234c2924b0d8012) (w 0x2c4627d8594961f 0x12ec589c59f0ac1 0x20f435b864c962b 0x5240a186350c72)) (q (w 0x51458382a48c9b 0x1dac02f875b028e 0x2b6c3c3864d160f 0x18f4583464d8ed6) (w 0x1ddc05986bb160f 0x1dac32687830962 0x11cc58386ae8c9b 0x1e1c0a1814909a2))) (q (q (w 0x5145814b0795b6 0x265c2984b17828e 0x3f405d80530ac2 0x2c5c31d85e901f2) (w 0xb1c3268adb0efa 0x1d6c3b580e502e2 0x2c1c3b9871500be 0x2c6e2d0855a9633)) (q (w 0x1b5c58ec3fd0a49 0x1d7c11d89dd0c26 0x2c643a9864d1636 0x22840594b1f8ede) (w 0x2c6c3af89dd0c12 0x1dac58c87530c9a 0x2ab4583877293bb 0x2c7c27d89dd0eee)))))) (q (q (q (q (q (w 0x167c44e49dd8ede 0x17a407e806d0ea6 0x1c540728b170c76 0x1dac32689dd0f06) (w 0x118202fc05f0eb6 0xffc230464d8886 0x2c1e1f2897093bb 0x4ec1a44b198946)) (q (w 0x1cd42d082e5163f 0x50c14482850186 0x51c02f8757112a 0x27fc26887829643) (w 0x2c8e25c84bb0ee6 0x2b2602f8ac90ead 0x22545648b210ebd 0x2b243af82c10e2a))) (q (q (w 0x2c8c5714b21912a 0x213c50e87530592 0x51407282a50c72 0x1d7c590875b028e) (w 0x20f444a87151592 0x2b243058a1c9593 0x1d6a571c2c30ea6 0x51c0a28ae31606)) (q (w 0x2b8e38a8ac90c6a 0x1ddc581c4b11625 0x2b8c56486b30166 0x116432583a29643) (w 0xcfc55d8439066a 0x1d7c17a8b1711c6 0x7442b0876f0b42 0x1d5c3bd876303a6)))) (q (q (q (w 0x1a5c31a865100be 0x2c843c1871515c6 0x12cc58541d19592 0x1c540e880b30eee) (w 0x2ce56486b30c16 0xaba0e8c50513d9 0x80c27a41d384f6 0xb9414244f587a6)) (q (w 0x1cd422985690b0e 0x22542f480f90186 0x2c5c07286350c76 0x17c3ab8143028e) (w 0x24723afc0b30f0e 0x14443c1877706fa 0x16442c3830f14a2 0x3fc061873508a6))) (q (q (w 0x1df40a085e911e6 0x15a4036805f0eae 0x28720a0c0b30f0e 0x1d4c0a0c1410c22) (w 0x1c543af875b0586 0x10823adc76f0ac2 0x114c56a875f8a9a 0x16643ad47358e6a)) (q (w 0x5023adc0b30f0e 0x1c5405987870b32 0xd8c39a41418ede 0x2ec06182e5099e) (w 0xa2414289ff08ea 0x1aec3598631107a 0x12cc3b98777136a 0x50c0a381450972))))) (q (q (q (q (w 0x1e1c02f87570292 0x1d4a02fc75b0166 0x17e38a805f0282 0x1daa059c4b103a1) (w 0xd64233405f80be 0x50e1e985388283 0x1c8a0a2c4bf15f5 0x1e1454241478ad2)) (q (w 0x7462d1899a8293 0x24aa233c1e509b9 0x168c29644dd846a 0xc8e23283228a5b) (w 0x17c17682fd0489 0x17c06089f08a73 0x18fc2a68a108e2b 0xc8422985870b16))) (q (q (w 0xd4332472381aa 0x18fc2c5854d0842 0x114c06a83211122 0x18fe03688c6806b) (w 0x13d62c584f50259 0xb3c0538a211195 0x6dc14482850416 0x184c318831f054a)) (q (w 0x17c0c3826b0c7a 0x6dc0f382848e6b 0x9ac30986310e6a 0x8540db4735830e) (w 0x27540c38a23042e 0x288405385ba842b 0xa2423a82a5004a 0x182444a883d108a)))) (q (q (q (w 0xa6c002826b0c16 0x17c0c3815b08ca 0x1cd400f82888ea7 0xa6c002826b0c62) (w 0x1abc1c884748e6b 0x1d4c0dc87358e6a 0x11940c384910c3a 0x13040ad826b042a)) (q (w 0x1cd210ac05f13aa 0x12440dc89d50982 0xa2239ac465030e 0x1640dc475382c2) (w 0xb0c2b047578312 0x103c06f84288eb7 0x1d6a3b5c37d0ec7 0x2b84144476f8976))) (q (q (w 0xff426888b88ee7 0x1dee1be848c8eef 0x39407d477d88ca 0x1e1e40f8a348f07) (w 0x1a5a40fc5690aad 0x224626888e30fd6 0x231e30d869108b5 0x11c2465c37d0851)) (q (w 0x24ae2a1836509a6 0x266e4da8a710549 0x275607382730549 0x10820b3c1e502cd) (w 0x129a1b9c37308aa 0x16342ab44a78a22 0x27fe288859693e3 0x1ac2508c171101d))))))) (q (q (q (q (q (q (w 0x22b455b4a1d872e 0x23a626488e8915b 0x16644614a218952 0x82410985249187) (w 0x126e41e849a9447 0x108251ac2f90af5 0x17c3ff4a858aa2 0x1d9602f87648fff)) (q (w 0x1a2d6c05f0b59 0x17c2d8400780be 0x16ce02f85b28b63 0x16ea47fc05f11fd) (w 0x17c30e45bb80be 0x187e02f861e8c3b 0x16e230cc05f0c31 0x17c2eb45b980be))) (q (q (w 0x75602f81d48baf 0x2222075c05f01d5 0x17c524488980be 0x91602f82449493) (w 0x27a2224c05f0891 0x17c51849e980be 0xcce02f83329463 0x21ea4d9c05f1365)) (q (w 0x17c374487b80be 0x17e02f8b008dd3 0x2b262dd86050325 0x187243bc8770509) (w 0x56c3ca4ad58b76 0x16ec2fe4ae19006 0x4c36245fd82ca 0x205640a8017001a)))) (q (q (q (w 0x2922571c5b30745 0x2bee19f8343065e 0x1cc2580c15b0511 0x80409646df8dbe) (w 0x53448b42038406 0x24a64948470922f 0xa1414380230bf9 0x2c2e1ec851c8bfb)) (q (w 0x244a324c1d50c91 0x115c33b49138576 0x3941514b1788b2 0xbb44444b2184d6) (w 0x12602489709647 0x6f2592c4ab0945 0x13644444b2782b6 0x2cae2d085909653))) (q (q (w 0x2a9e1578aa70561 0x213c596c06d0379 0xdf41ca4b2f8c5a 0xa942a38abe9663) (w 0x11fc57e847c9667 0x1e41b8803695fb 0x13242668596966b 0x133619888888993)) (q (w 0x2cde136826f0ffd 0x24e61c280e91271 0x17ee0b185fb0c31 0x273658e89cd0dad) (w 0x222259cc61f0d91 0xa0c1a14b3b89fe 0x22c41f389ac967b 0x22964528b20935b))))) (q (q (q (q (w 0x232a59fc8a10ef5 0x16ec3024b419082 0x220c3bd4b438322 0x11c44a18394968b) (w 0xe3e1c7851c9287 0xd0a5a3c66f0bc1 0x56c1424a5594aa 0xd0c45b81bc9693)) (q (w 0x2d2e05f887a916f 0x258e23a896308e1 0xa125a6c0bf15c5 0x14e41228b4f84da) (w 0xa8613882a08a73 0x2b525a8c0251461 0x1af25a9c023014e 0x8bc0de46bd8b72))) (q (q (w 0x3b42e24b5582ae 0x11822e2c41304fa 0x2d5e1fa839d077e 0xe725acc17f055d) (w 0x61447f4b5b80da 0x10b42bb4b5d8c32 0x38c2d94b5f8aca 0x18447f4b6181be)) (q (w 0x159c176857896c7 0xcf25b3c88916cb 0x14725b4c2f9046a 0xdfc47f41eb83d6) (w 0xf401d8b3296d7 0x175c300403d81ca 0x14f42474b338326 0xfee21f83fa96db)))) (q (q (q (w 0x31a5b7c0e911fd 0x24e2063c5ad0bb2 0x38c07d45d9831e 0xf64292493980b2) (w 0xe14214452587ba 0x1cfa5b8cb610b66 0x6525b9c73d05be 0x6560dc81bd0412)) (q (w 0x15e2033c0670379 0x14744154b758ace 0x6e40b381ba96ef 0x2de618b89c882cf) (w 0x57c1454a439486 0xbac5ba4b7b85e2 0x2bce579861896fb 0x28aa5bfc9f90e65))) (q (q (w 0x8c0de4a2b803e 0x130c36c4b81803e 0x18040ca4b83898a 0x1460428050970b) (w 0x89c0dd82130a41 0x12ac28289c4970f 0x2e2e32081409713 0x2e3611882270c31)) (q (w 0x120a5a7c2ed169d 0x15042bb45818b02 0x2dce5b9873a971f 0xfcc1d183c10a4d) (w 0x53c0a682ae9723 0x2e5607384289727 0x2c9623485051649 0x1761bf805d0731)))))) (q (q (q (q (q (w 0x278a5cbc54b08f9 0x13240f049e381ce 0x476264811c83c3 0x13e2298c4c90a61) (w 0x132418744f98992 0xc2e264830a861f 0x22ba466c4c91199 0x132448248af8992)) (q (w 0xc262648308920b 0x4a006c4c90019 0x132400b40138992 0x29ae2648a6a802f) (w 0x14b2186c4c90619 0x132441a452d8992 0x29ee2648a7a906b 0x742299c4c90a65))) (q (q (w 0x132418341d18992 0x86e264821a860f 0x93a1a7c4c9069d 0x132448b424f8992) (w 0x1b6613886d88993 0x147428082270a4d 0x1b662b386d8922f 0xad25ccc00d0da5)) (q (w 0x8ec2934b9b81de 0x2e7e198861c973b 0x1a4a181c5b90605 0x19ea5d0c00d002e) (w 0x4ec37b4ba3802e 0x1d1a4f5c9eb027a 0x159c1814ba58276 0x5c0098b988607)))) (q (q (q (w 0x5b427384849733 0x1b741584ba7896e 0x3400b86729753 0x2eb61e0851c9757) (w 0xa125d7c2f50afd 0x12bc3444bb18a82 0x340098ba28d13 0xb9c178861c9747)) (q (w 0x2ece17d873885cf 0x10a25dacbb10af5 0x52c14a4bb786fe 0x2b344e84bb9829e) (w 0x2ede0748bb6959b 0x11da5ddc6c90a01 0x5c43444bbd89a2 0x2efe06d82b08d13))) (q (q (w 0x3f25e0c0890131 0x4240f0405580aa 0x5962fc81649787 0x1c7a0c8c4650321) (w 0x4c00c4b7f96fe 0x11ca00cc00d002e 0xacc3ae4bc582a6 0x2eaa5e3c14f029a)) (q (w 0x4c5d04bab8026 0x2bc613a8af09743 0x278c0c9c20f0325 0x67c1574bc993aa) (w 0x2f360ce8b9a9797 0x2f3e07680ef0d89 0x2e5a484c90903c1 0xee41ca4b9789c6))))) (q (q (q (q (w 0x2c6658c84a48773 0x21cc4654bd18966 0x12140a1803697a7 0x12602481ca97ab) (w 0x128a5ebc4b30ac1 0x23944b94bd98a12 0x19bc365497383c2 0x24864908abe97b7)) (q (w 0x232a5eec0e501f1 0x13bc0f04bdf8d06 0x249e49385e497c3 0x2f8e259851113d9) (w 0x2f9623f83cd098d 0x1b5a5f3c8ff162d 0x13444a14be98cb2 0x166444e4beb87fa))) (q (q (w 0x9dc0b481e097db 0xc2c5f7c2930532 0x2fce2d087da97e3 0x2fd627f818d091d) (w 0x3f2594c4d71651 0x255e034823f12ae 0x238a5fbc22b0681 0x144c2cb487190e2)) (q (w 0x296e52d80fc97f3 0x7825fdc94d0735 0x143427c4bfd84ee 0x3ea27cc905062e) (w 0xe8a5ffc0e300b6 0x271c0e34c0196c2 0xdfc57149c782da 0x30160cf8bd09807)))) (q (q (q (w 0xad2354c6a91789 0x21d41a14bc5833e 0x3e2604c461180f 0x8640d74c0b9282) (w 0x303e0bf82a4981b 0x304607680ef0cf5 0xa94199c20f0665 0x1af635e84e09827)) (q (w 0x2a6e28e83631535 0x295260ac40308c1 0x49a60bc069047e 0x12e43ad41ff83fe) (w 0xcce17e83328eb7 0x2b8a60cc603162d 0x149a60dc3850706 0xcc456a4c1d8da2))) (q (q (w 0xcbc5cf4c1f865e 0x9ec5ec81e0973f 0xd1a5ecc2b70aa6 0xe6a15fc2bf04be) (w 0xc3c2c34c2187fe 0x6141bf88ee9847 0x12c425a881a984b 0x1f1425a87cc984f)) (q (w 0x219618d88649853 0x2c72583cb07034d 0xc1c3a44c2b8da2 0x2e32616c7750e16) (w 0x30be0ca81bd0c06 0x2a9a51eca3d01f5 0x1e92618c2af1206 0x3ea619c2c50582)))))))) (q (q (q (q (q (q (q (w 0x2340f04c359282 0x30de28884a2811b 0x30da61cc9410515 0x782264c1e10992) (w 0x294418744eb89d6 0x2bf40f8847e94a3 0x2f862b58be0986f 0x3f257ec54b15f9)) (q (w 0x2f842c54c3b80b2 0x2952187c30f0b0e 0x2d144124a5580da 0x130e26084c313b6) (w 0x2e72081c4310205 0x23d43f74431907e 0x251247ac01f1702 0x13f459d49458a22))) (q (q (w 0x2d160aa82849677 0x2bc25c0c0e91849 0xc2c4b94af18576 0x2f161618bc492e7) (w 0x2fba5dccbb917e1 0x166c5284be194fa 0x2ca625f8b2894a3 0xafa1aac3551835)) (q (w 0x130459d42bf8b52 0x2f260018bc89677 0x13e239ac15b0e69 0xd4c5c844f98b46) (w 0x2b1400486649723 0x16242aa842108f6 0xa6422982930a9e 0xd2190c32101aa)))) (q (q (q (w 0x168c52140358e46 0x13e618d84f888f7 0x1e0a2c4c9db1721 0x26ac553472380da) (w 0x166613a82bd0b32 0x13aa3c1cb3f0ccd 0x13ae2c3858b0ad6 0x1cd24d5c06901fd)) (q (w 0xada4edc8a1109e 0x1dc1e24a438a9e 0xf164d0890880ef 0x1782484ca710921) (w 0x2ce428049a1914e 0x2b16198861e94e3 0x23ba59cc1590511 0x248607289210a8a))) (q (q (w 0x11a4256850f13d9 0x2e463688638967f 0x21044b3803d01f9 0x193c3298bef908a) (w 0x306e115861e97e3 0x154c1584c25846a 0x5c0068360987b 0x197c5cf4c3f8026)) (q (w 0x1b40ad89768cbf 0x37c605828892ef 0x104c05c4c4184de 0xa2c0b086e88173) (w 0x225424d46e996f6 0x29a61ba8a688937 0x1a84621c43711c5 0x311e41b80f8988b))))) (q (q (q (q (w 0x1c162b4870510ad 0xace0a7814d0565 0x4b242bc1a303c1 0x4d2624c07901a6) (w 0x7942934c4b8116 0x13437c41ef83de 0x1922602c4b3180a 0x30742f34c4d8456)) (q (w 0x2fee5fd85e6989f 0x31464d580690802 0x114c225844f0031 0x11a40b988c498a7) (w 0xd841ae86f898ab 0xba417b861c8df3 0x1d4c1b3888e85d3 0x8423a42f782c2))) (q (q (w 0x315e1368286911f 0x262262cc0cd0da5 0x7941a14989819a 0x2f5a62dc2f10516) (w 0x2f0c0994c5d8592 0x317e1f082211787 0x222241bc83711c5 0x180c5e44c61876a)) (q (w 0x308a631c6190b76 0x5c1ad4c2388a6 0xdc41b583b30026 0x5c1af842098cb) (w 0xecc009800d14d6 0x29ae1b18a848767 0xe741cd83651805 0x319e02682b49807)))) (q (q (q (w 0x30ea5c2c5b11709 0x55402f4c3b81c6 0x25740de4c6982b6 0x2cf659e81bc98d7) (w 0x179c2f4884f0cae 0x31b611d806d01fa 0x31a227ac13b09e9 0x31a614d800504d6)) (q (w 0x2cf2086c10d002d 0x247259ec6590c26 0x2cf43388c6f884e 0x31b6036823b18da) (w 0x23d2063c721018d 0x31943944025804a 0x8ec11f86fa91eb 0x31ce042809a98e3))) (q (q (w 0x1b8a4fbc0e913ed 0x9ac5a44c7585ca 0x856450821498ef 0x18e442786b70e69) (w 0x3e44a083568e6b 0x30c2de80f898f3 0xaba63dc26b01ca 0x150c4bd4c7d8aaa)) (q (w 0x394486497b8816 0x32062f5890c98ff 0x2c12641c4110aad 0x142c4614c858592) (w 0x302e6058b009187 0x2fec07f4c878186 0x26d41f3888c97f7 0x30e661c80fe87cf)))))) (q (q (q (q (q (w 0x3f2644c2f30186 0x6cc1cd4c8b8bc6 0xa942a189088367 0x303c252490991de) (w 0x5440598778981f 0x24842a38908991b 0x2b6656c828a9243 0x11d2647c1871369)) (q (w 0x13aa0aec15d06ce 0x39463c43098612 0x13ae1388ad488eb 0x61c490c0e51241) (w 0x61c1be892095ab 0x29642068ae29923 0x19ba649c8cb0ed6 0x2bc06c4c959622))) (q (q (w 0x25d64ba872281b3 0x232a64bc15b1911 0xba457d4c998a8e 0x327622084609937) (w 0x8941a04c9f87ea 0x326e64d8ca18662 0x328e22b8c9f0c82 0x1652224c0c10891)) (q (w 0xd842c04ca58a26 0x4c0068c65002e 0x1d62227c44f0896 0x8d45cf458194fa) (w 0x327253ec343067e 0xbc0964c9d87f2 0x1845b0402f8062 0x274e03089d28063)))) (q (q (q (w 0xe0e27e838310c5 0x207a653c5ad0cb9 0x8c0634ca984ea 0xba41988bf6818f) (w 0x32ae3208bf794fa 0x23fa5b7c0e716dd 0x1df44124cad8076 0x13045bb4caf8982)) (q (w 0x84c48c4b77897e 0x32bc3be89b50c36 0xba61748a7c8427 0xe6c1ca802106d1) (w 0x16c42078b949233 0x303a037c06f0b9e 0x1ba2e7c375084e 0x17641ca839b0042))) (q (q (w 0x29f2037c72106fa 0x32aa2ecc64105ce 0x3945634b95993a 0x31405f85b2958f) (w 0x23fc64f8b16981f 0x150c211848c993b 0xebc0b0888e995f 0xf241e3847c911f)) (q (w 0xdf448743c98812 0x24f6208893c9963 0x18642dd8b6f10d9 0x297a436c32f173e) (w 0x1c541744a5f80c6 0x1dac5a142e981f2 0xd543374b4386fa 0x19bc14f849286ab))))) (q (q (q (q (w 0x1c544bc4cb39142 0x32d630086050b62 0x16ea033c23d00cd 0x10824bcc71512f2) (w 0x88c2e04cb786d6 0x10c62188ab69973 0x13d6229831b09e9 0x32ee42088a11685)) (q (w 0x188265ecc6d12a1 0x36c0d94cbf8b72 0x21044bd88ca9983 0x195c6554cc3907a) (w 0x2e7423781bc998b 0x213c1fe823b0fde 0x2dda663c6d1129a 0x2692664c82b07fa))) (q (q (w 0x27d43ee49a581ae 0x141c4e24ccb8f6a 0x333641e8a14938b 0x2852667c2c10561) (w 0x13040ad88631146 0x228e0c08b5c90c7 0x1dda1e0c3c109c1 0x57c59d44e18886)) (q (w 0x20f435b8ab70efa 0x159421486830d0e 0x13442bc8b750a7e 0x1b9435285b506fa) (w 0x14c62988b0496bb 0x31445189b30549 0x148a5bac26b017e 0x8f43074be997d2)))) (q (q (q (w 0x223410481bc99a3 0x289a669c15b00da 0x240c1574a27907a 0x12a40a6885699ab) (w 0x1b4523485788d2 0x24f6226893c948f 0x3e266bc2ff18f5 0x248266cc0fd003e)) (q (w 0x22da1c2c18f070a 0x16ca45bc22f05f2 0x21144b389e519b2 0x3f266dc64f0ca6) (w 0x27941538cd9195a 0xfec350863d0bd6 0x186430f84590746 0xd0417c82eb0452))) (q (q (w 0x8a60728457067e 0x3f41fd803b15c5 0x2794153845919b2 0x195c42289670d3a) (w 0x115c114864f0ca6 0x282430c422981ca 0x12b42504ae3957a 0x13c5924cad88d2)) (q (w 0xbf45a2404f9712 0x5e44cb88c4964b 0x337621c83a2968b 0x270a66fc0bb17b9) (w 0x12b424049c387f2 0x153c24c859099c3 0x339613d8a7a99c7 0x339e2b385651651))))))) (q (q (q (q (q (q (w 0x2d72674cb3b0a39 0x269c3374b5d88ca 0x232c217821299d7 0x20f442088a10b6a) (w 0x6cc2f185e107b2 0xdf4232848701fa 0x33b64828348885f 0x2c8a677c0db085d)) (q (w 0x7c41a34b2385fa 0x3f406d883899e3 0x210442f88ca99e7 0x3e42f185e1112a) (w 0x4143ca4cf58186 0x2284588849299ef 0x8ec339449386fa 0x5340088b1899f3))) (q (q (w 0xefc1dc4cfb82a2 0x33f61fe864c8773 0x33fe3ac83150b01 0x131c0a8814b1191) (w 0x134460e48c988fe 0x12e41a086750caa 0x14c0e1889f0446 0xb0c5e380db0366)) (q (w 0x1a4c38b814d0296 0x227e00a80110016 0x8ec48e87bd0681 0x273667c89cc978f) (w 0x12cc1ba8bc70ce5 0x2c00a84a30952 0x1c5c0a8814d0022 0x5425989cc8953)))) (q (q (q (w 0xd024e6c0110016 0x2c00a82c719f2 0x3541944bc78022 0x2f1c194c581052a) (w 0x1a8432c8af90eb2 0x77c0a5814f03b2 0x160656d8789066e 0x440a78a810529)) (q (w 0x227c3aa4bc78296 0xff4590837d197a 0x1c5c57c864f108a 0x2c33f8adb0f12) (w 0x19ca44fc011002a 0xb1c3b68c1d9922 0x1d6457f8bc70d26 0x110c39b814b113e))) (q (q (w 0x1e2438b858111c6 0x4400a800b15b6 0x13ec4e68cfa8b03 0x12a62c087790952) (w 0x9405380e313d1 0x3f4471811318da 0x179c34d834301fe 0x1b411d8cc70caa)) (q (w 0x2f4425686730cea 0x543bc876d19f6 0x5440a680110016 0x1a4a053c7170ece) (w 0x5415e82c7183a 0x1d6419480110016 0x77c0a5814f03b2 0x1daa2c0c3370e2e))))) (q (q (q (q (w 0x18c32788ff1082 0x11640d985d9162e 0xcc4072838508ae 0xdf41fe877f0ece) (w 0x1c5c2c082f51576 0x29c2548adb0f12 0x1a4c1618b928953 0x160465e87550952)) (q (w 0x2c00a837d15b6 0x19fc05387170022 0x29e00880150016 0x29c3b082c11725) (w 0x4400580150d26 0x52c0ec88c88953 0x32fc120415182a2 0xbb4293851d041a))) (q (q (w 0x157c67d458189a2 0x4ec17287790692 0x228439b86b10efa 0x1b3436584431096) (w 0x13ec2b1851d10b6 0x1db42d085951562 0x1344053876107fa 0x4400580150cea)) (q (w 0x83428e40a78f12 0x2c00a867e8bb3 0x324438b47378022 0x12b425c869f0ce6) (w 0x4400580150e6e 0x145c05381510952 0x10e454640a795b6 0x20f41d6875282a3)))) (q (q (q (w 0x18b20b0c161112a 0xa8a1d6c62713b6 0x29c3b844a9910a 0x53c0ec8328814f) (w 0x52e3ac81df0296 0x3ea0a7c23f0685 0xbe45cf41d98076 0xbd454541df94fa)) (q (w 0x12cc37c432984d6 0xa8c02d84ea8df3 0x18dc07e8cd913ca 0x1645b144eb92ce) (w 0x6e4137826d171a 0x1cde0ad8b011162 0x1d8613a88af15bd 0x321425c85a71199))) (q (q (w 0x1de61608ba88ecf 0x16541a687bf0691 0x1efe03f81248eff 0x8dc42dc4591111) (w 0xfec2938439045a 0x216a116c403182a 0x2ec211bc43f0872 0xfee33682fd02be)) (q (w 0x10dc2218a810841 0x54c17289128807 0x212c26887eb0afe 0x100c43882a4913f) (w 0x19ec40a826901ca 0x5fc44d89f10d46 0x12cc25085610d26 0xd6c1b086f917a2)))))) (q (q (q (q (q (w 0x292c163835f06ba 0x29c1d883a70756 0x13ae19c84ea90e3 0x137449982090d32) (w 0xff4490877711c6 0x205407284d10806 0x2c6c35186750cf2 0xd441b08517119a)) (q (w 0xdf4330835f06b6 0xeac52588710d3e 0x19ec05383b1074e 0x21044508c929163) (w 0x232434a84609193 0xd9c1b280e5070a 0x134423283fd1286 0x19d440a840306fa))) (q (q (w 0x1a7c1a888b10972 0xeac52586a310e2 0xd7c33083b1074e 0x22c633d80a706b6) (w 0x22c2489c4b91199 0x14c43c348b195b6 0x230434b8053113e 0x100c1fe82c711c6)) (q (w 0xdf41b0881f0cf6 0xd6c1af88710d3e 0xec41d383ab1496 0x22c43498275014e) (w 0xec41d383ab102a 0x20dc66f4531814e 0x55c5c38302903f 0x1b4466385e50afe)))) (q (q (q (w 0x179c42587eb109e 0x3f426883fd0bc6 0x207c1d984550222 0x19d456d867b0806) (w 0x1a4c0d380e5095a 0xa041ae866106c2 0x1a8c298867300da 0x2054525835b06be)) (q (w 0x29c1d883a70756 0x26a442b817c8607 0x2bfc186894b03ba 0x9d415e80191502) (w 0x238c05884208033 0x4442b9840308aa 0xc0c00c8ca90cf6 0x19cc036835d06c2))) (q (q (w 0xd6c1af86a30a62 0xec41d383ab102a 0x100c4714019814e 0x25342cc869b0cf6) (w 0xdf456a839b0d26 0x20541fe80190d3e 0xd7c1ad86a300da 0xec41d383ab1496)) (q (w 0x662988673014e 0x2c60bd84c70905 0x2d9417e822d0b01 0x212c368869516ba) (w 0x232c34186871082 0x19d440a869f07fa 0x145c2d0876718ba 0xd6c1a8866106c2))))) (q (q (q (q (w 0xec41d383ab1496 0x6436981b1014e 0x153c51b417d866e 0x39434982b11132) (w 0xeac52585a10d46 0x145c05383a70762 0x31720eec0db0592 0x5f40ee822d8b42)) (q (w 0x15cc489867509a2 0xd84053835b074e 0xe3c51c417d8a2e 0x18e441e884b0da2) (w 0x39415288ef0c6a 0x128413584fb0d46 0x2f44259869302fe 0xeac525835d0df2))) (q (q (w 0x134400c86d30762 0xe9c2b989130cea 0x145c1b080a706b6 0x2d720eec17d0cf2) (w 0x9fc2cb43039682 0xb0c15888990a9e 0x1cbc06d80e50d26 0xd440ee869f0606)) (q (w 0x19d41d883ab1496 0xd6c1d385731226 0xbd428b8361014e 0x64369817d0cf2) (w 0x77656d867a82fb 0x16c491417d82fa 0xd942078b1711fe 0x13442a1894306ce)))) (q (q (q (w 0x2302181c3fd06fa 0x16cc210805b086e 0x116418183a30176 0xd941b386a3084a) (w 0x150c1a886611286 0xdf4268840d081e 0x19d440a83fd1496 0x19ec28b83611226)) (q (w 0xeac1ad835f02fa 0xc0e05383b1074e 0xff41528b910a39 0x13ec351881501ca) (w 0x12cc349817f0942 0xc0c34f86f917a2 0x19ec489867509a2 0xd741ad83610a2e))) (q (q (w 0xec41d383ab1496 0x2b6c0be8547014e 0x14742458c2e82fb 0x24e4391888d1236) (w 0x182c33486cd00da 0x2ec24d86a30bc6 0x20541fe8a4b0cc2 0x29c1d883a70756)) (q (w 0x19cc00c86d302b6 0xdf45dd430382fa 0x246c28e861f06ee 0x182c33486cd170e) (w 0x10dc35187eb00da 0xbf417683030842 0xd7c1ad86610de6 0xeac40a83fd1496)))))))))) (q (q (q (q (q (w 0x56c05383b1074e 0x5f433980190da6 0x1684195430389a2 0x1a4c3ef82c1055e) (w 0xdf43518ad5197a 0x75c34f827f0356 0x1e1c46680b1095a 0xd8428b85730606)) (q (w 0x19cc525881506b6 0xe9c00c86d302fa 0x77405383b10756 0x2c629f84288033) (w 0x5f607e8b5101fd 0xba2181c56d1905 0x1b62195c6590bd6 0x2e7c1a0438f881a))) (q (q (w 0xb7a1d5c2f91492 0xb7e13a82b91382 0x27a21d8c0bf0b61 0xa6c00289e31642) (w 0x15fc43389d88767 0x2d22263c2fb084b 0x14c644a884b0f96 0x160644a884b1769)) (q (w 0x1184105832f046d 0x2f2211bc343067e 0x82c19a45999832 0x2fc0ad8c408bcb) (w 0x2afc52f8b428db3 0x1ab442088a111e6 0x1be61be84650d4a 0x1c8e031805b1975)))) (q (q (q (w 0x19020d0c0710341 0x3114210476788b2 0x296c07e83630bd6 0x207e0728c6a8f97) (w 0xfd441bc43f08c1 0x219e135897490af 0x262438c2f51871 0x2a5244cc0a307c6)) (q (w 0x160434b489f8b56 0x250407e48b191c6 0x227a477c0e5055a 0x139423e49138582) (w 0x92c482494b896a 0x173617a85cc8497 0x25d61ff81bf0dcd 0x27060c3837d1211))) (q (q (w 0x3f2119c233173d 0x268602d818f1342 0x150c35b820d0929 0xcc415486390952) (w 0xaa6072818d1012 0x17844228c1310a9 0x2fc56444a985fa 0xac413d81e090ab)) (q (w 0x276e0368a62939b 0x28de02d804101f9 0x2576036895d1119 0x28e6228844d0019) (w 0x15fa531c2ed1145 0x90a540c30109b2 0x16ec31180e300aa 0xcfc105861d0bae))))) (q (q (q (q (w 0xb6c0964b418686 0x304c15142db824e 0xede1db83689687 0xa2a5a8c46919c1) (w 0x32b25aec1e703ca 0x10924f0c46913c2 0x2b6c3dc44258f02 0x1ee634e86ac8f03)) (q (w 0x2d6c3198a3702f9 0xff43d4871b00da 0x184c2f5878b0476 0x2d8e36788bd0dae) (w 0x2de25c3c13d0699 0x2a9a5bcc5a10eb2 0xd1c5bc83190dba 0x1e042b98b030b42))) (q (q (w 0x16843ac821a8633 0x1bf464086d696f3 0xd2c1118257163a 0x1ecc288890513a2) (w 0x4ec2ca84fb1922 0xb243c585a10eb2 0x30cc3d6871b01ca 0x262c02b425796f2)) (q (w 0x95e12b87ae8dfb 0x284a5c8c2711145 0x26f4258846909f2 0x1eca27cc7590166) (w 0x95c3db84f91922 0x1e2c38d8c330f5a 0xd1a12bcb790592 0x58c44844f999ca)))) (q (w 0x16b458285f90f62 0x2304010878b00b6 0x1da4598876b0d1e 0x21041fe87a90f66) (w 0x238c34c88bd0d2a 0x218f02 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(16,348487362764328862559625164210943432163353),(18,4169401036213244305413),(22,15503777959),(23,564567155771003225575670390932),(24,123615875086324775648419849),(26,140754468380829),(30,103374594950219900188172295),(36,70125298492524353197252774),(39,132506655170695),(40,7305658333200229924999),(42,1261021641035620359),(43,1071984270166999137),(46,1477228511097069575),(47,28317776298909169624835092882556359134184931999748),(51,10920981420936351916049),(55,59489890207579233004888679977465348112),(58,92370050818182),(59,578524555094182224912445523076310490021892),(70,837764099563708551),(72,113811198836890),(83,1335409),(86,124824616366432827151122451),(88,1540298698364862486),(89,16175128802),(90,100067639189659),(92,801727055402270867),(99,1365185175439622160390),(108,810733704968315012),(117,25994340335139282386731012),(120,62870636653085369849487502),(129,155035032059931),(130,8412530502476195242009),(134,9224362942036186472595),(141,15790975927630359339028),(142,76171182117838041390874757),(160,222108194734179),(161,138554573168781),(162,1837528577592639554),(163,9261130317297867784340),(164,77380107761787543065853968),(165,1135012671562997812),(167,1441214007528095761),(168,1711436585126076507),(174,1603336999258103813),(176,15385071001762416197637),(178,14315123785353289572356),(179,732948758531360015135107252228),(189,810742502202318980),(190,693267278405405726601897902086),(200,886453927976558133305177079814),(201,10847144917140509089798),(202,732949363068065805943653335046),(208,70126220762169645747806343),(211,70126220951332925597876358),(212,1035927981531660455),(213,1035923583082487942),(214,1035927981128999046),(215,1035927981531652230),(217,360326454774513672),(218,11843025890646184722440),(223,176478126571600),(232,8892199939423304171680),(233,102816686727334),(234,1806001728584532012),(236,10330352335408188260359),(238,80273342496892),(239,1000352270420351415916228501559),(240,102266259734690),(245,13577312605486631493677),(247,1657386790648389669),(253,837769598330101906),(255,66497893727275173822021780),(257,8744747577974843482260),(264,1396146124410445839),(265,59487618042913527563070806783777407042),(266,1022569606016082725675769102377),(269,1153027619828285597),(270,131404995559591),(271,131957436235919),(276,20771337609743961784390301034488209425),(278,15503728809),(281,122105418783589787157012497),(283,3925366737142386083887481836387264635949473836),(290,277330607695589446404865884176),(293,7121294490099111927953),(295,8892145892378209919121),(299,106114952962100),(305,1153054008711544977),(306,8855301943827497287845),(319,1080995317645164718),(336,1396149973305188390),(340,255041944812201889348811350041),(342,1387141674270367780),(345,101167352012950),(351,9335137974922719453353),(362,155039394127890),(363,128150638163960843855085594),(365,5111711971772587458231506138464396),(367,106115154485383),(368,17181401243),(371,14905446628856040955950),(372,3568500366793346693032449944603238202729480198),(379,13135468944695324999685),(385,15168397490),(387,9445602261633315610769),(388,77380587593326033643094178),(389,851279847053607069),(390,6789217068525882196125),(391,77380587539282836839481501),(392,77380144835424623583994018),(396,596745436395575775183840280628),(399,1396149973036736550),(400,139100570427549),(401,13134545706772720951337),(403,1135012671898681500),(404,4611978786491718869014),(405,589387837002604726374606239248603918024710),(406,2924887),(409,37782842860965802996572199),(423,633883637721724649017456173201),(424,80273342496835),(426,68623626609927105111567156882696192004),(427,1387141674270367764),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(436,1459221259950268420),(441,623990696615275976631885398148),(449,13208377720165559361615),(450,463918594066161671),(451,153933305790471),(453,72543150028157623897014408),(454,15436669062),(455,124826203002631686776643639),(459,1603349094557589540),(465,15053020595190753755202),(467,923326993851793540),(469,8194885799283260360118927870058537),(470,11400551763843150684201),(471,1261037034399662085),(472,118779396986059571631013892),(473,6287762397439232959580875475959812),(475,1459221260285812740),(476,180326148710470),(480,13429734148748914237484),(482,6346409632467187318929),(484,8855482116403384426702),(495,131955422757063),(499,31133566489221897969254408),(500,15385147558008279416877),(505,123314603042287727034376258),(509,114859316620751259287593005),(513,63475837468670134038831197),(522,85838345315539249942134796),(530,445705566861896854066581479465),(535,2535578530158825217404027535540232),(536,279807093676109723846278717476),(537,828762948898160788),(548,168797668150216573936684183444274720972806),(551,9335083947121561804964),(558,3911115114877123395650),(563,14021128846212858257453),(565,15436906723),(570,3210003715043230949396),(572,1049447026616762533),(573,132504104485021),(585,1860127390505295910),(589,15385071001762416369684),(590,9445818464106941358256),(595,1044962120431952038),(596,5699666615674836411976827741290518),(609,1035890043883544624),(611,37783101313557161721536541),(612,70126220951326327857029282),(613,846777897163571333),(614,17614096554156082120668585983862038572),(622,563012082002829357),(624,4612194980717128024093),(628,140754468872397),(629,573053119504604507091904273447778280218646),(633,1135039063399366860),(634,77380587588826832062095508),(635,1648379043718479918),(636,633898145016036472505312370850),(640,1648378493358686254),(641,103366375415941),(650,8412562077158187901096),(658,202317723459632),(660,6493974569610130817159),(662,1139543209829400738),(663,1085495616254386338),(664,126035128835757662777286697),(665,9335079422629535613090),(667,10920927384338228887577),(668,419248647505922664539475915849179544715280),(676,1878068121400131634),(685,140753059193013),(704,15385147558008749203492),(705,139104396026076),(708,1010270297401675909507230244912),(716,51509735024652564827506471516124807187),(718,139104060186812),(726,1751936540138848260),(727,87971467542675),(728,1769950938648330244),(729,1842008532686258180),(730,1603350193599430733),(731,12282405014),(732,1751958533056086060),(733,1823994134176776196),(734,1265544484197122068),(735,7748447747163028619411),(736,2398346971949840908308),(737,137454121574547),(738,12282208403),(739,8117553784115428565140),(740,1126024165750956215),(741,1445717610041311280),(742,4611978786491584626724),(743,767592950577887042332709543986),(744,3318029),(745,3481873),(746,3514641),(747,1769972931565568044),(748,13577312604387119865903),(749,3252501),(751,7121262956098378498064),(754,1432179320012849201),(756,3514649),(757,3547417),(760,3318043),(761,3416349),(762,3514653),(763,3547421),(765,262460819671553603842240454660),(766,51177306242105847302383458256748167174),(767,3350821),(769,3252519),(771,3350823),(774,1441220604597764125),(775,216195324652494868),(777,3547433),(778,124826092160020613624643610),(779,14352044320389790793794),(780,1783483730447679532),(781,14499618272979467206722),(782,1819512527466643500),(783,1842030525603495980),(788,124258908332187),(789,3449141),(792,3547445),(793,1333091880732508185),(795,3449143),(798,3547447),(799,9664012297),(800,14942340130748496445506),(801,208915598762076),(804,3910993502292410744876),(805,3350847),(806,1585335794821365789),(812,3547457),(813,3252549),(815,11990861065210066034732),(816,80273342496875),(818,130307430326404),(821,508966136084504593),(822,14020088513050473570349),(823,15237506057473788264470),(825,756685010740740136),(826,1026900988382969956),(827,14610298737421724516418),(828,864771401797632064),(829,1134987379439861884),(830,1080944183911415920),(831,80273342496854),(832,1044962122310688903),(834,3449175),(836,1040457421158785193),(841,819735405523927094),(846,3514721),(847,1035908187637710950),(849,80273342496792),(851,3121495),(852,1896106160080855138),(853,3481957),(856,14020088513050473963580),(858,3449191),(859,3481959),(862,277331515939669825596911108140),(866,80273342496864),(872,3481969),(873,810728206269186100),(876,3726634145196720463891),(877,657604719426961424),(878,2097331),(879,131951059673112),(880,13134568224770857803817),(881,15385039458423552778281),(883,1441187618913329169),(884,51177428023221085793878941840464576518),(889,4612194980714644938793),(892,7241075274680326177755466064666630),(894,1153052362061701217),(897,1135039063399170237),(898,140754468700333),(906,14942159953224739758086),(913,8376890211578125284721349147959305),(919,119860593524760),(922,11474338740137988890665),(923,419277059774614987902954369941925930410004),(929,13577366650332836798481),(937,11363649242107861958661),(939,10920936384940078211079),(941,140752857784489),(943,138003474841748),(944,7121267470701176307860),(945,1540278906014343187),(946,59152694578462176571797440854736879652),(947,122407650382623478081224770),(948,1035926876180766772),(949,1540287703248216083),(951,140753663090857),(953,30528992813381748808515604),(955,4612194980717128286268),(956,140750441865366),(957,1612349146651181143),(958,1612349146651205719),(959,9445863475360981860512),(960,12080611380),(961,1481744757457436759),(963,1026940575633997924),(969,1337631218984419376),(975,153934379556886),(981,34156139337704901708029969),(988,2924897),(990,2695489),(991,56825896815999337094086801),(997,519979550924586510541452918792),(1001,22012362819),(1007,981897982156210240),(1011,37783101282034713109168169),(1013,15385147566807594008612),(1015,1477242806694608904),(1017,436899746759081992),(1018,138004683096295),(1019,906280311750288467691158683694),(1021,1080994217999442085),(1023,2150190453584585897409895756611588),(1028,11437445232199360462895),(1034,119860593524832),(1039,26296165934661617118814216),(1046,1080983771162443888),(1048,1481753004465725469),(1050,9445602261634590720145),(1051,1585335794821365837),(1052,101167352160406),(1053,176473294159880),(1054,3416421),(1055,3023205),(1056,3383639),(1057,1135032458006888515),(1058,3383607),(1059,2547993),(1060,2287643992258225815572),(1061,3416445),(1062,3121505),(1063,3481897),(1064,2097405),(1065,3210102802479491235860),(1066,16948995716527066676862577939511820292),(1067,193522435891277),(1068,3121521),(1069,2150175605558739445819580415852588),(1070,11363464594523139842073),(1071,11363568183911840456729),(1072,16980476124),(1073,3948067158065498464297),(1074,139102986444957),(1075,26296165957179615255666708),(1076,17247993920),(1077,7084252354570109820981),(1078,28317776302992558027903688022702974432708674076676),(1079,139102986444981),(1080,37781330178397317089099784),(1081,2941271),(1082,2892097),(1083,1445688469291941924),(1084,101709120864280),(1085,3456759802610970293228846808983953707041439748),(1086,309521886228302928163606331430),(1087,2398355982998929981462),(1088,140753059111093),(1089,3023207),(1090,170978420703280),(1091,1607847196626649136),(1092,262470492037476332793191841836),(1093,103366442524819),(1094,10920927384338228887560),(1095,107604728577300715888910341),(1097,846777897297813652),(1098,3416373),(1099,72845455256526777146785932),(1100,7637744768020833730696),(1101,16980443320),(1102,140753059094697),(1103,132506520658104),(1104,3383655),(1105,2150098843603716459575852614696964),(1106,26296534932603932728795161),(1107,1860016886029533206),(1108,1391681012522254396),(1109,37783433305389451108917273),(1110,37782916823603376103587876),(1111,869298644079460514),(1112,37783101264017565485015076),(1113,4612235510912603635741),(1114,8560320698774472663204),(1115,4611978777144930369544),(1116,4612172460519632535612),(1117,37783433282875301464260644),(1118,3449161),(1119,436899746759098436),(1120,436899746759098376),(1121,16980517071),(1122,1044961022799282309),(1123,3911142138673910874178),(1124,4605257708740782217914467347367058515221856260),(1125,1540287703248683030),(1126,76171182117838041390874820),(1127,1477242804882317329),(1128,3449129),(1129,3023145),(1130,115461875466333),(1131,13208692997978132856902),(1132,101167351906451),(1133,4612235510914415722556),(1134,8855464076159572877366),(1135,127008962560166),(1136,2398355985748044693524),(1137,193521630584924),(1138,138000387637410),(1139,1540278906014556182),(1140,1076487317018214562),(1141,4612235516959917588540),(1142,4612235516959917514800),(1143,26296350433634148675690504),(1144,175933739245628),(1145,3514697),(1146,981897981685694488),(1147,2951794330158475034632),(1148,34155733387751284634075144),(1149,9445561728687987327138),(1150,1153027619828400285),(1151,1787965337157812228),(1152,228700096462856),(1153,9445602263833815408807),(1154,869298643609600157),(1155,33249260460539738727956502),(1156,31133049903827740552118294),(1157,1711471770639220828),(1158,1261030437330010129),(1159,1477219165248233497),(1160,14020088513049064480837),(1161,132506520658103),(1162,2398346971949840908296),(1163,911234489795985226393818087465),(1164,12102523333613684621382),(1165,1477242806694625288),(1166,12101573072442370629657),(1167,100617461989524),(1168,3800421130838347137049),(1169,2951794317512816099336),(1170,1477242806694625348),(1171,940942028867029695485570678852),(1172,3984951637364395507720),(1173,1603343596529541197),(1174,8855193813449732988937),(1175,4169459609949858037808),(1176,1589832798117167152),(1177,4169450602750603296816),(1178,508960090381402120),(1179,141302546006116),(1180,10330568516986596392967),(1181,1126020867820241053),(1182,1794205),(1183,153940822007828),(1184,2531609),(1185,3984951637365066612804),(1186,1044962122512392367),(1187,1040432681274720431),(1188,34156213174254881468710950),(1189,1085493419445952708),(1190,3481929),(1191,8892267488468502978700),(1192,4169401048307872243732),(1193,2398346971950914674710),(1194,1441187618913361937),(1195,4169256928720676110353),(1196,92368640614409),(1197,3579082725447514095624),(1198,3726481016212118773782),(1199,13577312605486631624745),(1200,196264503443464),(1201,881501563282706316697627066372),(1202,574472489769213077312093102117),(1203,3449113),(1204,2629913),(1205,13134568224771730079753),(1206,819741454247321734),(1207,101710597455926),(1208,13826056326),(1209,815247201609728157),(1210,3579082717203525869585),(1211,3726481021160122425364),(1212,122414069709916001290829830),(1213,13135072653769861390372),(1214,8117414155483744444556),(1215,8117414164280441471121),(1216,9445872513900143747260),(1217,4611978786491718869030),(1218,131948912369735),(1219,10738581527),(1220,990895282853224595),(1221,17181819107),(1222,15385147558008749203476),(1223,13023964316573926596628),(1224,37782510891628420458061844),(1225,1153052361994322086),(1226,1022420481855627428),(1227,1022418282630906004),(1228,140754267021487),(1229,31133566489222998084861974),(1230,8523224525002509566087),(1231,1612349146651090982),(1232,3800277004653141606407),(1233,9298023808193663434908),(1234,1031425481885761669),(1235,17181917295),(1236,1076461478293684399),(1237,153933305774097),(1238,33249260523574189116170278),(1239,1080943079768596521),(1240,77378373727311667563593878),(1241,14647012062339038109700),(1242,1612345298226176038),(1243,1080943078694789144),(1244,1071971074416623761),(1245,1612420065151172646),(1247,9298239956233342033961),(1248,3800421122591674408982),(1249,13577312605488041173069),(1250,8892375605650516467910),(1251,70126147164342885991891080),(1252,140753663000738),(1253,2097275),(1254,6789226073525979463830),(1255,1130533264211607716),(1256,140749166706850),(1257,1261030437598470149),(1258,1396163716931960851),(1259,130868544510761266101559304),(1260,1441214007528095785),(1261,10920936392636995239961),(1262,193520556802065),(1263,3023129),(1264,130857454854373),(1265,1396163717401862163),(1266,1396149973036507155),(1267,140754267545775),(1268,19949194611137382822494212),(1269,88514981232656),(1270,130857454854370),(1271,13208332681418425950249),(1272,1157556511042060466),(1273,8892262985418631422092),(1274,14020088513050138124341),(1275,11437373169107428777991),(1276,2072769),(1277,53199119357155448965939336),(1278,1585329197751697485),(1279,16779108527),(1280,115461875015701),(1281,153933305790481),(1282,208924121587772),(1283,12987016794579311231025),(1284,1711436584052072507),(1285,1711436584052023325),(1286,508966138031079472),(1287,1153027620096835741),(1288,815244452360388704),(1290,195720251220004),(1291,1085473625350774946),(1292,101167350997015),(1293,11437229051170506792998),(1294,940942028867029695485570416676),(1295,114859759342597481028878381),(1296,69823804902881143901438114),(1297,1657386790648406055),(1298,196819494387791),(1299,1878060425154437188),(1300,70124486754712069675851909),(1301,1333088032240345093),(1302,114861087508179586625601596),(1303,1477234009393643528),(1304,19949194611138482535448580),(1305,108312969494662),(1306,14020088513049064382509),(1307,153934245339143),(1308,121509860581509),(1309,9297974246605583335548),(1310,14508622630532926236950536),(1311,1771072098453726330888),(1312,139104395952316),(1313,138000991568022),(1314,2271899778577775274351287710793772),(1315,194066553970710),(1316,14905446628855839596585),(1317,119860593524822),(1318,1949923),(1319,2072817),(1320,1139543209560785053),(1321,2398355985746165415956),(1322,2398346971950914674708),(1323,132504104566946),(1324,1612350795918622799),(1325,360325355262885896),(1326,15385147562958698979373),(1327,1477236207812550661),(1328,1616814808764809224),(1329,170158797070203461017491916287379673071620),(1330,68915560935102388437680260),(1331,184668477859242006),(1332,180333263233032),(1333,124809334915141),(1334,1153054011329142881),(1335,16175128673),(1336,33551602663459632861003820),(1337,9445818437165483573405),(1338,1771072099553237975048),(1339,120960977502356),(1340,13577366650332836921392),(1341,1085473625552068770),(1342,122113314206249757130063927),(1343,1130504673687797908),(1344,14020088508101261893661),(1345,7121271974300132548756),(1346,124809335308436),(1347,8892375604550803300525),(1348,1080985420429500528),(1349,2398355985748178911254),(1350,1711436585126035547),(1351,66498484090639526938181777),(1352,140753663484088),(1353,8707908164913420738729),(1354,140753663467704),(1355,16175112376),(1356,129757876101316),(1357,111229698831694382343258181),(1358,824251100920053800),(1359,815243901531111464),(1360,1040457421293019271),(1361,12282404999),(1362,139104396026040),(1363,8486331036855090659496),(1364,16980123805),(1365,55617340012337022381359144),(1366,130857387728993),(1367,140752992379064),(1368,2048193),(1369,1035925232349929606),(1370,8449437547608159789189),(1371,1603340847884836900),(1372,4612194984565418983484),(1373,563012082338471996),(1374,14020966716625669070893),(1375,12617964804669589348377),(1376,1126026915805282482),(1377,4612194980714980483113),(1378,123616576058108073826770988),(1379,10330568524685056909337),(1380,252559716987521837668862312452),(1381,17181843631),(1382,1153016073479782550),(1383,17181843663),(1384,1067452079008948356),(1385,1860043277530087462),(1386,3800421130838347161625),(1387,869298094323679365),(1388,1607818055877165076),(1389,253),(1390,72845344589573134576918664),(1391,869298094323679380),(1392,1026913079789002789),(1393,980563370873363782899528638510),(1394,15570837673),(1395,1612420065151172678),(1396,233650919079944),(1397,140753462165735),(1398,71637304344289428509073540),(1399,16980517039),(1400,1040432131384615062),(1401,262474118076966323544475885574),(1402,950360688592978068),(1403,1044961022799282325),(1404,1441220604597878837),(1405,122113314174702019414515753),(1406,75868803088981791333515432),(1407,100617461989533),(1408,11363649242107862130708),(1409,16175128760),(1411,72241878051680065372356742),(1412,2029367050631957913622),(1413,1657386792662171727),(1414,125358017388679),(1415,1337631219118637104),(1416,2097263),(1417,16175136952),(1418,16174743721),(1419,14610298741270619193410),(1420,1044962122310926470),(1421,15570837685),(1422,1657386792662081584),(1423,1153027620096901277),(1424,11437373172956055117849),(1425,2535563670948496279326199803977774),(1426,11363757328498919055401),(1427,10920927384338698674184),(1428,309519165997544756919495245870),(1429,16779165889),(1430,1333091880732491801),(1431,1391638675888308249),(1432,1477237308465479748),(1433,262474118076930293647676858374),(1434,69217054412140212074381445),(1435,2150190453584401461496005454520324),(1436,11363433067675876753413),(1437,279808000370424893023302664236),(1438,130868618288730361684992008),(1439,15504023759),(1440,239478005787934450217542915456459301486161680180330500),(1441,767554863252613549362604507158),(1442,8560320675683117465733),(1443,10367565622014466637846),(1444,11363649245956354228265),(1445,28317776302989068642130713966038496449290116964356),(1446,17614096554156082120614521895129235460),(1447,1387177408666705956),(1448,127008962543780),(1449,2150098843603384418180325745795078),(1450,10920927390935567114248),(1451,1585447395251560456),(1452,101167352135719),(1453,1477224662806372377),(1454,1387137825576951828),(1455,208915598770267),(1456,15089828501747556081668),(1457,913654156853108270043394113564),(1458,1711436585125765173),(1459,517249969098023311461261407400700556984364),(1460,11806479219254303899693),(1461,14647106646730057334788),(1462,1612356293946564646),(1463,14647106643980540108804),(1464,8296352310013454361379438493581316),(1465,5756059726129482072092),(1466,540419908405385789073630399235132445892629),(1467,202326246514768),(1469,11363649248705133256724),(1470,1711436585125814331),(1471,8322023448),(1472,3210102794234831904775),(1473,227056332455986),(1474,49183504813245866964854251157456994308),(1475,1153027619828400273),(1476,132506655170758),(1477,262474119626695511910847709250),(1478,14610330271413866733609),(1479,1711436585126035507),(1480,2150098842696874520912291057254404),(1481,12349530275),(1482,479170744036687511012086748975743252226077),(1483,9335183037310225391812),(1484,981897982156111924),(1485,101167352037511),(1486,13577312604387119996969),(1487,14905446628856175190060),(1488,981897982156128310),(1489,1135026966690889852),(1490,106113677393948),(1491,1085493417432424617),(1493,981897982156013608),(1494,13577312605486631723077),(1495,14020088505352482988085),(1497,6198808639032118452264),(1499,1540278906819895303),(1500,6789217066326523355284),(1502,13134644792563807584292),(1503,101167352135703),(1504,6494042131851214160008),(1505,6420241645858012242062),(1506,127005875314838),(1508,93702598165064096694992915),(1509,1040432681274720425),(1510,101167352062087),(1511,100615448461408),(1512,1040455770079281286),(1513,1616848896913981462),(1514,5111761501465224958596606862622853),(1515,140752992010409),(1516,596757225156310956348273868950),(1517,13614192578987347722262),(1518,1261055728110739476),(1519,1873554075674099734),(1520,6936804533563708219540),(1521,127008761045161),(1522,623994323909329235073576566948),(1523,262472607989702051718334824452),(1524,11843318662559812943920),(1525,37783101282035265012547652),(1526,139103791653033),(1527,127254679916888010556358663),(1528,11843201538727361036295),(1529,141302680043584),(1530,13208377720165357772847),(1531,122113314206249757130022941),(1532,16778911919),(1533,360326454774497288),(1534,815249950523097250),(1535,1261055726097432583),(1536,2150158273491163044391430960373764),(1537,446468079719961639672241948649216935002116),(1538,1040455771018829975),(1539,194068164870192),(1540,3579082725450198777904),(1541,30527332525343722908598292),(1542,1035927981732978822),(1543,15089733919008555704326),(1544,1135007721545826428),(1546,1585329197751697425),(1547,4169256927621164466193),(1549,123616834497173789994262572),(1551,2150098845719631841347876782391300),(1552,1477234008789229576),(1553,9445872513895646904477),(1554,15089945617330784911409),(1555,132506788348004),(1556,1049438776252465206),(1557,1914091971422199856),(1558,77379665039929768600109072),(1559,49183728018801218013165088064927760390),(1560,633894820470032532275081920680),(1561,106115287662644),(1562,1391626030229389320),(1563,71335183677961894102442152),(1564,2213847999418284015624),(1565,1261055727171215367),(1566,124806919282838),(1567,124809201172684),(1568,3209972179398599802899),(1569,193528878473313),(1571,194065480204308),(1572,8117414157133615865989),(1573,113810192122001),(1574,279806487811076218048559325228),(1575,1265573624946491440),(1576,508945242477723665),(1577,139103053660188),(1578,1044962122512277637),(1579,1387141674538803220),(1580,6641535013599545688116),(1581,11807303351597028188180),(1583,4239536167538545756730432853090446),(1584,507587455961990950708201242668),(1585,36997716954740925359774937684648262051865944965124),(1586,125908712800453),(1587,896317493198766215),(1588,421967749017621098016838501415330152333316),(1589,1771072098453726347272),(1591,99136086609457246046986263),(1592,756683909819277361),(1593,7674566190327542120583),(1594,15385435793333240111145),(1595,11363649245956488470569),(1596,2213857015963387609108),(1597,3210003715043230982169),(1598,116010826260646),(1599,10330568524684251570193),(1601,137454121869490),(1602,140752857866409),(1603,30527332525343723177058326),(1604,2398315440155648008200),(1605,228700096479240),(1606,16174571622),(1607,13208332683068834242601),(1608,463918594066292761),(1610,15238163583019384356886),(1611,30527775260712291088408584),(1612,1540287703248429078),(1613,122113314174702019078856733),(1614,7139670653093377646224813548683268),(1615,193520556679197),(1616,1441187618577834025),(1617,479170743894688357843060594225076387520541),(1618,17181565103),(1619,1463706163987136516),(1621,53171412006152339592386521244270780445),(1623,1612349146651091027),(1624,12101528030948404568089),(1625,124825649622825273462874167),(1626,89168609670513698986409990),(1627,1031445275041439892),(1628,6530440169055987089428),(1630,279803768539670353421751623705),(1632,680087528895881224),(1633,8458787409691577069869785894125590),(1634,71115989949248703876587916558055432221),(1635,128452537753131901211975688),(1636,202326246514785),(1637,114855037223830736656498795),(1638,229255355867172),(1639,106115154460822),(1640,4169148829135479668753),(1641,10920927384338631565337),(1642,77378373745326616365908143),(1643,4612077861835095908377),(1644,153933305790469),(1645,1012731970867714610003559235590),(1646,1010196854899879905402200621122),(1649,1153049613215096999),(1651,37783470270965980770877486),(1652,61146779985817524438604509915531132972),(1653,124831036734132739109339158),(1654,77378373727306718888853661),(1655,3062953369014947012484956334268424),(1656,9445602263833815392421),(1657,10331005444226245926920),(1658,31133049881308641494245398),(1659,8412530541509596594201),(1661,15571148963),(1662,1585335795895246877),(1663,1139516820946182196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743026,get4 s2743026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f5c3c58c6f0f3d 0x1a842f587ad0042 0x212c5408699117a 0x110c38d88e30d2e) (w 0x1e7a010c7810f5e 0xb24619878b01ca 0x238c35085eb0042 0x1e0422187ad0b42)) (q (w 0x1c6c12b873b0f5e 0x324453687b28043 0xb24619855f0f16 0x1c6c3d787ad0b42) (w 0x1e920b1c0210f6e 0x1ecc3c58c910632 0x15845818b150a5e 0x1c6c01087b702c6))) (q (q (w 0x863d685a10eb2 0x24120b1c5ab1521 0x4ec12bc349049a 0x8c4293431991fa) (w 0xd3412583488d1f 0x224662384608497 0x23fa4dec0b50869 0x25c2509c06300b6)) (q (w 0x2d6a027cb89009e 0x5f60368c3b02fa 0x15dc1b484d70781 0x119435f865d146a) (w 0x1c8c2dd85ad0a7a 0x23041ca805b00c6 0x1a6445e86971096 0x118434a88410ed6)))) (q (q (q (w 0x15de09c81328783 0x13a235fc65b1231 0x16a418444e98b36 0x134451386cc8613) (w 0x34c62c459b8e86 0x24ee226893a8b53 0x6ca04fc085013d 0x15b42c94a2780d2)) (q (w 0x319427283d4946b 0x2d6e5098676960b 0x28b641e884b1459 0x2de6268851d0d9a) (w 0xaba1d8c0c50761 0x28a448f4b898a9e 0x5bc0cf82bb0966 0x1c9406187448577))) (q (q (w 0x84a5d4c7ad1453 0x1f41ea4213890e 0xaac2df407d86da 0x2c62155c2750526) (w 0xaaa2dfc469001e 0x18a416e85bf019e 0x9d423484130aae 0x80406782968557)) (q (w 0x68c0f0817508fe 0xaac00a827508d2 0xaae234800f1632 0x25c42dfc04d056d) (w 0x127e2838275093e 0x231624088c506b5 0x28cc23e852b1101 0x127c25281a5118a))))) (q (q (q (q (w 0x127e67d82ab08d2 0x6941ae81791189 0xaac23484a30942 0x6433e435d99f6) (w 0x19f646281790943 0x19f40d285bf0949 0x33ec155827508d2 0x1e12155c35d093e)) (q (w 0x20ec4ec40a7814e 0x127e15c82ae86bb 0xda400080270329 0x186c30b86010cba) (w 0xaae25682aa8b7f 0x4a33ec56f1441 0x1282181c50f0606 0x1282068c0cb01a2))) (q (q (w 0x319423e47859542 0x2a62462c4f11077 0x2f146328b5115a2 0x12843c2804d0556) (w 0x20ec5768b508f0b 0x2886256846918ca 0xf3e1e983cf1531 0x22221e9c2390c19)) (q (w 0xcfc2bf820b0776 0xeee55e8a090686 0x18364e98c3b11fd 0x274e2a5856f0991) (w 0xa9a4f0c4ad13c1 0x26cc47f80c903b2 0x64c15241d98bb6 0x42409941938546)))) (q (q (q (w 0x2af664680a68bb7 0x3152568c5a3159d 0x3542d44aed895e 0x2c6606b8b448b53) (w 0x1de24e2c4ab1389 0x104449d47798b42 0x2cd60698b349277 0x2b3233ec54b0cf9)) (q (w 0x4e41e24acd814e 0x2d1605f8c40878b 0xba1f1c3e318bd 0x3844d0402f81aa) (w 0x1c8e03687229343 0xeea571c64315c5 0x80c16d43bb8c86 0x12fc66542038286))) (q (q (w 0x2ed617c89549763 0x15225ddc00d0941 0x268a2a4cb831716 0x16ac2ad49a383ae) (w 0x1594216857a9717 0x20c27683d4978f 0x6de50d81b687ab 0xa8a42ec2ff10b9)) (q (w 0x2712167c2d1059e 0x11a44a580130712 0x2afc1ed88c685a3 0x33c414843db9082) (w 0x14442a7867d115e 0xa462ca8593092e 0x120224bca130c31 0x5cc1b8867d950a)))))) (q (q (q (q (q (w 0x286e52388e2938b 0xede1cd83b70731 0xa925ebc0690e21 0x3bc4ce47358e6a) (w 0x304e65383b6933b 0x12be25784690b9d 0x27522e7c1871359 0x25c40d349ad82fe)) (q (w 0x21b6404886c834f 0x16ca4eac59f14d9 0x16453a4a6d82b2 0x22b202cc18901c6) (w 0xa4c14a82e502a6 0xc407f48ad89a2 0xfcc41b403181f2 0xfce22c84570746))) (q (q (w 0x149a41bcc370a69 0x6c422183fd16c6 0x1ebc11d878109a2 0x306450687ae9833) (w 0x283611d878109a2 0x283650680210f4d 0x109639d84430849 0x10945ce811116c5)) (q (w 0x16d2212c3fd0362 0x221e26883f7110e 0xd72517c377145d 0xff4212892f0aea) (w 0x1ec44f084fb0f5e 0x2c0c3db8a0d0476 0x1b401087a70f02 0x1e940728c910f66)))) (q (q (q (w 0x109601081b10596 0x2a2a497ca0d0f61 0xfca5b1c2eb04e2 0x62c60cc69d19b6) (w 0x8ac1a0887f0cae 0x306432b418b81ca 0x33640ec487f81ca 0x1a8431e85eb13c6)) (q (w 0x186430f82fb07e6 0x3945b18b69067e 0x843d387a50316 0x7663da87a90f02) (w 0x193c3298bef10fd 0x1e043d487b503b2 0x2fc20ecc7a501ca 0x32407c49e381ca))) (q (q (w 0x6000800301ca 0xa9c151804511cd 0x42f088451082 0x8ac17d81d50bba) (w 0x278c5b48341067e 0xa8a000c0e516c6 0x326422884111ce 0x54c46f8a6916a1)) (q (w 0x23440dd8b2d02fe 0x2a9a0eac06d117a 0x10040d945dd9352 0x37c3068b1691cf) (w 0x30ec07f879f1462 0x1b43d787a90f6a 0x15fc19c89328c1b 0xff447186971096))))) (q (q (q (q (w 0x190417c80768673 0x212c0ef857f0ba2 0x1a5c34d86590656 0x2ca41fe88e30d42) (w 0x33645018331065e 0x27a203bc0fd00b6 0x1dc21f84430b32 0x3e407e8cd900b6)) (q (w 0x1ea43da89670c6e 0x1e04072845708b2 0x1de01087a70f5e 0x77c471843f0c81) (w 0x1382195c6530d32 0x110c60444e185f6 0x2f4c4f745d185f6 0x26a64e085450a8e))) (q (q (w 0x20da027cb3f009d 0x27442c784e70a96 0x2f122c7c50b1596 0x27be3d28837980a) (w 0x16c221876313d1 0x336407e83390722 0x1a144b3807701f2 0xcbc198832b1652)) (q (w 0x10940ec845908ae 0x1ea43da829b01ca 0x843d387af0f02 0x257c0ea86ce80ef) (w 0x8ec1fe8aad09f6 0x27bc3c5892f0673 0x1ebc05987b700ee 0x121c38d80210f4e)))) (q (q (q (w 0xb0c5e543918f5a 0x1e2c3d680770f4a 0x154c243871b141a 0x1de1c884690f62) (w 0x1dc3db8a6f0f5d 0xfbc1bc88be80ef 0x109647182128723 0x199c4a688a10d36)) (q (w 0x258c20786f8917f 0xe6452f805b1426 0x1ed433b88bf1962 0x1ebc1c884650f52) (w 0xfd426d89428df3 0xe8c2ff86f8917f 0x1ea43da8391117e 0x1ebc3c0845708ca))) (q (q (w 0x17fe39186948723 0x210435b86950849 0xff421744258d0e 0x10943b58a131182) (w 0x11641d1867716c2 0x115c1c8836506ce 0x1ebc3c087a90f6a 0x284c22f81b28723)) (q (w 0xeca37ccb61084b 0x3e4109819103be 0x18f42f586b70c1a 0x1dac34586870cb2) (w 0x1e9c5b086f90006 0x19dc32084430042 0x1ed421f83a30c0e 0x1ebc1c884390f52))))))) (q (q (q (q (q (q (w 0x228410941918f02 0x24a433384d10767 0x6440318a5f06ce 0x10fc21c84650f52) (w 0x11643d787810722 0x1ebc38d87ad0ed2 0x64603b87b30f62 0x17142d489c50da5)) (q (w 0x2f3421b84430e76 0x1ea43c583c10972 0xff401087a70f02 0x28c21c8c7a50f5e) (w 0x6cc2e88059004a 0xff4036823b12a2 0x1e9c3d7839100b3 0xe463d487810042))) (q (q (w 0x3e411185d113d1 0x1a144b381cb0ed6 0x5fc195805300c6 0xe1449081d90366) (w 0x1ed41c8829b01ca 0x12e422b845907fa 0x1e9c3d780590f16 0xe463d487810042)) (q (w 0x1ad427d8caf157d 0x76419585950d0a 0xe442ae82c30f4a 0x116422b80590f16) (w 0x1ebc3c087a90f6a 0x33aa02cc0210f4e 0x2e642f0894b0a96 0x163c51a879f18ca)))) (q (q (q (w 0x12d43ac875b0f16 0x76602c87b70b3e 0x28d46328ba71391 0xb2c2cf8759159e) (w 0x1edc54b802103b2 0x1dea010c71b00b2 0xadc27d817f14c2 0x154c23181530b22)) (q (w 0x252c03684850a96 0x31945cc878b09ca 0x1e945678a350eb6 0x167c01080db01ca) (w 0x1c6c02c87b7096a 0x64403b87b30ed2 0x1fc44b40218f5a 0x149c0f6896a80b3))) (q (q (w 0x1de11a84d50686 0x17220c8c54d0b2d 0x11820ecc1e111ca 0x7b622182fb0776) (w 0x16621c8c3310b71 0x2dbc2d9840f1196 0x6be02381ae89ab 0x284c07982cf0c31)) (q (w 0x15c4171458f93ca 0x18f430981b685c7 0x22bc01041b78302 0xefe1df89108ae3) (w 0x24140108ba906ad 0x16a6172876d115e 0x23ea2e4c0cf1475 0x75c3c4833710d2))))) (q (q (q (q (w 0x172215cc2750572 0x1e2415c876105be 0x12ac54342b98f9e 0x26cc3cf44ab88d2) (w 0xcdc4348aae8c1b 0x1b4e19b88688d0f 0x1b4429084fb1325 0x179c237817f06ea)) (q (w 0x31ac53a8a5b0366 0x20d438889bf18fe 0x20a403680e50f12 0x20cc1fe87331922) (w 0x1a1c41186d31522 0xb143d18c911052 0x203415c88190e66 0x265457b82988573))) (q (q (w 0x24ec16e81e088df 0x1dd404580890f0e 0x4e4099808100fe 0x2443c341218242) (w 0xfaa048c44d0246 0x12c2898221012e 0x262433a8013009a 0x48409c80890122)) (q (w 0x4d4085808100f2 0x20409c80910252 0x171a048c0890242 0x2445e14097889a) (w 0x1e1c045807f0eea 0x20409c8121012e 0x21408f85768123 0x1e404880cd0cea)))) (q (q (q (w 0x22241158a448123 0x22c49e8786812f 0x49c22881390266 0x41c0488139015e) (w 0x24409c85ae8123 0x47e0a380208123 0x2ac2090c2731721 0x16842ca42738a9e)) (q (w 0x177424c856085bb 0x9cc2d082af05ba 0x95e12b88fc84e7 0xfae06980cd0941) (w 0x14e2289c1870e69 0x18c448681bd164a 0x1c4a290c5eb0c26 0x9ac28945398276))) (q (q (w 0x21bc3fd82988a27 0x2f0218ac3150b3a 0x30c22bbc1ab1566 0x285c01044f989f2) (w 0x16be20f8b508b3b 0x11f22e3c5a1155d 0x1f0c02b852b083e 0x4aa295caaf08d2)) (q (w 0x110c16c873d0272 0x22c437f89f10c52 0x1f0c60b80570992 0x50c1e884190e3a) (w 0x1f3420f8a99119a 0x2ec3e782f50a56 0x2abc3ae84690966 0x5b40a985c70f76)))))) (q (q (q (q (q (w 0x2b6c2d781710042 0x82c32383348287 0x2be41a18b7d1426 0x17a432886f101fe) (w 0xa2c31788950c62 0xb243dd82f5168a 0xa34019817b0042 0x2d4426781fd02a6)) (q (w 0x2ec20f87c11532 0x2d42019c71d000a 0x12b4234828d97ca 0x2e82295c17b0993) (w 0xce43e645af918a 0x168464246478f76 0x1b4e5f483428d0f 0x1a4c2098cb70219))) (q (q (w 0x88c11f86ff0342 0x10dc221873d0da6 0x27c2086caed1172 0x20ec20d8417137a) (w 0xbd408684cf08fa 0x13ec56d87cf0042 0x2cfc0a186870f76 0x12b423480570b1a)) (q (w 0x157458187cd07fa 0x804264410d8f86 0x4340b88be108fe 0x15740a18b0317c6) (w 0x43656d84ad08d2 0x80a0a1c0c51699 0x8fc39e86ff0272 0x22e436984370886)))) (q (q (q (w 0x8417a87cd07fa 0x2cc26787cf0f76 0xf9451a80128403 0xdac0e088df17a2) (w 0xcc100847d08fe 0x1a1c0868aaf113a 0x15c27d8adb0f9e 0xce25684690f86)) (q (w 0x1d74472856d0b5d 0x16bc0fd8c82821b 0x3c004852b03b6 0xcc56d810d034e) (w 0x15c2888b3f009e 0x43625684690f86 0x1f0c38e80b30c8d 0x2c6c019878d08d2))) (q (q (w 0x1fba019c10d095a 0x15c27d83fd1536 0x2a82086c4ad08d2 0x17f20e0c1a518ce) (w 0x1cba100c287017e 0x288400b44179442 0x11a42e1856d167e 0x157451a44c98556)) (q (w 0x1343c285af856a 0x12840d28aa10712 0x13c23488370992 0x191e2ae85928713) (w 0x21da343c3390f45 0xbd447683430a82 0xbd436946878d0e 0x31c434387330dbe))))) (q (q (q (q (w 0x54c267805709f6 0xaac0108b5102e6 0x11a4256836f1532 0x1b9a343c389009e) (w 0xbd431f89af036a 0x1a1c41987a10e1e 0x845a8817302a6 0x12941b7817f0556)) (q (w 0x12b400483a512e2 0x6d61c4804f08d2 0x27409786470561 0x9942aa81b50146) (w 0x12940d181d911ca 0x13c40b9802b12e2 0xdbc1e48a9916a2 0x12b423483a5079e))) (q (q (w 0x2402780a7066e 0xf84204409d8712 0x11a404e811c825f 0x2761c4804f095a) (w 0x2720d1c469106d 0x147204ec03315b6 0x259426781b911a6 0x12941b8817f1532)) (q (w 0x170c0e089710cf2 0x12b4234858d0aba 0x2cfc27d82ab0042 0x68c3c7806d0b26) (w 0x11a402b87e107fa 0x23143ef41b5895a 0x6d40e0c8e50ada 0x11a40538b3f128a)))) (q (q (q (w 0x1b4408641b5895a 0x6d438f41d9929a 0x276027809d0066 0x2740dac2c10b8d) (w 0x15044fa409d8066 0x47426484a084cb 0x476256846906d6 0x133c0ea86cf0a3d)) (q (w 0x13ec550811d1532 0x1f5c40b87970476 0x244b841b5836a 0x2a645a881fd02f6) (w 0x31920eacb3f0556 0x75408e804d0b5e 0x2cfc39381b5043a 0x274256846913da))) (q (q (w 0x68c0278adb0066 0x154c41b40338066 0x1360cf82c3055e 0x2760f981f90389) (w 0x2ee40eb89d313fd 0x1cf40cfc0d5023b 0xb1c01987c509c2 0x12cc44e85a10f76)) (q (w 0x29c3e187cf0f9a 0x66c25341a3809a 0x31244c48018836b 0x87617a877683ab) (w 0x1f1410e822d0f75 0xcd2155c0210066 0xcd62e08a530456 0x31405f8b6b0df1)))))))) (q (q (q (q (q (q (q (w 0x178c4258b7c8713 0x192c1c480f9066a 0xbd422c86770746 0x1c743e0822d0f76) (w 0x841558439087e 0x13443e480050346 0x1f0c3e780330f8a 0x1fba0d1c04d0f9a)) (q (w 0xd9c06281610cd2 0x2df42f2416180c6 0x19644258af90686 0x19141f986a10d2e) (w 0x38c0b085b116c2 0x1f2400287c101be 0x1eec01082f509a2 0xaac163819e8557))) (q (q (w 0x29c270873d0e3a 0x1f3401987c50966 0x1eec0d187cf0f86 0x2b6c2598ae5009a) (w 0xaae5ff86e88347 0x30bc022891d0f85 0x18c4479888d169e 0x11cc35786ad0c26)) (q (w 0x13443e4802102b6 0x5f219ac78d00da 0x2e742f386cf117a 0x4141fe84e1198e) (w 0x5f6140806d09a2 0xf8616287bb0f86 0x1e343e28005066a 0x1f1400283e0866b)))) (q (q (q (w 0x19a1f0c78d0066 0x2472033c23d0f26 0x19a44468c2f008a 0x129e0ad806d0c16) (w 0xd7a097c3cb025d 0x2d405b80810606 0x4a409680570842 0x2ec2af83631892)) (q (w 0x1fac24d86e1086e 0xb9417684a7107a 0x1bcc39e86ff0bbe 0x56c3e188ab0f56) (w 0x118c1f080210596 0x121c19a85450a7a 0x68c3c687c9014e 0xcc3e287cd09a2))) (q (q (w 0x2dc56d87ce816f 0x5f401040b78e3a 0x1f1400287bb1586 0x177c1a441298f1a) (w 0x1bcc3d582e505fe 0xcd6268878d02b6 0xc0417782271111 0x115c499836506ee)) (q (w 0x110c3f989351172 0xbbe268806d07fa 0x24cc180c36311a9 0xd3c37f823d0cd6) (w 0x8406a83130a2a 0x13441fe85a1066a 0x1f143c682ef0e7a 0x2ac219ac0050f92))))) (q (q (q (q (w 0x1f3c09483350a9a 0x1f0c38e87c115b6 0xcc3e681a3014e 0xb0438f40b7816e) (w 0xcd617c861e8253 0xa1a1a7c153123d 0xaf44ce426584ca 0x8ac15543cb84ea)) (q (w 0xf8611d8a548557 0x2c6c15784990b29 0x126613a82bd0b42 0x212c32b86a103d9) (w 0x1e7c2f185e90bd6 0x1f8422b87f908b2 0xa4a264c8171066 0x13243a780d10616))) (q (q (w 0x29c24c89471546 0x41415e8275177e 0x1e8440b80a70a66 0x2d644ae40d18e62) (w 0x3440108821177e 0xcc0d187a1016e 0xebc5f344c98e62 0x1b45a28c3b16ae)) (q (w 0x25342f4869d0e62 0xbd4142862d0c5e 0x1e8441587f90fc2 0x20840ad8ab11066) (w 0x153c1348adb0f42 0x34401088170992 0x202c01981a3016e 0x14562878aea8993)))) (q (q (q (w 0x334c59685450ec9 0x2d3c5a48439145e 0x20f429888bd11a2 0x56c3288653112a) (w 0x2d3c324451f80da 0x3002298c82b0c56 0x17a4517879f075e 0x18bc21c843f129a)) (q (w 0x19245a78a090c5a 0x2be411285310dd6 0x1b445b851f0686 0x202c56d883305ea) (w 0x132416087310fc2 0x1e84068802102b6 0x208440b87f91056 0x34605b81a30066))) (q (q (w 0x132665e842706b9 0x2b0c17a880300da 0x32f42138c6a8a63 0x208c406815b00da) (w 0x2b6c298c5310476 0x27ac09645af8042 0x104428a87df0102 0x2ec21b83630842)) (q (w 0x1fac5de855f0aba 0x129c380883d0936 0xb9417680670e7e 0x1f8c37984d105de) (w 0x25bc0ad83fd15b6 0x16bc3ec87dd0fa2 0x8416080d1090e 0x19e01980b7057a)))))) (q (q (q (q (q (w 0x2b0c253cadb0e65 0xcc03387290252 0x2dc15e802101a2 0x14565178c0280cf) (w 0x2be45a783fb1899 0x1964318884b0686 0x2d1428a86710cd2 0x13440b082f507fa)) (q (w 0x31322d8c21d0872 0x212c1a18af916ca 0xbd433886690cb2 0x16f407a45c789a2) (w 0x145406f826f017e 0xff42d8815f0b8e 0x10e4268816105ea 0x306c1f940f5843a))) (q (q (w 0x1b443508b650a4e 0x178c2f385eb1096 0x284c22c867682bf 0xaac1a1426f817e) (w 0xfcc35086590c62 0x58417a80f916c2 0x22545bd42ab89a2 0x9bc15585e302be)) (q (w 0x87455d843901ea 0x1e8c07ac2f509a2 0x1e3c3ca83fd15b6 0x1e743c887990e32) (w 0x3440d1803300ce 0x2dc15e80210582 0x57e270873880cf 0xac415a8ce30ac1)))) (q (q (q (w 0x41401042ab8b42 0x1b411d8c6a8b63 0x140c4a388ae8b7b 0x11457945c784ea) (w 0x6cc4ae8c6b0412 0x8260ad83fd00da 0x25343508b570b7d 0x179c2f58457109e)) (q (w 0x1b43cf8a5b08b2 0xff440e87ed090e 0x16fe019880301a2 0x1f642df80db0555) (w 0xa042d78067016e 0x14522dfc03301a2 0x212c4798a1502a2 0x6543058611107a))) (q (q (w 0x37c07185bb0c0a 0xaac3ea45df80da 0x2dc24380db0bbe 0xcc2b9884300ce) (w 0x56c268816107fa 0xbf410445df81a2 0x2852104c6f305da 0x177c1048b77107e)) (q (w 0x3441fe815b090e 0x1b422b85148413 0xff405f80c5105e 0x1c44434824a8a2b) (w 0x145433885eb121a 0x1f8c06187510276 0x1cdc1348b588497 0x179c44a884f0512))))) (q (q (q (q (w 0x20bc12580fb0bc6 0xff40ad8adb1086 0x114617424b80da 0xa2439b891d04da) (w 0x179c44a884f129a 0x1b40ad80fb0bc6 0x2ec27a8ba88a2b 0x1f9440685a70a2a)) (q (w 0x121c12588070faa 0x82403380b7014e 0x34414085af0b7e 0xaac3f1424b8066) (w 0x2dc12580db15b6 0x16bc2df820900ce 0x82601980d10502 0x2b6c38f8ac30e65))) (q (q (w 0x824394820901a2 0x16841a4424b8066 0xb9417f87130276 0xaae56d87330de6) (w 0x312409681f504cd 0x34c0538905068a 0x1184221853884cf 0x19c10482aa89eb)) (q (w 0x824394824b01a2 0xff407a42098066 0x3d4139878e81eb 0x1e443ce80b70e32) (w 0x19c56d87a30f2a 0xcc104879901a2 0xc340af40f58346 0x9d429989470f46)))) (q (q (q (w 0x2aac532415f8f32 0x29c0af878f0b8e 0xf2c00c415f84ea 0x82613a8a65019e) (w 0x33c00c81a51735 0x8ec1fe85d08497 0x131a139c7d90e92 0x1d040be42ab8886)) (q (w 0x1c4a0bec4d10556 0x5f60be82ab89c2 0x1f443ee82ef0e7d 0x5f6139817d0e3e) (w 0x126413a8947061a 0x33ca139c15f014e 0x1f8c0368cc70bce 0x57c13988230e66))) (q (q (w 0x9ce05385330932 0x57c13981050e49 0xcc03380f50042 0x19e06880b70346) (w 0x134441e884b1439 0xbec186874681eb 0x9d4596860b01ea 0x251c06b834f0476)) (q (w 0x1e5c13a880f0412 0x92a0afc0a70e4e 0x9d44a387610b8e 0x57e0af87d7014e) (w 0x57c104cadb1031 0x182c61d8c2e82bf 0x92e036815b0bc6 0x2e946678267179d))))))) (q (q (q (q (q (q (w 0x1f5c2108555128e 0x1bcc17f87471586 0x1e5c0ad8bbd06c6 0x1fac24d84370176) (w 0xbb4400824b107a 0x56c40984870de6 0x57c01087970e4e 0x34426881a3016e)) (q (w 0x8240198067101e 0x2b0c104415f80ce 0xaf416087d70042 0x19c407879702be) (w 0xcc0d180b701a2 0x206417a86e680cf 0x6f4427865515b6 0x203c0ad823900d6))) (q (q (w 0x118c1d88772816f 0x2bcc252860104da 0x243c02e8375032a 0x6e40bf8cd3090e) (w 0x2e12068c15b00da 0x57e07d893901be 0x25c451c8a850949 0xe4362807913e6)) (q (w 0x57c05d80bf170a 0x1714068836306ce 0x2d54111817f0272 0x182c3348b2d0372) (w 0x1fa43e184870bc6 0x1b4400815b1026 0x96c04580f081a3 0x1e403e82db102a)))) (q (q (q (w 0x7d405040f18272 0x2143408c7317b2 0x3c43628bcf034a 0x104c20884cf0272) (w 0x2ec542842113ea 0xa2c21b83630a82 0x212c2c086e31692 0xa043b880d1112a)) (q (w 0x2dc384833702b6 0x206417a84b10e4e 0x19c3e1880f15b6 0x2ec53b40f18066) (w 0xa2c21b8363102a 0x16043718405080e 0x1d1c06880f1112a 0x206403682f51912))) (q (q (w 0x2dc3848adb0e4e 0x203c0ad80670962 0xb040b140338066 0x1f0c03380330fae) (w 0xcc02687968067 0x2f3c57840338f86 0x2f3c3e1404d8576 0x1c9c06d8a66816f)) (q (w 0x1343cb82af02fe 0x247c0a98275057a 0xcc01080b701ae 0xcc01085b70f86) (w 0x14144c540338f86 0x29bc033404d8166 0x192457c40338066 0x213c32b8b4f19a6))))) (q (q (q (q (w 0x178c2f385e9112a 0x2d3a033c06d116e 0x2ec49f40b3912a 0x3462588b8a816f) (w 0x1482078c2c51505 0x2f9a0afc26b036e 0x19c402e839d07ea 0x219c05f80c502be)) (q (w 0x1b414d800502b6 0x212c493405d81ca 0x3c20b1c4d1107a 0x65601080f181aa) (w 0x25ec1b28b8117cd 0x9ac14d800500ba 0x219c06280bf0176 0x1b40ad815f0d5e))) (q (q (w 0x18c442e405d81ca 0xbec036835c82bf 0x25342cc8c028347 0x17842f38365108a) (w 0x116422b80fd14b6 0x696072829b000a 0x3545dc899717c5 0xdac381846e83eb)) (q (w 0x92e234847f16a2 0x2a141ba836317d5 0x2ee45f181b508c6 0x10dc221873f01aa) (w 0x2c6c3f0889b0fc6 0x122133cb030966 0x66c0da8bf90492 0x3540b48bb913a6)))) (q (q (q (w 0x12cc2438abd03ea 0x66e3fa85968093 0x9ce366851d09f6 0x4242ab82d90255) (w 0x7f410181e10832 0x2d4434483cf08a2 0x70463287df1076 0x11a40278b3f17c6)) (q (w 0x24f42598487157a 0x12616380488257 0x181407c88470325 0xa6c002864104de) (w 0x16c072845904d6 0xd940b182728577 0x5840d282bb087e 0x12cc0d8848709a2))) (q (q (w 0x9ce019845707fa 0x83c51b87631591 0x2c8415284af19b2 0x1a5431e85eb1082) (w 0xa6c00284870d42 0xb6613580e50362 0x110c39f89eb0255 0x9cc3ec82d908c2)) (q (w 0x1f740198adb0fc6 0x4ae53787e107fa 0x19dc0c984d7171d 0x2f402d8a13196a) (w 0x17ac42580f901fa 0x118435086970c7a 0x1cfc22b84590886 0x845f680490fc6)))))) (q (q (q (q (q (w 0x29bc3f083fd0256 0x6c414d8005090e 0x1f7401980e50966 0x2f8c0e0412b8e02) (w 0x1f642348b3f0b26 0x214401087e304e6 0x12cc2438abd113a 0x70653787e10fba)) (q (w 0x5fc01c846917a1 0x9cc15281930fb2 0x3940d8848704d6 0x1f62139c7dd0066) (w 0x8413381f502e2 0x110c303873f04e6 0x704434855d07e6 0x1a842308a6f0fc2))) (q (q (w 0xffc2f085eb108a 0xa6c002812b1406 0x4ae3ee803301ca 0x2c841528333050d) (w 0x9ac072863b0c5e 0x187c1f98b408383 0xa14502834303ca 0x212c2f4869d0c9e)) (q (w 0x18d431d8845112a 0x99e17a80c5017e 0x27d40a2c1450af5 0x210450280b10c3e) (w 0x17840f284591096 0x3f447789150bc6 0xa94564803b008a 0x2294198832f04ce)))) (q (q (q (w 0x39414d800505ea 0x9ce06280bf04d6 0x210402f892b157d 0x115c320883d108a) (w 0x178c2f081e508b2 0x3f4477891514fa 0x2b2401d804513c6 0x9ac072829b000a)) (q (w 0x9cc41780c5017e 0x229419783310362 0x29f402d85ba8077 0x21142f4864f01fa) (w 0x1401d82a50c76 0x2fc13580e50536 0x6c4139882f018a 0x20cc0198adb090e))) (q (q (w 0x4ac13984b313aa 0x2b6c24380330362 0xa9401f80928077 0x179c2dd88450ba6) (w 0x255c5018b9f0bc2 0xff414d800500d2 0x4e401c81d4807f 0xa6c0028b9f0b76)) (q (w 0x2214590405f905e 0x17c01f871083cb 0x143c0cd403f905e 0x20cc228803e80bf) (w 0x24f402f89d51746 0xcc13580e503ca 0x4e4547403f95b6 0x2e8c11f84510e22))))) (q (q (q (q (w 0x24f44ea805f1066 0x79604589fa8337 0xb94178819b007d 0x2fc05d84b30076) (w 0x4ac1398751018a 0x30c24380330362 0x24f45d1403b95b6 0x217c3208751076a)) (q (w 0x11455f845908ae 0x175c02f86010326 0x14243882f173e 0x2b6c25981b10536) (w 0xa9442085e3112a 0x2c84197833104d6 0x39407c85e1108a 0xbd41ab403f8066))) (q (q (w 0x195c62d803f0337 0x3e42f185e9112a 0x4ac01980e50076 0xfcc1ff82428077) (w 0x16e430f82370c42 0x17ac350829b000a 0x195c19f832f0662 0x5c4125403f8bd2)) (q (w 0x20ac358881d046f 0x6c4019803f098a 0x178c42582c70966 0x39407c85c1007f) (w 0xcc40c5424b8066 0xa6c00283f30c3e 0xa4c2a98be284e7 0xb6616380d51772)))) (q (q (q (w 0xb643a7874d04e5 0x92c17282fb05d6 0x12cc5f682c71606 0x39407c85eb0d42) (w 0x1243a7424b8066 0x8d40f4870f082a 0x92c17c89550b82 0x178c2f485f30cae)) (q (w 0x2c0c01980e501f2 0x195c50f41e9858e 0xbe42f185e91096 0x15fc4268c9e8497) (w 0x3f4509867709be 0x73c22180bd0496 0x25a450142f185f2 0x1243874333976a))) (q (q (w 0x1164178874f0666 0x115c581829b000a 0x84163803301ca 0x10fc2cc85b285e3) (w 0x212c34e857f07e6 0x195c4f1801f108a 0xd0c48a864f0ca2 0xbe4178823509b2)) (q (w 0xa6c0028487039e 0x7e01980e50362 0x21fc34e832f04e5 0xa6c002865713c6) (w 0xbc61978b62839f 0x140c5858f067d 0x17ac07e81cf0536 0xbc413986a10c7a))))))))) (q (q (q (q (q (q (q (q (w 0x318c5cf418b81ca 0x336401e818b0662 0x18f42f5884101fa 0x1413986a10d2a) (w 0xf607282f10536 0x2af405e811d0e99 0x2ec16384b3090e 0xb9401f8914839f)) (q (w 0x27a416c806319b2 0x39414d80050e9a 0x2fb41638b030066 0xcce010801f0966) (w 0xccc22182fb1571 0x6c400f803d097e 0x6ca199c4870066 0xccc02d834f86fe))) (q (q (w 0xf407281cf07fa 0xcc0d88021003e 0x2af408e41cf890e 0x47616384b3090e) (w 0x2f8c4d185530525 0xcce16384b317da 0x141a1803f1681 0x39417881b10536)) (q (w 0x327201fc82b0066 0xfc32b89e30d3a 0x1417d80c1017a 0xfe41580330536) (w 0x73c01f811d0e9d 0x2c0c0f480bb003e 0x842598bed058e 0x121c55e819e803f)))) (q (q (q (w 0x29f201fc4b3058e 0x1c545f0811d85ca 0x3f405d805b0666 0x1432c85eb01f2) (w 0x67e16380330536 0x21144b38cd909a9 0xe8c327865313c6 0x327c21d8b171956)) (q (w 0x67c34586a111c6 0x20cc22c803f0ea2 0xb1c581801f105e 0x4ac01d802117da) (w 0x12cc0d8829b000a 0x7e116803301ca 0x1ca201dca6f0e61 0x148c35884cf1076))) (q (q (w 0x164c27d854b0ac6 0xff417a805f0dfa 0x4042b38614807f 0x134426b80968203) (w 0x25e11a857f1412 0x2a2c470802316dd 0x9ac14d80050b9a 0x2c5c3208b9f05ea)) (q (w 0x1411a8097087e 0x115c22c82f50536 0x1b5c49e803e812f 0x227401086f1012e) (w 0x1cb4116871f0966 0xfe019801f0076 0x25c01f85d10e25 0x1c7c39680330de2))))) (q (q (q (q (w 0x12cc44e8021045a 0xfe00f803b07fa 0x17c51a83b50e5d 0xfc32c8a7d0c82) (w 0x8417a845908ae 0xcc14d8005113a 0x1c7c396803b0966 0x22e201fc01f045a)) (q (w 0x4ae17a843f09ae 0x115c095864114f9 0x196414d800508b2 0x1c7c01d872d05ea) (w 0xff4019801f045a 0x1c4a095c01f0076 0x10d4226819f8c9a 0x5c42088ac1016a))) (q (q (w 0x2cfc23f883b0b1a 0x1344394846913c2 0x12cc019829b099e 0x2d601f801f0076) (w 0x13ec2878b7911e9 0x11c439441cf86c6 0x73e1b181cf155a 0x1b5c05a80970a45)) (q (w 0xff4019812b0d42 0x1c4c18582d8812f 0x29c344872909c2 0x88c0d041e98a2e) (w 0x33429386f50d46 0x1ca4542874301a6 0x73c27d8aad13da 0x10dc29e80970aba)))) (q (q (q (w 0x67c2bf8579127a 0x1abc36b86f1016a 0x12cc17a812b0d42 0x8b438f803f0e5a) (w 0x10dc535403f87fa 0xb941ba857f17d6 0xc3406a82d9036a 0x118c26884e10e26)) (q (w 0x2ab44f687290aa6 0xb1c2598517014e 0x1ca42678a92812f 0xb9422184e10afe) (w 0x107c5dc8be10e26 0x12cc04b851103d2 0x1d0c37a4097858e 0x7d40b880490e52))) (q (q (w 0x1bbc368869d033e 0x8416380970dda 0x8b438f83fd007e 0x145c01d403f8e4a) (w 0x2b6c01f87328077 0xee393803b0e62 0xa9a01fc66d16cd 0xa6c00282a30242)) (q (w 0x25e28785948093 0xa1c115804116a5 0x2da418f82a3050a 0x196431e8631067a) (w 0xbd4135829b000a 0x1417e8a628083 0x48614280b58536 0x4ae18183a91441)))))) (q (q (q (q (q (w 0x14ac0cfc1db03f6 0x1c7c2b98b3f1636 0x2ab45838009001e 0x12b4234803b0e4e) (w 0x73e28b80330536 0x1ccc0e7804f0e61 0x275439341cf95b6 0x54421f876683d3)) (q (w 0x6dc42587eb0c3a 0x13ec28e86d70d9a 0xbb417e85a10dfa 0x1cc41fe84d10de6) (w 0x1cb414d800503d2 0x2b6c39987270e3e 0x840ad803304d6 0xec38c81cf0e52))) (q (q (w 0x13d41118930836f 0x1bcc1728349068e 0x156439883fd09a2 0x840db84b10abe) (w 0x1ccc38c87270e3e 0x73c394803b15b6 0x7a63bf8ab0836f 0x26da153c2c50e2e)) (q (w 0x1a6c3688527027a 0x1cc426883fd09ea 0xc0c2d082a68607 0x2b6c39981b701a2) (w 0xec38c81cf0e52 0x6de39287270e3e 0x1744389893d082d 0x143c0d383fd0012)))) (q (q (q (w 0x8ec019829b0502 0x11a401d8719036e 0x73e3938aad095a 0x11fc278893d0e5d) (w 0x143c288897302ea 0x1c5c1fe85d10e26 0xec38c81b70476 0x1c9c55684ad08d2)) (q (w 0x2b120e7c1cf0042 0x1f9c1a083f305f2 0x2df411d829b000a 0x1b5432c884b0d3a) (w 0xff45ce86d70d9a 0x1c9c0e7872909a2 0xcc0db87190e5a 0x1c9a01dc7250076))) (q (q (w 0xee01d873114de 0x6de2888bfd13e1 0x17320e7c8b516a1 0x27d2153c26b02b6) (w 0xd8c0b14303872e 0xee01d84a6867b 0x1efa1a0c0890265 0x41c1a089730616)) (q (w 0x1fc4b940cb8196 0x1e8a092c341024a 0x20ac52443979766 0x1e821cec34313b2) (w 0xe761ce879d14fa 0x1f543f0817d0fc5 0xf43d143a98f1e 0xf2e3ce87950f42))))) (q (q (q (q (w 0x116422b84cd0451 0x1e3c3d186fb05e2 0x39414d80050f3a 0x141c63282d08453) (w 0xe5e1cb878e85a3 0x105e3ea82fb0e89 0x200221ac0131775 0x5c21a443b99ee)) (q (w 0x202c19c87d488e3 0x73a24cc03b0876 0x5720e7c4ad08d2 0x12615180490a8a) (w 0x205c026c59f0099 0x23ac1bb81448547 0x336c2a080c91096 0xcfc545864f0ca2))) (q (q (w 0xa6c00282fb0002 0x3d4645400181ca 0x72c407815300a6 0x12cc01d88df038a) (w 0xa543588a10828b 0x211415282690a82 0x126e2f185e11096 0x1944252c0f5101d)) (q (w 0x734174815302e2 0x126c07e805300b6 0xa6c002814502fe 0x200407288130042) (w 0xec25982a30066 0x2b6c40c87d705f6 0xbec16c8746828b 0x1bb435842d985ca)))) (q (q (q (w 0x11cc34186ab0162 0x118c1ba84d101ea 0x5c45f181b5101e 0x3940fa8bb902a6) (w 0xb64019803b1002 0x2b6c40c82a30966 0xba20dac0210fae 0x1432885e3070e)) (q (w 0x5c425241f58536 0xb40a242e982a6 0x27b40db809d03e6 0x7d4174899715ea) (w 0xccc0008be10662 0x204c3b881b50e8e 0xcc01d880101ca 0xa8c259889d05b2))) (q (q (w 0x843eb8adb1032 0x1c2465c81a08003 0x35c0678c170942 0x12cc16c80010176) (w 0x200407287d70042 0xa8c28b80330076 0x27b2000cadb1032 0x265c57a831d036e)) (q (w 0xa8a016c5610532 0x43cb806d06ba 0xec019880101ca 0x54c635409d8fae) (w 0x35404e82e50532 0x1b411d81a30e8e 0x1f5c01080010f2e 0xcc01d880101ca))))))) (q (q (q (q (q (q (w 0x656d88190546 0xec036881f0065 0x1b7414b409d8476 0x1574172809d02a6) (w 0x1e5c0d1874701aa 0xa8c3eb8001058e 0xcc01d880101ca 0xd740108adb1032)) (q (w 0x4163879700da 0x1f5c40080e50546 0x6010803b0066 0x100411e8c4f1405) (w 0x203c26888350e12 0x15643cb8adb0572 0x29c16284b3095a 0x8400080d1102e))) (q (q (w 0x2c6c019803b01ca 0x1baa000c0210002 0x4400409d8d52 0x8c40ab8b2c8003) (w 0x4142568b1a828b 0x1e5401080010076 0xec00f8105845a 0x2c6c01041a18002)) (q (w 0x300c4d682908347 0x20ac410845706ce 0x21144a686a111c6 0x296c2f085e70bd6) (w 0x1a41ff8a0308b2 0x29c162829b000a 0x12b401980e501a2 0xec08281a30ab2)))) (q (q (q (w 0x1bea0dac0210002 0x1a842f5879f106a 0xb140da814911c6 0xcc07280d1014e) (w 0xec08281a30ab2 0x52601081a10002 0x190436886c7122d 0xff426884590bce)) (q (w 0x1d3c3a687490f3e 0x10fc21c84430e72 0xa6c00284870292 0x12b401980e501a2) (w 0x4140d18adb0572 0x840d080010076 0x52423c88d481a3 0x2b7c2aa834703e2))) (q (q (w 0x34418980d501e2 0xb140d081a30ab2 0xffc38740d18042 0x4162a6859281e3) (w 0x115c44483310091 0x1e8441082f116aa 0xa6c00287e11066 0xc043f7404988b2)) (q (w 0x3324082804911c6 0x253436886a116ae 0x17ac41e8845109e 0x3f42f185e10bce) (w 0x2a44557803301ca 0x52601d800101a2 0xfcc21f84d5162d 0x211414d800508c2))))) (q (q (q (q (w 0x1dc01e41a19082 0x17ac41e86d101f2 0x1a8434b869b0cb2 0xe7203bc06d01ca) (w 0xbe432781b58c82 0x118413981a1087e 0x1e64178845700ee 0x1e3c3ce87a10f46)) (q (w 0x1b4496806300b6 0x2a4455784590292 0x414d8005090e 0xcc01d80e501a2) (w 0x8d426c852280ef 0x1e8449683cb09f6 0x1e3c3d189d50dfa 0x1b2c07c879f01fa))) (q (q (w 0x34400084870bc2 0x526019803b01ca 0x17ac0f1803d01f1 0x1e8c0d086a112e6) (w 0x18c02d878f0f3a 0xff4072802100da 0x39424383fd0f96 0xf6010803501aa)) (q (w 0x20b463283b50091 0x179c51a883d109e 0x1b43cf84210bc6 0xf441587a11512) (w 0x34437e85110a1e 0x211467d803301ca 0x1dc2af8149020a 0x401d803501aa)))) (q (q (q (w 0x1dc2af89d50042 0x8400080d5006a 0x222416780f4806b 0x1a840868b570fb2) (w 0x89c118894d0da2 0x31ac2f185e70bd6 0x1f843c7806d0f3e 0x34414d80050fba)) (q (w 0x394000845708b2 0x2da201ec0330076 0xa6c00282730656 0x1a842f4865712ce) (w 0x1b4466480498bd6 0x301c0d040778bce 0x1e7402d82f9046a 0x1e7c07e8cd90796))) (q (q (w 0x11641fe807701f2 0x41607282f108ae 0xed432083ab15f5 0x24f42f4882d0cae) (w 0x20ac3d0879f00be 0x115c01e82f1020a 0x116414d8005090e 0x2754422832101ca)) (q (w 0x354019802d02a6 0x33ec2ae80010076 0xf601080350ab2 0x1e8c41985bd0fc5) (w 0x27540168153007a 0x35401980e501a2 0x1574190855919f6 0x401d8021006a)))))) (q (q (q (q (q (w 0xed417c81b4805b 0x24f44ea84350796 0x115c4f480a500be 0x1e743d1805b05e2) (w 0x1e7c07e8cd90f1e 0xb432785e101f2 0x15642ae84590642 0xa6c0028487006a)) (q (w 0x39408880d10042 0xb6000803b0066 0xd60a288d30d1d 0x401ec01f0075) (w 0x18a4171402d805a 0xc2c0f0841104ee 0x2ab4583850905a2 0x1db467b84690956))) (q (q (w 0x8401d80330536 0x17e01684b10002 0x406884990041 0xb6016805f0f2a) (w 0x2ee202fc3390075 0x8416380d50a22 0x35401040a5805a 0x2945268056820b)) (q (w 0xb601684b30002 0xea202bca6f0001 0x32ac3a840a595b6 0x2b6c0be80a508ae) (w 0x140868cc916ae 0x1b422c80210536 0x195c2f386d1129a 0x1e7c2f586a10bd2)))) (q (q (q (w 0xcc01d80e5005a 0x29600080d100ae 0x1f844158ca30e9d 0x195c3508057014a) (w 0x1e7c22c85e90bd6 0x344016829b000a 0xcc01d80e50002 0x145ca87a0814b)) (q (w 0x195c3ce878f0536 0x4362f586a10bd2 0x2f2450980fd009a 0xa6c0028487108a) (w 0xcc01d80e50002 0x180c016873901a2 0x3f405e8a12809b 0x19dc02685e117ba))) (q (q (w 0xec072829b000a 0xb439c879d0066 0xe7456d8396809b 0x32d40c9827114de) (w 0x3f405e805b12f2 0x196431e85eb17ba 0x115c0268c9f0d42 0x2943c7873908b2)) (q (w 0xa6c002848701ca 0xec068802d0066 0x13c405404d8002 0x33dc3ea879500be) (w 0x4010803b009a 0xb1c11b404d81a2 0x200a02fc4b30042 0x1d143ea880b09c2))))) (q (q (q (q (w 0x7c02f80a5901a 0x134259805717da 0x34400080210076 0xb344744001805a) (w 0x2457681a6805b 0x25043a9404d88d2 0x3ea02bc063075e 0x15a02fc63b0bd2)) (q (w 0x6144ae4057818a 0x30d458040d181c2 0x5262218744828b 0x51606280610289) (w 0x18f431881210549 0xb54455412184d6 0x38400e80070bde 0x3e420a811501ba))) (q (q (w 0x18bc2f485f501fe 0x1442e82ff0886 0x30c019826b0536 0x2034003c03b0002) (w 0x95a0bec80115b6 0x307a0c2c13b0b56 0xa9c06880bf116e 0x14036897702b6)) (q (w 0x34613580570536 0x18c435586f10605 0x68617a82850c5a 0x4e405180b70405) (w 0x8fc31787070bd2 0x54c36982850446 0x73c1e78451099e 0xa0449e8a4b1076)))) (q (q (q (w 0xcdc0be874504d6 0x12b459f83c905ea 0x13c40583fd08d2 0x2b6c4068aad09f6) (w 0x2004019803b0002 0x245108a4a809f 0x16841168b07146a 0xa04019829b167e)) (q (w 0x2ab425684690002 0x13e02787d51002 0x229a05bca6f1001 0x3f40d985e1008a) (w 0xcaa022c0e100b6 0x54428e8af907ba 0x212c368864f0faa 0x18e44228637045a))) (q (q (w 0x257415287950c6a 0x4135829b000a 0x13441fe88070066 0x203440080b71016) (w 0xec027880315b6 0x149c106861c82fb 0x1b441fd8b650a3a 0x18d431c88951096)) (q (w 0xf7428041b589a2 0x144d986c3042e 0x6de26881610536 0x18741168cd30f29) (w 0x77c1fd8b650faa 0x196430986311096 0x6dc28e86d70d9a 0x3742dd81b5063e)))))))) (q (q (q (q (w 0xa6c002848702fa 0x20342688161100e 0x13c401804515b6 0x200405b880b07fa) (w 0xcc01d800104d6 0x10411687d482fb 0xcc0c0820f0f2a 0x2d9436b817d100e)) (q (w 0x202c26886cd1096 0x40278803016e 0x2cca020cadb101a 0x2d9402086190c1a) (w 0x17ac318884b07f6 0x1424386d70d9a 0x13440b088070536 0x200c0228adb101a))) (q (q (w 0x2dc40583fd009e 0xec000826b1002 0x2e32020c17d0066 0x144bb803516ea) (w 0x2d720dbc26b0536 0x6dc5998ac9017e 0x9ac022829b000a 0x31dc42a8356839f)) (q (w 0xa6c00281cf05da 0x73e135804509a2 0x2d9423381b71665 0x18b431886ab0de2) (w 0x9ac02284d1039e 0x119c1ee8a70836f 0x18d441e884b16ca 0x14742938a23036e)))) (q (q (q (w 0x201c243817d0082 0x2034268816107fa 0xcc027880315b6 0x200400080b71016) (w 0x284c07e40418076 0x15c15d81a4809f 0x1e7205bc45704d6 0x586020803b003e)) (q (w 0xd9447181630d2d 0x58405b417d887e 0x1040008033090e 0x2de01d817d07fa) (w 0x178445184231705 0x1e7c36c81b305da 0x1b4379803512ba 0xa6c00283fd016e))) (q (q (w 0x10402b84d101ca 0xec000803304d6 0x228c66685e2806b 0x1b6407e82fd05da) (w 0x1b40ad86f312ba 0x15c072829b000a 0xe4c51640b784d6 0x18040c98635036a)) (w 0x3e402d83b10b76 0x134414d800501fa 0xb0c26b00ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1892404),(2,1491011),(3,127001982410781),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(15,1040424429165404185),(16,1474612),(18,4169401036213244305413),(22,1076487316078608443),(23,68916889132202542184530077),(24,123622995624126564679229460),(25,1892406),(26,1040400240983449697),(29,1892376),(30,127004935200855),(31,4237311749177297981555786200275051154778791982),(32,1892438),(34,360318210115051527),(36,3133424860354508636684995548831911632070696985),(38,8560329707623061831813),(39,14647975838706609340434),(40,7305658333200229924999),(42,1261021641035620359),(43,454892702778204165),(44,72845455256526777952116878),(46,2453252131633171141300677591807472631174995993),(47,1400633229484130312),(51,46691668915619442598315057165963132953),(55,59489890207579233004888679977465348112),(58,92370050818182),(59,3133581392237276238922788072200008466627485721),(62,8707854109071897665669),(70,837764099563708551),(72,1026907036569444452),(75,17181761743),(78,1715962174986035298),(79,7674638256168252833927),(82,76171182099803297217781846),(83,1966243),(86,124824616366432827151122451),(88,1540298698364862486),(89,1878069768050090020),(90,2535563662182935433296210846433284),(91,309519165702383328296004034585),(92,801727055402270867),(99,1365185175439622160390),(100,15237402456538739040278),(101,6678451025793959223441),(104,309517050082099923503146147865),(108,810733704968315012),(117,25994340335139282386731012),(120,1080943082923106385),(122,15385147569556372815908),(128,68627115231416724649671504049622712338),(129,155035032059931),(130,10537312308),(134,46694001605669799985731527470018265117),(141,15790975927630359339028),(142,122113314548527179852423223),(143,9261130317296189997108),(144,71947000835518941093781409164471451652),(146,465520164642106287476498923665),(148,101717107015704),(149,39715372177737655141250864362164379780),(151,131957436063885),(160,222108194734179),(161,2150158270771006118239077379776518),(162,30527332525343722908598277),(163,9261130317297867784340),(164,702630267856855126),(165,1135012671562997812),(167,1441214007528095761),(168,1711436585126076507),(174,1603336999258103813),(175,15975443346926306828313),(176,25577672603690953420775027772010996207747976052754),(177,15385147569556373078084),(178,14315123785353289572356),(179,732948758531360015135107252228),(189,810742502202318980),(194,1085473625417728157),(197,170159960956085298319625431303532843311125),(200,1949907),(201,767611684168060962188527058950),(202,106113879220276),(205,11363757335096324431892),(207,2665253510185180126553709583082255858745270404),(208,37782916814576383022219300),(209,15570837556),(211,70126220951337323644387462),(212,1035927981531660455),(213,1035923583082487942),(214,1035927981128999046),(215,1035927981531652233),(217,360326454774513672),(218,1000349550337257283003001471029),(223,176478126571600),(224,8681180827412480528035263201615892),(232,8892199939423304171680),(233,102816686727334),(234,66497856775238581174190193),(236,15680772920068706934792),(238,80273342496892),(239,1000352270420351415916228501559),(240,102266259734690),(242,62568405198181712555810952),(244,1153027619828285600),(245,13577312605486631493677),(246,63145470000283397004500115044417675293),(247,1657386790648389669),(250,8437762201606905936544709327659030),(253,837769598330101906),(255,66497893727275173822021780),(256,51177306242105847302383458256748224518),(260,1015904),(264,1396146124410445839),(265,7261379967809664439706084396597314),(266,1022569606016082725675769102377),(269,1153027619828285597),(270,37783101282034714921148469),(271,131957436235919),(276,343036530736006178616487317830372400889881),(281,122105418783589787157012497),(290,277330607695589446404865884176),(293,1265580220942393389),(295,8892145892378209919121),(305,1153054008711544977),(306,940927521757171778295085572116),(307,232740848760190914115593375933538255772426396896534549),(311,17614238560737193540154000016475856905),(313,479138344104290253687573979663012788011033),(319,1080995317645164718),(326,623994323909338243924044906660),(336,1396149973305188390),(337,15503065184),(340,255041944812201889348811350041),(341,47152719159951254941605912),(342,1387141674270367780),(345,101167352012950),(351,9335137974922719453353),(363,128150638163960843855085594),(365,5111711971772587458231506138464396),(366,1949889),(367,106115154485383),(368,17181401243),(371,14905446628856040955950),(375,20771479608898340437385978775421034521),(376,562985691509088278),(379,13135468944695324999685),(387,9445602261633315610769),(388,9335137989766461898914),(389,851279847053607069),(390,6789217068525882196125),(391,77380587539282836839481501),(392,77380144835424623583994018),(394,76473413554707506147008660),(396,9445818439364708155549),(399,1396149973036736550),(401,13134545706772720951337),(403,1135012671898681500),(404,4611978786491718869014),(405,571695147906785515749722611900089872408631),(406,2924887),(410,123617277219031559224901678),(414,15385471835327418900572),(416,96218006110353),(423,3210093770541023428615),(424,80273342496835),(426,68623626609927105111567156882696192004),(427,1387141674270367764),(429,887298196832829572),(430,34154552751081375735660552),(431,950348591616016516),(432,124804368744580),(436,1459221259950268420),(441,623990696615275976631885398148),(449,13208377720165559361615),(450,463918594066161671),(452,8296488481604608407234618165764117),(453,72543150028157623897014408),(454,15436669062),(455,124826203002631686776643639),(456,117571946960034927953240108),(459,9298023796647515365416),(462,1000352274663350228308606795831),(465,15053020595190753755202),(467,923326993851793540),(470,11400551763843150684201),(471,1261037034399662085),(472,14499438108649850052614),(473,8376912496010506313023183217328194),(475,12102523333613012975620),(476,180326148710470),(477,63144820480369490933441471402446692412),(479,1711436586065436741),(480,1393936787362091018994318149906352284081913881),(482,774708206886895761),(489,11806479192864413949969),(490,72845898136035275568423069),(493,68623545455525960599561125613449699353),(495,131955422757063),(496,4169256927622238248980),(497,517521504826482636319632916637),(499,31133566489221897969254408),(500,15385147558008279416877),(501,131951932645510),(505,1010265462141191375150966825026),(513,63475837468670134038831197),(522,85838345315539249942134796),(523,864776898751414333),(530,982953711075127278996845412370),(535,2535578530158825217404027535540232),(536,279807093676109723846278717476),(537,828762948898160788),(541,1026920232117780505),(548,168797668150216573936684183444274720972806),(551,9335083947121561804964),(558,3911115114877123395650),(565,15436906723),(567,8560320677882342318244),(568,131956026753228),(570,3210003715043230949396),(573,132504104485021),(585,1860127390505295910),(587,262463237744553761984097697801),(590,9445818464106941358256),(591,869295345544609958),(592,131951194325124),(594,126038928973134785289879588),(595,1015832),(596,5699666615674836411976827741290518),(609,1035890043883544624),(612,2292152471876795045272254069022728),(613,846777897163571333),(622,563012082002829357),(624,4612194980717128065053),(628,16980517069),(629,573053119504604507091904273447778280218646),(633,1135039063399366860),(635,1648379043718479918),(636,5192893615154119099654524437332130),(641,103366375415941),(649,3800484172986658922518),(655,53337808882163413455871461377043669017),(658,202317723459632),(660,6493974569610130817159),(661,623994323872435721635712270468),(662,1139543209829400738),(663,1085495616254386338),(664,623990692740950737972015472665),(667,10920927384338228887577),(676,567659611894114294978831787170373013356594),(685,140753059193013),(696,869298643609600052),(699,569503199117631917162293690502),(704,15385147558008749203492),(705,139104396026076),(708,1010270297401675909507230244912),(717,37783101291044111588532241),(718,1085473625350619188),(724,11364063648048692772919),(726,1751936540138848260),(728,8412152194057900466201),(729,1842008532686258180),(730,1603350193599430733),(731,12282405014),(733,1823994134176776196),(736,2398346971949840908308),(737,137454121574547),(738,12282208403),(740,1135006621899997308),(741,1445717610041311280),(742,4611978786491584626724),(743,33249260523575288963399721),(744,4612122911576070422557),(746,3514641),(747,1769972931565568044),(748,13577312604387119865903),(749,102815075901582),(750,8818579596314813022376),(756,3514649),(757,3547417),(760,3318043),(761,3416349),(762,3514653),(763,3547421),(765,262460819671553603842240454660),(766,51177306242105847302383458256748167174),(767,874016801191287238682191536137),(775,216195324652494868),(777,3547433),(779,14352044320389790793794),(780,1783483730447679532),(781,14499618272979467206722),(782,1819512527466643500),(783,1842030525603495980),(792,3547445),(793,1333091880732508185),(798,3547447),(799,9664012297),(800,14942340130748496445506),(801,208915598762076),(806,1585335794821365789),(812,3547457),(813,3252549),(815,11990861065210066034732),(816,80273342496875),(818,130307430326404),(823,15237506057473788264470),(825,756685010740740136),(826,1026900988382969956),(827,14610298737421724516418),(828,864771401797632064),(829,1134987379439861884),(830,8560320695475333529748),(831,80273342496854),(832,1044962122310688903),(834,3449175),(841,819735405523927094),(846,3514721),(847,1035908187637710950),(849,80273342496792),(851,3121495),(853,3481957),(856,14020088513050473963580),(858,3449191),(859,3481959),(862,277331515939669825596911108140),(863,14648192030184112226374),(866,80273342496864),(872,3481969),(877,657604719426961424),(880,13134568224770857803817),(881,15385039458423552778281),(884,51177428023221085793878941840464576518),(897,1135039063399170237),(898,140754468700333),(906,14942159953224739758086),(929,13577366650332836798481),(939,10920936384940078211079),(943,138003474841748),(944,7121267470701176307860),(949,1540287703248216083),(951,140753663090857),(955,4612194980717128286268),(956,12953510038),(957,1612349146651181143),(958,1612349146651205719),(961,1481744757457436759),(975,153934379556886),(988,2924897),(990,2695489),(1001,22012362819),(1013,15385147566807594008612),(1015,1477242806694608904),(1017,436899746759081992),(1019,906280311750288467691158683694),(1023,2150190453584585897409895756611588),(1028,11437445232199360462895),(1048,1481753004465725469),(1050,9445602261634590720145),(1052,101167352160406),(1053,8707908163813708087502),(1054,3416421),(1056,3383639),(1057,1135032458006888515),(1058,3383607),(1060,2287643992258225815572),(1061,3416445),(1063,3481897),(1064,2097405),(1065,3210102802479491235860),(1067,193522435891277),(1068,3121521),(1069,2150175605558739445819580415852588),(1070,11363757328498918924313),(1072,16980476124),(1073,3948067158065498464297),(1074,139102986444957),(1075,26296165957179615255666708),(1076,17247993920),(1077,7084252354570109820981),(1078,3456759802611396243640586916833859183545827332),(1079,139102986444981),(1080,37781330178397317089099784),(1081,2941271),(1082,2892097),(1084,101709120864280),(1085,3456759802610970293228846808983953707041439748),(1086,309521886228302928163606331430),(1088,140753059111093),(1089,3023207),(1091,4612194980717195272240),(1092,262470492037476332793191841836),(1093,103366442524819),(1095,107604728577300715888910341),(1096,3579082725447514112020),(1097,846777897297813652),(1098,3416373),(1100,7637744768020833730696),(1103,132506520658104),(1104,3383655),(1106,26296534932603932728795161),(1108,1391681012522254396),(1110,3732411555168788437774706762621020),(1113,4612235510912603635741),(1115,4611978777144930369544),(1116,4612172460519632535612),(1117,37783433282875301464260644),(1118,3449161),(1120,436899746759098376),(1121,16980517071),(1123,3911142138673910874178),(1124,4605257708740782217914467347367058515221856260),(1125,1540287703248683030),(1127,1477242804882317329),(1128,3449129),(1131,13208692997978132856902),(1132,101167351906451),(1133,4612235510914415722556),(1134,8855464076159572877366),(1135,127008962560166),(1136,2398355985748044693524),(1137,193521630584924),(1138,138000387637410),(1139,4169279426377646481416),(1141,4612235516959917588540),(1144,175933739245628),(1145,3514697),(1147,2951794330158475034632),(1148,34155733387751284634075144),(1150,1153027619828400285),(1151,1787965337157812228),(1152,228700096462856),(1153,9445602263833815408807),(1154,869298643609600157),(1155,33249260460539738727956502),(1156,31133049903827740552118294),(1157,1711471770639220828),(1161,132506520658103),(1164,12102523333613684621382),(1165,1477242806694625288),(1166,12101573072442370629657),(1167,100617461989524),(1168,3800421130838347137049),(1169,2951794317512816099336),(1170,1477242806694625348),(1172,3984951637364395507720),(1173,1603343596529541197),(1177,4169450602750603296816),(1178,508960090381402120),(1179,141302546006116),(1182,1794205),(1185,3984951637365066612804),(1187,1040432681274720431),(1188,34156213174254881468710950),(1189,1085493419445952708),(1190,3481929),(1191,8892267488468502978700),(1192,4169401048307872243732),(1193,2398346971950914674710),(1196,92368640614409),(1197,3579082725447514095624),(1198,3726481016212118773782),(1200,196264503443464),(1203,3449113),(1205,13134568224771730079753),(1206,819741454247321734),(1207,101710597455926),(1209,815247201609728157),(1210,3579082717203525869585),(1211,3726481021160122425364),(1214,8117414155483744444556),(1215,8117414164280441471121),(1216,9445872513900143747260),(1217,4611978786491718869030),(1218,131948912369735),(1219,10738581527),(1222,15385147558008749203476),(1223,13023964316573926596628),(1224,37782510891628420458061844),(1227,1022418282630906004),(1228,140754267021487),(1229,31133566489222998084861974),(1231,1612349146651090982),(1232,463901001544572935),(1233,1135012671898640540),(1234,1031425481885761669),(1235,17181917295),(1236,3800421130838347161622),(1237,153933305774097),(1240,77378373727311667563593878),(1241,14647012062339038109700),(1242,1612345298226176038),(1244,1071971074416623761),(1245,1612420065151172646),(1248,3800421122591674408982),(1249,13577312605488041173069),(1251,70126147164342885991891080),(1252,140753663000738),(1253,2097275),(1254,6789226073525979463830),(1255,1130533264211607716),(1256,140749166706850),(1258,132506722295905),(1259,130868544510761266101559304),(1260,1441214007528095785),(1261,10920936392636995239961),(1262,193520556802065),(1263,3023129),(1265,1445703312832929799),(1267,140754267545775),(1269,88514981232656),(1275,11437373169107428777991),(1276,2072769),(1278,1585329197751697485),(1280,115461875015701),(1281,153933305790481),(1283,12987016794579311231025),(1285,1711436584052023325),(1287,1153027620096835741),(1289,1787965337627672585),(1292,101167350997015),(1293,4169401060402500149270),(1297,1657386790648406055),(1298,196819494387791),(1299,360326454774513681),(1300,85767678763029),(1301,1333088032240345093),(1302,15385147566807593812028),(1303,1477234009930588168),(1304,19949194611138482535448580),(1305,108312969494662),(1306,2097371),(1310,14508622630532926236950536),(1311,1771072098453726330888),(1312,139104395952316),(1313,138000991568022),(1315,194066553970710),(1316,14905446628855839596585),(1317,119860593524822),(1319,2072817),(1320,1139543209560785053),(1323,132504104566946),(1324,1612350795918622799),(1326,15385147562958698979373),(1334,123615100264526885496700934),(1337,9445818437165483573405),(1338,1771072099553237975048),(1340,13577366650332836921392),(1341,1085473625552068770),(1342,122113314206249757130063927),(1343,1130504673687797908),(1344,14020088508101261893661),(1346,124809335308436),(1347,8892375604550803300525),(1348,1080985420429500528),(1349,2398355985748178911254),(1350,1711436585126035547),(1351,66498484090639526938181777),(1354,140753663467704),(1355,16175112376),(1358,824251100920053800),(1359,815243901531111464),(1361,12282404999),(1362,139104396026040),(1364,16980123805),(1366,130857387728993),(1368,2048193),(1370,8449437547608159789189),(1371,1603340847884836900),(1373,563012082338471996),(1375,12617964804669589348377),(1377,4612194980714980483113),(1379,10330568524685056909337),(1380,252559716987521837668862312452),(1381,17181843631),(1382,1153053457546215574),(1383,17181843663),(1384,16174932161),(1385,1860043277530087462),(1386,3800421130838347161625),(1387,869298094323679365),(1388,1607818055877165076),(1389,253),(1390,72845344589573134576918664),(1391,869298094323679380),(1392,1026913079789002789),(1393,119697677108564913964982318),(1395,1612420065151172678),(1396,233650919079944),(1399,16980517039),(1402,950360688592978068),(1404,1441220604597878837),(1406,75868803088981791333515432),(1407,100617461989533),(1408,11363649242107862130708),(1410,596756318056275521535634677900),(1411,72241878051680065372356742),(1412,2029367050631957913622),(1413,1657386792662171727),(1414,125358017388679),(1415,1337631219118637104),(1416,2097263),(1417,16175136952),(1418,16174743721),(1419,14610298741270619193410),(1420,1044961019980849285),(1422,1657386792662081584),(1423,1153027620096901277),(1424,11437373172956055117849),(1425,2535563670948496279326199803977774),(1426,11363757328498919055401),(1427,10920927384338698674184),(1428,309519165997544756919495245870),(1429,16779165889),(1431,1391638675888308249),(1432,1477237308465479748),(1433,262474118076930293647676858374),(1434,8449347462419258081413),(1435,2150190453584401461496005454520324),(1436,11363433067675876753413),(1437,279808000370424893023302664236),(1438,130868618288730361684992008),(1439,15504023759),(1441,767554863252613549362604507158),(1442,391842307055493139),(1443,10367565622014466637846),(1444,11363649245956354228265),(1445,28317776302989068642130713966038496449290116964356),(1447,1387177408666705956),(1450,10920927390935567114248),(1451,1585447395251560456),(1453,262470492037476332790977019913),(1455,208915598770267),(1456,15089828501747556081668),(1458,1711436585125765173),(1462,1612356293946564646),(1463,14647106643980540108804),(1464,8296352310013454361379438493581316),(1465,5756059726129482072092),(1466,540419908405385789073630399235132445892629),(1470,1711436585125814331),(1471,8322023448),(1472,3210102794234831904775),(1474,49183504813245866964854251157456994308),(1475,1153027619828400273),(1476,138001058816166),(1477,132506721984693),(1478,14610330271413866733609),(1481,12349530275),(1483,9335183037310225391812),(1486,13577312604387119996969),(1487,14905446628856175190060),(1493,981897982156013608),(1494,13577312605486631723077),(1495,14020088505352482988085),(1496,14020390286112150470763),(1499,1540278906819895303),(1504,6494042131851214160008),(1507,208915598630972),(1512,1040455770079281286),(1514,5111761501465224958596606862622853),(1515,1134986279256268809),(1517,13614192578987347722262),(1518,1261055728110739476),(1519,1873554075674099734),(1523,262472607989702051718334824452),(1525,37783101282035265012547652),(1529,141302680043584),(1530,13208377720165357772847),(1531,122113314206249757130022941),(1532,16778911919),(1533,360326454774497288),(1537,446468079719961639672241948649216935002116),(1541,30527332525343722908598292),(1542,1035927981732978822),(1543,15089733919008555704326),(1544,1135007721545826428),(1545,812118891499541243854078394372),(1546,1585329197751697425),(1547,4169256927621164466193),(1552,1477234008789229576),(1553,9445872513895646904477),(1554,15089945617330784911409),(1555,132506788348004),(1556,1049438776252465206),(1557,1914091971422199856),(1558,77379665039929768600109072),(1562,1391626030229389320),(1563,71335183677961894102442152),(1564,2213847999418284015624),(1565,1261055727171215367),(1566,124806919282838),(1567,124809201172684),(1569,193528878473313),(1573,113810192122001),(1576,508945242477723665),(1577,139103053660188),(1579,1387141674538803220),(1581,11807303351597028188180),(1584,507587455961990950708201242668),(1586,125908712800453),(1588,421967749017621098016838501415330152333316),(1589,1771072098453726347272),(1594,15385435793333240111145),(1595,11363649245956488470569),(1596,2213857015963387609108),(1597,3210003715043230982169),(1598,116010826260646),(1603,30527332525343723177058326),(1604,2398315440155648008200),(1607,13208332683068834242601),(1608,463918594066292761),(1610,15238163583019384356886),(1611,30527775260712291088408584),(1612,1540287703248429078),(1613,122113314174702019078856733),(1615,193520556679197),(1616,1441187618577834025),(1618,17181565103),(1621,53171412006152339592386521244270780445),(1623,1612349146651091027),(1624,12101528030948404568089),(1625,124825649622825273462874167),(1630,279803768539670353421751623705),(1632,680087528895881224),(1633,8458787409691577069869785894125590),(1634,71115989949248703876587916558055432221),(1635,128452537753131901211975688),(1636,202326246514785),(1639,106115154460822),(1640,4169148829135479668753),(1642,77378373745326616365908143),(1643,4612077861835095908377),(1644,153933305790469),(1646,1010196854899879905402200621122),(1651,37783470270965980770877486),(1652,61146779985817524438604509915531132972),(1653,124831036734132739109339158),(1654,77378373727306718888853661),(1655,3062953369014947012484956334268424),(1657,10331005444226245926920),(1658,31133049881308641494245398),(1662,1585335795895246877),(1663,1139516820946182196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9429f856507b5 0x17844258a2d0d62 0x134414d80050bc6 0x3e405f816082fb) (w 0x58605b80e502fa 0x2114152820f1665 0x2fc42480f90bc2 0xfa001c26b0006)) (q (w 0x114058892b07e2 0x2d7c564837f176e 0x210459082a5041e 0x178441e884b108a) (w 0x39414d80050bc6 0x2dc135805709a2 0x6d441e896a807f 0x16ec30081930c6a))) (q (q (w 0x3e402d82830762 0xbb4001803f01fa 0x2dc409816105fa 0x142438057006a) (w 0x104072826b0536 0x134400080330076 0x237c1f2812a8007 0x2429581db03f6)) (q (w 0x3c000828115b6 0xa6c23484ad160e 0xf402040098066 0x238c21f826e806b) (w 0x17a434e80fd01f2 0x240bf82a50c76 0xd43cc879d155a 0x9ac14d800508ae)))) (q (q (q (w 0x145c01980e50002 0xf601d80410006 0xd5c01682fd0bad 0xec407c85e3112a) (w 0x1a040c989c70c02 0x83c5e884a30072 0x121c59082a502fe 0x4135829b000a)) (q (w 0xcc01d804101ca 0xd12016c4690966 0x1f5c12e813f0592 0xbd417287470e12) (w 0x54c146403f8002 0xfc2fe82ad03c6 0x3e4034805b017e 0x22542f4885d01fa))) (q (q (w 0x1401686350c76 0x39456d826b0536 0x10428b80a70066 0xf43cb84b30076) (w 0x203c23480010006 0xb6001803d1026 0x31a420781030159 0x2dd42f8886702b2)) (q (w 0xa6c00286190c3a 0x39442282a50302 0x3324409403d84d6 0xfcc1c78446807f) (w 0x16ec2d9868d0282 0x15ec26b80bf11fe 0x159c5b28c7902b2 0xfc01e82ed169e))))) (q (q (q (q (w 0x1a8442e8b2513ee 0x225442588450da2 0x178c2f085e70bd6 0xc016806d01fa) (w 0x9ac14d8005090e 0xcc01d804101ca 0x2c92001c0010a2e 0xb61188155165e)) (q (w 0xfe0618c3510b9 0x10b42be80b512b9 0x10a447f83770cee 0xd9429e85431702) (w 0x1abc37886e108e6 0x56c05f81210d16 0x142688c0b028a 0x116072826b0536))) (q (q (w 0x69c295800f033d 0x18e2007cb3f009a 0x240bf82a503b2 0x413581b100da) (w 0xec28b803301ca 0xc40c8aad0082 0xd43d1400995b6 0x2b6c00188190012)) (q (w 0xc01a88188013 0x20f423b403595b6 0x300c26983650cd2 0x27dc22b88ff0cee) (w 0xff414d8005108a 0xb94507404d88b2 0x189c5938c770446 0x1d44434804d0c12)))) (q (q (q (w 0x56c64387e3017e 0x1b42988c0b028a 0x2441180350f46 0x9ac0018819105e) (w 0x1040728adb0002 0x2062001c0330076 0xc41984b113aa 0x12cc3d0400995b6)) (q (w 0xf201ac0030962 0xf6135885d164a 0x1742d080971511 0x205c026c0d10fc2) (w 0x2084036803f0e9e 0x12c425680351056 0xcc072800104d6 0xec02080090006))) (q (q (w 0x1d3c415804c806b 0x400f87a1000e 0x24020803b0066 0x3c55640078006) (w 0xa6c003882108d2 0xd40018adb0502 0xec00f80330002 0xa8c01a89d50082)) (q (w 0xb1c01040018006 0x1e19783908007 0x1d403c8577055d 0x247c41c80ef153a) (w 0x19ca004c2750002 0x22007ca9d11b2 0x256461040098272 0x57c39c401f8df6)))))) (q (q (q (q (q (w 0x9d448286bb0042 0x1774286877b04d2 0x1e6c232859509f6 0x1e8c2d5800109f2) (w 0xce3aa82c10a5a 0x14ea01ac3130041 0x1d5423d403b878e 0x156c1628310807f)) (q (w 0x1e8a020c5ab0eaa 0x2b1c2f48adb0382 0x1ce402080210186 0x1e5419b879d007e) (w 0x10616281d0807f 0x1e3448980330f31 0x84a019c795007e 0xcc38c403f8b6a))) (q (q (w 0x13616280208067 0x6b202bc44311b5 0x135c48c405d8096 0x13fc120407589a2) (w 0x1d404bc51d0a4e 0x284c2d686250cba 0x22f43688a810ed6 0x18c02d884b1082)) (q (w 0x1a5434c869b00d2 0x110c23089350d2e 0x32ba053c37d07fa 0xb043c68abf1622) (w 0x22f435a801f060e 0xdf42d087550d0a 0x27e43d180a70e72 0x1e843cb87190f2a)))) (q (q (q (w 0xcdc000879b0066 0x2c4428e401f8f22 0x1e843cb83fd0b42 0x2b600f86cf0066) (w 0xb142af831715f9 0x88c10d8a0f1562 0x1e6416e84fb163a 0x1b3c05684cf09a2)) (q (w 0x1e8c0538739003e 0x1e4438c879513f2 0x43cd83370eaa 0x16843cb80330f42) (w 0x2ec5ee8718803f 0x29e20180208067 0x2b65b0838901f1 0xeea05ac4cb0041))) (q (q (w 0x62c07c40b7978e 0xee426e410381ca 0x336445e887b1192 0x28943cb80490656) (w 0xe142a38543081a 0x1e6c3b5837d1196 0x1e843ce87910002 0x2104422879501ca)) (q (w 0x126198832f1142 0x1b2c293823504e5 0x1e7402483fd0d2a 0x1e5c22b84591652) (w 0x1e4419887a1065e 0xe5c17a81048093 0x82090c78f0ae6 0x36c2db412b915a))))) (q (q (q (q (w 0x259c5ee80f90f1a 0x216a09fc7950ca6 0xcbc01984570496 0xd0c1058aa30f1a) (w 0x1ce4221813f067e 0x48406a8a9f0e32 0x1e3c3ce87910176 0x4fe0108795003e)) (q (w 0x36c07285b70f19 0x41be879a8283 0x268c449878c828b 0x167c3d0827f14fa) (w 0xe5c0a385970b26 0x7c3c780010f3a 0x4b408e878c828f 0x256404081390012))) (q (q (w 0x1e3c3ce83fd0366 0x2562004c451003e 0x1e64017842f0272 0x1e842cf8a9714e6) (w 0x1d540a384510012 0x1e4422c8641074a 0x1e6c0a084570f3a 0xed409f81450002)) (q (w 0x263ca80210f46 0x78c041897d0451 0x167c5658a7312e6 0x7c3ca83b50eaa) (w 0x77c17c8102805f 0xbc3d0839d00ee 0x1e4422c864108a2 0x1e3417884570f3a)))) (q (q (q (w 0x7c3c78009057a 0x1e8c1da813f0282 0x2722017c7950042 0xe745cf859f03c6) (w 0xbc40178397067e 0x190400482bd0f1a 0x1e440a0845708b2 0x7c3c787550f3a)) (q (w 0x1e8c1da80210f2a 0x1dac5ad40098e32 0x115c07e8459005f 0x21044b387190282) (w 0x84004864f0ca6 0x1e541da879d0f22 0x15ea004c0010f36 0x11640588677084a))) (q (q (w 0xdf41da879d0f22 0x9c57440778ed6 0x3141d78c390bce 0xe8c33b8b611426) (w 0xbd41da879d0f22 0xbd403b84590107 0x1dac1be801f0f1e 0xeba03bc0010f36)) (q (w 0xe8c33b8b611426 0x17ac22c8677009e 0x1e443b580770de2 0x1e6c22b83b50f3a) (w 0x9bc07e404f8002 0x37c041407781f2 0x1a2c2f5845900ee 0x1e441be8457009e))))))) (q (q (q (q (q (q (w 0x43cd83b50f3a 0x23fa027c01f0f1e 0x38c06f8b17003a 0x17d407c80ff082a) (w 0x30c4c6811b0bc6 0x82c42d401d8886 0x10e457c834304da 0x263432b828718b6)) (q (w 0xbd42f185e9112a 0x24027871880ef 0x45a004c7950f46 0x1a5c2fa8461077a) (w 0xca027c98d0236 0x28d43c6859f021a 0x8409f839f0b6e 0x1ce4215801f0f2a))) (q (q (w 0x13c00e4083927a 0x1ce42218083003b 0x1e543ce8791127a 0x13e00f80bb0242) (w 0x4d200ec4430039 0x19cc04781370232 0x7439c80d3019a 0x20e05d879d0f22)) (q (w 0xcc086859f05c1 0x16dc09b878d021e 0x33c1d08739011e 0x8409f80d5153e) (w 0x13c5d583d70106 0xce00f81210f2a 0x45c23083bd027d 0x1e743c88443003a)))) (q (q (q (w 0x7c05d81210f2a 0x17ac35085e30be6 0x1dc21f898c809f 0x13c39c40838bc6) (w 0x1e44041802101aa 0x4843ca878f0f3a 0xca027c01f0176 0x2ec02780f901b6)) (q (w 0xce00487a30e32 0x3fa027c2790041 0x18c056408f80ee 0x1c641c48077011e) (w 0xe8c33b801f0f1e 0x1e7421f87910872 0x1ce449e8bab07ae 0x17203bc7950886))) (q (q (w 0x1e403f83e3153a 0x88c62580990142 0x1dac34586590686 0x1d543c880531426) (w 0x7c3c780010f36 0x1e6c1be81b30116 0x25640d9405d8002 0x1e54000879b06fa)) (q (w 0x26409c805c8133 0x19dc49e8bab08be 0x8438c814108b2 0x243ce879100ee) (w 0x1ce421f84390f2a 0x26202ec7a30886 0x81c4b9845f12fe 0x1c640a084591112))))) (q (q (q (q (w 0xbd417c82eb0042 0x1e743c8805d05ca 0x1e5400f878f0eaa 0x10fc21c84370066) (w 0x1763d184430e72 0x1e6203bc93d1755 0x2a8c456800f156a 0x43cd82bd04ea)) (q (w 0x2662cf8ace801f 0x21b426e80ad8f42 0xcc406280bf04ce 0x9ac45282f118f2) (w 0x1e6c3ce879101ca 0x7c3c782f50002 0x1e5400480770e32 0xf0206ac7a300ba))) (q (q (w 0x2643d0837d07fa 0x43cd879101aa 0x1dc38c801f0f1e 0x1e543d1805d0012) (w 0x17ac024810281ab 0x1e3417882730d42 0x1e3c3ce84dd001e 0x145c0108141003e)) (q (w 0x1e8c02e871901aa 0x1dc05687950066 0x167c2c9400f8012 0x1e8404c8bab0ada) (w 0x1c64061801c8067 0x1ce43ca879d0f22 0x1e8c007801f072e 0x1a84503857e803b)))) (q (q (q (w 0x3e42f185eb1096 0x14641aa40498b82 0x212c1a1857f09ae 0x1a8434b86950cb2) (w 0x12406080bd11c6 0x8438c814108ae 0x1ce41cb8033003a 0x243ca805d001e)) (q (w 0x43cd87a30f3a 0x82004c01f0f1e 0x30c62d400f8a06 0x7e18e8020803b) (w 0x82019c1690041 0xa4c0104049852a 0x1de15e802080bb 0x82056c3050041))) (q (q (w 0xa6401040bd852e 0x33e06780208183 0x8206ac0d70041 0x9d401040d782de) (w 0x43613b80208207 0x82087c1710041 0x5e4010411782ea 0x46e14082ca8233)) (q (w 0xc9a08ec28102f5 0xa0419241218502 0x4de1478020825b 0x8209fc8390041) (w 0x220401041418616 0x51e4cb8020828b 0x820afc86f0041 0x20d40104161861a)))))) (q (q (q (q (q (w 0x5be551802082d3 0x820b8cadf0041 0x10cc010417595ae 0x5ee57f802082f3) (w 0x820bec24f0041 0xa0461b418b92e6 0x67e67980208327 0x3620d2cb190041)) (q (w 0xa0416d40d98502 0x6b63b08020834f 0x820dac88b0041 0xa045d841b785be) (w 0x7465438020839f 0x820ecc9a50041 0x29fc01041db893e 0x7c657a802083bf))) (q (q (w 0x820fdcb8b0041 0x1724010420388de 0x83e18a8020841b 0x82065c0cb0041) (w 0x10ec0104125824a 0x860208020842f 0x16ea020c0db1599 0x146c30e839b06f6)) (q (w 0x15ec2bf856719ce 0x8b64d88cec8453 0x8c607780ed0cfd 0x8de226845108e1) (w 0x28d46328a850905 0x54c6528517046e 0x16a414382850176 0x203442e874505ca)))) (q (q (q (w 0x13413585a110a2 0x16841a5833712de 0x211402082a48483 0x88c0fb86330c12) (w 0x9ac2d08517141e 0xcdc4b78187009a 0x440282c90f2a 0x54c2af84808083)) (q (w 0xd5c14280bb150a 0x2d9443d41f784d6 0xa944ed80dd02b2 0x18c4422884f0de2) (w 0xf340fb86270c5a 0x2034381802d07a2 0xb94482831b040e 0x1db440384cf0082))) (q (q (w 0x13413585170fca 0x1e5419b896f030e 0xb600088050592 0x10625a8b971301) (w 0x276a103c7ef1001 0xb243ca862d109e 0xcdc4b78001100a 0xed41b482068497)) (q (w 0x292c2d6865d129a 0x8f4383813d1896 0x18b4427806d0376 0x1f942d08a3501b6) (w 0x384125815b02b2 0x189c42282a501ba 0xb243ca818704d6 0xcdc4b78001100a))))) (q (q (q (q (w 0xf1c2424207809a 0x6ec27282230a76 0x12d404c806d1496 0x168451a82071016) (w 0x213c125815315c2 0x25bc0c3804d0c5a 0x20141648795066e 0x127452542078002)) (q (w 0x16a451a80990a1a 0x1d1409d85ab0696 0x2b6c406820710ba 0xcdc4b7804d04d6) (w 0x8f640584b50446 0x1c1c10883ff0125 0x314131887b1002 0x2d3c142828905ca))) (q (q (w 0x81c59287e5100e 0x16ac56d880d04d6 0x18442ea80dd1016 0x1b40dd8609108a) (w 0x1e5419b896f030e 0x13400088050592 0x139463284848127 0x54c51a80991496)) (q (w 0x12d42d5823d0126 0x85430440939016 0x200c5708537169e 0x1e541358b25030e) (w 0x61c1358b088423 0x203410382110126 0x201419b896f15b6 0xb243ca804d0002)))) (q (q (q (w 0x8a421b81f68127 0x1fbc141822706c6 0x213c4a689db0376 0x201c31a86391096) (w 0x9ac59281870fca 0x3140368001100a 0x26ec59541f7817e 0x275c2a584630d76)) (q (w 0xb412082230326 0x61c0fb831f0276 0x2034103885d0e8a 0x25bc026826b15b6) (w 0x44028093066e 0xb6164879500da 0x186431984ff161d 0x17c1524193971a))) (q (q (w 0xbb40ac81931366 0xff401683570512 0x201c2af806d1002 0x440281870fca) (w 0x25bc1358207164a 0x1e5456d880d066e 0xb6049804d0592 0x200a02fc0c51671)) (q (w 0x13fc2e781f7805a 0x201c4d98b8d0c32 0x20140498b250fca 0xb243ca805f0002) (w 0x81c56d880d169e 0xcdc4b7804d04d6 0x17c28981f680bf 0x25bc0268001100a)))))))) (q (q (q (q (q (q (q (w 0x17e1648795066e 0xb2402f802d15c1 0x28a4143402d809a 0xb41a482e50636) (w 0x3344383405f8b4e 0x61c09d813d1452 0x1d12049c001100a 0x9ac3b6885d0436)) (q (w 0x7dc02f880c83ef 0x9ac01680930b42 0x7dc44f880a83ef 0x7de0d8802d15c2) (w 0x2c044068aa51005 0x6143a28a2910ba 0x9ac016876d1016 0x9ac049805e840f))) (q (q (w 0x21145ba405f840e 0x276c1fe86090326 0x61c3f288071002 0x2d3c1448001100a) (w 0x81c02f880d164a 0x155a02fc26b03ee 0x3d2049c56f021a 0x51c240419385ca)) (q (w 0x81e175833483ef 0x49609283410281 0x84644a884b04c9 0x58c50580270bf5) (w 0x58e268884b0fd6 0xd1a016c02d0e49 0x1c1a10ac5a3049a 0x1c0b242278b36)))) (q (q (q (w 0x2e602780b8800f 0x25da0b2c02d1629 0x15c448282691452 0x1c943b6850d0bba) (w 0x41a385950f2a 0x5942b0852f1006 0x1db42d1802d152e 0x85c1d6805e8453)) (q (w 0x5943ca82290f82 0xb454b88051006 0x17e3ea87250002 0xbfc3e741659016) (w 0x110c4c642178e7a 0x138c41d422985fe 0x125211ec455187e 0x112c11e42419142))) (q (q (w 0x45c242423d88a6 0x30ec607424b89ce 0x9361f980318062 0x16cc2f3884f0ead) (w 0x45c05e40318062 0x93e2288a8e817b 0x2212bc7bd0735 0x2db2004c79715b6)) (q (w 0x7ac29242639446 0xbd405b41eb87b2 0x103c46540b787b2 0xa6c002886d053e) (w 0x1ccc17a89d884cb 0x16b2133c71f0e62 0x1612070c0dd01c2 0x12d42d2847f0a96))))) (q (q (q (q (w 0x18461c426d89c6 0x30ac2f34061818a 0x254430780ff0916 0x83a137c23b00da) (w 0x734004420f8a5a 0x43e0878008839b 0x172078c3fd01e1 0x26641a342718a9e)) (q (w 0x16840f4427383c2 0x9d6489880e83d3 0x1a5a13bc18711ed 0x72400442798452) (w 0xafc4a384f88393 0x1c5c1ad42818612 0xc8c03b8b928507 0x3244334875d107a))) (q (q (w 0xd8c000869f1962 0xa0c33f867506b6 0x98403486da850b 0x5345198053038e) (w 0x2425084bb0506 0x19ea0a6c35b050a 0x1a4c43080e5085e 0x167c3b7841b0cca)) (q (w 0x19fc33a83510032 0xa1400484a10506 0x5360a680010d3e 0x167c51a809918c9) (w 0x2fca0a6c4a1029a 0x13140e741c78002 0x1062d28040839f 0x27320edc10303b5)))) (q (q (q (w 0x12fc35e42838566 0x75609c81d4850b 0x842065c0150195 0x33fc107421185ea) (w 0x49609c8124841f 0x22144c4bb0011 0x94c004425184a2 0x95612a800884a7)) (q (w 0x220b5c16b0011 0x91c00440338066 0x97612e8008848f 0x2212fc25f0011) (w 0x12dc004428d8972 0xa461618008851f 0x22149c2c90011 0x924004426184c2))) (q (q (w 0x1ce03980088493 0x22038c0710011 0x65c00440d781ae 0x6660cc8008832f) (w 0x220b6c16d0011 0x674004417382e6 0xe0018008833b 0x220e2c1c50011)) (q (w 0x72c00441c38386 0x6a60d881a88013 0x4720d5c1b10355 0x6c425e411d8362) (w 0x46e0d8811a8397 0x1202041c2f50105 0x7f408e41b1821e 0x19e20fec47d0902)))))) (q (q (q (q (q (w 0xa2a14ac7bb033a 0x7f214bc5811402 0xa4c2b04299896a 0xdca14fc5ab0512) (w 0x31f41d3818501b2 0x28d40bf8b93056a 0x19d434983e70582 0xa7c14c806d1922)) (q (w 0x19e400085ab0d3e 0x15cc1b0814d0942 0x36633f86a303ba 0xe8c59b84db0341) (w 0x115c45b83e708b2 0x1845a2803100da 0xa6433a82f502b6 0x128433083510063))) (q (q (w 0x1b1433f8361029a 0x1a7c0ee80d90d46 0xa2458941a18002 0x68625081a10533) (w 0xfd421f84df1171 0x16ec1d18b9f0547 0x2fc4d084590b66 0x2a2c23a8457018a)) (q (w 0xa44349826b01ca 0xbd4351866106a2 0x1a7c0ee86c501b2 0xc40d0867f0002) (w 0x19841a880010d3e 0x19fc1b0814d0942 0x77436280d90d46 0xa240018b128063)))) (q (q (q (w 0x324401884a101b3 0x686000869f0d46 0x23042f083f50765 0x11641af80a7033e) (w 0xd4419b814b08ae 0x7742b9814d0032 0xdf454a86750d8a 0x1dc03680010d3e)) (q (w 0x68434981450512 0x6635184a10062 0x6433c8b930b39 0x684349803100ee) (w 0x19fc250859f0942 0x1d24048870a8033 0x94c03980a28123 0x67400c40a780f6))) (q (q (w 0x52e0008824828b 0x620a6c0010e55 0x3600b8013001a 0x4e272836b0909) (w 0x5e01580290cf9 0x6f40c480271825 0x1a14468876b0c66 0x22f4658806d06fa)) (q (w 0xae27e8b0a8053 0x19dc33183f11231 0x18c02d8a130b66 0x6f60f884208343) (w 0x235a0c9c1530325 0x70a0eec4890916 0x30340e441f18332 0x65c0f042a7839a))))) (q (q (q (q (w 0xace158827b056a 0xac415a827d0289 0x4240468018828b 0x2360988135020e) (w 0x315a084c10f02f1 0x29b41d1413185da 0x5e659484d7169e 0xa82132c29d04c9)) (q (w 0x8be1178a49173e 0x3d213ec3c30509 0x1c4294429d82a6 0xae6129807f0543) (w 0x4e42e283c50032 0xa2e61a828a8577 0x6aa15ec76b1425 0x9640e982830096))) (q (q (w 0xd1c10a825f14f6 0x15c40cb81da8097 0x78401981cc83a7 0x14ea023c199008e) (w 0x76e14784e704aa 0x13c40bb836f139d 0x20a464887ce82ef 0x11e02381c4842b)) (q (w 0x1a12ccc250745 0x73c41740078046 0x204043847084bf 0x2ca2043c09f0142) (w 0x28d4006409f94b2 0xa3e045800c8507 0x5400580110031 0xe6c1df802e8017)))) (q (q (q (w 0xdf41fe84591662 0xa1410840119082 0x94c05140158262 0x792017c13900fe) (w 0x7c05e40a384a6 0x2f621f89fc803f 0x38407985f902cd 0x42c09240e19456)) (q (w 0x42e1358b2481e7 0x1282092c2f51175 0xc2098c07100e6 0x1c40398127020e) (w 0x98456e84510102 0x4c403c88988063 0x59e0b98b34824f 0xb940a9810f0949))) (q (q (w 0x33c02781b50092 0x1ccc3bb872883cb 0x1172142c7270e62 0xbd443542bf8a4a) (w 0x2b7414780a08587 0x101400640a18272 0x984050cadd0142 0x1e403f808c84c3)) (q (w 0x4e4130408d8016 0x2d2a147c05304c3 0x66c19782350046 0x2be41a18809055a) (w 0xbd432c863d0c62 0xa342b0423584d6 0x21ec2f68100858b 0x8c0c688451366))))))) (q (q (q (q (q (q (w 0x260c470864f01ba 0x9ac57c83290b9a 0x2fc0bc402385ea 0x149c29280431446) (w 0x1b4448d863301fe 0x225445e88d112ce 0x276432886530caa 0xbd411d83fd06ba)) (q (w 0x55445b404380da 0x56c56c83228203 0x6a610c81a882f3 0xa0210cc0710031) (w 0xc6c2c3854f0582 0x9245e042818016 0x161c4818b88858f 0xb2618d830f0582))) (q (q (w 0xb22165c2c119a9 0x782164c00b0b4e 0x153c2b584ef0596 0x2c2d385870b16) (w 0xb36432873c8597 0xb3e191806d12c1 0x50e1bc83810285 0xd5a0a8c15119d1)) (q (w 0x113400642d19152 0x2c23d42d588a2 0xb4c055849685b3 0xd0c44880ff0416) (w 0x30c19f801d022a 0x2dc230401d85e6 0x17ac42586570d42 0x782055c5e30bd2)))) (q (q (q (w 0x2c47240b78016 0x5060058140822b 0x24120f0c00b0ae1 0x2c4e8420b8016) (w 0xb6e00589c885a7 0x295a16ec00b0b39 0x2c0b042df8016 0x86e005821a82c3)) (q (w 0x62a0bec00b02f9 0x2c528418b8016 0xb8e0058c2285c3 0xc1a174c00b0a59) (w 0x2c0d642eb8016 0xbe6005852e835b 0x82180c00b0631 0x2c0c240218016))) (q (q (w 0x5a60058168830b 0x7a2116c00b0459 0x2c13941e98016 0x12e005804a84e7) (w 0x11a15dc00b0575 0x2c0e940478016 0xace00582b283a7 0x72005c00b01e5)) (q (w 0x15a00ec6310bee 0x1684162405785fe 0x6fc13340f38526 0x1b442da8150837f) (w 0xbb417e883d1096 0x238c3bb86970d36 0x546268846507fa 0x26342c08007067d))))) (q (q (q (q (w 0x118435086970cb2 0x2eba003c2f509ba 0x1bc44048a5919ce 0x18c429e86350d66) (w 0x9ac0cd82d1131a 0x6bc0e6426785ea 0x30c4bb41af838a 0x213c29b41c58e96)) (q (w 0xd9c0f385e7166e 0x30e451f80ff12ee 0x79e036815b059e 0x23cc3658bad1661) (w 0xb3e1fb86b91142 0x2fc6078a13069d 0x116458b84750746 0x10fc59180e507fa))) (q (q (w 0x7f2168c45908ae 0x2c5a08ac11502ee 0x110406f8bfb1426 0xdf41fe80c319ea) (w 0x20e04180f882ef 0x6cc1d1805b181e 0x7f61be845708b2 0xe8c5098c0f011d)) (q (w 0x23e22b8459162e 0x1b2c44789c317cd 0x1acc45085eb107a 0x165c46b84fb0d76) (w 0x38c06d8465084e 0x1a9c465430381be 0xee2182c40d178e 0xec413382110cd2)))) (q (q (q (w 0x116c463869109ae 0xe1417a80e5060a 0x172c1a1426786fa 0xc2633786e4860f) (w 0x31aa185c3ff17f5 0xb84520430d81b6 0x6cc22f80aa85c3 0x3fa187c06d0f3e)) (q (w 0xc4606184430156 0x22544208c99050d 0xc4e07d85e30bc2 0x195c62d86e904f9) (w 0x17a444a898d0422 0x84617a80ff0bc6 0x82a13ec4db1171 0x82e47e8b1f048e))) (q (q (w 0x19a2128c251016d 0x2dbc48c81590b02 0xc562138b170cb6 0x226401b836d0811) (w 0x94c053807b02d6 0xff42708006806f 0x8cc1a140a78886 0xb82119c2f515f2)) (q (w 0x159c45942e188a6 0xc663208889173e 0x9fa13bc37d04ed 0x3943e3427f874a) (w 0x7218ec001029a 0x118435086590bd6 0x3945a3401d82ee 0x14f42ff4177958e)))))) (q (q (q (q (q (w 0x9e4326431f926a 0x28a4406827987fa 0x335c41443219016 0x2c440bb43238e56) (w 0x22e426b831482ef 0x1ddc14280f31382 0x1cb439982ff0886 0xff413585a102ee)) (q (w 0xc56000832306fa 0x335c0728cf50fc5 0x110c0df80a6864b 0xc9439687330e3e) (w 0xff40008323062a 0x29e56d8321000a 0x29c4198cd70e61 0x15a053cadb0642))) (q (q (w 0xdf41fe864d063e 0x1f3c38e81bf8886 0xc8405387cd0f8e 0x29e56d8001000a) (w 0x29645948b3b04c5 0x159c26c88a10da2 0x1a5434d853d0aca 0x118402b88b91576)) (q (w 0x20341fe82ff0886 0x440587e5100a 0x20a4061827884c7 0x248a13cc0010e56) (w 0x7a406d813d17ae 0xc56160837d0ef2 0x3cc18a8843037d 0xc5606183fd0536)))) (q (q (q (w 0x30c18a806d17f5 0x6fa18ac3fd06fa 0x720dfc7e30fa2 0x26441fe87fd105e) (w 0x30c18a81bf05e6 0x123a00ec3fd0536 0x2cec45086d11446 0x1a5434d84591652)) (q (w 0x14f42b384d909ae 0x15c22b88b908c2 0x1c8439982ff0886 0x761fe8279003a) (w 0x110c46085ff0c99 0x3c412e8b8680af 0x3cc410846500ae 0x168400088270ff2))) (q (q (w 0x1b41148900837f 0xa6c0df42798186 0x1cc40008827130a 0x327c04741bf8522) (w 0x8a406f80e30d2e 0x9e40df87e119ea 0x4413882b0ff2 0x7441987310186)) (q (w 0x7656d8263014e 0x1d2400380f30e7d 0x1d343a082d102a2 0x24840c68c9107fa) (w 0x29e000874b06fa 0x6fe03480bb1245 0x164c4f580db0ebe 0x250c1b181e90ef2))))) (q (q (q (q (w 0x5442688465086e 0xff43a080f30e92 0xcdc000874b06fa 0x29c39e82c10b42) (w 0x6cc06d877882a3 0xdf41fe815100da 0x29c39e80010e96 0x37c071808e814f)) (q (w 0xb0c55d815183fa 0x1d343a080a70e7e 0x1d14000874b07fa 0x1a053c7510e9e) (w 0x1c4a003c3fd0eee 0x7656d801d014e 0x3dc20782cf0341 0x199c483887d133e))) (q (q (w 0xabc337817f0bc2 0x153c2b184fb060a 0x1de42c9859501b6 0xdf406185a10582) (w 0x9fc27940a785fe 0x7341028597051a 0x5ac039807b0a9e 0x51415881d704a6)) (q (w 0xf8400082910566 0x33d462880db0e12 0x1fa405387d70242 0x20441be80c31026) (w 0x1f0c17f88170002 0x1d1c56d881919ae 0x7600e87271002 0x2032030c15900c1)))) (q (q (q (w 0xa4c105407b95b6 0x1f6c07bc5a7014f 0x29a090c0011052 0x269c28e415990d2) (w 0xdf41fe8ceb0d96 0xa44159416b8ad2 0x5ac06d80e50f76 0x218438284cf0e3e)) (q (w 0x5643eb87e308a6 0x1ec00e812110d2 0x455488288243 0x32441664159803a) (w 0x6860e5856082d7 0x169c0b582c10596 0x444000831b08a6 0x4ec660822c82d7))) (q (q (w 0x85403688690582 0x5ac40c83fd06fa 0x4090807b003a 0x2aa4399412182b2) (w 0x1f8a090c01d0242 0x486090815995b6 0x1f3416082c90341 0x114c2d380f71922)) (q (w 0x209c3f087311066 0x1ec00e80010242 0x456d882881ef 0x165409780868243) (w 0xb4c0ea8249058e 0x5ae09c893d025a 0x341f583c70841 0xbc12988990542))))))))) (q (q (q (q (q (q (q (q (w 0x15342b7816b00fe 0xbe09c893d0b26 0xb1c043812f0441 0x4e42ed80b70492) (w 0x1fe09c82b9010a 0x4b4043c0950bb5 0x72400481f9034e 0xfac0ea85590aba)) (q (w 0x1c4409c802f00fe 0x5fc0298069127a 0x1f3c07289210366 0x4841fe837d066e) (w 0x206400e807b01ee 0x304415d409595b6 0x1e401b81a6825f 0x4bc0d0c0d302d7))) (q (q (w 0x14c03487110272 0x4841be83370366 0xff400e807b01ee 0x4be04a8adb1032) (w 0x10841b883031045 0xac4069854f0aaa 0xa4409780db028a 0x48441787fd012a)) (q (w 0x2b6c40c801d00f6 0x4cc0918898812b 0x162404581390446 0x1c443b589250b66) (w 0x1a442088bd0da2 0x1a6c029805b00c6 0x115c1eb86950d32 0x10dc11b88e3126a)))) (q (q (q (w 0x1ff440c837d012a 0x1ec00e812115b6 0xdf465e4063894e 0x456d8829012b) (w 0x82407b806300f6 0x2b6c4194063894e 0x82a031c06301ef 0xb400e81218b42)) (q (w 0x5c5ea412f8faa 0x5e069817306e2 0x43ed81c7014d 0x4861498120814f) (w 0x75408381ff0259 0x15bc038813107d6 0x69a017c593005e 0x94c1f580b7010e))) (q (q (w 0x24f4004807f0492 0xfa419e8200810f 0x19a417284210c62 0xfac0ea84130ce2) (w 0x14c03881310736 0xbc2ae8559010e 0x140318573003a 0x4cc4b68134825b)) (q (w 0x4ca09ac08b00fe 0x22c09a8131020e 0x8dc09641078536 0x27ac08387dd05a2) (w 0x289c0bf818d0e02 0xe141be83fd1212 0x3940028121127a 0x29c088829b04d6))))) (q (q (q (q (w 0x41e0978063003a 0x74096c13b03d1 0x289a0eac293026b 0x6c0a241d786fa) (w 0xe8c0eb80db16c2 0x18c03488c1087e 0x5aa00dc29106fa 0x1eec0ce829507d6)) (q (w 0x1564043416b8262 0x4c4148802f02d6 0xb1a017c7bb0b8a 0x4cc2ed80b70246) (w 0xbc11b808b0146 0x6c38089eb0262 0x1f443ee87bb0b8a 0x29c2b9811103aa))) (q (q (w 0x116422b801d00c6 0x6e1fe8107025e 0x7400d81210fad 0x1d432f80228037) (w 0xde427e802b03d6 0x19c436b843908ba 0x201c3f28235000e 0x1e17a8abb07fa)) (q (w 0x212c3688bc7057d 0x8fc0a786510caa 0xbe11881448047 0x1d60d384370439) (w 0x1e40b380371006 0x4e4098802f01a6 0x15cc2e280230e0e 0x2aec40387e5066e)))) (q (q (q (w 0x1c3e0829105ea 0x18c00d8001100a 0x303a003c01d0222 0xbd423a8a7d13c6) (w 0x2d844b380548047 0x53c0628c0f0ca6 0x3bc00c402f982e 0x1d440d4055828a)) (q (w 0x34c03c8167006e 0x1c3409c813100aa 0x1f1c14885c5005e 0x2aec32083a30046) (w 0x7400087f1104a 0x18c17a83370ae6 0x1c22c84570036 0x73c42c8cc88047))) (q (q (w 0x1a6c6218016805f 0x17144a6828d00aa 0x143e988430522 0xff455d802f02a2) (w 0xbd419b8573003a 0x6c003802300c6 0x15409881a0800f 0x15cc00e81390b8a)) (q (w 0x29f2011c29100c6 0x2fc65985bb0c9e 0x22941c284fd018a 0x1fa417a826708ea) (w 0x4408837d1026 0x15411b8016805f 0x1fa446385c507ae 0x30f424040379026)))))) (q (q (q (q (q (w 0x15406d817306e2 0xa3401b85c5060a 0xbc3e182910ae6 0xbd400088111002) (w 0x1c00e80630036 0xae441802a806f 0x228446b40758706 0xc145e380db0dca)) (q (w 0x11942688075118e 0x1f0c1be8037101e 0x1fa44098801005e 0x6c17a80011022) (w 0x15201bc00700c6 0x171409c800d024e 0x88c11f8709127a 0xed41fb84d7060e))) (q (q (w 0xbc3e18291006e 0x18c00d82f5003a 0x1f82003c0071002 0xa8c30c401b8242) (w 0x31405f88ff011e 0x11d44d082a905e2 0xbe17a826b01ca 0x2ac1468437002d)) (q (w 0x15cc21780fd1042 0x5e3fc8001104e 0x59c45c84db1041 0x23c387843f07ea) (w 0x5c029805b00d2 0x20ac3fc8083017e 0x14f4120401785ea 0x165c46d869509f6)))) (q (q (q (w 0x153c21f83f510ae 0xad4158808f02fe 0x5c06d80df01c6 0x1f3414885c500aa) (w 0x261400d82f5005e 0x209c415801d00c6 0x205c3fc880b0002 0xb409a4007800e)) (q (w 0x2cf43788bc6802f 0xbd411d826f0086 0x18c03680170faa 0x440288070fca) (w 0x152435080bc802f 0x108c2f185e10bd6 0x6cc07e826b008a 0x158c160831d0f8e))) (q (q (w 0x115c0e38ab10436 0x1f6c1fe88250fe2 0x7403684590002 0xbd4264401b80c6) (w 0x6e031806d0036 0x1f44017c2c10259 0x1a6c664824d000a 0x23cc4a685eb0daa)) (q (w 0xdf404a891d0ce2 0x5c031801d0036 0x239c3844017800e 0x16843bc82eb01b6) (w 0x1f0c036837d0582 0x6e00088111922 0x231c1fb84d71739 0x1bac3678bc70a4a))))) (q (q (q (q (w 0xbd411d8ac30052 0x204c3f4801b0fae 0x5c40080011022 0x5e0038063003a) (w 0x6e21f83f51181 0xc3c06f80e3011e 0x20ac3fc802f0fc2 0x209c56a87cd00da)) (q (w 0x18c00e89850002 0x205c4058001104e 0x1c7a003c007002e 0xbe43c8017825a) (w 0x1c7421b80230de9 0xd0c53e8461047e 0x19c44a686590d36 0x2c5c320865b1232))) (q (q (w 0x116422b87211576 0x18c01782f5066e 0x1c940a6837d0e5a 0x1c39383fd003a) (w 0x23ac197871c806f 0x96437a85670046 0xa141838437047e 0x116422b87210ae6)) (q (w 0x1cb401782f5066e 0xd94268846d07fa 0x11941be806317d6 0x1c9c00e8725029a) (w 0x261a011c037000e 0x165413589c1043e 0x5c160813b0e3a 0x1c7c2d080010e56)))) (q (q (q (w 0x2c5c45e86be802f 0xff44ec8abb0ca6 0x1c8456182f506fa 0x439580170e5a) (w 0x1c9c0318725003a 0x1c3988023000e 0x130418481ce800f 0x760148652802f)) (q (w 0x1a011c1850e89 0x9840a4402980be 0x14c509870715c6 0x1bc451a82111356) (w 0xcbc19885e90ca2 0x37431788950c62 0x145c63c819b11c2 0x1c2cf88070fca))) (q (q (w 0x1ec17a826b1342 0x8ca017c001100a 0xc201bc06904ae 0x3401b87070272) (w 0x50c1d183d707de 0x2ec403843f0872 0x16ec03d8a29127a 0xbc60780bf018a)) (q (w 0x440288011342 0xa6414887c104d6 0xde3f28029000e 0x10e119887513b9) (w 0x3428584051371 0x4e40388031071a 0xdc021870704c2 0x31405f893d0b76))))))) (q (q (q (q (q (q (w 0x268401780bb1452 0xa4440087c104d6 0x1f9400380290532 0x1ec0008805100e) (w 0x1ec13c80228053 0x200400387d5005a 0x2a5c40140238052 0x201c14d80d10236)) (q (w 0x8c19b802900f6 0x8941a1402d800e 0x225432b843f002a 0x5542f185e90156) (w 0xbd40f3887101fe 0x2a144a5401580da 0x28d404c800d18ca 0x2b4c304402f8b3e))) (q (q (w 0x1e7c07581890eae 0x200c0ad846500ce 0x10fc21c8143005e 0xb417a8061086e) (w 0x201c00a80bf0176 0x201400385170fca 0x1ec01480230002 0x1f427681a68063)) (q (w 0xe420380810cfe 0x4e4075800d05aa 0x1f9451a85c50132 0x1f04003859f15b6) (w 0x2ac4ba879f0e0e 0x5405d80bf0062 0x18413c8745005a 0x201c3f280070a2e)))) (q (q (q (w 0xcdc0148001100a 0x200403d802305ea 0x8e1488560802b 0xa62d285ab0fc5) (w 0x1a016c0e51091 0x31ec39f4031853e 0xe657782e2806f 0x15a400a8007006e)) (q (w 0x114c0bb873e806f 0xda021c37d1482 0x1f6c3dd804305ca 0xa401180310fc6) (w 0x1c00080150512 0x3ec1478700806f 0x24f40e085e91406 0x236a021c0e50fba))) (q (q (w 0xe8c21f83f51396 0x1c02022c45908ae 0x156029806904c2 0x9ac4d08c0f0089) (w 0x15407e84a9002a 0x39413587dd127a 0x15cc192873f0086 0x1c00a80010fb6)) (q (w 0x1401887d70f76 0xdc00382890046 0xde03982188063 0xc6003859f0061) (w 0x1c0008a4f1051 0x15b4630800c8087 0x164c28581e3105e 0x11642ca82db15b6))))) (q (q (q (q (w 0xb4197833108ae 0xb600a8005000e 0x1d1c01cc5690071 0x33d4003802d1032) (w 0xc400a80e50086 0x1c4618282805b 0x1c4202ac00709d2 0x16e029806904c2)) (q (w 0xb4c15281e304c9 0x2b2c42288410192 0x24f402d80fd0bc2 0x1d44417837d01ca) (w 0x1c01680c500aa 0x3940218cf504d6 0x11d2016c031002a 0x78c16d405585ea))) (q (q (w 0x341da888900b7 0x20943a5893d0132 0x5422c80070002 0x303c00b804480c7) (w 0xcc4031837d1342 0xcdc22b832905e2 0x54072826b000a 0x5e061803105ea)) (q (w 0x17f44da818d0485 0x189c35b833b1406 0x32431c864f0bc2 0xdf40728b9f1642) (w 0x188c02d826b1342 0x145c4d083b10b76 0x204c05f80c504d6 0x1c02a80171022)))) (q (q (q (w 0xbd40008015000a 0x1f3a00bc02d0062 0x215a016c01710a2 0x38c047843f131e) (w 0x11617a808301be 0x343af84ed0075 0xb4c04c859305aa 0x30c39e893d1596)) (q (w 0xb4c12a80450176 0x1414480151596 0xb400380310f92 0xa2401180170f86) (w 0x5e003859f000e 0x32016cc910f85 0x54c613881b0026 0x2d3c63b8ad1146a))) (q (q (w 0x2114085803d1686 0x1c2f185e1112a 0xc743ed8825002e 0x1f1c13581c7002a) (w 0x214410a879f0002 0x5c000831d038e 0x13a410a4031802a 0x152c08a403b8002)) (q (w 0x1f145588c651596 0x1428b842f1852 0x28d4006803b00da 0x5c6488ad10b56) (w 0x18201ec007002a 0x2c5c16c88ff042e 0x252a022c7c9000a 0x11202ac00d18ca)))))) (q (q (q (q (q (w 0xed401e80df01c6 0x28d4006803b0ae6 0x5c6488ad10b56 0x32443dd8007002a) (w 0xee00b80150062 0x5401d802d0061 0x34440d4031802e 0x20943e38043152e)) (q (w 0xcdc08d8001000e 0x49201dc0170062 0x2cdc1d18567087e 0x40422c84570c3a) (w 0x16cc2dd8039042a 0x31439e81830312 0x79c64b83e7168a 0x167c54b87c502b6))) (q (q (w 0x1c01d8c910f92 0x1b400a8001000a 0x5c01883370236 0xee00088108063) (w 0x5c00a8031005a 0x333c13481c4805b 0x16ac00b80db0602 0xb4489881b0582)) (q (w 0xa02018c001000e 0x79c061874708a6 0x244c40987e9101e 0x1c2d28017005a) (w 0x1f74489881c807b 0x1d2c18b82de8087 0xb940ad828b0186 0x244c018804b1036)))) (q (q (q (w 0x43ed81c70582 0x5c036802d000e 0x185c2068b708063 0x1dac1db865d0cc6) (w 0xfd41f78841129a 0x3fc5fd85e10bce 0x1b406181e700c2 0x244c616404586fa)) (q (w 0xe439f405b8582 0xc4a01cc0290fc6 0xc2c02d83e71432 0xb041be806d000e) (w 0x16e0168015002e 0x189a031c2e91045 0x11645a484f70cde 0xec406d82690d82))) (q (q (w 0x60c0c482b5055e 0x16c03183e702fe 0x11401c82c11226 0xdf4036802d0a2e) (w 0xa400a80170062 0x1043f14073800e 0xb0403140419226 0x32c41b180410fb2)) (q (w 0x79c07f85e7129a 0x1b40168015000e 0xb040254041802e 0xb9402080c30072) (w 0xb4000802900e6 0x16a014c031000e 0x3201cc0070b56 0x9ec05b4041960a))))) (q (q (q (q (w 0x5fc1b182b707aa 0x1043ec83e702f2 0xb542038081129e 0x28d404c89eb001a) (w 0xe4380873f0b3e 0x1c185831301b6 0x5c1be806d005a 0xc043a44039802a)) (q (w 0x1062d582c11226 0x1f6404c82d5005d 0xad202dc0410e7e 0x18e28b82c119de) (w 0x26400683b5162d 0x62447f859f146a 0x31405f805b07ce 0x1b402280390176))) (q (q (w 0x5c0188007005a 0x16408e4039802a 0x340428013080e 0x2644f584b50032) (w 0x34c066859f146a 0x16c39f87d90e02 0xb400b80070082 0x20f417b87fe8083)) (q (w 0x28f430580df112a 0xf9c0c18245164e 0x145c185804102b6 0xc41be806d000e) (w 0xf9a020c015002e 0x31405f805b0ffe 0xbb417e80410176 0x1b4014803905fe)))) (q (q (q (w 0x5c0188007005a 0x218c0214029802a 0x1c018837d0052 0xa60168017002a) (w 0x19a40258c750fd9 0x32c42d582c11226 0x41a987f10fa2 0xb400b8015000e)) (q (w 0xe613a87d68063 0x1c01e80631031 0x1b41f3817f005a 0xe43eb8015002e) (w 0x1c01880290076 0xb545424029805a 0xc44438874b0176 0x13a4009882902a6))) (q (q (w 0x28d4006805518ca 0x167c3f880290132 0x440d8007184e 0x2922018c01700da) (w 0xd0c2dd860b0166 0x18428f8c3b170a 0xb8441482f500ce 0x56c64b8b450e96)) (q (w 0x43f888250062 0xb414d8015000e 0xc6014801700da 0x113a01cc2f30089) (w 0x207413685831186 0x322401c882f02a6 0x1b401480070622 0xe600a80170062)))))))) (q (q (q (q (q (w 0x1d442c188c318a5 0x4741f683d4807b 0x4c05d80d317f6 0x319416a800d005e) (w 0x12d401e8a350132 0x1c2cf801700da 0x208c1708748805f 0xe8a017c007005e)) (q (w 0x19a400d884b04be 0x11645b08663076e 0xbd422b830f00c2 0x6e03683370ae6) (w 0xdf400d8039005d 0x5400b80290062 0x2d5459b8b488037 0x1fda017c6130c62))) (q (q (w 0xbc33886bb145e 0x16cc2dd86c905ce 0x2d140c18189018a 0x11941f3886303ce) (w 0x1c28b801b02b6 0xdf400b802900da 0x77200dc0150062 0x1e7c246849101b6)) (q (w 0x19c433385eb1142 0x6c1a983591962 0x5c00a803106fa 0xc601d801b805a) (w 0x26402a854b0b25 0x203c01cc59f146a 0x164201dc01b000e 0xbc52186bb15ce)))) (q (q (q (w 0x1194217806101b6 0xf9c0bf837d10c6 0x13a440c82f500da 0x145c51a8099001a) (w 0xc401d802d0b3e 0x5400b80290036 0x5600d87e9000e 0x31c1564017829a)) (q (w 0x1c7200dc26b050e 0x21e414c40238046 0x13ec3c183948053 0x11fc29a836308c6) (w 0x5b427383ed090a 0xb612a837d03b6 0x110c18c83f504f9 0x159c35b82d6805f))) (q (q (w 0x19044448213173e 0x6c37485b50152 0xbc64a86270d4a 0x145c4cd818d031e) (w 0xbd4135872d0e42 0xdf40118adb0e66 0xa42cf82890e4a 0x1c00a814d08ca)) (q (w 0xcc40c689828063 0xfa017c2f5005e 0x189c31688a10d56 0x39c074802f0036) (w 0xb439484650062 0xbd439687210a2e 0x5340118adb0e66 0xa42cf82890e4a))))) (q (q (q (q (w 0xb4c0f18007002a 0x1c9422b84591596 0x6e00380150b3e 0x19402a83e70e51) (w 0x2c5c5588b6f0a96 0x61c39687250e42 0x341da8015029a 0x1c568859f146a)) (q (w 0x1c940a6826b1382 0x1df2011c0150e3e 0xe6c33388a11622 0x4f431f86f507fe) (w 0xbe41a6802986fa 0x4a44898b130e52 0x1c9438f80230e3a 0x540a680070b3e))) (q (q (w 0x230c11e40238036 0xa5a016c4e90b06 0x1dec35d86b30c62 0x118c0a9859109f6) (w 0x154009854b0aa2 0x28d404c8c65001a 0x12d42cf80150e4a 0xb439982f5000e)) (q (w 0x4e00a8007096a 0x18c43718363052d 0x84c2a686bb0d66 0x145c22b84590b26) (w 0x167c00a87250e42 0x341da815b000e 0x1c2cf8a350132 0x1ccc17a80130e52)))) (w 0x6c011801515b6 0x1e00a8727002e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,12415565864),(2,1491011),(3,53),(4,8560118009300832550952),(5,986374639990218804),(6,14631420108),(7,103366375022644),(8,37729248601662889456968688040139439198548542373913),(12,9798992004),(14,794788638750809877383083270169),(15,8449410521610939695156),(16,132504104468532),(18,4169401036213244305413),(20,5192774752053056509001510357901336),(21,1616854395881578575),(25,95118829191208),(26,106115556941876),(27,80274080735272),(28,1974501),(35,574460400068223070638363279400),(36,828760198978109492),(38,12953526324),(39,12013690932),(40,7305658333200229924999),(42,1085493419446059214),(43,170158299258831290346124376510185773178905),(46,846777896961998900),(47,16173940800),(55,59489890207579233004888679977465348112),(56,79723788034088),(58,4169450606049742217295),(59,12416639028),(61,1015894),(63,594277111439177706578390343720),(70,720662262109577357),(72,1026901535856230416),(73,124258908332084),(75,61150653938432733937399144193888419856),(78,1715962174986035298),(79,59485488392382837678799481556271841326),(80,72845824204919051025260680),(82,76171182099803297217781846),(86,106115557187636),(88,1540298698364862486),(90,846777896961876020),(91,12483674284),(92,707147614802567220),(96,846777896022474804),(101,720662261908250676),(103,10000425012),(106,10000310324),(107,90718635196456),(108,16173662248),(112,49183464248426962298819205536252354581),(120,131951059804241),(121,15369510952),(122,15385147569556372815908),(123,16107143280),(129,12282388532),(130,10537312308),(132,8449437548705657290792),(134,12550823988),(135,125905154768936),(139,125905692565556),(140,125905155432500),(143,9261130317296189997108),(144,12953296936),(149,3732404118460760474107254697328692),(152,1080944184649654312),(155,103914923008052),(159,101167351906356),(160,103915527053364),(163,1022418281489924148),(165,876646),(166,835608),(172,12885917760),(174,1603336999258103813),(175,139102986444852),(176,828760199649271860),(177,567611759503734255397161606097245829398557),(178,7516897344),(180,1153027619828146228),(183,12282028084),(184,869298094122106932),(186,869298094121984052),(189,100616321081396),(190,1085464827512627252),(197,95669055627316),(200,1949907),(201,15385435828521437896805),(202,106113879220276),(203,100617059360808),(204,96218475716648),(206,100616522227752),(207,10331005444217588883464),(209,15570837556),(210,1044961019980455988),(212,1035927981732978729),(213,1035923583015108649),(214,869295345074602036),(215,574473698252265859756737200168),(216,8560320698773867495464),(217,360326454774513672),(218,103366442246196),(219,106115154108468),(222,8117450199125244149812),(223,5497490060420220895249),(225,6789194543930004275240),(227,17247813696),(228,8560118003803140194344),(229,1080992019110461481),(230,8560118009300698333224),(232,8892375604550803234868),(233,869298644212678696),(236,1031425481684066356),(239,1130504672546816052),(240,106115557081140),(242,1032497608775615191960785420328),(246,63145470000283397004500115044417675293),(247,1657386790648389669),(248,55617081744406991669878824),(250,8437762201606905936544709327659030),(251,70126147029240944149037108),(253,132506721984564),(257,8560320677882342178868),(259,15089999660526313381934),(260,1015904),(262,1134989028707237940),(263,9335079428127294914612),(265,7261379967809664439706084396597314),(266,76170812957718852141391897),(275,356564514415480563283744292929),(279,1000349247404609903721594560550),(291,106114751782952),(292,97318524297256),(293,8892375604548789968948),(295,7564011834922329342097),(296,869296994543583272),(300,2292174755704676234238833057022001),(302,106114751537192),(311,34155954870277359087591444),(312,1130506872912248884),(313,77380476696671216616276140),(315,31133049948863736691630088),(326,15638241320),(328,12416639016),(332,16174743592),(334,15385327720139343044668),(339,574473698252265853157117050920),(341,47152719159951254941605912),(350,119998505633616957727252489),(354,140752857792552),(359,13245271212161403379789),(362,14832746653),(365,17181843628),(366,132504104656948),(375,20771479608898340437385978775421034521),(376,562985691509088278),(380,132506789093553),(386,4612149939222625091606),(387,4169450593402942357552),(390,5571132905584802865160),(406,2924887),(450,463918594066161671),(453,72543150028157623897014408),(465,15053020595190753755202),(489,11806479192864413949969),(495,131955422757063),(523,864776898751414333),(535,2535578530158825217404027535540232),(536,279807093676109723846278717476),(548,168797668150216573936684183444274720972806),(565,15436906723),(585,1860127390505295910),(595,1015832),(609,1035890043883544624),(622,563012082002829357),(624,4612194980717128065053),(629,573053119504604507091904273447778280218646),(728,8412152194057900466201),(730,1603350193599430733),(733,1823994134176776196),(737,137454121574547),(744,4612122911576070422557),(748,13577312604387119865903),(756,3514649),(757,3547417),(777,3547433),(781,14499618272979467206722),(783,1842030525603495980),(798,3547447),(800,14942340130748496445506),(801,208915598762076),(812,3547457),(827,14610298737421724516418),(846,3514721),(872,3481969),(897,1135039063399170237),(906,14942159953224739758086),(929,13577366650332836798481),(943,138003474841748),(955,4612194980717128286268),(956,12953510038),(957,1612349146651181143),(958,1612349146651205719),(975,153934379556886),(988,2924897),(1013,15385147566807594008612),(1017,436899746759081992),(1048,1481753004465725469),(1054,3416421),(1056,3383639),(1061,3416445),(1063,3481897),(1065,3210102802479491235860),(1067,193522435891277),(1081,2941271),(1091,4612194980717195272240),(1092,262470492037476332793191841836),(1096,3579082725447514112020),(1100,7637744768020833730696),(1104,3383655),(1118,3449161),(1120,436899746759098376),(1123,3911142138673910874178),(1125,1540287703248683030),(1127,1477242804882317329),(1134,8855464076159572877366),(1137,193521630584924),(1144,175933739245628),(1148,34155733387751284634075144),(1151,1787965337157812228),(1157,1711471770639220828),(1166,12101573072442370629657),(1168,3800421130838347137049),(1169,2951794317512816099336),(1170,1477242806694625348),(1172,3984951637364395507720),(1177,4169450602750603296816),(1178,508960090381402120),(1179,141302546006116),(1182,1794205),(1185,3984951637365066612804),(1188,34156213174254881468710950),(1190,3481929),(1193,2398346971950914674710),(1197,3579082725447514095624),(1210,3579082717203525869585),(1218,131948912369735),(1233,1135012671898640540),(1236,3800421130838347161622),(1263,3023129),(1265,1445703312832929799),(1267,140754267545775),(1281,153933305790481),(1293,4169401060402500149270),(1299,360326454774513681),(1302,15385147566807593812028),(1304,19949194611138482535448580),(1315,194066553970710),(1319,2072817),(1324,1612350795918622799),(1326,15385147562958698979373),(1338,1771072099553237975048),(1340,13577366650332836921392),(1344,14020088508101261893661),(1350,1711436585126035547),(1355,16175112376),(1368,2048193),(1371,1603340847884836900),(1381,17181843631),(1383,17181843663),(1389,253),(1414,125358017388679),(1419,14610298741270619193410),(1432,1477237308465479748),(1434,8449347462419258081413),(1450,10920927390935567114248),(1451,1585447395251560456),(1456,15089828501747556081668),(1463,14647106643980540108804),(1465,5756059726129482072092),(1470,1711436585125814331),(1471,8322023448),(1517,13614192578987347722262),(1518,1261055728110739476),(1519,1873554075674099734),(1525,37783101282035265012547652),(1530,13208377720165357772847),(1531,122113314206249757130022941),(1532,16778911919),(1544,1135007721545826428),(1546,1585329197751697425),(1573,113810192122001),(1607,13208332683068834242601),(1608,463918594066292761),(1613,122113314174702019078856733),(1616,1441187618577834025),(1621,53171412006152339592386521244270780445),(1633,8458787409691577069869785894125590),(1634,71115989949248703876587916558055432221),(1635,128452537753131901211975688),(1636,202326246514785),(1646,1010196854899879905402200621122),(1653,124831036734132739109339158),(1655,3062953369014947012484956334268424),(1662,1585335795895246877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x942009c197055d 0x10fc66e4015848e 0x187c4448a8d002f 0xac40ec8c108037) (w 0x1e7a011c0070206 0x1104662402d81c2 0x3945ee88910bd2 0xabc0ce820c805f)) (q (w 0x1c00181030212 0x5fc02981c88063 0xdf449081b30077 0x20a454b883307fa) (w 0xc08788190002 0x1f3c00380e5051a 0xc6399807b0062 0x1ec10a80770045))) (q (q (w 0x1c01880010e66 0x1c00182c48047 0x8e56d80228063 0x2cd201ec0070171) (w 0x9da01fc0070232 0x1061ff806b0472 0x122021c3df00a1 0x42022c04f019e)) (q (w 0x154c0e840118162 0x11600380448097 0x1034450809f0af1 0x214c2f0853f0a86) (w 0xbc414d800517ba 0x14617d837d01ca 0x212c42088bd0021 0x33f434b86950d32)))) (q (q (q (w 0xf4a008c37d08ae 0x7a00ec239003a 0x28c200fc007020a 0x174453a80250702) (w 0x1661fe826f11f2 0x11fa02dc00701b1 0x7dc0a3836b0e06 0x18600380230ae6)) (q (w 0x268c2e88223035d 0x184082874500c7 0x80c02d880b07fa 0x15cc0878003051a) (w 0x200419b80010046 0x12c00f4067800e 0x15200fc007096a 0x62c56789e70a96))) (q (q (w 0x1c2cf893d003e 0x14ec1f687f2803f 0x139c125825b06c6 0x1c1c025c2db000e) (w 0x1d1420b844312ea 0xcdc25a859f003e 0x8ec02c40558046 0x61c03680551016)) (q (w 0x1f04402880100ce 0x1c9400280010046 0x16602f8055800e 0x2b40f08247008d) (w 0x69400c8203008f 0xc14680450faa 0x9ca02fc007021e 0x45c0b88271021a))))) (q (q (q (q (w 0x1340828195006a 0xb201ac0070b42 0x256c35085eb0c26 0xd43a2844319fa) (w 0x61c036880107fa 0x1f0440287d51016 0x1c9402a805900be 0x14000802308da)) (q (w 0x18c389402d800e 0x1cc403083fd020a 0x8c2b987270532 0xa3408782030002) (w 0x15600383370006 0x17a40d7865711e1 0x2ec08280f91346 0x15cc072805b00c2))) (q (q (w 0xb9401680010046 0xcdc087820300aa 0x1660038003051a 0x1cf40d8846300ad) (w 0x1f34082841f07fa 0x1f0c1be805b00c2 0x80c02a80590f8e 0x8c0878003051a)) (q (w 0x1c000802d000a 0x26c0d4804280ab 0x4e4000808d1132 0xdf44d440438116) (w 0xed4021800c80b3 0x24f401e8019162e 0x1c4c01f8b6f020a 0x23e42e8805300ca)))) (q (q (q (w 0xe4398823b07fa 0x10402c86f501b6 0x1cac393837d030e 0xb400280230e5a) (w 0x3600380550002 0xe601680551922 0x7c3208c9b0e95 0x17ac32b86a110ae)) (q (w 0x116407e84570bd2 0xe40a5881100da 0x15400080050046 0xfe016800d01ca) (w 0x117c00b8207060d 0x29d42ba81810087 0x1b450d895308b2 0x52c413823b1022))) (q (q (w 0x34072803f0072 0x401680050046 0xe638e800d80aa 0x110c00e804b0dfd) (w 0x167c3e1801f0e7a 0x8c23684b500da 0x1f1c02a802d000a 0x7601c8001001a)) (q (w 0x940d98b61002d 0x9bc1fe84591182 0x5e11d806d06fa 0x15401680050046) (w 0xe400087c70f92 0x1f0c006801d0f9a 0x9c1cc400d801a 0x199c30480650372)))))) (q (q (q (q (q (w 0x12d40d1871e803b 0x1c7a00fc007001a 0x1a5460a402581e6 0x5a424984430dea) (w 0x13401a85a10e26 0x1cc401281870e3e 0xb4011814d003e 0x1f6a00fc007001a)) (q (w 0x12d402d8c9103f6 0xb400f800d0002 0x3cc3f04025800e 0x248401d8922804f) (w 0x341be802707fa 0x2ec016801f01ca 0xc012820300c2 0x71c003810f051a))) (q (q (w 0x7a013c00d0062 0xc6013802d1922 0xd43a58a4719f9 0x9c01888270fb6) (w 0x8c00f80e5004a 0x7e006802d0002 0x69400c80470fad 0xc14680450406)) (q (w 0x1c9a012c007021e 0x7c012802d1922 0x400f8811001a 0x1eec0268a96803f) (w 0x96003800d003e 0xd448e88310e79 0x943e6837d01e6 0x43e3802d0046)))) (q (q (q (w 0x3400f87bb0e3a 0x62006c01f0f86 0x54c186401f82de 0x3b400f4023827e) (w 0x1c03b81030562 0x1dc08181d9003f 0x5ea006c007001a 0x8e00380770046)) (q (w 0x9600381690e21 0x172013c0070091 0x1c026402d800e 0xd600380c08063) (w 0x33a01cc0070209 0x1c06a403b800e 0x116003804e807f 0x432023c0070205))) (q (q (w 0x1c09b4049800e 0x13600381408097 0x782007c007001d 0x1c08f404f800e) (w 0x16e00382dc80ab 0x16c202ec00702bd 0x1c0b0405f800e 0x18e003816e80c3)) (q (w 0x5d2032c0070169 0x1c0bd4067800e 0x1ce003817c80d7 0x2dca03cc0070345) (w 0x1c0cf407d800e 0x20e00381ac8103 0x6da042c0070369 0x1c0954087800e))))) (q (q (q (q (w 0x23600381de8117 0x1da047c00703f5 0x1c0104077800e 0x25600381688043) (w 0x58a04cc0070195 0x1c049409b800e 0xe00380028127 0x9c204fc007041d)) (q (w 0x1c06b40a3800e 0xce0038032814f 0x74a054c0070379 0x1c00540ab800e) (w 0x1e00381e48017 0x62056c9a30355 0x62032c08500ca 0x9a01dc03b007e))) (q (q (w 0xd2059c03f014e 0xfe00c803f014e 0xfa05ac0a70031 0x1ee442b403f810a) (w 0x92400440858b6a 0xabc05680648013 0x1dc023800100c6 0x10dc0c8842080c7)) (q (w 0x2cc423084fb06c6 0x228445e869d0efa 0xff432786530cae 0x1c541fc802e80cb) (w 0x7b2056cbf71956 0x1ae432c884b0d3a 0x21410986bb0d66 0x119422c84e108ae)))) (q (q (q (w 0x6402a85c28173 0xa44023801280ab 0x15601d80548027 0x18402a819d055d) (w 0x4c14880470166 0xbc4f1844880ab 0x110422f84591956 0x8ac275402f88ae)) (q (w 0x13443bb84dd1266 0x2ce471869907fa 0x2f63a189df1405 0x108405fcbf905a9) (w 0xcc2aa8049016e 0xc0518035005a 0x23405f80a88183 0x1b343a1806e817f))) (q (q (w 0x3d433486830d66 0xb9402680bf02a6 0x2fac38983630182 0x1194392837d09c2) (w 0x1ccc39480010e56 0x1c9c1fe871d15b6 0x3400182990e62 0x1bc01c82aa80df)) (q (w 0x1cc456d87330e4e 0x3439480030532 0x640cc800880df 0x11401980a7016e) (w 0x7cc05b40098092 0xa9c0e481cd0332 0x22c0248009006a 0x2242004c0030002))))))) (q (q (q (q (q (q (w 0x10a017c0e5005e 0x92405b404384b2 0xd40e1804903e6 0x62013c003004e) (w 0x2c09c807f0132 0x29c03280ad0ea2 0xe144178823004e 0x14c002845708b2)) (q (w 0x1c44490817f0366 0x4414837d144e 0xff43e7807b01ca 0x1bc001829901ee) (w 0xbc3a8400b801a 0x1ec00580bb0072 0xff400287cf105e 0xc037829901ee))) (q (q (w 0x302005c20915b6 0xc01f824f161a 0xbe00681390072 0x19dc10988730579) (w 0x39422b8459085e 0x20ac23280851016 0x140008821104e 0xd8c113403f801a)) (q (w 0x201440180c1005e 0x19600680390002 0xf462580370715 0x296201ec1390072) (w 0x36c17882590056 0x8fc3838089007a 0x1ddc18384390446 0x21403282e5009a)))) (q (q (q (w 0x201405284d108ca 0x1419b8803100e 0xfc1fe80010ae6 0xc03782990016) (w 0x1fc05a402b801a 0x2443858053004e 0x248451381b302fe 0xa6440d837d127a)) (q (w 0x3941fe80010006 0x2ca01ec00d0222 0x10e26882f10086 0x10c2608bdb1991) (w 0xdf40428921031a 0xc14c800508ca 0x2c072845708b2 0x964183404380de))) (q (q (w 0x2cc017843f05ca 0x2f402188250e1a 0xff4000803d09a2 0x140018299007e) (w 0x394178845708b2 0xf6037800b0056 0x207440d80110e91 0x10c3a54065801a)) (q (w 0x14000806509c2 0x10e03780e50016 0xac02180390079 0xc14c806f007e) (w 0x102c5ef402b8016 0x10dc0a9842101ea 0xb940268777017e 0xd8c1b38b610182))))) (q (q (q (q (w 0x115c03a8beb0746 0x21401c87c106fa 0x237427084650e7a 0x1f243e287c70f9a) (w 0x1bc00280010056 0x3400580030532 0x1dec16788c68057 0x92411084fb060a)) (q (w 0xbc172804d0112 0x134403a84651026 0x44088299102e 0xbe0068003101e) (w 0xdc0a980bb004d 0x212c00380f500a2 0xbc3a382fb03ea 0x2484384817f031a))) (q (q (w 0x2004072837d017a 0x1f0c408880f1026 0x14000802b102e 0x2c001829900de) (w 0xcdc02a4007801a 0x34003800108d6 0x2e0198272800f 0x297436885d90135)) (q (w 0x110c49986970d36 0x2a0404d402799fa 0x54c01a402b9096 0xa74054402f85ca) (w 0xce05d84370226 0xcc3f5802f0afd 0xbe05d884b09a2 0x2ada019c00702b1)))) (q (q (q (w 0x102c0a988cb065a 0x1f6c3ec84210152 0x3400380030002 0xf60348934806f) (w 0x1b2c55b81ef012d 0x242ac8ceb0d4a 0x11401e87010262 0xdc21b808b0a9e)) (q (w 0x19dc3118b6f0e3e 0xd8c1b283670c36 0xdf403a845717d6 0x1f743e880390faa) (w 0xff400087db08ca 0x1eec01987d909a2 0xc14c87e10fae 0x1c7a004c00d000e))) (q (q (w 0xd9c33b8b6f0022 0x1d422b8beb06ca 0x2439f87d506fa 0x1f743e8803309a2) (w 0x1f6c3dd87d908ca 0xc14c87e10002 0x15400680070fae 0x26006800108d6)) (q (w 0x1a5401588a117e9 0xae2218cfd0d2e 0xc02e841d013d 0x22019c00d0012) (w 0x12400540378242 0xc01680350146 0x22005c0090b42 0x3c4513402d9562)))))) (q (q (q (q (q (w 0x261404a80e50e1e 0x1cc4413881702ca 0xa6400080070f9a 0xd600485a10006) (w 0x1d2440d80e50021 0x1f14411880f1006 0x14000881d0e52 0xe600680370066)) (q (w 0x10640498015068d 0x1684000846b0016 0x5600680090006 0x110c00a82e50eed) (w 0xdc0038b7f0e26 0x19a46618666802b 0x2341b18153124a 0x15341be80030842))) (q (q (w 0xdf41fe8a26807f 0x2034414802501ca 0x242d080010f9e 0xe400a80330006) (w 0x201c0158744804b 0xfa015c4650f82 0x25455886f7037e 0xdc00485a10006)) (q (w 0x1bda01fc37d07fa 0xfc21b8095007a 0xdc00485a10006 0x212c321403d86fa) (w 0x110c67e80110d2e 0x15c03e4011807a 0xdf400880db01ca 0x1400384650056)))) (q (q (q (w 0x1e00a83fd006e 0x1c0a580270e95 0x41fe802509a2 0x19a2003c039006e) (w 0x1a44678923005e 0x563af802c8023 0xd8c00880950e11 0xdc3a385a11286)) (q (w 0xdf4232872701ca 0x204400180091002 0xcc40c84d10002 0x24a434182bc8023) (w 0x541728363145a 0x561be84650016 0x242d08003068d 0x13c02581f0804b))) (q (q (w 0x9601d8071004a 0x1004384825d002a 0x204c03a86770022 0xc40080011022) (w 0x10dc26880090e4e 0xdc3a38445087a 0x33aa008c0331032 0x199c1b180bb0ebe)) (q (w 0x1a446789431246 0x561be84650802 0x210400580b11215 0x19a4333841d1096) (w 0x242d088cf002a 0x15f200ac4d106fa 0xb42b1808d013a 0x1194001800b05ca))))) (q (q (q (q (w 0x54384825d004a 0x206407284d10022 0x1f0c40887271002 0x40198039000e) (w 0xd400280090006 0x20c05780188007 0x1de404380ab00ce 0xc00480470026)) (q (w 0xc006805e8007 0x4e403980a0800f 0x2b2c0304009927a 0x2e03b80470b3e) (w 0xa008cadb00c6 0x8bc0dd40139942 0x184c00e85bb00a6 0x3a407380090c7a))) (q (q (w 0x16437a86bb1142 0x1c940208c8f06fa 0x1c74000872b030e 0x1c84394872d0e4e) (w 0x1c92004c00d0006 0x1c4c000872b0172 0x1ccc00487290e4e 0x440068721149e)) (q (w 0x2222004c003066e 0x1a845aa8b570026 0x17ac427894d0cae 0x52c40d85e70bd2) (w 0x1e7c22c82f108ae 0x17c03680e51922 0x572009c00d0006 0x84c47f86b3107a)))) (q (q (q (w 0x115c06f80e30cee 0x11942178459010a 0x4c3e487c50f8e 0x1b402f8001042a) (w 0x340018a4f000a 0x20446488800802b 0x543e180010033 0xcdc00880030012)) (q (w 0xa439240098006 0x534393871f0042 0xc00487290b3e 0x32443ed4011801a) (w 0x13a00ac0030f76 0xc417c83471596 0x42cf8015011e 0x32440b2401d800e))) (q (q (w 0x743e180011022 0x2600180090022 0x2c001805b00c5 0x17a004c009149e) (w 0x2e00680031922 0x209a008c0090e61 0x205c008800b0002 0x33bc158400b8012)) (q (w 0x1dc56d88271066 0x20843fc805f0002 0x1cc403687cd008e 0xc00488170016) (w 0x17c4004009801a 0x852005c003001a 0x129c000800b15b6 0x179c040400b8006)))))))) (q (q (q (q (w 0x824001806d198e 0x1dc0e58561126e 0x145c00584a70002 0x2e001800d0012) (w 0x13f427f8b7d0035 0x221c4a481571096 0x11940c384310d9a 0x1c7439584d114f2)) (q (w 0x1c8411d87290e5a 0x46006800307fa 0x10c40a9806b0555 0x1cac00884d107fa) (w 0x2c00087290e4e 0x4600680030012 0x130c00980170f8d 0xc002823b00be))) (q (q (w 0x643e14005801a 0x160018001000a 0x1b4002802300c5 0xcdc00585730022) (w 0x1600180090476 0x1c9400280070fad 0x145c0e58078800f 0x1c005c0010012)) (q (w 0x1c7a003c003001a 0x1c0028001002a 0x19a40c9806a8023 0x7c48e873f001e) (w 0x1f8c38f837d05de 0x243eb801115b6 0x1f743ec87d1000e 0xc00280010fb6)))) (w 0xc006800b001a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h95 h106 h108 h122 h123 h124 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u124 (R u108 (R u106 Z2252 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2261 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2265 106) 108) 124)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4124 u107 107) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1111 85),(R u36 Z2030 36),Z3500⟩,⟨Z288,Z1288,(R Z2591 u122 122),Z3716⟩,⟨(R (R Z640 u5 5) u15 15),Z1520,(R Z2830 u63 63),Z3903⟩,⟨Z941,(R u36 Z1775 36),Z3204,Z4008⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1180 u95 95),(R (R u106 Z2168 106) u122 122),Z3545⟩,⟨Z404,(R (R Z1363 u28 28) u59 59),(R Z2641 u123 123),Z3764⟩,⟨Z705,Z1545,(R Z2882 u52 52),(R Z3926 u76 76)⟩,⟨Z972,(R u37 Z1875 37),(R u127 (R u124 Z3297 124) 127),Z4030⟩⟩,⟨⟨(R u1 Z102 1),Z1203,Z2344,Z3594⟩,⟨Z470,(R u124 Z1427 124),(R u37 (R u21 Z2716 21) 37),Z3820⟩,⟨Z830,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u57 Z2925 57),Z3947⟩,⟨Z1017,(R u37 Z1911 37),Z3328,(R Z4055 u107 107)⟩⟩,⟨⟨Z155,Z1227,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3639⟩,⟨Z520,(R u85 Z1493 85),Z2776,Z3866⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z3988⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z3432,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4128 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R (R Z2058 u100 100) u112 112),Z3508⟩,⟨(R u79 Z334 79),(R (R Z1312 u28 28) u58 58),Z2607,Z3722⟩,⟨(R u79 Z647 79),Z1530,Z2839,(R Z3909 u112 112)⟩,⟨Z946,Z1810,(R Z3209 u122 122),Z4014⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1190,(R (R Z2194 u44 44) u59 59),Z3564⟩,⟨(R u1 Z411 1),(R Z1367 u59 59),(R Z2646 u123 123),Z3778⟩,⟨Z720,Z1550,Z2886,(R Z3932 u76 76)⟩,⟨Z984,(R u101 Z1891 101),Z3305,Z4036⟩⟩,⟨⟨(R u65 Z118 65),Z1214,(R Z2354 u42 42),Z3610⟩,⟨(R Z484 u42 42),(R u124 Z1438 124),(R u101 (R u85 Z2742 85) 101),Z3825⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1655 u95 95),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩,⟨Z1039,(R u101 Z1934 101),Z3337,Z4059⟩⟩,⟨⟨(R u36 Z159 36),Z1235,(R u121 Z2516 121),Z3653⟩,⟨Z532,Z1503,Z2793,Z3875⟩,⟨Z920,(R Z1737 u42 42),(R u127 (R u121 Z3132 121) 127),Z3992⟩,⟨(R u21 Z1079 21),(R u101 Z2000 101),Z3437,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4134 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1141 21),(R u121 (R u106 Z2096 106) 121),Z3514⟩,⟨(R u79 Z346 79),(R Z1336 u122 122),(R (R Z2618 u52 52) u59 59),Z3752⟩,⟨Z671,Z1537,(R u127 Z2850 127),Z3916⟩,⟨Z957,(R u36 Z1822 36),(R u127 (R (R Z3259 u95 95) u123 123) 127),Z4020⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4159,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1195,(R u47 (R u37 Z2291 37) 47),Z3570⟩,⟨(R u65 Z443 65),(R (R Z1390 u95 95) u123 123),(R u124 Z2678 124),Z3784⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1558,Z2900,(R Z3936 u76 76)⟩,⟨Z989,(R u101 Z1898 101),Z3319,Z4042⟩⟩,⟨⟨Z139,Z1219,(R u106 Z2373 106),Z3615⟩,⟨Z502,(R u21 Z1452 21),Z2764,Z3829⟩,⟨(R u85 (R u65 Z875 65) 85),Z1659,(R u121 Z2942 121),Z3959⟩,⟨(R u21 Z1049 21),(R u101 Z1939 101),Z3378,Z4065⟩⟩,⟨⟨Z173,(R u57 Z1248 57),(R (R Z2562 u52 52) u58 58),Z3660⟩,⟨(R (R Z562 u76 76) u107 107),Z1511,Z2798,Z3879⟩,⟨Z924,(R u106 Z1758 106),(R u121 Z3150 121),(R Z4000 u112 112)⟩,⟨(R u85 Z1103 85),(R u36 Z2017 36),Z3447,Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4139 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),(R u108 (R u106 Z2147 106) 108),Z3521⟩,⟨Z400,(R Z1340 u122 122),Z2627,Z3760⟩,⟨Z698,Z1541,Z2863,(R Z3922 u76 76)⟩,⟨Z968,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u127 (R u124 Z3291 124) 127),Z4026⟩⟩,⟨⟨Z88,Z1199,Z2332,Z3577⟩,⟨Z455,Z1421,(R u124 Z2688 124),Z3791⟩,⟨(R u79 Z805 79),Z1608,Z2910,Z3943⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1907 37),Z3323,Z4048⟩⟩,⟨⟨Z149,Z1223,(R u47 Z2387 47),Z3619⟩,⟨(R Z506 u76 76),(R u85 Z1478 85),Z2768,Z3833⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),(R u124 (R u108 Z3095 108) 124),Z3984⟩,⟨(R u85 Z1061 85),(R u47 (R u37 Z1960 37) 47),Z3412,Z4071⟩⟩,⟨⟨Z284,(R u121 Z1271 121),Z2583,Z3666⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1515,Z2804,Z3899⟩,⟨Z929,(R u36 Z1771 36),(R (R Z3180 u58 58) u64 64),Z4004⟩,⟨(R u85 Z1107 85),Z2025,Z3488,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4125 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),Z2031,Z3501⟩,⟨Z293,Z1305,(R Z2592 u122 122),Z3718⟩,⟨(R (R Z642 u5 5) u15 15),Z1521,(R Z2832 u63 63),Z3904⟩,⟨Z943,Z1782,(R Z3205 u122 122),Z4009⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4146,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,(R u47 Z2181 47),Z3546⟩,⟨Z405,(R (R Z1364 u28 28) u59 59),(R Z2642 u123 123),Z3773⟩,⟨Z706,Z1546,(R Z2883 u64 64),(R Z3927 u76 76)⟩,⟨Z980,(R u37 (R Z1888 u5 5) 37),(R u127 Z3299 127),Z4032⟩⟩,⟨⟨(R u1 Z103 1),Z1205,Z2345,Z3598⟩,⟨Z471,(R u124 Z1429 124),(R u37 (R u21 Z2719 21) 37),Z3821⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u57 Z2926 57),Z3948⟩,⟨Z1036,(R u37 Z1913 37),Z3331,(R Z4056 u112 112)⟩⟩,⟨⟨(R u36 Z156 36),Z1228,Z2488,Z3641⟩,⟨Z521,(R Z1496 u95 95),Z2790,Z3868⟩,⟨Z904,Z1712,Z3105,Z3989⟩,⟨Z1076,(R u101 Z1988 101),Z3433,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4129 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),Z2064,Z3509⟩,⟨(R u79 Z335 79),(R (R Z1314 u28 28) u58 58),Z2613,Z3724⟩,⟨(R u79 Z648 79),Z1532,(R u127 Z2840 127),Z3910⟩,⟨Z953,(R (R Z1813 u100 100) u107 107),(R Z3210 u122 122),Z4017⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4154,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1191,Z2276,Z3566⟩,⟨(R u1 Z417 1),Z1375,Z2674,Z3780⟩,⟨Z721,Z1551,Z2887,(R Z3933 u76 76)⟩,⟨Z985,(R u101 Z1894 101),(R u124 Z3308 124),Z4037⟩⟩,⟨⟨(R u65 Z128 65),Z1216,(R u106 Z2361 106),Z3612⟩,⟨Z491,(R Z1441 u76 76),(R u101 (R u85 Z2745 85) 101),Z3826⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1656 u95 95),(R u121 Z2939 121),Z3954⟩,⟨Z1040,(R u101 Z1935 101),Z3339,Z4060⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1239 57),Z2537,Z3654⟩,⟨(R Z538 u15 15),Z1504,Z2794,Z3876⟩,⟨Z921,(R u106 Z1755 106),(R u121 Z3138 121),(R Z3997 u107 107)⟩,⟨(R u21 Z1080 21),(R Z2009 u111 111),Z3439,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4135 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),(R u121 (R u106 Z2100 106) 121),Z3515⟩,⟨(R Z378 u16 16),(R Z1337 u122 122),(R (R Z2619 u52 52) u59 59),Z3756⟩,⟨Z690,Z1538,(R u127 Z2852 127),(R Z3918 u76 76)⟩,⟨Z959,(R u36 Z1831 36),(R u127 (R (R (R Z3260 u95 95) u111 111) u123 123) 127),Z4021⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4163,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1196,(R u37 Z2296 37),Z3572⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),(R u124 Z2682 124),Z3786⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R Z1577 u15 15) u63 63),Z2906,(R Z3938 u76 76)⟩,⟨Z1001,(R u101 (R Z1904 u69 69) 101),Z3320,Z4043⟩⟩,⟨⟨Z141,Z1220,(R u106 Z2374 106),Z3616⟩,⟨(R u106 Z503 106),(R u21 Z1461 21),Z2765,Z3830⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z3981⟩,⟨(R u21 Z1053 21),(R u101 Z1941 101),Z3395,Z4066⟩⟩,⟨⟨Z179,(R u57 Z1251 57),(R (R Z2563 u52 52) u58 58),Z3661⟩,⟨Z567,Z1512,Z2800,Z3881⟩,⟨Z925,(R Z1761 u100 100),Z3158,Z4001⟩,⟨(R u85 Z1104 85),Z2019,Z3452,Z4090⟩⟩⟩,⟨⟨⟨⟨Z35,Z4141,Z35,Z35⟩,(R u85 Z1159 85),(R u108 (R u106 Z2154 106) 108),Z3522⟩,⟨Z401,Z1341,Z2630,Z3761⟩,⟨Z700,Z1542,Z2875,(R Z3923 u76 76)⟩,⟨Z969,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u127 Z3292 127),Z4027⟩⟩,⟨⟨(R u1 Z91 1),Z1200,Z2333,Z3578⟩,⟨Z459,Z1422,(R u124 Z2691 124),Z3792⟩,⟨(R u79 Z806 79),(R (R Z1627 u16 16) u28 28),Z2911,Z3944⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1908 37),Z3325,Z4050⟩⟩,⟨⟨(R u36 Z150 36),Z1224,(R (R u47 (R Z2406 u15 15) 47) u63 63),Z3620⟩,⟨Z512,(R u85 Z1481 85),Z2770,Z3835⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),(R u124 Z3096 124),Z3985⟩,⟨(R u85 Z1062 85),(R u47 (R u37 Z1969 37) 47),Z3415,Z4072⟩⟩,⟨⟨Z285,(R u121 Z1274 121),Z2586,Z3668⟩,⟨(R (R Z589 u28 28) u44 44),Z1516,Z2806,Z3900⟩,⟨Z930,(R u36 Z1772 36),(R (R Z3181 u58 58) u64 64),Z4005⟩,⟨(R u85 Z1108 85),Z2026,Z3491,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4126 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1128,Z2047,Z3505⟩,⟨(R u79 Z331 79),(R (R Z1310 u28 28) u58 58),(R Z2593 u122 122),Z3719⟩,⟨(R (R Z644 u5 5) u15 15),Z1527,(R u127 Z2837 127),Z3905⟩,⟨Z944,Z1785,(R Z3206 u122 122),Z4010⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1187,(R u47 Z2183 47),Z3547⟩,⟨Z406,(R (R Z1365 u28 28) u59 59),(R Z2644 u123 123),Z3775⟩,⟨Z718,Z1548,(R (R Z2884 u52 52) u64 64),(R (R Z3930 u76 76) u107 107)⟩,⟨Z982,(R u101 Z1889 101),(R u124 Z3301 124),Z4034⟩⟩,⟨⟨(R u1 Z104 1),Z1206,Z2349,Z3608⟩,⟨Z473,(R u124 Z1433 124),(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1653 u95 95),(R u57 Z2927 57),(R Z3951 u107 107)⟩,⟨Z1037,Z1931,Z3333,Z4057⟩⟩,⟨⟨(R u36 Z157 36),Z1230,(R u57 Z2490 57),Z3651⟩,⟨Z522,Z1500,Z2791,Z3873⟩,⟨Z906,(R u36 Z1724 36),(R u57 Z3111 57),Z3990⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),Z3434,(R Z4083 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4131 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),(R u57 Z2076 57),Z3510⟩,⟨(R u79 Z343 79),Z1328,(R (R Z2615 u52 52) u59 59),Z3745⟩,⟨Z651,Z1533,(R u127 Z2841 127),Z3911⟩,⟨Z954,(R (R Z1815 u100 100) u107 107),(R u127 Z3239 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4155,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1192,(R u47 (R u37 Z2278 37) 47),Z3568⟩,⟨Z429,Z1381,(R u124 Z2675 124),Z3782⟩,⟨Z723,Z1552,Z2889,(R Z3934 u76 76)⟩,⟨Z986,(R u101 Z1895 101),Z3317,(R Z4040 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),Z1217,(R u106 Z2362 106),Z3613⟩,⟨(R u106 Z492 106),Z1447,(R u101 (R u85 Z2746 85) 101),Z3827⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1657 u95 95),(R u121 Z2940 121),Z3955⟩,⟨Z1041,(R u101 Z1937 101),Z3341,Z4061⟩⟩,⟨⟨(R u36 Z161 36),(R u57 Z1242 57),Z2541,Z3656⟩,⟨(R u79 Z550 79),Z1507,Z2795,Z3877⟩,⟨Z922,(R u106 Z1756 106),(R u127 (R u121 Z3143 121) 127),(R Z3998 u107 107)⟩,⟨(R u21 Z1081 21),Z2011,Z3445,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4136 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1143 21),(R u121 Z2109 121),Z3517⟩,⟨Z382,(R Z1338 u122 122),(R Z2620 u59 59),Z3758⟩,⟨(R Z694 u16 16),Z1539,Z2855,(R Z3920 u76 76)⟩,⟨Z962,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u127 (R (R (R Z3262 u95 95) u111 111) u123 123) 127),(R Z4024 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),Z1197,(R Z2325 u111 111),Z3574⟩,⟨(R u65 Z449 65),(R (R Z1392 u95 95) u123 123),(R u124 Z2684 124),Z3787⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R (R Z1579 u15 15) u63 63),Z2907,Z3941⟩,⟨(R Z1010 u28 28),Z1905,Z3321,Z4044⟩⟩,⟨⟨Z146,Z1221,(R Z2379 u112 112),Z3617⟩,⟨(R u106 Z504 106),(R u21 Z1467 21),Z2766,Z3831⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),Z3982⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1957,Z3397,(R Z4069 u107 107)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u121 Z1265 121),(R (R Z2565 u52 52) u58 58),Z3663⟩,⟨(R (R Z586 u16 16) u28 28),Z1513,Z2802,(R Z3895 u76 76)⟩,⟨Z927,Z1765,Z3178,Z4002⟩,⟨(R u85 Z1105 85),(R u36 Z2022 36),Z3456,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4142,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1168 85),(R u108 (R u106 Z2156 106) 108),Z3524⟩,⟨Z402,Z1352,Z2636,Z3762⟩,⟨Z701,Z1543,(R (R Z2880 u52 52) u64 64),(R Z3924 u76 76)⟩,⟨Z970,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u127 Z3294 127),Z4028⟩⟩,⟨⟨(R u1 Z92 1),Z1201,Z2339,Z3579⟩,⟨Z460,(R u124 Z1424 124),(R Z2696 u100 100),Z3810⟩,⟨(R u79 Z811 79),(R (R Z1628 u28 28) u64 64),(R u57 Z2923 57),Z3945⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1909 37),Z3326,Z4051⟩⟩,⟨⟨(R u36 Z151 36),Z1225,(R (R u47 (R Z2408 u15 15) 47) u63 63),Z3632⟩,⟨Z515,(R u85 Z1482 85),Z2771,Z3854⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),(R u124 (R u108 Z3097 108) 124),Z3986⟩,⟨(R u85 Z1066 85),(R u47 (R u37 Z1972 37) 47),Z3417,Z4073⟩⟩,⟨⟨Z286,(R u121 Z1277 121),(R Z2588 u122 122),Z3670⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1518,Z2812,Z3901⟩,⟨Z932,(R u36 Z1773 36),(R Z3183 u58 58),Z4006⟩,⟨(R u85 Z1109 85),(R u36 Z2028 36),Z3495,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4127 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2053,Z3506⟩,⟨Z333,(R (R Z1311 u28 28) u58 58),Z2594,Z3721⟩,⟨(R u79 Z645 79),Z1529,Z2838,(R Z3908 u107 107)⟩,⟨Z945,Z1791,(R Z3207 u122 122),Z4013⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4150,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1189,(R u47 Z2188 47),Z3563⟩,⟨(R u1 Z408 1),(R (R Z1366 u28 28) u59 59),(R Z2645 u123 123),Z3776⟩,⟨Z719,Z1549,(R (R Z2885 u52 52) u64 64),(R (R Z3931 u76 76) u112 112)⟩,⟨Z983,(R u101 Z1890 101),(R u124 Z3303 124),Z4035⟩⟩,⟨⟨(R u65 Z117 65),Z1213,(R Z2351 u42 42),Z3609⟩,⟨(R Z481 u42 42),(R u124 Z1435 124),(R u101 (R u85 Z2736 85) 101),Z3824⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1654 u95 95),(R u57 Z2928 57),(R Z3952 u112 112)⟩,⟨Z1038,(R u101 Z1932 101),Z3335,Z4058⟩⟩,⟨⟨Z158,Z1231,Z2511,Z3652⟩,⟨Z528,Z1501,Z2792,Z3874⟩,⟨Z908,(R u36 Z1728 36),(R u57 Z3112 57),Z3991⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),Z3436,(R Z4084 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4133 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),(R u57 Z2080 57),Z3512⟩,⟨(R u79 Z344 79),Z1331,(R (R Z2616 u52 52) u59 59),Z3746⟩,⟨(R Z669 u69 69),Z1536,(R u127 Z2849 127),Z3914⟩,⟨Z956,(R u36 Z1819 36),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z4019⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4158,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1193,(R u47 (R u37 Z2287 37) 47),Z3569⟩,⟨(R u65 Z434 65),(R (R Z1389 u95 95) u123 123),Z2677,Z3783⟩,⟨(R u79 Z755 79),Z1554,Z2892,(R Z3935 u76 76)⟩,⟨Z988,(R u101 Z1896 101),Z3318,(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1218,(R u106 Z2372 106),Z3614⟩,⟨(R u106 Z495 106),(R u21 Z1449 21),Z2753,Z3828⟩,⟨(R u85 (R u65 Z873 65) 85),Z1658,(R u121 Z2941 121),Z3957⟩,⟨(R u21 Z1048 21),(R u101 Z1938 101),Z3352,Z4063⟩⟩,⟨⟨Z162,(R u57 Z1245 57),Z2560,Z3658⟩,⟨(R u79 Z555 79),Z1510,Z2797,Z3878⟩,⟨Z923,Z1757,(R u127 (R u121 Z3144 121) 127),(R Z3999 u112 112)⟩,⟨(R u21 Z1083 21),(R u36 Z2016 36),Z3446,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4137 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),(R u108 (R u106 Z2145 106) 108),Z3519⟩,⟨Z395,(R Z1339 u122 122),Z2626,Z3759⟩,⟨(R Z697 u16 16),Z1540,Z2859,(R Z3921 u76 76)⟩,⟨Z967,(R (R u36 Z1840 36) u44 44),(R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127),(R Z4025 u112 112)⟩⟩,⟨⟨Z87,Z1198,Z2329,Z3575⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),Z2686,Z3789⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1606,Z2908,Z3942⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1906 37),Z3322,Z4046⟩⟩,⟨⟨(R u36 Z148 36),Z1222,(R u47 Z2383 47),Z3618⟩,⟨(R u106 Z505 106),Z1470,Z2767,Z3832⟩,⟨Z896,(R u37 (R u1 Z1677 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3983⟩,⟨(R u85 Z1060 85),Z1958,Z3401,(R Z4070 u112 112)⟩⟩,⟨⟨(R Z268 u5 5),(R u121 Z1268 121),(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨(R (R Z587 u16 16) u44 44),Z1514,Z2803,Z3896⟩,⟨Z928,(R u36 Z1770 36),(R (R Z3179 u58 58) u64 64),Z4003⟩,⟨(R u85 Z1106 85),(R u36 Z2023 36),Z3458,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4143,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1171 85),(R u108 (R u106 Z2158 106) 108),Z3525⟩,⟨Z403,Z1358,Z2639,Z3763⟩,⟨Z702,Z1544,(R (R Z2881 u52 52) u64 64),(R Z3925 u76 76)⟩,⟨Z971,(R u37 Z1873 37),(R u127 (R u124 Z3295 124) 127),Z4029⟩⟩,⟨⟨(R u1 Z100 1),Z1202,Z2343,Z3589⟩,⟨Z462,Z1425,(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨Z817,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u57 Z2924 57),Z3946⟩,⟨Z1016,(R u37 Z1910 37),Z3327,Z4052⟩⟩,⟨⟨(R u36 Z154 36),Z1226,(R u47 Z2437 47),Z3635⟩,⟨Z516,(R u85 Z1490 85),Z2773,Z3861⟩,⟨Z901,(R u101 (R u65 Z1703 65) 101),(R u124 (R u108 Z3098 108) 124),Z3987⟩,⟨(R u85 Z1069 85),(R u101 Z1985 101),Z3427,Z4074⟩⟩,⟨⟨Z287,Z1282,(R Z2589 u122 122),Z3675⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1519,Z2813,Z3902⟩,⟨Z936,(R u36 Z1774 36),(R (R Z3184 u58 58) u64 64),Z4007⟩,⟨(R u85 Z1110 85),(R u36 Z2029 36),Z3496,Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
