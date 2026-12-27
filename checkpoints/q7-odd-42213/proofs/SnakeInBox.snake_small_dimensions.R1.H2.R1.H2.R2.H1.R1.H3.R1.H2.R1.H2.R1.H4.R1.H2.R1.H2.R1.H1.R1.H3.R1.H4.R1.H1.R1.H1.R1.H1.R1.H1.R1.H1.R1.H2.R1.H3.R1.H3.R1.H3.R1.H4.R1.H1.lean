import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302418532) (lf 57349) (lf 57349)) (lf 15906349229) (lf 12396644407632502292496) (lf 1908913)) (node (node (lf 110512261111943) (lf 139654620758136) (lf 110512261111943) (lf 110512261111943)) (lf 12013854871) (lf 1008925627905638600) (lf 17114816751)) (node (lf 2214780949) (lf 581699) (lf 9371954918371161194702) (lf 3293509)) (node (lf 8412526037914533249156) (lf 468418346611146760) (lf 57731139051561) (lf 14228414548))) (node (node (node (lf 873787397950718084) (lf 126457259802696) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715618958) (lf 6107619411) (lf 1859795)) (node (lf 97317584773263) (lf 1116998273120764072) (lf 14967070875) (lf 16711950529)) (node (lf 414364153214566412) (lf 97926681079912863791333380) (lf 15504023779) (lf 3162451)) (node (lf 1384489) (lf 12175328519692063703106) (lf 136904835899561) (lf 16912769148))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 121510599237843) (lf 2056315)) (node (lf 14161207443) (lf 68723570810925) (lf 68725718556749) (lf 3326231)) (node (lf 15101075617) (lf 47834058006599) (lf 9003074085041039229124) (lf 3285391)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 1941613) (lf 116560312827956))) (node (node (node (lf 13355901063) (lf 15772450916) (lf 13355901063) (lf 13355901063)) (lf 103916265447603) (lf 47834259308566) (lf 68727664902236)) (node (lf 46732801122309) (lf 1581247) (lf 69825498701903) (lf 3326251)) (node (lf 55528894275589) (lf 127008023109831) (lf 127008828350631) (lf 9664552976)) (node (lf 1925295) (lf 7449731087) (lf 13503584176538449985582) (lf 15302393956)))) (node (node (node (node (lf 286727) (lf 1925187) (lf 286727) (lf 286727)) (lf 4228259887) (lf 14027448465) (lf 1007667)) (node (lf 110512261177481) (lf 101167016493206) (lf 1117015867454554312) (lf 17114833121)) (node (lf 2147663892) (lf 1630403) (lf 53332689952801) (lf 3227975)) (node (lf 56627600613383) (lf 8560262142083443769540) (lf 128108608659657) (lf 15033720928))) (node (node (node (lf 4630585349) (lf 138551887888456) (lf 4630585349) (lf 4630585349)) (lf 106114751783081) (lf 14698586323) (lf 16712114405)) (node (lf 7674638256168252833928) (lf 4228341811) (lf 53332555817045) (lf 3187075)) (node (lf 999887088542466190) (lf 112713432342661) (lf 59930162520101) (lf 3318163)) (node (lf 468400752277372936) (lf 1925325) (lf 15638012073) (lf 12886278184))) (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 1482931) (lf 121510330671253) (lf 8523833435)) (node (lf 172051) (lf 139100906021045) (lf 123709890978005) (lf 3309861)) (node (lf 319523) (lf 56629748359175) (lf 9003074083391570215076) (lf 3187075)) (node (lf 483373) (lf 14832738501) (lf 13429720636300764741676) (lf 126455917625396))) (node (node (node (lf 2751537159) (lf 15435915366) (lf 2751537159) (lf 2751537159)) (lf 103916265447589) (lf 999917878962176198) (lf 16980599005)) (node (lf 116558232961156) (lf 17114325179) (lf 12913288357932669026382) (lf 3326257)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 1044962122311188646) (lf 11274616867)) (node (lf 1417261) (lf 14966972615) (lf 17114718415) (lf 16644571256)))) (node (node (node (node (lf 1204357) (lf 16912449603) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 15101206733) (lf 67076786634802)) (node (lf 112161729912964) (lf 12416622761) (lf 8255152219) (lf 2089153)) (node (lf 14698111123) (lf 46734412161093) (lf 53332622934048) (lf 3244363)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 15638257833) (lf 15436374118))) (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 106114751766697) (lf 14698569875) (lf 16980549845)) (node (lf 1812127763) (lf 12550824091) (lf 6241869909) (lf 3260675)) (node (lf 999903581216882830) (lf 125908377247941) (lf 486445941139456068) (lf 3342691)) (node (lf 92919941079177) (lf 1794243) (lf 893035) (lf 11275165736))) (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 1466515) (lf 9002984002601856041108) (lf 16980598971)) (node (lf 172037) (lf 1135012671898730676) (lf 139103053717709) (lf 3260711)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 61029808136231) (lf 98965710602256)) (node (lf 876591) (lf 1695823) (lf 15906676909) (lf 138550545711156))) (node (node (node (lf 2751537157) (lf 139653412798566) (lf 2751537157) (lf 2751537157)) (lf 9002857885867424759972) (lf 999917328870719638) (lf 16980353213)) (node (lf 1252047976952643590) (lf 2089151) (lf 15101321431) (lf 3309875)) (node (lf 125906229469349) (lf 40136939708425) (lf 66527500755045) (lf 1573027)) (node (lf 4094009381) (lf 8781650092566125265038) (lf 9372022478413690945710) (lf 13423370312)))) (node (node (node (node (lf 1335431) (lf 116561655005256) (lf 1335431) (lf 1335431)) (lf 11745419407) (lf 1728595) (lf 2007219)) (node (lf 13892968591) (lf 16711622825) (lf 14967087323) (lf 2072769)) (node (lf 6241394709) (lf 55530236715013) (lf 8302034753247350751392) (lf 3178833)) (node (lf 11745419399) (lf 745551) (lf 16712016101) (lf 1925283))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (lf 106114751733905) (lf 50583239802948) (lf 16443416757)) (node (lf 12013707411) (lf 4094124085) (lf 6510321749) (lf 3326217)) (node (lf 6509830161) (lf 7822338331541218279556) (lf 130307497681061) (lf 3342701)) (node (lf 97318121808009) (lf 5436448837) (lf 1941739) (lf 12886376500))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (lf 32988906012708) (lf 52232641470535) (lf 9372081034554964132026)) (node (lf 5704425477) (lf 174826577149998) (lf 53332690034775) (lf 3195179)) (node (lf 29140078370853) (lf 113812943986823) (lf 495453140528185382) (lf 109960827043856)) (node (lf 1417379) (lf 6375989319) (lf 1957999) (lf 13423345736))) (node (node (node (lf 40134926016521) (lf 16913358972) (lf 40134926016521) (lf 40134926016521)) (lf 9002857885867424645268) (lf 123709622509769) (lf 69827176546366)) (node (lf 1237127) (lf 12953526449) (lf 17114587355) (lf 3350935)) (node (lf 125905692565637) (lf 57729259970569) (lf 66527500754985) (lf 1597603)) (node (lf 12685025453) (lf 53331750395977) (lf 1958065) (lf 14362894422))))) (node (node (node (node (node (lf 286725) (lf 15435874371) (lf 286725) (lf 286725)) (lf 8707709976289488437388) (lf 123709085573321) (lf 1071986469257216176)) (node (node (lf 92918464454789) (lf 139654889193596) (lf 92918464454789) (lf 92918464454789)) (lf 12819161239) (lf 1117015867454570708) (lf 17114718399)) (node (lf 1543675913) (lf 680003) (lf 1843297) (lf 3342661)) (node (lf 8412526040113556504708) (lf 119310502125765) (lf 66527500509225) (lf 14362001443))) (node (node (node (lf 1089541) (lf 13422649416) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 5839151123) (lf 1859763)) (node (lf 6493974569610265067656) (lf 1531963) (lf 14698569883) (lf 1843393)) (node (lf 10805764239) (lf 97926681115943859833552900) (lf 8634112179769926238370) (lf 3227987)) (node (lf 26940786647049) (lf 1695949) (lf 128108474212521) (lf 17046683683))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 121510599237829) (lf 8523849851)) (node (lf 14161240211) (lf 8389107765) (lf 6241820749) (lf 3178789)) (node (lf 123158188531856) (lf 56630151028807) (lf 9003074085041039229092) (lf 3309935)) (node (lf 8560118005452542083208) (lf 7315628109) (lf 68726792429645) (lf 117659824472116))) (node (node (node (lf 13356032135) (lf 136354743648356) (lf 13356032135) (lf 13356032135)) (lf 101716973740197) (lf 51682885550102) (lf 68727664902204)) (node (lf 117110136283283) (lf 17114341567) (lf 69825364451415) (lf 3178801)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 131407143297191) (lf 15771762704)) (node (lf 1532067) (lf 4058707078566841466894) (lf 17114718439) (lf 15436611686)))) (node (node (node (node (lf 548871) (lf 1597547) (lf 548871) (lf 548871)) (lf 7449485359) (lf 123709085556937) (lf 811091)) (node (lf 900812293645844612) (lf 104465954029718) (lf 1794139) (lf 17114833089)) (node (lf 1476558856) (lf 1728707) (lf 53332555735073) (lf 3342663)) (node (lf 10846892702916925472774) (lf 7969930299079227113608) (lf 128108608659625) (lf 15301640227))) (node (node (node (lf 2483200005) (lf 139651399532616) (lf 2483200005) (lf 2483200005)) (lf 97318524493969) (lf 14295916691) (lf 16712114389)) (node (lf 1204243) (lf 12819341499) (lf 68725987057755) (lf 3195139)) (node (lf 999903581619568790) (lf 125908377215173) (lf 55531981545509) (lf 3342687)) (node (lf 468400752277356552) (lf 1695939) (lf 136904835670185) (lf 11274838056))) (node (node (node (lf 1543626759) (lf 138552827412566) (lf 1543626759) (lf 1543626759)) (lf 12550840499) (lf 9003002018649834406084) (lf 8523833403)) (node (lf 3556941843) (lf 106115557138605) (lf 139103053766869) (lf 3326245)) (node (lf 417827) (lf 56630687948871) (lf 9003074085041038983332) (lf 3219847)) (node (lf 876589) (lf 15906480325) (lf 13429788191944845393964) (lf 12080472116))) (node (node (node (lf 4899020807) (lf 15772467302) (lf 4899020807) (lf 4899020807)) (lf 101716973625493) (lf 999917878962176150) (lf 16980598973)) (node (lf 1237015) (lf 17114325179) (lf 12913288357382577635406) (lf 3195187)) (node (lf 95119098552453) (lf 8486466157489704943750) (lf 1071984270166769830) (lf 12080021539)) (node (lf 3288703013) (lf 16040714439) (lf 17114718383) (lf 16913006716)))) (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 15101206729) (lf 2056437)) (node (lf 9731956871) (lf 16711622837) (lf 6376087635) (lf 17114603713)) (node (lf 14698373275) (lf 55530505183301) (lf 53332622835744) (lf 3260747)) (node (lf 11342766215) (lf 8560262142083443753096) (lf 136904835915977) (lf 876579))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 97318390276241) (lf 8043744303020015894674) (lf 16980549813)) (node (lf 5570224147) (lf 16845856923) (lf 8389369947) (lf 3293443)) (node (lf 1318945) (lf 117111747289221) (lf 486445941139456036) (lf 3178861)) (node (lf 128104447402149) (lf 1925339) (lf 909419) (lf 15771959336))) (node (node (node (lf 9597689991) (lf 15033262176) (lf 9597689991) (lf 9597689991)) (lf 12550824083) (lf 9003002017000365523092) (lf 17114816731)) (node (lf 434197) (lf 1135012671898730668) (lf 1135030266232520916) (lf 3309863)) (node (lf 1466531) (lf 98531217821735768159698950) (lf 495453140528414790) (lf 12886081552)) (node (lf 876603) (lf 5436465223) (lf 16980484269) (lf 139650057355316))) (node (node (node (lf 4899020805) (lf 16643981419) (lf 4899020805) (lf 4899020805)) (lf 9002857885867424759956) (lf 123709622509781) (lf 9335178535360133824700)) (node (lf 1237139) (lf 12953575609) (lf 17114603743) (lf 3211583)) (node (lf 125905424130181) (lf 44535120453641) (lf 57731273498697) (lf 548899)) (node (lf 7315234853) (lf 1712209) (lf 1958125) (lf 14227767363)))) (node (node (node (node (lf 1597575) (lf 117661166649416) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 5839167571) (lf 2056419)) (node (lf 44533509529617) (lf 106115288703145) (lf 16846135515) (lf 16980385985)) (node (lf 6241624097) (lf 55531042086981) (lf 1859683) (lf 3211601)) (node (lf 15503581351) (lf 876623) (lf 15638241481) (lf 16643981347))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 12953460905) (lf 50583239802900) (lf 2039929)) (node (lf 14161191059) (lf 68723570860085) (lf 68725987057741) (lf 3195149)) (node (lf 6509830161) (lf 8412634141899923931268) (lf 125909316706469) (lf 3162479)) (node (lf 101716168319113) (lf 6241787981) (lf 1958123) (lf 12080144436))) (node (node (node (lf 11208351879) (lf 139653010145376) (lf 11208351879) (lf 11208351879)) (lf 32988906012692) (lf 52232641372183) (lf 2072701)) (node (lf 5704687637) (lf 12953575611) (lf 69825498701915) (lf 3244331)) (node (lf 29139809902597) (lf 127008023060679) (lf 495452590436827174) (lf 116557896908816)) (node (lf 1532077) (lf 7449731143) (lf 69826438291535) (lf 14228652116))) (node (node (node (lf 4899282953) (lf 17046683755) (lf 4899282953) (lf 4899282953)) (lf 12416606375) (lf 136903762043081) (lf 69827176415294)) (node (lf 14429642887) (lf 7121298999747529801888) (lf 14967038159) (lf 3178821)) (node (lf 125906229436549) (lf 468418346611163204) (lf 57731273269289) (lf 13422362659)) (node (lf 12684992677) (lf 53331750395921) (lf 1941713) (lf 15033172035))))) (node (node (node (node (node (lf 548869) (lf 15436636262) (lf 548869) (lf 548869)) (lf 1433647) (lf 14027448521) (lf 1007715)) (node (lf 110510650499205) (lf 104465954128038) (lf 1117012018962530504) (lf 1148555359906676926)) (node (lf 2214780937) (lf 811075) (lf 53332690051153) (lf 3162439)) (node (lf 1368103) (lf 119310502125705) (lf 15638257893) (lf 14362632278))) (node (node (node (lf 1409359877) (lf 15772221512) (lf 1409359877) (lf 1409359877)) (lf 26941189333009) (lf 102157552558725185994768402) (lf 1728691)) (node (lf 7674638247921714299016) (lf 4228358203) (lf 9224371956933029675162) (lf 1144052860462039232)) (node (lf 14966595727) (lf 117111747322053) (lf 1876069) (lf 3211615)) (node (lf 468400752277372964) (lf 1679555) (lf 16712016073) (lf 17046986878))) (node (node (node (lf 1543577607) (lf 14362173526) (lf 1543577607) (lf 1543577607)) (lf 3557187603) (lf 121510599237781) (lf 8389615707)) (node (lf 7748434236364146507923) (lf 8389107757) (lf 8389369941) (lf 3227941)) (node (lf 1335331) (lf 56630687899719) (lf 8707908163813707907236) (lf 3342703)) (node (lf 8560118009301034123400) (lf 14027432133) (lf 68726792429613) (lf 123157382692916))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 103915996995749) (lf 119311441748167) (lf 68727664771132)) (node (lf 117110136283269) (lf 12953575599) (lf 69825364418639) (lf 3211569)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 1071984270166999238) (lf 138548129792016)) (node (lf 1925307) (lf 14027448519) (lf 16040911055) (lf 1572971)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981379) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 14027432137) (lf 811059)) (node (lf 9887797121270329483268) (lf 104465551376534) (lf 6376104027) (lf 2089209)) (node (lf 2147663880) (lf 1859779) (lf 53332622934096) (lf 3162443)) (node (lf 10847144907794593103878) (lf 8560226109437932765320) (lf 16712016103) (lf 15302156388))) (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 11879702697) (lf 14698602707) (lf 16712114357)) (node (lf 1543675923) (lf 16845873339) (lf 6510321755) (lf 3227907)) (node (lf 999903581619568782) (lf 117111478853765) (lf 59930430971973) (lf 3162467)) (node (lf 97318121824421) (lf 1794255) (lf 9150634525732254580904) (lf 117659019165736))) (node (node (node (lf 2617434119) (lf 139652339056726) (lf 2617434119) (lf 2617434119)) (lf 12148170899) (lf 8117540287063797563540) (lf 17114833147)) (node (lf 5704425491) (lf 139101174472885) (lf 123709890928845) (lf 3211559)) (node (lf 811043) (lf 56630687883271) (lf 1892455) (lf 9663963152)) (node (lf 385059) (lf 13758931085) (lf 16980484325) (lf 15772057652))) (node (node (node (lf 40134925950983) (lf 136354877866086) (lf 40134925950983) (lf 40134925950983)) (lf 103915996881045) (lf 972895731106496662) (lf 16980484317)) (node (lf 5838659603) (lf 1564847) (lf 123710025195735) (lf 3227955)) (node (lf 125905692598437) (lf 1646665) (lf 1071983720075411622) (lf 12080930868)) (node (lf 4094042157) (lf 13893165199) (lf 140203773452463) (lf 17047224446)))) (node (node (node (node (lf 1597573) (lf 17046683715) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 123709085524113) (lf 2007267)) (node (lf 11745239183) (lf 12953526441) (lf 8255168603) (lf 2072825)) (node (lf 119859250946194) (lf 55531042054213) (lf 53332488618016) (lf 3293515)) (node (lf 15503532199) (lf 745549) (lf 136904835915945) (lf 1925155))) (node (node (node (lf 13221568645) (lf 14227955796) (lf 13221568645) (lf 13221568645)) (lf 11879686313) (lf 1744981) (lf 16443547861)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 53332555767885) (lf 3326211)) (node (lf 270353) (lf 125907840311429) (lf 468429893160960036) (lf 3195245)) (node (lf 128104984289447) (lf 1053962173398220994) (lf 876643) (lf 138549740404776))) (node (node (node (lf 10134560903) (lf 15772418144) (lf 10134560903) (lf 10134560903)) (lf 1482805) (lf 9003002018649834291348) (lf 17114816699)) (node (lf 696341) (lf 1135012671898681516) (lf 1135030266232520908) (lf 3326247)) (node (lf 1859747) (lf 118211393167559) (lf 495453140528414758) (lf 9664225296)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 139104127590573) (lf 1572931))) (node (node (node (lf 2751602697) (lf 16644923512) (lf 2751602697) (lf 2751602697)) (lf 9002839869819446395028) (lf 119311441764553) (lf 2089087)) (node (lf 14429642899) (lf 12953559217) (lf 140202699612375) (lf 3277119)) (node (lf 99517413499013) (lf 57729259986953) (lf 57731273498665) (lf 1597475)) (node (lf 7315365933) (lf 53331750412361) (lf 16040960209) (lf 14228676692)))) (node (node (node (node (lf 1335443) (lf 123158724870216) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 6107603027) (lf 2056403)) (node (lf 2951623176328392572936) (lf 136902151184565) (lf 14832853147) (lf 2040033)) (node (lf 6241296397) (lf 55531042021381) (lf 6913040483) (lf 3244369)) (node (lf 15503515783) (lf 745539) (lf 15638241449) (lf 16644333688))) (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (lf 11879653521) (lf 46734747664404) (lf 16711884985)) (node (lf 10403111059) (lf 8389107771) (lf 6510321741) (lf 3162391)) (node (lf 12953329809) (lf 8412670172895966150788) (lf 128108474179749) (lf 3211631)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 1925347) (lf 13087703092))) (node (node (node (lf 13355835527) (lf 126459138850916) (lf 13355835527) (lf 13355835527)) (lf 29140413874196) (lf 51682885648454) (lf 68727732019293)) (node (lf 3556941829) (lf 12953575611) (lf 53332690001999) (lf 3260715)) (node (lf 55528894308389) (lf 118210990497927) (lf 131407277777063) (lf 117657408552976)) (node (lf 1925293) (lf 5302181903) (lf 69826438291503) (lf 14362869846))) (node (node (node (lf 79791760605864921497911300) (lf 17047576702) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819308711) (lf 123709622493385) (lf 69826371108926)) (node (lf 1761431) (lf 1597507) (lf 17114587351) (lf 3195205)) (node (lf 6641602578041397330052) (lf 468414498119122952) (lf 66527500738633) (lf 13423108168)) (node (lf 11611185293) (lf 53331750363153) (lf 1941681) (lf 15033983072))))) (node (node (node (node (node (lf 155655) (lf 876611) (lf 155655) (lf 155655)) (lf 3288719399) (lf 114912858284177) (lf 1007699)) (node (lf 110512261111941) (lf 104465954128022) (lf 1117015867454570696) (lf 2089213)) (node (lf 17593662603272) (lf 1614019) (lf 53332690051105) (lf 3211591)) (node (lf 56628003282983) (lf 119311039013001) (lf 136904835916005) (lf 15033172003))) (node (node (node (lf 2483101701) (lf 136352864600136) (lf 2483101701) (lf 2483101701)) (lf 1369121227842879504) (lf 14430150867) (lf 1126034062429536434)) (node (lf 7674638256168252850312) (lf 4094124083) (lf 1810525) (lf 3162371)) (node (lf 855771900466610318) (lf 125907840344261) (lf 59930162520133) (lf 3293535)) (node (lf 468396903785332744) (lf 1794253) (lf 16712016041) (lf 98967321215016))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 11289668610479358230546) (lf 119311307415701) (lf 8389615675)) (node (lf 1220629) (lf 106115557187765) (lf 8389369933) (lf 3260709)) (node (lf 303139) (lf 47833655336967) (lf 9003056068993060733092) (lf 3252619)) (node (lf 8560118009301034107016) (lf 14832771277) (lf 68726792233005) (lf 125356405981236))) (node (node (node (lf 1140924423) (lf 139653278580836) (lf 1140924423) (lf 1140924423)) (lf 99517816152213) (lf 119311441649815) (lf 68726725247036)) (node (lf 98966046916740) (lf 1564859) (lf 12913153249393756520526) (lf 3309873)) (node (lf 88255274414894044026257412) (lf 7896134315035445444742) (lf 1071984270166999206) (lf 139647641436176)) (node (lf 1053944579064430754) (lf 14966989007) (lf 16040911023) (lf 1925312)))) (node (node (node (node (lf 1106053) (lf 16644595832) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 114912724066449) (lf 679987)) (node (lf 95117487743109) (lf 12953526453) (lf 6241869907) (lf 2089185)) (node (lf 2147647496) (lf 1613893) (lf 436900847076114464) (lf 3195211)) (node (lf 11745435815) (lf 8560262138234951729288) (lf 15638257865) (lf 15435874339))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 11879702673) (lf 14430134419) (lf 16980549861)) (node (lf 5570207763) (lf 16845889723) (lf 68725718605909) (lf 3252619)) (node (lf 999903581619536014) (lf 125907571875973) (lf 59930162274341) (lf 3309923)) (node (lf 101716168335525) (lf 1925327) (lf 1925227) (lf 123156577386536))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 1532083) (lf 9003002018649834406036) (lf 16980599003)) (node (lf 46732801122323) (lf 139100905971885) (lf 139103322218709) (lf 3227943)) (node (lf 1351843) (lf 98530627489893313900199942) (lf 61029808365639) (lf 10939924496)) (node (lf 483375) (lf 8707854109071898083468) (lf 15906676941) (lf 136351522422836))) (node (node (node (lf 1140924421) (lf 138553901154406) (lf 1140924421) (lf 1140924421)) (lf 6936804533563976614036) (lf 999917878962077846) (lf 16980484285)) (node (lf 5838659591) (lf 17114325167) (lf 123710025162959) (lf 3277107)) (node (lf 99517145063557) (lf 44535120453701) (lf 1908841) (lf 1572899)) (node (lf 7315267629) (lf 16040845519) (lf 131407143362735) (lf 13422362691)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 14027399313) (lf 2007251)) (node (lf 13892722831) (lf 16711688377) (lf 6376087579) (lf 2072801)) (node (lf 4093911061) (lf 46734143692805) (lf 15101304993) (lf 3342667)) (node (lf 127004935774343) (lf 647235) (lf 128108608430249) (lf 1335403))) (node (node (node (lf 10000375941) (lf 15772319828) (lf 10000375941) (lf 10000375941)) (lf 12953460909) (lf 51132995624981) (lf 16443547829)) (node (lf 10403094675) (lf 1548349) (lf 68725987057749) (lf 3350935)) (node (lf 794657) (lf 125908377182341) (lf 486445941139210276) (lf 3309933)) (node (lf 101716705222821) (lf 1679437) (lf 1007723) (lf 139649252048936))) (node (node (node (lf 11208302727) (lf 136354475212896) (lf 11208302727) (lf 11208302727)) (lf 33538661720085) (lf 1761367) (lf 16846119099)) (node (lf 3556941829) (lf 1564735) (lf 1826911) (lf 3162411)) (node (lf 1351717) (lf 127007486189767) (lf 468430992672604198) (lf 13087408144)) (node (lf 1433773) (lf 7449747535) (lf 9298226494919463764140) (lf 1597632))) (node (node (node (lf 4899086345) (lf 16912449643) (lf 4899086345) (lf 4899086345)) (lf 9002857884217955877012) (lf 136903762043093) (lf 69827176546398)) (node (lf 14429642899) (lf 12953559201) (lf 14967070935) (lf 3326271)) (node (lf 125906229502117) (lf 44535120437257) (lf 66527500755017) (lf 1335363)) (node (lf 11879686309) (lf 53331750412305) (lf 1958097) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 125357748158536) (lf 1597587) (lf 1597587)) (lf 16040452239) (lf 5704933395) (lf 2056371)) (node (lf 88520417992845) (lf 136901614280873) (lf 16846151899) (lf 2040001)) (node (lf 414348759649124364) (lf 97926090784102505085681668) (lf 106993846205060452603936802) (lf 3293521)) (node (lf 8486285992611741450374) (lf 876635) (lf 136904835899593) (lf 16912449571))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 12953460881) (lf 50583239688212) (lf 1121530463204868280)) (node (lf 12013723795) (lf 4094074925) (lf 8389402717) (lf 3277079)) (node (lf 15100813457) (lf 1630279) (lf 130307497435301) (lf 3244399)) (node (lf 8560118009301034123428) (lf 6241755205) (lf 2056427) (lf 109963242962996))) (node (node (node (lf 11208417415) (lf 15301697636) (lf 11208417415) (lf 11208417415)) (lf 32988905898004) (lf 51682885648406) (lf 68726792364093)) (node (lf 5704687637) (lf 12953575599) (lf 69825498701911) (lf 3309867)) (node (lf 55528088969221) (lf 127007083520135) (lf 128108608413863) (lf 123154966773776)) (node (lf 1532079) (lf 7449862223) (lf 13503516619794991923246) (lf 15033958496))) (node (node (node (lf 110510650499207) (lf 138555109113976) (lf 110510650499207) (lf 110510650499207)) (lf 12416508055) (lf 136903762026697) (lf 572024230268092478)) (node (lf 14429642887) (lf 565315) (lf 17114587343) (lf 3227973)) (node (lf 8412490009117514285188) (lf 468418346611163144) (lf 66527500738601) (lf 14227767331)) (node (lf 15906218149) (lf 12396576851988690042896) (lf 15906513073) (lf 15301640259))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e2442c34508b9 0xa1a137c26f0c32 0x190c33d48878492 0x222e20d845e9113) (w 0x223633086070871 0xcf2447c6070cf5 0x96a448c6370c72 0xd14231489381b6)) (q (w 0x151430a854a912b 0x152e31185668a8b 0x117a44bc0770219 0x185c22648998c1e) (w 0x106c21d444d88aa 0x13bc1aa846e88ab 0x39419684509137 0x227e069825a913b))) (q (q (w 0x2286128824f0229 0x1f1a368c7410da1 0x1faa451c7d10b9a 0x79a0a0c8590282) (w 0x154a16ec2dd05ca 0x11fc3ed42e58a3a 0x1c3a452c7e90fb2 0xbc414548a78e96)) (q (w 0x14d2455c1951153 0xbc414348ad8c16 0x11b2458c7ed115f 0x13c423548b386b6) (w 0x22de3038676916b 0xc9422548b988ba 0x22f612488ae9177 0x5a40b8886103cd)))) (q (q (q (w 0xd7423748bf829e 0x230e32882b49183 0x79a462c571109d 0x8c40f348c782d2) (w 0x1b7c39487149193 0x79a465c1d50742 0xa22466c5bb0bd6 0x93413948cf8326)) (q (w 0x38c01048d181c6 0xf741f088b891a7 0xf861ae802087bb 0x1b860ea86b70dc1) (w 0x22e617081930515 0xe4246ac60d0a69 0x1b0246bc38f078a 0x7dc0f346c18d6e))) (q (q (w 0x1e74407802091b3 0x236e1ae846c901f 0xa2a46ec1950ad5 0xba40f348df831e) (w 0xf8618483e085d3 0x19ea470c41b0879 0x193c25248e38c92 0x239e307843c91cb)) (q (w 0x17c236fc6df03a9 0xf241da48e987d6 0x54c14448eb8932 0x8ec0e248ed82a2) (w 0x9fc23548ef8b52 0x23c6315863f084e 0x23ce25f82c30cc9 0x23cc32184fd1055))))) (q (q (q (q (w 0x234e07288d291eb 0x20a422888f50f7e 0x12641da84d10792 0x54441284270c56) (w 0x23d434a882891ef 0xfc01080e30f7e 0x23c447b844f0896 0xd9c40c84270c56)) (q (w 0x157c03181510612 0x23d624d862691e3 0xe4a2ebc5d70c05 0x1f7247bc3f300ca) (w 0x129c33248f98d3e 0x1144475844e91f7 0x23f6321866491d7 0x140247fc69f0fb5))) (q (q (w 0xcac2a344a18942 0x240632b86268a03 0x1992481c0c704bd 0xa4c31f49058c12) (w 0x2426315847f120f 0x82485c4df08b9 0x113c235803f016a 0x109c24d849f0896)) (q (w 0xe84453873c921b 0x1d1c356490f8bbe 0x244e00686db1223 0x245616482cf03cd) (w 0xe8400689110e21 0xa1c45081309223 0xa1c1578658922f 0x1a1248cc2510c4e)))) (q (q (q (w 0x231c13a491b8c3e 0x24763a38710918f 0x10e248fc24904e9 0x92c0f34921862a) (w 0x24960ae85349247 0x31235ac6b70d69 0x170433046b7849a 0x10e43058530924f)) (q (w 0x24ae32189269253 0x9cc17381fb03cd 0x24b6124888704ea 0x195c497c24f0c4d) (w 0x24ce0ae81a49263 0x189a49ac24f03cd 0x37c21d49378c9e 0x14d249dc4b91273))) (q (q (w 0x1f6249ec15d0b02 0x150249fc7e1062a 0x19540f349418b9e 0x2516069810e9287) (w 0x432479c64311e5 0x16040d3494781d6 0x252e32186609293 0x1ab635786ad0019)) (q (w 0x1502357c60f0875 0xc5421f494d8c52 0x25463f087d9129f 0xa1a357c6af04b9) (w 0xc3c21f495385c2 0x1ec2c0837c92ab 0x256618a837c92af 0x24024adc0750219)))))) (q (q (q (q (q (w 0xc543e3495d885a 0x4224afc9570f7e 0xf04330496181d6 0x66c49a828692c7) (w 0x249c4a6496582a2 0xe9c1d4891892cf 0x150c02080210672 0x9241384919929a)) (q (w 0x93c157862692d3 0x66c0a881e712ca 0x25b6126802092d7 0x1ee24b7c19103cd) (w 0x36c21f49718d3e 0x18a448c497392e2 0x18a431f846708ca 0x190c4b344658612))) (q (q (w 0x12dc4b94919896e 0x75248cc919061e 0x1a7c4a849139226 0x25c425b80db12a3) (w 0xd6c2b0855f1232 0x54414984649233 0xa4c48f446580c6 0x190c25b8926923f)) (q (w 0x157c33a891908ca 0x196c1ad84350ac2 0x246634f87ec88cb 0x94e32a82530c4d) (w 0x1a7c4b3c68d0fd9 0x1b6c0ea446588ca 0x10ec30386608db7 0x25d6302853092e7)))) (q (q (q (w 0x25424bbc07b06f9 0xe824a8c4b706b6 0xb1c0f347118e22 0x354232895092f3) (w 0x9cc0b7896c88cb 0xab4463427984f2 0x1992463c5bf0c3e 0x25b621c89518c0e)) (q (w 0x9724bdc5cd0a85 0xf4139497d91ce 0x26060fd827292ff 0x25a24c1c0db04b9) (w 0xa4c44349858526 0x26262ea8542930f 0x19ea4c5c0d5087d 0x1a9c006498d8c12))) (q (q (w 0x1a7c3f546a78d52 0x119623286950d53 0x11524c7c4b90875 0x264e06a89918972) (w 0xbea4cac4651096 0x12e42884997856e 0x266e09b85109333 0x11524cec4df0cf5)) (q (w 0x3ac231499f81b6 0x268e17886849343 0x269607582d7130d 0x10ea4a1c5bf1285) (w 0x106c25b89a781aa 0x13e627c86849353 0x135c28849ab8ca6 0x26544d488f8935b))))) (q (q (q (q (w 0x93c15a446588ca 0x2656063810891f3 0x1a5423249a981d6 0x26be20d846088cb) (w 0x25224d8c2970fb9 0x2694447494982ba 0x269626f890b08c6 0x24224d9c0650219)) (q (w 0xd401049098abe 0x71c312824d08a6 0x9e40b481f904ea 0x10ac01049b591a6) (w 0x234c13a862702de 0xebc26a89b51246 0x11fc1b383a3075a 0x9e431f88c708ee))) (q (q (w 0x15842af8191053e 0x54403188d30c5a 0x242c3db41918612 0xaac31386850832) (w 0x9cc0fd81e7055a 0x54419f8249123e 0x1ecc31685610ac6 0x1eb41b383e90336)) (q (w 0x18b42af863f08ee 0xc240a8806311a6 0x1a5428181911212 0x1a3432c42798526) (w 0xd9c1d68695053f 0x151a491c0630612 0x842eb89b5866e 0x248c313842b136f)))) (q (q (q (w 0x158c2af826104d2 0x1a540a8862d0ac2 0xe8c10981df03ae 0x2424184836707ca) (w 0x26da130c06303c2 0x234c13a8923849a 0xc241b383e50746 0x5ec2eb49b78c5a)) (q (w 0x10ac4dcc0210baf 0xd9c1f283a30c4e 0x26dc132862d0612 0x784109890904c2) (w 0x158c2b0869503ae 0xa7c0a880630abe 0xd9c1d681df0d2a 0x18c0f089090612))) (q (q (w 0x18fc14e82d284c3 0x1a542af826108ee 0x9860ef81d70c5a 0x1ec07581370219) (w 0x109c47588f108d6 0x18b4232836108ee 0xc240a8806311a6 0x9e60f0890904f2)) (q (w 0x9cc137824d1371 0x98c491429d8c5a 0x114429f860284c7 0x175c010817f0856) (w 0xa7431e826304ee 0x18b42b085630abe 0x1a540c8815111a6 0x98410981d70a06))))))) (q (q (q (q (q (q (w 0x9e41b383e50746 0x18c0f089090612 0x98603d810c8323 0x1a143ee89a50fd9) (w 0x79c16382ad0556 0x11fc1b383af07d2 0x18fc13981fb08ee 0x6441498249123e)) (q (w 0x54419f830911a6 0x18b42b1855f00c6 0x98e26f85108323 0x646232819111fd) (w 0x96a13cc0d7021d 0x183c485429d920a 0x11961fe8512853f 0x1a3434f88f30fd9))) (q (q (w 0x175e09b89448ac3 0x1584354463d80f6 0x1ec4a245618d2a 0x23ae03d810e91a7) (w 0x180a478c4bf0a21 0x1ec4a448ff8446 0x1eb426f87b69213 0x10ac1288626923f)) (q (w 0x2516210890a9247 0x6460c8856112e1 0x1ea2175c2eb0d09 0x37c4c84561832a) (w 0x26de25b8664934b 0x189a4dcc42708d5 0x1c92158c2b30562 0xace27583a1114e)))) (q (q (q (w 0x25e2175c65505d5 0x25e613988a78596 0xb520fdc1fb05a5 0x150a168c2d103b6) (w 0x113216ac5470796 0x1a7442d49bb861e 0x109c22849bd8322 0x26f634689bc937f)) (q (w 0x14ca4e0c4c50cc9 0x11524e1c25d0c1a 0x271e06f89c5898a 0x272631584770c7d) (w 0x154a2d2c5a50c7d 0x27124e5c4610c16 0x131421d49cd81aa 0x11e4209838a939f))) (q (q (w 0x274e290856893a3 0x26124eac4ef08d1 0x26fa4bfc24912fe 0x13b4234498588e6) (w 0x10bc23649d7885a 0x1d624edc0f713b3 0x229a3acc07b00ea 0x15224eec2cd10f2)) (q (w 0x1d2c37e49df861e 0x270632189c08dfb 0x9c24f0c0eb1161 0x278e0ed824b02fe) (w 0x279603080630511 0x25a405a803d101d 0x232a4f3c24904e6 0x155a2eec5db0bba))))) (q (q (q (q (w 0x104c1c949e98c16 0x27b6290856693d7 0x27be0c280eb0511 0x18fa4f8c4a70899) (w 0x7ea4f9c5870c52 0x7ee13a82730556 0xa12110c0950441 0xb8c14249f58336)) (q (w 0x27e623989b893ef 0x27ee018803304dd 0x27f62c185791041 0x23624ffc34508c1) (w 0xc3c1c048d9842a 0x185431182749403 0x1ad635a800c9407 0x281629085850ad1))) (q (q (w 0xba2503c19d0511 0x77c16942e985de 0x18dc0bd82749413 0x283610d82849417) (w 0x92444382170511 0x284632881e7141f 0x9d2509c51d0aa9 0x1a5c3f549819302)) (q (w 0x285e1568626942b 0x155a50cc2d70509 0x28761a28a1b8a3a 0x221a496ca0f1259) (w 0x25c1f84a1f85c6 0x1144195817e9443 0x163c1c84a2384ea 0x3c0744a258826)))) (q (q (q (w 0x17c1424a27802e 0x173c19385409453 0x28b606f89ce9457 0xa2a517c5210ac9) (w 0x190c33c4a3185c2 0x28961af8a249467 0xc841d0891d0dfd 0x152630d8548923b)) (q (w 0x17c232cc5bf0cb1 0xc241b545f18b76 0xda6184836886d7 0xd9a291c30d0a45) (w 0xc2c21943678612 0xcf6183833c8867 0xce2448c3071121 0xc1c19d4339860e))) (q (q (w 0x226e23c889a8677 0x5fa0cfc151033d 0x53c0be417f829e 0x6060a7818082fb) (w 0x23a20c1c14f0305 0xa3c50f48e98b76 0x23660a788d8943f 0x17222e5c5b10b95)) (q (w 0x5240c545c98b62 0x6360a4818c8317 0x1092123c14b048d 0xbfc19144258606) (w 0xc8617f83208647 0xd4a1a7c301069d 0xc041a843538602 0x58e0a3816286a3)))))) (q (q (q (q (q (w 0xc7a2f0c5b30bc1 0x16cc2ef431f85fe 0x147e2da851e8bbf 0x59a0b2c14702c9) (w 0x3e445c4167828e 0x140631a85009173 0x25fa4c4c62f1311 0x18d44da497f8526)) (q (w 0x28762b98a1c936b 0x278a463c613118d 0x13941ee49e383c6 0x24361d8890c87bb) (w 0x322eec5b30bb9 0x1aac00646b38d66 0x36358800c8d57 0x752358c6d703a9))) (q (q (w 0x1b740ea46d78db2 0x1b66376824683ab 0x91a36ec6ef048d 0x1bc412346eb8dd6) (w 0x1bb638683a0848f 0xe82377c70f0741 0x1c541d046f18e26 0xe8638b83a08e1b)) (q (w 0x1092387c7230849 0x1cc428f44258e42 0x1c56397851e8e27 0x1af228fc72d0a3d) (w 0x1d2438246bd8e92 0x1c5e3a4873a8e0b 0x1bb2358c7490d61 0x1d2421246ed8e92)))) (q (q (q (w 0x147e3a4851e884b 0x1cd235dc74b0d75 0x1d2c35547218e96 0x1b5e3a586d68d57) (w 0x1bba375c74b0dd5 0x1d1c36246ef8e96 0x1b3e3a386ce8d8b 0x1c2237fc7470dfd)) (q (w 0x1d1c36c47098e8e 0x1c3e3a3870e8db3 0x32363c7410d8d 0x1d040ea400d8e82) (w 0x1bc63a086f083ab 0x1c7a380c7290e01 0x1ca4393471f8e52 0x1ace39486b28e47))) (q (q (w 0x1bda386c7290e19 0x1be436546f78df2 0x1b5637c86d48d97 0x1ba235cc6f90d71) (w 0xeac01046e98df2 0xc2e18580208757 0x82183c3070041 0x202c01046f98eea)) (q (w 0xbf617e80208e4f 0x82184c3090041 0xe94010430d861a 0xec61d88020874b) (w 0x82394c8010041 0x1fd4010472d8fe2 0x1cc63eb80208e5f 0x8239ac8130041))))) (q (q (q (q (w 0x1fe4010473b902e 0x1d1e40280208e83 0x823a4c7fd0041 0x1d5c010474b8f7a) (w 0x7e00f83b48043 0xed23abc7790769 0x6c1da4015802a 0xed63cc87568037)) (q (w 0x1be2291c1550a45 0x1e5c39346f9828a 0xbf63bb82fc8e4f 0x22e2186c1550619) (w 0x18b44bf4757852a 0x1c4e0a687128eeb 0x147a38ac14d0e29 0x1e34394451f829a))) (q (q (w 0x1cb63be872c8e53 0x1cc2397c7810e5d 0x1e8439a47318ee2 0x1cee3d2873a8e6b) (w 0x1d1a3a0c7850e81 0x1e243a447478f22 0x1d2e3b6874a8e93 0xa2a010c74f0041)) (q (w 0x5744e1474f92ca 0x1e660ae85368ef3 0x1ef60ae88d504b1 0x1f5e2c1857f103d) (w 0x56c12282431225 0xe4a3f8c25f04b6 0x1fd6209859b0656 0x5400d801f101d)))) (q (q (q (w 0x6542b447f990ea 0x260416982728ffb 0xa1a32ac61f0caa 0xf04465480185d2) (w 0x14cc29a85b103de 0x1efc1a287c8900b 0x108c1a386ac9017 0x9d2409c45f08c6)) (q (w 0x18cc124881782de 0x20ac2be88669173 0x1956309865492cb 0x25fe3df857d0f8d) (w 0x270e432857d1051 0x9c251ac1950acd 0x278c1258a37807a 0x28e637d831e93c7))) (q (q (w 0x28ee29986050cc1 0x28f620f841d1221 0x43a51fc4b91315 0x55c29a4a4181aa) (w 0x10e4063860b04de 0x1a451e4a43887e 0x239e473825a948b 0x244e0c381891225)) (q (w 0x291e0ab81850349 0x29261248969050a 0x278e12589e304e5 0x43a471c4db11c5) (w 0x51c0d24a4b81a2 0x3d40624a4d8292 0x3435f4a4f885e 0x294e0268a5181e2)))))))) (q (q (q (q (q (q (q (w 0x43c21d80711489 0x2922522c4b901aa 0x254a524c2e1051e 0x9241478a5581fa) (w 0x2966293861094af 0x12a452dc4db0a21 0x6944f7810894bb 0x297e147896893df)) (q (w 0x9da530c4a70a21 0x29960638a6382ae 0x12b452d4a678492 0x29a61e6809094b7) (w 0x29ae1ae80e3060d 0x6a406480d114a5 0xc7a529c10f021a 0x29b6298853302be))) (q (q (w 0x9cc0ab80c713dd 0x27be124828f12d2 0x1cc208fc0c9023d 0x39417e4a6f81ca) (w 0x134445d4a7181c6 0x6c00f873094e7 0xc541c04a75802a 0x6c39d4a7780f6)) (q (w 0xbea53cc87d002a 0xa3c1434a7b851e 0x29fe52b87e094fb 0x1e2a53dc2e114f5) (w 0x2a060a3814d0a66 0x14d4147815712d1 0x2a0e17f83050ffe 0x2302542c0ff0e75)))) (q (q (q (w 0x12dc28a48c181f6 0x2a262db8660950f 0xaca545c475089d 0x2a3647e86650c8a) (w 0xacc36f82a50cf1 0x3ec46d4a8f8e1a 0x2a46323866491b7 0x18e444e4a93857a)) (q (w 0x3d407d880e913b 0x8241058678952b 0xc0c17f8438952f 0x824105867c9533) (w 0x52402686a69537 0x334297810d034e 0x10ec21c807501b2 0x1bb438f841d07fe))) (q (q (w 0xf542e587330e6e 0x2a6428a8511077a 0x7bc09b8a9d8b62 0x31c0874a9f86da) (w 0x55c0d182771543 0x7442da88050492 0x2a8e38d86ef03a6 0x1340d3824914c5)) (q (w 0x31c06683a10d6a 0x1d4087810d0fca 0x9da531caa307fe 0x1340d34aa38492) (w 0x482552c069021a 0x1bbc0e5808d01aa 0x4861ff871b0d76 0x482553c0751481))))) (q (q (q (q (w 0x2a9c54c8a63056e 0x4841cf8a448243 0x145428883d514ae 0xdb454c8633026e) (w 0x24a418e831b1502 0xf545224121953e 0x21dc09b85150a22 0x2a04494831b0242)) (q (w 0x1b92090ca99153e 0xef411385cb0e42 0x1ccc2e54a6383de 0x7bc1de8a9f8dda) (w 0x10744904aa98b62 0x2a640f78aa9153a 0x2a7628a851107aa 0x14441ea831b1489))) (q (q (w 0x208c54c8a810a2a 0x4dc54e8929062a 0x16c454f41218242 0x2a7e19f837e953b) (w 0x69a555c1ef1539 0x177c33b4aad82ae 0x7ac40286050a3a 0x1b9439e82270392)) (q (w 0x1ac43714aaf8dde 0x1bb438c46b1844e 0x29b2559c3ff1563 0x1c6c37e86ef060a) (w 0xd6c2344ab587fe 0x2ae60f785ca956f 0xb418f86b50e05 0xa3c1394abb85fe)))) (q (q (q (w 0x2afe0638abd8492 0x16d45364ac1821e 0x1bf43908ab9156a 0x11aa390c3ff0e36) (w 0x882536c42708ea 0x179c0cd822185da 0x1e0441b883303ce 0xb3c1648a6d0eb6)) (q (w 0x43406380eb1546 0x14740ab81a3021e 0xee41de85310a6e 0xdb431982230e42) (w 0x1f6c0758a6c8eb7 0x136c3ad8075021a 0x20f23adc3d509ae 0x135c07e8a6d0d0e))) (q (q (w 0x2b0e016810e956b 0x48452b875b1569 0x1d6e09b85110a2a 0x2ad618082ff12ad) (w 0xd9400f80150e59 0x189c410864f06c2 0x14c4238851b0a3a 0x3f41db83b90492)) (q (w 0x20943908aa9084e 0x1c8631987ef1032 0x3c42da86c10741 0x89a360caa50a66) (w 0x1bb40f386e3040a 0xb243f287710fce 0x55c0f58aa3059e 0x2aa406380ad0d82)))))) (q (q (q (q (q (w 0xfe455a810f021a 0xf5426b872100f6 0x14ca390c4db0c66 0xff43ec4aa38b6a) (w 0x2b1634387ec9553 0x2b1e15486d90db5 0x295c55487211589 0x145428881210eb6)) (q (w 0x295c3f54121826e 0x3fc07b87348e43 0x220c34887ea8eb7 0x4860908720958b) (w 0x170c11386e90741 0x198454b81ed0b62 0x190c47e84db09c2 0x1ac415386108e43))) (q (q (w 0xc0c3b98807060a 0x23f43908a9703da 0x16c454447218c86 0x14a42ab85de9513) (w 0x2a94026804f151e 0x43406680f10012 0x2a5c3908075021e 0x1bc435f88fd03da)) (q (w 0x136c54c870d0e86 0xf5432186610b86 0x232a547ca890a2a 0x1afc0788009057a) (w 0x2a0a35fc0ad0de2 0x1afc3f987d50c72 0x1c8403a810f021a 0x136c28a83d51512)))) (q (q (q (w 0x23f40f682b7152e 0x2a3c32186610b86 0x177c28e86108d7f 0x5240a381a68e43) (w 0x2a3e0f686669507 0x2a245224ac98b8a 0x291654c851507aa 0x2b2e2e1831b1251)) (q (w 0x1c7c1ff4a45948a 0x2a0c113807b0dce 0xf545648a45039a 0x29165538acb0a2a) (w 0x2b245448a930d61 0x1c6c3758610959b 0x2944027895707fe 0x2b40af852f0a52))) (q (q (w 0x954087810d034e 0x1aac046811e8dd7 0x1a41ff871b0d76 0x1bac046c07b00e2) (w 0x191424984970cc2 0x47e1ea8a890566 0x1f54159c6911029 0x198208fc515023e)) (q (w 0x1aee2e183b912ea 0x2b340e78207023d 0x4dc28a86bb1592 0xc7c38086e6823f) (w 0x2a0c29a822700f6 0xc0a3814d039a 0x145435d8ac9023e 0x14a4308411f826e))))) (q (q (q (q (w 0x3443568aa50dba 0xe7432284930cc2 0x75436d872309d6 0x2a2412a8a930dbe) (w 0x43c0868a83015a 0x291408f8075044a 0x4dc28a83d50d7e 0x1fb208fc1211592)) (q (w 0x47c4cd412189fa 0x7560278556823f 0x89603880d9021d 0x28f21cec51d0a65) (w 0x2a6421d843f0636 0x23b44ee826e89d7 0xf7c2a94529851e 0x2b0a375c3d90dcf))) (q (q (w 0xb3455e497580e2 0x1340ea4a458c66 0x2b0e1dc831e83ab 0x7360e68a631501) (w 0x69a564c51d0a61 0x2b3e0c68acd80f6 0x1f9c319891504ed 0x92429487eb0ee2)) (q (w 0x2b461fa87108a53 0xa3c31982cd12d1 0x2b5643b87e515a7 0x43c07580c70a51) (w 0x287c4414529821a 0x12f43774ad795a6 0x14a410282270dca 0x55c0f581a315aa)))) (q (q (q (w 0x7241e18a9c8dcb 0x14da402c8050a66 0x1ab256cc3bf0786 0x19e256dc7110192) (w 0x89c2ef81c905b2 0x1bd43748743152e 0x1bc41d0870d0c0a 0x2aac1ce85330b6a)) (q (w 0x123428386e515b2 0x1a643ea46e589c2 0x47404e46f19022 0x2b40af8a510096) (w 0x2b6455586c08097 0x43c54180ad0096 0x13843728075021a 0x12e2838505091a))) (q (q (w 0x10dc24780af0849 0x2be07e828c813b 0x19dc56383d70e41 0x2b438b809d0cf6) (w 0x43408786e30c96 0x68c56a82270d62 0x2a6c12a815703d6 0x1b545678ac2823b)) (q (w 0x1cf43a284a90dfa 0x19dc1eb85df155e 0x14dc30285b512ea 0x474552839d0a66) (w 0xeec54d8a63039a 0x109c545411d8a26 0x18cc55387db0347 0x283c14787eb1552))))))) (q (q (q (q (q (q (w 0x31c08680eb0a52 0x20120e6c075021e 0xb5c471867b0c0a 0x55c0d38185051a) (w 0x43454180eb039a 0x144c08e807507ee 0x9240258a9b026e 0x12e378811f094e)) (q (w 0x16c455c86e10e71 0x16dc2d98676823b 0x109634c87ec839b 0x1a4444144378d0e) (w 0x14a621b8ac4891f 0x20ea360c3c30a61 0x18e40d146e38c72 0x14a20d1c8291076))) (q (q (w 0xd6c2b2404b8096 0x1bd62f1858f0dcb 0x114a37ec51d03a9 0x1ec1bf4717884e) (w 0x144c1eb86768e43 0x16c4551480589c2 0x25d61248a7c91c7 0xe02531c041060d)) (q (w 0x12fc0254a7d87fa 0x38c394404b823e 0x11b444e844f06ba 0x207a08fc42708ea) (w 0x42403d80c71516 0x43a40fc427021a 0x29960348aa514ca 0x2ce06680b30875)))) (q (q (q (w 0x5400f801b0e51 0x12e0258a7e9517 0x2a3a53fc5c90cc1 0x178c3424a8f83de) (w 0x57c03881aa9537 0x109c23a88b29547 0x1b8e31986e2954b 0x113c2258a6b08d9)) (q (w 0x1f642138475113a 0x25d4535c7710fb6 0xcb438b4aa78dc6 0x291439887db0fb2) (w 0x1b8c0d180ff01ee 0x29be53787da8347 0x68a554c0e50e69 0x1ec55380eb132a))) (q (q (w 0x3dc53781a2932b 0x68e3718a6b01fe 0x92414681850351 0xfd45004947928e) (w 0x1340638adb0e2e 0x6a4253810d021e 0x1f943b787d51546 0x129c3ed81a300f6)) (q (w 0x27720d1c4bf0dc6 0x27bc4eec2cd0f42 0x2656371899505be 0x251c16f89dd1581) (w 0x1b8c25381a3132a 0x12c25684bd097e 0x12b62f1856a8347 0x1b8e0878a670355))))) (q (q (q (q (w 0x68e09b84b90345 0x298a4a3c2d70cf5 0x13dc00d4995829e 0xd7407d846f09f6) (w 0x112c0718325060e 0x1f6423a889d089e 0x280621387710fce 0x3ac531c4d708dd)) (q (w 0x280650087da94cf 0x1ec5268ab514a5 0x29ae3f38a7494a7 0x28060258a531401) (w 0x280650086390fb5 0x28024f7c2cd13dd 0x1ab438e4a0194ae 0x1d427583ff019a))) (q (q (w 0x2a32537ca9900d2 0x24a2371c6e3056e 0xffa53ac3b9077a 0x1a403a86ad0e3a) (w 0x35421d810f083e 0x145428883d514ea 0x2a9e52682251532 0x3ac531c33f14c5)) (q (w 0x1224086837d0a22 0x2a9c1b6807b062a 0x10d40d1804b0a06 0x14bc3304a019402) (w 0x28f43888439092a 0x6a4059804d0d5a 0x2a24537810d0356 0x29be1ea8a99044a)))) (q (q (q (w 0x10e42d8804d1479 0x24a408681a91532 0x3641c08a7507ea 0xc540d58147021e) (w 0x4dc500492980f6 0x2a6611f87669403 0x1bbc16284970119 0x12c52687d5151a)) (q (w 0x1d41ff871b1512 0x145428883d50d76 0x18e437144978346 0xf5454487db0faa) (w 0x1b8e28a86bb0a22 0x12c371807b092d 0x3ec1d544978346 0x22741aa846f01ea))) (q (q (w 0x1344265847514d6 0x1dc43ec87eb084e 0x280428884d70fb6 0x12c52984970346) (w 0xf2426a449794ae 0x24a455346e388a2 0x68e24b81a30096 0x68a24bc63313dd)) (q (w 0xd841f841a3826e 0x13ec04b84090bca 0x207c075811e9253 0x7c184411f8c72) (w 0x27be0d187e0903f 0x28061dc83bd1119 0x12fc47e82b71491 0x1cdc2e44a498c72)))))) (q (q (q (q (q (w 0x28040fa8a538e1a 0x12dc28a88fd0cc2 0x20c2546c64314ba 0x190c4028a8d1492) (w 0x1a4443387ff10be 0x2a363a285de9493 0x4dc524849710c9 0x12e02581a313de)) (q (w 0x42403480b314a1 0x89425c80d5021e 0x1ffc3c5811f1062 0x47e025857f0fae) (w 0x109c23a89ad08d1 0x11c420c89a68347 0x20c428880fd09ae 0xd6c08f84a70346))) (q (q (w 0x1f5c2bf857910ba 0x1992025c1370096 0x13c528411f8c8a 0x2b4112831506fa) (w 0x15fc03d810d021e 0x125e2f185668347 0x1f5e2f3819b0acd 0x29ba418c04b0fb9)) (q (w 0x1d020d1c82d0346 0x211c00f80150036 0x2c403a808c90bb 0x31c356810f0212) (w 0x1e0c1248abd14ca 0x68c31c82b70fee 0x1aec2e287111546 0x23f433084db0d7e)))) (q (q (q (w 0x201425f85110a2a 0x21143fb87830c86 0x15fc4188691109a 0x212a046c04b1082) (w 0x20c404680b18d32 0x1982025c1370096 0xfe428a408d8b86 0x1afe02587e88347)) (q (w 0x1a12418c07b0701 0x260451149ad8c36 0x227431c824d01c6 0x27be0c281a69303) (w 0xdf2511c41d0871 0x147429a4a498632 0x1afc52b884894cb 0xef4330404b8096))) (q (q (w 0x11d42138ab68d7f 0x2a409180a494df 0x163c1ad83908247 0x101420687f8954f) (w 0x17dc26983ce9557 0xfc00a808f0b82 0x10b418586610aca 0x79c2388621085e)) (q (w 0xa241738191033a 0x24a44c38a0f125a 0x20ac32184b701fa 0x1a5434688191052) (w 0x18b4281858d1392 0x1ec412877d0eb2 0x1dd2047c2930492 0x24341848659055a))))) (q (q (q (q (w 0x11a431380ff01ee 0x11dc34a868d08d6 0xf3e124862d084e 0x24b41448a27033d) (w 0x148c1e780fd141e 0x1df431681a1011e 0xa4c124807b104a 0x196415689e2811f)) (q (w 0x16342918627093e 0x109c4e486950d1a 0x266440c43cf8c5a 0xa4c04784d7079e) (w 0x1ec41281a10492 0x11441e4833a811f 0x4407183cf889e 0x1d661d684d489a7))) (q (q (w 0x12a3bac3d50a21 0x2a84496408f811e 0xc3c1be490d81fa 0x278e2c08a769253) (w 0x1dc43f382931219 0x23e025808f0c5a 0x1c32486c01b1329 0x1c4253bc4e109b6)) (q (w 0x1452557c4e109b6 0x12d40d14ab5894e 0x21f400f8a788347 0x2ade25b851094f3) (w 0x1a1255cc0fd115d 0xfec28a4ac187d6 0x23e52b808e87f7 0x2b0e0a9814f04e1)))) (q (q (q (w 0x11c2563c61f04e9 0x2b560758acf867e 0x2b6623886210ad1 0x290e52182b712d9) (w 0x23a56ec23f0ec5 0xd7440f408f826e 0x38c184481f86aa 0x2b86213889c95bf)) (q (w 0xcf646b833d071d 0xe22291c5bd0a45 0x12a01ac391006a 0x38c22848d78526) (w 0x28de51b827295c7 0x11ec31688d70b49 0xc2a047c04b011e 0x190c33b48d7885e))) (q (q (w 0x2b9e1248ab895cb 0x1f72574c2ed13e9 0x12e025869f011e 0x273a047c07714f9) (w 0x4540984a7d81aa 0x2bb61a186e695d7 0x2bbe18985c30a61 0x144a578c34306f5)) (q (w 0x1441a746eb8dd6 0xc84380873695e7 0x7d40168af58b92 0x14b45114af78876) (w 0x170c18d888c95f3 0x1dd63ba851495f7 0x2bf61eb83d30aa5 0x1cf42f046eb8dd6))))))))) (q (q (q (q (q (q (q (q (w 0x2c060c7828495ff 0x10fa581c16f038d 0x1552582c31d01b2 0x190430286850bb2) (w 0x26f42b34b078cca 0x5fa4dec6750aca 0x4ec2324b098656 0x2c2e1f4836a88cb)) (q (w 0x1512586c2b711f5 0x1a643d44b0f8b82 0x2c261968b089623 0xc82589c3f30719) (w 0x114a190c6a70df6 0x27a44424b158852 0xb5c075828b030a 0x15dc44489e9912a))) (q (q (w 0x5dc2a14b17868a 0x6442b34b198ba2 0x14842a14b1b8aca 0x283610e8a0c963b) (w 0x261a58fc42708d9 0x262a514c2491452 0x17c0cf498b862a 0x3b407786b49643)) (q (w 0x204e38883a11026 0xe221eec3dd07c5 0x112a1f1c47b06b6 0x11ec31f4b23884e) (w 0xe4051459f8b3e 0x247e52b891e964b 0x2c9e23e832b0895 0x2c7a594c4c51315)))) (q (q (q (w 0x13642884b1f81fe 0x124c21d4b2b8956 0x36c21e4493891a 0x10f2596c2ff0606) (w 0xbfc1818b2f81aa 0x2cce29086269663 0x190c3084b358c52 0x290609b8a40966f)) (q (w 0x35459cc1370211 0x2cf609b85149677 0x1dc0e282390ea9 0x34c084475580ca) (w 0x15925a0c137167f 0x15fc29a4b4386ae 0xc0c180890a968b 0xc0c1808460968f))) (q (q (w 0x7c00a82fc9693 0x2d362c1837c9697 0x2d125a7c2ff0602 0x2d1618282ff02ba) (w 0x1fda5a8c1ff02f9 0x1ec5a74b5388c2 0x2d561958450969f 0x2d5e1ad84130069)) (q (w 0x1fca5accb310fe5 0x1dc0874b5b965a 0x2d7e5a387fa96bb 0x114244fc2c3113d) (w 0x113a1e4c44f0792 0x17642a946e38dc6 0x11a4030846a96c3 0x2d961b1846e96c7))))) (q (q (q (q (w 0x8f40e04b6781f6 0xce42a34b6980ca 0x2db602f846c96d7 0x15024dec5e31379) (w 0x18d45aa4b6f8656 0x11d43188a7296ab 0xd8c2384a73884e 0x2dc603a810e86c7)) (q (w 0x2d2a5b9cb4f0fdd 0x2d525a5c8090036 0xc041be4b758856 0xd6c2b54b7785fe) (w 0x43c47b851496f3 0x166c195838891ef 0x15125bdc355080a 0x6842d64b7d82ae))) (q (q (w 0x2c8e1958b228b5b 0x15025bfc42d08d5 0x2d442a04b818c42 0x2d4630b86210a8e) (w 0x17825c1c5d10a89 0x6142ab4b85841e 0x3ac0c288a8970f 0x242c2308a1b102a)) (q (w 0x2e262b883030602 0x15fc40181950f55 0x2ddc3f74b8b8ae2 0x2e3e0ca8288971b) (w 0x180a5c8c4a70ce5 0x18dc13a4b93878a 0x7f40be4b958492 0x200c2bb855683fb)))) (q (q (q (w 0xc141808185032a 0x2e662bb8552972f 0xa325cdc5d10a85 0xa441394b9d85e2) (w 0x2d2c32b8922973f 0x5b4198899503ce 0x20243bb85430a82 0x24c45a54ba18c6a)) (q (w 0x2e842e885cf03ce 0x159c1b083650bce 0x1ddc2908635140a 0x6542c884271012) (w 0xa440b88b949263 0x2e5c0758a309697 0xa54181830108c2 0x1d542bb8b76972b))) (q (q (w 0x1fdc498859d1006 0x1eac14a8b95172e 0x2e723aac7d5169e 0x154c0c285d91236) (w 0x242c159491b8aae 0x11d423e87f70ff6 0xc0c18087550fde 0x14d2159cb590faa)) (q (w 0x25e23aac30505fe 0x2041428a7105be 0x2e2c3f787ab11de 0x20243bb857d0afe) (w 0x24c614786390492 0xa2c07580ff16a5 0x229c53882df0332 0x1d540ab896904ea)))))) (q (q (q (q (q (w 0x92431c828f1262 0xc0c40487770602 0x1dde59887f30ffe 0x6fc03285a91719) (w 0x55c14a823b037a 0x1d562be8b970eaa 0x200c07588ab1029 0x1fec5c484611216)) (q (w 0x1fbc23a847d0fee 0x2d143d582950eaa 0x2cc43f987770f76 0xc043ea82b30ffe) (w 0xd9446b42b38606 0x9c23aac46f08d6 0x23223bbc1710496 0x12341d047ef8452))) (q (q (w 0x1040be48038786 0x155c107818a9157 0x14843fe48c98aa6 0x101e2038a2091af) (w 0x24c61bf81050a25 0x6a4b6c4b712d9 0x6f24bcc4030816 0x2c8a510c03d0062)) (q (w 0xb043324a718c6a 0x5ac11981c09647 0x162c46b40838106 0x22ee26688ba91af) (w 0x1e2a598c4190c21 0x15e42b887691696 0x9cc05a86f896a7 0x2e2607c86f896b3)))) (q (q (q (w 0x2a0a5c5c2e10edd 0xd142ab4a8380f6 0x2e5607e8782971b 0x1dba580c2df1601) (w 0x5245c64b978d3e 0x16743b44b8d829a 0x15bc2cd877b1506 0x19418789d09743)) (q (w 0x12c0d3833f0f0e 0x163c3b4878f0aae 0x14d418a877b0b52 0x106c3c18ba10f16) (w 0x51c0a581490c22 0x2746321856f029a 0x176c3768421069d 0x1c143c785550aae))) (q (q (w 0x170c18f86fb0b1e 0x18443c58a810a6a 0xc0a581491742 0x1dcc0a681470012) (w 0xdb4321856f0f26 0x39440b400393a2 0x231c13940098c72 0x92407b80e3141e)) (q (w 0x233a1a7c2910c72 0xd3c37c86fb81fe 0x2e343c186270012 0xa442c8878f0a46) (w 0x184454184190ed2 0x18e4001877b1742 0x52c32189d10efe 0x15bc124814d028a))))) (q (q (q (q (w 0xd3e23a8ae08007 0x2d62382c1930df1 0x4cc4d44773946e 0x1e8c348876e8f27) (w 0x1a643cf40038006 0x221a001c76f0006 0x70a40bc2911716 0xa0c5c4816f0062)) (q (w 0x231e05a82910006 0xc40e3823b0edd 0xa1402f86f902de 0x92440b80b5118e) (w 0x2cda40bc2910006 0x18cc3bf879f0836 0x231e0a6814b0c72 0x221c14280bd0e09))) (q (q (w 0x5a40f382db056a 0x9cc137861302de 0x9243ca8145114e 0x2c043b788170522) (w 0x2f612482910ede 0x1dec2538b0908a5 0x1dfc3b48a8311fa 0x1dbc522879f1382)) (q (w 0x1e6c5a982b7017a 0x135c22f4705972e 0x2e5450748178d0a 0x26a60cd89ec919f) (w 0x1e8c3218b310e09 0x1dbc522879f0d22 0x75c0a5827304ea 0x205a382c14d0492)))) (q (q (q (w 0x231c3bf87a30836 0x85c38286130c72 0x283c0758249141a 0x28341104217919e) (w 0x66c10b878e8443 0x88c03a874d0442 0x51c0a48a4d034e 0x85e05e87690492)) (q (w 0x15fc3c789a90f15 0x92450682170af2 0x1da40018b970f36 0x28c3a64217817a) (w 0xc408481350f26 0x84c0cc86f9006e 0x2d407580c70432 0x1dba051ca0f042e))) (q (q (w 0x924051828505be 0x85e1ad8a048147 0x160c2bf877b0f16 0x28c147876e8443) (w 0x10bc49b801e8147 0x150c2a08995064e 0x3f423847058b9a 0x19dc20c84d70f27)) (q (w 0x1c143cf86430c22 0x15943d185d90bca 0x8841ad86f5033a 0x14840a687950296) (w 0x15e43c7857f0f16 0x249a110c5830ef6 0xcac5938541094e 0x106c26f877f0f0e))))))) (q (q (q (q (q (q (w 0x190c30886770832 0x52c2ec85e30f46 0x7a40bc521029a 0x173c37c81e70cae) (w 0x14042a0817b02ee 0x184420d877f0656 0x1e540a2814b0c82 0x67431b80a3029a)) (q (w 0x14842b283570ace 0x1dec001857f0f16 0x1e6c2bc878f0b06 0x1be605e8769172e) (w 0x190c26b89a30f45 0x189c20c861108ba 0x205c2b2833f0df2 0x1e3c290814d0296))) (q (q (w 0x1e0c2c1877b0af2 0x15fc3c586370442 0x1e6c00180bd0ed2 0x10e237cc249172e) (w 0x194420d88179722 0xc3c19581e70efe 0x17342a1854102ee 0x1e0c37c879f122a)) (q (w 0x9243ca81450442 0x148400186370146 0x15e43c7857f0f16 0x2f43b485830ef6) (w 0x1dca110cb970f36 0xa3c12488c701f2 0x5140518795114e 0x117a37cc6910f46)))) (q (q (q (w 0x1be43b7479b916e 0xcac29a878a916f 0x1dfc23e8393061e 0x1dfe0a681470836) (w 0x1dfc34d8b370f3d 0x1dfe0a6814b082a 0xa3c33d82d7110d 0x19ca467ca1f0f46)) (q (w 0x117c3cf810514c2 0x19043038643118e 0x1dfc3c384df119e 0x1dbc4538a1f0f46) (w 0xc3ca8145116e 0x2a0c3bd80650146 0x5240d380750e9a 0x2f43b48221028e))) (q (q (w 0x14fc58985128f3f 0x117c52f833f020a 0x181c54088c71216 0x1dfc3c384df119e) (w 0x229c37c8a1f0f46 0x28c0018795028a 0x1d34541877b00ca 0x51c0a481a700ea)) (q (w 0x170405e87690442 0x1bd2082c76f0f3e 0x3fc3b946f98a42 0x1dce0f382db12ea) (w 0xa3c1248a5f03fe 0x5140518795114e 0x1e7e31b8a808eff 0x17043cf877f0edd))))) (q (q (q (q (w 0x1dbe08287830442 0x11e40ce87050d49 0x2a9c37a85e5140a 0x1e3a382c35b0a42) (w 0x180c2ec87050aaa 0x5343ca8149082e 0x5dc3b947058446 0x1c1414788a714be)) (q (w 0x9243ca81450c6e 0x8840518003172e 0x105423c83928147 0x12c29a8787061e) (w 0x1e0c3b780a30f16 0x1d43bd874d020a 0x29340d380651506 0xc0a681470292))) (q (q (w 0xe11080bd0ed2 0x2d52051c1771311 0x1b9205ec42708ea 0xf041bd41058a42) (w 0x5260b481be828b 0x19da0a6c3cb0671 0x290a110c64309be 0x2602382c3150afa)) (q (w 0xb1c3bb474d8856 0x43a163c29b0c6e 0xfac1b34769826a 0x34c12e476f8ace) (w 0xc3b581470ee7 0x4ec28840038296 0x52e0808462828f 0x1dae31a832b08a5)))) (q (q (q (w 0x18fa3bbc76f0ff9 0xadc481477b8532 0x1e0e06389ba8eff 0x20141e986071215) (w 0x1e2e2c689bc8f0f 0x1c4a38ac3050e29 0xc1428f4713860a 0x1e3e1498a288a3f)) (q (w 0x1fd23cac47514e1 0xa4445c479f88fa 0x1fd62b88a1a8f47 0x1bf245bc5711425) (w 0x18d459346fd8ae2 0x231e23a8b7a9173 0x1952401c5b11005 0x15c41ce464d8c9a))) (q (q (w 0x134e31c84d28cab 0x2bea3a6c01d0e99 0xeec04648cf8982 0x240e2ba8a64811b) (w 0x26623acc3a30eb1 0x10ac2694927826e 0x24de2608aca89a7 0x1aea4c0c3bb14e9)) (q (w 0x130450046bb8776 0x266605a89d89313 0xe824ddc16915a5 0x24924dec4a9096a) (w 0x7c48649258a3a 0x27062b88924921b 0x69a4e8c16104b9 0xc824ecc18900d2)))))) (q (q (q (q (q (w 0x1c7c39b43218006 0x27b603d810a8e3f 0x1182500c07b1481 0x28361a2842301da) (w 0xcea50dc5a1037d 0x28a61e480410a7a 0x1474520c3450aa5 0x29364308a8a9487)) (q (w 0x1eda530c0ed08bd 0xd2c4884a718afe 0xc445845d01da 0x1bbc39284e89223) (w 0x1c960728ade89d3 0x1c942298383089d 0xe8425784388707 0x29d600186b50642))) (q (q (w 0x2a0626089630871 0x12fc1fe81390a29 0x1a0634086269507 0x82545c4bf0ec9) (w 0x1d8c00d8015003e 0xb8414a828a9597 0x2b8606d877895bf 0x11ba57dc249173d)) (q (w 0x1d52589c05500b2 0x7400884f101ea 0x275e1ad89d6964f 0x192632484e30ced) (w 0x232a385c70b06a1 0x2cc600184e309ca 0x224a59bc57d06f5 0x188422948938486)))) (q (q (q (w 0xeec28844538c2a 0xc2ee4b538a26 0x1fc600187f08bbb 0x1a9a489c0031225) (w 0xc00646a78006 0x1aae00186aa801b 0x1ad251ec0031479 0xc35646b58006)) (q (w 0x1ace00186b28d5b 0x1b8236fc0030dbd 0xc36d46e18006 0x1b5e00186d68db7) (w 0x2942275c00309d5 0xc4654a518006 0x1ac600186b09197 0x2aea56dc00315b5))) (q (q (w 0xc08e4abb8006 0xe0018812823b 0x117a409c5a10ef5 0x16240824b5981d6) (w 0x2dee2cd8500820b 0x79a5c4c5ab0ef5 0x187c3288289031e 0x7fc0fb86029717)) (q (w 0x1b6c367818a971b 0x16ac23d877a9723 0x5400d87488b57 0xe825cac855003e) (w 0x57412e4b978d6a 0x71401981be973f 0x25be0a8896e9743 0x2e8e3aa836908dd))))) (q (q (q (q (w 0x15a25d2c29112d1 0x1c420cbc19706ca 0x24d25d3c4dd09b2 0x20061458801031e) (w 0x37e26280df0539 0x2e5a49ac2e90d09 0xa440044ba98622 0x974306893c9757)) (q (w 0x2eb611d87b2927b 0x160c5d64baf8afe 0x18d42c48b6e9763 0xd9a5b7c5bd0b72) (w 0x16142b34bb380b2 0x1c443848350976b 0x2eb62bc8bac976f 0x277a56ec07515b9))) (q (q (w 0x16e40d5838102ae 0x209403c83fd0b7a 0x2afc21f40798656 0x22ac03c8837096e) (w 0x21e42a08543061e 0x1a6430082f5172a 0x16e40ee82230d46 0x8fc56587b30b7a)) (q (w 0x2eb41d483b3075e 0xa1203cc69f10ea 0x25542a241dd830a 0x7740d2815704ae) (w 0x2e5443e84b711fa 0x1a8c348860105f2 0x18bc3e6883710f2 0x1e430c86370c6a)))) (q (q (q (w 0x88c34f8875175a 0x16e41d983af0752 0x167a03cc7b305c2 0x1e443042f58c52) (w 0x1f3412481dc80f3 0x7760d581a902ba 0x2b743d9459f8aea 0xb84111859f12ab)) (q (w 0x1f322cfc0790f66 0x25540d5815d051e 0x1e43d985750446 0x2c8414340798b3e) (w 0x2c84142459f850a 0x189a4aac24912ea 0x9242de85bf084e 0x8ec03c49df8c72))) (q (q (w 0x1e42c6886a80f3 0x2c6c3508854957f 0x21ac2de85bb157e 0x1ad438546a180f2) (w 0x2a363708a8c8e17 0x2686146833f1341 0x1ec0d481850acd 0x88c5d8823b0f66)) (q (w 0x1a8443a85bd0b76 0x2afe300807910d6 0x18644c181570a85 0x25d414387cd0482) (w 0x2dbc41b89af01d6 0xcfc37288470b72 0x1b962de85bb0aca 0x29345d78add03b9)))))))) (q (q (q (q (q (q (q (w 0xbe411187b30dca 0x180455f882505c2 0x1a8443a807910d6 0x8ec1d483af0766) (w 0x150c455854080f3 0x189c31c883683bb 0x16f42df84190836 0x1e603c87e685f3)) (q (w 0x78443088bf0a85 0x7962de85b903ca 0xea62de85bb1469 0xa441d7c2490509) (w 0x218431b81e48767 0x7c40fa853283cb 0x16fe44788848a67 0x244a300c6190509))) (q (q (w 0x150a350c243048a 0x92415046e58c6a 0x3f4455c28d0516 0xb5c075828c917f) (w 0x19142578660946b 0x2afe03d81aa949b 0x2b2e0cf8063163d 0x189a56ec06316d9)) (q (w 0x1b843a24b1f8492 0x6d40d685449643 0x6d623b8aca835b 0x1b4a565c6430cc5) (w 0x1f9a369c8c90d66 0x12ac2ee4b6d8d3e 0x2eb60ae825896df 0x29025d7c137021d)))) (q (q (q (w 0x10e25d8c8850c16 0x36c4734bb98836 0x2ef630788849777 0x2efe0af83190a69) (w 0x10f25e0c05d06d1 0x14525e1c0db062a 0x14325e2c137097e 0x16bc55787110956)) (q (w 0x3f45364bc79012 0x135c26f8837108e 0x4ec28a8513096e 0x180c1f984170ec6) (w 0x1d8e2dc85bb00f2 0x15942c1807b153d 0x16f42dd83a90f66 0x1c121d4cb6d10ea))) (q (q (w 0x137c58b45bd896e 0x277c2de88368e0b 0x7965b6887503ca 0x79454fc8f30f99) (w 0x21ac14a8705108e 0x7965b688750752 0x21e43488a9f10f9 0x1f9c35188550d32)) (q (w 0x25561478954953f 0xea417081e5153e 0x180c1f98763104a 0x1e42dc81e10b76) (w 0x1a8c42a869110fa 0x1e63f3869910f2 0x211a0f2c8f310f9 0x2db443a870513be))))) (q (q (q (q (w 0x1f3414d85bd106e 0x1674435886103ca 0x21f434c88790b22 0x21d435188550d22) (w 0x90c12c41e596da 0x78417089548753 0x2d622dcc7e70a9a 0xa3c124828705f2)) (q (w 0x12c26f888905ae 0x2a7c2dc886b0b0a 0x21e403c81e50f66 0x2154348887d0d32) (w 0x19da0f2c7e70d46 0xc7a17cc4e10bb6 0x16e64c1825d01ae 0x2a8c09d8a970d61))) (q (q (w 0x914356807104f2 0x16bc37f85b90486 0x1f9c348887d1012 0x12ac0a345b982ba) (w 0x2f1c557871107fe 0x170c2e285b90e3a 0x5744e0865513b2 0x190c17c88090b5e)) (q (w 0x1a4443e8b6d10ea 0xb5c4aa41478fce 0x1f3402584df1112 0x21843d9886b028e) (w 0x20942cd85a90b1e 0x21e403c856f03ca 0x21f4351869910aa 0x1e60f087e70d22)))) (q (q (q (w 0x51e35a87030645 0x78627884730a31 0x79618a84af1445 0xd1421084e308b9) (w 0x16e61228a508b5f 0x14d22ddcab10801 0x1fd20afc15f063a 0x145238ec189069a)) (q (w 0x1d8e1fc8381077e 0x1982059c0b314a1 0x11523d9c645091a 0x1ad23e6c88b0202) (w 0x198a3f3c0ed01de 0x221a404c6470576 0x1f3455b48258522 0x12fc4cd4837896e))) (q (q (w 0x215620d8a80908f 0x1552430c1850ab1 0x12ec1fd486b8c0a 0x834108855487f7) (w 0x57418a893c90eb 0x21f61f9838a90f3 0x22b649083151159 0x42a02ec05d0251)) (q (w 0x6aa490c06901de 0xd34230493d805e 0x10e24aac7e70d6a 0x1842360c31b0d82) (w 0x1b762db81d30dba 0x1b9e488834b0dcd 0x1174488c3db15c9 0x1b9c38849df89ca)))))) (q (q (q (q (q (w 0x106c00686ad0dba 0xfb4049836a8dcf 0x1b72540c38d014e 0x12bc08f46dd8b6a) (w 0xf4c2548710823f 0x144c22e8b530a22 0x12c421d4a9f8836 0x2c5e17089749563)) (q (w 0x2d663ef86890fd9 0x1a5c3ef4b6d962e 0x3ac25c8b17178f 0x2f2620d888b0876) (w 0x2f2e4e28b170fd5 0x2f2644580eb1792 0x69c0d582070319 0x2f2606a8bc8831b))) (q (q (w 0x2914569803d01d1 0x2f3e21a8bc7179b 0x21625e8c9c50fd5 0x2f444e78bd38d46) (w 0x3b40848507179e 0x10ec24986e70156 0x57c38e8bc904aa 0x35420d851d0d82)) (q (w 0x4243f389bc82bf 0x106c21d850709ba 0x1ad4034810a8d83 0x13945ac46e78fce) (w 0x11840038350979f 0x1bbc3f386e70e0e 0x1b045e780078742 0x10f41df84930fca)))) (q (q (q (w 0x2b4a383c41b0876 0x2db25e7c8e302ae 0xf64272846101d6 0x1c1c5e780070d82) (w 0xc5421d83bf0926 0x1c1e20d843d063a 0xf6423080eb1795 0x271443b4b6d8836)) (q (w 0x2f2c5b680069797 0xefc18a831d0e0e 0x106c21d843d0926 0x1e5e4815f01aa) (w 0x106c00382ff165d 0x57e0758b16800f 0x1a6c383c9c50f69 0x10f418e86c10f5e))) (q (q (w 0x1ea43d887ab0836 0x1e06a8bc9000e 0x18440b381c9048d 0x1b343648491031a) (w 0x1c4c03d83410006 0x1f9c19086ab0d66 0x117418080ef01da 0x6142b44491877e)) (q (w 0xbc3ec81a70b12 0x148424883170052 0x106c22e833f0fc6 0x2f1a389c7e50fc2) (w 0x2cbe20d843b0972 0x1fb45978ae50fd5 0x69c0c28551173a 0xd141908029005e))))) (q (q (q (q (w 0x3ac12a82490e26 0xc0444580ef01da 0x10ec21e83bf08ba 0x1b7424847138836) (w 0xc0407780ed001a 0x9245ce449188ba 0x2db63238662965f 0x1c4e00380d50e25)) (q (w 0xc825e3c2cd14f5 0x3bc0768491068a 0x12461df845d0602 0x614518c28f1461) (w 0xa40178bc9834e 0x95421d843d0922 0x35420d888b01d6 0xe82389c0070e26))) (q (q (w 0xc8436e872107aa 0x3b417f87e7001a 0x28543ef400d88b6 0x341128507139e) (w 0x10f42498921077e 0x106c21d8255000e 0x2cbc3f64bcb8e26 0xbc5e48bca965f)) (q (w 0x954075800d0052 0x24843898493000e 0x106c21d843d077e 0x10542cd838c9793) (w 0x217c41188530ec2 0x1c403a8507123a 0xcfc1ec806500f6 0x2f24230810b0212)))) (q (q (q (w 0x124c18782ff077e 0x1c20d843b087a 0xee428a44158e26 0x214a389c9bd0872) (w 0x35420a47618a32 0xa41b88320882b 0xa41b8891c937b 0x2f26230810b07b2)) (q (w 0x1b042838029021d 0x1b0620d843d0876 0xefc44584931791 0x2f2e20d843b087a) (w 0x1ec43d587a902be 0xe82003c415000e 0x354003415f8e26 0x105645787d2800f))) (q (q (w 0x19fa389c65f04bd 0x904304828705ae 0x5745ac83db1306 0x1f943dc87eb0742) (w 0x2d6620d845d0602 0x1f443e286890fa5 0x3ac2588b58979f 0xc04373843b077e)) (q (w 0x10f444580ed08ba 0xa5acc9c50836 0xd0418084b10fca 0x2d64190841b08ba) (w 0xc0444580ef01da 0x10ec21e83bf08ba 0x46c12f4b598836 0x106c21d87b917a3))))))) (q (q (q (q (q (q (w 0x2f5e34787c497ab 0x2d640178bd50449 0x1ee25acc41b087a 0x1c1508b5901b6) (w 0x1a6c3e84b598c76 0x172a5ecc7c517ab 0x2b840ae825f03ea 0xc043f3873917b2)) (q (w 0x10f41df888b08ba 0x21ea5edc41b0876 0x21dc16c86890cfe 0x16dc0e885b310a6) (w 0x12c408d80031126 0x26f4190810f0682 0x1aac3798bdb0922 0x3bc22e830101da))) (q (q (w 0x10ec21e83bf1116 0x124606a89c50836 0xa3233fcbd117b1 0x271433f4bdb85c2) (w 0x89421d843d005e 0x106c5ac849101b2 0x13944f04225800e 0x1b9c08d83a10212)) (q (w 0x97c2d88241048a 0x124c570815d1306 0x10ec21e83bf05fe 0x2f22248c7b90836) (w 0xbfc49087cb001a 0xf543f283a0801b 0x116c3f383210e42 0xbfc249892101da)))) (q (q (q (w 0x106c21d843d077e 0x16d412286108cff 0x42c5e589bd0b6e 0x3433f8b5988c2) (w 0xbfc24989210922 0x106c21d843d077e 0x18ec00382250542 0x4cc3b083a08923)) (q (w 0x121408783f307aa 0xc841b6807b0e42 0x115c076845b0fce 0x2d6417f892109ae) (w 0x124c4908435001a 0x10f41df82ff094e 0x172a006c41b0876 0x91429986e70e72))) (q (q (w 0x574293898304be 0xefc17f8bd915c2 0x3420d843b087a 0x1c24889c50c76) (w 0x1acc123400d844a 0x3606a800c890b 0x3643dc89c517b1 0x2cc2248c00d000e)) (q (w 0x2f6c15089e10fca 0x97c120824303da 0x61410384911306 0xbc07581a70356) (w 0x10ec21e810b077e 0x3400280d900e2 0x18ec003841b044a 0x1f2c0808a9e800b))))) (q (q (q (q (w 0x3bc4c880d90d5a 0x106c22e830101da 0xd041d0400d9116 0x3bc07687e70642) (w 0x24ec00642258602 0x354360400d8836 0x1c00687bb0f96 0x106c002893b000a)) (q (w 0x2ac2006c7a9000b 0x106c00287a701b6 0x1a643da4341800e 0xe841ed8ae50923) (w 0x10ec1df87b10682 0xc743f3800d08ba 0x106c3d380db087a 0x143d580071116))) (q (q (w 0x1edc34487068683 0x1ebc3d380db0682 0x8921a0c005000e 0x8961df87b10962) (w 0x43c112802f17a1 0x3b40778341137a 0xefc3d5888b08ba 0x1e9c06d843b087a)) (q (w 0x89600280070836 0x424024813500f9 0x1ae43f384610216 0x10ec1df84e50742) (w 0x10f418a831d0926 0x1c1a03ec41b01b6 0x1eac03e87b70d16 0x1c3d380db0f62)))) (q (q (q (w 0x1f60068225000a 0xa40178bd104f1 0x9e606d87ab0fce 0xe8427286930f6d) (w 0x3403e8bcb04f2 0x1eac3d782250926 0x10ec21e83bf0f62 0x106c00287a701b6)) (q (w 0x1c3d389a5000e 0x1bdc16c4007800a 0xe22006c2110742 0x24f203ec58f0826) (w 0x1e450842258052 0xd060ce856884f3 0x124e3208947050d 0xb6c16f815103cd))) (q (q (w 0x19fe03c82870512 0xae012802b0355 0x6aa0c6c6cd0319 0xa9433d46b983de) (w 0x178c51742a58c96 0x1dc4174464b8b0a 0x1c42373c07905c6 0x1512383c4c1095e)) (q (w 0xea23b0c5cd0b36 0x1a1c3e843a98576 0x248634c87de8f57 0xe40fe493b8d2e) (w 0x24f634d885a83fb 0x251e0a981510509 0x264634586890fbd 0x26464c8893d0fd9)))))) (q (q (q (q (q (w 0x27160ac82bf04bd 0x1722508c1870ab1 0x178c5da4a9f8782 0x2b4c3e24ab18a42) (w 0x1502570c8590fbe 0x17540be4b318b0a 0x2cc62908b308bab 0x1f1c3e488a30c5e)) (q (w 0x79e03c81e69147 0x1d3a16ec07905b9 0x1e44b5474f80f2 0x24b603c892c92d7) (w 0x2362453c079114d 0x1e417448d980f2 0x245603c891485d3 0x6a00ac0790029))) (q (q (w 0x1e400f401b80f2 0x207e03c881e803f 0x25e23f7c0790fdd 0x1e4486497980f2) (w 0x24d603c8934921b 0x20024b7c07912dd 0x1e45c5480180f2 0x2d66544887680f3)) (q (w 0x1e343d28ab10f21 0x88c17d4b8b82a2 0x2f2600a874a976b 0x28ca5e5c0f90515) (w 0x29625e8c20f041a 0x1824331465d8cba 0x2f7600f873497b3 0x102c2018979002a)))) (q (q (q (w 0x7c00d874692f3 0x6840024bdf802a 0x2f864aa83a0800b 0x269a5f1c2f10509) (w 0x24e43e949a78836 0x2f9e0c788a697cb 0x2f2600f801b1791 0x16745f4c16d1735)) (q (w 0x16740b68b8297d7 0x200617888009707 0x9625f6c1d51191 0xa440034bef8c12) (w 0x5400d8bdc97e3 0x2fce06d87d097bb 0x19925fac0db0f89 0x2e143fa4bef97de))) (q (q (w 0x53c13a4bf785ca 0x15644284bf982a6 0xf7c1428185032a 0x1fec27482f107b2) (w 0x9244d3848d0986 0x264c00287af17e2 0x1a2434987ea891b 0x1eaa246c48d139a)) (q (w 0x130e24689a7096e 0x123426189cd179d 0x8b411a81e6891b 0x2cb406d86c08987) (w 0x1a1c42c448d891a 0x1cd2246c9cd091a 0x1a4e3da87eb0eae 0x2e92246c68f0919))))) (q (q (q (q (w 0x79a360c63702e2 0x2322173c2ed05ce 0x12e449e47ab8a3a 0x27344d387ed1106) (w 0x1f34288448d891a 0xa543dc47cd8972 0x12343e6493d97e2 0x144c032887c8f9b)) (q (w 0x1b343d5487d821e 0x222c07588bc9327 0x181442a48bd891a 0xd2c45b855514ea) (w 0x1f242ec802306da 0x654342874b1016 0x22a417881850326 0x117430f825109e6))) (q (q (w 0x3bc0768bcf082a 0x1eec3e2888b01d6 0x1f34246841b117a 0x2fc45eb4415800e) (w 0x50220ac7cd082a 0x1a2c17d86ad0e0e 0x9741a582b7005e 0x8c4120885104b6)) (q (w 0x2b7c40088af032a 0x1ebc3fd87df052a 0x10f449c8789000a 0x3b422e82f10836) (w 0x2fd444580eb01de 0x105412a848d0836 0x254c4f042fb8f9a 0x1a3c17d441581d6)))) (q (q (q (w 0x5bc19e882a85f7 0xd140d981b102e2 0x21c456f833f15ae 0x3ac5c7845d106e) (w 0x106c21a82491116 0x6ce00287b7052a 0x120c0d984b917c9 0x106c22b843510b6)) (q (w 0x6ce17d848d0c76 0x222c07582e11049 0x271c00287b70fa6 0x220a19ec2fb091a) (w 0x6cc281833d1322 0x1ff20d9c2fb0fda 0xbee5c786230b22 0x1ff219ec249171d))) (q (q (w 0x12362cb8b8f0c46 0x2d4c3f383d30741 0x40406c851314ba 0x137c445830109be) (w 0x263c20d81b31216 0x188c14244f38836 0x1c1e52288588d17 0x92433f80f30d25)) (w 0x9bc0b4816f0d36 0xd27 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150168177918503742550628840783876),(2,544992735355641897),(3,756671264831758421),(4,7859141737249454235781),(6,274854728576339464525261037626),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(21,468400752277233669),(26,8560262142083443769477),(37,1026920227353051177),(46,8191250673024153862279),(60,76473819184907198273962134),(62,8523409190730717511876),(65,8560068465856640852101),(70,563017030409265229),(71,468427692459982865),(78,1751951388109856789),(81,9335097462319832539309),(87,118210252128422),(88,117660697198678),(89,27808467073959402814881796),(94,1031442526463664276),(111,68725181481013),(130,1071983720276877513),(142,37480722140567033904218156),(143,68725584339004),(144,122609976475774),(145,7674638251220450508936),(160,138549270642784),(162,4021858626415561875526),(163,247613398103503846055725809668),(164,70124486754715918436475046),(165,423386198426525717),(166,1067469673342738564),(175,8275485590897981956027835883208736),(177,10773132750418941878276),(178,10773348923201055662084),(179,10773348927599370608644),(190,810742502202318980),(191,1026915284316102788),(192,1026919682362613892),(193,1026919682631049348),(197,1324083581899038726),(198,118478567704390695104086022),(200,1121523314164293729),(203,8560329705974398263431),(207,1035923583082487942),(209,436895898267099168),(214,8707894634869595381927),(217,4649124500410815144021),(218,75264118741675602070536359),(230,8523702366),(234,468430992672219143),(238,604186074354943536044875022504),(240,8302025743299115614368),(242,563005484866117705),(243,102266259734690),(253,623995531359238163929329189012),(254,98967322140813),(267,1040457422434017446),(272,572025879535558743),(274,468412297619251205),(291,1819486138784964626),(297,9408938480159858057363),(304,40134926139414),(305,572010485164728352),(311,846777897163456660),(316,76473819184912146277613718),(334,563000534983155732),(335,572010484829044787),(338,69825297096763),(344,1099002567986733211),(345,14563614787),(355,1031430430090764457),(360,138551351550132),(362,9003056068993060806820),(366,106115691282594),(370,495453140528439366),(371,12819202210),(372,140200551743650),(373,140203706269883),(378,1121522215726686392),(380,572024229798355023),(381,1040440377923149974),(382,80273342496835),(387,887298196832829572),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(399,11953868503918762827780),(400,247610980104290664207699984388),(401,11953940565911115702276),(412,954875284611965060),(413,1026932878649892996),(414,1040432681140428950),(416,1044962122311188615),(423,968391031363379333),(424,12027736546106405347334),(425,12027736550504854511622),(433,8191322758109539254407),(435,963883583378350214),(436,1035941177416278150),(437,1035945575865442438),(449,4949452701291341583086985149694086),(462,486445941273698340),(464,15053020595190753755202),(466,923326993851793540),(468,68723436593188),(469,932334193106534532),(471,104465954152614),(472,986377388634980484),(473,104465752727718),(474,119860593524899),(484,9002984002601856114836),(487,604183655912936430039030988932),(494,38387453479846891496267846),(496,7933005284632488460420),(497,75264192600710592740270276),(509,563003284902903825),(515,8781650092015966797969),(522,101167016165399),(530,17047724158),(537,981902380739747986),(539,2072702),(550,990910679573102740),(553,1022438075987951764),(554,50583374045204),(562,53332622778385),(578,19949416080169151068422148),(582,8523301094442914881686),(583,138551418142844),(584,106114147385384),(585,9261094285200233324638),(587,1148545463832297638),(592,9371954918370892693659),(598,1148545463832068262),(609,102266461036706),(617,8412688192242479177875),(628,311992929976338370547801489474),(629,262473817100029646078455365636),(633,4464589504579327680597),(636,1148555359906652350),(640,8560320698775009566884),(655,213861857525859),(657,15436906723),(660,1032316),(665,468429893160902701),(674,1062977070777794724),(676,9261364533069014925476),(677,1071984270166614182),(688,127006479278120),(719,8486358059002610696360),(722,1121530462131003576),(725,1121530462063894697),(726,9150634525732254580777),(727,572013783632502857),(732,25994340330651076257693700),(733,262472305868950137102397882384),(734,455616642962588512647180361801),(735,4685936917166730846270),(740,1639370194458083372),(741,1639378441399271468),(746,76473302878739515617616004),(747,6509993992),(750,314470321470415540720478142508),(751,1648378493358686254),(752,1648386740299874350),(760,1144045712428351662),(768,134702926594214),(798,53331213328425),(804,69826371084375),(805,140203236565190),(806,9408969986663807099028),(810,544994935452770340),(812,1144052860663316666),(814,37782953708079925550424114),(831,869295895099048086),(832,9408938487307757568178),(837,124807321944230),(841,4564020062503092741125390147223592),(848,2150190453584401461496005454520324),(851,1751936540138848260),(852,16913473660),(853,1769950938648330244),(854,1787965337157812228),(855,414377898519330836),(856,3910970979345934680080),(857,1823994134176776196),(858,1842008532686258180),(859,7748447747163028619411),(860,4021858607171692167176),(861,563007134804615245),(862,3186967),(863,563017029805285453),(864,125906699329705),(866,3252517),(867,3285285),(869,3350821),(871,3252519),(872,3285287),(873,2109625644049131934415444317880324),(874,3350823),(875,1769972931565568044),(876,1787960941393371154),(877,1783483730447679532),(878,1801498680323637266),(879,1819512527466643500),(880,1842030525603495980),(881,623995532539951399431013286036),(882,8707908163813708046500),(883,17114325164),(884,3350833),(885,3837386691975785865248),(886,14352044320389790793794),(887,14499618272979467206722),(888,1015875),(890,1148544913740849353),(891,3350847),(892,1148544913942175945),(893,968375086901174407),(894,544992186538844167),(895,3252549),(896,3318085),(898,455600322464023716252833472585),(899,8265010639265697071200),(900,3252551),(901,252563344724350999821138575364),(902,14942340130748496445506),(903,14647120165776485146642),(904,14610298737421724516418),(905,4612176961917619044372),(906,222108194734179),(907,9003002018100078477460),(910,4464575992130506661895),(911,2990417),(912,468418346611163177),(913,3318111),(914,7859209291242790887558),(915,80273342496875),(916,1026900988382969956),(918,900800198816596040),(919,954843394345042004),(920,105562915258500),(922,1134987379439861884),(925,1143994578694602878),(928,963850593599782998),(931,1035908187637710950),(932,1008886589873487968),(933,810728206269186100),(934,65289853477490068022427795),(935,1040435979876663446),(938,69823657410009289765077124),(939,12953395335),(940,138553499295951),(941,1135025313731870844),(944,1139536613296603300),(945,3837359658831538552840),(948,1342316552),(949,8449599694789079015572),(951,574474002033391393989526339718),(953,3557179428),(954,53332488609824),(955,574474002033391393987513073798),(956,3984965149811403989012),(957,1121530463204868265),(959,103913848479780),(961,990910679572062229),(963,4685909891720273322016),(965,140204444541154),(967,136901949825159),(969,122060220809414),(970,1031445275377049801),(972,3984965149812410720297),(973,572017632124526614),(975,1031448024021803144),(977,1139510222869659781),(981,88859885128368867581952006),(985,68726725271643),(990,3837377668281373466665),(1003,127558852821167),(1011,1842020080779714564),(1015,869296994543542434),(1016,2150098844208105591415721020260358),(1018,544992186539229222),(1020,1117012568181407864),(1022,1044962122311188649),(1025,15053034108739421585474),(1026,572024229395554336),(1028,68726724976693),(1031,1116972980930379896),(1033,1121530463003541673),(1035,626473226745202394264494555204),(1039,65894390187793823386845316),(1048,468418346611146793),(1059,8389402718),(1066,563017029469773901),(1070,981902380337037398),(1072,752161617890566214),(1077,554003234286264358),(1082,468430992672546863),(1084,3726625148993387438100),(1086,534850852799513325921020149780),(1090,463922444504809545),(1091,104465954152598),(1092,69827377741886),(1093,51682885672982),(1094,563009333223923780),(1095,69825297276990),(1096,1103494072113733764),(1097,46733271195701),(1098,463922444504735766),(1099,40134322077713),(1100,51682885394454),(1101,1013428127551529110),(1102,7969952822025367494789),(1103,8389042226),(1104,14631198875),(1105,76471790025018298937933876),(1106,977386680309416008),(1107,869298644079460514),(1108,140200081932438),(1109,9150449856153273024662),(1110,3837377681477190885412),(1111,140200082030742),(1112,864792295471497342),(1113,8523368657784919367830),(1114,1013428677844287638),(1116,8449622216635707965641),(1117,73752777004220180550230217),(1119,9150553440045690585254),(1120,999917878962102407),(1121,9334908288592877338778),(1122,8412724170455587283040),(1123,1031442526463713481),(1124,88859885128367218314510342),(1125,262470492037476332793191841836),(1126,1148549309102653602),(1127,68726255427661),(1128,9002970478057333629075),(1129,40135731519520),(1130,468429891147554852),(1131,127008962560169),(1132,105015844151461),(1133,972895731106521223),(1134,1071984270166769833),(1135,855785096015585430),(1136,47834460618772),(1137,58830852235300),(1138,9335052421375286984858),(1139,382843355748802580),(1140,1144045712428294318),(1141,40134926139412),(1142,12349366422),(1143,7416460413525734768776),(1144,68725987065888),(1145,69827377766453),(1146,9003029042996780351666),(1147,574469467639149514019320365076),(1148,1126004373065261210),(1149,121504424476732),(1150,69827377725500),(1151,1071986469257216049),(1152,9003029041896664555698),(1153,463926291520102436),(1154,68725651243059),(1155,1121530463204868277),(1156,454903698095939622),(1157,572010484829143110),(1158,981897982156251301),(1159,274854729019115366590001463342),(1160,572025878461669447),(1161,2150190453584585897409895756611588),(1162,1139514621721690274),(1163,8191336257911761584270),(1164,17047691390),(1165,631416522428970897253002395718),(1166,2150183033198643116711202311913476),(1167,76773910803985302521897000),(1168,16980377696),(1169,1126034062429560979),(1170,3837386693623106936873),(1171,6510329941),(1172,887266306096152584),(1173,130300651741276),(1174,9002839869818372538516),(1175,1126034062429536443),(1176,31435650401713008532832279),(1177,3837377660034230853670),(1178,9408965508355497230498),(1179,563007134804648013),(1181,2072672),(1182,55919054701666248514248756),(1183,1026930679088848965),(1184,9003056068993060806852),(1185,1148555905367113890),(1186,572010485097619526),(1187,12752191651),(1188,3726571094801937383432),(1189,69827377856604),(1190,9187541525778134745284),(1191,454914145604149268),(1192,68725651431484),(1193,106115221569686),(1194,123616465476733269268643844),(1195,454903699237011497),(1196,3837377677628094857224),(1197,22542136033297),(1198,9003029041897000100018),(1199,4624884620053683516577240333058089),(1200,10133700628),(1201,563017029805252677),(1202,9371972920119112179817),(1203,16711680126),(1204,1098981675520925860),(1205,604184562976222497390690885782),(1206,563003285440069692),(1207,1040433780048076967),(1208,16711581748),(1209,563009333223923732),(1210,106115624247446),(1211,468414498119122985),(1212,9298172442926567202940),(1213,9335151507164830122148),(1214,382843355278901268),(1215,8412616116501197168692),(1216,468429892288651341),(1217,46732801359908),(1218,9003024536098215329940),(1219,136901949825174),(1220,68725181653069),(1221,55531511914569),(1222,69825297104947),(1225,118478567708927282362253318),(1226,108312969494662),(1227,7121298997547969544253),(1228,972895730300788883),(1229,6510329948),(1230,572024229395619902),(1231,50583374045237),(1232,7342659923133277651031),(1233,140204511707358),(1234,53332153114677),(1236,1071984270167023791),(1237,140203706245310),(1238,1148548762098712766),(1239,47834460635158),(1240,136903560470614),(1241,9194176534),(1242,8560320698775009263749),(1243,563017030140862524),(1244,999917878962200726),(1245,1139516820744937641),(1246,247610980067397176060280905734),(1247,9002984003701568995476),(1248,4464575992129231691817),(1249,9298185943824139755625),(1250,29140078370836),(1251,68725315903541),(1252,1121523864994226360),(1253,4058752127208035762198),(1254,8389320789),(1255,68725181661204),(1256,454892702778163205),(1257,1044962122512515238),(1258,8302007728900404797638),(1259,8523409192380991725769),(1260,468430988847120391),(1261,118761685827731),(1262,869298644079460476),(1263,572025877991931983),(1265,454910296977907753),(1266,109413756452999),(1267,614092010897349642291787120760),(1268,455593370328782586904215863359),(1269,8560302678878136598664),(1270,40134926057492),(1271,752158315127275528),(1272,972894630654935133),(1273,1121523316177961144),(1274,1040435979876712623),(1275,1148524020201046182),(1276,1013431976379195542),(1277,846777897163235461),(1278,1035937873579024425),(1279,463918595878494230),(1280,53332018798633),(1281,1022418282630906004),(1282,127008962560166),(1283,1040432680938946695),(1284,1135012671898640556),(1285,8449437547608159715461),(1286,56630687899667),(1287,101167217893526),(1288,4058752127206894723113),(1289,495453140528439334),(1290,15101067388),(1291,9003029036947452944562),(1292,101167016493119),(1293,75264081708555524902273188),(1294,463926292795432998),(1295,140200686035094),(1296,6789194545579406041221),(1297,50583642480708),(1298,8523409190730717003911),(1299,14228299911),(1300,4949484888639168088682494141178004),(1301,9003056068993060806857),(1302,68725181661237),(1303,1071984270167023814),(1304,106115020144790),(1305,69827377872958),(1306,97867675459607),(1307,9002857885867424759941),(1308,14315051745353585434628),(1309,4612172464368527310884),(1310,262468981064678267941168398340),(1311,6510256196),(1312,4058752127208774099017),(1313,4058752127208975425609),(1314,139101174407316),(1315,752191854459879465),(1316,3837377671030823256069),(1317,2147549189),(1318,68726725238869),(1319,968371786755506323),(1320,3173137230899041058820),(1321,269902968788186869195566759980),(1322,118210453504178),(1323,14429986997),(1324,4501496501875354673202),(1325,69825498669088),(1327,1098984424568430756),(1328,51682885648403),(1329,972895727079120967),(1330,468430992873914404),(1331,972895730300346391),(1332,108313439215748),(1333,119860593524928),(1334,999917329072070806),(1335,1040453574143418569),(1336,9371702663459204046949),(1337,1139528917520589001),(1339,122408425186410819356295234),(1340,1144034165945630846),(1341,869298094323663008),(1342,8389304402),(1343,110016861820443818581393452),(1344,38552277361872608571644550915801882760),(1345,68725986893841),(1346,9371914346387263750270),(1347,563003285440167968),(1348,8389484636),(1349,1134986277444886544),(1350,33551602663459632861003820),(1351,68725651152941),(1352,68725651243067),(1353,8389361723),(1354,1117010915222388856),(1355,69827176046639),(1356,1144020420103487504),(1357,1148555359436914878),(1358,37480722203628425615786028),(1359,1639370194458026028),(1360,9999482888),(1361,468429889805295621),(1362,1040449725718405270),(1363,8523368657784785150088),(1364,76170185763930494244798588),(1365,1117012568382709880),(1366,743151115872550920),(1367,119688342092277903713206338),(1368,140203236565158),(1369,262470492148165809933201719312),(1370,121502545084448),(1371,563003286044188704),(1372,140202162454706),(1373,25390246441303524251942918),(1374,1098984424568430740),(1375,468414496642506788),(1376,9408965499558397796542),(1377,1098981675520925859),(1378,16912466044),(1379,9261364504478491115668),(1380,486445941273698372),(1381,69827377856572),(1382,468414496172720164),(1383,999917328870326343),(1384,980480551227314684194674253890),(1385,139101174407332),(1386,999917328869679127),(1388,70126220933327874010955926),(1389,262470492037476332790708486148),(1390,972895731106242695),(1391,106114214838422),(1392,1008896484806754356),(1393,73752444949314404689027219),(1394,69827377872990),(1395,140202162454709),(1396,127005942497455),(1397,67103426624814250410000526),(1398,3837386691975651647561),(1399,4612154448320548937801),(1400,3837386682078973206596),(1401,12027664488512367419431),(1402,32946918275626545650696196),(1403,2211030262614319319231187575676989),(1404,4021863141561068118101),(1405,1098981675319500948),(1406,468430992672694351),(1407,1765480330611507246),(1408,869295895099072681),(1409,70124486754715918167769221),(1410,55531511914501),(1411,5172564151737207253092909745405990),(1412,7859218307238809895077),(1413,1035950524204638342),(1414,121508719468666),(1415,1044961020786016365),(1416,16979918888),(1417,999917878961578119),(1418,9003002020299101733012),(1419,12953493654),(1420,9003056068993060610221),(1421,9187550532977523703905),(1422,9003074085041173471396),(1423,1126034062429536437),(1424,1652879341253935148),(1425,563017029805056045),(1426,53198824209243672341971077),(1427,1040455223477985427),(1428,68726255427657),(1429,563003285842878496),(1430,5704802357),(1431,864790645398749310),(1432,1099008066954502340),(1433,9224471042172816867506),(1434,9224493560170953719986),(1435,4464566973385440542788),(1436,6509740052),(1437,6510256150),(1438,6510313552),(1439,3557031958),(1440,6509994006),(1441,8781695141208057831625),(1442,544991084745760809),(1443,69825498636355),(1444,5839020054),(1445,125906229469332),(1446,4464440867097980248072),(1447,66525352976425),(1448,70126147096801536703266948),(1449,53332622811168),(1450,8449581680390569533588),(1451,70126220946839223790018693),(1452,16912310364),(1453,14227628085),(1454,40134322061329),(1455,123153825849411),(1456,1076417492459208774),(1457,999917878962176135),(1458,8191327264457945694343),(1459,999917878962151559),(1460,8560050449808729710601),(1461,4949482416688578056024804088381572),(1462,68726724984891),(1463,21104030009139818081447655068085469228),(1464,22542136016913),(1465,109959283499049),(1466,8449581680389965119635),(1467,57179504140296),(1468,8781695141207319584934),(1469,1031448573777617060),(1470,1062977070777794597),(1471,999919528296767638),(1472,9003074085041039106244),(1473,125907236135081),(1474,1648386740299874343),(1475,752158319288533062),(1476,1121530462131003561),(1477,89618654216292),(1478,1071984268623061157),(1479,1040432680939102358),(1480,32038674249289998237229062),(1481,8781713156154913759408),(1482,1008926177124515936),(1483,262470492037476332790507159556),(1484,4464607518428148342854),(1485,9003056068993060544676),(1486,140199679279254),(1487,454892702778335252),(1488,8560118009301034123397),(1489,4503229787095005882048728666259588),(1490,1098981675319500964),(1491,119687567288493311217205314),(1492,17614096571487847391846150224063021060),(1493,959366238378991749),(1494,454896551270432809),(1495,6509723656),(1496,4058752127208505663561),(1497,963883583378350217),(1498,7121298999747529670705),(1499,2150187984958800258232302042628102),(1500,50583374045252),(1501,46733808074805),(1502,463922444504735795),(1503,3837377684774920200197),(1504,1035941177416278159),(1505,454910297112125493),(1506,8389402704),(1507,1139516820744962208),(1508,981897982156111924),(1509,104465954029703),(1510,1139527266910773394),(1512,69827377356839),(1513,138551418126432),(1514,1013416031111053364),(1516,68726724984883),(1517,106114818818198),(1518,1135026966690889852),(1519,1035947774888738918),(1520,17614360255194815671591528427161796612),(1521,140200082030758),(1523,7121294492298605027490),(1524,9003056068993060544681),(1525,1099004218327802025),(1526,88859885128367218314510359),(1527,563000534983155748),(1528,6826110525332521672789),(1529,1135006070466060309),(1531,906210194384796718875747663942),(1532,1098979476296196244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277416f818f075d 0xebe00287070d26 0x2b7c15a818f03cd 0x2d405b807905ba) (w 0x10d412489bb179a 0x50416686331586 0x1fbc05b88c28d27 0x2f1c166816f0e92)) (q (w 0x2b843ab82e10492 0x1e82166c78910b2 0xb32383c14f15a6 0xb361d786930d46) (w 0xebe00384f3139a 0xa2c07c80f30e61 0x2bec48a818f05da 0x1a4e31987710f46))) (q (q (w 0x14d418d831d17c1 0x2d419e87e30a3a 0x1f840ab80e90156 0x10d43608ba5146e) (w 0x6cc27284e30836 0x288218dc7d50492 0xa2c05a80e9045a 0xc6c48a818f05da)) (q (w 0x1a4c3198771086a 0xc6e0c98bca81d3 0x1c1d780e90fd5 0x2f543dc40e9939a) (w 0x273427980e90f8a 0x1c52074c007127a 0xaa432e86110a9e 0x190c33b82a516da)))) (q (q (q (w 0xf6c17f800c8553 0xaa420d845d0cee 0x19dc17f83db0e1a 0x1304257843d08ba) (w 0x106c321888908aa 0x13cc166400d8366 0x35400680070536 0xad40f341b381d2)) (q (w 0xa2c398818f016e 0x5a417380790636 0x9243b88ba5146e 0x237a03cc6930c66) (w 0x1e4167891505ce 0x1dc4445807981d6 0xb3626181c48553 0x35400682a90fd5))) (q (q (w 0x3a400381b3127a 0x3540068bd4800f 0x3a400387c50f72 0xc5c5d4400789e6) (w 0x3cc07c8748801b 0x6ce10885de81d3 0x2e3c1c2824f0599 0xaa62d48195091a)) (q (w 0x1a166c6a31429 0xebe166831d938e 0x12e4246c92110b1 0x1c4218ec31d075e) (w 0xc744cf43af8d9e 0x7c40b24007800e 0x130612e825b063b 0x21a21ddc3bb06f5))))) (q (q (q (q (w 0x1c9c2aa80f3067a 0x121436880230316 0x16cc0e881d30dba 0x1f2c3d888070b6a) (w 0x217c46b8868890b 0x1184471833f069a 0x1b1c00080ef02c6 0x1ec40e586dd090a)) (q (w 0x21dc34d87e482c7 0x58c0668455098a 0x137c16b88530636 0x106c30886770cf2) (w 0x1ec42da85b30b6e 0x1c3e58bf1000a 0x6542aa886882c7 0x72e2da85b3030a))) (q (q (w 0x21ec00287b117c6 0x1f2c5f8824902c6 0x72c1444163800e 0x1c3d8888b01d6) (w 0x286433c431b800a 0x16cc2db868910f6 0x21ea22ac7b10396 0x214a242c4df17c6)) (q (w 0x28b443b848508aa 0x90400287b10396 0x58c2da85b70c22 0x90418d80070836) (w 0x16d420d85b70c22 0xa543f24163800e 0x143d881630637 0x3cc4074005800e)))) (q (q (q (w 0x1dbc2b4400781f2 0x229a22ac59502c7 0x1a8c42b44859602 0x1216124848489e7) (w 0x8d41548bb30389 0x18fc10e83eb03ce 0xa2c2ca854b0ffa 0xaa6144824f0c46)) (q (w 0x150a2a7c5e70acd 0x2e9a2cac5cd0b3a 0xfc0a645df8d5a 0x79a0a6c5470a86) (w 0x9cc137824b02d2 0x179e1a584628497 0x1dc202ec06100b9 0xc9c2a2465d8e0e))) (q (q (w 0x14842ca46898b9e 0xe3c19f845c8d8f 0xe4c1f2836a8da3 0x65415446dd871e) (w 0x179e27285e68553 0xaa61548619171d 0x11521a3c347172d 0xbc4734455832a)) (q (w 0x3cc07c87348e0f 0x1dbe2fc8ba08e2b 0x1f7a3d1c6a30fd1 0x14ac21e47cd8d3e) (w 0xbb6176828c8a57 0x42222ac0f908a9 0x5440df48018266 0xe140e24807829e)))))) (q (q (q (q (q (w 0x2e5a405c1950ffa 0x15b2412c34d0696 0x1a643f448378c46 0x8cc11581e6916f) (w 0x43c03787e68457 0x153c0f342338212 0xa34311824f0a9f 0xff41bf48bd85ce)) (q (w 0xaa614c82a89187 0x2dc246bc0891501 0x4ec4ad49218276 0x3617f800c9273) (w 0x15aa49ec21b0515 0xcfc1be495b8bca 0x15042ea8546931f 0x5ec2a345d58c5e))) (q (q (w 0x15fc427432f865e 0x18bc4bd49918f5e 0x267e538886692f7 0x1e9a4d3c5ed0acd) (w 0x1b1a4e3c7c70afe 0x1da2363c63702e2 0xb7414249e180ea 0x9240ca89bb1433)) (q (w 0xb844a349bb8536 0x256e1ab895a928f 0x25be0f3896f134d 0x24ec4d3c4df124d) (w 0x2d0a510c65b0a52 0x15d41ce4a2d8bca 0x2976122825c873b 0x1944538c7d703cd)))) (q (q (q (w 0x161458e4a758c36 0x2b5e18788e69503 0x432570c2e70e9d 0x17b44d44b0180d2) (w 0x30c25184328bdb 0x30e127892f056a 0x29a2036c06d0351 0x11e44eb42b58076)) (q (w 0x275e1248baa8947 0x1a2219ec2910679 0x163c4ad46898b36 0x24962ba892492b7) (w 0xcba2cac62f0b29 0x163c516432f8c6e 0x28f61818a3c945b 0xc8208ec1ef0239))) (q (q (w 0x196c45141ef85fe 0x1c2e180870a8643 0x1212451c3011379 0x2b0c12544858536) (w 0x24b65fc892c8497 0x24721c1c6390705 0xc045db42ff85fe 0x1a4e5228692923b)) (q (w 0x2092405c5971015 0x187c24948258602 0x26f62b98a428927 0x37a451c0491145) (w 0xa4434940df8586 0x105633a84148d27 0x972521c61f0519 0x26cc1c64a4582b6))))) (q (q (q (q (w 0x1edc2bc88709367 0x1734317881694d3 0xc3c051891514ea 0x1f5c2e6862f0a82) (w 0xee40f748178a42 0x2c76311828683df 0x2d0e433857110e1 0x2db63e385710f91)) (q (w 0x19f2462c8c510a1 0x188c2ec828d05ae 0xcfc07585690ad6 0x2e9626f890b08be) (w 0x1e425d4c0f90e75 0x1e925d5c78d0ae2 0x125e0a88155092e 0x6c00f80150619))) (q (q (w 0x5c433785449767 0x3b4084466f8d82 0x2f1e0778108976f 0x11325e6c32514d5) (w 0xcdc4da8bcf807a 0x22de34a88b697ab 0xa249c4df0925 0x1cc1fa8373128a)) (q (w 0x251651087da86e7 0x135c14388a10255 0x4ae084851101d6 0x1a140c0855d0ba9) (w 0x80c53c8015121a 0x245c04f80a1012e 0x4ac58e828b0286 0x135c08480eb0a06)))) (q (q (q (w 0xbc43f6409f8a22 0x28404f874e8143 0x144426884cb09be 0x19c4334866d128a) (w 0x42407582a1094e 0x124c458409f8c76 0x96c3dc40a18c3e 0x174c33982b70257)) (q (w 0x18c414382410c3e 0x14a4304899c8927 0x174c33982b70256 0x2b8424982d70142) (w 0x2514318865b013e 0xa8408480eb11da 0x4dc34c88b70c76 0x15fc3bc409f9276))) (q (q (w 0x14842c485008143 0x4bc1f380a68257 0x13443fc4493812e 0x8540f3455d8996) (w 0x174e0ca8776842b 0x137c2eac4a71335 0x14840b989b48cdb 0x15ac2a589a08ce3)) (q (w 0x223c33b82d70bb2 0x1dde26f8ba50c0e 0x27c3ef8195086e 0xc3418487fc8ff3) (w 0x1fe634b87f89143 0x1b7e15c82bf0dbd 0x5844e8831911a9 0x22c61e2833a82c3))))))) (q (q (q (q (q (q (w 0x1a6404f85910ff1 0x6542c88776813f 0x2356121825a8ff3 0x176416b868b0ad9) (w 0x118c3cd888f067e 0x7c183468b88be 0xcdc19883b50036 0x23b60ca8776911f)) (q (w 0xd1a04fc0d3013d 0xd1e1c0837f0626 0x2d2248bc0f31141 0xc0c22e49458206) (w 0x12438543018602 0x636355818c8607 0x2c02385c3b906f9 0x27c3dc499d81de))) (q (q (w 0xf6c2108ab2813f 0x118c49c845f0f36 0x1a6404f479b89be 0x2686128873a813f) (w 0x117c23084dd0605 0x132c2688bc88607 0x2b86210845e93a3 0x296c5684b0189c6)) (q (w 0x97a568cb530a26 0x1e0e0ae87bd0f06 0x2a025d2c2dd0e9d 0x2e045aa4bd78c5e) (w 0x18c42e6832b0b36 0x132c214844a9703 0xfa41b34be18c62 0x55424b856d0b1e)))) (q (q (q (w 0xa122b6c01902a2 0x182c22e4be58c4a 0x49c250812e97e3 0x9c204ac0950926) (w 0x230a093c29b02d2 0xc3c3cc449380ee 0x2efe2c08bbe8943 0x39a44bc135112d)) (q (w 0xed41854bf5816a 0xfe425e851497f3 0x2fee06887e6897b 0xe84559806f0d69) (w 0x43c5db8bc700df 0x144c5a98a5b01a6 0x2fec4904bb789be 0x2fee26f899a978f))) (q (q (w 0x79a4bbc34512ed 0x6741424bfd845e 0x2b0e561876c97ff 0xdce1b98a4b0005) (w 0xe843cd8bc71565 0x2d4c289878706e6 0x1f9426f813714b6 0x196c34c86f10a52)) (q (w 0x1c43f343739622 0x1e6e0388a4a8de3 0x21ea3c3c7870a25 0x137c3c34a4b839a) (w 0x6ce0d986769623 0x117422f804f1239 0x182c5f68462923b 0x26ca5e3c885068a))))) (q (q (q (q (w 0x2a824d9c33f08b6 0x8e40de4c0180ca 0x37606e81608473 0x108436782f90e21) (w 0x7344428bc70c0e 0x16cc4de8868839b 0x1bbc1078afe978f 0x28765e389bd143a)) (q (w 0xdfc1bd80290645 0x35c06586b495ff 0x168c195838c978f 0x182c22c85529807) (w 0x196c0e6852888b3 0x73618083730342 0x10dc3c3c787176d 0xc045258b53039a))) (q (q (w 0x1a643dc41cd8d0e 0x1f8a0e6c1cd0603 0x73404f8bb78d32 0x73426f8436839b) (w 0x11645c28556839b 0x19741488078886f 0x34408340798cb6 0x118c0e2882500ca)) (q (w 0x117c3ec84230b52 0x130c0c78107912a 0x1e414882c9122a 0xb2632d865d0d32) (w 0x130c32885fd0ce5 0x38c3988193020e 0x296c03c82c915f6 0xa4431886990fda)))) (q (q (q (w 0x73432d865d13ae 0x14442538b5306e6 0x1e634c8078820f 0x1f92083c687020d) (w 0x1cea083c1070d32 0x275c349875701c6 0x2ea2164c6870fda 0x137c164445981e6)) (q (w 0x7341b981070593 0x26ec34587ec820f 0x1a1c03c8bb7032a 0x19741b98291020e) (w 0xdcc16481cd0cb6 0x1f8203cc137039a 0x1f62083c7e30ae2 0x1f620e6c7e10afa))) (q (q (w 0x41a164c7e30aee 0xb22261c0790d32 0x137c3c342c98d32 0x1ee434387ed026e) (w 0x19bc34c87d50fca 0x130c164836d0656 0xb2603c856f06e6 0x197419e80f9122d)) (q (w 0x15bc32d809f13ae 0x1e61b982c900f2 0xb2643885771055 0xcf63e485770f7d) (w 0x188c58e81af0519 0x114c3bf8672835f 0x55c1b9c61b0c62 0x1e603c893a8987)))))) (q (q (q (q (q (w 0x19761c980590711 0x52337c0f90519 0x2922345c405081a 0xd34231469380e6) (w 0x108c530434d81de 0xd1450686d28847 0x1dfe0dd83928da7 0xeca337c19d0cdd)) (q (w 0x15f43be43b3832a 0xfe41bf47878f1a 0x209634a88568f1b 0x20d248bc255013d) (w 0x2d6425384b70f2a 0x57447149bb90ee 0x165c2b448e390be 0x1a4443d4a4986b6))) (q (q (w 0xbd40254a618fca 0x3945054afb8526 0x2c762bc85529417 0x2e1616b84d70cf9) (w 0x16d42d985790aa9 0x28be2f28a2e9753 0x151c03d85831559 0x6542af88230f62)) (q (w 0x6142ad886906b6 0xcfc30b8625051a 0x16d42d9846f08d6 0x2ab607e89f88abf) (w 0x301616b89750fc9 0x139c16c86f70e55 0xe7c0e881d30736 0x29842d98a3315ca)))) (q (q (q (w 0x74634b850310ee 0x74e07b80ff0e4d 0xa1a1cdc4b91069 0x16dc33c82d701fa) (w 0x1b1c434439f8b66 0x1b1e2c185770f62 0x132c0e9881f08d9 0x1e541a78a7308ea)) (q (w 0x189a37bc4270f2e 0x14842c280a314ea 0x1e5c363855310d2 0x18cc12485b50b66) (w 0x27cc2d081b48147 0x11dc4e48a0f0512 0x292a0dac2490526 0x28c19f847109ae))) (q (q (w 0x19d421381b510e6 0x1ec494855e8147 0x11bc3d88621067e 0x135c16b829108d6) (w 0x1b1c5258679073e 0x16cc2db88730912 0x28c1b682490cea 0x20d2051c0fd0d2a)) (q (w 0x3ac0e980091676 0x284a0dac2910492 0xa2443481850ae6 0x1ec414881b5171e) (w 0x16cc051885f0096 0x28e42288530492 0x21dc07e8c051465 0x28e42285b30146))))) (q (q (q (q (w 0xd6c40b841908e1 0x20d40c28ba910d2 0x26ec37b859b051a 0x135c3d8804b01fa) (w 0x19e4525829105ae 0x16cc2db8797073e 0x6d61248675108a 0x18b457d85ab0f61)) (q (w 0x6d443941d3908a 0x214c051882303a6 0x2ea41ad88688147 0xa2c312818508e2) (w 0x16dc33c82d7073e 0x292c07e84d70b66 0x1a6415041b58cea 0x28442f89bb036a))) (q (q (w 0x36c31d85b10f62 0x3f426b8a6d106a 0x2863e586751496 0x74442980a30636) (w 0x156a0dac84514c2 0x6542388869067e 0xe7c1458625030a 0xb5c2da80a1036a)) (q (w 0x135c2d985b70cf2 0x19d40518a4b01fa 0x21140e8885314c2 0x72c2bb88688143) (w 0x16cc5cc41b5832a 0x2b7c3f241cb8b6a 0x6d641180fd036a 0x292c390850911a5)))) (q (q (q (w 0x12220e9c5830cea 0xc6e2378471084e 0x6d43d881d3067e 0x135c07e80a11046) (w 0x214c33a863b1496 0x21140e880a30f96 0xa5c4a940a194c2 0x11dc1cd85108147)) (q (w 0x4dc238846d09ae 0x3f43f280a30c4a 0x156c43440a390e6 0xb8414581850322) (w 0x16d42d987e5052e 0x21cc05180fd067e 0x21140e888530142 0x10342f88b8c8143))) (q (q (w 0x20a2051c1d70746 0x216441d88650f3e 0x2bf41ea8bf0836b 0x74e2d3877a83a3) (w 0x179423389e506cd 0xa5e2b385690512 0xe6e3ed80790fb9 0xe7e0868ad506fd)) (q (w 0x16e22adc29511bd 0x43c12d804500e6 0x114087455f8212 0x54c0aa86268b43) (w 0x16d6031828c8b57 0x16de3e08a210f85 0x1e1403c8a210e5d 0x16e600e80130032)))))))) (q (q (q (q (q (q (q (w 0x1ec4a482070355 0x3544f046c782ba 0xc1c40f807c8def 0x6c00f801517be) (w 0x126440f472b88f2 0xc1a3cbc99914da 0x4223d8c0ff01ee 0x13aa012c10d004a)) (q (w 0x2c14084810f008a 0x205e266844a89d7 0xa451e4823911e 0x43c21f843b008a) (w 0x1242ab48358212 0x12637e810d008e 0x20f237ec0050fb9 0xb0c12f485f8d1a))) (q (q (w 0x574469c0d310d3 0x288403c882e9293 0xa6c453824a9333 0x5440aa85688497) (w 0x27963c2835b1377 0x16de3e180790b6d 0x2f5a509c23b100d 0x640b14a618b9a)) (q (w 0xeea0b1c15502a2 0x163c4f243bb877e 0x2bee253866695ab 0x1b960aa814f0dc9) (w 0xed2578cafd15e1 0x14043be4b9989f6 0x5540a7856f0aee 0x2f5e32085aa9753)))) (q (q (q (w 0x15dc5d586890ef9 0x232a5efc54d029e 0x107c21d4bf187b2 0x2eaa067c0cf180b) (w 0x2e625d4c54d1752 0x53c5bd4b9989ee 0xf941b44b7b82aa 0x10ec15b895087cb)) (q (w 0x25464a8843a980f 0xb52603c0c7180d 0x21e20aac155029e 0x2bcc2a942d581b6) (w 0x1c0c18f48798aaa 0x7641698ac2863f 0x3f45ce41d983c6 0x5440a7823883c7))) (q (q (w 0xb4e07e8bda8473 0x2b0e06680d90d65 0x112a579c70910f1 0x1ecc22e4bdb8c72) (w 0x18e458a47b38842 0x103e207838c962b 0xa3c50f805f13ed 0x32c3554c098492)) (q (w 0x302e28e80490d57 0x2a02606c9051759 0x1b4a607c6350b82 0x1452369c07300d6) (w 0x28ba608c3f90976 0x240c4384a2f86c2 0x246648c88809207 0x2f3a514ca2908a1))))) (q (q (q (q (w 0xcac5a84bcf8082 0x25de2bd89769827 0x2a12609cc1316a9 0x29e444d8a8581ea) (w 0x11d421388bb0992 0x14840cb87b69137 0x20ac2b782c90b06 0x223c40b8a78982b)) (q (w 0x18d421384ef09da 0x1edc0b9873a902f 0x30564158583182a 0x6540f382af0519) (w 0x3dc3eb82511246 0x21f45338108982f 0xb0c441487d826e 0x1cec05a879709a2))) (q (q (w 0x109c3d2825f11b6 0x21f23cbc0c708ea 0x1f4c071873b06ba 0x55c44d885b0f2e) (w 0x1e5419584750c6a 0x20f405e803d018e 0x6ac16e8bb48f2f 0x1e9447581330fda)) (q (w 0x1e5c415807b02ae 0x9ac13687b7182a 0x20f40b8817701c6 0x6ae48c8797018e) (w 0x39a43ec2c30fa5 0xa5433f489b807a 0x4dc47587b702da 0x2d43f6869b10b6)))) (q (q (q (w 0x90443e88831136 0x6ac3e9825d04be 0x31c3cb882b02ae 0x12641f4888e8357) (w 0x21f6213875508da 0x189c24d8a2f111d 0xb2460a887d017e 0x10431a84270f4a)) (q (w 0x104542489b8a76 0x18d40d5842708a2 0x8f43db4a67907a 0xfac1be860300f6) (w 0xfcc26b846f067e 0x223c09b85150a22 0x23c3b384a70996 0x2a643524bb5861e))) (q (q (w 0xfbc2374a998c06 0x102454c4c1987d6 0x298c28644098ece 0x2c4c0524a6386f6) (w 0x8bc10f8ba30122 0x24342f8849903ae 0x298c1f98a991832 0x140c0478767176a)) (q (w 0xc3c1e4882b0c76 0x28a444d84a70a7e 0x299c43e89190f2e 0x109c228844f0082) (w 0x1e9441e86350356 0x216c40b89f88123 0x24641e8a670122 0xfe424580ab172d)))))) (q (q (q (q (q (w 0x1cec035807307ea 0xd941be837b121a 0x21ec238833f06c2 0x87e020830f102a) (w 0x20ac1878acf06f9 0x8be41e84270f2e 0x8140c5848b075d 0xfac4748559121a)) (q (w 0xfe411e86030bb2 0xcfc1bd83f307ea 0xc3c40a887b08e2 0x1ec03587b710e2) (w 0x23c3b3853f045e 0x216c198821f061e 0x1e5c415809108e6 0x1f4a0c5c83d084e))) (q (q (w 0x189c120826504b2 0x87e0ab82b70cd6 0xf9c3018b8d17f9 0x1944327888f07de) (w 0x109c3d2821f0ce6 0x110c29f853b0c6a 0x102210fc091107a 0x13dc486422f87de)) (q (w 0x23c29f863b045e 0x62c10f885b061e 0x1e5c415808f0ece 0xc3c239885b1232) (w 0x62e048883d0662 0x305a062c61f0189 0x30542c187b702da 0x1e9429d818b0592)))) (q (q (q (w 0x24643cb882b0c6a 0x7fc60b418b907a 0x160c2908b310f6e 0x18d43d282c9182a) (w 0x2af43f6421f9056 0x199c15b82c30fa6 0x129c2e085cd1106 0x62c0d586350e2e)) (q (w 0x134086422f907a 0x1b54464825980d6 0x154c10785e10e8a 0x2bb4238833f0aae) (w 0x68409b851109ae 0xa82132c4a7084e 0xa24173817705e6 0x1ec0d38185051a))) (q (q (w 0x146c43882650f6e 0x8bc2a08b310c46 0x20ac31d81570f4a 0x6ac31a8717043e) (w 0x244239885b0316 0x62e41e89190f2e 0x244239813710b5 0x2b40a3421f907a)) (q (w 0x27641be810d005a 0x1edc19f807b11d6 0xfe426b859d08e2 0x55c40a85150a22) (w 0x1e5c4158525084e 0x15bc048847310b6 0x62c29e8717094e 0x87c0d5883d0c6a))))) (q (q (q (q (w 0x3f40c5858510e2 0x51e1b089d48123 0x2f3c26684c90029 0x6ae1618bee8317) (w 0x60210fc4570095 0x2994438422f8096 0x1edc22b822e84cb 0x6ac441422f8122)) (q (w 0x2f3c22884a70c62 0xf4020842702ae 0x11d431e882a8593 0x8bc10f87d30592) (w 0x87e41e80910f6e 0x109c0c584ef08d5 0x13bc5b2418b88e6 0x13240718a790e76))) (q (q (w 0x18e45ed8451099a 0x11cc213818b0302 0x1e943aa89028303 0x1edc433815709e2) (w 0x604020830f08e6 0x24407e821f10b6 0x109c45a4181907a 0x21c45a18a648317)) (q (w 0x109c0ab88b3043f 0x211a117c30f10ce 0x11ac44182c989ae 0x216c11783cf0c62) (w 0x2a1402084270316 0x494054418b8082 0x2b7c3f64125814a 0x219c0ab8265032a)))) (q (q (q (w 0x11d44b28a85061e 0x219a0c5c0410316 0x1a64441421f843e 0x135c42d813711e2) (w 0x1e9410f8755164e 0xd9439d87ed061e 0x109c0ab821f08da 0x62c2238041061e)) (q (w 0x20f448c80910302 0x114a0c5c041150a 0x1cec5248499016a 0xcc02a81b114f2) (w 0xe241c78405081a 0x11d4552835b14de 0x8be2b789651686 0x21a2132c63915c5))) (q (q (w 0x1bec39d42f3818e 0x1f4c071826b04ce 0x6040ab803d05e6 0x6ac3e94267907a) (w 0x113422884a70c72 0x62c213815704ce 0x109444141ab907a 0xd944d041ab8356)) (q (w 0x2e940b582fb171e 0x99e14a87a501fa 0x129c464836f0a29 0x31c60587170d9a) (w 0x186412487d304ba 0x12418c88150482 0x12ac2e542f38a3a 0x1c4439b84d70a1e))))))) (q (q (q (q (q (q (w 0xd0c35986ad08e2 0x155c055833f06de 0x19fc0c2873b03d2 0x12417982890df6) (w 0x684213881510f6 0xc4c32a851d052a 0x219c0ab81370632 0x237c0f3422f845e)) (q (w 0x5ac33f82dd049e 0x3f414a87a5045e 0x55c1338871043e 0x11cc42d84751056) (w 0x6040c581ab0fda 0x24641e89190122 0x2aea0c0c16f08b1 0x434084807b0192))) (q (q (w 0x6ae351885a8317 0x1c742e1818b026e 0x55c438821f073a 0x220c0c087b701d6) (w 0x244426883d00f2 0x28da0c0c8671232 0x1e945748459114e 0x18e40c0828f0492)) (q (w 0x5ec22c4181907a 0xa5447741818302 0x87e0ab88d28317 0x1f4c42680791106) (w 0x20f448c8181045f 0x2c5c11741818122 0x24448c883d0302 0x60621582648123)))) (q (q (q (w 0x2bea117c13d0151 0x2afa132c76b056e 0x2443f642678b06 0xbce1dc83228123) (w 0x223a18cc4ed16fd 0x8ec0df436f89ee 0xd6c03e43af8536 0x10ac071844e80fb)) (q (w 0x7ac12f43c98c72 0x1a443dc41ed83da 0x207c1aa8014879f 0xf9c1e38bc886ab) (w 0x13245e443ef8932 0x13dc1aa846c8813 0x3f42138a7314da 0x122e00780e6884b))) (q (q (w 0x143e07f80f70e95 0x2ada29dc0350e95 0x257c3df453d826e 0x14fe3e3833f06b6) (w 0x172e58d86150c7d 0x20d2328c4bf17f5 0xfdc286465581aa 0x1ccc39b86ed14ee)) (q (w 0xc945e443f78b92 0x109c0a3807d0946 0x231c45d84088cd7 0x19ac5b686350f2a) (w 0x2f22204c473084e 0x113a335c6351046 0x19ac2648319016a 0x1e9c0cb86710e96))))) (q (q (q (q (w 0x160c29081470c6a 0x10243df833d12fe 0x51e2b7842708e6 0x2e4235849f0c4d) (w 0x2fc31340b9816a 0x113c228849b10fa 0x148431a84270172 0x2fe2e78b308173)) (q (w 0x28bc5e48409911e 0x65c338874b0172 0xcf42c185210f4e 0x18d42b7876d0f7e) (w 0xd6c1f78388893f 0x2ad43ca43ef94de 0xfcc20b87510272 0x19ae09d810e8273))) (q (q (w 0xe4c03280890ea2 0xcac05e80c70272 0xfbc3e485790f4e 0x15bc24f832b0f2a) (w 0x1d4409d810c8273 0x3ac55380650112 0x2f221f7c4271166 0xfbc20683e709ee)) (q (w 0x25fc5b689c714de 0x31425241398272 0x110c44784f70222 0x1982062c427088e) (w 0x1f442e08643097e 0x31431a83210a82 0x3d451785770afa 0x15bc0cb86710e96)))) (q (q (q (w 0x14843df85830f4e 0x4e423a897f067a 0x3d6129896e818b 0x2fa407a80c50fa5) (w 0x1e9c0cb86710e96 0x25fc2c185210c6a 0x4e423a87bf067a 0x3162b784270eda)) (q (w 0x31606281470f89 0x1cc07ac06b0d59 0x2f220a3c39f0273 0x13520cbc4030946) (w 0x17445984253878e 0xf9e1878a3e867b 0x2f221f7c13712c1 0x150a201c4f709f6))) (q (q (w 0x10643c94443948e 0xbfe01682fe893f 0x28ba252c6550f81 0x6cc33d46558b0a) (w 0x19dc1ed837a8367 0x10e2338c4e107ea 0xa22366c0d9147a 0x1f423aac25101ee)) (q (w 0x300a3b3c4bf0d32 0x11b23cac08106b2 0x109c226830f131e 0x175626b85d48f2f) (w 0x1f1427784cd1791 0x1e9a2eac4990baa 0x19403d8125047a 0x23c3a8850f0f2e)))))) (q (q (q (q (q (w 0xf3419983250f7e 0x1f14226830f078a 0x17542788403018a 0x11aa092c9710f9e) (w 0x494213832581fa 0x144426b8324824b 0x129c26687c5026e 0xb242354325884e)) (q (w 0x1f42164c7c5084e 0x22d416483338602 0x10440f042c9884e 0x3ac0638801064a) (w 0x1f120f0c1250592 0xb2407581e11672 0x122a0f0c125018e 0x3ac4dc42c9802e))) (q (q (w 0x49406381370212 0x2f22092c1e10806 0x78455684ed09de 0x1e4a092c1250f8a) (w 0x1efc213837b067e 0x11dc3e780c508ea 0x6540e041e1824a 0x44c11583258b22)) (q (w 0x1f241b08bc911ca 0x1c5c073803d0f56 0xc8c05586310f26 0x1bfc35687510fa2) (w 0xdc425384bf0d9e 0x2abc032807700e6 0x145428987a7008a 0x23ac08484bd021e)))) (q (q (q (w 0x1db43e587bb026e 0x11d43df8427086a 0x1f1423b87cf018a 0x784187812508e6) (w 0xda401c83248227 0x29c04980970e96 0x22f201cc23d0152 0x20e0ca85910106)) (q (w 0x1e4c01c813d0f71 0x19403986ad0156 0x43c38887a7008a 0x4dc52d88eb0212) (w 0xfcc21387cb0f76 0xff43a883f507f2 0x1efc23987c50226 0x2baa01cc12508ea))) (q (q (w 0x9441b483ad07da 0x1d5c4a98195049e 0x1c42053cadf05c2 0x32452d810d01ea) (w 0x1eec1fc83f5026e 0x2aba055c0230f96 0x32425e8513028e 0x1f2c3dd80ab026e)) (q (w 0xe428780eb084e 0x1efc23987c5018a 0x49423b87cf08ea 0x3d65578ad08157) (w 0x1ac06484bd0d5a 0x1eec09b8025021a 0xe423a87bf0f96 0x44e09284730f8a))))) (q (q (q (q (w 0x4461288111149d 0x1f4431889d10e2d 0x1e9c0d3852f1296 0x2f24088874b0106) (w 0xbcc3fa87c906c2 0xdf43c98505061e 0x10c12c804f06fe 0x1eec55786ff0d5a)) (q (w 0x109c21a876d0f96 0x1d8c05680ab018e 0xe408981010206 0x1f3c06284730f8a) (w 0x49423a87bf08ee 0x13c49487168087 0x129c3e886ad0c62 0x1eec288884715a2))) (q (q (w 0x31423a87bf0f96 0x11dc3e784730f8a 0x13c4614083824a 0x2abc02186ad0ea2) (w 0x1f2c3dd80d10106 0x40c3b180ad018e 0x1f1401c81130202 0x11dc3e780c508e6)) (q (w 0xe609284750f7e 0x2a4c4a5824714b1 0x134438b40438c86 0xc8c02187d10c62) (w 0xdfc1be8505061e 0x434041804f14ee 0x1bfc38786ad00d6 0x3240688a5b01ea)))) (q (q (q (w 0x1f2c3dd80c7026e 0x11d43df843508ae 0x1f3c23987c5018a 0xe41db812508ee) (w 0x1ee414a80a68073 0x1e9c08480eb0f26 0x1efc213813711d6 0x49423987c508ea)) (q (w 0x211c3e840398072 0x135c021c7b90d32 0x49423987c50072 0x20e46689348073) (w 0x29e19687b11549 0xee01d83cd0671 0x742055c0d70d55 0x7e410a40c587a6))) (q (q (w 0x153450e40d18556 0xa941088b2081eb 0x138c32488890366 0x182c5f641118c86) (w 0x2b02089c46308ba 0x1fca092c36707d2 0xd020a3c81100f2 0x10c447a41d186be)) (q (w 0x18dc2908b1883c3 0x10c448041f98b12 0x28b43eb8bdd03ce 0x9fc35b42158f42) (w 0x852115c24904e6 0x1cd431b82490b9e 0x162429081d1065e 0x87414641f983f2))))))))) (q (q (q (q (q (q (q (q (w 0xd9a10ac19b1352 0xfac10ec01f1456 0x5c31b85210ad2 0x9ca123c431085e) (w 0x96612482ab04fa 0xce413eca2d003d 0x9a42a385430796 0x18dc29080c3110e)) (q (w 0x10bc215861d0022 0x159a008c4310182 0x2ec0088259048e 0x872008c6370a42) (w 0x159c14683eb01ee 0xabc32b80170ad2 0x148412480110c4e 0xf2c13e40178c6e))) (q (q (w 0x9ac0a685470a86 0x8ac07180b5110e 0xab432b82af002e 0x148400886270562) (w 0x79a008c6370492 0x18dc290819b1632 0x2e6a00bc011003a 0x85414481e704d6)) (q (w 0x7431b8249016a 0x2ee29080170022 0x5dc2a1820104ed 0x2ec2a780c38c6e) (w 0x148400e8011002e 0x10cc50b40118492 0x17441d6827703ce 0xcbc2a18367029a)))) (q (q (q (w 0x5e31b800f02f6 0x1d2205dc14f14c1 0x2ec3d042018442 0x67400b83088177) (w 0x159c2b289a902a2 0x5e00882490a42 0xfc0a681d1060d 0x14840bb80c30a8e)) (q (w 0xfe00886370492 0xce4061c5f30a81 0xabc3138433074e 0x6742b48061051a) (w 0x18dc124852103a2 0x30a0a6c0170022 0x18dc290814d060e 0xfc0f380170022))) (q (q (w 0x5ec2f98542829b 0x5c31b8521029a 0xc241978366829b 0x17bc10a856900c2) (w 0x924290814d0336 0x26ba0a6c0170022 0x2ec19f8a33146a 0x2e2c3c287811376)) (q (w 0x5c2ec814d02a2 0x5e124854d0a4a 0x2c6205dcb7b02c5 0x250400d414d8c6e) (w 0xabc3138429111e 0x158c1b38061051a 0x5340f386370492 0x5c05d85210fae))))) (q (q (q (q (w 0x26d4183414d8bca 0x265406142158a8e 0x5342b4819d042a 0x2ec00886370a42) (w 0x5ec10a414d802e 0x159c2b2819d0612 0x2ec00886370a42 0x11f4100421d802e)) (q (w 0x17342fa81f90712 0x24418487410a82 0x744197832b0256 0x8742ec814d0bc6) (w 0x148400b84350176 0x2a9200bc0110c6e 0x17cc2b240bb81fa 0x5ec4ca83090a82))) (q (q (w 0x18dc2908011042a 0x74603d8b4c829b 0x54437285f30acd 0xd020a6c521029a) (w 0x179400a41f986ca 0x25740618307066a 0x26ec0cd803f03ce 0x18dc12485690aca)) (q (w 0x5c0fc814d0022 0x257453840c38a42 0x5ec2a38335002a 0x18dc124803f0612) (w 0x14840fc814d0022 0xfe00b80c306c2 0x4c0a7815516d5 0x534061835b007e)))) (q (q (q (w 0x18dc290801703f2 0xb3c13b40178b0a 0x297a01fc63702ee 0x18dc16e88a702ee) (w 0x53644785408187 0x1f043e780050f85 0x53631a814c82ab 0x66e21482c908a1)) (q (w 0xcf2100c24f11b1 0x1da210ac6350656 0x2674356421d81a6 0x163c24b422b8f36) (w 0x96631a8b32848f 0x1a12134c6cd087d 0x9f6320860516c2 0xeec4a583bd0289))) (q (q (w 0x22241088ae4828b 0xaae31c88d0854b 0x156a156c4f11559 0xb2c09342af85be) (w 0x1f623c807c824f 0x2562061c2df0185 0x102c0cb42b18afa 0xc962d98a8c832f)) (q (w 0x297219ac3b50e55 0x1ec36943418196 0x1262b88048876b 0xeee414857710dd) (w 0xf16437857110c9 0xb6c16e87ef0291 0x52650981950766 0x52417180c31685)))))) (q (q (q (q (q (w 0x6fa16dc56f1426 0xbfa1e5c23b052a 0xbfe21c843b1512 0x288a201c327017d) (w 0x12bc08f8a4d15ee 0x21ba08fc41b072a 0x273416643958af2 0x293457c811e8817)) (q (w 0x1ed208fc005095e 0x1ed2208c8650afe 0x1efa218c8290b06 0x5c3d34433802e) (w 0x1f82245c4330b06 0xc9c19a44af8d46 0x153403e86550946 0x128e0eb8a08866b))) (q (q (w 0x1f72282c28f1431 0x153e3ed850f8816 0x156e51080791065 0x23f22c4c3d91221) (w 0x2b9208bc1170232 0x79a08cc3d707aa 0x3fc14643d797d6 0x188c12783d68bab)) (q (w 0x834108855887af 0xdfc179837c841b 0x10a426488b88423 0xb1c3f781be85e7) (w 0x1d92163c29b02e2 0x1c5414545ef8276 0x65440582968beb 0x20a45d386d0852f)))) (q (q (q (w 0xde401484b50d5a 0x10ec07680ef00ca 0x23841878109021e 0x15bc20d881110ee) (w 0x1422b84350906 0x3b6205885910fe 0x13c1e984a915b5 0x2d4c289888b0a22)) (q (w 0x106c408887708ba 0xde606c840b10b2 0x4344d783750605 0x1420d87e712aa) (w 0xde426e84d902be 0x21dc07680d9019a 0x102c42c841b1022 0x102c42c813710fe))) (q (q (w 0x57e0b981c681db 0x3b2181c327081d 0x1a40d443758d52 0x21400b817c86f3) (w 0x10c420882150256 0x103e3da857910de 0x22f43a7827b04b1 0x34c08480eb05ce)) (q (w 0xf43b5849b026e 0x10a400b87d102fa 0x6d41c6835717ba 0xcac10a8403081e) (w 0x1e8421a86350256 0x15fc2c184110ade 0x10c420b857910de 0x13dc3c941b58f6a))))) (q (q (q (q (w 0xc0c5ee840f885a 0x2eba181c65506b6 0x21439a801117e6 0x2164181806500fe) (w 0x20ec076884b066a 0x10c42b7863b036a 0x10443da857910de 0x195c21482588023)) (q (w 0x28b40f38bdd049e 0x85429087a10fae 0x20ec03fc6350806 0x1ed42bc886f06ea) (w 0x2162b784110862 0x20ec00b8bf31241 0x212c19a885900fe 0x21bc0088765010a))) (q (q (w 0x15bc20884310af2 0x277452f40118f6a 0x137c4f485be80ff 0x184c5634085868a) (w 0x107420f800c81db 0xa22006c43f0876 0x15c456441b58492 0xcd634887dc8607)) (q (w 0x104608486f1021d 0x2b2a20fc7f50f8d 0xa92218c5c50a66 0xf3c3e944a989be) (w 0x182c21b44b58072 0x198432089a2886f 0x12ec1fc837b0782 0x1eec3e5873d0dde)))) (q (q (q (w 0x1f4c26c84dd09ae 0x2fac20f437b89be 0x22bc0c287cf0542 0x250c521868d0d22) (w 0x268c309861b0c3e 0x1f4c26b876d05e2 0x3ac102834509be 0x18d41eb441f93fe)) (q (w 0x61c3e3828d0f4e 0x17642ac89bd030a 0xd143b68205083e 0x15dc31d845702aa) (w 0xf5c34882a0883f 0x1f1c14688a90c6a 0x17ac2ac89bd030a 0x18ec0aa876d0bb2))) (q (q (w 0xbc44ff80eb0aee 0x137c3e98457068a 0x17844308a4282ab 0x107c0aa837b1346) (w 0x15dc4ff80eb05e2 0xd1422b85b70fa2 0x137c3e984dd09ae 0x1bbc09c878c82ab)) (q (w 0x55421b873d0e7e 0x1f2c26f84dd09b2 0x28341a285770f76 0x23ac285899a82ab) (w 0xdf4367802d0226 0xfe41da87110006 0x182c2108931018a 0x1f2c0aa888508c6))))))) (q (q (q (q (q (q (w 0x44e1a285770f76 0x1bbc09c870b06fd 0x5562f0873d0e7e 0xf8a1bdc6ed1471) (w 0x1aec1c043e38b26 0x18a440943138626 0x2d4401985008703 0x12dc5dc441f8c42)) (q (w 0x118e1fa8514886f 0x1ce41d085c91499 0x137c32181b28a17 0x1f2c402870d0e86) (w 0x12ac321854d0f76 0x144404f87d10976 0x18d4540453389be 0x1f4c09b85328ab3))) (q (q (w 0x164e2c187208a67 0x1ee42dbc6a30f89 0xd9417d45338a66 0x1d545d0874b01fe) (w 0x16440ca82950476 0x18641eb42fb8f72 0x14cc17d87c286cb 0xb5c4b888be85f7)) (q (w 0x22f430c833c87af 0x28cc1eb80fd05a6 0xdf418783210fa2 0x1efc245833f00f6) (w 0x15343b6821713a6 0x16144b887a70f9e 0x5e454042d38f8e 0x10bc2e7874b03ba)))) (q (q (q (w 0x103c3c98bc90c2e 0x14842c281f90caa 0xc043e88ae509ae 0x17643e382d30ac6) (w 0xbec3e985330f86 0xb4e15386d882f3 0x1f4436581190a15 0xc4418b8a6102ce)) (q (w 0x164c1be815703d6 0x61419f81a70352 0x1ec2c285670aca 0x5e408287bf0916) (w 0x1eec3e587c70a42 0x14cc3e180390f82 0xbec3d387cf0fa6 0x26c200410592e2))) (q (q (w 0x14408681a90a12 0x1c640d98353009e 0x1c4437687430e12 0x7944ab83d30e1a) (w 0x190c18a807b13c6 0xb4a027c57f119e 0x106421d8611019a 0x135c55785270f26)) (q (w 0x12dc4db899b1296 0x1f2c187807d0f8a 0x1f0446786430f76 0x127c21c407d8072) (w 0x26e01c87c1096e 0x65c4ed88c10a75 0x26e04d87c508f2 0x11e40cb89db0a75))))) (q (q (q (q (w 0x33429e87c4819b 0x2b942ec856b033a 0x163c03e809b09ae 0x1eec3e5804f0f7e) (w 0xe43e0853f0a9a 0x14944b887cf0f86 0xbec3d381050666 0xe61e787d30a66)) (q (w 0x13e0f38943125d 0x1f623885630d09 0x143204dc03b0405 0x300a066c4bb0d7e) (w 0x1292082c4170112 0xf541fd87cb096a 0x12fc09985110a2a 0x4f43a883010fa2))) (q (q (w 0x1a443e941798f72 0x1f0c0f2c4df032f 0x12fc099851102f2 0x5e63dc83010fa2) (w 0x1f3a169c7670f71 0xe43e489710226 0xda4244846e8227 0x3f409780970126)) (q (w 0x1d4408987c3096a 0x144428a84d707fa 0x25c4281803905a6 0xdb40bc87b905c2) (w 0x7943dc4093826e 0x28f204bc2d31336 0x177415386110092 0x15c428e8b0510f2)))) (q (q (q (w 0x2acc55783f70e12 0x190c4a5866503ea 0x262425b84db09c2 0x10c09b8197150e) (w 0x25c3e184b50f82 0xe43e487bb0f96 0x1f443dc89710f9e 0xa1a01cc0930602)) (q (w 0x57a021c2af06ca 0xe42db4049810e 0x173c30140398f72 0x25e51e843c8127) (w 0xe2089c3ed1781 0xefc4b1415f914e 0x131406a895082f3 0x92c1558aa8832f))) (q (q (w 0xa6c3d08639114e 0x49c16e85f483cb 0xa6c3d086390492 0x792093c07913ae) (w 0x1e4093818f0326 0xbcc4bc838a824f 0x31455941e588fa 0x1d42898a5b16a6)) (q (w 0x216426f8137021e 0x2b344148b0903ca 0x44408887702ee 0x31c03f81570f6a) (w 0x6146048883157a 0x674437805700c6 0x92431c8a370e6a 0xa3c3d088a70556)))))) (q (q (q (q (q (w 0x504490876483cb 0x5fc0fb8a7b027a 0x31c03f87b503ca 0x92431c8a37157a) (w 0x1fe14787a1114e 0x28dc03f87151461 0xa3c3d08639114e 0x1e84282407f8492)) (q (w 0x4f459241418492 0x2520fbc71503cb 0x1d943a6813d08fa 0x1ed403d80751052) (w 0xb7c14787350e2a 0x7943b2409580ca 0x27bc0328075012a 0x66400887b502ae))) (q (q (w 0x2aa204ac2130432 0x7dc50f41e581c6 0x1941098219012a 0x55c4f780750eca) (w 0x9240cc81e504ea 0x1ed414780110c72 0x115c03f81d70282 0x4434f887e8023)) (q (w 0x1044c288588023 0x79450582750096 0x92431c80ff0eb6 0x11cc42c407f9096) (w 0x30c0f2804b15ba 0x1fc4ba8289125a 0x924008884b084e 0x1ed43d08639051e)))) (q (q (q (w 0x1fe09b88ea8023 0x203204ac4b91075 0x102453541418566 0x193401c41e58c6a) (w 0x137c4ef891c83ef 0x11342148bcc8497 0xdd441d42a7889e 0x7b435842af9096)) (q (w 0xb4e15d8a908567 0x113217dc3c115e9 0xc06253865f0942 0x13aa188c3590711) (w 0x2f9c16343178eea 0xb0c25f8904858f 0x11d42124321913e 0xcf627d87928667))) (q (q (w 0x267428880ad0bbd 0x4ec49c83fb1242 0xd4e1478038815b 0x1a221acc2c31595) (w 0x36c357438b843e 0x2134205883c877f 0x17041878b7c879f 0xf5e262892a87a7)) (q (w 0xfde02b80550515 0x3dc3d883090711 0xc641aa43fb81fe 0xd5623c80f713b6) (w 0x102614a85a91425 0xb62207ca570071 0x7cc12f42d98de6 0x10961608acb03e7))))) (q (q (q (q (w 0x207434c83211051 0x137c40d44398d46 0x1a444158a57108e 0x1a6441484390072) (w 0x1b0221cc6a3103a 0x2bcc55742c7858e 0x23416282bd0bba 0x14742b8851511fa)) (q (w 0x190c3fb88431082 0x295c27084db09be 0x16a42048149058e 0x137c0508137051e) (w 0xffc38f85c8811b 0x145449083ff877a 0xb1455e80c71296 0x19942928637056e))) (q (q (w 0x1384046891f0096 0x10e409b899b09be 0x12fc32186750072 0xabc0938010811b) (w 0x23452b80119096 0x295c41f408d8072 0xcb407289f0824f 0xadc4e6882f0cca)) (q (w 0x524462443d8c86 0x20bc002856f1322 0x52614786370c72 0x924147843d146d) (w 0x1d34417443d8292 0x2d41398485139a 0x924147843d0e92 0x1daa21ec1490f12)))) (q (q (q (w 0xadc242817f11f6 0x30405a82ab04ea 0x141402f828f0e92 0x14d2060c2490f12) (w 0x12cc28e85e706f6 0x23f40ab8851098e 0x264413a884f13ea 0x39450582b7114e)) (q (w 0x3040118a370012 0x52421e8483086a 0x214c3fd828f08ae 0x17c16e80eb0c86) (w 0x2612487890a0a 0x8e11d85a91605 0x80a004c009024d 0x18e401b882f07ae))) (q (q (w 0x3a40ba8a3704de 0xa3c00482370596 0x216458b80390492 0x10e4351869f011a) (w 0x1a4442d40098072 0x1bbc2e386d6806f 0x155c1ed85e10e7a 0x2a4c30286450aaa)) (q (w 0x21c425f86670cca 0x21ec40a8a691106 0x8144fa818f0d22 0x6140a888a705ba) (w 0xadc01b8249051e 0x1e94282405f8596 0xa3c165805f13ee 0xb6c4cf405f8492)))))))) (q (q (q (q (q (q (q (w 0x2363d280c3051e 0x20f4048863914bd 0x2d0c1638a688183 0x267a093c56f0f4a) (w 0x23409383b3002e 0x12c01187b6811b 0x2a1451b89fb0c6e 0x1442682e112ea)) (q (w 0x92414780c1011a 0x1a8c21c805f006e 0x1a6401c80090d22 0x8e2ad88428013) (w 0x42a02fc999107d 0x12e418b408d81e2 0x3c625d8b6e8183 0xa5a093c6d705b1))) (q (q (w 0xa642fc880706ca 0x52629085870fae 0x2654128842f1669 0x5d62c3852103f2) (w 0x5d40bfc2210fb9 0xce40ed83a70cb2 0x25342a181dd0082 0x2c6c2ec86290be6)) (q (w 0x14843c587ed0b0e 0x1a7c34a87eb002e 0x5260a483808083 0x2c6c2ec847702fd) (w 0x1fb434a87eb0b0e 0x26520bac5210f16 0x8844d881f90172 0x17cc4a68543066e)))) (q (q (q (w 0x7943f5817513e6 0x17942ec80410d2a 0x18a43b8878b0fda 0x161c2908b1b0292) (w 0x9fc23640418d3e 0x85c1ad842d0173 0x29ac0bf847b05ea 0x10434a84030fd6)) (q (w 0x1e2c34f85e50fda 0x148458d85d90c52 0x1a743e640418b0e 0xc02020c0410293) (w 0x57451d8779018e 0x5fe07c8a0682eb 0x1f843ed82d50fb1 0x1e0c2538c0c83b7))) (q (q (w 0x8de16f89f483bb 0x2f2a13fc04b0071 0x76c3d4428f85c2 0x5240c880b883b7) (w 0x20a404f881a8173 0x17941b0856a813f 0xa4c2eb80388323 0x1f7214bc07b0292)) (q (w 0x16344e482c78ca2 0x1a7c0a486950fd6 0x115c24042d5852e 0xe4316804b0c7e) (w 0x10414b82d503b6 0x1a7c0a485030b1a 0x1f72020c1a106da 0x5242c689c90ff2))))) (q (q (q (q (w 0x1a7c02087a90532 0x115430a877a8097 0x140c2c682a90902 0x2e8418441db8292) (w 0x2c6c3fe81f90bf2 0xa643aa81490b1a 0x22843b788dc852f 0x1dec5c786fb08ce)) (q (w 0x1d5414b86150c46 0x158414c804b03b6 0x16341b680410f52 0xf8a020c69f0ee2) (w 0x29ac2fb87310652 0x10b458d81f9145a 0x1a7c0a4858d0c42 0x12e23d835b13b6))) (q (q (w 0x17dc2e580b90ad5 0x12c46d8731006a 0x163423d835b13b6 0x524163869f0292) (w 0x1043ec86950fd6 0xfec45940358d3e 0x12e31689068083 0x1a7c34680350fd9)) (q (w 0x2e64d2885a806b 0x52612680e304ed 0x25b20edc4d915c1 0x545fc4297856e) (w 0x1f6c51087dc8553 0xaa600d82a8858f 0x962060c1370181 0x2e5216ac4290c9e)))) (q (q (q (w 0x1a7c3ec42d989ee 0xc9c3bf868885b7 0xaf42ee42f5881a 0xc5e447844a8603) (w 0x9c202ec05d06d5 0xbfa194c1770596 0x106c42a86610a5a 0xce651b803885ff)) (q (w 0xd86309861d08a1 0x1eba1b2c6910f6d 0x163c5bc437b8642 0x19bc0ce88368703) (w 0x14ac4c143a786be 0xece06d860d0c16 0xa721ebc91f0071 0x261c01c43db897e))) (q (q (w 0x936126803887c7 0x7121fdc6130a91 0xe2216c1c104d6 0x9c401c416982d2) (w 0x9d613a803884e3 0xe221cc8870071 0xa4c01c427384e6 0xb2e16580388527)) (q (w 0xe213bc2770071 0x954073426f84de 0x10f6448803881cf 0xe2071c0e30071) (w 0x9ac01c40e581ca 0x1156316803884d7 0xe2233c6330071 0x18dc01c44818c72)))))) (q (q (q (q (q (w 0xa6e14d80388907 0xe20b7c16f0071 0x92401c42918522 0x5c60b880388493) (w 0xe20bbc1770071 0x954150417b82f6 0x5f612a817c8543 0xb420c1c2550305)) (q (w 0x9b401c42d184aa 0xb3e167803884db 0xe2242c9690071 0x287c01c448b925a) (w 0x7ee0fd8038893f 0xe2250c9150071 0x283c01c44a593ce 0x13ae5018038896b))) (q (q (w 0xe227bc9750071 0x297c01c450b95a6 0x134e26980388a4f 0xe2295c89d0071) (w 0x1e3c01c452d94f6 0x14ee57380388a67 0xe229ec25516a1 0x2d2c01c434f869e)) (q (w 0xe0e1c180388a7f 0xe22a4c7250071 0x9e401c455b8b7a 0x158e597803884f3) (w 0xe22b5c6c10071 0x9545fa432f865e 0xf261e480388b0f 0xe22c6cbdb0071)))) (q (q (q (w 0xebc01c45b7963e 0x6060c08038875f 0x7f2155c2ab0071 0x302401c41fd84aa) (w 0x16fe58a80388b7b 0xe200bc0170071 0xfc01c40c38186 0x66e12a819a807f)) (q (w 0xe2164c2550591 0x141401c45c79416 0x6d60da80388a0b 0x107a076c0ed0071) (w 0x12c01c441f84aa 0x4600880388097 0x304a0a4c1490071 0x95404f45cb84aa))) (q (q (w 0x9561948038813f 0x25f201cc42d0071 0x20ca014c029004e 0xdfa194c839006a) (w 0x97a216c1190b12 0x1d022ebc0e10e0e 0x8722f3c0f901e6 0x182c2aa45f580ee)) (q (w 0x17e606b8a448bef 0xca61948a211085 0x11cc2138635062d 0x13ae2758546862f) (w 0x181606982c30539 0x4043568b530e21 0x1a6c1cd410181ae 0x1faa30ac4571332))))) (q (q (q (q (w 0x185630a861797a6 0x9fa1baca2106e9 0x7943f04619802e 0x79601a87e90afa) (w 0x132626684c914d5 0x1502314c1590d71 0xc9e19385cf0b36 0x17220ffc1ff02f9)) (q (w 0x5c42a243c38786 0xb9c14545a38b46 0x20240ae83c28c5b 0x2f0a1e1c1c90752) (w 0xc844254633947a 0xf6e16183da8c6f 0x17628a813300b9 0x13545d985cd0299))) (q (q (w 0x18e61618666829b 0x1d7a324c21d0ec9 0xc84324464d843a 0x534265864d00ca) (w 0xf1c2098417080a 0xcac1c7838900ca 0x2f840a643c78b36 0x231c2cd832b14e6)) (q (w 0x34c09b88f68c93 0x1936253859b0656 0x4aa267c4cf00bd 0x21643ac836b043e) (w 0x133e32684cf078e 0xc2228bc5170251 0x4ac5168033003e 0x145a327cb7b0a42)))) (q (q (q (w 0xc245ba80b7016a 0xdac1f68b0b16f6 0x1e7c17984cd0c9e 0x2d52327c3c7099e) (w 0xcac0438031083e 0x133c3cf864f083f 0x6e40be44cf8b36 0x12641c584d48373)) (q (w 0x107c2c38a6d0717 0x192442c80bd0b36 0x193632684cf055a 0x193e05e80b514d9) (w 0xf42fdc5fb0a89 0x94c24c864f0762 0xab4324864d0726 0xcac5bd84cf017a))) (q (q (w 0x17ec1c944cf8b36 0x166c1958031007a 0x161c2354031817a 0xc621380bd0062) (w 0x2f615686490715 0x18fc05182f502f9 0x28e344859b0d1a 0xcc05180bd10fd)) (q (w 0x135412986890726 0xd6c32480310932 0x166c1958635055a 0xdaa018c4cf078e) (w 0x21fa051c3a30806 0x94e26780bd843e 0x1b745c681b90c05 0x245c555803d07d6))))))) (q (q (q (q (w 0x2f845c085cd0aba 0xf1c2cd832b04a6 0x6e601884cf1092 0xc242c380b70a2d) (w 0x107c1f6875916aa 0x1b74585836b0c42 0x6e409587610a02 0xf1c2cd832b16f6)) (q (w 0x1a543ac40b78062 0x2dc01a836b0d3a 0x1352018c3c70062 0x188404083270f3e) (w 0x66c5aa8b810b96 0x18d4018800f0592 0x39a018c59b0656 0x1134310842b17aa))) (q (q (w 0xcac31a80310896 0x10143ca40318b36 0x10ac154853d0616 0x2de2cd832b16f6) (w 0x39e00d84050621 0xe242c684130299 0xc241d283ab0616 0xc40c0859b16f6)) (q (w 0x103432e414d8656 0x188429540e781ce 0x39c0a6419b865e 0x166c018819b0656) (w 0x1d7c4f087ae81cf 0xeb41f9805d029b 0x129c5aa80c705e6 0x148432e8417093a)))) (q (w 0x166c0cd83b116c6 0x163424c818116f6 0x39c214832b0062 0x168c2ff803880bb) (w 0x197402c806300ba 0x6045bd819b0762 0xc4073842916aa 0x1cc32b0b36))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150168177918503742550628840783876),(2,66527433515093),(3,136349576364152),(4,106110992842804),(6,32039928803546089866297350),(8,9298122889581065871412),(10,119860593524869),(11,15504023604),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(17,1139537163924217958),(18,2147663877),(20,382835106726879237),(21,468400752277233669),(24,1031443076219478069),(26,2040039),(27,123158255353952),(28,8449631221635939377351),(29,116561655931021),(31,9335083923479846879284),(32,4706091021635264689054720682377348),(33,69218124471935067751727254),(36,70126147051758943091368069),(37,136904768684084),(39,77078024029469556333707426),(47,1139533865389334624),(54,3837251556495415623687),(55,17614096561584327188257083266009473030),(60,139102516093015),(62,5172633488774476053746941877870742),(63,53331213230100),(65,9408965499556988289186),(66,55615273643698656868229193),(70,10256777025546788864006),(71,468427692459982865),(72,139649050722388),(73,8781695140107338227888),(74,1135023662652203101),(75,262468980880201815603684622340),(77,584371778990724007074964283556),(78,1751951388109856789),(79,8523359642333554999349),(80,876630),(81,73752924569161172321362054),(83,8523364153085176357026),(85,1769950940997263366),(86,2535563673064633022025459285762052),(87,118210252128422),(88,117660697198678),(89,27808467073959402814881796),(91,567042432309136510279140540469),(92,9371954865036054929461),(93,127008023158985),(94,1135043456613154869),(95,1099005318041018564),(96,477437092348731412),(97,1031430430359044148),(98,468430991934496847),(102,563017030140936269),(103,50583239565331),(104,105016045478050),(110,468429891483115525),(111,8389304373),(113,117107988783156),(114,117107988668468),(115,1031444175932530889),(116,123155436830816),(118,1130504672546816052),(120,2576175538225075449395465035399212),(122,2555838656236901012812690897838146),(128,144295842370696156140246871918623695454214),(130,8449568162993812086929),(131,1035953271506673769),(136,2576175536713881254364135654137900),(137,126457260597391),(139,69827377242133),(140,69827377635407),(142,4575283464424686755886),(143,4612231004015917965384),(144,122609976475774),(145,7674638251220450508936),(146,77078245336349749439611014),(147,477416199010238508),(149,1040457422299799716),(156,1787969188669833225),(160,16644776003),(162,4686036001855420047430),(163,558512880086581315),(164,9002970478055991173172),(165,423386198426525717),(166,1008898685172187156),(170,171520758116787438012234728710075478032402),(175,869298643609600052),(176,3837377671029682503685),(177,1044962121505898659),(178,10773348923201055662084),(179,10773348927599370608644),(180,95119098552372),(183,92919806599220),(184,125905424130100),(186,4381527874628413211676686955225129),(187,125905692565556),(188,68727664648261),(189,125905155432500),(190,774711505958502453),(191,127005942497415),(192,972894630654926900),(193,1026915284114505781),(197,905329639316308104),(198,2109623158496576760461501847879684),(200,1044962121573064870),(203,8389304380),(205,70126147119328882097954868),(207,1035923583082487942),(209,436895898267099168),(213,139650929770592),(214,8707894634869595381927),(215,1022421580360491158),(217,13503588686185123004494),(218,101166211055668),(229,544994385696727110),(230,1026930679089143913),(232,544975691784421417),(233,136905573990569),(234,468430992672219143),(236,9298257997024158048308),(237,53332421566486),(238,534854476883333206077973372969),(240,9003029042996780089491),(241,140202162405542),(242,69823509822540955417124937),(243,102266259734690),(246,29140346839060),(247,30226134187202777844858884),(249,490925348289355796),(251,9408969986663806828596),(252,1044962122311327879),(253,623995531359238163929127616564),(254,92370050850869),(255,1067445481737584693),(256,105015374389413),(262,468430990793498671),(264,802216581217963555740656402436),(266,1040457422299799725),(267,1040457422434017446),(270,3556909064),(271,11073986613),(272,572025879535558743),(274,468412297619251205),(277,14647106643979600658450),(279,7674714826158011154568),(281,15089828501748025819153),(283,1040437629144154287),(284,7121271967702995574920),(291,127007083225214),(292,1466420),(293,21104029996760115457125443911306281032),(294,12013690932),(298,73752924474574033730773044),(300,9224412494277075681458),(304,40134926139414),(305,572010485164728352),(306,567040921041136483304247107692),(307,544975690307805220),(308,32039928803546090068017158),(309,101715899752500),(310,103914923008052),(311,846777896022474804),(312,9002857885867223318580),(313,9002857885867223187508),(314,9002839868169239298100),(315,9002857882567748780084),(316,76473819184907197804101684),(318,77077212210552893074104390),(319,1026874047126208553),(327,106115221471367),(328,12416524340),(329,16711622708),(331,851249055560015940),(333,106115288604724),(334,563000534983155732),(335,572010484829044787),(336,1116998273120665653),(338,69827377741871),(339,604181238061297198581725790356),(340,981900731069595794),(341,959370087072161844),(342,15101255893),(343,138552828133500),(344,4464566976134219612168),(345,32038674280817944810389520),(346,13221855373),(355,139102583947456),(357,106115557072948),(358,1843324),(359,139100905906228),(360,138551351550005),(361,68725651234869),(362,9335092958719735668914),(364,8265145765950108827744),(365,16711745608),(366,106115691282594),(370,495453140528439366),(371,12819202210),(372,140200551743650),(373,140203706269883),(374,97868280283286),(377,1031448024424554697),(380,572024229798355023),(381,4021840607618468773892),(382,80273342496835),(383,20771662148106172882500494251151392837),(384,2576175538225075417860921794994220),(385,544994935452770372),(387,887298196832829572),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(393,4612154448319139618824),(395,69219305198682468769243342),(396,1013430327178879126),(397,74961665957369358910537878),(398,10773348932546904498180),(399,15052921508301967499268),(400,8389402677),(401,11953940565911115702276),(402,4095636594410358423596),(403,1099004218328064201),(404,9335088446873300566118),(407,8560320698774203703348),(409,1139528917520556194),(410,17114513494),(412,9002857885867223064628),(413,1026932878649892996),(414,118211594543302),(416,3557064723),(419,1182081069770091215976833608105109136569597956),(422,56631157776391),(423,968391031362986036),(424,12027736546106405347334),(425,12953526324),(426,8302003219252859125907),(428,69827377856565),(432,1130522268021588116),(433,8191322758109539254407),(434,106114147401768),(435,963883583378350214),(436,1035941177416278150),(437,1035945575865442438),(439,8449613206687674122437),(441,626468994877572400713564594212),(442,8322211925),(444,468400752277372935),(445,1008898683896766504),(448,1071983719337238694),(449,544758000333999643854560608308),(458,9298194909241751183401),(461,1139528366354800724),(462,486445391383175204),(463,549710364953614057677974142984),(464,15053020595190753755202),(466,923326993851793540),(467,1071983718397624455),(468,68723436593188),(471,8560158537849188417588),(472,986377388634980484),(473,55531981676597),(474,31435871780660139847598089),(477,9298194951023394496617),(479,50583239565348),(481,13429792686745225437225),(482,9298194966416557285481),(484,990910679572701236),(485,1044941227764793508),(487,1144038014773264510),(489,1044961014946766885),(491,76773910745399474568724520),(493,68725986730004),(494,38387453479846891496267846),(496,7933005284632488460420),(497,136901949571124),(498,1035942826683719814),(499,13221240917),(503,10134233108),(507,104465953792135),(509,1130533264211607716),(511,32946918298147842523758608),(515,8781650092015966797969),(516,110513871986851),(517,15100207189),(519,14429986868),(520,15089828501748629897236),(522,140200082030615),(529,6308945939),(530,572025875709927444),(534,4686036001855554265096),(536,4686036001857030864941),(537,1040457421426327604),(539,563003285574426692),(540,104465953898548),(542,1103494072113332276),(545,4949492321115697447272464794386473),(553,1022438075987951764),(554,16712114228),(556,139648111247486),(561,436899746692014112),(562,53332622778385),(563,16980549684),(576,16443416628),(577,16443547700),(578,1098981675520786484),(581,1098979474215698484),(582,15033401440),(583,138551418142844),(584,106114147385384),(585,468427692459999249),(587,127558852305022),(591,140200685781044),(592,1139514621251829812),(593,138551351550127),(594,614092010897349625797971738676),(596,572025878663061551),(598,1148545463832068262),(599,15302664292),(602,101166815035444),(606,53331481927712),(608,88255274419400942389723140),(609,626468994877572400713565511733),(612,1013431426489106624),(617,8412688192242478899252),(628,311992929976338370547801489474),(629,604184865318294815094921658420),(633,136352394838112),(635,106115623993396),(636,1148555359906652350),(640,8560320698775009566884),(642,7121244947754700259380),(645,139101174267956),(647,123709420994645),(655,213861857525859),(657,15436906723),(659,1098984424568291380),(660,1032316),(662,869298093987987508),(665,136901949448244),(669,140202162454580),(671,125905423990836),(674,1062977070777794724),(676,7859209280796557885492),(677,1071984270166614182),(679,123709421158592),(684,1062976521022120100),(685,455599717853449881056681992244),(687,25994598643619853163036692),(688,127006479278120),(689,864782397987602484),(693,125906699231284),(694,8781690633209578283134),(708,69827377619015),(710,8117540287063797563444),(713,544979540276461609),(714,1139536614974103716),(719,8486358059002610696360),(720,17593729712135),(721,8707894637619649519668),(722,1121530462131003576),(725,137455329755299),(726,9150634525732254580777),(727,572013783632502857),(730,896320791397974151),(731,1126034062429536308),(732,139102583545977),(733,262472305868950137102397882384),(734,140200685658164),(735,8117553797861739757620),(739,8449568153646620778548),(740,1639370194458083372),(745,70126220951341722898866310),(746,968378385436033159),(747,46733271146501),(750,314470321470415540720478142508),(751,2150175607069896720337864199553028),(752,1648386740299874350),(755,117657878691926),(758,1148545463832322223),(759,1134986279256858657),(760,1144045712428351662),(762,4899381265),(763,495453140528291878),(764,29140413915141),(768,134702926594214),(770,8389361717),(778,558512880690585684),(779,16912449632),(780,1040384846008320041),(788,4021858611570007154696),(790,828756900577558678),(793,2150185507567564412954014323359748),(795,1135024760351801397),(796,68726725247029),(798,53331213328425),(805,140203236565190),(808,69827377766487),(810,127008962699471),(814,8560262142083443753095),(821,53327656263688),(822,121504558489687),(824,38387896246746154290192452),(831,869295895099048086),(832,9408938487307757568178),(836,125907840344228),(837,119860794826885),(841,468429891483254789),(848,2150190453584401461496005454520324),(851,1751936540138848260),(852,16913473660),(854,1787965337157812228),(855,414377898519330836),(856,3910970979345934680080),(857,1823994134176776196),(858,1842008532686258180),(861,563007134804615245),(862,3186967),(866,3252517),(867,3837377671029682724905),(869,3350821),(874,3350823),(877,1783483730447679532),(879,1819512527668027438),(880,1842030525603495980),(881,623995532539951399431013286036),(882,1062977070777933987),(883,17114325164),(884,3350833),(885,3837386691975785865248),(887,14499618272979467206722),(890,1148544913740849353),(891,5704589329),(892,1148544913942175945),(894,963875881494577237),(895,3252549),(896,3318085),(898,455600322464023716252833472585),(900,3252551),(902,14942340130748496445506),(904,14610298737421724516418),(905,4612176961917619044372),(907,9003002018100078477460),(910,4464575992130506661895),(912,468418346611163177),(913,3318111),(915,80273342496875),(916,1026900988382969956),(918,900800198816596040),(919,954843394345042004),(920,105562915258500),(922,1134987379439861884),(925,1143994578694602878),(928,963850593599782998),(931,1035908187637710950),(932,1008886589873487968),(938,118209849376915),(940,138553499295951),(941,1135025313731870844),(944,1139536613296603300),(949,8449599694789079015572),(953,3557179428),(955,8560329672983143260247),(956,3984965149811403989012),(963,1026930677142986857),(969,122060220809414),(972,3984965149812410720297),(973,2751725573),(977,16644841592),(984,968382232652865668),(985,563009333156831302),(990,3837377668281373466665),(1003,127558852821167),(1011,1842020080779714564),(1016,2150098844208105591415721020260358),(1018,544992186539229222),(1025,15053034108739421585474),(1028,68726724976693),(1031,1116972980930379896),(1042,139103254282336),(1048,468418346611146793),(1059,8389402718),(1070,981902380337037398),(1071,136903425769556),(1077,554003234286264358),(1082,468430992672546863),(1090,463922444504809545),(1092,69827377741886),(1093,51682885672982),(1094,563009333223923780),(1097,46733271195701),(1098,463922444504735766),(1099,4899127313),(1100,51682885394454),(1103,8389042226),(1105,3689691127350883926025),(1106,977386680309416008),(1108,140200081932438),(1109,9150449856153273024662),(1110,3837377681477190885412),(1111,140200082030742),(1112,1026935627428962436),(1115,2072696),(1118,8560329676284295921814),(1122,8486529217774857560160),(1125,262470492037476332793191841836),(1129,8389042212),(1130,32989308690452),(1131,38552277361872608571644550916405985425),(1137,1026879545892315177),(1139,382843355748802580),(1141,40134926139412),(1142,8560329674632410701911),(1143,7416460413525734768776),(1145,69827377766453),(1148,1126004373065261210),(1150,69827377725500),(1151,1071986469257216049),(1156,454903698095939622),(1157,572010484829143110),(1159,274854729019115366590001463342),(1161,2150190453584585897409895756611588),(1163,139103723774005),(1165,631416522428970897253002395718),(1168,53329065574417),(1169,1126034062429560979),(1170,463926291520200745),(1171,6510329941),(1172,887266306096152584),(1175,1126034062429536443),(1177,3837377660034230853670),(1178,9408965508355497230498),(1179,563007134804648013),(1180,53329065590801),(1181,2072672),(1182,1076464776895651990),(1183,1026930679088848965),(1185,1148555905367113890),(1186,47833252274185),(1187,12953518243),(1188,68726255165481),(1189,69827377856604),(1191,454914145604149268),(1194,123616465476733269268643844),(1197,127007486189734),(1203,16711680126),(1205,604184562976222497390690885782),(1206,563003285440069692),(1209,563009333223923732),(1211,463918595274473513),(1213,1139538264443338916),(1214,382843355278901268),(1216,468429892288651341),(1221,55531511914569),(1222,69825297104947),(1225,118478567708927282362253318),(1226,108312969494662),(1227,7121298997547969544253),(1228,1139533859148005463),(1229,6510329948),(1233,140204511707358),(1234,53332153114677),(1235,69825498636373),(1237,140203706245310),(1238,1148548762098712766),(1241,574467049787510283661124100128),(1242,8560320698775009263749),(1243,563017030140862524),(1247,9002984003701568995476),(1248,4464575992129231691817),(1249,9298185943824139755625),(1250,29140078370836),(1252,1121523864994226360),(1253,4058752127208035762198),(1254,8389320789),(1255,68725181661204),(1257,1044962122512515238),(1260,468430988847120391),(1261,118761685827731),(1263,572025877991931983),(1265,454910296977907753),(1266,1044962120633180246),(1269,8560302678878136598664),(1270,40134926057492),(1275,1148524020201046182),(1276,1013431976379195542),(1278,1035937873579024425),(1279,463918595878494230),(1280,53332018798633),(1282,127008962560166),(1286,56630687899667),(1288,4058752127206894723113),(1290,15101067388),(1293,75264081708555524902273188),(1298,8523409190730717003911),(1299,14228299911),(1302,127008761307337),(1305,69827377872958),(1311,6510256196),(1312,4058752127208774099017),(1313,138001461330070),(1317,17046528094),(1320,3173137230899041058820),(1321,269902968788186869195566759980),(1322,118210453504178),(1325,69825498669088),(1328,139103724937380),(1335,1040453574143418569),(1338,9335183032362355490978),(1339,122408425186410819356295234),(1342,8389304402),(1343,110016861820443818581393452),(1345,68725986893841),(1348,8389484636),(1349,1134986277444886544),(1351,68725651152941),(1353,8389361723),(1354,1117010915222388856),(1355,69827176046639),(1357,1148555359436914878),(1358,37480722203628425615786028),(1359,1639370194458026028),(1360,9999482888),(1361,468429889805295621),(1362,1040449725718405270),(1367,119688342092277903713206338),(1368,140203236565158),(1369,262470492148165809933201719312),(1372,140202162454706),(1373,25390246441303524251942918),(1375,468414496642506788),(1377,1824004582758588422),(1378,16912466044),(1380,486445941273698372),(1381,69827377856572),(1384,980486898419940586668629180448),(1386,127007083225174),(1387,887255859863134228),(1388,70126220933327874010955926),(1394,69827377872990),(1396,127005942497455),(1399,4612154448320548937801),(1400,3837386691974577856580),(1406,468430992672694351),(1407,802216581217963559589350285382),(1408,69825095983126),(1411,5172564151737207253092909745405990),(1413,1035950524204638342),(1414,121508719468666),(1415,1044961020786016365),(1416,572010484829118496),(1422,4464607518428148318249),(1425,563017029805056045),(1428,68726255427657),(1429,563003285842878496),(1430,5704802357),(1432,1099008066954502340),(1435,4464566973385440542788),(1437,6510256150),(1438,6510313552),(1439,3557031958),(1440,6509994006),(1442,544991084745760809),(1443,69825498636355),(1444,5839020054),(1447,66525352976425),(1449,53332622811168),(1450,8449581680390569533588),(1451,70126220946839223790018693),(1452,16912310364),(1453,14227628085),(1454,40134322061329),(1455,123153825849411),(1457,999917878962176135),(1459,999917878962151559),(1460,8560050449808729710601),(1464,22542136016913),(1465,109959283499049),(1467,57179504140296),(1469,125908377215139),(1473,125907236135081),(1474,122608365330542),(1475,752158319288533062),(1476,1121530462131003561),(1477,89618654216292),(1478,1071984268623061157),(1480,32038674249289998237229062),(1481,8781713156154913759408),(1483,262470492037476332790507159556),(1484,122609976574115),(1486,140199679279254),(1487,454892702778335252),(1491,119687567288493311217205314),(1492,959356338948612199),(1493,1035953269560516713),(1494,454896551270432809),(1495,6509723656),(1496,4058752127208505663561),(1497,124809201172684),(1499,16980426854),(1501,46733808074805),(1502,463922444504735795),(1503,454917443333464069),(1506,8389402704),(1507,1842008535035191302),(1512,69827377356839),(1513,138551418126432),(1515,134154512785531),(1516,68726724984883),(1518,1135026966690889852),(1519,923327541929648231),(1521,140200082030758),(1522,116011228922022),(1526,88859885128367218314510359),(1527,563000534983155748),(1528,2150170653798176453410861072367660),(1531,906210194384796718875747663942),(1533,69825498677335),(1535,1040435979876712583),(1536,10000343072),(1538,50583239294995),(1539,851262251578654805),(1543,1040457422299496557),(1544,563003284903239712),(1548,1076479072627450006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c08781330251 0xe41c7806500aa 0x127424c8b55018e 0x39c1d884290b1a) (w 0xc40c08b7b0336 0x53201cc32b0b36 0xe42808171167a 0x129c32e83f3082e)) (q (w 0xec45aa858d018e 0x66c07382f30852 0xcac5bd80310302 0x2dc43da40318b36) (w 0x31c19087650073 0x4dc25384290ed6 0x14e1f98417167a 0x2ecc28081ff0a81))) (q (q (w 0xcac31a80530d16 0x14e202840d0b36 0x101420684bf17b9 0x2a2c25f803880bb) (w 0x14c02e85bf018e 0xcac59e84a7026e 0x1daa01cc41707e6 0x1d4265813b1542)) (q (w 0x1eb442e875d0c42 0xe42e680790a82 0x11d42cd832b0c6a 0x101420684170062) (w 0xe410f81708073 0x176253863880a7 0x1743b580c707b5 0x17042ff81c70522)))) (q (q (q (w 0xe1c2cd80530a8a 0x14e018832b0072 0x17bc03c813b0eb9 0x168c261854080bb) (w 0xcac31a85cd0ec2 0x137c56240e78b36 0x144c25380e71096 0x17401c83f30a2a)) (q (w 0xc423a841700a6 0x10ac21482a88073 0x1240c9874880a7 0x166c3ef823b11de) (w 0x39c14a87de81cf 0x10140298039070e 0x39e018847d081a 0x4a61b680090fbd))) (q (q (w 0x103420280530072 0x1d410e803108fa 0xe420b875f0f5e 0x11f4206840500a6) (w 0xa540e340758062 0x1f7c11d88d302ae 0x536018847d0b36 0x38c0a485c104c9)) (q (w 0x18d40a681710b46 0x11d402f88590656 0xe403a80e7070e 0x11f4206840500a6) (w 0x2c3c33140398062 0x227c469860902ae 0x21642cd832b0586 0xc423e847500be))))) (q (q (q (q (w 0xe341f4893480eb 0x17cc27c40e78bd2 0x15c02a828c8293 0x2640f34057871a) (w 0x17a427f83f105d6 0x53603085b48133 0x1d4018847d0251 0x17440bb854480eb)) (q (w 0x60634c87dc8253 0x10a405b419b9096 0x20c16888f8816f 0x194c24c849d0d22) (w 0x88431b41b985d2 0x252c2e086030bb2 0x235c2f741c78476 0x137c47685110266))) (q (q (w 0x71e11d81c71096 0xa5402484590085 0x166c5bd81c705ba 0x1d401c803108ea) (w 0x1a4411d832b1706 0x66a021c699094e 0x11d4024c65b00f2 0x6dc14241c78062)) (q (w 0x19c2ef41ad835a 0x9428883d51566 0x76c1a08515021a 0x2ecc1db8637026e) (w 0x6bc30180eb0bd2 0x1a9417481b9035a 0x1514311815716b2 0x18d45bd836d0a82)))) (q (q (q (w 0xe423e84750b36 0x5041958b83094e 0x11fc0218075038e 0x126c26a40258062) (w 0x189c12087728087 0x55c02185390c6a 0x71c01285cf0882 0x262033c03108fa)) (q (w 0x6e45d980e7070a 0xc8444140998c36 0x18dc09b851109be 0x140425384750132) (w 0x71c01285cf00ce 0x166c1958b7b1706 0x9603a80390062 0x2ecc2f484ff1269))) (q (q (w 0x212c33688830372 0x174430d84750642 0x1a243b085010a8a 0x1d42cd832b16f6) (w 0x11f43ac40678062 0xa044b540998062 0x14843bb825904f6 0x541b5849b0c6e)) (q (w 0x1d421a80910132 0xcc1c680a30882 0x11d401c859b0656 0x19c0be800f0062) (w 0x1d9204cc635004a 0x48c33087b51272 0xa1c2e085fd01d6 0xa8430f86410a82)))))) (q (q (q (q (q (w 0xfa43488685135a 0xba40dc801507d6 0xcc1c680a30132 0x18d45bd817d001e) (w 0xe423a859b0656 0xc423f84a700ea 0x266012806703fa 0x1a4434182a10b3d)) (q (w 0x28c3ac85f08147 0x17445c685410c46 0x18d404c81d7042a 0xe423e859b0656) (w 0x94033803108fe 0x9434c839a804b 0x960188475086a 0x15540d285d911fd))) (q (q (w 0x179c17388ab030a 0x5ec3d6851b0af2 0x1e4011854102ae 0x14fc35285cd0ec2) (w 0x2dec1b680170012 0x11f423f84750c6a 0x4a401884450072 0x19e195859b004a)) (q (w 0x11f431a80430b6d 0x1a1c01280310882 0x1352021c5cf00ce 0x11f4021861b0292) (w 0x1a1c5bd812905d2 0x166c018802500ce 0x9f2021c5cf0656 0x4dc42384d71366)))) (q (q (q (w 0x2663d487e30af2 0xffa051c4a70cc2 0x1e6c28a86eb015a 0x15e433281f5026e) (w 0x28c3d487e30132 0x146c253836d1512 0xcd402185410fd6 0x4a417486350a4a)) (q (w 0x5c5bd832b0b36 0x504222853f08ea 0x1d4012836d0012 0x11fc01c80670d0e) (w 0xc8403a40258062 0x19e33a85288087 0x53402b40438086 0x266335802080af))) (q (q (w 0xcfc051c29f04b9 0x6c431640ad8c6e 0x2d4056838d0376 0xc423a80c70072) (w 0x10c04885cd02ae 0x17440be8075086a 0x140401e832b0a82 0x2b65bd86350b36)) (q (w 0xe3408280650131 0xe45bd80ad0612 0x17440be8075018e 0xf431a832b0a82) (w 0x1f7204cc59b0a02 0xe3419f80a30316 0x5f404c81930102 0x55c01e80910ba2))))) (q (q (q (q (w 0x18d421a85010a82 0x1d401c859b0656 0xc423a8043018e 0x1d41b986368133) (w 0xcac0ab803108ea 0x28e04c8539004a 0x3ac5c681af02f9 0x19ec44c85d905ae)) (q (w 0x182405184df0cee 0x31c01c859b04ba 0x24401e81570132 0xf603a84350086) (w 0x2c445a9806f0a25 0x108c09b8a5b021e 0xb9c02b406f89be 0x1ba051c30d00af))) (q (q (w 0x220c43784df069a 0x31c1b6884b10ee 0xf43b081410642 0xcac02180990a42) (w 0x1d4018847f08ea 0x3c450886e0807b 0x12ac25d82c10742 0x20244a58acb0af2)) (q (w 0x211442588430f5a 0x24d404881411216 0xe3419f8b0b07d6 0xf44516800f0066) (w 0x5cc2e085cd0ba2 0x187420c8053016e 0x1dac2808541064e 0x2dec21a803d08a6)))) (q (q (q (w 0x11d42cd832b0c6a 0x1d401c803108fe 0x15c185400f804a 0x114c3b5832f0856) (w 0x4a4012803916f6 0x3c124832b0b36 0xb9c1f78438804b 0x166c0948b7b04d6)) (q (w 0x1d401280c70656 0x28c280403d801e 0x9407180e5007a 0xe400781290492) (w 0x3e2cd832b16f6 0x2202012cbfb1101 0x1fa432880398d22 0x3c424847d10ae))) (q (q (w 0xf6018847f08ea 0xc41b684351149 0x9b43394043801e 0x9202bc6350ed6) (w 0x188402b84a70d0e 0x17343b085410c36 0xcac31a803d10fe 0x212423e88570b36)) (q (w 0xc423a847f001e 0x3c34c80bc804b 0x10c012803108fe 0x3c09b8856804b) (w 0xf6018847d08fe 0x212425f82630071 0x11d423e8857007a 0xcac012876110fe))))))) (q (q (q (q (q (q (w 0x2294007803108fe 0xc4007843506da 0x8ac0648410801f 0xc635187a8804b) (w 0xf5c423403d86f6 0xc43d783650cea 0x1ea424887a9007a 0x36c38983be8063)) (q (w 0xc3c0ab897c807b 0x10e06d85410a86 0x15e54b820710d5 0x10fa03ac9cd06e9) (w 0x160c03640998cbe 0x19f424a84e680db 0x14415840a38cf2 0x1ad418f4047808e))) (q (q (w 0x16ec37f8afe80a3 0x13941ee40ad8e22 0xbb205ac1190bb6 0xc205bc0ff0332) (w 0x12dc4b940bd8ad6 0x25625f809481cf 0xc2078c3351099 0x5c401841058476)) (q (w 0x50616e84f68247 0x120a4c43706e9 0x5c6394872f0afe 0xc20bdc5790009) (w 0x12fc333417d8b4e 0x6b60e180308317 0xc920d7c4fb05b1 0x179420341b187be)))) (q (q (q (w 0x5e418141b786ae 0x108c35641b98b86 0x941d041c39546 0xfec33941c7974e) (w 0x7f6492827e83b7 0x7fe18386a30ee1 0x1cc2103c43d0a85 0xf9c3a442158d46)) (q (w 0x1dc210fc72f03fe 0x94e18387a10d32 0x15bc3c389e51755 0xc45b4837c84b3) (w 0x23c19f802103a2 0x2654187830d0ad2 0x7fc3a4830702a2 0x1b1c0fa86b084c7))) (q (q (w 0x1ef413385370752 0xc413f808f02ba 0x2b5439682630b22 0x94c394830f0e4e) (w 0xc1c12c81ff0e92 0x3b409b8c0084cb 0x120414d85ab0472 0x109c18389950642)) (q (w 0x87c39881ff0e92 0xc3c396808f0042 0x3b601881ff0e92 0x16a40a889950795) (w 0xc40768771060e 0x964132874703fa 0x1d24183830f04a6 0x3b63a0872903fe))))) (q (q (q (q (w 0x74e315847703a5 0xc3c0e981fd0061 0x1d1c39481ff0e92 0x3b43ce821f006a) (w 0x442076c3070e82 0x182c123824b13be 0x14d43c881f50b86 0x5744e087bd0f32)) (q (w 0x1e439a800906da 0xc3c393869f101e 0x7fc3a48729060e 0x1dc410f836d01da) (w 0x8fc1174111860e 0xf3404780210ee2 0x1cb419d88b10116 0xc1c18781a10222))) (q (q (w 0x174a088c1ff0e92 0xdf41a287910b22 0xc3409e80a900ca 0x444018823b060e) (w 0x23c01083cd1162 0x7fc3a4830f0e5a 0x102407684570676 0x1dc40888031060e)) (q (w 0x11fc5c44021860e 0x2eac346879c811f 0x2a62b787a5092e 0x15d43be808f0061) (w 0xd431587470ae6 0xc1c10f80210e52 0x4464768030811f 0x23c4078bab0afe)))) (q (q (q (w 0x3b4010856f0152 0x7fc3a483070e52 0xc41e587308043 0x1cb44ca81510b06) (w 0x15bc010830716f6 0xa642fe8a1a811f 0xd43a3857b0062 0x1b94396808f0f3a)) (q (w 0x15bc183815116f6 0x120a047c9950042 0x17042a1843f01b6 0x23c39784b71296) (w 0x1cd40ff8749061e 0x2654010856f12f6 0x36c103408f861a 0x12dc446843f0b82))) (q (q (w 0xc3c5d48bdf0e5e 0x25ec39a81ff0e92 0x14945c5830d132a 0xc1c2b7808f0042) (w 0x23c34687a48153 0x23e18380a90f3a 0x2a6183869f0ee1 0x1cb4047858504c5)) (q (w 0x84183821f16f6 0x62a076c0a9101e 0x17040698277056e 0x87c063863502a6) (w 0xc1c0ff87490042 0x12fc3a4418b932a 0x2f5c33241d383fe 0x265413b82b703a6)))))) (q (q (q (q (q (w 0x84183863502a6 0x29fa0a9c21f084e 0xe8425586451646 0x32c06b86b50e72) (w 0xd0c1a483f902a6 0x25dc0e888310e82 0x62c372859d0062 0x1c9c06380ed0e8e)) (q (w 0x2dec396830f05fa 0x203c0ff8749043e 0xc1c01085250152 0xc843a4408f811e) (w 0xebc3b840cb83fe 0xc2076c1510b3a 0x265406580ed00fe 0xc1c10f8b7b0e5a))) (q (q (w 0x23c0ff87490042 0xcfc5cc8792811f 0x16e4018842703a2 0xc3404787a10b2a) (w 0x1cb41988995061e 0x84183821f16f6 0x1cd2010c0a9101e 0xc2047c7310d32)) (q (w 0xdd40a340a98b52 0x3b627d8b668197 0x6ba0a3c0230651 0x12040ec415189e2) (w 0x62e00e835482a7 0x1b1a0d7c48304a9 0x92428241d38b02 0x7f624184ea83b3)))) (q (q (q (w 0x243a08fc11f06e9 0x16c452941ff8b66 0x15e1058056840f 0x2d2105c57117ed) (w 0x15f418940b58696 0xa606c8028843f 0xc206cc17503b9 0x8d401841758462)) (q (w 0x5ae0b5803083bb 0xc20b4c1690061 0x167401842298452 0x8c62c58030845f) (w 0xc211ac5910061 0xa6401842398b2e 0x8fe14a80308477 0xc211ec23d0061))) (q (q (w 0x224018422d845a 0x20604080308113 0xc20b7c16f0061 0x63c01842478522) (w 0x6560ca8030831f 0xc20b6c16d0061 0x21c018417382e6 0x6ee0dd8030810f)) (q (w 0xc20c9c1930061 0x6f401841bf837e 0x7160e28030837b 0x67a018c1c10061) (w 0x684045419f8342 0x6860d082a08117 0xdd2060c0d50181 0x16cc0aa41c185fe))))) (q (q (q (q (w 0x92e06184f682ab 0x2b2a129c94b0e75 0x54212ac2c10c52 0xc243c984d7108e) (w 0x54604783a50616 0x96624181230a8d 0x712131c1950ad1 0x64c3984265820a)) (q (w 0x203c34f873084db 0x9f65fd873a84f7 0x12fc13e86910e61 0x1d0213ec08f0e92) (w 0x5460a7827d02a2 0x160c394800f0e59 0x8bc12c427d8afe 0x94e325825284b3))) (q (q (w 0x22b44b68257129d 0x1592140c315096e 0xc342f184970612 0x2645dd42918e76) (w 0xf606d803d0a5e 0xb840ca823f0515 0xa56190808e8133 0x49a14cc2350521)) (q (w 0xa543a4429b884a 0x1cc42078215842a 0x1d1c1848252852b 0x15042bc814f0b82) (w 0x8424182590a8e 0x142b78215061a 0x9ec2058749096e 0x53e04782950e82)))) (q (q (q (w 0x15c43a389a70531 0x1d240a7872902e2 0x9ec21a80050816 0xc220a7c2950e82) (w 0x24123826302a6 0x15f42b8874702a7 0x196c186856f04fa 0x1cbc13d8215011e)) (q (w 0xc340a94171829e 0x9ec10a808f0cb6 0x54e11a814f0e5e 0xc3413181630611) (w 0x54c1b68235052a 0x10844aa874482a7 0x28341a280f50416 0xe843f3889681eb))) (q (q (w 0x2142d781638b76 0x91c1bf8afd01ea 0xd145778693076a 0x147410a872705fa) (w 0x23c0b881530e8e 0x54e13d82950e82 0x54c105c0090e61 0x82a0a9c27b042a)) (q (w 0x9ec10a825386da 0x1c8457e80f484c7 0x1cb41a28aef177e 0xa443a3851d04c6) (w 0x1d04047817105fa 0x1ca40a9827b052a 0x1fe063807e82e3 0xd84185856d1345)))))))) (q (q (q (q (q (q (q (w 0x1d24243807f08a2 0x1cb42d685e30d1e 0x1cbc240863b0042 0x9ec14a8215029e) (w 0x94c39d872902a6 0x1fe13d821502e2 0x5c613d82150415 0x57c351815104e1)) (q (w 0x1cc41a98237128e 0x9240a7872f0902 0x2efc5cb4151842a 0x283405a820b8b5e) (w 0x5443a3851d0e3a 0x1fc0b8807b043e 0x1d04047872705fa 0x1ca40a9827b052a))) (q (q (w 0x2b409a822a80ff 0x1cec38285af0e22 0x31439883530d22 0x25dc506837f0772) (w 0xbf400b8747068a 0x1cb403d85250e4e 0x53c397827d001e 0x85403f8259011e)) (q (w 0xa543a08021061a 0x3c414402184f6 0x65411a803080ff 0xeea0a8c23d011f) (w 0x1faa0a9c9c313a6 0x8560e28171847e 0x79c12782e70ba9 0x20410a822d03ba)))) (q (q (q (w 0x3c43782af0af2 0x5fa10ac7a113a6 0xd7c2b4862302e2 0x21941e2857f032a) (w 0x64c0ce839482ff 0x8541ae82ae833b 0x5fe0ce817f001e 0xc60ee816d0061)) (q (w 0x18402c8215917a 0x270c1dd81530b06 0x1e840ce817f1052 0x3f43d0821480b3) (w 0x6ec3aa829480c3 0xadc101417f8066 0x20ec187803b1776 0x7742e885590a8a))) (q (q (w 0x18407e817f117a 0x14842b383eb06ce 0xeec0a98583002e 0xee3d088291386) (w 0x216406d85ef021d 0x1a243aa818b048e 0x21c044817f052a 0x3c157883b00ca)) (q (w 0x54e11f826480c3 0x15e4030817f8fd6 0x3c157821710de 0xcc0bf40618076) (w 0x3ac02e810c8067 0xa2442c80650112 0x1fac11f86a302a6 0xec019802104a2))))) (q (q (q (q (w 0xce03088650afe 0x21942bf8171037d 0x1faa019c03300c2 0x21942bf8033020a) (w 0x21c3ad403380c2 0x29c23a8aa5071e 0xec3d0803306b6 0x184432857f078a)) (q (w 0x2bc5c287928067 0x178c44186230bb2 0xd6c2b486210702 0x1841e28033055e) (w 0x5ac16e40338076 0xee11f81ad050a 0xca02ec48104ed 0x1660ca803380b2))) (q (q (w 0x1865618c050d65 0x79a044c6950fd5 0x27da053c1dd045a 0x1f620a9c195047e) (w 0x1c0c108416b8d46 0x245c03c814682e3 0x1340c6414788ae 0x58408582450d42)) (q (w 0x242403d815d173e 0x99c551805082ff 0x1a443ef40518afe 0x5ce0b989b48317) (w 0x9ca0c6c337137d 0x676240844f161a 0x60c0f3824f0075 0x7140d681750452)))) (q (q (q (w 0x207201dc239032a 0x8040e24175801e 0x24ca0c1c28b0512 0xaec46a41bb8afe) (w 0x11841ec845e8403 0x60e0c181ac8407 0x85614280d1037d 0xb94572887517e1)) (q (w 0x190c28e85dd0cf2 0x8b626f834c842f 0x2144462857702e9 0x57c0c781d882eb) (w 0xda418d41d98596 0x4741218b9e846f 0xf1400783ba823b 0x96634d87da84a7))) (q (q (w 0x98e11781230a89 0x9a402383490fe9 0x1f8428e893715e2 0x1f642bb87e5127e) (w 0xdfc06280f4808f 0xd141da8aef0d26 0x82132c51d0aee 0x5600f801b002a)) (q (w 0x183c21085f90005 0xfdc0de4003910a 0x5b42e885588037 0x9a60b68542803f) (w 0x9d2139c1690909 0x3fc0da427782de 0x9ca13dc2470326 0x9ce2338247059e)))))) (q (q (q (q (q (w 0xa5a13ec6fd0fb5 0x48c0fe826f061e 0x91c29d41fd845e 0x39c1e9843e8517) (w 0xa4625b80db077e 0x91c05e8c0703f9 0x8bc14881fd896e 0x1a1c3f584b7008e)) (q (w 0x11e3ef87db0fc6 0x11a14ac20f1721 0x1f82023c6910d1e 0x12dc4b98291007a) (w 0x1f7c05480db00ce 0x11e3ed868f008e 0xa4613e828b8516 0x740098019029d))) (q (q (w 0x1fac0fe8106829f 0xa4402382c70fbe 0x11e145850f0516 0x6f614180d10379) (w 0x11e34880470fb5 0x1faa0a7c14f0f01 0x7f63ec87e10502 0x178c0ca854b03c5)) (q (w 0xa0602381e3846a 0xa043ef89a50fb9 0xa62140c6910d1e 0x2f8a141c081010e) (w 0xa041248247032a 0x1a443ed4047808e 0x24d2023c0470503 0x75e0eb82ef127a)))) (q (q (q (w 0x8da036c18900d9 0x18940a686851832 0x626235846f0c3a 0x26da11bc219033d) (w 0x1f2145c2bb0c8e 0x3f430f88a90c4a 0x57417d407d9572 0x62624481888523)) (q (w 0x8aa02dc05b046d 0x8944be40c98192 0x19a070c15b01c2 0x1be43ec422b81be) (w 0x59a11bc6910fc2 0x6a458381f100e2 0x1f8c2928185034a 0x48430c827f0ac6))) (q (q (w 0x11c33a869101fa 0xac21f416788ae 0xbec21f402b844a 0x155a073c4b701ce) (w 0x181c30581791146 0x2c1c12b843b087e 0x244c0dd81a50352 0x12dc06780e10516)) (q (w 0x6141bc806081c3 0x3f40b385630d92 0x11c33a80e10056 0x12dc3ea80050142) (w 0x2ac42e084428057 0x11c0fe86610b0a 0x1bd430c84b70cb6 0x2a6c4d686130c82))))) (q (q (q (q (w 0x1f7c01587e30bc6 0x1a440338005008e 0xb8c3f5402b89fa 0xcd4178802a81c3) (w 0xb045f7402b800a 0x11c0ac8067096e 0x6940f88b0682cf 0x4843f18563030a)) (q (w 0x19d4348861901fa 0x19c0b384b7008e 0xac00283350316 0x7d4330402b85e2) (w 0x1a3c01541678cca 0x1f8c11580088057 0x15fc2c18579046e 0x269400441a5808e))) (q (q (w 0x160c2bc88510fc6 0x7c60d28335008e 0x137454d86410381 0x192c19f845d09ae) (w 0x1f7c3f084b70292 0xbc420d83750d22 0x11c2bf8583023e 0x47e0f881a5066a)) (q (w 0x39a015c68f0056 0xdb409b80d50f36 0x1a4409080fd0312 0x2a3c02386750c76) (w 0xac03384b70a4a 0x9fa073c18b05e2 0x62c002804701be 0x1419a80e700ce)))) (q (q (q (w 0x2fc00a40e783e2 0x24a05fc6130ca6 0x13d4286801507e6 0x17445c9409389ae) (w 0x194c4a180bf002a 0x24c0a785ed1536 0x178c25b85850caa 0xbc4015822301ce)) (q (w 0xae0028067066a 0x11c015822b04fd 0x1a3c08f818b000a 0x3ec1b1402b8502) (w 0x24e2658014808f 0x7400980190041 0x9340f086e28027 0x148c1f085490706))) (q (q (w 0x3c1a78b6308d2 0x1a1c19082528033 0x1d6a00ec02b02ea 0x20c4d68a4302e6) (w 0x1a1c0ef85eb031e 0x154a041c013045e 0x93c2ec86810a36 0x20c4a181e70d0a)) (q (w 0xac31a84270dce 0x174413440838026 0x219431a822f0106 0x21bc48d851b0a3a) (w 0x1e4c19f82f10d0e 0xc84015842701fa 0x2d0442c40838316 0x20e0f18082817f))))))) (q (q (q (q (q (q (w 0x2ac40e6401d803a 0x743488a6f032a 0x11c200ec02b0106 0x1204213848b0a92) (w 0x39413b40838026 0x9ec04180f70042 0x742408249048e 0x7601582ad0056)) (q (w 0x67a041c6350319 0x22a430f806303ae 0x109c07e87931572 0xac00e863b0342) (w 0xbc403e40638026 0x18ec00e81a100c6 0x29bc00c40638d22 0x4c240842708ea))) (q (q (w 0x1ac425f8a928033 0x6a40d3820503d6 0x5340c2819f0926 0x11c45ce82f1067e) (w 0x160c124842701fa 0x115c050861900f6 0x18c033802b003a 0x7434887d8803b)) (q (w 0xac033865b0032 0x103c3ef401980c6 0xaa00cc01900c6 0x6627e8019055a) (w 0xd0200ec4b91079 0x18cc3628139063a 0x1ac01484e1155e 0xfd41bb809680c7)))) (q (q (q (w 0x28403140678a26 0x68c59684570abe 0x19a031c0db021e 0x32031c0631496) (w 0x18c43d801d08c6 0x43c039806b0346 0x1f6a006c01901a6 0x23cc41d801d8d32)) (q (w 0x3600c800d107a 0x20a4031c6990fb1 0x4dc006881901be 0x19e0ab8340801b) (w 0x19c203ec2010535 0x56c10387010646 0xf0c1d48bad0e6e 0x72412188090576))) (q (q (w 0x25e25584bb0c86 0x17440b6809b0a89 0x13ec1b7409b83ba 0x16142e6804281cf) (w 0x4ec5ae40438a42 0x47e017832281f7 0x48627684ef062d 0x22dc43f88f30071)) (q (w 0xb0436d403990ae 0xe43f441398576 0x189402d828c8073 0x79a02dc1130f26) (w 0x4c0af41498026 0x57e00984a0829f 0xb9a0b9c01304f1 0x4c45e41898026))))) (q (q (q (q (w 0x6860098a74831b 0x30a0d1c0130f61 0x4c06840c38026 0x13e009804e81a3) (w 0x1020d2c0130665 0x4c0a040418026 0x706009824a8283 0xea0dec0130379)) (q (w 0x4c053403b8026 0x72600981d8814f 0xe2009c0130429 0x16c09740398f46) (w 0x15c0d4412f81fa 0x133400a4187830e 0x1faa00ac4ef0242 0x1fb434f869511e6))) (q (q (w 0x1a7434f87df0d3e 0xe601c868d0072 0x1f9a090c0d313d9 0x486469812102b6) (w 0x138c44482a5024d 0x8fc141803a82b7 0xee33a815304a2 0x14840ca82310acd)) (q (w 0x13e0b6804e82a7 0x6fa0ebc241113d 0x4920ecc23f032a 0x159c2a5814d0c36) (w 0x4960ca82f1095a 0xa3a0c6c1950319 0x820eec0210326 0x20f2040c0870102)))) (q (q (q (w 0x19443f640878172 0x5c63f381708173 0x2620f0c20f0aad 0x135c1cf409981fa) (w 0x8c43741e388ca 0x79e34d87dc8047 0x212a0f5c2591075 0xd6443d41e783ce)) (q (w 0x25145bb41f18b62 0x7f65ec825a83eb 0x14c2081c10302e1 0x28ca01ec3b3007a) (w 0x5c609388890362 0x1774465820d1465 0x2d42d78145084a 0xe410083450aee))) (q (q (w 0x78a102c0d30363 0x1f74213813b07fa 0x210a03bc0770fbe 0x4ee01c8851001a) (w 0xe4417800d1059 0x21c400c884283c7 0x8565db886e841b 0x194528806702a1)) (q (w 0x2d0406e810f008a 0x7c09b87e101a6 0x1dc07e8753031a 0x85404c82350fbe) (w 0x19e10a80990faa 0x3403bc0990fbd 0xe41b680670276 0x1a6c3f140678336)))))) (q (q (q (q (q (w 0x26450a40dd90de 0x19c0f3806701ba 0xdb45db83ba80cf 0x2654598413b8072) (w 0x1734530825103f2 0x7940e682d50a42 0x644318856f06da 0x15bc0ca80990066)) (q (w 0xce033813b0072 0x17940a48053125d 0xcc40a987d70342 0x14842e6801f1662) (w 0xcc42588410c62 0x4ec01c857d0ade 0x18bc021401f80ce 0x10e42c884f0067))) (q (q (w 0x3442580331081 0xdb400f81e30086 0x19c09d80390afa 0x3434b8058801b) (w 0x19c2b780390276 0x115c0888022801b 0x1a8c3f5401f8072 0x51c00f86168067)) (q (w 0x115c0118235003f 0x492021c039001a 0x8d444180538bc6 0xe41b684570046) (w 0xe400681470086 0x2142021c63d001b 0x2812021c04301ba 0x69c0e88185067e)))) (q (q (q (w 0x29845988157061e 0x1ec2c1862f0b9a 0x34c4e2817e80b3 0xe41b68b730b06) (w 0x238c31e884f00cf 0xe4006858300b2 0x2162021c6970086 0xcc021800d0c7a)) (q (w 0x1714565400d8086 0x2abc0d940338582 0x26435240438e7e 0x18ec4798851107e) (w 0xe400686750cb6 0x74c1d4817081bb 0x160c03d825502ba 0x2f440d441118072))) (q (q (w 0x25a092c643152e 0x2dcc0b882d30516 0x1ec092825506da 0x20ba04bc0390b06) (w 0x224c0ab85c10ab2 0x213c15d83a91012 0x49412a811102e2 0x214401c858300f6)) (q (w 0x374050800d012e 0x37635187dc812f 0x174403289290a89 0xf2018c03102da) (w 0xdb401887e1127e 0xadc56b85448063 0x73404d816d0ba2 0x63456c833f0062))))) (q (q (q (q (w 0x158401c836d01fa 0x13c43ed80db046a 0x37435187e3055a 0x1842018c097001a) (w 0xf0c399851f013a 0x5c4121820105a6 0x49412a86430222 0x28401c858300f6)) (q (w 0x5c2018c031001a 0x1dda01ec4250402 0x1f8c3ef8561046a 0x6540eb8284812f) (w 0xb8411f84a910a2 0x16cc11088528137 0x446069803c813b 0x3404e80970136))) (q (q (w 0x5841a340978062 0x81c2dd80650afa 0x55c263823d011e 0x23f45658753048a) (w 0xb0c2fa889f11a6 0x1f94100815b0faa 0xa942728039084a 0x1f8c3f28503007a)) (q (w 0x3404b80d30d46 0x49408840318062 0x7c401c858300f6 0xc633a800d0062) (w 0x23e3f680190fb9 0x23c34880991099 0x640d5863d0072 0xc4106808f01e2)))) (q (q (q (w 0x6442d40978072 0x216a088c321107e 0x2440ec41258c7a 0x4140d58871134a) (w 0x4ee43887ed046a 0x14a0a4c32110a1 0x341b68149046a 0x4ec347809708ae)) (q (w 0x62a029c0970062 0x14c01881250c7a 0x4ee3478870824b 0x19c0fe8c0f10cd) (w 0x24443d80d30586 0x49409d868f079e 0x1422b8031001a 0x25c01c80530b06))) (q (q (w 0x4f44cb855e801b 0x1d9409b823f05c2 0x41407d86991022 0x2a74181403181a6) (w 0x147417286eb06e2 0x29dc56840538aee 0x14c0b286c90d8a 0xae452885dd0682)) (q (w 0x157c0358073057e 0x2d0425e8a5b021e 0xc43ea813701a6 0x2842468039001a) (w 0xc84018c529059a 0x8fc0eb8a5480a7 0x1a8c0188053107e 0xab406f87da80a7))))))))) (q (q (q (q (q (q (q (q (w 0x14c19087df0fba 0xed45d740318062 0xd142bb890b0c16 0x266442c40538072) (w 0x6c4029861480cf 0xd140e58577000a 0x176c08040538072 0x137c1168bb1112a)) (q (w 0xd140e58a0d0aee 0xe204bc0390b5e 0x25c10280fb8c2a 0x72c2bb800500a6) (w 0x1302029c039068a 0x1acc306851d0d92 0x43c0778073076a 0xe450685770212))) (q (q (w 0x96c2838bbc812f 0x2ef412e4101853a 0xdf41bf802f0a12 0xd1401c857700e6) (w 0x1c0403582108213 0x1ae36186c90d4e 0x155c4ff804d0529 0x974306860f1482)) (q (w 0xd140e5857702ca 0x1ac160804d8072 0x80413281010212 0x28342bb80050a52) (w 0x25c0298039068a 0x15dc00280fa812f 0xa542ab40fb8072 0x974160860d1482)))) (q (q (q (w 0x1cc1be802f04be 0xd140e585770002 0x7f2039c0390402 0x134080c2c103e6) (w 0x804132807300d6 0x28342bb8005068a 0x25c07d404d8072 0x552026c053009a)) (q (w 0x182c21083df03c2 0x15dc44a89ff1396 0x1ae01c8a0d068a 0x3bc08180ab1325) (w 0x14c02680d700d6 0xe42bb8005068a 0x1d1421285e0809b 0x80410786d51722))) (q (q (w 0x7d4520855717da 0x2c18280cb1692 0xd140e5804d072e 0xe400685770062) (w 0x5640f68abe8017 0x6a42a880a28063 0x1b7c35881270e46 0xd0c31e85f50572)) (q (w 0x61c01883490fe2 0xdb45b980a100f6 0x752026c0390aee 0x14e3f8825b0c1a) (w 0x1b41128061023d 0x46c358870104ce 0x23ac2fa82b90dbe 0x1ec085803100a6))))) (q (q (q (q (w 0xee42bb836d16e6 0x5fc01c81d10b26 0x1ec01880a1030e 0x1342bb836d16e6) (w 0x13c4097404d8072 0x6431e885b05c2 0xdb42a680f1011e 0xe402688eb0266)) (q (w 0x136069800b001a 0x16bc26f821d0b75 0x25dc1dc800300f6 0x164c062836d16e6) (w 0xe41a281cb0aee 0x2a7c090873880a7 0xdb45b985290f66 0x5fc27480310072))) (q (q (w 0xc47580310a12 0x164c06289770772 0x14c1a281cb0aee 0xe1b6803916e6) (w 0xc06b80f50205 0x3141dc805300d6 0xd144bb80050b26 0x15dc0058b73009a)) (q (w 0xe1b68039001a 0x19fa005c1f90041 0x6ea006c0f704a2 0x190c01c8a9717a2) (w 0x13626880928063 0x91400080270119 0x34c12f825b02ca 0x34c2d08b3e8003)))) (q (q (q (w 0x14e0f3883e804f 0x11a41c8842f0101 0x8e423c841309e2 0x2643ec406186b6) (w 0x60407e8aa500d7 0x1f6a036c2150006 0x854036882d0132 0x2a940758b4080db)) (q (w 0x1b4414884b1076 0x7ba036c2150006 0x1abc28a80cf005e 0x30425c8a3f004e) (w 0xc03680db026e 0x1f8c3518850804f 0x1b60308076805f 0x9c029821500d6))) (q (q (w 0x2942013c0a10006 0x11425c8029019e 0x34c09b8b41021e 0x7a022c01d0053) (w 0xe422b80230472 0x17b4027812a803f 0xec5f286010a42 0x1fac0708195047e)) (q (w 0x7c4418239055e 0xc22b8023013e 0x7e01c8027028e 0x18a013c189015d) (w 0x115c022404f8006 0x13c05d893b16b6 0x3ac05f404f842a 0xa2039caa5055a)))))) (q (q (q (q (q (w 0x115c039883b1022 0x21bc5e980031052 0x602027c04f0fd6 0xe40278023122e) (w 0x263410482b280e7 0x6145cf81bb0486 0x163c007877710ca 0xe415788771242)) (q (w 0x7c069884b09be 0x13c0018023013e 0x19a00fc0730072 0x212c3f5801f0d46) (w 0x123c01c804f00e6 0x18a00fc0730fd6 0x112011c003034a 0x8e0c0802316b6))) (q (q (w 0x8c1ba80790039 0x1e40f5401d8072 0x8e02f80530816 0x20ba00ec01d1275) (w 0x2e1c0c1404582ea 0x11b403280a9067e 0x2d0409b80eb021e 0x147411f882901a6)) (q (w 0x1fac03f83c510ca 0x109c01c801f0a9a 0x20ec001882908ea 0x15c08e404f803a) (w 0xe741e080511576 0x57449289d90682 0x13c2bc807f10ca 0xe400f88110006)))) (q (q (q (w 0x1ba027c01d1076 0x21dc408800301a6 0x74027884b045a 0x269c014401f803e) (w 0x185c00e8811003e 0x2c4200ec529003a 0x7e26f85890296 0xa6015800f0075)) (q (w 0x23f201dc02b1079 0x1ab41d081390956 0x33403e80d7178e 0x12a426f84231112) (w 0x8b45a382f9013a 0x72027c5030c86 0x1b2c00040518642 0x172439987390d7a))) (q (q (w 0x206c03588208003 0x15e06e883e80a7 0xbc02b806d00a5 0x2d6a017c00300a2) (w 0x85a029c7fb055a 0x12cc26380010ae2 0x40416188fd1596 0x15c02980390402)) (q (w 0x640d5808e8003 0x34c01c80570002 0x6028801d005e 0x20743ef802910b5) (w 0x1f7a014c03910a2 0x8cc401402f8136 0xb0c3a988fd1596 0x132428c8133027e))))) (q (q (q (q (w 0x15842a7895b08fa 0x104c35187e30faa 0x135c272802f02d6 0xbe22b803d054a) (w 0x1a8c029c68f0fd9 0x34c017802900bf 0x4028801d0006 0x85c26386048053)) (q (w 0x20bc022800f109e 0x1d43fd854d0072 0x404100815b103a 0x1f5410b87e0805f) (w 0x153400786a3020e 0x1a8c3ed404582d6 0x5e42e18ac880c7 0x1a8c02281070fc2))) (q (q (w 0x102c0b58063001e 0x404100815b005e 0x34c321854d0072 0x80c274845e805f) (w 0x183c25984c7082a 0x8fc44f86050482 0x17c3fd87df10b6 0xc0008029005e)) (q (w 0x1f92000c051003a 0x442980298d46 0x1843ee400180a2 0xab43ed402f8fc6) (w 0x1174077835080a3 0xe6427184211602 0x18615680dc80bf 0x2b2c2eb829111cd)))) (q (q (q (w 0x19606d810104be 0x18c03282c30039 0xc00e800100c2 0xc844a4884e80c3) (w 0x37c4174065801e 0x74000832100ca 0xc8440e406580c2 0xc030806500d7)) (q (w 0x170c10b4061803a 0x3641d4817102b6 0x5742bf80310066 0x3c25740338072) (w 0x1ffa019c47d0066 0xcc01c8b45001e 0x102c03140338052 0x4030816b0066))) (q (q (w 0x5c2019c003003a 0xc43bc85c3042e 0xe410081010afe 0x19603a882e8063) (w 0xf2036c84f001e 0xc403684a9009e 0x274080820102b6 0x7fc384805e8063)) (q (w 0x13c00f80cd0086 0x190c254822109be 0x2d7c0698030803f 0x222400f807c8063) (w 0xc440e84a909be 0x184019809d16be 0x7e000801d0006 0xe400f86a3011d))))))) (q (q (q (q (q (q (w 0x7c00e80390222 0x3c34788668063 0xe4205803b1292 0x400e800302d6) (w 0x72019c01f0062 0x213a000c0011292 0x7400780010642 0xac04340018066)) (q (w 0x403540398072 0xcc01c801d0006 0x82000c01f0062 0x2044f58a25065a) (w 0x2cda001c47d0152 0x21200ec5890232 0xb4081401f8aee 0x25dc4758345021a))) (q (q (w 0x171c3ad402d80f6 0x212c12481c106a6 0x42018c0010fd6 0x401887eb08ae) (w 0x19cc224805c8063 0x68c25a40338002 0xcc0af8001048e 0x98c30d8623066e)) (q (w 0x120c2e6822f12f6 0xce01880010246 0x48c019850b0735 0xce0008031086a) (w 0x84c15a80a50285 0x5341f2808b033e 0x39c3c9812f00b6 0x62407e8427066e)))) (q (q (q (w 0xe60008249004e 0x146c08a86691245 0x67c2ab813103be 0x13ec023833f0226) (w 0x1c5c265804d067a 0x62401381850072 0x9242138483007e 0x9e00080fd13fa)) (q (w 0x109c22380e716c5 0x407180e50042 0x13422280ec8073 0x407180e50042) (w 0x5dc1358172807b 0xe401e81db0ce6 0x39401080b702be 0x1a6407e802701c6))) (q (q (w 0x92441084830b9a 0xcc00784330d2e 0x9a01cc0010062 0x1f8c09b88eb018e) (w 0x1a6402c850306da 0x24ec01880390066 0x12401840278062 0x3940414027804e)) (q (w 0x9c45b887e8063 0xce2238128804f 0x9a01cc6a9004d 0x9d2013c0390d2a) (w 0x2b201cc24d01c6 0x4018403d828a 0xe600080388063 0x11cc4fc83190029))))) (q (q (q (q (w 0xef40bc8830802b 0x190c4a58167040e 0x131c4a5403f8b06 0x266c26d803e8087) (w 0xfe2c1807b085a 0xd142d781350079 0xb603d842d005a 0x49a01ec0c911d5)) (q (w 0xfda023ca9302ce 0x91c0df81ad01a2 0x12611780010326 0x171c24180390042) (w 0x48c05e8249048e 0x243ec404d8002 0x82027c001001e 0x342e3805981fe))) (q (q (w 0x16e1a981af0282 0xfc07581c1011d 0x149425f813704c2 0xfe000836d16e6) (w 0x5401880f700b1 0x16c3ef401588e6 0x15c0008249002a 0x1340278027007e)) (q (w 0x12f45ac8ba6802b 0x12fc4238137007a 0x13c018cb4f0cb6 0xf6013804d002a) (w 0x1f7c429802d006d 0x10d400b8b4f10a2 0xde00080270a4a 0x2d3c3f2802d0fc5)))) (q (q (q (w 0x10d400b86a300a6 0x401b80270a4a 0x13400a804f007a 0x5400789fc802b) (w 0x560008017009a 0xe42e38049101d 0x120c0918247017a 0xb600080150492)) (q (w 0x6bc33f85c71529 0x92442487e906a6 0x1c4201bc001002a 0x304459583a1004a) (w 0x13cc321813705f2 0xb44068873004e 0x21b40078827006e 0x400a87e9002e))) (q (q (w 0x2204003849e801f 0x1fa41a985c7001e 0x1e00080150492 0x1a344e480b90fb9) (w 0xa4c01385990d3e 0x622007c001000e 0x3a41f1848b0066 0x120c2cc869d0096)) (q (w 0x1c14982490b8e 0x9c2003c001001e 0x413a400f8002 0x9e0008352802b) (w 0x38a016c00104dd 0x407240338002 0xf6000824c806f 0x120201fc00108a9)))))) (q (q (q (q (q (w 0x424140498002 0x13600082488097 0x122a027c0010909 0x40a740538002) (w 0x16600081fa80af 0x129202dc00102bd 0x425a405d8002 0x186000840e80bf)) (q (w 0x142a035c00103ed 0x4293406d8002 0x1ce00084d280df 0x9fa03bc0010a59) (w 0x4299407d8002 0x20e000833880ff 0xf22042c0010ab5 0x415540878002))) (q (q (w 0x23600085bc8117 0x5a047c0010185 0x40da40178002 0x4600080108127) (w 0xa4a004c0010011 0x409140978002 0x26e000816e8133 0x5a204ec001048d)) (q (w 0x405e409f8002 0x29600082728147 0x9ea055c0010339 0x40e440ad8002) (w 0x2be2fb8a7c8003 0x213201dc03b1071 0x4a05bc8490056 0x4e117805b031e)))) (q (q (q (w 0x41402b818f037d 0x26400387db045e 0x1faa02dc0a3013a 0x26402680010026) (w 0x65a009c0a3013a 0x4c02d80a3056e 0x2cec25c80b28027 0x16e009806900e2)) (q (w 0x17c0cf8007144d 0x12c07e80530126 0x17e04b8013002e 0x5c438817b1101) (w 0x1a6003803b0026 0x9f2038c4a3033d 0x2663f187e90af2 0x1c3ed80611059))) (q (q (w 0x35402d810e8147 0x1f7c3ea80a3026e 0x177419f8b1c80b7 0x182c20e81790f26) (w 0xaf4162843f0832 0x3540cb84c5139e 0x1f5405182cd0c86 0x13c400980170fc6)) (q (w 0x28a02dc7dd00b6 0x37441f80131402 0x16e02d800900c2 0x1fa4051c0611091) (w 0x1fb4030884c8167 0x1c059802b00b6 0x5c003809880b7 0x26602d84570026))))) (q (q (q (q (w 0x24351801f105d 0xac0348099004e 0x16c00b80071066 0x142c18008803f) (w 0x26402d8013003e 0x1a8c4d38856803f 0x7c41c809900b6 0xbdc09640b3800e)) (q (w 0x26ac08a888b09ae 0x17410d81df0432 0x27dc20a80f3033e 0x2cc03488af011a) (w 0x23c013801f1072 0x1c025805b0132 0x4e0098017009a 0x1f7a00bc7dd00be))) (q (q (w 0x5c009869d134e 0x4c4b380070fb6 0x712003c0130d3e 0x20c01040138102) (w 0x8200bc0490116 0x14c00fc033006e 0x12403e809d015a 0x26c00a404b81fa)) (q (w 0x1f72029c049006e 0x1c3ed87df0096 0x65c18080ae8097 0x29428a87eb1302) (w 0x6243f1810703d2 0x24c14381850ac2 0x12e449384db01fa 0x1f7c03e809d026e)))) (q (q (q (w 0x13402587e10faa 0x20fa02dc7e9000e 0x16c42088450182 0xb2025c0070096) (w 0xb601080370136 0x27c04d800d0041 0x12a006c0ad047e 0xcc055403780c2)) (q (w 0xb6045802c8067 0x1d7415b813d00ed 0x240828a8311fa 0x2c400384bf00fa) (w 0x28c01b804b107e 0x262c16d40378096 0x25423d87e10fb6 0x8ec01f89c90c7e))) (q (q (w 0x1f74003803702fa 0xfe01b86950fbe 0x1f401f869f006d 0xdc34f87df000e) (w 0xfe03c87ea806f 0x1fa2025c651006d 0x1f6c01b803f807e 0x16e025803706ea)) (q (w 0x1f843f4857f04f9 0x22402d405d800e 0x21fa02dc0370ca2 0x115c34c80118022) (w 0x77202fc03700b6 0x1a611f804d00a6 0x16c34f804b00bd 0xdc03388248097)))))))) (q (q (q (q (q (q (w 0x1f7a02dc04b10b2 0x2834105405f8096 0x1fec033c71d0a3a 0x12c427803710a6) (w 0x15c00b4077800e 0x1dc4288ae917fe 0x1ec216821f05c2 0x15f4243807300d2)) (q (w 0x134013800906da 0x16c01b845710ae 0x1c02f804b109e 0xdc032805f0d3e) (w 0x1c25780378096 0x16e35180368097 0x1044ed86210015 0x11e42c78b5706b6))) (q (q (w 0xb3401b400b8826 0x10743f282168083 0x10c42628a7d1526 0xdc02d802f0a3a) (w 0x14401b405f926e 0x12c42dd405180c2 0x17a032c6f71316 0x2ca40b5405f8faa)) (q (w 0x12c020803700be 0x107410b405f80a2 0x10c42628a7d1526 0xdc00587e30a3a) (w 0x2e3ea89370142 0x24fc4f1801d00c9 0x1f5402f800b02d6 0x24dc05080370a06)))) (q (q (q (w 0x1c028804b0082 0x1a8c017400b80b6 0x15c42be857f02d6 0x1f7402580370016) (w 0x1fa2005c0370d46 0x2c01b869d00c2 0x2c34e8848803b 0xfa005c01d006e)) (q (w 0x140c0f580230022 0x10a008c40b08ae 0x9b4009401d8b86 0x2a4c05384a7010e) (w 0x2a402680530546 0x4c0ad80448027 0x2c01b816b08fa 0x1a4c0b140138fca))) (q (q (w 0xed41a285af06fe 0x6e405a84310026 0x12c00585030a3a 0x1a8c3f287d50c86) (w 0x3e400f4013806e 0x1584142828900b2 0x196c02680130fc6 0x4e01b80490d46)) (q (w 0xc01e842b0065 0x4c0e6810708fa 0x1c32180370d46 0x102c04e801100c6) (w 0xdc3d1800b006e 0x2c00880368007 0x147421882168023 0x2c033804a8027))))) (q (q (q (q (w 0x42c22d87208047 0x6cc09a81170802 0x1bbc3a180250e36 0x140c1d0870d0e22) (w 0x10b40118643006e 0x12c2bf807b043e 0xa9402340238016 0xbe27184b31112)) (q (w 0x135c0e140238046 0x4cc09a8519044e 0x2a4c3748025094e 0x4c1d08711039e) (w 0x2d438e801d006e 0x15fc005851d0862 0x2a4c0ad40138096 0x147421880130966))) (q (q (w 0x4e005804b0afe 0x1d4c28c81b70991 0x6cc099813509ae 0x1c343888743004a) (w 0x104c3ea800b0742 0x963f1803708fa 0x7c16b85d9074d 0x1324153888915ca)) (q (w 0x11f402483d109ca 0xbc0124033806e 0x7400987e30066 0xa43ea841308fa) (w 0x12c01b86a302d6 0x8a009c00b0c86 0x4c5a786a30fca 0x4e0058643006e)))) (q (q (q (w 0x4400986a300b9 0xc0058457006e 0xc3d180368007 0x5a001c0370d3a) (w 0xd403f828500e2 0xb2005c097009a 0x1ac49140018002 0x46024801f0042)) (q (w 0x1b9c04f81bd009d 0x64c144828500aa 0x13402480530022 0x1540de4011813a) (w 0x12401c800f0042 0x6a007c09d009a 0x15c0c9822905be 0x14c03780390042))) (q (q (w 0x8fc01d80910092 0x4e001804d0fda 0x3403680851105 0x242be800501e2) (w 0x1fb411f88671102 0x6ac00380030026 0x3a006c0030fda 0xa1414486e7013e)) (q (w 0x2740268053032a 0x440468000801f 0xec04e800f0a46 0x60018007001a) (w 0xac007c6910fd1 0x6000800d086a 0x2006c00312ce 0x1fb2000c00d0d3e)))))) (q (q (q (q (w 0x1692006c0030012 0x34440809708fe 0x36001882b0092 0x71a008c6a30fd9) (w 0x211c35d83d509b2 0x1f942bf8137178a 0x18ec3ea803f0fc2 0x1c000807d0012)) (q (w 0x3a004c0090fbe 0x2600680090d1a 0x26004868f0019 0x24006c85f0075) (w 0x66414740098006 0x1bc00a8057003e 0x24402687ed004e 0xfa009c0030092))) (q (q (w 0x3c431d86910062 0x62c00180010032 0xbc4348800a802b 0x54343800f0002) (w 0xc00680090026 0x1a3c00180110013 0x2e21a80098012 0x1fa2006c0030fd9)) (q (w 0x3e005800d0056 0x36007868d0019 0x2c433802b10c5 0x2da003c003000e) (w 0x22042bf800500c2 0xc0008009000e 0x28a000c00b001a 0x2c00680010056)))) (w 0x3434f800900ea 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h12 h14 h15 h28 h32 h44 h58 h59 h64 h76 h78 h79 h91 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4088,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1111 85),(R Z2035 u56 56),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z177,Z4166,Z177,Z177⟩,(R u91 Z1381 91),(R Z2271 u76 76),(R u128 Z3239 128)⟩,⟨(R u12 Z566 12),(R u37 (R u1 Z1672 1) 37),Z2429,Z3639⟩,⟨Z933,(R (R Z1844 u44 44) u164 164),Z2663,Z3996⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4107,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1180,(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨Z387,(R Z1446 u76 76),(R u101 Z2317 101),(R u128 Z3309 128)⟩,⟨(R (R u14 Z697 14) u142 142),Z1735,(R u121 Z2516 121),Z3697⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),Z2688,Z4014⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,Z2144,Z3105⟩,⟨(R u65 Z447 65),Z1518,Z2346,Z3430⟩,⟨(R u79 Z813 79),Z1770,Z2588,Z3823⟩,⟨Z1038,(R u37 Z1911 37),Z2753,Z4039⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1315,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z479,(R u91 (R u79 Z1585 79) 91),Z2390,Z3525⟩,⟨Z903,Z1808,Z2636,Z3912⟩,⟨(R u85 Z1068 85),(R u37 Z1974 37),(R Z2830 u56 56),(R Z4071 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4092,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1131 21),(R u120 Z2047 120),(R u57 Z2925 57)⟩,⟨Z186,(R (R u91 Z1391 91) u123 123),(R Z2275 u76 76),(R u128 Z3293 128)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),Z2444,Z3645⟩,⟨Z946,Z1865,Z2676,Z4000⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4112,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1213,(R u121 Z2096 121),(R u121 Z2974 121)⟩,⟨Z405,(R u21 Z1458 21),Z2330,Z3318⟩,⟨(R u79 Z772 79),Z1751,Z2548,Z3756⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2692 120),(R Z4019 u32 32)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2161,(R u57 Z3117 57)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1533,Z2356,Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,Z2592,Z3866⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),(R Z2776 u56 56),Z4043⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4148,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1325,(R Z2217 u123 123),(R u128 Z3187 128)⟩,⟨(R (R Z507 u76 76) u78 78),(R u91 Z1592 91),(R Z2406 u15 15),Z3551⟩,⟨Z920,Z1814,(R Z2644 u123 123),Z3981⟩,⟨Z1076,(R u101 Z1995 101),(R u120 Z2840 120),(R Z4076 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4099,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1144 21),(R u120 Z2051 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z298 u69 69) u78 78),(R u91 Z1422 91),(R u37 Z2284 37),(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u79 Z657 79),Z1723,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨Z969,Z1869,(R u120 Z2680 120),Z4004⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1219,(R u121 Z2109 121),(R u121 Z2978 121)⟩,⟨(R u1 Z417 1),(R u85 Z1490 85),(R u14 Z2336 14),Z3323⟩,⟨(R u79 Z776 79),Z1755,(R (R Z2562 u58 58) u178 178),Z3774⟩,⟨Z1018,(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37),Z4028⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2167,(R u121 Z3138 121)⟩,⟨(R u14 (R u12 Z470 12) 14),(R Z1549 u78 78),Z2372,Z3503⟩,⟨(R u85 (R u65 Z868 65) 85),Z1788,Z2613,Z3901⟩,⟨(R u21 Z1052 21),Z1958,(R u120 Z2792 120),Z4048⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4153,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1336,(R Z2222 u123 123),(R u128 Z3200 128)⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 (R u79 Z1598 79) 91),(R u79 Z2415 79),Z3560⟩,⟨Z924,Z1822,Z2649,(R Z3988 u32 32)⟩,⟨(R u21 Z1081 21),Z2009,Z2858,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1167 85),Z2064,(R u121 Z2934 121)⟩,⟨(R u79 Z346 79),(R u91 Z1429 91),(R u101 Z2304 101),(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u14 Z684 14),Z1728,Z2483,Z3689⟩,⟨(R u91 Z979 91),(R u37 Z1879 37),(R u120 Z2684 120),Z4008⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4121,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1225,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R u65 Z440 65),(R u14 Z1506 14),(R u14 Z2342 14),Z3359⟩,⟨(R u14 Z792 14),Z1760,Z2574,Z3817⟩,⟨Z1027,(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),(R Z4035 u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2181,Z3155⟩,⟨(R u12 Z474 12),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2383,Z3519⟩,⟨Z894,Z1798,(R (R Z2619 u59 59) u179 179),Z3906⟩,⟨(R u85 Z1061 85),(R u37 Z1969 37),Z2806,(R Z4067 u32 32)⟩⟩,⟨⟨⟨Z160,Z4159,Z160,Z160⟩,Z1340,Z2254,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u128 Z1650 128),(R u79 Z2424 79),Z3613⟩,⟨Z928,Z1834,Z2656,Z3992⟩,⟨(R u85 Z1104 85),Z2022,(R u128 (R u120 Z2894 120) 128),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4089,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1128,Z2042,(R u120 Z2908 120)⟩,⟨⟨Z179,Z4167,Z179,Z179⟩,(R u91 Z1384 91),(R Z2272 u76 76),(R u128 Z3246 128)⟩,⟨(R u12 Z567 12),(R u37 (R u1 Z1677 1) 37),Z2435,Z3641⟩,⟨Z934,Z1846,Z2667,Z3997⟩⟩,⟨⟨⟨Z35,Z4108,Z35,Z35⟩,Z1182,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨Z400,Z1447,(R u101 Z2320 101),(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u79 Z755 79),Z1737,Z2537,Z3701⟩,⟨Z1001,(R u101 Z1889 101),Z2689,Z4015⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u57 Z1242 57),Z2154,(R u57 Z3106 57)⟩,⟨(R u65 Z450 65),(R u14 Z1519 14),(R u14 Z2347 14),Z3488⟩,⟨(R (R Z829 u76 76) u78 78),Z1771,Z2589,Z3824⟩,⟨Z1039,(R u37 Z1913 37),Z2770,Z4040⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4145,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1316,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z495,(R u91 Z1586 91),Z2394,Z3545⟩,⟨Z904,Z1809,Z2639,Z3913⟩,⟨(R u85 Z1069 85),(R Z1983 u167 167),(R u120 Z2837 120),(R Z4072 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4093,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1133 21),Z2048,(R u57 Z2926 57)⟩,⟨(R Z191 u76 76),(R (R u91 Z1392 91) u123 123),Z2276,(R u128 Z3294 128)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),Z2450,Z3651⟩,⟨(R Z957 u27 27),Z1866,Z2677,Z4001⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4113,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1214,(R u121 Z2100 121),(R u121 Z2975 121)⟩,⟨Z406,(R u85 Z1475 85),Z2332,Z3319⟩,⟨(R u79 Z773 79),Z1752,Z2551,Z3757⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1894 101),Z2693,Z4020⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4131,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u121 Z1268 121),Z2164,(R u57 Z3118 57)⟩,⟨(R u12 Z462 12),Z1537,Z2361,Z3496⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2593,Z3868⟩,⟨(R u21 Z1048 21),(R u101 Z1937 101),(R Z2777 u56 56),Z4044⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4149,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1328,(R Z2219 u123 123),(R u128 Z3188 128)⟩,⟨Z512,(R u79 Z1595 79),(R Z2408 u15 15),Z3555⟩,⟨Z921,Z1817,(R Z2645 u123 123),Z3983⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),(R u120 Z2841 120),(R Z4077 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1156 85),(R u120 Z2054 120),(R u121 Z2931 121)⟩,⟨(R u79 Z331 79),(R u91 Z1424 91),(R u37 Z2287 37),(R u128 Z3300 128)⟩,⟨(R u79 Z660 79),Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u91 Z970 91),Z1870,Z2681,Z4005⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1220,Z2112,(R u121 Z2979 121)⟩,⟨(R u1 Z421 1),(R u85 Z1493 85),(R u14 Z2339 14),Z3325⟩,⟨Z777,Z1756,(R (R Z2563 u58 58) u178 178),Z3810⟩,⟨Z1019,(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37),Z4029⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4135,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 Z1280 121),Z2168,(R u121 Z3143 121)⟩,⟨(R u14 (R u12 Z471 12) 14),(R Z1550 u78 78),(R Z2378 u78 78),Z3505⟩,⟨(R u85 (R u65 Z873 65) 85),Z1791,(R (R Z2615 u59 59) u179 179),(R Z3903 u32 32)⟩,⟨(R u21 Z1057 21),(R u37 Z1959 37),(R u120 Z2794 120),Z4049⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4156,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1337,Z2250,Z3209⟩,⟨(R u91 (R u79 Z550 79) 91),(R u128 Z1639 128),(R u79 Z2418 79),Z3608⟩,⟨Z925,Z1825,Z2650,Z3989⟩,⟨(R u21 Z1083 21),Z2011,(R u128 (R u120 Z2887 120) 128),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨Z373,Z1431,(R u101 Z2310 101),(R u128 Z3306 128)⟩,⟨(R u14 Z687 14),Z1729,Z2488,Z3690⟩,⟨(R u91 Z980 91),(R u37 Z1880 37),(R u120 Z2685 120),Z4011⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u120 Z1226 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3052⟩,⟨(R u65 Z441 65),Z1507,Z2343,Z3373⟩,⟨(R u12 Z795 12),Z1761,Z2577,Z3818⟩,⟨Z1029,(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),Z4036⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2188,Z3158⟩,⟨(R u12 Z475 12),(R u91 Z1580 91),Z2385,Z3521⟩,⟨Z897,Z1799,(R (R Z2620 u59 59) u179 179),Z3907⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),Z2823,(R Z4068 u32 32)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4160,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u91 Z1369 91),Z2257,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),Z1653,(R u79 Z2426 79),Z3632⟩,⟨Z929,(R (R Z1839 u44 44) u164 164),Z2657,Z3993⟩,⟨(R u85 Z1107 85),Z2026,(R u128 (R u120 Z2899 120) 128),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4090,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1129,(R u120 Z2043 120),(R u57 Z2923 57)⟩,⟨Z180,(R (R u91 Z1389 91) u123 123),(R Z2273 u76 76),(R Z3263 u123 123)⟩,⟨(R u12 Z570 12),(R u37 (R u1 Z1678 1) 37),Z2437,Z3642⟩,⟨Z936,Z1853,(R u120 Z2674 120),Z3998⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4109,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1188,Z2086,(R u121 Z2944 121)⟩,⟨Z402,(R u21 Z1449 21),Z2325,(R u128 Z3313 128)⟩,⟨(R u79 Z759 79),Z1749,Z2541,Z3752⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1890 101),(R u120 Z2690 120),Z4016⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1245 57),Z2156,(R u57 Z3111 57)⟩,⟨Z455,(R u14 Z1520 14),(R u14 Z2348 14),Z3491⟩,⟨Z830,Z1773,Z2590,Z3825⟩,⟨Z1040,(R u101 Z1932 101),Z2771,Z4041⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,Z1319,Z2198,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z505,(R u79 Z1587 79),Z2399,Z3546⟩,⟨Z906,Z1811,(R Z2641 u123 123),Z3916⟩,⟨(R u85 Z1073 85),(R u101 Z1985 101),(R u120 Z2838 120),(R Z4073 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1140 21),(R u120 Z2049 120),(R u57 Z2927 57)⟩,⟨(R Z270 u5 5),(R (R u91 Z1393 91) u123 123),(R u37 Z2278 37),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨(R Z962 u27 27),Z1867,(R u120 Z2678 120),Z4002⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R u121 Z2976 121)⟩,⟨(R u1 Z408 1),(R u85 Z1482 85),(R u14 Z2333 14),Z3321⟩,⟨(R u79 Z774 79),Z1753,Z2553,Z3765⟩,⟨Z1016,(R u101 Z1895 101),Z2697,Z4024⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1271 121),Z2165,(R u121 Z3132 121)⟩,⟨(R u12 Z463 12),Z1539,Z2366,Z3500⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,Z2594,Z3898⟩,⟨(R u21 Z1049 21),(R u101 Z1938 101),(R u120 Z2790 120),Z4045⟩⟩,⟨⟨⟨Z151,Z4151,Z151,Z151⟩,Z1331,(R Z2220 u123 123),(R u128 Z3198 128)⟩,⟨(R u12 Z516 12),(R u91 (R u79 Z1596 79) 91),Z2409,Z3557⟩,⟨Z922,Z1818,(R Z2646 u123 123),Z3984⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),Z2850,(R Z4078 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4101,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1157 85),Z2055,(R u121 Z2932 121)⟩,⟨(R u79 Z334 79),(R u91 Z1425 91),(R u37 Z2290 37),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R (R Z669 u69 69) u78 78),Z1726,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u91 Z971 91),(R u37 Z1875 37),Z2682,Z4006⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1221 120),Z2117,(R u121 Z2980 121)⟩,⟨(R u65 Z434 65),Z1496,Z2340,Z3327⟩,⟨(R u14 (R u12 Z788 12) 14),Z1757,(R (R Z2565 u58 58) u178 178),Z3811⟩,⟨Z1022,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),Z4032⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4136,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1288,Z2169,(R u121 Z3144 121)⟩,⟨(R u14 (R u12 Z472 12) 14),(R Z1552 u78 78),(R Z2379 u78 78),Z3506⟩,⟨(R u85 (R u65 Z875 65) 85),Z1796,(R (R Z2616 u59 59) u179 179),Z3904⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z2797,(R Z4065 u32 32)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4157,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1338,Z2251,Z3211⟩,⟨(R u79 Z551 79),(R u128 Z1647 128),Z2420,Z3610⟩,⟨Z926,Z1828,Z2651,Z3990⟩,⟨(R u21 Z1085 21),Z2016,(R u120 Z2888 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4105,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1170 85),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨(R Z375 u136 136),Z1433,(R u101 Z2311 101),(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u14 Z689 14),Z1732,(R u57 Z2490 57),Z3691⟩,⟨(R u91 Z982 91),(R u37 Z1882 37),(R u120 Z2686 120),Z4012⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1227 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z3097 128)⟩,⟨(R u65 Z443 65),(R u14 Z1510 14),(R u14 Z2344 14),Z3422⟩,⟨(R u79 Z811 79),Z1763,Z2583,Z3820⟩,⟨Z1036,(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z4037⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3166⟩,⟨(R u14 Z476 14),(R u79 Z1582 79),Z2387,Z3522⟩,⟨Z898,Z1800,Z2627,Z3908⟩,⟨(R u85 Z1064 85),(R u37 Z1971 37),Z2824,(R Z4069 u32 32)⟩⟩,⟨⟨⟨Z164,Z4161,Z164,Z164⟩,(R u91 Z1372 91),Z2260,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u91 (R u79 Z557 79) 91),Z1659,(R u79 Z2427 79),Z3633⟩,⟨Z930,(R (R Z1842 u44 44) u164 164),Z2661,Z3994⟩,⟨(R u85 Z1108 85),Z2029,(R u128 (R u120 Z2900 120) 128),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4091,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),Z2044,(R u57 Z2924 57)⟩,⟨Z183,(R (R u91 Z1390 91) u123 123),(R Z2274 u76 76),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2439,Z3644⟩,⟨Z943,Z1862,Z2675,Z3999⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4111,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1206 u32 32) u56 56),(R u121 Z2093 121),(R (R u121 Z2945 121) u123 123)⟩,⟨Z404,(R u21 Z1452 21),Z2329,Z3317⟩,⟨(R u79 Z771 79),Z1750,Z2547,Z3755⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2691 120),Z4017⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1256 u27 27),Z2158,(R u57 Z3112 57)⟩,⟨Z459,Z1527,(R u14 Z2349 14),Z3493⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,Z2591,Z3854⟩,⟨Z1041,(R u101 Z1933 101),Z2773,Z4042⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4147,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1322,Z2205,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z506 u76 76) u78 78),(R u91 (R u79 Z1591 79) 91),(R Z2404 u15 15),Z3550⟩,⟨Z908,Z1813,(R Z2642 u123 123),Z3917⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u120 Z2839 120),(R Z4074 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),Z2050,(R u57 Z2928 57)⟩,⟨Z285,(R u91 Z1421 91),(R u37 Z2281 37),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1712,(R (R Z2457 u44 44) u176 176),Z3663⟩,⟨(R u91 Z967 91),Z1868,(R u120 Z2679 120),Z4003⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1218 120),(R u121 Z2106 121),(R u121 Z2977 121)⟩,⟨(R u1 Z415 1),(R u85 Z1488 85),Z2335,Z3322⟩,⟨(R u79 Z775 79),Z1754,Z2560,Z3773⟩,⟨Z1017,(R u101 Z1896 101),Z2700,Z4025⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2166,(R u121 Z3137 121)⟩,⟨Z469,Z1544,Z2367,Z3501⟩,⟨(R u85 (R u65 Z862 65) 85),Z1787,Z2606,Z3899⟩,⟨(R u21 Z1050 21),Z1957,(R u120 Z2791 120),Z4047⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4152,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1335,(R Z2221 u123 123),(R u128 Z3199 128)⟩,⟨(R u12 Z521 12),(R u91 Z1597 91),Z2413,Z3559⟩,⟨Z923,Z1819,Z2647,(R Z3987 u32 32)⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),Z2851,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1166 85),(R u120 Z2056 120),(R u121 Z2933 121)⟩,⟨(R u79 Z335 79),(R u91 Z1427 91),(R u37 Z2291 37),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u14 Z683 14),Z1727,(R u128 Z2477 128),Z3670⟩,⟨Z972,(R u37 Z1878 37),Z2683,Z4007⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u120 Z1223 120),Z2124,(R u121 Z2981 121)⟩,⟨(R u65 Z437 65),Z1500,Z2341,Z3328⟩,⟨(R u14 (R u12 Z790 12) 14),Z1758,(R (R Z2567 u58 58) u178 178),Z3816⟩,⟨Z1026,Z1905,(R u37 (R u21 Z2720 21) 37),Z4033⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1305,Z2170,(R u121 Z3150 121)⟩,⟨(R u12 Z473 12),Z1553,Z2382,Z3517⟩,⟨Z883,Z1797,(R (R Z2618 u59 59) u179 179),Z3905⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),Z2804,(R Z4066 u32 32)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4158,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1339,Z2252,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z554 91),(R u128 Z1648 128),(R u79 Z2421 79),Z3612⟩,⟨Z927,Z1831,Z2655,Z3991⟩,⟨(R u85 Z1103 85),Z2020,(R u128 (R u120 Z2893 120) 128),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4106,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1171 85),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨Z381,Z1435,(R u101 Z2316 101),(R u128 (R u120 Z3308 120) 128)⟩,⟨(R (R u14 Z693 14) u142 142),Z1734,Z2511,Z3694⟩,⟨Z985,(R u37 Z1885 37),Z2687,Z4013⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1228 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3102 u123 123)⟩,⟨(R u65 Z446 65),(R u14 Z1517 14),(R u14 Z2345 14),Z3427⟩,⟨(R u79 Z812 79),Z1765,Z2586,Z3821⟩,⟨Z1037,(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),Z4038⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3178⟩,⟨(R u14 Z478 14),(R u91 Z1584 91),Z2388,Z3524⟩,⟨Z899,Z1801,Z2630,Z3909⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),(R Z2829 u56 56),(R Z4070 u32 32)⟩⟩,⟨⟨⟨Z174,Z4165,Z174,Z174⟩,(R u91 Z1375 91),Z2263,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u91 Z558 91),(R u37 (R u1 Z1666 1) 37),(R u79 Z2428 79),Z3635⟩,⟨Z932,(R (R Z1843 u44 44) u164 164),Z2662,Z3995⟩,⟨(R u85 Z1109 85),(R Z2034 u56 56),(R u120 Z2901 120),Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
