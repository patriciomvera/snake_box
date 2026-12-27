import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2739357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772467302) (lf 57349) (lf 57349)) (lf 8560118005452542083208) (lf 1712209) (lf 8255135803)) (node (lf 95118293082253) (lf 97318390276241) (lf 1810525) (lf 3309867)) (node (lf 3691175943) (lf 68723570810925) (lf 53332690051153) (lf 116557896908816)) (node (lf 303139) (lf 12027736550504854511622) (lf 7315693613) (lf 100067638165556))) (node (node (lf 2483101701) (lf 3288703013) (lf 6107603027) (lf 69826438225983)) (node (lf 97316510998665) (lf 103916265447573) (lf 68725718491165) (lf 3342661)) (node (lf 163848) (lf 8523341883) (lf 9445746397715736690848) (lf 116558702215196)) (node (lf 88255274378863047984037892) (lf 876621) (lf 7449927727) (lf 125356540198966))) (node (node (lf 2617319431) (lf 1433647) (lf 120960776315076) (lf 3227907)) (node (lf 10403094675) (lf 855785096552431766) (lf 139103322218653) (lf 3277149)) (node (lf 86322065875085) (lf 507964) (lf 129757943210180) (lf 1597475)) (node (lf 56628003282983) (lf 7315497029) (lf 7382859856) (lf 17047249022))) (node (node (lf 73735) (lf 16040583343) (lf 136903762043093) (lf 3244315)) (node (lf 46732801187861) (lf 12819341499) (lf 12913288357382577635406) (lf 3342701)) (node (lf 14966546583) (lf 11953940565911115702276) (lf 136904835915945) (lf 16912769148)) (node (lf 1384489) (lf 6376005711) (lf 2089191) (lf 138552827412566)))) (node (node (node (node (lf 1204357) (lf 16643981419) (lf 1204357) (lf 1204357)) (lf 483375) (lf 6510223437) (lf 68727664902204)) (node (lf 918828892453707908) (lf 3557187603) (lf 68725718605909) (lf 3277107)) (node (lf 47832446984199) (lf 103916399665309) (lf 6510313552) (lf 126453501706256)) (node (lf 1351843) (lf 1035945575865442498) (lf 68726792429645) (lf 123157382692916))) (node (node (lf 4630814725) (lf 3020201997) (lf 6107586579) (lf 69826371108926)) (node (lf 7674566190327676371080) (lf 101167217803412) (lf 105181121517887267174711324) (lf 3293511)) (node (lf 10537361555) (lf 69823216705591) (lf 1876069) (lf 126454307012636)) (node (lf 125905692598437) (lf 1679555) (lf 69826438291535) (lf 136351656640566))) (node (node (lf 4765048839) (lf 4228243495) (lf 990910679573102740) (lf 3318163)) (node (lf 1946329107) (lf 136901614280873) (lf 139103053652125) (lf 3244383)) (node (lf 103914654638229) (lf 1614019) (lf 1062977070777794724) (lf 14362001443)) (node (lf 56628540203047) (lf 14832771277) (lf 7248412720) (lf 126458065109076))) (node (node (lf 2751537157) (lf 3288719401) (lf 136354476007638) (lf 3227941)) (node (lf 117108525670547) (lf 1548349) (lf 123710025162959) (lf 3260783)) (node (lf 14966841495) (lf 1026937276964839618) (lf 136355080093864) (lf 100066832859176)) (node (lf 22542538801160) (lf 5302181903) (lf 1892535) (lf 15033262176)))) (node (node (node (node (lf 1335431) (lf 17046683755) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 6510223377) (lf 140754468831452)) (node (lf 11745239183) (lf 1482805) (lf 68725987057749) (lf 3326269)) (node (lf 12282159239) (lf 139100905971885) (lf 123709890961569) (lf 138548129792016)) (node (lf 55528357437477) (lf 5436399625) (lf 139104127590573) (lf 15772057652))) (node (node (lf 11074117765) (lf 12685025453) (lf 50583239802948) (lf 141304358969569)) (node (lf 7674638256168252833928) (lf 34638307680295) (lf 139103053766869) (lf 3244363)) (node (lf 12550627475) (lf 17114325179) (lf 59930162274341) (lf 138548935098396)) (node (lf 99517413499013) (lf 1794255) (lf 140203773452463) (lf 14362894422))) (node (node (lf 10134610055) (lf 7449600047) (lf 51682885648454) (lf 3244301)) (node (lf 46732801122323) (lf 136351858458792) (lf 69825498701915) (lf 3342687)) (node (lf 121508719730829) (lf 6778626117) (lf 61029808136231) (lf 15302156388)) (node (lf 88859811120685952352403462) (lf 15906480325) (lf 811091) (lf 138552693194836))) (node (node (lf 335881) (lf 3288703017) (lf 6241869907) (lf 3227943)) (node (lf 117110136348821) (lf 68723570860085) (lf 17114603743) (lf 3252619)) (node (lf 999903581619568790) (lf 1630279) (lf 909419) (lf 123156577386536)) (node (lf 128104984289447) (lf 14027448519) (lf 141303956185273) (lf 139653010145376)))) (node (node (node (node (lf 873787397950718084) (lf 139654889193596) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 123709085556881) (lf 1153060608667254972)) (node (lf 13892968591) (lf 32988906012708) (lf 68725987057693) (lf 3350935)) (node (lf 1543675913) (lf 1135011022429913260) (lf 9445746397716005191888) (lf 92369446043676)) (node (lf 55528894341157) (lf 5369282568) (lf 1135037413930401964) (lf 13087719478))) (node (node (lf 13221798021) (lf 15906218149) (lf 121510599237829) (lf 141304157634784)) (node (lf 1812127763) (lf 34088551858198) (lf 139103322218709) (lf 3227987)) (node (lf 270231922305826828) (lf 1144019321196298414) (lf 55531914428452) (lf 12080021539)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 1076488969238724782) (lf 1597547))) (node (node (lf 13356032135) (lf 11879702671) (lf 14564384967) (lf 3211543)) (node (lf 3556941829) (lf 8254890043) (lf 69825364451415) (lf 3342691)) (node (lf 8117414157133615939724) (lf 6778560517) (lf 60480052314150) (lf 1335403)) (node (lf 100616656707719) (lf 15906480269) (lf 2089209) (lf 126458199326806))) (node (node (lf 1155085) (lf 401449) (lf 4501428942933745877018) (lf 3162411)) (node (lf 954862087049461892) (lf 8389107765) (lf 17114587351) (lf 92368640737296)) (node (lf 15100813469) (lf 5839052807) (lf 1958123) (lf 15771959336)) (node (lf 128105521225897) (lf 14966972615) (lf 8389615707) (lf 136354743648356))))) (node (node (node (node (node (lf 155655) (lf 136354877866086) (lf 155655) (lf 155655)) (lf 8560118009301034107016) (lf 6510223439) (lf 2072701)) (node (lf 112710479126669) (lf 97318457409704) (lf 53332555817045) (lf 3326251)) (node (lf 5838659591) (lf 68723570810909) (lf 53332622934096) (lf 117657408552976)) (node (lf 319523) (lf 118211393151111) (lf 8389501005) (lf 13087703092))) (node (node (lf 4630585349) (lf 4094042157) (lf 5704933395) (lf 69827176546398)) (node (lf 114908697043081) (lf 103915996881045) (lf 105181121531399715726983244) (lf 3211591)) (node (lf 1269787) (lf 4228309039) (lf 9445746396616225063072) (lf 117658213859356)) (node (lf 88255274414894044026257412) (lf 876635) (lf 8523735119) (lf 126456051843126))) (node (node (lf 4764803079) (lf 3288719399) (lf 120960776315028) (lf 3252619)) (node (lf 10403111059) (lf 101717107974313) (lf 139103053717709) (lf 3293533)) (node (lf 103914386186389) (lf 4161241136) (lf 129757943210148) (lf 1597603)) (node (lf 30239321546759) (lf 7315628109) (lf 7382859824) (lf 117661971955796))) (node (node (lf 2751537159) (lf 16040452239) (lf 136904298930391) (lf 3277083)) (node (lf 46732801122309) (lf 12685107355) (lf 123710025195735) (lf 3162479)) (node (lf 12819062927) (lf 125908377247941) (lf 136904835899561) (lf 17046683683)) (node (lf 26940786663461) (lf 7449747535) (lf 2089175) (lf 139652339056726)))) (node (node (node (node (lf 1335429) (lf 16644923512) (lf 1335429) (lf 1335429)) (lf 876603) (lf 663629) (lf 68727664771132)) (node (lf 1171471) (lf 3959873587) (lf 51133398294557) (lf 3309875)) (node (lf 10256777044238822162438) (lf 139100906021045) (lf 123710025179345) (lf 9664552976)) (node (lf 1368227) (lf 1035941177349128326) (lf 68726792429613) (lf 125356405981236))) (node (node (lf 9463472261) (lf 7315234853) (lf 12470404365078758055954) (lf 1153061708313116862)) (node (lf 7674638247921714299016) (lf 103366241058964) (lf 123709890978005) (lf 3342663)) (node (lf 12550643867) (lf 69823216672815) (lf 59930162520133) (lf 10469859356)) (node (lf 99517145063557) (lf 1794253) (lf 69826438291503) (lf 138550679928886))) (node (node (lf 10134560903) (lf 3154436111) (lf 1761367) (lf 3326211)) (node (lf 3556941843) (lf 101717040857256) (lf 9298167940976811344076) (lf 3277151)) (node (lf 103914386137229) (lf 1630403) (lf 1892455) (lf 14362632278)) (node (lf 56628540137479) (lf 15906513101) (lf 1007715) (lf 14227955796))) (node (node (lf 2751602697) (lf 3288719401) (lf 136354476007636) (lf 3309861)) (node (lf 117110136283283) (lf 4094124085) (lf 15101321431) (lf 3285391)) (node (lf 14966841487) (lf 954875284410613892) (lf 136355080077480) (lf 13087604776)) (node (lf 26391030841352) (lf 7449862223) (lf 1761463) (lf 15772418144)))) (node (node (node (node (lf 1597575) (lf 17047576702) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 663569) (lf 140754468831420)) (node (lf 13892722831) (lf 33538661834789) (lf 53332555767837) (lf 3211583)) (node (lf 14429642887) (lf 139100905971869) (lf 141302345474257) (lf 139647641436176)) (node (lf 29139809902597) (lf 5436383241) (lf 130307497500845) (lf 136351522422836))) (node (node (lf 13221601413) (lf 11879686285) (lf 50583239802900) (lf 141304224751841)) (node (lf 1204243) (lf 34638307680279) (lf 121510733455517) (lf 3260747)) (node (lf 1286173) (lf 12819292335) (lf 59380406698052) (lf 139648446742556)) (node (lf 125906229502117) (lf 1794243) (lf 140203773255855) (lf 15033983072))) (node (node (lf 13355835527) (lf 4058562945784431820814) (lf 51682885648406) (lf 3326221)) (node (lf 1946329093) (lf 1531963) (lf 53332690001999) (lf 3162467)) (node (lf 6936696433977169445004) (lf 5167947781) (lf 60480052543558) (lf 15435874339)) (node (lf 100617059377319) (lf 13758931085) (lf 811059) (lf 139652204838996))) (node (node (lf 92918464454791) (lf 3288703017) (lf 8255152219) (lf 3260711)) (node (lf 117110136283269) (lf 68723570860061) (lf 14967070935) (lf 3187075)) (node (lf 999903581619568782) (lf 5839118407) (lf 876643) (lf 125355600674856)) (node (lf 101716705222821) (lf 14966989007) (lf 136904835801273) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 1532067) (lf 123159329751244) (lf 2089087)) (node (lf 360314359609671688) (lf 32988906012692) (lf 68725718556749) (lf 3178821)) (node (lf 180244) (lf 1135011022429847708) (lf 8302034753247350751392) (lf 98966515908636)) (node (lf 55528357404677) (lf 5369266184) (lf 1957999) (lf 116560447045686))) (node (node (lf 7231862348606289805445) (lf 15906349229) (lf 121510599237781) (lf 3162371)) (node (lf 3422740499) (lf 30239925518358) (lf 123709890928797) (lf 3277139)) (node (lf 414347110381682700) (lf 4228358193) (lf 59380406452260) (lf 12080930868)) (node (lf 8412526037914533249156) (lf 6241787981) (lf 7449976913) (lf 1925315))) (node (node (lf 7305658333200028598407) (lf 16040468655) (lf 14564384919) (lf 3227927)) (node (lf 5704425477) (lf 4228341811) (lf 69825364418639) (lf 3178861)) (node (lf 8117414157133615890572) (lf 55531042086981) (lf 1071984270166769830) (lf 1925283)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 2040039) (lf 14362173526))) (node (node (lf 9887797121270329483268) (lf 3288670225) (lf 14967087323) (lf 3195179)) (node (lf 1237015) (lf 4094009373) (lf 17114587343) (lf 98965710602256)) (node (lf 15100813457) (lf 6912794631) (lf 1941613) (lf 136350717116456)) (node (lf 128105521160329) (lf 13893165199) (lf 8389615675) (lf 138553766936676))))) (node (node (node (node (node (lf 1161947396767268868) (lf 138553901154406) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 385069) (lf 663631) (lf 68726792364093)) (node (lf 112710479093893) (lf 3691421747) (lf 68725987057755) (lf 3195187)) (node (lf 5838921751) (lf 68723570745373) (lf 6510329948) (lf 123154966773776)) (node (lf 417827) (lf 127007486173319) (lf 8389500973) (lf 116560312827956))) (node (node (lf 2483200005) (lf 7315267629) (lf 6107619411) (lf 69827176546366)) (node (lf 114910844559501) (lf 103366442524836) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 1270046982634954770) (lf 8523341879) (lf 6913040483) (lf 123155772080156)) (node (lf 99517413531813) (lf 1486246157188972620) (lf 8523735087) (lf 12214689846))) (node (node (lf 2617434119) (lf 4228259887) (lf 118761551593620) (lf 3260675)) (node (lf 84672462880915) (lf 136901614297269) (lf 121510330736797) (lf 3342685)) (node (lf 121506572230797) (lf 507952) (lf 127558718357668) (lf 14227767331)) (node (lf 56628540153895) (lf 3984911095072614285324) (lf 60480387940400) (lf 123159530176596))) (node (node (lf 2751537157) (lf 8781505959783715618958) (lf 136904298930389) (lf 3293467)) (node (lf 83418980840616371454885892) (lf 12819325083) (lf 140202833862875) (lf 3211631)) (node (lf 14966841499) (lf 117111747289221) (lf 136355080093924) (lf 17046986878)) (node (lf 26940786663433) (lf 6375989319) (lf 2089143) (lf 125359358771296)))) (node (node (node (node (lf 1597573) (lf 16912449643) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 6510223437) (lf 68726725247036)) (node (lf 9731956871) (lf 3691405331) (lf 68725718605853) (lf 3244349)) (node (lf 12282159251) (lf 139100906021021) (lf 141302345490649) (lf 15771762704)) (node (lf 1351717) (lf 5436399685) (lf 110016824868412175078228012) (lf 126455917625396))) (node (node (lf 10000343173) (lf 7315365933) (lf 1744981) (lf 141304359002361)) (node (lf 7674638256168252850316) (lf 846777897163456660) (lf 139103322218715) (lf 3162443)) (node (lf 14698127515) (lf 11732696719070832541742) (lf 59930162520101) (lf 15771861020)) (node (lf 125906229469349) (lf 1925325) (lf 69826438094895) (lf 139650191573046))) (node (node (lf 11208302727) (lf 7449468967) (lf 52232641470535) (lf 3350935)) (node (lf 5704425491) (lf 136351858475188) (lf 1826911) (lf 3293535)) (node (lf 121506572181645) (lf 1613893) (lf 61029808365607) (lf 15033720928)) (node (lf 88858040197222780681601030) (lf 14027432077) (lf 1007699) (lf 15772319828))) (node (node (lf 139273) (lf 3288719377) (lf 1794139) (lf 3326245)) (node (lf 99516339626117) (lf 4094124061) (lf 140202833862863) (lf 3309935)) (node (lf 855771900466610318) (lf 1026932878448541828) (lf 1925227) (lf 116559507521576)) (node (lf 26391030824968) (lf 7449731087) (lf 2039929) (lf 136354475212896)))) (node (node (node (node (lf 1335443) (lf 138555109113976) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 6510223377) (lf 140754468700348)) (node (lf 11745222791) (lf 29140480991253) (lf 68725987057741) (lf 3277119)) (node (lf 14429905047) (lf 139100905906333) (lf 123709890896033) (lf 10469269532)) (node (lf 55528894308389) (lf 5369282628) (lf 139104127393965) (lf 138550545711156))) (node (node (lf 11074183301) (lf 12684992677) (lf 46734747664404) (lf 141304291885304)) (node (lf 1543675923) (lf 34638307581975) (lf 139103053766813) (lf 3293515)) (node (lf 33537050976269) (lf 17114325175) (lf 59380406698020) (lf 11274616867)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 1144045712696983758) (lf 15302418532))) (node (node (lf 11208417415) (lf 11879702695) (lf 47834259308566) (lf 3227925)) (node (lf 3557007381) (lf 4228358203) (lf 69825498701911) (lf 3228003)) (node (lf 8117288054694580748428) (lf 6778691653) (lf 60480052543526) (lf 15436374118)) (node (lf 96218610196615) (lf 15906611405) (lf 679987) (lf 123159664394326))) (node (node (lf 92918464454789) (lf 3288702993) (lf 6376087635) (lf 3309863)) (node (lf 810733704834072708) (lf 4094074925) (lf 17114587355) (lf 3219847)) (node (lf 999903581619536014) (lf 6912860231) (lf 1007723) (lf 126455112319016)) (node (lf 101716168319113) (lf 16040730831) (lf 1153058409375531192) (lf 15301697636)))) (node (node (node (lf 872488965) (lf 1925307) (lf 114912791199888) (lf 69827243663455)) (node (lf 360314359609655304) (lf 29140413874196) (lf 51132995575837) (lf 3227973)) (node (lf 1476558856) (lf 1564735) (lf 9445746397716005191840) (lf 100066027552796)) (node (lf 55528894275589) (lf 647245) (lf 8523735143) (lf 117659958689846))) (node (node (lf 1105927) (lf 15906218125) (lf 119311307415701) (lf 3187075)) (node (lf 5570224147) (lf 34088551759894) (lf 139103322218701) (lf 3178845)) (node (lf 414364153013288980) (lf 4161241136) (lf 130307766132933) (lf 12214255651)) (node (lf 1368103) (lf 7315529805) (lf 7449976881) (lf 16644595832))) (node (node (lf 1122313) (lf 12819226791) (lf 999917878962077846) (lf 3277079)) (node (lf 5704687637) (lf 4228341787) (lf 12913153249393756520526) (lf 3244397)) (node (lf 10403111055) (lf 46734412128261) (lf 136904835916005) (lf 16644333688)) (node (lf 127004935774343) (lf 1695823) (lf 2040023) (lf 15772336214))) (node (node (lf 86321394720901) (lf 401425) (lf 14967070875) (lf 3244331)) (node (lf 3691175955) (lf 8389107757) (lf 9371954918371161194702) (lf 100065222246416)) (node (lf 123705863938193) (lf 56630687948871) (lf 8389501029) (lf 138549740404776)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 8523833435) (lf 139653278580836))))) (node (node (node (node (node (lf 1106053) (lf 139653412798566) (lf 1106053) (lf 1106053)) (lf 483373) (lf 6510223439) (lf 68727664902236)) (node (lf 918828891648401540) (lf 3959857203) (lf 53332555816989) (lf 3227955)) (node (lf 47832446984211) (lf 95509714816837451367415836) (lf 6510329936) (lf 125353990062096)) (node (lf 811043) (lf 127008023044231) (lf 7315497005) (lf 117659824472116))) (node (node (lf 4630683653) (lf 4094009381) (lf 5839151123) (lf 69827176415294)) (node (lf 6493974569610265067656) (lf 103366442524820) (lf 105181121531399715726917660) (lf 3260743)) (node (lf 1270064576834265106) (lf 8523341871) (lf 13060772241828668530722) (lf 125354795368476)) (node (lf 95119098552453) (lf 1695949) (lf 7449731119) (lf 15772074038))) (node (node (lf 4764917767) (lf 7449485359) (lf 120960574849172) (lf 3293443)) (node (lf 1220629) (lf 136901614297257) (lf 139103053717661) (lf 3211615)) (node (lf 121508719730843) (lf 491568) (lf 129757741613220) (lf 14228414548)) (node (lf 56627600613383) (lf 14027432133) (lf 7382630448) (lf 125358553464916))) (node (node (lf 73733) (lf 1450033) (lf 136354006221012) (lf 3178789)) (node (lf 99516339626131) (lf 104466222637210) (lf 15101321435) (lf 3244399)) (node (lf 12819030159) (lf 125908377182341) (lf 128108541542568) (lf 98967321215016)) (node (lf 26391030841380) (lf 7449731143) (lf 1892567) (lf 126458870415456)))) (node (node (node (node (lf 1204359) (lf 16913358972) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 794705) (lf 141304224653533)) (node (lf 113809185431687) (lf 92484965266054652776169490) (lf 53332555767885) (lf 3277117)) (node (lf 14429642899) (lf 103915996946589) (lf 123709890961617) (lf 136349106503696)) (node (lf 29140078370853) (lf 4765294601) (lf 139104127590605) (lf 12080472116))) (node (node (lf 10000375941) (lf 11879686309) (lf 51132995510293) (lf 141304359002337)) (node (lf 7674638256168252850312) (lf 1499191) (lf 123709890977949) (lf 3195211)) (node (lf 120407060603027) (lf 12819325111) (lf 55531981545509) (lf 136349911810076)) (node (lf 125905424130181) (lf 1695939) (lf 110621361574202983892762670) (lf 14228676692))) (node (node (lf 13355786375) (lf 4228243471) (lf 52232641372183) (lf 3178765)) (node (lf 46731190509587) (lf 136351858475176) (lf 53332690034775) (lf 3318163)) (node (lf 121508719730837) (lf 5704884293) (lf 56631493189671) (lf 15301640227)) (node (lf 88859811084653856798556166) (lf 14832738501) (lf 1007667) (lf 136353669906516))) (node (node (lf 2751602697) (lf 401455) (lf 6376104027) (lf 3211559)) (node (lf 117108525670533) (lf 8389107771) (lf 15101321423) (lf 3342703)) (node (lf 999887088542466190) (lf 1026937276495052932) (lf 893035) (lf 117659019165736)) (node (lf 97318121824421) (lf 4058707078566841466894) (lf 16711884985) (lf 138553498501216)))) (node (node (node (node (lf 1597587) (lf 139654620758136) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 123709085573265) (lf 139104060407996)) (node (lf 13892706439) (lf 33538661720085) (lf 53332555702301) (lf 3326271)) (node (lf 963870385950048390) (lf 851282596235411612) (lf 141302345441489) (lf 10940022812)) (node (lf 55528088969221) (lf 4698177544) (lf 1067481769849749676) (lf 139650057355316))) (node (node (lf 13221666949) (lf 11611185293) (lf 50583239688212) (lf 141304291852512)) (node (lf 3422724115) (lf 34088551858214) (lf 123709890928845) (lf 3342667)) (node (lf 51131384569877) (lf 17114325167) (lf 486444291670442020) (lf 11275624488)) (node (lf 6641602578041397330052) (lf 1679437) (lf 1144045712696983726) (lf 15436636262))) (node (node (lf 13355901063) (lf 12819243183) (lf 51682885550102) (lf 3277077)) (node (lf 5704491029) (lf 4094124083) (lf 69825498701903) (lf 3309923)) (node (lf 8117414157133615939732) (lf 5704818693) (lf 56631426072614) (lf 1925155)) (node (lf 127005338443943) (lf 14832738445) (lf 67076786634802) (lf 125358687682646))) (node (node (lf 92368171745412) (lf 401453) (lf 8255168603) (lf 3326247)) (node (lf 954848892909928580) (lf 4094074909) (lf 14967038159) (lf 10939924496)) (node (lf 10805813393) (lf 6912925767) (lf 1941739) (lf 11275165736)) (node (lf 128105521160357) (lf 14027448463) (lf 8523849851) (lf 15772450916)))) (node (node (node (lf 1409359877) (lf 1053944579064430754) (lf 5839167571) (lf 69827243532351)) (node (lf 97316511015053) (lf 32988905898004) (lf 68725718556701) (lf 3293509)) (node (lf 180232) (lf 4228341815) (lf 9445746397716005126304) (lf 13087506460)) (node (lf 88253503491431971867082756) (lf 745549) (lf 7449927759) (lf 123157516910646))) (node (node (lf 1543577607) (lf 8707709976289488437388) (lf 121510330671253) (lf 3195139)) (node (lf 10134659219) (lf 12282290327) (lf 123709890863261) (lf 3244381)) (node (lf 414364153013288972) (lf 4161241136) (lf 130307497435301) (lf 12215148598)) (node (lf 30239724216359) (lf 6241755205) (lf 7315529777) (lf 16913031292))) (node (node (lf 2751537159) (lf 11745419407) (lf 123709622509781) (lf 3293463)) (node (lf 46731190509573) (lf 3959840795) (lf 12913288357932669026382) (lf 3309933)) (node (lf 12819062935) (lf 55531042021381) (lf 128108608659625) (lf 16912449571)) (node (lf 8486322024707362447522) (lf 5436465223) (lf 2039991) (lf 136353804124246))) (node (node (lf 95117487743109) (lf 97318524493969) (lf 122060556427418) (lf 3260715)) (node (lf 5838659603) (lf 8389107741) (lf 1843297) (lf 13087408144)) (node (lf 1335331) (lf 56630687883271) (lf 7315693645) (lf 139649252048936)) (node (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 8523833403) (lf 15435915366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cba40dc37708a1 0x17dc313481d898e 0x208620f8452903f 0x208e30385cd0861) (w 0x20962be83550a75 0xffa413c5cd0c4d 0x96c277817500ae 0x37414d425b84ae)) (q (w 0x46a415c2851053 0x194002482d81ba 0x6fc15b482f80be 0x19f40d0820d0656) (w 0x190431e86430cce 0x46a418c0050c76 0x16743124833820a 0x20de2e782b8906b))) (q (q (w 0x175422948398c4e 0x20f614282b89077 0x54a41fc41f0865 0xa6a420c12901ce) (w 0x211617b884381aa 0x154a339c6eb0ce5 0x1bd435748478a4a 0x212e2f187969093)) (q (w 0x14e219ac3350581 0x1734311484d8ba2 0x87a428c451109f 0x6240d281ad0fee) (w 0x2156192862690a7 0x185242bc1dd00b5 0x92c15b48598c5e 0xa1414e424b849e)))) (q (q (q (w 0x12042bd8616849f 0x17642ee87e290b7 0x1926324865e90bb 0xe9434086cf0d69) (w 0x3ac153465f841a 0xfa41f6885090bf 0xfb6174861487d3 0x1a0e106864d0d05)) (q (w 0x1852428c5d30a71 0x1bc432d48618626 0x218e26384428cb7 0x1ef63ae87bd0031) (w 0xa9a432c1290031 0x74c16048678626 0x21ae2bd861890d3 0x189a436c41f0869))) (q (q (w 0x175421a486f8bfa 0x1a06340820c90e3 0x2182439c4b910b1 0x3c415348758982) (w 0x4be097847e90ef 0xa7a43cc82708a5 0x9e41a3487b832a 0x21fe133834690fb)) (q (w 0x13f2440c325056d 0x5b41fc847d88fa 0xd341ca43f982ea 0x220e378864089fb) (w 0x1662442c0050cfa 0x221e2a085450472 0x111a444c311043d 0xc2c444488b8902))))) (q (q (q (q (w 0x1444186b09113 0xa1414c4883874a 0x223e2e58534911b 0xd12448c4d508a1) (w 0x12d423f4893864a 0x174c15b4895825a 0x226614282b6912f 0x226e1868315043d)) (q (w 0x22762ca803707b5 0x5d40b782e50671 0x192e326864a85cb 0x193621885d10a65) (w 0x79a44fc0e7054d 0x3b443348a1832a 0x22962fb86069147 0x141a453c3251131))) (q (q (w 0xbe414d48a9881e 0x22b62be87a09157 0xaf2457c40f0a11 0x9e41a248b1820a) (w 0x22d617c83469167 0xe6245bc27903d5 0x41422b48b9881e 0x22f62c286089177)) (q (w 0x16f430448bf85f2 0x230e13c88b49183 0x141a462c0710731 0xd5421b48c7882a) (w 0x232e1aa84309193 0x181a466c0d70e35 0x12467c5430af6 0x182a468c6430c82)))) (q (q (q (w 0x15f430348d385f2 0x235e038812091ab 0x5c246cc57d0a65 0xba430548db8256) (w 0x237e038839691bb 0x1e82470c3550f15 0xf0430348e386aa 0x239e133834491cb)) (q (w 0x87a474c0dd0f01 0x1c445c48eb83ae 0x23be06e824e91db 0xa92442c8850419) (w 0xb1415448f18366 0x23ce1a68544858b 0x37447ac5cf0535 0x1d9c469c8d305f2))) (q (q (w 0x23e624888d291ef 0x14ca33ec67d0419 0x1ac41d248fb8b96 0xc3c184821e8d63) (w 0x23f62e6860a8613 0x4b423f48ff8862 0x10da27ac4f51203 0x9e445049038926)) (q (w 0x241611a82a69143 0x2332483c0dd0539 0x4ac17348cd81ba 0x190c320882e9213) (w 0x190e2c885428c83 0x2204417c5cf0c4d 0x243624784309217 0x18ee31e863b0009)))))) (q (q (q (q (q (w 0x141231ec4930865 0x2374153490f8926 0x6040c2890691bb 0x244e080811e9223) (w 0x1c7248ac0c70235 0x8ec18b49178926 0x19c090491985c6 0x247614282ba9237)) (q (w 0x247e06384810885 0x248622a85d50575 0x47a491c3670a89 0x17dc305492580e2) (w 0x24a617c8608924f 0x7a2495c0d90241 0x4a40ab492d832a 0x55c03e8864925f))) (q (q (w 0x10f621e843902b6 0x1c4a432c481115d 0x31c223493182ee 0x1dbc26a877e9267) (w 0x3a409480c4926b 0x24e60968156926f 0x5ba49dc0e10535 0x2124363493d8182)) (q (w 0x24fe2708849874a 0x1bf24a0c2e30631 0x1694311494384fa 0x251e2fb8854928b) (w 0xf442a1494989aa 0xfc428d494b8a8a 0x253e2bd85c2929b 0x4724a8c0d71065)))) (q (q (q (w 0xbfc1a3495380e2 0x255e24f883e92ab 0x1c40f5495981c2 0x25762e8855292b7) (w 0x35c38e495f88aa 0x258e06b895692c3 0xe624b2c4b90881 0x2640b949678826)) (q (w 0x25a604880ae8133 0x10ca4b5c59d0c45 0x2040ad496d893e 0x25c61a6854692df) (w 0x182a4b9c5250aa9 0xab24bac5f7093e 0x8dc0ad4977831a 0x16a42d5865e92f3))) (q (q (w 0x25f62e8855692f7 0x15524bfc59d12e5 0x166c2ac49818b3a 0x26162e585529307) (w 0x14724c3c5f70c45 0x18224c4c4e3095e 0x15f429d498b8afa 0x263e2408448931b)) (q (w 0x9924c8c4130735 0x25f422a49938122 0x265e1bb8456932b 0x1f224ccc34d0a71) (w 0xddc22a499b8b3a 0x267e1a6839a933b 0xe6a325c64b0009 0xddc2ac49a180de))))) (q (q (q (q (w 0x269604881749347 0x171a4d3c1b50551 0xaa24d4c4130b3a 0xc741604905920a) (w 0x170a4d6c1bd1357 0xba44bb49af8b3a 0xb0412f817492ef 0x104c2e4425f8666)) (q (w 0x26ce018815a9363 0xddc4dac5250aad 0x8be1178282936f 0x110a4dcc59d1345) (w 0xd3401d49bb8972 0x26fe29e8610937b 0x1c724e0c5f70c49 0x1ca24e1c7ab05fe))) (q (q (w 0x1fea4e2c80505fe 0x8dc0dc49c786aa 0x77a4e4c1890062 0x15e42da41df8316) (w 0x16e62bc85b88b6b 0xe222dbc5790b6d 0xd2c1c543898696 0xda61a483688717)) (q (w 0xdb21b5c34906d5 0xd241b7436d8692 0x165e2bb859686df 0x6e22ccc5770b31) (w 0x6240db41b98312 0x6ee0c481ba836f 0x7322c6c56f0b19 0x60c0e841cd8306)))) (q (q (q (w 0x73e0c181ce83a3 0x67a147c185051d 0x15c42d7419f8302 0x149e2b985268b5f) (w 0x68a0d0c1810341 0x136c1f441a38302 0x25ee2b8897a87d3 0x10f212dc25904b5)) (q (w 0x604418443d8692 0x191e32380049063 0x1231fc63f0009 0x19e410640058c8a) (w 0x19e633d820c8c8b 0xa3a106c67f0419 0x1a24147467b8d0e 0x1a16342828e8cff))) (q (q (w 0xe92147c68b051d 0x1abc1d246878d5a 0x1a2e35983a48d13 0xe92356c6b50749) (w 0x1ae421543a58d6e 0x10ae35d842a8d5f 0x149a359c6d50a4d 0x1b5c29346b58db2)) (q (w 0x149e36985268d6f 0x191235cc6f30dc5 0x1bcc34346458de6 0x149e37985268d0f) (w 0x19e231fc6f50c7d 0x1bd434246798dea 0x1a2637a86888d0b 0x19a232ac6f10ca9))))))) (q (q (q (q (q (q (w 0x1bc433846698de2 0x1a76378869c8ce3 0x19ea352c6f10d49 0x1bc4357467b8de2) (w 0x1ace37886b28d5f 0x1a9a35dc6eb0dd1 0x1bac00246a78dd6 0x836375820c800b)) (q (w 0x1992345c6eb0d15 0x1b3c34f46658d9e 0x1aa636786a88d3f 0x1b32361c6cf0d85) (w 0x1b3c32346cd8d9e 0x1ab636786ac8c8f 0x19b234bc6990d2d 0x1a6433b466d8d32))) (q (q (w 0x1a4634c86908cef 0x62329c6990ca5 0xebc00c46998f76 0xd261a48018875f) (w 0x62367c7410031 0xd2c00c46d38f72 0xea61d480188697 0x621d9c3b30031)) (q (w 0x1ed400c46d58ed6 0x1b663d780188daf 0x62371c7bf0031 0x1ec400c46e98f82) (w 0x1bc63cc80188dd7 0x62379c7b70031 0x1e0c00c46f58f66 0x1bfe37f80188e83)))) (q (q (q (w 0xed200cc71f0031 0x1d0c1da4017802e 0x3600683b48e3f 0x1c7a009c0130769) (w 0x1d6c34c43b58eb6 0x1b3e0bf86ce8d33 0x1ad2369c7590da5 0x61c35b46b5830e)) (q (w 0x149e0c385268d6f 0x1b52359c1870d65 0x1d4436b46d58e6e 0x1b663a386d88daf) (w 0x1ba2371c7610dc5 0x1d2c37546e98eca 0x1bc639f86f08dd7 0x1bd2379c7550de5))) (q (q (w 0x1cec3a046f58e9a 0x1bde37b86fe8e3f 0x10f200cc7170031 0x15ec2a3443d82ee) (w 0x22123a0c60d0dff 0x64c3a1c289050e 0x1ef23adc29f0536 0x202c0068013002e)) (q (w 0x1e0e11d86148ed7 0xa1414d47998b2e 0x1ec60d682a88f5f 0x26c23d9c2f7068d) (w 0x197a3dac27d0afa 0x14e42b782250782 0xddc3c647b78a6a 0x109c1bc88d08f73))))) (q (q (q (q (w 0x1e323ddc45308ae 0xd543fe47bf8b3a 0x202e13e83448f83 0x1c6a4e5c1ab0551) (w 0x18424e6c2f905fe 0x11041e887998f32 0x274625c89cf8c22 0x21524e9c34d088d)) (q (w 0xba41a349d58bfe 0x276601a82a493af 0x276e29a85cb0c0d 0x277621184211105) (w 0x14224efc40f0735 0x63429c49e1881a 0x31c2e882ad13c7 0x165a4f2c4370862))) (q (q (w 0x17c4ee42398472 0xa941ea823893cf 0xa6a11cc6130c2a 0x23d430549e990e2) (w 0x7040e3888491eb 0x27b62cd85c293d7 0x5624f7c0fd11a1 0x134443749f18992)) (q (w 0x27ce20683a490df 0x15fc1d249f5880e 0x56c4e482aa93ef 0x27e62bf85c09393) (w 0x25ca4fdc0d30241 0x197408549fd838a 0x216c2e4465d800a 0xad40f5485b8a12)))) (q (q (q (w 0xba443e49ff823e 0x15bc2b885c29403 0x60c0c081e69407 0x22562798894940b) (w 0x4a4503c10f0189 0x1f436b8a0981ce 0x283606b84329417 0x334507c0450cb9)) (q (w 0x48408f81eb01b6 0x1944f34a11940a 0x124c06b81210866 0x1ab436f858c93cf) (w 0x70c4ee84308dbf 0x7b40f581970a62 0x334080864a9427 0x2856090811f01b6))) (q (q (w 0x285e07e80cd0235 0x2854032805f0c95 0xa3415c4a15942e 0x175a50dc0fd1433) (w 0x120c2184a1d8a56 0x28862688504943f 0x175415c4a238906 0x289e0c682aa944b)) (q (w 0x1a3a514c07113fd 0x5d2347c307041a 0x123c4f04a2b811a 0x195e0028656945b) (w 0x222510c4871441 0x34c5074a2f87a6 0x48408f81eb0192 0x28c62638614941f)))))) (q (q (q (q (q (w 0xc8c4ff86410cf9 0x28ce2f388028c83 0x131c51ac0f10885 0x28e6207885a946f) (w 0x154a51dc0c90c8d 0x142251ec5250b3a 0x124c4f38a3f880e 0x14c42e44a41945a)) (q (w 0x1c4207839b03da 0x28e64eb8a389487 0xe6a522c5cf056d 0xaea523c07106aa) (w 0x4c3744a498386 0x1702525c813001a 0x44c5154a4d8af6 0x293e04080a69457))) (q (q (w 0x14d43fe4a51811a 0x15bc2b885c094a7 0x295e1f585c094ab 0x222a4f7c10113dd) (w 0x484284834d018e 0x222e038840f0736 0x142252cc2791471 0x18244064a5b8922)) (q (w 0x262a52ec56f0aea 0x1f443e38a5f8bee 0xb6434189f494c3 0x183430385090bf2) (w 0x15f424889da94c7 0x6c41ea823e94cb 0x87c00680ed02b6 0x4b409586d71416)))) (q (q (q (w 0x5c404680930122 0x28243fb875102ea 0x6fc145868087ab 0x14c429581e70bae) (w 0x19402f84310c8e 0x27d4509842108ee 0x28142828509080e 0x141a505c581145a)) (q (w 0x27d41d285c707d6 0x6c401d4a139406 0x87c063834d00fa 0x4ac21984310dc6) (w 0x5c44ee808d0122 0x174032805f02ea 0x2844504811502ee 0x133420a84070e22))) (q (q (w 0x1d8450285050a12 0x7420d8c7ab101e 0x6440f385350a4a 0xc1c02f82050b02) (w 0x284c33b86911422 0x28b414881b10906 0x28145018a410e62 0x18ac50589ec8363)) (q (w 0x206450984f90906 0x6c41928a17142a 0xd14516831d05aa 0x280c50287fb068e) (w 0xd141288a628363 0x29942be81910b86 0x26f227cc4911406 0x10c411786d7018e))))) (q (q (q (q (w 0x27c12c808d0866 0x17c1ea817513ba 0x4540bb805d00ca 0x7843d08a111412) (w 0x10543838505099a 0x281420389e70e4e 0xd1c1748509081a 0x190204fc345063a)) (q (w 0xbbc17e809f142e 0x124427c8347068a 0x27e5018a050362 0x1a0c53184851425) (w 0xbbc17e840d04a2 0xd1c1a285c90b86 0x27c3e887c70afa 0x9e45028a030c72))) (q (q (w 0xdb204fca5909fe 0x56c22383d30066 0x15d430341b181e2 0x9662fd860a845f) (w 0x191c33543d585e6 0x222c04f44f98346 0x190613c8a42813f 0x205a04fc09f0fae)) (q (w 0x44c3de46918bc6 0x91c312488b821e 0x90c52289bd848a 0xccc4c949e7848a) (w 0x27b62b985349327 0x282e12282430579 0x7a2117c56f045d 0x1832508c1830302)))) (q (q (q (w 0xd6c3264a138446 0xbbc12c4a158b12 0x28460388a10942f 0x16241dc88fb0c0d) (w 0x195e32b80e49483 0x25ca521c0470aad 0x482522c2470486 0x14d2531c06501b6)) (q (w 0xd6c4ee4a658a4a 0x154a533c433086e 0x290a534c3e507d6 0x174c15c4a43808a) (w 0x29b6292853294d7 0x14ea537c4030d61 0x12a2538c3bf0786 0x234436080cd0192))) (q (q (w 0x188a539c6b10d16 0x189a53ac5750ae2 0x24fa53bc3210bfe 0xf0c2994a7988de) (w 0x29f62928a4294f7 0x135c28383e30c45 0x27b62b789ec94ff 0x2a062c582230c11)) (q (w 0x1822541c3210681 0x100c1cc48fb91f6 0x2a1e05a8656950b 0xe6a544c0390691) (w 0x223c5404a8b8822 0x3ac36b4a818b16 0x2a3e06382aa951b 0x7a2548c05f1225)))))))) (q (q (q (q (q (q (q (w 0x2f42194a93804a 0x4c36b40bd819a 0x284a54ac00d002e 0xee42184a13844a) (w 0x65c03281ec952f 0x4840228a869533 0x281650281eb023e 0x111a54dc0f30dc5)) (q (w 0x6245444a9d81e2 0x281654c8a049513 0x193254fc4cd08b9 0x2a7a550c3b9077a) (w 0x135c3134a9f86e2 0x15bc2b985329547 0x2a9e2ff8624954b 0x208a554c1130dad))) (q (q (w 0x2212555c3b9077a 0xbbc5414aad85fa 0x9a413886809507 0x2ac618982aa955f) (w 0x4c3754ab381e2 0x2ad63ee8017001a 0xd1234ac6950659 0x44c22e4ab79452)) (q (w 0x2aee17683409573 0x1daa55ec4210861 0xe5a55fc4c9096a 0x149429c4ac186b2) (w 0x2b160e281e89587 0x110c22283cf06d9 0x2b1e00480eb079f 0x10c2564c34d072d)))) (q (q (q (w 0xc4c396484d909a 0x2b36006836c9597 0x2b3e26b84d10d59 0x2b4626b84d10d61) (w 0x287a270c46f09c1 0x5c5254a1f8842 0x177404f4a4b9026 0x2b562be85c895a7)) (q (w 0x14124ffc9ff0689 0x12642824ad78922 0x2b6e0c482a495b3 0x1eaa56ec6a30701) (w 0xba447f4adf8922 0x3cc00c48ff93ca 0x2b8608989e581e2 0x2792571c2fd068d))) (q (q (w 0xc9441c49e581d6 0x27664ec82a69073 0x2b960c681c503cd 0x27a573c08302b5) (w 0x244056409f8bb2 0x3c418482a695d3 0x291c5078a0495d7 0x103c13c8345064a)) (q (w 0xa44038809f0fc6 0x27e56987d70e92 0x2a2a502c1c50b5d 0xf942834a0f80da) (w 0xb0c3d04a8b872a 0x19b40cf4ad38ee6 0x2a2e2018a8a95db 0x47a577c061023d))))) (q (q (q (q (w 0x29141a24af18722 0xd442c4853295e7 0xe54030838095eb 0x2be6534850695ef) (w 0x7fa57bcaf70735 0x72415b4afb80ba 0x72c15d4afd8646 0x19f432389ef15ff)) (q (w 0xf7c2a94b018d02 0x2be657c8b0387c6 0xae057802b0159 0x1b5a13ac275068d) (w 0x8ac0cf4b05821e 0xd7c06d8436960f 0x2c2e19283409613 0x1702586c0fb0581))) (q (q (w 0x5340444b0f8b3a 0x2bc119802f07ae 0x15f42e1402f8152 0x23fe1aa88fe8467) (w 0xe5a588c57d11f5 0x15ec2a44b1386aa 0x2c4617c8b10962b 0x154a58bc57b0a65)) (q (w 0x18a258cc59f06ea 0x25f440d4b1b8b3a 0x2c7607386d492fb 0x192a58fc5a30c45) (w 0xe943dd80ff0206 0xfa41f74b218d62 0xfbe2d1837307d3 0x110a591c52511b1)))) (q (q (q (w 0x1b44c84b2588be 0x2ca60368966964f 0x269a478c30f11e1 0x3b458e4b2b81da) (w 0x12142678504963b 0x2cbe2c1860c965b 0x284c1a34b31892a 0x11d42194b3385fa)) (q (w 0x41422a4b3588de 0x2ce606e8434966f 0x110a59dc0d50235 0x25d259ec441006e) (w 0x35c481497585fe 0x23064608624967f 0x98e315826302e9 0x146a5a0c1ad0555))) (q (q (w 0x13a44a64b4382f6 0x2d16278862a929b 0x185a5a3c4fb0c55 0x18cc43a4b49898e) (w 0x2d3620b85209697 0xd025a7c4651375 0xc943124b5185f2 0x2d5625b844896a7)) (q (w 0x11725abc17b0a41 0x2d6e0898b598706 0xae25aec1790a39 0x2d861428b5f864a) (w 0x47a5b1c1050575 0x7dc1554b6580da 0x96c05741f7854e 0x2d9e04b817484b7)))))) (q (q (q (q (q (w 0x16625b4c4bb0885 0x138c23f4b6b847a 0x2dbe192833e96db 0x210a422c2851089) (w 0xf1c2204b718606 0x2dd6041815896e7 0x146a45ec2fd1179 0x2d825bbc4bf02f2)) (q (w 0x13c45ab4b79820a 0x9f420985c696af 0x2df611d859896f7 0x18325bfc2790b8d) (w 0xbe414c4b8185f2 0x2e1617483409707 0x147a5c3c1bd03d5 0x18bc3084b898802))) (q (q (w 0xd1a5c6c4b91717 0x19c40e84b8f84fa 0x2e4e16182a69723 0x20ca5cac2c30f61) (w 0x20ec15d4b9781ba 0x3400b86d89733 0x24225cdc7cd0026 0x23442b4b9d8662)) (q (w 0x2d44424857870e 0xadc57e82bb063e 0x2e7e20f8454910b 0x2e861e1846f0749) (w 0x2e8e194832b0cbd 0x154c2ab824d0399 0x181c1df8394974b 0x185a5d3c5830816)))) (q (q (q (w 0x38c3254ba99136 0x3ac0624bab81a2 0x65417c858c975b 0x24f605f893c975f) (w 0xae25b6c4ad16d9 0x87a41dc1051076 0x1854308823b05c2 0xd401681fc9763)) (q (w 0x1d0e3a1829a9767 0x42415d804908a9 0xc9426a8878976b 0x6040c28b8290f3) (w 0x2ee620f899c976f 0x155a5ddc1110d9d 0x2ef60c3818306ee 0x249a5dfc57d0a69))) (q (q (w 0x26043a94bc185fe 0x60c50887350abe 0x3cc4e54981830e 0x2f162f287629787) (w 0x15925e3c0d70235 0x17943b189810bd2 0xbfc1a045658bbe 0x6ac01682009303)) (q (w 0x3ec08d4bc99776 0x2fc15f8bc89797 0x80a15fc2c30aca 0xd1c090826700ba) (w 0xa9417480c70aca 0xccc16042038586 0x1b3a5e4c1d30acb 0xb0417381d90182))))) (q (q (q (q (w 0x6945e4821f065e 0xafc10180350546 0x80e161875702fe 0x1d14151c999088d) (w 0x1c544938481093e 0x5fc44483090ebe 0xba40c381810eae 0xb040868bba82ff)) (q (w 0x6ac0bf81d30666 0x1d3c16182a70552 0x5fe5e28203172a 0x1cd20c3c84f08a5) (w 0x1d8a0bfc17f1422 0x6140c188810bc6 0xaec08287488407 0x1cf40c281830406))) (q (q (w 0x17743a4417f82fe 0xafe0d986428407 0x60e0c2818316c5 0x1d22367c1e1059d) (w 0xba430b47358bc6 0x17241a384810af6 0x105613e84150a12 0xe523a7c07310ad)) (q (w 0x103c2e347578782 0x213e1e8836a8ec7 0x188a42bc27912b5 0x276a440c5f709aa) (w 0x2edc39c49998afa 0x244439c4a1182fe 0x8f42cb4b6382fe 0x61414e4bb787b2)))) (q (q (q (w 0x2eee0bf87390302 0x22ea5e2c4c10c29 0x2f3e26a8bcd86ee 0x25a23a9c5e90ea5) (w 0xfcc2914bd184fe 0x2f5626a850497a7 0x12a25ebc5fd0bad 0x2ef43a94bd98776)) (q (w 0x5d20c1c1830e7a 0xeec2e4473d8666 0x218c38a47538786 0x80a5dec2f7018e) (w 0xe41b542038306 0x131c488874497b7 0xa625eec17f0e72 0x1ce40c0818505d2))) (q (q (w 0x2f765ee861502fe 0x2f7438a80d51775 0x1cd238ac17f0e72 0x117c4dd47358306) (w 0x284438a875e9777 0x117c39a86368e2b 0x60c3a489110e8a 0x1c540bf87390406)) (q (w 0x80e508875e8307 0x61414c8bbd0539 0x5fc39c81830302 0x5fe1018b630e8a) (w 0x272a0c0c3d916d5 0xf245b941838586 0x80e089874e830b 0x285238ac56f1741))))))) (q (q (q (q (q (q (w 0x2fc57047358936 0x1d1631789d08e73 0x2eba36fc56f0dbd 0x8845404749844e) (w 0x1d7e13b8ae28e9f 0x2a821f7c4db07dd 0xeec52049118776 0x284624d8aaa93a3)) (q (w 0xe921f7c40507dd 0x28ea520c483091e 0x28c251dc17f01a6 0xf642cb4a818626) (w 0x2aae5db815a9543 0x232a570c19d0539 0x12d44304ae3883e 0x2dae082895296c7))) (q (q (w 0x2dce21380ff08a9 0x119c28e4ba186ee 0xb5416b82b6975f 0x91444b8554856f) (w 0xddc2a94897848e 0x4725dec525176f 0x1fdc54a4bdd820a 0x2f7e02081cc952b)) (q (w 0x220a5f0c0ff08a5 0x208422880ff06fa 0x1b1c26f488382fe 0x2f964088be38d12) (w 0x14ca5f3c4810a11 0x17445f4c3510afe 0x41c14682ba97d7 0x126c472843097db)))) (q (q (q (w 0x182c0138aac91cb 0x2ab60bf84330862 0xe625f7c24d0b5d 0x8840d14bf187c2) (w 0x37406684f897e7 0x7a408e822101b6 0x13e60bf807103d6 0x111a5fac4110a11)) (q (w 0x223c4c54bf786da 0x166c132488f8afa 0x2f4e5e9851c97f3 0x171a5fdc4c10c2d) (w 0x2c7a5fec243049a 0x117c4b24b1f8b9a 0x171c11286de92cb 0x11d42154bff8b82))) (q (q (w 0x300617e860a8857 0x117204cc3370131 0x117202cc05500b2 0x188a601c04b009e) (w 0x5ba602c5fd09b2 0x20dc3124c0782f6 0x302e1ae84349813 0x5fc26c84db0cbd)) (q (w 0x20a61438828981b 0x303e20c84170019 0x304628383bb0a09 0x1d6a4bdc17f12f5) (w 0x5fc4f5475b82fe 0x1ede0bf87b693d7 0x1231dc17f0c75 0x5fc31f400582fe))))) (q (q (q (q (w 0x27760bf89dc8c7f 0x2342325c17f0c95 0x5fc32348d182fe 0x1a060bf86808c8f) (w 0x19f2341c17f0d05 0x5fc322467d82fe 0x19e60bf86788c8b 0x1eea106c17f0419)) (q (w 0x5fc53347bb82fe 0x19760bf865c94cf 0x2aba32fc17f0cbd 0x5fc3474aaf82fe) (w 0x29ce0bf8a728d1f 0x2a1a32bc17f0cad 0x5fc4f74a8782fe 0x2c060bf8b0093df))) (q (q (w 0x2212590c17f1641 0x5fc5d1488582fe 0x1d0e0bf87429747 0x197a0bfc17f1755) (w 0x176c3d14bab8806 0x14ca60ac5df1827 0x73a60bc65f06a2 0x1b0260cc6470cea)) (q (w 0x191c3404c1b8d16 0x191c33a81cc983b 0x30861bd8556983f 0x308e0d086470cd5) (w 0x177c612c5d90f59 0x19f433881cc984f 0x30ae26d86289853 0x30b62ec85db100d)))) (q (q (q (w 0x5c00680130de9 0x192c1d24c2f8fd6 0xd1c18f8aae9863 0x174c2aa4c338682) (w 0x8ec0ad4c358576 0x62c475423d847a 0x1a1c35e84a491d7 0x179c1c5845c986f)) (q (w 0xa6c0128c229873 0xf842e04c3b8532 0x114261ec5a30c46 0xc5a61fc4db06e6) (w 0x1d0a620c20f042e 0xa7c08180210442 0x1a52621c11b0242 0xb0c152420d841a))) (q (q (w 0x134c26786b08d2b 0x24ee17b893a988b 0x2f0a623c34f1861 0x41415c4bc38586) (w 0x15dc3094c49850a 0x15045ed85429897 0x7b25edc577075a 0x25ec3124c4d832a)) (q (w 0x31462fb8834989f 0x25c2629c59d0465 0x15dc0f6839b031a 0x315e06e811c98ab) (w 0x2f6a62cc5791689 0x2f6e3fb854b0ad2 0x316e2bb85690a85 0x197a62ec4b90c21)))))) (q (q (q (q (q (w 0x16742ac4c5f8b0a 0x318e2e98bb698c3 0x1e42632c5d91025 0x79c0c68195054a) (w 0x319e2f287a7038a 0xe52634c1c503d5 0xdc42ad4c6b86ee 0x203c5a4872c98db)) (q (w 0x31c62bb861098df 0x2e7a639c10708a5 0x224c3d34c75820a 0x15c02982e498ef) (w 0xdc060834a98f3 0x31ee1f08c308697 0x150a63ec4bb0a3d 0x87410c87f710a6))) (q (q (w 0x17a463b4c7f8aee 0x31de2f082671026 0x414512ca25166d 0xc942f088129903) (w 0x321625c8b3c9907 0x2eda643c2671125 0x1674644c8350b96 0x16741bb895e9917)) (q (w 0x1fac2408bd4991b 0x1cb44078bfb0c2e 0xba42bb82f705f2 0x32460638bca991f) (w 0x1e4416182a70582 0xc7443f82e9191e 0x1e9c2f587dd11ce 0x7cc15548e7990e)))) (q (q (q (w 0x41408d80c7054e 0x267440041f385d2 0x99c0f98346991f 0x178c3ee85e50f4e) (w 0x31ba0f9c8e71026 0x15dc17482f705f2 0x9c06888d098df 0x12045da883f0862)) (q (w 0x203c3e68617083e 0xbe41758c6f0cfa 0x15b443f82e905ea 0x20041428afd0aee) (w 0x1e9c0f9879118ee 0x204c2f185e50fba 0xa5c21b41f391ce 0x239e191865e90ff))) (q (q (w 0x14d25dac025033d 0x204a637c227045a 0x32561928c938bc6 0x1e9a64bc8271035) (w 0x17743ee4c998bbe 0x327617e865e9937 0x26524bec37712f9 0xa0a4cac37f0212)) (q (w 0x7ce10c821303e6 0x181a109c6690cf9 0x1e9a64fc5f90912 0xc745a24ca18bca) (w 0x1c40f64ca38af2 0x206a653c18d194b 0xc745864ca9899a 0x32ae1bb8c80961b))))) (q (q (q (q (w 0x7be0f881ef0a85 0x26dc3fb85e503be 0x7cc0de85770432 0x7ba0efcc771002) (w 0x1f720f7c1f30aee 0x1fda0efc5e303be 0x7cc0de81ef12fe 0x77c4098c771002)) (q (w 0x77c4ad877883bf 0x77e0f981bd04ce 0x1f720f7c6830ddd 0x63414c41f18bc6) (w 0x1bbe2d0865e83e7 0x10ca63bc297068d 0xc946324cad81ba 0x31946248c9a98cb))) (q (q (w 0x177c16487910f4e 0x32bc4598778995f 0x31962ef87a718ca 0x2202657c5f70c11) (w 0x177440987dd0b3a 0x16744af4cb18bb2 0x200464688129967 0x118c3ee85db0bb2)) (q (w 0x1f72646cc650bea 0x1774282881309aa 0x15dc30884810bb2 0x32d4658880e996b) (w 0x3232658c5db1002 0x1fac23187dd020a 0x326463285f51962 0x323626a88a898cb)))) (q (q (q (w 0x32c626a83250c51 0x1fac3168c8d1025 0x319664d8c650c66 0x22ba65ac32518a1) (w 0x191c33a4cb78922 0xc9441a4cb9974a 0x177c40087a71977 0x176440985f70bb6)) (q (w 0x3142632cc65101e 0x7144dc4cbd863a 0x32fe2ce8bbc9373 0x20042ec88131936) (w 0x31942b187f70ac2 0x330e06e89e89983 0x197a660ccc10ef1 0x159a662c5810afe))) (q (q (w 0x33040f08c650bb6 0x31840e28c988acf 0x17644098cc106ee 0x31942b3855d1002) (w 0x65414c45679936 0x14e029838a98c3 0xe2e2928195177d 0x27ba5dfc3550869)) (q (w 0x32c5804c6580ce 0x326e0c685469933 0x93c14d82270cf9 0x15b4033811913de) (w 0x3f408d4cc1850a 0x23fe24888fe998f 0x2c1e29c8b070a65 0xa62664c0cb1861))))))))) (q (q (q (q (q (q (q (q (w 0x9c5434ccb850e 0x192c3508360999b 0x3741aa89e8999f 0x13ac22f851a99a3) (w 0x33563a78c1c99a7 0x2af266bc4bb19a5 0x336e1aa8cd98912 0xddc21284d908a1)) (q (w 0x337e144865c99bb 0x33860c8827103d9 0x29f422781051749 0x43449b4ce38a4a) (w 0x339e066811c99cb 0x26d60e3837f1369 0x10241cd83bf0a11 0xd4453d850899d3))) (q (q (w 0xc845534ceb8812 0xf7c58f845099db 0x15dc1898bfa963f 0xfc05e865c99df) (w 0x35c5e38121107e 0x120425c87cd14c6 0x15dc5fd86170e5a 0xd1c1a282e9064a)) (q (w 0x2f63bc82790fd6 0x13342008c7d17b5 0x2f1e2ce896b0b8e 0x26bc5edc5e91001) (w 0x2f1c5ed4cf18afa 0x1cb43d3817919e2 0xd1c1a282ff064a 0x2f440786350bee)))) (q (q (q (w 0x1de43f5861b04f2 0x1c462a40bd8ace 0x2f1e2be85bb0fee 0x48462ac0650c8d) (w 0x33ce038839a99e3 0x33d63968cef0f21 0x234267bc24903d5 0x31c267cc67d0386)) (q (w 0x186c28284810c6e 0x33ee407856709fe 0x33f62ce85e71001 0x13543ee840f0b8e) (w 0x1de405e827919f6 0x188c2de8bc699f7 0x2f1c3b14cff8bee 0x34062f587a6978f))) (q (q (w 0x16f432f89c10652 0x13543ee8bc704d6 0x160c67f84d109ae 0x32725e3c56d0b0a) (w 0x15b440f894505aa 0x182424a8485187a 0x25162fb8bc70c0e 0x140464ec2790b91)) (q (w 0x17dc5e38607128a 0x2f63bc80bd19f6 0x20824a2c279067d 0x1f743d38bc7820a) (w 0x316a67dc5e30bca 0x17843d3880115ca 0x2b963bc85670bca 0x316e2fc846f0c0d))))) (q (q (q (q (w 0x2b941678c670fed 0x178417485e51002 0x1de405e8813068e 0x12144fa40bd8ace) (w 0x192a572c5050a0e 0x1822633c0ff0206 0x197a67fc5fb05e2 0x9e405e4d03892a)) (q (w 0x25ac5ed40bd8ef2 0x16745ed47798bfa 0x33d2683c5c71a0b 0x197a684c2f505f6) (w 0x341c58f8d090816 0x1fac2b68779068e 0xc943d38321064e 0x2c7e3178ca28ef3))) (q (q (w 0x1de63f587791026 0x20ec3148d050f4d 0x317467d87cc9947 0x1de465188130c5e) (w 0x31c23bcc7eb0aee 0x1de44074c5d8972 0x31c664a8d008ef3 0xd12651c5a50cf9)) (q (w 0x1de63bc87dd18e2 0x172c0818c290aa9 0x2f6c2ce896b030e 0x7842b6832117b7) (w 0x1e9c680c2af017a 0x2c7e58f8813064a 0x7842b68a7717b5 0x2f6e05e883b0f4e)))) (q (q (q (w 0x18bc67d8c5d0f99 0x9bc58f8bdb1026 0x18a258fc80f04ee 0x178c4098c7119fa) (w 0x31c6111865e97b7 0x1de458f8bdb0fb9 0x22f468047798fd6 0x251c2fb83270f4e)) (q (w 0x2f6e2f28812963f 0x197a58fc779163e 0x15441be85c30b06 0x109464188bd1002) (w 0xc8c22b84530b9a 0x1e9c082831f1732 0x33ee3bc856d163e 0x124213801f11a1))) (q (q (w 0x114c08f811b0cfa 0x41418f8b9908ae 0x9dc1378b1f0f4e 0x204a58fc56d19f6) (w 0x2c7c40f883b1942 0x17dc4b5483b8ef2 0x32862f587dc963f 0x32543ee4cfb9076)) (q (w 0x33ec3d3883b19fb 0x14941aa88d899f7 0x1fdc42985469a03 0xbf413b833e9a0b) (w 0x1de440f8c929a0f 0x22a467d883b0fba 0x20ee11285c08ef3 0x35c67a4cfb8b8e)))))) (q (q (q (q (q (w 0x8c3254cf581ba 0x46c09080ff0206 0x15b426d84d9074a 0x3162685c3bf0ef2) (w 0x33d468588130c5e 0x303262cc80f0fd6 0xd1468482ed04de 0x1a2c36084a70682)) (q (w 0x203c3bc856d09b6 0xefc62c831d0fd6 0x136467a886d107e 0x203c3f585e51026) (w 0xf0c2e04c598ef2 0xd1c13b8c0d0776 0x15b431083270642 0x204c1a08d098ef2))) (q (q (w 0x15dc30b82e90bca 0x203c62c87cd0972 0xde44684d0b8fd6 0x343e0818aee9a1b) (w 0x310c06c80cb11a2 0x15dc30b82e90ada 0x2e545fb4d118972 0x49a689cbc30972)) (q (w 0x31c09e811b0172 0x1e44677872d1a26 0x1a0433e86651a22 0xc9c190834704ee) (w 0x136405e856d075a 0xba43bc85e51026 0x2e625c85770c2e 0xd0209ec3510729)))) (q (q (q (w 0x185c1748d0b0172 0x15dc62c87cd0972 0x21b205cc7eb101e 0x33d45cf8bdd071e) (w 0x1e9c08287eb101e 0x2c2c40943ad8172 0x317430b862f05d2 0x1e9c1d687cd0972)) (q (w 0x1fac40785770172 0xeb613786808173 0x2c2332c0b91941 0x1204289813b00f2) (w 0x33bc62586170e5a 0x330209dc1df0aee 0x48c09d879105d6 0x279c386817b02e2))) (q (q (w 0xd041a2880b05d2 0x87410c83250672 0x17407d8779099a 0x204c67a811b0242) (w 0x1f742f186650f4e 0x48e3f5880f0172 0xba42f58b0b0f4d 0x48c3e684b90c2e)) (q (w 0x2e43ee85e31026 0x2e63f5880f0aee 0x3284091c4d517b5 0x9bc32f413b8ef2) (w 0x36c02188d08a27 0x20cc59b811f019a 0x15b420f8c45020a 0x219430b46658ef2))))) (q (q (q (q (w 0x32541a082e90aee 0x19943ee870d8f4e 0x4ee516813b0f4e 0x19962e083eb127d) (w 0x4ee05c813b101d 0x41402180411241 0x15b453988ae8fd7 0x7c3bc84cf09a6)) (q (w 0x125c56586169897 0x15dc20685090902 0x47c3f58c4a9597 0x48c3d381050236) (w 0x203c05c8acb0ef2 0x1c362f5870c9597 0x2e44078acb0fba 0x1cb423488629597))) (q (q (w 0x41408d80c701aa 0x1de43ee81230f4e 0x1c343c8856709fe 0x2e409d87cd1596) (w 0x15b45f140b9901e 0x15f41a68d048277 0x8642378c5b157a 0x1de405e8577043a)) (q (w 0x67c29d42198172 0x181c1d2842f0cda 0x15b42fb84db117a 0x36c3bc80bd03c2) (w 0x8645ed80b90afa 0x31c5ca87f70e6a 0x87605c8791017a 0x20dc1288a130d01)))) (q (q (q (w 0x126c2e085c90bf6 0x1ac4508858311ca 0xf943f5864711a2 0x1e9c0828b37023e) (w 0x15b406680db043a 0x1e4410c841f0ef2 0x136c409421d8172 0x8c46886b10bca)) (q (w 0x126c3d380ff0206 0x20fc419811b0242 0x15b410c821d10da 0x1e4405c87dd0ef2) (w 0x1fdc0c6888e8433 0x2e4c5ca82a905d2 0x87605c80bd0586 0xa2c2bbc6790cdd))) (q (q (w 0x1694024870d839e 0x31444e082bd0572 0x17dc19288bd1902 0x2e405e81e10ada) (w 0xb0418e8340901f 0x1a6407d82ff03b2 0x3c4075811b0e5a 0xb0c10e8bc3018e)) (q (w 0x323a10ec0b9017a 0x15f43fb8c7f0abe 0x1de405e847518b6 0xfac4af46998172) (w 0x320c09d880107ca 0x286c17f86568277 0x2e8431f472d8682 0x20041ce84df0d8e))))))) (q (q (q (q (q (q (w 0x1a643968c830276 0x46c08f801f0fd6 0x8743d38105101e 0x1e443e680b90ef2) (w 0x170209dc7dd0432 0x8662c186070776 0x2f6c05c8d09124d 0x2e43ee82f90682)) (q (w 0x7cc0fe421d8276 0x6f402e82cd05f2 0xa1408282bb023e 0x4ec148821d0f4e) (w 0x2e405e81df0fba 0x314464940bd8ace 0x1e9c64a85e71002 0x2f605e80b90bd6))) (q (q (w 0x73a09dc57d0b81 0x86432f41df8aee 0x1de426a8cfc83e7 0x22bc5418d02843b) (w 0x2e42fb856d117a 0x2f43bc84d709a2 0x1e9c10e86250b4a 0x17dc26a87dd0bd6)) (q (w 0x87605c80bd0ef2 0xc74166c6390c55 0x13fc30184cd0af2 0x159c10e88130172) (w 0x7ca2b3c779017a 0x20042a881c9117a 0xae415e828b0bc2 0x4142b38c81106e)))) (q (q (q (w 0x134c26781230f4e 0x2e405e87790ada 0x204c0f8821d1026 0xc8434040b9843a) (w 0x48e56780bd864e 0x23920f8c9851069 0x26ac41a41f3883e 0x17fc41a421d837a)) (q (w 0x15b60de82bc8acf 0xa622bcc5fb1315 0x172c2aa46998442 0x1de6242865e8e5b) (w 0x27823c8c4851755 0x9442e347a7892a 0x1f7608488d08f9b 0x1fde19f81e31131))) (q (q (w 0x1552400c1cb1329 0x1722407c24904a2 0xe3c2184813845a 0x1ab40c8868091cb) (w 0x17c081811c8323 0x26ae02481ea932b 0x27861f583e10b8d 0x87c094832f05cd)) (q (w 0x23404886d50612 0x1152509c0b90e6e 0x89c3404acb87ca 0x7b4323824905aa) (w 0x40c1a2834703d6 0xdfc22a4bab8232 0x17225edcc670c96 0x2af2625ca110b06))))) (q (q (q (q (w 0xfc5cf4c5988de 0x31760e3837f03d6 0xa3c16d82d7067d 0x10c438a853298ff) (w 0xf9423b86b106b6 0x107c5d5882108aa 0x175c2ba80cd01b6 0x2f6c32388d118fe)) (q (w 0x317406680db083e 0x21d44024c5d8a4a 0x11e263fc7e70e52 0x19fc2eb42df85be) (w 0x29da33fc5750416 0x25ca641c3a509b2 0x1ac444181e307d6 0x285c21784890a72))) (q (q (w 0x9a4138841f0d02 0x36c46886470a4a 0x107c002867f019a 0x323e29280cd01b6) (w 0xbbc2eb82db0681 0x107c32386810bf6 0x175a649c0cd01b6 0xf9c4c34c9588e6)) (q (w 0x1a2c36084a69943 0x2cd436284a68d83 0xefc22a845118ce 0x330620f8433086a) (w 0x2efa677c17b0e25 0x9e462e4cf5883e 0x26aa62eccf50522 0x319c325845500be)))) (q (q (q (w 0x924183833c9357 0x33840f581d10412 0x15cc33f42098232 0x14b41778608860f) (w 0x324c33e81e90b96 0x14337830703a2 0x46408188d10c7e 0x9c406680db083e)) (q (w 0x17e4305427184d2 0x2eaa33fc4890a5b 0x141838cfd84f2 0x36c20f88210206) (w 0x9e41044d03819a 0x234431f868d0cde 0x11bc53942098206 0xde44888aa50d1b))) (q (q (w 0x107c52383551196 0x1154682c3e501b6 0x36c20f82091a13 0x317406b8d03019a) (w 0x2eaa104c29119ea 0x40c1388005060e 0x9c606680db083e 0xd5466d8aa50749)) (q (w 0x33406d841f1356 0x17c08f4d0b8e6a 0xf9413c8d0a9a23 0x107c104827108aa) (w 0xa4467a8c5d1a06 0xf7c24186b08413 0x141c2288c110a0a 0x24442844c5d883e)))))) (q (q (q (q (q (w 0x134c6228a411a07 0x2344002830718ba 0x342e20f810318ce 0x344e18984c11391) (w 0xdcc68accdb0749 0x345e3bb841f08a2 0x113c5f887771a29 0x344c3be87351a2e)) (q (w 0x14a408c8c6702f2 0x36c06b8719018e 0x344a5f8c20919ea 0x192c68a4d1382f2) (w 0x345e2c586089a2b 0x1df439a83791a29 0x208422a83e51a26 0x14a420f877117e2))) (q (q (w 0x1ddc06680db018e 0x82467a80d70e32 0xe941ad843097e3 0x134c267864b1482) (w 0x47c41084550086 0x8243bb8bf11a16 0x107c67a80db019a 0x2a9468a42098522)) (q (w 0x291c1aa8d051222 0x2a4406680db07ca 0x208420f8b3719ea 0x344c3be4bf1820a) (w 0x29041d287710e6a 0x14a432588cb08de 0x208420f8b3707ca 0x33406d80c7020a)))) (q (q (q (w 0x1ddc67a80d70e32 0x2cdc1bc820917e2 0xa3a104c41f0412 0xa3a16fc5cf05be) (w 0x17a440342db85b6 0x7b412181d09a0b 0xf943434d0b83d2 0x2cd42538cc10d7a)) (q (w 0x107c2198435077e 0x46c6338a409983 0x345620f843309a6 0x17c22a804903d1) (w 0x81c1474d198206 0x11cc68585d70346 0xdcc590866f0cd6 0x18fc32386b500e2))) (q (q (w 0x40c07f810518ce 0x1418383bf08a2 0x346e08180ff020a 0x206268ec37706ae) (w 0x17ec3044d1f8bca 0x10cc68e84349a43 0x208420f84510522 0x7ac10281d09a3b)) (q (w 0x348e6858bf30346 0x814113832d0679 0xcf65f981a3040e 0x19bc33583771a45) (w 0x36c08c863f0c8e 0x41410482911a3a 0x1144410810301fe 0xddc68d4d1d883e))))) (q (q (q (q (w 0xf841d24d1b88a2 0x319c0028307118a 0x349622780ff020a 0xb5c553854d0bad) (w 0xefc5318d248a9b 0x347459a89950866 0x254c20f84350522 0x464217839692a7)) (q (w 0x15341a04d27889e 0x2abc0f483210bfe 0x153626f8bab17e6 0x349e4a98d271a39) (w 0xcf4694c27903d9 0x19ac3498d2509b2 0x414081863f0c8e 0x1b1c2a6433d8522))) (q (q (w 0x19ac6918005060e 0x46431f866f0c8e 0x142414881050206 0xcf41ce839f0772) (w 0x82420f8d270862 0x46406680db1a3a 0x2fcc68c430792a6 0xcf633689ab0c96)) (q (w 0x33ca2a6c2d70bad 0x19ac69146938776 0xde431f86470cde 0xe924a9c07106ee) (w 0x254c22a4d1d869e 0x254e20f80db019a 0xc9460485711a39 0x107c22a83e509b2)))) (q (q (q (w 0xc1e18389249a47 0x34960f48bf303d5 0x4ac10f8a130e79 0x1cf615581570366) (w 0x1144509c38f0241 0x34ae20f8d27886a 0x136c696c5e50efd 0x1cf2697cc67074a)) (q (w 0x47239ec0b90e6e 0x482698c455071e 0x10d468a8d338046 0x8c6974d15883e) (w 0x34c408287690242 0xefc3bb8d2b166a 0xc1c20f8433086a 0x34c669884349a5f))) (q (q (w 0x17f46964d35883e 0x1ad41d282df0bae 0x10bc1bb834f06e6 0x191c3b487770522) (w 0x175a16fc41f08a2 0x11cc3bf862705b6 0xeec28d83a509e2 0xe6c23386b50802)) (q (w 0x10c4240837706e6 0x10b42f6845105be 0x1ddc148841f0896 0x1c643b881790c8e) (w 0x6cc39e808685b7 0xc4c155815b036a 0x137c452877d0982 0xe741cf83b70782)))))))) (q (q (q (q (q (q (q (w 0xb7e266877102f2 0x1cf61d284d91a59 0x10bc16f839907c2 0x1b4406387730eee) (w 0xb6c22783970e32 0x142216dc76901f6 0x311416fca41152e 0x234416d8c5d09a6)) (q (w 0x414081811918ce 0x36c1048777083e 0xc1c69780d7019a 0xde4325873c85b7) (w 0x1cf61f287770ed2 0xc243be82411559 0x175c14582a70626 0x192c35b83a508ee))) (q (q (w 0xb3c1bb83790c8e 0x107c2f6873d055e 0x2e41f287370eee 0x107c22a8821069e) (w 0x2a5e13e85c88e7b 0x31c104842f0e79 0x35c38c80cd01b6 0x1cf618382db1a5e)) (q (w 0x1ddc1d283790c95 0x34de237845507ca 0x254009841707fd 0x170436a821f0b36) (w 0x4b4094812b010e 0x6cc0bc815702b6 0x1df418982ab036a 0xedc24d83bb0786)))) (q (q (q (w 0x1cf421884811a6e 0x8243b987370ee2 0x1c6406680db018e 0x20842668d2f01ae) (w 0x107c16d845506e2 0xe92104c0b9060e 0x10c32582df85be 0x1ddc10484cf023e)) (q (w 0xf9469780cd01b6 0xb6c410841f08aa 0x17944034209860e 0x24a2183c5e905b7) (w 0x1e5a39ec56f0aea 0x34de3c08d2f8bca 0x36c69cc78f19f9 0x208407f8d2b01ba))) (q (q (w 0x33467e4d2b8412 0x107c68480dd0f1e 0x9c46478baa99fb 0x2fc406680dd0206) (w 0x191c14742718e6a 0x14c42eb8d191757 0x316c2188a170a56 0x14ae20f846f08ee)) (q (w 0x14ac1d282791355 0x1cd4138845507ca 0x33420f8bf119fa 0x10c2138c0dd0f1e) (w 0x9c44a9452b8d26 0x374349c0cd1a72 0x348c29583a492a7 0x2cdc1f2810509b2))))) (q (q (q (q (w 0x5e45d7452b883e 0x13345f8c42d1357 0x14ac3cb862f0f12 0x17b43ca84c112a6) (w 0x1e243c788cd0896 0x33406e8271067a 0x7cc1d2452b883e 0x254e26c84db0bee)) (q (w 0x37410486931a55 0x6fc27c469391ae 0x11dc50b8379155a 0x2cdc1f284df08de) (w 0x14ac4a98693020a 0x9c419e86d10f1e 0x33410480dd1a56 0x9c6531841f11ae))) (q (q (w 0x10d44108cf51a35 0x13e6531841f0866 0x3172295c35b1219 0x13e406d88d10f1e) (w 0x13e641080ff0206 0x1a4e06e8a130869 0x13e620f845109f2 0xe944688c671a21)) (q (w 0x36c26784d3188a 0x13e43c78d15019a 0xb7a295c41f0a56 0x36c066852b067a) (w 0x134c20f878f1a2a 0x9c410484f9099e 0x2e5c2f287a485bf 0xb7c06e8d151022)))) (q (q (q (w 0x82413884f909aa 0xbd40cc829e84e3 0x1144349876685bf 0xcf61388209083e) (w 0xe9463380231255 0x1da42f2877f09b6 0xefc3bb8d35020a 0x2cd420f8433086a)) (q (w 0x9c43b380dd067a 0x3745df42098412 0x345a27cc41f067b 0x78c4b9452b85fa) (w 0x1a4e33686b483c7 0x3482486c1a303cd 0xdcc6184c5d85de 0x16342e04c8f86ae))) (q (q (w 0x342613c8a0299fb 0x175a5c8cb910cf9 0x12746184d1785b2 0x2a4a68cc0df0916) (w 0x940f64a93803e 0x18bc43a4d1b803e 0x175a691c79f0e3a 0x1702695c5750ae6)) (q (w 0xa7a69cc3df07ce 0x20c269dc18f05ea 0x20c60ca8285031e 0x171269ec08d00b5) (w 0x171613581eb049a 0x1e8469fc5e50ff9 0xddc35686b69a83 0xbe44064d4386e6)))))) (q (q (q (q (q (w 0x9ac33e4d4594ba 0xf0c2c64d4784e6 0x126c24486b09a93 0x332e1788cca9a97) (w 0x323a68ecd1d0861 0x1e7a6a6c34f06f2 0x1d4c3604d4f8bca 0x35466a787f08ea7)) (q (w 0x1d4e4f0846f0ea5 0x354e538846f094d 0x35561bc8063072d 0x28626abc0cf1a31) (w 0x7c1cd4a19820e 0x6de2c881b69ab3 0xe5264dc57b1935 0x2e410f4d5b87c2))) (q (q (w 0x226e05c889a843f 0x221a184c0b90611 0x2e444448878172 0x3605c800c9113) (w 0x5a009c0b90025 0x2e456640178172 0x2bae05c8aea959b 0x2ea25d8c0b91761)) (q (w 0x2e46074ba98172 0x2e605c88ea981f 0x16ba475c28b0bad 0xa2c68b4d5d848e) (w 0xac615885d69a2f 0x17226afc22b0345 0x35862e085af04d6 0x1c7a475c5fb11d5)))) (q (q (q (w 0x4441604d63801a 0x359e1f28be29acb 0x9c26b4c3230d01 0x25dc306427183c2) (w 0x2e8c5f1497793b6 0x35b66ab84349ad7 0x185c1ec823d0b2d 0x35c61898d6f82b6)) (q (w 0x35ce00680170de1 0x1bca6bac0170dc5 0x35de00680170026 0x1e5a6bcc2970c19) (w 0x15f44bb4d7b995a 0x2f8c1f08a5692ef 0x356a6bec57d18b6 0x4c6b14d5b87ca))) (q (q (w 0x6241544d63802e 0xab417487409aff 0xe7c26f4741835a 0x5c36a4d81873a) (w 0xcdc10f4d83801a 0x1e340668bda9b0b 0x4245054d87883e 0xc8c50c834511a2)) (q (w 0x285c59986809b13 0x290c5d24d899b12 0x363603e803a9b17 0x363e3c08b810f55) (w 0x47c325804308a9 0x364620f80cd18ce 0x1d063d587410f41 0x8226c9c5cf0531))))) (q (q (q (q (w 0xee41d24d958586 0x10c401385091b22 0x134c267883f083e 0x107c47284549b2f) (w 0x1b243668d8891cb 0xe7c1ce802709be 0xe621cec41f0862 0xf941f084550232)) (q (w 0x20fc6cb841f17c6 0x36665a087a09b13 0x362433f82e915c6 0x366e104883f018e) (w 0x239608288e5023d 0x107c218834f1b36 0x36762af85449b37 0x1fec0d68377100a))) (q (q (w 0x2cdc218834d15c6 0x366c3d582710efa 0x4c6ba4d9b883e 0x157c3d14d75801a) (w 0xf941f585490aa6 0x6342988be30f42 0x19fc2e785cb0532 0x363c17c857b0c16)) (q (w 0x365c13887690f02 0x107c6cd8431069a 0xe746c748e591ca 0x10cc6cb88e50782) (w 0xe7620f8d9b0862 0xa6461d8221067d 0xbac17a868091cb 0xe7406e87949b1f)))) (q (q (q (w 0xe7620f8d9b0866 0x2e546c4835b1a7d 0x10c441f80c70412 0x1c6269fc39d083e) (w 0x43436b4d9b85fe 0x34fc23b88dc9b3f 0x20fc063839d1b2a 0x34fe06e878891bb)) (q (w 0x17a46c386d11b01 0x365c6c483c11702 0x107c2188027073a 0x23826c3c8dd107e) (w 0x37420f84310a52 0x1e32470c8dd107e 0x113c2f48d89933a 0x9242ac4da1883e))) (q (q (w 0x9bc2dd86b7068a 0x2eac55683990bae 0x115408c81030c8e 0x33406e88e11b42) (w 0xabc6c3847718b6 0x10c40138a17073a 0x237646e883f083e 0x20fa470cd930c15)) (q (w 0x2b8c3fd8b95018e 0x9c446e877d073a 0xe746568794873b 0x22221cec41f11ba) (w 0x6b455848dd8482 0x361e3f28725155b 0x6b41bb8d9d0e51 0x361c31788750e4e))))))) (q (q (q (q (q (q (w 0xe74691841f166e 0x10cc06b80c71b2e 0x361e20f8431069a 0x361c3fe8aad0e65) (w 0x2b8c21980c701ae 0x2ab6104839d083e 0x219c6c3c5e50e65 0x365421980c701ae)) (q (w 0x2ab61ce841f155a 0x3686084837908a9 0x17042e382770b19 0x98e19b82629b47) (w 0x26aa6d2c1790a3d 0x112c21684c10c5e 0x34fc46684cd0bda 0x36a606e878a9b4f))) (q (q (w 0x10cc6bd8d971b4d 0xe761ce841f155a 0x185c04080830b2d 0x166c3154aad82b6) (w 0x35766ae85c09af7 0x29ca6cbc89b0c29 0x369e06d811f0fd6 0x29046c8c0db1b21)) (q (w 0x36ae68a839d09a6 0x1f404180130de1 0x356c5f14dad8dfa 0x10bc24d846f1b5f) (w 0x2146b94db1873a 0x6b42a340858de2 0x35f42e087a10af6 0xd3459b83eb07c2)))) (q (q (q (w 0x2f8c1f28db1086a 0x126c104846f083e 0x35743a94d7d873a 0x1b2c36886bb17b6) (w 0x1b041dd83c309be 0x10d406d80cd08de 0x31d41f286c1077e 0x107c6be87ab0d77)) (q (w 0x31d25edc39d08de 0x12743d58d5d9ace 0xe742378bdb093e 0xf841f58a4c97b7) (w 0x12743178be30c22 0x2f6c2378d230f3e 0x1aea6b3c39d0902 0x180c1ce846f083e))) (q (q (w 0x1aec24e8d5c8d77 0x2f6c1ce846f1ace 0xbbc1a046bb9b56 0x35760d68d9c97b7) (w 0x2f8a35dc5e50d75 0xe7423784910936 0x34526b3cc7507ca 0x414237848f1b4e)) (q (w 0x23326becc7507ca 0x35f43c4883302f2 0x1d4a6cec39d1ace 0x35f413e883301ae) (w 0x18bc6ce8bae9b4f 0x359c3ca8d7d0f12 0x13342f6844b085a 0x367635d839d0902))))) (q (q (q (q (w 0x365a6d5c091014d 0x11bc5f14db18c5e 0x29046c88d149b67 0x36cc1ce4db589a6) (w 0x36de2f487b89b67 0x1aee35d8d9d1a6d 0xe742488d671a9d 0x36e613b81a09b3b)) (q (w 0x345635d80dd1a29 0x33026ddc1051a69 0x36f621a8cc19a66 0x9bc6214dbf883e) (w 0x34fc6df82f70f66 0x367435d82911a2a 0x3456095821e9887 0x226c0ad81570102))) (q (q (w 0x8ac33381a09a7f 0xa4304863b0a62 0x330c14d829f0b9e 0x9c406e810301fe) (w 0xf9417c8b9f1b3b 0x13fc35d846f17c6 0x2e7e1ce849b1886 0x107c5cf80dd1b79)) (q (w 0x2e7e62184ff0d76 0x1d0c03d826d0f65 0x198409381390452 0xa7c01488d10ca2) (w 0x40c07f82f71052 0x10d45f183e508aa 0x310c27f846f083e 0x2e7c24e86bb01c2)))) (q (q (q (w 0x17943b4426d873a 0x1aee0d686948ca3 0xcbe199832f043d 0x6f43fe82c111e2) (w 0x17a44038559108e 0xf941f5845501f6 0x14945d247b38eca 0x36543d98be491e3)) (q (w 0x126c237841f0f2e 0xe7424f87330922 0x2b2a5cfc26d0f5a 0x124420f8db31b3a) (w 0x2e7c17c839d0936 0xefc21a4acb9ace 0x219c3d980c70d82 0xe74237841f0266))) (q (q (w 0x36541368acb1032 0x73446e86ba8f67 0x19bc67185590ffa 0x8c2f4863f100e) (w 0xf941f5810301fe 0x36cc21a811b0242 0x1ecc399849d01ae 0x1d94138877f083e)) (q (w 0x36d43d68acb1032 0x33023d9c39d04da 0x10d41ce8db51596 0x341246ec41f01ba) (w 0x237449d85d30aa6 0xefc6d983e507d6 0x1ecc3cb80dd086a 0x1eb41ce841f1b6a)))))) (q (q (q (q (q (w 0xf431f47b384da 0x137c09486c70dd2 0x5f40ad815700fa 0x1e5c1898da70e26) (w 0x33406b80dd0e66 0xf946dd80c701b6 0x12046be8c750fe2 0x2b2c40c839d08de)) (q (w 0x1eaa136c7b304da 0x34cc21a439d8bca 0x1ece20f8d9118ce 0x1ecc28383df1481) (w 0x107c282882108a2 0x69434a48dd84da 0x2e7e6a684349597 0x310e0ea809500b5))) (q (q (w 0x33063c48b950fc9 0x35c1ce85e51a45 0x179439f439d907e 0x180c4bb87409a67) (w 0x20fc06382090bca 0x1d0620f8431069a 0xe721a1ca450685 0x324a1cec8dd0e82)) (q (w 0x171c35b858504de 0xf7c1f3813b0b82 0x319c3238883074a 0x107c228804701b6) (w 0x2e7c09dc82101fe 0x107c228882101fe 0x1e8a35bc49b0912 0x48401185e11106)))) (q (q (q (w 0x127424580d7086a 0x114402387ab1a46 0x1adc2f28741883e 0x2374136839d1042) (w 0xcd40ed87b8873b 0x1e0441080fb08a2 0x824136841f073a 0xcd62fc847883b7)) (q (w 0x19f41378c4b0275 0x198409283351666 0x114402380db11a2 0x3fc21980d7142e) (w 0x10d2092c41f1042 0x126c244813b191e 0x107c2288047024a 0x348a092c82101fe))) (q (q (w 0x107c3d58741141a 0x34dc4108d95024a 0x2f1c46e826d03b6 0x35346b6412584da) (w 0x4ee245841f06e6 0x1f9a0edc2f91b39 0xe761bb83358bd2 0x107c5e3879f08a2)) (q (w 0xa6223cc8dd04da 0x492330c2f50332 0x26ac38e46b781ba 0x13c431785ed0896) (w 0x11c21687ab0276 0x10cc240845103b6 0x179441080ff083e 0x9b409284790d6e))))) (q (q (q (q (w 0x13041318db0824b 0x9b45e3812483b7 0x18bc27881da824b 0x105c20c8d7483b7) (w 0x11e60098d8284c7 0x290235bc0131ae5 0x201a3a0c5050f66 0x2f1c3d685e906ee)) (q (w 0x494136841f08a2 0x9b62d085c6824b 0xc8c3d9c26f0689 0x237612481ce9107) (w 0xe924bbcbed1432 0x288c6088c6707be 0x283626a80db0a0e 0x5c2522cc6712a5))) (q (q (w 0x35925cfc17300a2 0xb9c10f4c4b83b2 0x323e197886885cf 0x359e1888c939112) (w 0x33c6ab864b1a39 0x6c32540cf81be 0x154412681ce81bf 0x34761928c09057a)) (q (w 0x10c409d82770ea5 0x18fc33c895306ba 0x73c33786770d12 0x1544126828b0092) (w 0x115460482b9057a 0xd5c623413b883e 0x10d42058d58988f 0x19bc344863f06ba)))) (q (q (q (w 0xf9c2a8824d039e 0x41c314890b0bfa 0x11c138832510aa 0x494410841f08a2) (w 0x43408886f486bb 0x49426a839c9aaf 0x24146ab8c92873b 0x35663a681831726)) (q (w 0x19dc22a8ce30669 0x35643f78953073a 0x9c420f8d951982 0xcd609284d50412) (w 0x12431f866f1a39 0x31d450d82bd01b6 0x1e7c19281051b76 0x49426a8271066a))) (q (q (w 0x33406d864a866b 0x254c1bc8d31073b 0x31d6092841f08aa 0x1bf420b80130109) (w 0x4b4094839b00da 0x55c0ad83b70776 0xc4c1d284310a36 0xe746a681790982)) (q (w 0x133420f8961019a 0xde409284db09b2 0x10b42f6844b08ce 0x107c22a87ab1a6a) (w 0x20144338728810b 0x1c9a68ec5e91983 0xd1a698c7fb10ce 0x67c1138d598442)))))))))) (q (q (q (q (w 0x10c41d2866714e2 0x3534698839d0c76 0x33406d80d706f2 0x136c26c8271083e) (w 0x8240928d95172a 0x115463a80851a6a 0x10d2042c335083e 0x254c1ce8c75988e)) (q (w 0x49426d84d9083e 0x1d4a4a9c10301fe 0x36646a9819f0442 0x1b143338c470862) (w 0x35c1ce83130c76 0x31d43d5896101b6 0x107c07f810312a6 0x136426a820904e2))) (q (q (w 0x1b16042812509b6 0x21409280db1489 0xab409588528ea7 0x5e412f830902ae) (w 0xd7c5ca8d7f0e4e 0x10d44ab8481148a 0x133420f8753107e 0x21407d8335024a)) (q (w 0xcd610486c51b2a 0x175c1a082d70d09 0x149433786210c3a 0x34c46608ce3108e) (w 0x113c138841f01ae 0x40c63a80ff1b2a 0x2e542f4833501fe 0x82420f80850d8a)))) (q (q (w 0x21609284db09b2 0x136426a82710275 0x4941928a1909b6 0x216042813b820a) (w 0x311a104c3bb0729 0x34d419ac0ff0206 0x31c21a84db09b2 0x2160428125083e)) (q (w 0xe5a1afc5a50c49 0x18761bc8455007e 0x222434a81a5065d 0xe9406d8c668d0b) (w 0x10c42fb81f30912 0x494410841f086a 0x1c7443387aa8d8b 0x1d4e21a80c71a3a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,7674638256168252850309),(23,66800826099900788803485832),(41,126457663250575),(44,999917878961823879),(66,54708357927061601009705012),(76,9408839390520346411162),(79,1026920227353051177),(92,1040433780048076967),(94,1819524075560099884),(103,262470492295757778018013192198),(111,224859053506566),(145,38387305919409498479910956),(146,567520080616415317),(151,999920078253432979),(157,4464589499630854250551),(158,55530706542662),(191,1842018980395655174),(192,16913375373),(193,824258248953725061),(194,118761551700173),(195,572017632124526614),(200,2150185509078721687464053985058853),(207,10773132750418941878276),(208,10773348923201055662084),(209,10773348927599370608644),(216,68916889244796382031904925),(219,76473302878739515617616004),(220,1026915284316102788),(221,1026919682362613892),(230,10846928735012546469894),(231,10847144907794660253702),(232,10847144912193109417990),(237,77078356066332894259552406),(239,262474118076930293647676858374),(241,4058747622506346389541),(247,1652879341253935148),(248,572017632728367166),(249,563017029469773901),(251,1049442079418425492),(257,1040449722765156487),(260,51132458647620),(262,38085074311363111413989420),(265,1319612968828518444),(268,68727664918605),(270,55617339886213691014438951),(271,102266259734690),(279,8389484636),(281,68726859538480),(284,9445872501801958703285),(286,8744747577974843482260),(293,30239925592079),(295,30240126828564),(300,68725651243067),(301,4564057206446336809721012212007047),(303,8191183131675536392342),(305,9298172442926566744188),(310,56630217932847),(312,66526292647977),(314,4026900497),(327,14905230450026009223186),(337,8117526740523471880228),(344,4501446951832817950759),(347,33539064520742),(351,1139538264442970285),(354,1121496924677243028),(358,77078319276469324007325886),(365,126456119148646),(367,55528894341140),(370,76774980719648480066453646),(371,7010609520408630935706),(387,12281954406),(388,851279847053607069),(407,105015642783906),(410,32039855025580842909474839),(414,55531042127925),(417,463926291117604911),(420,887298196832829572),(421,7342691439533838475398),(430,4464589499081098436663),(431,69827176153135),(436,125358554316997),(437,116561924366468),(438,125358017388676),(439,125358554259588),(452,126458200178887),(453,563006585048571945),(462,224855832305670),(466,1837526928123871308),(468,923326993851793540),(470,1819512527466668076),(471,932334193106534532),(473,986377388634980484),(474,119860593524899),(487,1026939476591673476),(490,68725651234845),(500,38387453479846891496267846),(502,140754468700221),(503,8523538511),(508,628941247698974383220416757902),(522,16979337233),(533,14757823148216879308818),(542,537330359618613449152261136518),(572,981897982156013608),(574,9371954918370892693659),(624,12913288357382778961998),(634,140202498285725),(636,55531176370229),(638,13221101638),(649,32039854985043497118474284),(659,213861857525859),(661,68727664844845),(662,68725651497020),(678,549493036112388155),(690,828762948495523990),(691,69825901084731),(694,91813382119446),(699,1328620168083259436),(700,68726255222843),(710,13429788191944442740780),(715,130307430383788),(716,138554371571884),(727,13503584176538181550126),(730,139654017630414),(731,139654017630382),(732,131407076245678),(738,486432743375577096),(782,47834259292167),(797,213856219611140),(798,436895898602283028),(799,216055242866692),(800,6778789929),(801,1139538264442904740),(802,1751958533056086060),(803,222652312633348),(804,3318039),(805,224851335888900),(806,486444291267928132),(808,140199007273000),(809,3350797),(810,3252501),(811,25389360799403214108672004),(813,3252503),(814,3173083187703512612868),(815,32039854985043497118449708),(816,55528894382125),(818,311993534808183059337116778572),(820,3252517),(822,3350821),(824,3252519),(825,3285287),(827,3350823),(828,1769972931565568044),(829,14646976032994075500562),(830,1783483730447679532),(831,68725584339004),(832,1819512527466643500),(833,1842030525603495980),(834,76471605571119701638324386),(835,1751958535203831884),(836,1769972933713313868),(837,1806001730732277836),(838,2515281262856555294755444435763204),(839,307041168527758110209454997532),(840,136353871282296),(841,161085299392611),(842,846777347407683748),(843,3350847),(844,270245118056210477),(846,3252549),(847,3318085),(850,3252551),(851,3285319),(852,3318087),(854,1824016129241759820),(855,14647120165776485146642),(856,1783483732595425356),(857,218259904036963),(858,224307217989731),(859,981897982156128310),(860,3187055),(861,1031427681043259561),(864,307041169819187842248950251548),(865,3318109),(866,309521583738521541083174387780),(870,3318111),(871,136351858475049),(873,80273342496875),(874,756685010740740136),(875,1026900988382969956),(876,954843394345042004),(879,37480722248671019093557292),(881,1134987379439861884),(884,1143994578694602878),(885,963850593599782998),(887,274854729056008854737420501036),(888,819735405523927094),(889,1035908187637710950),(890,1008886589873487968),(891,657604719426961424),(895,125907236061293),(902,2150187974379703077300932383662086),(906,1837528577726980174),(911,810728206269186100),(918,67627347927078),(922,68726255427661),(924,7933059317931674083356),(926,8389484597),(928,32040113311524172216254487),(929,262461424171356899302904479748),(930,9408979013657022890197),(932,110016271317446433922424869),(935,68726255132717),(937,3732411538846592592361401751093276),(939,59928753053766),(941,262461424171356899304313880582),(943,1024045),(945,7382769712),(949,1117012568181407864),(956,2535563673064669874986708757757996),(961,1153060608734363821),(968,2535563673064669888497507639869484),(972,1153060608130384076),(979,8389402701),(983,32989040254996),(984,1031425481885687956),(985,507951),(986,8389435409),(987,250093509938992619872183500836),(988,1035926876180766772),(989,1787980734951243780),(990,1116972980930379896),(991,1035926878865449012),(992,1144039658134085701),(998,43984693362735),(1006,14647106637931078631428),(1013,47832446869511),(1019,2287666511357753499685),(1024,56630687752199),(1029,507921),(1031,56631426015279),(1033,43984559145005),(1037,56631157776466),(1038,9335169515514951041052),(1039,69827377741886),(1040,51682885672982),(1041,563009333223923780),(1042,68726255427620),(1043,69825297276990),(1044,46733271195701),(1045,46733271162933),(1046,5704687638),(1047,69825297104947),(1048,21103644512121195802076228270145191940),(1049,5838921748),(1050,69827176489022),(1051,67624126308374),(1052,69825297047574),(1053,60478508638253),(1054,34088551882774),(1055,50583374045204),(1056,6936791011218812985484),(1057,32988906012701),(1058,3691421725),(1059,60480052568134),(1060,1580821749363753036),(1061,118209580613684),(1062,454914145604108324),(1063,130306356584580),(1064,55529901023268),(1066,69827176415287),(1067,335910),(1068,1148557008301686972),(1069,1139514066327961648),(1070,16711139414),(1071,959370087072440467),(1072,1153060607593193629),(1073,1139529467276009620),(1074,1810529),(1075,1139511872942481556),(1076,7010591510958125162646),(1077,1153060607593250925),(1078,47834460618772),(1079,69825498669118),(1080,46733808001044),(1081,1148557008301629628),(1082,1153060607928737949),(1083,959370087072440477),(1084,572010484828921878),(1085,454896551270359060),(1086,491561),(1087,3394583752918373408805),(1088,572025879535558743),(1089,450607),(1090,2150190450259744745562835697844228),(1091,1135034664815788228),(1092,1139514621721690274),(1093,1117010915222388856),(1094,32989040255012),(1095,68726255222820),(1096,572010484829143110),(1097,8523276336),(1098,139102919516317),(1099,463901001477644326),(1100,34088551882790),(1101,1139514621251829917),(1102,626464158473250091408106291333),(1103,846777897163399315),(1104,55528894308390),(1105,1139511872942481541),(1106,69827377856604),(1107,69822679785510),(1108,794718),(1109,68723033915412),(1110,1026920778988101686),(1111,794716),(1112,47832917008422),(1113,507945),(1114,8389042224),(1115,2751774728),(1116,6510133256),(1117,51682885550135),(1118,8389607469),(1119,68727664451629),(1120,4686036011750017957937),(1121,8389042217),(1122,5369282601),(1123,6510329873),(1124,55531511914516),(1125,55531511914578),(1126,98966516178965),(1127,8560320664684242878556),(1128,218254266122244),(1129,68725651447861),(1130,68727664844892),(1131,335892),(1132,68726255534148),(1133,8191210155471317213334),(1134,10847144917140509089798),(1135,4698177577),(1136,563000534983155748),(1137,1026920776303419446),(1138,247606748421128088847904817158),(1139,262470492037476331143924473900),(1140,819754093932625941),(1141,563003834994483255),(1142,6510133289),(1143,46732935602212),(1144,88859848225856477404135430),(1145,127558718095429),(1146,563000534983155732),(1147,6641584539998488272936),(1148,68725986992181),(1149,563009333827764284),(1150,68725651431484),(1151,6789217039383924580437),(1152,122060556427421),(1153,436895897662758932),(1154,101167217877140),(1155,46732801359908),(1156,104466222637213),(1157,572008833883758630),(1158,722987208006830026910370938884),(1159,53332622876701),(1160,55531042119757),(1161,3691053063),(1162,1220630),(1163,6715317457704702353462),(1164,1067457027616506011),(1165,163845),(1166,30240126844950),(1167,118761550749717),(1168,391851654179504150),(1169,1044961021926867077),(1170,335894),(1171,69827377725500),(1172,68727664902197),(1173,3556835333),(1174,454892702174330888),(1175,8117414157133615890579),(1176,1144002826575265808),(1177,120960574849045),(1178,9371909852130196578344),(1179,117108525678739),(1180,8117553784115428565140),(1181,46732801359901),(1182,999887088206897294),(1183,38085074455495893823635532),(1184,1135011022027194523),(1185,100065222246449),(1186,4161241129),(1187,69827377741879),(1188,572025878663061559),(1189,127558718431396),(1190,68010194893611054185111712),(1191,15905701936),(1192,47834460512285),(1194,8389001245),(1196,562997787881807901),(1197,3221561382),(1198,60480052420678),(1199,495452589698629654),(1200,819740899793092629),(1201,68725315903517),(1202,1139534415213011140),(1203,4697759752),(1204,7674638264415596716168),(1205,69827176489054),(1206,562996688168656916),(1207,66497856833787026402869393),(1208,129757741350981),(1209,60480052568102),(1210,69827377668125),(1211,88859811269309687924940806),(1212,66497856833789775383339156),(1213,38387490413869084560539692),(1214,56631157776422),(1215,69825901404198),(1216,8389115933),(1217,131398552305702),(1218,67627347927110),(1219,69827377872990),(1220,77379554476576516559077533),(1221,68727664844860),(1222,68726255288356),(1223,972894630654935133),(1224,4563542024),(1225,8781474434586324025489),(1226,47831507435527),(1227,56631157776406),(1228,68726255484964),(1229,1035944471051493460),(1230,56630687973398),(1231,13221101576),(1232,43985028849681),(1233,60480052453414),(1234,8191210148874247389329),(1235,1031425481885515909),(1236,69825900970001),(1237,633900261816965561004399952029),(1238,828762946816958503),(1239,69826236964912),(1240,7248150545),(1241,66497856797758229383905413),(1242,463926292795170823),(1243,56631627538470),(1244,572013783363805225),(1245,1139534415280119956),(1246,69827176046639),(1247,9445872504553489531077),(1248,69827377872958),(1249,1135007172124975158),(1250,1135033560404377661),(1251,1135032458745126981),(1252,564567155771003225575670390932),(1253,828761848581095557),(1254,98966516506685),(1255,9445872501804106449109),(1256,68726255394893),(1257,120960574455877),(1258,69825297080375),(1259,1548336),(1260,103366442524805),(1261,563009333827960868),(1262,32039670540121858879045636),(1263,6510116872),(1264,6375989296),(1265,90716488089668),(1266,959366236432547868),(1267,69822679752751),(1268,382843355748802580),(1269,262474420308376188456381071364),(1270,7181475876),(1271,218256749289476),(1272,76472122102460217629556876),(1273,15053020599039849799758),(1274,1837526928593731665),(1275,15053034114787272507470),(1276,60479918178381),(1277,1946222597),(1278,495452590638030889),(1279,30239791325192),(1280,1548329),(1281,876592),(1282,906210194015744717419274641447),(1283,118207835963539),(1284,118209647976595),(1285,30239858483222),(1286,314468810091766587698750611477),(1287,6510116881),(1288,68725181653069),(1289,4765294612),(1290,563005484933226573),(1291,8389361723),(1292,47832917008403),(1293,4161200147),(1294,4501496501875354673202),(1295,53332421550148),(1296,69825498669085),(1297,69825498669141),(1298,391851654649405462),(1299,103366240927781),(1300,34638307655721),(1301,8191322747111268819079),(1302,6510256205),(1303,887303695062114436),(1304,1153060607123488925),(1305,136353871233126),(1306,990910679572979869),(1307,1139529467276206237),(1308,16979337264),(1309,222653050953734),(1310,69825901404230),(1311,6510313551),(1312,15053020599040051159118),(1313,56631425687559),(1315,55531042111529),(1316,247725470047715335),(1317,1144034165945630846),(1318,15905701968),(1319,53199119357155448965939336),(1320,53199119357155448965890183),(1321,9371972879435973804068),(1322,876624),(1323,59380003897423),(1324,16979337257),(1325,68725986992208),(1326,16912310332),(1327,69827377799228),(1328,9298185950421410545724),(1329,5704589317),(1330,59380540940324),(1331,262473817100029646078455365636),(1332,56631426277455),(1333,54429986775062),(1334,59380540940356),(1335,14610298741270820560972),(1336,55531578957860),(1337,2515281262251981704483687591100420),(1338,8523702366),(1339,8523595835),(1340,38085074455497543091077196),(1341,454917444675936324),(1342,56631627014151),(1343,69827176439887),(1344,1153060607123431581),(1345,8523849787),(1346,53331616120840),(1347,25389360799404313821626372),(1348,108312969494662),(1349,6510207044),(1350,68916630846242718391238756),(1351,103366241058837),(1352,3691323399),(1353,22542538678277),(1354,1026940575633997924),(1355,7248412689),(1356,55528558764037),(1357,76170185763930494244798588),(1358,990909029164687517),(1359,972895727079120967),(1360,130307430121613),(1361,572024229395554366),(1362,7181475908),(1363,69826370846779),(1364,8412683654554367066212),(1365,71637267518359673010102420),(1366,626466576767534610095530999953),(1367,1819512527466668073),(1368,1139510222534189204),(1369,1139527815861141661),(1370,981902380337037398),(1371,3691380777),(1372,999917878962077831),(1373,4161232925),(1374,50583642480708),(1375,9335169515514481582200),(1376,55530034888709),(1377,56631627382820),(1378,463901000940683272),(1379,1026939476591943827),(1380,13221019656),(1381,846777347407716521),(1382,1026940575633998021),(1383,14942434715138039472204),(1384,14610393321811267543116),(1385,8412548563055132721192),(1386,68726255386672),(1387,68725987065941),(1388,68725987065885),(1389,103366442524835),(1390,14462706768234515324934),(1391,9297978721614351212598),(1392,454892702778163205),(1393,55531511930965),(1394,1837537374558232670),(1395,66498484090639526938181777),(1396,7674638264415596716172),(1397,7859141737249185743005),(1398,15089670863666976956420),(1399,180231),(1400,5436399638),(1401,56631627333679),(1402,68726255534157),(1403,12027736550504988786756),(1404,56631426293839),(1405,8560081976655523119113),(1406,56628540227631),(1407,463901001544548359),(1408,2150190451166623604740542028726276),(1409,56631426162767),(1410,8412683654553561759844),(1411,88255311515560969450618884),(1412,55531511914501),(1413,8523317303),(1414,828762947890700311),(1415,69826236964944),(1416,68726255288373),(1417,55531042029576),(1418,1044961020786016365),(1419,130298906689604),(1420,6913015887),(1421,69825901346878),(1422,6678478045741919027240),(1423,69827377815646),(1424,32040002613045330979684356),(1425,68726389776452),(1426,1013430876867567764),(1427,557073),(1428,573457),(1429,1031425481885589637),(1430,68725987041367),(1431,68725651382332),(1432,68725986926652),(1433,8389361709),(1434,52232909922324),(1435,47834259308599),(1436,46734747664437),(1437,3557007382),(1438,120960776315013),(1439,53332018757661),(1440,1031427680908943508),(1441,8302034753247350751377),(1442,1153061708313141438),(1443,1153061708312993982),(1444,1139540462392541341),(1445,1139547610023370909),(1446,77379554490087314904318097),(1447,1139547610023633044),(1448,8389115957),(1449,69827176546359),(1450,8302007727800557535380),(1451,9445881507353825247377),(1452,8191327264457945694343),(1453,999917878962151559),(1454,9445746397716005191837),(1455,69822679760918),(1456,69822679785494),(1457,1153060607526084765),(1458,180241),(1459,8191286718314249896071),(1460,1013428677709635732),(1461,47832447131668),(1462,1139534415481462938),(1463,69823015346224),(1464,68723033915421),(1465,5839044627),(1466,66498484090639526938230929),(1467,8302034751047790600349),(1468,69824827285557),(1469,901137),(1470,138554371571901),(1471,7382630441),(1472,68726725247029),(1473,68723033915428),(1474,1548350),(1475,91812442480648),(1476,9445746397716004733009),(1477,1148557009039925468),(1478,1148557009039925461),(1479,491537),(1480,262474118076966323544475885574),(1481,846777347407683732),(1482,1031424932129874068),(1483,47834460512309),(1484,423386197419933718),(1485,981901280825409620),(1486,140200350539933),(1487,999903581619568775),(1488,6912925715),(1489,314468809833471633321831620652),(1490,88859848212345678522023942),(1491,68727664648262),(1492,9335115471767049879709),(1493,17531416866987303042596868),(1494,959366236768223379),(1495,633900261816965561004399952032),(1496,9445872497404113436834),(1497,6789194545579406041221),(1498,10773132750418941878293),(1499,60480052543575),(1500,56630687997974),(1501,1139534415213011092),(1502,60480052568151),(1503,55531042127892),(1504,69827377725469),(1505,959367338091946117),(1506,1153060607928795293),(1507,51682885673015),(1508,828762948495548566),(1509,1237012),(1510,56631157776439),(1511,572013784035156023),(1512,7674633757517434462344),(1513,9445746396616225054880),(1514,69825498677335),(1515,572011034853392434),(1516,105181121517887267174752284),(1517,8389115963),(1518,47832446959624),(1519,10846928735012546469897),(1520,51682885648403),(1521,38085074460002242498510924),(1522,76771438557433324471173196),(1523,14831853648),(1524,6778798157),(1525,6778675277),(1526,47832447107091),(1527,13503584176538181550119),(1528,633900261816965561004399501397),(1529,10773348927599706152964),(1530,6510313489),(1531,8412706206641256824964),(1532,7010555477762455486575),(1533,1139540463197847709),(1534,5369094183),(1535,37480759142159166646894668),(1536,68727664771117),(1537,999917878961578119),(1538,69826371084375),(1539,8302034716959037333646),(1540,572017629976780822),(1541,382851053470777349),(1542,314468810017979606455237853228),(1543,1013429776952729733),(1544,6510329933),(1545,136901412306998),(1546,16710942774),(1547,2190762711011701818879266796191788),(1548,30829305680793252013326340),(1549,1571814550109012044),(1550,32038674249289996760563716),(1551,16322195845417701916852228),(1552,56631425810439),(1553,30224768984008543076139012),(1554,136901412503606),(1555,16711139382),(1556,262460819745340580137078677510),(1557,572017631654699070),(1558,16711139430),(1559,1008926177124515936),(1560,32039854985043494433767428),(1561,1819512527600934953),(1562,495452587550883862),(1563,262472305979671137239970709532),(1564,8191327264457878585478),(1565,247606143699950350403966746630),(1566,69827176529999),(1567,69824827506767),(1568,103915929854108),(1569,7305698876042572267655),(1570,14610298741271156154444),(1571,32039855016569794759639046),(1572,47832917008437),(1573,855785096552456327),(1574,454892702644117512),(1575,314473646016419480950440149036),(1576,69827377815614),(1577,572025879065829424),(1578,1823980390281453574),(1579,46732801130504),(1580,52232909922372),(1581,68726725271643),(1582,8389492795),(1583,309517956961044677848734318638),(1584,454896551270432809),(1585,60480052453427),(1586,218256749289481),(1587,224855966539780),(1588,463901001410486280),(1589,56630687957060),(1590,1071984270166507591),(1591,55531914371117),(1592,262470492037476330044412796974),(1593,423386199232012307),(1594,262470492295757778017409187846),(1595,29140279664661),(1596,76774980796214072717869191),(1597,262472003637495232341699772420),(1598,77379554490085665703985309),(1599,77379738772829882695811100),(1600,47833453936695),(1601,123315119551116292538335291),(1602,1139534415280119941),(1603,11879309367),(1604,572017632728506430),(1605,69825901289534),(1606,8523620439),(1607,55617339998828423864926358),(1608,1237141),(1609,5131917626676062516852588073468054),(1610,441403896880578610),(1611,572013783833829438),(1612,17614360175956980680733000241349042180),(1613,125907235610661),(1614,7248412713),(1615,68726725238869),(1616,572025878461669447),(1617,14610393324560650289196),(1618,3221561380),(1619,11073355817),(1620,122602459422802),(1621,56630687809591),(1622,50583239802933),(1623,69827377856572),(1624,572017632325853239),(1625,572013783363928086),(1626,69827377815607),(1627,8389402709),(1628,255045269358156281734655688708),(1629,69827176489015),(1630,105011884302439),(1631,69825901404247),(1633,46733808074805),(1634,32947139749155317058322478),(1635,3691151379),(1636,262470492037476325643882905604),(1637,68723436593188),(1638,25389988096791959916683270),(1639,30226244885681618611650564),(1640,55531041947701),(1641,8302025743299115614368),(1642,2535563674272304291895293711007748),(1643,8302003224201131196573),(1644,68725584339012),(1645,68726255476821),(1646,69825901322327),(1647,25993897608793307228454916),(1648,55528357437448),(1650,117110270566547),(1651,46730720731144),(1652,6510190600),(1653,55531914666061),(1654,8523726907),(1655,1144038011215790096),(1656,1823980390415745030),(1657,5369266217),(1658,55531176370196),(1659,283753167957860360),(1660,2150079035656061487387155575750660),(1661,7382630445),(1662,110016824872912474828537900),(1663,68726724976693),(1664,68726389776469),(1665,454916894853079117),(1666,139650258681958),(1667,8389115949),(1668,876585),(1669,88859811120683203371794438),(1670,1787976885586771972),(1671,712711),(1672,2751643655),(1673,76472970819332340091953300),(1674,783720904035377307),(1675,441397847553171511),(1676,262471398990104447652812963846),(1677,26391030702085),(1679,138550747054204),(1680,68726724984891),(1681,77078355872688551347273756),(1682,88255274414892394825711620),(1683,423386199433560084),(1684,2751758344),(1685,7181320242),(1686,100616589262888),(1687,100617394569268),(1689,17114095670),(1690,47834460241940),(1691,98964502659124),(1692,7248404551),(1693,29140078370836),(1694,7305658333200229924999),(1695,626464157218677832465591206033),(1696,125352782102582),(1697,32040224014508262012059719),(1698,16912310325),(1699,1783483730447704105),(1700,13429788191944442880044),(1701,14610384314611744284750),(1702,32039855025580842439712786),(1703,140202765713462),(1704,123153758814262),(1706,47833319546887),(1707,1008906931979452512),(1708,4026900517),(1709,6375989316),(1710,1040457421158785193),(1711,10773389486384832880644),(1712,110621361560689984511000617),(1713,981897982156111924),(1714,855785096552431751),(1715,626454788412605287701530558614),(1716,14905446627756328017964),(1717,2150173131189928839054456491794476),(1719,76472970796818189708927124),(1720,76472970796814341418229908),(1723,1035947774888738918),(1724,4612172457768235868181),(1725,1153061707239112815),(1727,101167217795220),(1728,1576329145255452749),(1730,1148522920823586978),(1731,100615783956508),(1732,8486312969673579593750),(1733,88859848212345678522023959),(1734,59243416400319521383055493),(1735,1819512527668027438),(1737,67623992074276),(1738,6826119565518266097749),(1739,9445872497402972487837),(1741,756690507694317608),(1743,8412539539365485903972),(1744,47834259185671),(1745,13429788192494198587468),(1746,9445746397716005126301),(1748,1026919677798555669),(1749,6494042131851214160008),(1750,539804123523457941504101105680),(1751,38085074460002242498494532),(1752,77078356066364781036322973),(1755,824257693694353460),(1756,10773348925949834731524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739357,get4 s2739357 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739357 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146c27789911b59 0x56c200812d0252 0x5e4189839b02ae 0x1e7c38e87ab0232) (w 0x112c23387531b2a 0x10d4063842d0bda 0x1b1420f84310902 0x10d421880b51a32)) (q (w 0x20841bb8741008e 0x49420f8c3f08a2 0x2eac35a8bd68d8b 0xd5c1aa8d4d18ce) (w 0x29dc1bb86c501fe 0x208420f8451008e 0x2222362c125010a 0xd74362474190d2))) (q (q (w 0x36dc1ca4085810a 0x5e4233851b0802 0x10b430e80cf0e36 0x13343c085ed0896) (w 0x13543c484db09b2 0x10c42408435010a 0x1152067c41f024a 0xd3c1d28db718ce)) (q (w 0x136c067841f06ae 0x214092878109b2 0x1e046db8450819f 0x216067841f010a) (w 0x216042813b06b9 0x33e042841f1671 0xcfa09dc22b0531 0x22fc05e86250b7a)))) (q (q (q (w 0xd762fb82f90c12 0x1b1619788db043d 0x68409382290271 0x24ec14f8289050e) (w 0x10bc042827105ee 0xe94336868b0cc6 0x49426d84d9077e 0x49e360835506ae)) (q (w 0x49a114c9bd067d 0x135426d84d9077e 0xd740424127824a 0x136c2fb81f30d5a) (w 0x170a092c12509b2 0x49c06746638b4a 0x21420f8cad024a 0x11442178a12824b))) (q (q (w 0x33e0678125083e 0xa6a092c6710d61 0x107c656412785d2 0x682042c085019e) (w 0x33e14e829b044e 0x15c45db85e90ffd 0x1fd2345c0850ae6 0x2edc3ff83551aba)) (q (w 0x2143bb85730ae2 0x1fd23a9c34d04e2 0x31c2178aa51682 0x1d4e3a9843490a7) (w 0x182430382e910a6 0x9c43bb878f0ade 0x214e042841f0aea 0x6340d689ed0fe9))))) (q (q (q (q (w 0xaac189872a91b7 0x20343a980c701ae 0x1e3c46d841f10a6 0x9c604282710eee) (w 0x175c142868b0f49 0x9c42b9841f0aea 0xb143ae4085810a 0x1ef2138c1890e76)) (q (w 0x1e4a162c111021a 0x35c397468b8bbe 0x214e06b87248ea7 0x1cca46dc5e5102d) (w 0x323c184495381ae 0x272c16282a7120a 0x214063827184e2 0x255e2ef80850ea6))) (q (q (w 0x107c4108a0d08a1 0x2144ab868a9323 0x9c6042827092af 0x2b2a4e5c3bf0d81) (w 0xb04199832f0612 0x3b43de81d9058a 0x2143ae827101ce 0xa9c4828c9284e3)) (q (w 0x1d74162896d102a 0x214397841f0306 0x9fc4d4870e8307 0x17a45d9880304ce) (w 0xb144ec888903a6 0x2144ba88150eba 0xcbc43482e6920b 0x1a5407b81a50182)))) (q (q (q (w 0x10b44828d6713b2 0x1cbc4ba88150eba 0x255c1388183010a 0x1a2c2ef808511b6) (w 0x18cc5e240f7810a 0x9c62ec87968307 0x1e4a173c1a90c85 0x21407b82c70586)) (q (w 0x190e036870e81ef 0xa92345c4d51041 0x1204306490593c6 0x18d42be851d12af) (w 0x241430d860305d2 0x251c26682b90ba6 0x10b41aa8467020a 0x1ea40bc83250896))) (q (q (w 0x4143454905810a 0x1ea448287ed13c7 0x1cba482c08501ee 0x2144828a0d92ea) (w 0x105c20c876a920b 0x5cc28d812d1427 0x183419b80910902 0x15f43ae82e90612)) (q (w 0x10d2522c17909e2 0x20940c682ad018e 0x119c3da870f148a 0x205c225841f085a) (w 0x87a522c08506aa 0x24145224acb973a 0x2f8c1f28b36920b 0x2cdc5788508948b)))))) (q (q (q (q (q (w 0x23fc3f64af1820a 0x1832482c905010a 0x1d4c4b64b398afa 0x2ce25a0c72f083e) (w 0x21439782ff093e 0x13bc3b54905920a 0x2e7606388329673 0x2eae40a8313054e)) (q (w 0x1e6430883cb0a3d 0x1cba5d9c62f09e2 0x2145d5895192a2 0x10ca5d5c0850f52) (w 0x31c2194bc58ea6 0x30fe0638cf497af 0x323e18987530235 0x241607b89051755))) (q (q (w 0x18d44a384cd1355 0x180c225842d102e 0x50c5cf87bc9757 0x13c43d880e701da) (w 0x1d741848179066e 0x1ea43f68bab0f63 0x120424f872f054a 0x2e7e04287f9035a)) (q (w 0x2d045d5814f0551 0x1ea45a081ad0f62 0x1ec45eb82ac8f63 0x1fe40d6841f173e) (w 0xaa23d8c0850fda 0x6b420f8433018e 0x1fe407b87b10922 0x29423d8c085120a)))) (q (q (q (w 0xc4c1524a5180e6 0x26162ce8984973f 0x6b43d48b9f12a1 0x2e7e04288150ff2) (w 0x2e7a5d5c25702e9 0x1ec607b89050f62 0x2b2a482c5e11005 0xf442cc4acb8612)) (q (w 0x2f5e082899c973f 0x1fca61fcc3f0551 0x107c649c7a117ae 0x1ec407b85db187e) (w 0x32b641287aa987f 0x14ea660c9bd0cc5 0xdcc26c83a50afe 0x368459b8821073a))) (q (q (w 0x10d40828355083e 0x32b441285d91032 0x1ec407b841f06aa 0x176c6498c3f031a) (w 0x20963d880f7083e 0x10d4063886712c1 0x21b2433c355083e 0x180c63f8c3f81ae)) (q (w 0x18cc2ed84ff06aa 0x324e3d8841f17ae 0x2f5c3f389e3100d 0x219c64985d90bb6) (w 0x20943d880f7083e 0x176c4ce87f2904b 0x20943d0841f020a 0x2e7a412c7b101ee))))) (q (q (q (q (w 0xdc42748678476 0xaa4427c5450a86 0x2f5e2b181ad173f 0x1ec63d8842d104a) (w 0x313a412c327103d 0xa045284c4f9746 0x324e3f5811e94a3 0x32b6269837d08ad)) (q (w 0x1552671c4910865 0x317a68cc5a10392 0x39c38e4c5f8b06 0x12fc00b4d1d8de2) (w 0x107c6c44d31895e 0x3dc3c085db020a 0x1ec46a6c0850f26 0x354e0828bb88f63))) (q (q (w 0x18926b3c5db0f19 0x18d44d54d6d849a 0x112c21686031682 0x105c04349ab810a) (w 0x4b401881a50ed6 0x31c0ab815b0556 0x5e41db851b10da 0xd5461f872f0d82)) (q (w 0x136426d842d08ce 0x12044d58815191e 0x186c2258821099a 0x1ea408287f90fda) (w 0x2143d882c901ee 0x26ae5fe8c18810f 0xb243fc808715c5 0x2082043c0850f62)))) (q (q (q (w 0x126c082841f148a 0x3dc3d48ae30912 0x291604287b10592 0x30fe2e483e30b85) (w 0x2054317887512a1 0x1fb40438817148a 0x2143fc80f70f52 0x2b8a043c7b10592)) (q (w 0xb243fc80870922 0x29ca4a8c0850f62 0xd5443680db1b42 0x120c24784d3083e) (w 0x41404389511042 0xb243fc80f70f52 0x1fe446580850f62 0x2143d882c9083e))) (q (q (w 0x186c31a8b5c810f 0x119c6d789518c06 0x1fb45a0844b085a 0x122424d8481010a) (w 0x13d43b54a45899a 0xb242178a44991f 0x21416487a91066 0x21416487a9178e)) (q (w 0x105c20c8c8e948b 0x146c5b28bc78e1e 0x13343f6810502f2 0x1fb44a88085102e) (w 0x2ba4a8c085099a 0x10c2647c1fb03f2 0x105c0498c8f11e6 0x6b40bc8b650e1e))))))) (q (q (q (q (q (q (w 0x12fc3b582c90fda 0x41420f8951095e 0x2d0416480850fda 0xb242258467010a) (w 0x21416487a9085a 0x1ea40828821148a 0x311a479c0850592 0x141426984311b42)) (q (w 0x2cb467180cd083e 0x1ea420f88f30922 0x1d4a479c0850592 0x6b404280c71562) (w 0x23cc04288151066 0x3dc16487a9010e 0xe5a043c0850f62 0x36841ce83a506e6))) (q (q (w 0x21c6a640f7883e 0x1ec620c8886810f 0x1daa443c4c116b9 0x2f5a276c4e509da) (w 0x12f46b148f38592 0xc9c1144951895a 0x15f41aa88fa8453 0x21c5a0c2f9148b)) (q (w 0x323e2f287a897af 0x2f5c3fc4d73820a 0x198a5ebc085102a 0x18408e4d7584de) (w 0x360e06e80869afb 0x362604382f91315 0x17dc06e87c10869 0x21c318841f1b12)))) (q (q (q (w 0x36462cd855a9b13 0x37420f89c70869 0x271e0438bd71b12 0x1e841428da90535) (w 0x21c17c82910bbe 0x271e5eb89c70ff6 0x18d258ac34d1629 0xbe44154bd78bca)) (q (w 0x1b226cac0871b13 0x23926ccc4df11a2 0xc945b08109020e 0x1ea2472c28505f2) (w 0x20545eb80851b2a 0x8f42cc4bd7810a 0x213c2a2854307a2 0x15141a684349b2b))) (q (q (w 0x369e01489e89b3b 0x6346ce4da99862 0x367617c841f053e 0x36726d6c18d053d) (w 0xa440f088e511d2 0x158c472c0870a52 0x23a441587ac91d3 0x271c04382f90bbe)) (q (w 0x1eaa474cbd70c62 0x23a440c85df16f2 0x23a60438bd70c62 0x1e7a4e3c5df17ad) (w 0x23a44e38bd79056 0x21c47c808705f2 0x239e18f88e691d3 0x21c4e38b970f55))))) (q (q (q (q (w 0x44437148e991d2 0x6040ad49c7821a 0x126c244865e9b3b 0x14be29784349b5f) (w 0x1dac20c8b8f0e1d 0x148c28e8bd309ce 0x36d60bc8db388ce 0x234c240849f0e5e)) (q (w 0x23a4225842d0fda 0x21c042881505f2 0x21440a808711f2 0x2d726ddc5df1b6f) (w 0x13e40434b5d89e2 0x36f6096815489f3 0xdac0198c0f006e 0x2e3c37e87b10832))) (q (q (w 0x1eb427881790a3e 0x256447284810e3a 0x20ac3d0856311a6 0xbe46db88e9085a) (w 0x1ec66dd84f9010e 0x23962ef88330f55 0x36dc04380dd0f62 0xbe447c8bd68f63)) (q (w 0x1ec66dd87b1010e 0x21c3d880dd11c9 0x19c462247b19b6e 0x23a61b88d9091cb) (w 0x10c25ebcb61010d 0x5fc62383a50412 0x107c5eb8109089e 0x21c06884d909b6)))) (q (q (q (w 0x10cc1a786c082ff 0x107c0bf8bd7886a 0x136426d87b10c06 0x19bc19181ce82ff) (w 0x87a6c8c2b90576 0x200a6dbc28104fe 0x5fc3d4899d0bd2 0x1fb43178817083e)) (q (w 0x36a20bfc0850f62 0x2f1414f8289093a 0x37409982f71276 0x136c043841f02fe) (w 0x1fb4317881709b2 0x2f20bfc0850f62 0x107c63a4bc58c8e 0x3740bf8da981fe))) (q (q (w 0x205c26c84db010e 0x2143d887ed0c5e 0xa7c6dc834682ff 0x272c1d282f70cda) (w 0x421a8433077e 0x136c26c84f902fe 0x107c3f6862f102e 0x1ec406e860303c2)) (q (w 0x20b20bfc087010a 0x135440b80871ae6 0x36a20bfc08502fe 0x9dc1a34d738206) (w 0x36e62f487a89b53 0x349e20f80dd1a4d 0x30720bfc08702fe 0x35a26ddc31f0646)))))) (q (q (q (q (q (w 0x13046d84d69863e 0x36fe174815a9b63 0x36d26e0c467110d 0x1dac2c7861905d2) (w 0x10b46e084ef09ce 0x13e43fc817f0896 0x2143f687b10982 0x2e3c0bd870e9b6b)) (q (w 0x8414f4db39b66 0x112c2168db29b83 0x36ce39787ed05ee 0x107c6d984810865) (w 0x36d404380dd02fe 0x135446d417f810a 0x1ea40bf8d271b67 0x21c5cb8087010a))) (q (q (w 0x1eb2693c5df02ff 0x102c3604db58bbe 0x371613e89a89b87 0x2ee407f810318e9) (w 0x151417b8dac98eb 0x10d4219834d1396 0x1e8c2b084f90f42 0x136c301841f1a4e)) (q (w 0x1ec40bf8d8309b2 0x136c26c8c75010e 0x304a27ccd83083e 0x107c27c881b1a4e) (w 0x30a227ccc8d02fe 0x1586190832704ee 0x309c27c8b97010d 0x13e60438b9702fe)))) (q (q (q (w 0x24723d8c1931061 0x6dc2a24831820a 0x71441841b78a82 0x272e2f487549063) (w 0x23a2609c909043d 0xc844bd48e9837a 0x3612311c6270c46 0x130442c43318662)) (q (w 0x31d60bc852292f7 0x304a693c6471b1d 0x304e30b8591065e 0x360e2c784c90c21) (w 0x26426c2c3bd0dbd 0xddc476499189aa 0x371e2ec877e9b5b 0x206a6e4c3cb0f31))) (q (q (w 0x37446b4dcb883e 0x18c0e381ea9b9b 0xc5e17083169b9f 0x18426e8cdcd1b8d) (w 0x13646b94dc99b92 0x2ee419a83969ba7 0x18842e3433580e2 0x13646b98bb89bab)) (q (w 0x176c3ba881b09b6 0x37346b9c777083e 0x363a6e6c0dd1ba2 0x37341384dd184de) (w 0x37662608d969baf 0x1ee43c6878f0669 0x376e2008b7e866b 0x1e3440d84d90669))))) (q (q (q (q (w 0x1d9c6eb83ef0bb6 0x1bba19ac41f1b9a 0x63c14c46ef8b3e 0x375e2f088169b9b) (w 0xcd46eec8d70ef5 0x377e19a879301ba 0x28ba6f0c18f0d01 0x117c64240338066)) (q (w 0x26627d8098945f 0x76a642c17919ad 0x15bc62f41db82f2 0x33162b78cc498bf) (w 0x225a377c5710ddd 0xc4bb48978392 0x227e189889e92ef 0xdb243bc31310ed))) (q (q (w 0xf442fa853d167a 0x12e430884650882 0x5dc52845f58c66 0x335e2b98d4294a3) (w 0x1eb2609c89b1825 0x177c2ec877f16d6 0x378e0c588889a87 0x1e8c40d8dd31339)) (q (w 0x177c3d283ef0bb6 0x176c3ff4dd3883e 0x374e5b58dd29bcb 0x63464e839303d9) (w 0xd342a085450af6 0x36142e34de784f2 0x37a62ef87689b0b 0x350e6a18dd31ae5)))) (q (q (q (w 0x13e26b9c5d90fe1 0x1b40904dd38fea 0x37b62ef87a49bd7 0x2e5c6a64def89f2) (w 0x374a6f7cd431bde 0x37bc21688f319ea 0x16cc3b54cf59a86 0x2ce62738b389a87)) (q (w 0x1b126e9c22d0b85 0x3772362c32f134a 0x33d667a880902fe 0x16ba6eec09102e5) (w 0x64c14e41ef83de 0x37c617b872e9bdf 0x37ce3d687a51321 0x1dfa035c06b023d))) (q (q (w 0x37cc082868b124a 0x12045714df38bbe 0xc4c06387e51392 0x3dc2058cf29393) (w 0x27242ae80f79bce 0x136438287e702ee 0x4144108b651372 0x1dc43f8879f00e2)) (q (w 0x177c6f987e910a6 0x33d2429ccf5066a 0x1fb440b88091322 0x35c38b485390a6) (w 0x27262ec88529373 0x1794571c2cf054d 0x33d406387530626 0x214e4e488531bbe)))))))) (q (q (q (q (q (q (q (w 0x344c4e4c5df12c1 0x33d40638853066a 0xe942058a469bcf 0x3684410839d09b2) (w 0x414395872707de 0x31c689841f01ae 0x37ce06b8718948f 0x254c0638d13148e)) (q (w 0x33d40638d131bce 0x2722523c33510a6 0x105c28f49c99696 0x208426c80f69bcf) (w 0x1c44ce87290aba 0x107c06b81050e56 0x27245a589531be6 0x291c19a885319ea))) (q (q (w 0x2aac5fd40f78bb2 0xcd60bc83130982 0x377c4298cf5018e 0x157607b8cf50ea6) (w 0x200a410cbab05c9 0xcbc2f481751952 0x254571875d058a 0x4a409587bd043e)) (q (w 0x6cc0da817902ae 0x1d4c26083130556 0x1d7467a80c7083e 0x377c07b88530aba) (w 0x1576396883481ef 0x33d406e8d4d01ed 0x1ffc5de87f490a7 0x23cc2ed84f90ae2)))) (q (q (q (w 0x13e607b8853085a 0x214e13b826f0d05 0x3da479c889054d 0x3de27c880902fe) (w 0x3da0bfc3c706d5 0x44437440f7810a 0x272620f8af089f3 0x21b4090838f1121)) (q (w 0x222430a486d883e 0x81c1758c3a9123 0x2b8e07d8b60948f 0xd12578c2890539) (w 0xbac17a8aaf017a 0x2d2c02f8c549697 0x2bc443d8a750242 0x46a02fc4d5032a))) (q (q (w 0x6743a14b4b81fe 0x114a5d5c2df053e 0x1040e84bfb8206 0x19e433788a103da) (w 0xbac17a8345064e 0x74613c819510f6 0x1e4a43dc4170a35 0x3a44314c558bb6)) (q (w 0x1e0e3c1861090c7 0x33d61a08dd10689 0x235c3b34d4d817a 0x377e193835e9ba3) (w 0x56a6fac1931a15 0x2a26fbc07d01de 0x576096815d181e 0x37e6277809302e9))))) (q (q (q (q (w 0x24c0ba83f3015d 0x163c1b185469bf7 0x8ac11085c89bfb 0x3806137820c9bff) (w 0x2eaa701c257043d 0x102c2e04e0584de 0x5e40778d6e9c0f 0x99c57d4d6f8972)) (q (w 0x2f257dc3470242 0x6bc4914e0984ee 0x12e426087209c17 0x14d41e08c0c9c1b) (w 0xa4c417835f0a72 0x27da149c5cf0ba6 0x16946ba8c2b180a 0x2b8463388d10cfa))) (q (q (w 0x3fc16f82eb0526 0x381419f42938206 0x572149c1030526 0xd120aec07d02f2) (w 0xeb617682fb075a 0x20be17682fb0d01 0x27de1a08e09068d 0x15fc1a8840b0789)) (q (w 0xe942bf8e06878b 0xd644284e05980a 0x3812428c19d15c2 0x66432587430b4a) (w 0x2b8614d829f0512 0x1eec2128beb0d61 0xf1c1b64e0588a6 0x382601185389c0f)))) (q (q (q (w 0x35344fb82051b1d 0x19c707c6471a9b 0x40c07f87a50242 0x1e0408d85e10f5a) (w 0x102c09e4e118bd2 0x384e22784d90d5a 0xa6a70ac0731a79 0x31b46404e17850e)) (q (w 0x15b40828c090b36 0x20cc708456d820a 0x109c695867898db 0xb540e78c190cde) (w 0x92401087eb044e 0x312415d8bdd0f5e 0x38460828285049e 0x1c7a0c3c8e9030d))) (q (q (w 0x2dd42cb4e1981d2 0x9fc10f8ba90256 0x3a44974ba98502 0x386e20b8b9a925f) (w 0x356617a8d59053d 0x1da270ec5e90e39 0x31dc0f64e1f8bd2 0x4c00b834898ef)) (q (w 0x38861b38363076a 0x383a566cacd088d 0x388e06580d90206 0x353408f80610c8d) (w 0x2a941c985c09c4b 0x35342b785710fea 0x388c08f80610c8e 0x3892713c0cb01b2)))))) (q (q (q (q (q (w 0x388c712c0cb01b2 0x38a663685e90f4a 0x1b62715c69b06c1 0x55c0ad807d0252) (w 0x26b607d89ac9c5b 0x38a671485e90f01 0x2402688c1031a21 0x41443c4e2f898e)) (q (w 0x9c012853690f3 0xa2c60c878b198a 0xd7c26c855f0ba6 0xde415c82bd1432) (w 0x320441c856d07de 0x41419288370a96 0x22cc3b3453783c2 0x31b45bc83250a6e))) (q (q (w 0xc8455745379c52 0x38a62f287649073 0x17a4718c5e10f59 0x1c7271ac5371c67) (w 0x17843994e379b0e 0x1c40308c189c73 0x312415d8323023e 0xa1408280cb01b2)) (q (w 0x31b671a8c6d0a96 0x5a4a7c251129d 0x9e463b4e35825e 0x17643e94e3b80e2) (w 0x14dc2f087969c7b 0x130c6b1453798da 0x8ac36f4c6d8962 0x390621284529c7f)))) (q (q (q (w 0x161c6514e4389b2 0x351c20585c90b8e 0x109c6394ca38d62 0x34fe0bb8d3e98e7) (w 0x30442838a2114dd 0x9e413e86f894df 0x10943dd8ca29c8b 0x23405447bb88a6)) (q (w 0x4260848a489c8f 0x18524b8c57b12e1 0x207617482f7103a 0xaea524c4b10881) (w 0x2cea724c285038a 0x102409e4e4b820a 0xa8e2e882a2827b 0x37ec0b6847d02e9))) (q (q (w 0xcdc5d8447d8122 0x37ee06a81209763 0x2f3e3d08bcf0ff9 0x26da2f7c5ef139d) (w 0x130c61749cf838a 0x3543d74e4d8962 0x3643f586469c9f 0x306415d4e518196)) (q (w 0xd3429985d30a4a 0x34c06487eb088e 0x41408d811f018e 0x39565d8862a9ca7) (w 0xc8c18f8e510d01 0x3124330811b023e 0x2482728c285020a 0x395e0e28921820a))))) (q (q (q (q (w 0x39660e283771241 0x2e8458c84251861 0x24cc3d74c31933a 0x257c18e8d7a9267) (w 0x396e0828d7b9902 0x310418b85b90c55 0x31062f087e6862f 0x329272ec2a10c29)) (q (w 0x12e472e4e5f84f2 0x372625c8dc89cbb 0x18524dfc9bf1491 0x133422b4e618972) (w 0x1cca72dc1051cb6 0x318417482f71462 0x30ca630c2850efe 0x125c2844e63905e))) (q (q (w 0x9a41a244098812 0x398e73183231ccb 0x235c08f80d318cd 0xd1a733c3a500e2) (w 0x78c5324e69905e 0x28ec5a58cf083c7 0x33c65578e689697 0x33c45a5cd111695)) (q (w 0xc9c7324cf194ee 0x39a61bb88de9ccb 0x78e4d7859d03c5 0x179432f831f0ed1) (w 0x1ddc3bf8277081a 0x9442e14e6b848a 0x39be36f865f1cdb 0x2342738c5e10e51)))) (q (q (q (w 0x173440d4e738192 0x2b6c39d4e7592d6 0x1204526861095b7 0x18ac735859b0a12) (w 0x22a426684d3099e 0x1dfc1a38341063a 0xba443e8c8d05d2 0x39de43286149cd7)) (q (w 0x39da73cc2510419 0x28043b84e6b9cd6 0x14dc3f34e779cd6 0x39f62668e749cf7) (w 0x166c5a3c31d168d 0x9e417b85c3067e 0x3934309857b0ee2 0x1fc430a84c70e4a))) (q (q (w 0x8e273fce6b1cee 0x39dc2f685e5059e 0xcfa740ce6b0f12 0x840d14b47968e) (w 0x31a433e81e70cd2 0xbb462085a1038a 0x17943cf8b4705f6 0x9e43f485c30b36)) (q (w 0x1dc473f8e810a52 0x1c9472686130af6 0x39dc3f88615098e 0x26bc73d4b479cd6) (w 0x1dc413c8b470af6 0xd1c5a5882e9c9b 0x2d1c13c87e91cca 0x18625a3ce6b0ee2))))))) (q (q (q (q (q (q (w 0x1c942638a811c9a 0x186673b8e6b168e 0x35a25a3c3c70835 0x2d2e1a3834104ee) (w 0xba4417894f0c2d 0x4e24a7c347068a 0x760698121003a 0xba4356840d10b5)) (q (w 0x194209cc347129e 0x39ae3bb8e4d9ca2 0x29cc02182a308a9 0x67c08d811f018e) (w 0x19a416e801d18ce 0x125c62283a50cbe 0x1ea73bc4cf09a6 0x1ee16e813f003a))) (q (q (w 0x10344fa865f0ca6 0xd047358e770a12 0x20bc26784d30eee 0x180c09c826f04ee) (w 0x102426986ad082a 0x17b431b88a9099e 0x4fe3bb84ff0c32 0xd1417d8d690ca1)) (q (w 0xd02735c777068e 0x9dc32f882f00f6 0x1204735807b84de 0x1ab41d28653027e) (w 0x102445484d3099e 0x18642f68637082a 0x4fe3b9877709fe 0x194e26380f11ae1)))) (q (q (q (w 0x5dc3298e4d0ecd 0x1c6431b84150df2 0x17b43b98777027e 0x12a209fc4ff0c32) (w 0x2aac5a444a99836 0x1946334aab898e 0x393603289fa9ae3 0x211a735c0651255)) (q (w 0x204273bc59f06fa 0x319c4924a7594ea 0x30447268403074a 0x34242828507090e) (w 0x39fe21384549cf7 0x133c2698d091ccd 0x399e09f84091cf6 0x1e5a73dc4030a0d))) (q (q (w 0x3a060c681951566 0x134c741c4a9115d 0x133c733813f1a12 0x399e30180f71152) (w 0x4e624084870271 0x103464e83c30a11 0xd8209fc13f1cce 0x103c45c839500d2)) (q (w 0x16bc10286de9ccf 0x1b9473383771ac2 0x15c434386890d36 0x326a372c40f17fe) (w 0x26842e481ed069a 0x1a6a037c27b00de 0x362c22b469b8c76 0x268640d83770ba2))))) (q (q (q (q (w 0x358626784870a09 0x1a0c733c6df1cd9 0x101c1a282fb05da 0x141c13c887d13ea) (w 0x399c4174e6d9822 0x10c5394e6785f6 0x319c08d811f08ae 0x197c1a082dd003a)) (q (w 0x253c1378277105e 0x180c3bb89f50d5a 0x141424084091ac2 0x39b200ec507080e) (w 0x3584301801d1a12 0x20bc5a58768803b 0x142409c826f0bca 0x4e620487770d5a))) (q (q (w 0x1a1c32786ad00f5 0x399c1a2407b8812 0x4e4280807b068e 0x102430187770d5a) (w 0x7426986e5082a 0x358420486370c36 0x18642f680f70c06 0x7609f852909fe)) (q (w 0xe541bb85e10ee9 0x22bc20784a9077e 0x112c3018777126a 0x133c269801d01ee) (w 0x7145f7401d9152 0x1bb419681e70b86 0x814113822d0d2e 0xb5473789f50d5a)))) (q (q (q (w 0xd14174885b081a 0x7413c8d0910fa 0x22a426a84d3099e 0x7609f85290c06) (w 0x141c282848713e9 0x2d2c441882e80f7 0x381209fc6ad0273 0x41c3ee420586e6)) (q (w 0x15c45de87fe820f 0xcb64178b4a85bb 0xe641ca802306c1 0x33ac4728bde880f) (w 0x26dc29285a10732 0x10562078377177a 0xefc203869d1889 0x39fa243c509072a))) (q (q (w 0xd4462288d1020e 0xddc400839506b2 0x1e603c815a8c9f 0xd0234bc409027d) (w 0xddc72d46e585ee 0x17041e184a88fbb 0x364065864a929f 0x141c1c8845697df)) (q (w 0x23442048c451ac3 0x28da733c01f0192 0x193c2434e6d88d2 0x10945ec464f86ee) (w 0x2f66283850508a6 0x257c2b8840f0c9d 0x18ec35e8bd906ee 0x32c19187eb1832)))))) (q (q (q (q (q (w 0x312408f82bb01b2 0x3dc30181050236 0x392c142801d03c2 0x2f662078a548c9f) (w 0x14dc3dc4e6f9cce 0x15447384e7f88aa 0x253e4a785089d0b 0x39b43958e85081e)) (q (w 0x109c5f684551cfe 0x134c2678e6f0cae 0x47c3f5801f1ac2 0x112c30181050236) (w 0x193c27f85ed01ee 0x363c34c83468c9f 0xc8c3238c191602 0x312406582bb148e))) (q (q (w 0x1a6608282851ca2 0x1a643cb86371501 0x1fac00f8e670e66 0x46c43c811f1022) (w 0x13fc2f6864f020a 0x121a327c01d03c2 0x10562078377082a 0x121e2e8844d0aa5)) (q (w 0x21da34cca4d0a81 0x109c32b4bed8586 0x115c00f80431cce 0x358608f811b08a6) (w 0x3826495819d1c11 0x78432784151151 0x2eda733c0f7003a 0x399e73385710ae6)))) (q (q (q (w 0x135473382db0f45 0xb6e32785371152 0xc744348de30581 0x378e16182e90682) (w 0x185c2bd8a2714c9 0x13e608684f89cdf 0x1e8a73fc32f1895 0x22a426a8e671c62)) (q (w 0x378c30a464f8c9e 0x18dc53a8d6101f6 0x3dc28284810bca 0x193c14884ff0bda) (w 0xc1a00ec01d05b6 0x399c327801d09aa 0xb6e6258d9e803b 0x74c0ec8a8d11e5))) (q (q (w 0xa7a327cbc30586 0x29d63cb80d505ee 0xa7c14481031845 0x35414d811b1ab2) (w 0x37040904a8d85ee 0xbdc06a8a8d1847 0x2d8463087fc951b 0x1da41bb81051cb6)) (q (w 0xc946404c618eea 0x1dd43b48d6186ee 0x37061748b0a9b3f 0x20e26f1c0c711ad) (w 0x4841a083471476 0x27ac3258c829073 0xb7467083591606 0xee429289b5136e))))) (q (q (q (q (w 0xd84081869a85bb 0xb743938e4d023e 0x2e8473488c50772 0x353a16ec37700e2) (w 0x26d63f387e5139e 0x634224860f0a91 0x39a423481ed069a 0x18dc4da80711bc6)) (q (w 0x1f9c30c877104f2 0x17b42b4801d0896 0xe9406f81b68c1f 0x2edc2ac8573038e) (w 0x23141a683b907de 0x30141bb8e691742 0x179463040df8b3a 0x1d9c3b98cbf0efe))) (q (q (w 0x32fc0ca8d36836f 0xa432586a106c2 0x9e40f581ed038e 0x2e8473488c50772) (w 0x3dc1bb8e5900e2 0x396c3b441b7836e 0x32fc3bf86198bca 0x21f24dac77306ee)) (q (w 0x33841ac89eb05da 0x39a471b8d41136e 0xb7472c80711742 0x26d468482dd81ee) (w 0x8720dbc1b71502 0x257c2ac85cb01f6 0x1dfc6cf859d176e 0x333a10ec3770c32)))) (q (q (q (w 0x7b469b81c70326 0xee413c80df12b6 0x39640388e69118a 0x3dc1bb8ba1043a) (w 0x17b416885290ad2 0x269444840df836e 0x3ec0bd8835063a 0x257c26686f90b96)) (q (w 0x167473a8b7b176e 0x12e439b86190efe 0x319c350421d86ee 0x393408f83610c33) (w 0x7b46028e3e934b 0x9e4202859d135e 0x23141dc89a51c6e 0x87472c80711cd2))) (q (q (w 0x14a407b860306ee 0x183c0db80df1502 0x1dcc51e877e81bf 0xb7474081ec836f) (w 0x9e468487fd00e2 0x37c3178377036e 0x8ac652421d8c1e 0x2dfc60283bd0dbe)) (q (w 0x167465f83ef135e 0xddc0db8279043a 0x183c06f862f0c06 0x171c1de8688836f) (w 0x73413b866f135e 0xc8419383251852 0x30142e58045106a 0x16745db895f0ab2))))))))) (q (q (q (q (q (q (q (q (w 0xddc3bb877f07de 0x71c0148cce843b 0x23144ad81ed0816 0xddc5d080711cd2) (w 0x3dc10e82dd84f2 0x37c0db85290c5e 0x275c42c40df8c1e 0x9e425c8807036f)) (q (w 0x33c4709882e843b 0xfbc1a38e65023e 0x344a36fc07104f2 0x1e3436f872901e2) (w 0x87403881ed032a 0x1dd413c87ff0fe6 0x6da10ec60f01be 0x33ca0dbc2790972))) (q (q (w 0x1eea36fcc9d162a 0xc9c1608c0d01f6 0xd141f7831d0642 0x64c0c78b790f46) (w 0x9e43ff82d10f1a 0x163c2a442d18eea 0x13bc2738e211aee 0x355451d882e8f77)) (q (w 0x269446b83471cca 0x102c1688ab30e52 0x7b40de818d0dbe 0x6dc403807112b6) (w 0x1ffc13c821d0a52 0x15a430780df0eea 0x203a06fc5ed01ee 0x187c158421d8ba6)))) (q (q (q (w 0xe9c18b42b19812 0x2ecc278879902f2 0x12e431788590f06 0xc5e11089ae85a3) (w 0x183e43480eb11e5 0x2f0c6258d570dea 0x1a1230fc74d0586 0x1d3430f86858666)) (q (w 0x1b7e714873e8c3f 0xa6a37ac0671581 0x19e431f82f501b2 0x268408185d50cde) (w 0x1e665d089971036 0x25cc423837f183d 0x40c1bf845690d3 0x26d62138be09343))) (q (q (w 0x1fc43f48e511a9d 0x46c51d832c9583 0xc4c0788e6e962b 0x200458a4be1898e) (w 0x1c946a78c1f820a 0x203c560878917c2 0x743f887e90a4a 0x1e245f087249583)) (q (w 0x149468c8c49183e 0xd02630c01d0fd2 0x32e2641c6471b1e 0x354265cc3771742) (w 0x2b06560801d18c2 0xa4472882d11021 0x18bc3ee4c619582 0x307c5f08732999f))))) (q (q (q (q (w 0x318466788110f2e 0x2f86292880f1582 0x32e2630c29105a1 0x2fac5f24ccf8a4a) (w 0xdfc4d08455084a 0x333a678c01d0206 0x39dc6308cf11c12 0x2b045f0852503c2)) (q (w 0x5ec4a14c6181be 0xba42f28bb3068e 0x1ba24a1c4b910b2 0x2f0c62584f90c1e) (w 0x250c3d687970586 0xc745f086df18c2 0x21a2307c0df1582 0x32c06c89930b36))) (q (q (w 0x226c5d581d304fe 0x29a434c1e105d2 0x1cc0468a511542 0x24bc5a48ba90dd2) (w 0x5f43b284b91ade 0x226c12088689287 0x1d944088cf11286 0x1c4c73b8c490f5a)) (q (w 0xb4437287331016 0x183c06f8ac10522 0x12e45c2885890d3 0x2a8673f86e89287) (w 0x2e4c34a80eb034a 0xb0c5e1834105d2 0x250c3b287ad0f2e 0x2b0430788691956)))) (q (q (q (w 0x24cc6a0460f81be 0x12e43fe885905d2 0x1e82434c01d0fca 0x17943938241183e) (w 0x21a43c58a811122 0x216411d859707a2 0x1ff425c8b8d0c5e 0x183c3f287510fea)) (q (w 0x30a44d14597803a 0x35843fa834704ee 0xba419383210b3a 0x843a1460f83c2) (w 0xcec13b829f0242 0x2d24063857b135e 0x1fd430783271556 0x784546872702f2))) (q (q (w 0x37c2cb8cbf0fca 0xdfc4af460f803a 0x183c64448698206 0x183e2cb859d10d2) (w 0x193c34282db0581 0x183c3c58ad31786 0x358465f87510f42 0xb6e06f81e10b2e)) (q (w 0x165e4af82b50ab1 0x9dc3448587135d 0x1140e68c290cde 0xddc1f7895f0ab2) (w 0xc9c190859d180a 0x183e2ce8bb70ae6 0x2f8c220840b09f9 0x11a44af842507d6)))))) (q (q (q (q (q (w 0x112c1bb899d132e 0x4146b087e90bda 0x14a45468725098e 0x353c27ec01d03c2) (w 0x183c645464f803a 0x193c3f881e10c1f 0x1c9227ec01d09fa 0x24840e48b15146e)) (q (w 0x743f481051002 0x112c2f6846906ee 0x13f43c485e50f3e 0x187c3cf464f803a) (w 0x1e2432787f11ac2 0x115a27ec01d09fa 0x414640895f0c42 0x10941f58d988c3f))) (q (q (w 0x2cdc4cb895f01b2 0xddc08288331002 0x16cc35b464f9742 0x36c42788e5509ea) (w 0x1794317873f0e3a 0x2a3425c8b8d0b1e 0x32a436246858a52 0x2edc38980fb0ba2)) (q (w 0x1d941bb8b7b12be 0x22461438a468d6f 0xa040408315047d 0x1adc38981a90b22) (w 0x19cc5ef46b796f6 0x137c20586cb0732 0x1744212855717c6 0x19ce1bb8997133a)))) (q (q (q (w 0x9f403684130135 0x1b140ba87130116 0x304a045c765065e 0x1e64266808b041e) (w 0x19cc07d81031122 0x5e435b85a10b3e 0x1a1440887650f5a 0x745d0864f1c6e)) (q (w 0x14a454684fd0972 0x22e16d80df03c2 0x26e1a98067072d 0x26ba327cb790c1d) (w 0x4ee13b82f50276 0x37c0f0864f0115 0x1b1c04d863e8117 0x15c41f584df17c6))) (q (q (w 0x2cdc4af8457084a 0x2e841bb81051002 0x16842cf86728137 0x193e1bb895f0ae2) (w 0x19d431f8a3b1235 0x9241a246738cde 0x1a1633981cd04de 0x38dc5f68d230f59)) (q (w 0xc7436f87408d6f 0x1aec16182e90682 0x13c44c18e548dbf 0x1cfc3d686850c5e) (w 0x3ec08186b70dbe 0x2e8404d8d370c9e 0x12e40f0801d06ee 0x358430744fd89fa))))) (q (q (q (q (w 0xb6c0f0808b09fa 0xb443f3408b81be 0x201c148801d0116 0x90472942d18116) (w 0x31fc2f288890f46 0x21642bd82d10f1a 0x180c4038b8d0c5e 0x12e43aa80df03c2)) (q (w 0x22c3f9801d0fce 0xb6e0818baa85a3 0x35417b8b3b064e 0x1ffc71344fd8dca) (w 0x2b82327c08b05a2 0x193c428811d00c2 0x1fcc16887ff07de 0x133436246858116))) (q (q (w 0x21443848e0514a2 0x1bcc088864f1bd6 0x1a141748d6f125e 0xfbc0bc84b90eaa) (w 0x1e8c3ff84fd0e52 0x37c00e87e716f2 0x13f604587f305a2 0xa4c16f88511789)) (q (w 0x13f408180ff1c46 0x22c3f982d10ffe 0x4dc09a83c48527 0x234426c89f70d62) (w 0x3240308e050c8e 0x4d608d811f003e 0x3c409bc1791555 0xfbc09a87290626)))) (q (q (q (w 0x1bca1e2c7f30ffe 0x1a5407581a51cfe 0xb0c5e4888911e6 0x3ec08287a31786) (w 0x1e341e284fd8eaa 0x1f9c06f82d10526 0x35da149c01d0116 0x13d4315851f07ea)) (q (w 0x1d542788bb102f2 0x78454687290c5e 0x2e342c780df0a52 0x22c3f384b90526) (w 0x324c58a42d1803a 0x1e8c1208105078b 0x1e3463f85e51112 0x201c317885905a2))) (q (q (w 0x12e43aa87ff0c06 0xb46045801d0fce 0x16d21fac7ff1c49 0x9fc5e88265082e) (w 0x193e0e983330122 0x474384805d1826 0x12e43aa83f51bd6 0x1eea1fac1790c36)) (q (w 0x2f2436281fb03ea 0x5e43aa820f0c9e 0x388c6f587091826 0x1d543ff83f501f6) (w 0x1ca43d1861b0972 0x37c0f08a8d16f2 0xa4c294801d0fce 0xd7a0fac08b05a2))))))) (q (q (q (q (q (q (w 0x1e8c1928b15106e 0x47c0638061172a 0x1ca21fac7ff0236 0x6b427e83f51566) (w 0xa4c16881f50f1a 0x35da045c08b01be 0xc8455d40df89ce 0x816102845683eb)) (q (w 0x2c52149c5370115 0x41408f88830fd6 0xfd600e87e905a3 0xfd427ec5e90f3d) (w 0x39b21fac01d0116 0xfd439285ed0896 0x15b200ec01d0526 0x40c08f43f5864a))) (q (q (w 0x17843bf464f9072 0x2a443238c328d0b 0x38e408d80c901a6 0x397a342c6851a12) (w 0xab43bf86b7831a 0x12e434282e910b2 0x4141fa868590ee 0xa4c04582af059e)) (q (w 0x1b7e2f6856b003a 0x7b23a0cd2d0ed1 0x9e403889d7144e 0x1d0636f82930e82) (w 0x1e6651d891b0c8d 0x20bc3ddc3270f65 0x40c07f879913ee 0xfbc6898719026a)))) (q (q (q (w 0x1c7241cc7770ee6 0xc4c03885e90c9e 0xaaa327cd0905d2 0x1d0441c864f0d6e) (w 0x74149808b0dbe 0x31c4198e1e8c9f 0x193c36fc0c711ae 0x17a439f464f8116)) (q (w 0x20441e287328e7f 0xc8c2f083c5820a 0xba418983410e83 0xf143a087b29073) (w 0x22c41c8859026e 0x1d06149801d0972 0x19bc5b782770cf1 0x9340fb81cf05d2))) (q (q (w 0x3024024828b0ae2 0xc9464082bd0572 0x152c082874107ea 0x193c0f082930116) (w 0x1d0607f879883ef 0xfbc09a89f70206 0x20e63d287a10e3a 0x214617483130bd2)) (q (w 0x1e6441780bd0f65 0xbec09a810301fe 0xfbc09b88390e3a 0x21445c987a50f42) (w 0x7404581f71c66 0x1eb209ac64f0526 0x1d0441741378bd2 0x20e401e81f78236))))) (q (q (q (q (w 0x17a43d286f10e3a 0x1e64340464f864e 0xbec13785e90f4a 0xd041a2810301fe) (w 0x38740fac11b03ea 0x3c44198e330c9e 0x4d406380eb01e6 0xaaa09ac2930116)) (q (w 0x1a12327c6170a7e 0xabc16781051616 0x74149808b0bda 0xabc16782a705d2) (w 0x387a342c2930bda 0x1d06342808b1402 0x63472f8e1f0115 0xa4c34287410556))) (q (q (w 0x224a342c08b0dbe 0xfd41e246df84f2 0xf16120855f0626 0x2bec4fb8d0f1475) (w 0xf1438e87a50f5a 0xc2c18988890172 0x6b42af82e705d2 0x12e45ca864f0173)) (q (w 0xa4c6ae801d0bc2 0x7604581350d0a 0x2bea05cc5e90171 0x1eb40fa832703ee) (w 0x1aec5ce871d0f4a 0xd2401e81dd0172 0x7406380eb01e2 0x6b46ae8e0b0bc2)))) (q (q (q (w 0x4d434282930abe 0x17843b2401d8116 0x157c00e873f07ea 0x7604581350d0a) (w 0x1fe43bd89cf1005 0x39d43bf408b803a 0x1dc43ba89350173 0x39643b341358896)) (q (w 0x39643b841f58f1a 0x176404541f78fce 0x1dd449a8bcc8117 0x26dc5e742938896) (w 0x201a173c2af038a 0x7dc14982e716f2 0x21f2045c1f50116 0x19442ec801d103a))) (q (q (w 0x7de2f287a283eb 0x17a0fac08b03e9 0x36b43f988071c76 0x32fc3f8405f826a) (w 0x17c3f387e50527 0x23b43bd405f83ea 0x18b4476813483eb 0x17c00e837703ea)) (q (w 0x201c71d81d083eb 0x1ffc3f987750c5a 0x22c00e81f51006 0x18b4149408b80be) (w 0x22c3f387e50fda 0x9c202fc01d00be 0x1e4c3c4808b991a 0x17d202fc01d00be)))))) (q (q (q (q (q (w 0x12e43bd81d18bde 0xa4e0ca8d2883eb 0x744038801d0ff2 0x7d625c801d03ea) (w 0x1fe4173ccbf102d 0x740fa86330c5e 0x18cc0e841f580be 0x740fa880303a3)) (q (w 0x1e4a0fac05f0972 0x17c25c81f503a2 0x36cc3d4405f803a 0x1dec2078e570a0e) (w 0x7d61bb801d0fda 0x1e7a09ac5d90269 0x4d40388e571172 0x4d61bb81f50bbe))) (q (q (w 0x1e8c0fac105023d 0x7440180710bbe 0x2e2209ac1350eea 0x133438788c502f6) (w 0x179440b8e751352 0xddc72c87a904f2 0x12e400e877b1006 0x39744dd430b826a)) (q (w 0xc2c23285f5078b 0x200a02fc13500be 0x18cc31787f905ce 0x17e00e813500be) (w 0xd0209ac2910a6d 0x176c02f42e7905e 0x17be2ef879e8617 0x18b63bf83250ed1)))) (q (q (q (w 0x17a400e81f50f51 0xc2c00e877b00e2 0x17ac3ed405f80be 0xd5429c430b8f4a) (w 0x178c408464f832a 0x3cc4d346858fb6 0x15cc2b885528e7f 0x1d060df8cf88ae7)) (q (w 0x110a40ec57b1251 0x13bc43d48398956 0x1d044f782ba90a3 0x21ee14280cb01b2) (w 0x14641d583b10839 0x2246256851d02f6 0x17b40bc8895175d 0x337a479ce2f095a))) (q (q (w 0xa6c01f8067050a 0x11fa48dc11b0242 0x12b430a86111232 0x74233491991e6) (w 0x111a499c5ed1122 0x1b409080c7133e 0x24d620084ad0e06 0x1840e98b150f39)) (q (w 0x166c3b7811f04ca 0x170464e80fb04ce 0xd0418e8175068e 0x147c20089350122) (w 0x18442bd861505d2 0x24d625682410fb6 0x24d40bd8b8f0e05 0x18543a5888905d2))))) (q (q (q (q (w 0x24cc3e18723095a 0x1e6a479c8f31232 0x1f4c19289198bd6 0x117c1f683410bc6) (w 0xfb644884ad11e6 0xce2479c17b175d 0x3dc3c3493384c2 0x3dc36c49358f0a)) (q (w 0x3d44dd4943803a 0x7b24c1c45f145e 0x654038892d0486 0x267e1aa8a6c925b) (w 0x273e3a580f70e8d 0x5c1da834912c9 0x10646078b9b0026 0x289e2748b4c9403))) (q (q (w 0x291e26b85a30c51 0x393a27ac4b309e9 0x15f461d4aab8606 0x7c08d4ab38b0a) (w 0x66c29a4abb823e 0xbf41778c0c8337 0x48401f8a669583 0x277a533cb090236)) (q (w 0x161c1e08b0100ce 0x134420785c117fe 0x161e25b84408783 0x1d6a570c3011b99) (w 0xc6a57dcd3b0452 0x12141d242e385c6 0xfc01189dc9613 0x46c09084370866)))) (q (q (q (w 0x1040218556969b 0x2c9253eca7d023e 0x282c1a24b2581e2 0xa2c0208c1c9713) (w 0xae415e8abb023e 0x1ba25d4ca1b1712 0x4825d5c3250bc6 0xd641c9811f150e)) (q (w 0x2ebe2928a7d0a72 0x2ec63ce80f70f35 0xfb2037c41300dd 0x1b842c643ed89ce) (w 0x10344fc4bc38d06 0x2f1617c833e93f3 0x15225e4c5db0f91 0xa6c0c685cf103a))) (q (q (w 0x1f1240ec2f9053e 0x2efa5e6c0f7003a 0x24d2327c64f0ba2 0x273a5e7c787003a) (w 0x1bca4e7c5f50bba 0x10645bb4bd18b3a 0x1094237845097bf 0x8261df820897c3)) (q (w 0x2fb62be85bf080d 0x1372607c3c3186d 0xc9460448499092 0x255e4ab84489827) (w 0x255a60ec1890a85 0xe52298c34d0a62 0x151a4abcb0306ea 0x108c2194b038b1e)))))))) (q (q (q (q (q (q (w 0x318657386f6983f 0x16746288b0d12bd 0x322647e843298ff 0x13824a5c1891295) (w 0x2ffc3638491082a 0x1bcc2dc83dd0d12 0x170439b83c30abe 0x22bc454846f16fe)) (q (w 0x854008800b002a 0x103c294859b0eb2 0x150c4a58598882b 0x16e62f186ea89c3) (w 0x1d9431586391286 0x2c3de859b0c42 0xc742668011002a 0x32a62f187649297))) (q (q (w 0x5400589430dd6 0x1d640914cab8022 0xd346ad865e8247 0x307420a8547063e) (w 0x18e42be862b0ea2 0x48c3b28cab0ec2 0x9dc137857b0786 0xc744a587630b82)) (q (w 0x103c27f87590312 0x22bc454846f099a 0x4400a800b0f7a 0x181452b865e8247) (w 0xd043ac8bdb092a 0xd14137827708de 0x46c6328120882b 0x1a540638d1d1297)))) (q (q (q (w 0x363c417873b0556 0x4400586ad0d62 0x295e17487590312 0x1d9260ec4d71951) (w 0x253c2f185e717a2 0x307452b8497091e 0x10543b089430dd6 0xd1413c826f0e6e)) (q (w 0xd0445488af08de 0x1d64008800b002a 0x17643b24415881e 0x1baa52bc4d5129f) (w 0x5452b8bd18bba 0x10543ae80110016 0xaa220ac40f0a0e 0x1d760c4801113ca))) (q (q (w 0x10540918c8d129d 0x5420a812317a2 0x1382091c0110016 0x2a9a20ac1890422) (w 0x37432744e18652 0xd3c2c188228c9f 0x26e4558873a94af 0x26e60c480c701ba)) (q (w 0x34cc1608cbd0ec9 0x1bc42f482c30de6 0x62c008800b002a 0x2ac62ef86f08317) (w 0x542ed86f3196a 0x1d844a780110016 0xf4c1e380b0929f 0xf2c0584c1d86d6))))) (q (q (q (q (w 0x30742a385990302 0x18cc1e24c1d82fa 0x39f428e43c588ca 0x17740a487650e96) (w 0x2d3c73080f50bb2 0x2c00a85db0de6 0x12e423286330022 0x1d344a789cf078a)) (q (w 0x177c16543c58246 0x1d1c07b8bd0939f 0x4400a800b078a 0x2eac1a043c5929e) (w 0xeb41a0494f8de2 0x19c5d580fd0c8e 0xb0c09086f1007e 0x1d6446b811b0e6e))) (q (q (w 0xf143de89430dd6 0x31c00880150016 0xa440c48adb0556 0x2c00a80110032) (w 0x1bac2f5894e875b 0x4400a800b1286 0xf143de83ad05d2 0xeb600580150022)) (q (w 0xc6a4a7c4ab0a39 0x2f46108821b075a 0x41413c818b0e6d 0xbfc08d834701f6) (w 0x62415580c70032 0x2c1d6876117a2 0x2a3a0c5c011002a 0xc943b24c658312)))) (q (q (q (w 0x1cdc34a85e30de2 0x1d840c488d71302 0x1bac5e88c65075a 0x5400880190316) (w 0x23f44b6418b8016 0x7e460e43ad893e 0x32a20fcc2cf03f6 0x147a0fdc6090bee)) (q (w 0x18d4275817902fe 0x7ec2bd85470bc6 0x1d340c48c890902 0x2c1e286030246) (w 0x62c3a38a450ea2 0xa0c03b8c1c82ff 0x2e3c37b81f9172a 0x10540bf80c71afe))) (q (q (w 0x6241088a450ea2 0x62c091874d042a 0x2c1e286030e8e 0x1bda03bc011002a) (w 0x31c2f581f91bd6 0x84420a8adb0556 0xa44091874d0312 0x2c1e286030316)) (q (w 0x1dc1748011002a 0x2efc2e888d882ff 0xba40c48a8f06aa 0x4400580150dae) (w 0x1de3a3807702fe 0x173423b83e117ad 0x167441a8b1b0b82 0x179c30b86f30af6)))))) (q (q (q (q (q (w 0x4cc3ac86f11756 0x25ec3b289b90982 0x1d1c091874d0ec2 0x17ac008800b002a) (w 0x62c03b87610626 0x5fe25d8b2480ef 0x62c091874d00ee 0xb3c73489ca80ef)) (q (w 0x4400a800b0daa 0xc944608b6e83f3 0x17843aa41fb8bee 0x1bc40fd87650136) (w 0x111c1a681f90586 0x12ec3ae82ab05d2 0x1d8404286d901e2 0x4cc03b874b1286))) (q (q (w 0x48c3a681890316 0x5400583c50f7a 0x20c1da40778022 0x5e425d8df902b6) (w 0x31c36c871709ea 0x20ac5558765063a 0x45c5bc8c490f5e 0x1d8417c844b0de2)) (q (w 0x2c00a80111286 0x2e3c37b85e50317 0x86c108831905f2 0x1dc38f81230e9a) (w 0xf143de89430ec2 0x7e600880150016 0x191c21284d917f5 0x37406a80cb094a)))) (q (q (q (w 0x272a141c6c301b2 0xd3430e8afb0c1e 0x62c15781890a8e 0x1d4410d82110632) (w 0x1bdc3a6857b1316 0xa0c14d85d5171e 0xd742fb86090b06 0x7e43b289270eb2)) (q (w 0x250c3b082f90246 0xf143de80770e3e 0x62e00880150016 0x16e20fcc5e50de1) (w 0x5400580110316 0x105c4808e208423 0x11041a68b270dee 0x321425d845f09d6))) (q (q (w 0x54005818b0dd6 0xa0e091874d0022 0x182218cc86b0a65 0xf162bd81811b7e) (w 0xdac1e98dbf1985 0xba4630436b869a 0x1dc38f8cc3164e 0x105600880150016)) (q (w 0x7ec2dcc5eb0de1 0x1d940c586eb05f2 0x2c03b871f0422 0x1baa307c011002a) (w 0x54005818b0bd6 0x2c0c1da461d8022 0x1d1c07c8df906d6 0x130444a828302f2))))) (q (q (q (q (w 0x202c07d87170dee 0xce41928b610dca 0x8540c4861d0de2 0x1bac091874d0436) (w 0x1c7c10887650316 0x2c307876100ee 0x10520c4c011002a 0x334c3a380f906aa)) (q (w 0x5e46fc83b50832 0x1c5c37b84c1112a 0x2d84372880b01f6 0x8543788339064a) (w 0x1bac091874d0436 0x1c7c10887650316 0x2c307876100ee 0x1b5c2f58011002a))) (q (q (w 0x2c0c586eb0312 0x1b12005c011002a 0xbf46b44011822a 0x133445440779696) (w 0x62613b8dd28247 0xf020c5c5830c0d 0xf9426e865f19d6 0x11dc34085530d9a)) (q (w 0x20d455385cf0b96 0x1bcc2ce8b1b18a2 0x286c13b826f0bce 0x112c3698325068a) (w 0x295a108c5e30dd2 0x8442dc42158936 0x33406d86468423 0xa0e37f8a948437)))) (q (q (w 0x54a1b5c45f0881 0x31c4c743b58102 0x105625d84408783 0x1ba22dcc63116b9) (w 0x1bcc1bb85d91966 0x84455a81050bb6 0x2c1d983a9075e 0x8d44bc460f9562)) (w 0x11ac23d0a8e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(5,163),(6,119860593524869),(8,549710363957796167558135783569),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,139102516093015),(21,7674638256168252850309),(23,66800826099900788803485832),(25,108313439338637),(41,126457663250575),(44,999917878961823879),(47,1139536064345866327),(53,2751643665),(55,15368265745),(59,1819522976048472119),(60,8117414157133615890445),(61,1837526928593764381),(66,8120885333),(67,761166616981053492),(69,1121495269772025908),(76,1148531716178313370),(77,567510184340676663),(79,1026920227353051177),(92,9371702650813008240680),(94,1819524075560099884),(103,88255274419400942389723140),(111,8486515706431924699238),(123,16979255381),(131,1787976884513071108),(132,391843407506776071),(145,1826913),(146,1328620170231005260),(147,103907406004244),(151,999920078253432979),(154,15502860341),(155,139653479907382),(156,222108462800925),(157,572013781082062893),(158,55531847393350),(159,3911115110478942494749),(174,68007870329103000978653317),(191,1013428127954018461),(192,16913375373),(193,1139547610023428253),(194,118761551700173),(195,574473998380395573308752715798),(196,7382474797),(197,68727664771149),(200,2150185509078721687464053985058853),(205,486444291670253573),(207,10773132750418941878276),(208,10773348923201055662084),(209,10773348927599370608644),(216,68916889244796382031904925),(219,1148557008301629481),(220,1026915284316102788),(221,1026919682362613892),(230,10846928735012546469894),(231,10847144907794660253702),(232,9335174022963675234517),(237,9408979012003527106710),(239,262474118076930293647676858374),(241,572016533216993321),(247,311994441502579288907440308268),(248,572017632728367166),(249,563017029469773901),(250,5838921736),(251,140203168415798),(252,1148498178321973302),(253,69827377463351),(257,1040449722765156487),(258,3911164658871674519556),(260,6241755206),(262,38085074311363111413989420),(264,118207298977924),(265,1319612968828518444),(266,8389304397),(268,68727664918605),(269,222656809050118),(270,56629077106735),(271,102266259734690),(276,69827176136751),(279,8389484636),(281,68726859538480),(282,69219120623130597913763988),(284,9445872501801958703285),(286,8744747577974843482260),(293,30239925592079),(295,30240126828564),(300,68725651243067),(301,4564057206446336809721012212007047),(303,8191183131675536392342),(305,9298172442926566744188),(310,56630217932847),(312,136901278285876),(314,4026900497),(321,65894058146397745486602340),(327,14905230450026009223186),(329,55528894308360),(337,8117526740523471757348),(344,314470019054515717622022332438),(347,33539064520742),(351,1139538264442970285),(354,1116993323036344440),(358,77078319276469324007325886),(360,58279955193885),(365,262473816915449601608525209620),(366,463925743039709225),(367,55528894341140),(369,1135011021490192539),(370,76774980719648480066453646),(371,1819512527735078941),(387,12281954406),(388,851279847053607069),(389,7181353014),(395,572016533216534565),(396,77380587498732843107631172),(406,1819512527265316893),(407,105015642783906),(408,140200551743650),(410,9335079445719279706260),(414,55531042127925),(417,463926291117604911),(420,887298196832829572),(421,7342691439533838475398),(430,1819524076835520565),(431,69827176153135),(436,125358554316997),(437,1013430876867567812),(438,125358017388676),(439,125358554259588),(452,126458200178887),(453,563006585048571945),(462,224855832305670),(466,1837526928123871308),(468,923326993851793540),(470,562996686692261908),(471,932334193106534532),(473,986377388634980484),(474,56825896815999337094086801),(480,972894630654484501),(482,623993416771931880021937856634),(487,1026939476591673476),(490,68725651234845),(500,38387453479846891496267846),(502,9445872500154771120212),(503,8523538511),(506,1044962115666501687),(508,628941247698974383220416757902),(515,11953940565911384195142),(516,6510190621),(522,1013428677709955229),(533,14757823148216879308818),(542,537330359618613449152261136518),(572,981897982156013608),(574,42207532655818064223487422742362464392),(579,495452590235639891),(596,307041169708493863709275947036),(624,69826370822199),(630,9408956494009484279928),(634,140202431127709),(636,1144014920800567422),(638,127008626180150),(649,32039854985043497118474284),(659,213861857525859),(661,68727664844845),(662,68725651497020),(663,3726688205987186515988),(664,534854477731978009061391564837),(667,15503622231),(678,549493036112388155),(686,572017632728301606),(688,314468808837239352105508331526),(690,828762948495523990),(691,69825901084731),(694,8560329651539981877303),(697,7181492294),(699,1328620168083259436),(700,68726255222843),(707,1013428677710028996),(710,13429788191944442740780),(715,4058747614811174461495),(716,138554371571884),(727,13503584176538181550126),(730,139654017630414),(731,139654017630382),(732,9408960997608910422173),(738,486432743375577096),(759,136904230830134),(762,1139547610023633080),(775,136898996650116),(780,178676478173188),(783,572013783363928119),(785,38387896242240906133602348),(790,1144014372185038888),(797,213856219611140),(798,436895898602283028),(799,216055242866692),(800,6778789929),(801,136349106503689),(802,1751958533056086060),(803,222652312633348),(804,3318039),(805,224851335888900),(806,486444291267928132),(807,55531041890345),(808,140199007273000),(809,9335079439122209964189),(810,3252501),(811,25389360799403214108672004),(813,3252503),(814,3173083187703512612868),(815,32039854985043497118449708),(816,55528894382125),(817,69826236514351),(818,311993534808183059337116778572),(820,3252517),(822,3350821),(824,3252519),(825,162179911401478),(827,3350823),(828,1769972931565568044),(829,14646976032994075500562),(830,1783483730447679532),(831,68725584339004),(832,1819512527466643500),(833,1842030525603495980),(834,8456593494),(835,1751958535203831884),(836,1769972933713313868),(837,572010484829167638),(838,2515281262856555294755444435763204),(839,307041168527758110209454997532),(840,136353871282296),(841,161085299392611),(843,3911146642273538072605),(844,1044961020785573968),(845,178671847522308),(846,3252549),(847,3318085),(850,3252551),(851,3285319),(852,3318087),(854,1824016129241759820),(855,14647120165776485146642),(856,1783483732595425356),(857,218259904036963),(858,224307217989731),(859,1351721),(860,3187055),(861,1031427681043259561),(864,307041169819187842248950251548),(865,3318109),(866,549700692145365843807141281937),(870,3318111),(871,136351858475049),(873,80273342496875),(874,756685010740740136),(875,1026900988382969956),(876,954843394345042004),(879,8523276329),(881,1134987379439861884),(884,1143994578694602878),(885,963850593599782998),(887,4095641104608263618604),(888,819735405523927094),(889,1035908187637710950),(890,6778568709),(902,2150187974379703077300932383662086),(906,1837528577726980174),(911,810728206269186100),(918,67627347927078),(922,68726255427661),(924,7933059317931674083356),(926,8389484597),(927,1031441425005715589),(928,262460819782225059435908317188),(929,262461424171356899302904479748),(930,9408979013657022890197),(932,110016271317446433922424869),(935,68726255132717),(937,1116978477548609557),(939,59928753053766),(941,262461424171356899304313880582),(943,1024045),(945,7382769712),(949,1117012568181407864),(956,2535563673064669874986708757757996),(961,140754468700333),(968,2535563673064669888497507639869484),(972,222653050929158),(979,8389402701),(983,32989040254996),(984,2576128480483544409433133333757958),(985,507951),(986,8389435409),(987,250093509938992619872183500836),(988,1035926876180766772),(989,1040431),(990,1116972980930379896),(991,1035926878865449012),(992,1144039658134085701),(998,43984693362735),(1006,1153061699252314167),(1013,47832446869511),(1019,2287666511357753499685),(1024,56630687752199),(1029,507921),(1031,56631426015279),(1033,43984559145005),(1037,56631157776466),(1038,8560320682276428357652),(1039,69827377741886),(1040,76774980719650129333895310),(1041,563009333223923780),(1042,69827377741871),(1043,69825297276990),(1044,46733271195701),(1046,5704687638),(1047,1819512527667970077),(1048,463918594066391081),(1049,5838921748),(1050,69827176489022),(1051,67624126308374),(1052,1013430327178862740),(1053,60478508638253),(1054,34088551882774),(1055,50583374045204),(1056,6936791011218812985484),(1057,32988906012701),(1058,3691421725),(1059,60480052568134),(1060,32040076422541273759072332),(1061,118209580613684),(1062,454914145604108324),(1063,1044961021859758229),(1064,8302025743848468381841),(1065,224857241894961),(1066,69827176415287),(1067,335910),(1068,1148557008301686972),(1069,1139514066327961648),(1070,16711139414),(1071,959370087072440467),(1072,1153060607593193629),(1073,1139529467276009619),(1074,1810529),(1075,138554371514557),(1076,60480052453383),(1078,572010484829167636),(1079,69825498669118),(1080,46733808001044),(1081,1148557008301629628),(1082,1153060607928737949),(1083,1139527816062607517),(1084,69825498636343),(1085,982956429866881765612858974229),(1086,491561),(1087,3394583752918373408805),(1088,572025879535558743),(1089,450607),(1090,2150190450259744745562835697844228),(1091,9445872500154973225117),(1092,1139514621721690274),(1093,1117010915222388856),(1094,32989040255012),(1095,68726255222820),(1096,9445872500154973249752),(1097,8523276336),(1098,139102919516317),(1099,56628540219439),(1100,34088551882790),(1101,1139514621251829917),(1102,626464158473250091408106291333),(1103,1139511872942481555),(1104,55528894308390),(1105,1139511872942481541),(1106,69827377856604),(1107,69822679785510),(1108,794718),(1109,68723033915412),(1110,1026920778988101686),(1111,794716),(1112,47832917008422),(1113,507945),(1114,8389042224),(1115,2751774728),(1116,6510133256),(1117,51682885550135),(1118,8389607469),(1119,68727664451629),(1121,8389042217),(1122,5369282601),(1123,6510329873),(1124,55531511914516),(1125,55531511914578),(1126,98966516178965),(1127,8560320664684242878556),(1128,218254266122244),(1129,68725651447861),(1130,68727664844892),(1131,335892),(1132,68726255534148),(1133,136351723798648),(1134,10847144917140509089798),(1135,4698177577),(1136,563000534983155748),(1137,1026920776303419446),(1138,10884056438381826728012),(1139,32039854985043497454067756),(1140,1044962114592628775),(1141,563003834994483255),(1142,6510133289),(1143,46732935602212),(1144,88859848225856477404135430),(1145,633900261816965561004399952017),(1146,563000534983155732),(1147,6641584539998488272936),(1148,68725986992181),(1149,563009333827764284),(1150,68725651431484),(1151,6789217039383924580437),(1152,122060556427421),(1153,436895897662758932),(1154,140204376522854),(1155,46732801359908),(1156,104466222637213),(1157,572008833883758630),(1158,722987208006830026910370938884),(1159,53332622876701),(1160,55531042119757),(1161,3691053063),(1162,1220630),(1163,6715317457704702353462),(1164,118211727753270),(1165,47283026960404),(1166,30240126844950),(1167,118761550749717),(1168,47833453879334),(1169,1044961021926867077),(1170,335894),(1171,69827377725500),(1172,68727664902197),(1173,3556835333),(1174,55528894357545),(1175,8117526762517664342163),(1176,1144002826575265808),(1177,1144045709810942134),(1178,1139528367697461300),(1179,117108525678739),(1180,8117553784115428565140),(1181,46732801359901),(1182,999887088206897294),(1183,38085074455495893823635532),(1184,1135011022027194523),(1185,9334710100518767632471),(1186,4161241129),(1187,69827377741879),(1188,572025878663061559),(1189,26642669588),(1190,68010194893611054185111712),(1191,77379554490088964776173728),(1192,9335065932723052249140),(1193,1144000075715485717),(1194,8389001245),(1195,56631426146372),(1196,562997787881807901),(1197,3221561382),(1198,60480052420678),(1199,495452589698629654),(1200,819740899793092629),(1201,68725315903517),(1202,1139534415213011140),(1203,4697759752),(1204,7674638264415596716168),(1205,69827176489054),(1207,66497856833787026402869393),(1208,125905088127045),(1209,60480052568102),(1210,69827377668125),(1211,10847144930335655264275),(1213,1148557008301424797),(1214,56631157776422),(1215,69825901404198),(1216,8389115933),(1217,76472860093849494552281234),(1218,69827243597894),(1219,69827377872990),(1220,77379554476576516559077533),(1221,68727664844860),(1222,68726255288356),(1224,4685950429614880497685),(1225,8781474434586324025489),(1226,47831507435527),(1227,56631157776406),(1228,68726255484964),(1229,1035944471051493460),(1230,56630687973398),(1231,59380540940373),(1232,56631157776391),(1233,60480052453414),(1234,247614305093047989055162392584),(1235,1031425481885515909),(1236,69825900970001),(1237,30830560059390264262836228),(1238,828762940978290711),(1239,69826236964912),(1240,7248150545),(1241,66497856797758229383905413),(1242,6308945939),(1243,56631627538470),(1245,1139534415280119956),(1246,69827176046639),(1247,633901773269419509667948331221),(1248,69827377872958),(1249,1135007172124975158),(1250,1135033560404377661),(1251,1135007721545826428),(1252,436899747228983351),(1254,98966516506685),(1255,136901614272680),(1256,68726255394893),(1257,120960574455877),(1258,69825297080375),(1259,1548336),(1260,103366442524805),(1261,563009333827960868),(1262,32039670540121858879045636),(1263,6510116872),(1264,6375989296),(1265,572010484829167671),(1266,959366236432547868),(1267,69822679752751),(1268,382843355748802580),(1269,262474420308376188456381071364),(1270,7181475876),(1271,218256749289476),(1272,76472122102460217629556876),(1273,15053020599039849799758),(1274,1837526928593731665),(1275,222109872504892),(1276,60479918317645),(1277,1946222597),(1278,495452590638030889),(1279,30239791325192),(1280,626465669999504546960073957460),(1281,876592),(1282,906210194015744717419274641447),(1283,118207835963539),(1284,118209647976595),(1285,30239858483222),(1286,9150287691929185353813),(1287,6510116881),(1288,68725181653069),(1289,9150598490336890331256),(1290,563005484933226573),(1291,8389361723),(1292,47832917008403),(1293,4161200147),(1294,4501496501875354673202),(1295,53332421550148),(1296,69825498669085),(1297,69825498669141),(1298,391851654649405462),(1299,77379554463065167384281233),(1300,34638307655721),(1301,8191322747111268819079),(1302,6510256205),(1303,1139534415213011077),(1304,1153060607123488925),(1305,136353871233126),(1306,990910679572979869),(1307,1139529467276206237),(1308,16979337264),(1309,222653050953734),(1310,69825901404230),(1311,6510313551),(1312,15053020599040051159118),(1313,56631425687559),(1314,68726255427644),(1315,69825498570814),(1316,1139531116745236676),(1317,1144034165945630846),(1318,15905701968),(1319,53199119357155448965939336),(1320,779215654804922503),(1321,9371972879435973804068),(1322,876624),(1324,16979337257),(1325,68725986992208),(1326,16912310332),(1327,69827377799228),(1328,9298185950421410545724),(1329,5704589317),(1330,59380540940324),(1331,3911164657772029132820),(1332,56631426277455),(1333,54429986775062),(1334,59380540940356),(1335,14610393321811267534877),(1336,55531578957860),(1337,2515281262251981704483687591100420),(1338,1144013269854617629),(1339,8523595835),(1340,38085074455497543091077196),(1341,454917444675936324),(1342,56631627628551),(1343,69827176439887),(1344,1153060607123431581),(1345,8523849787),(1346,53331616120840),(1347,25389360799404313821626372),(1348,108312969494662),(1349,6510207044),(1350,450407795049955357),(1352,3691323399),(1353,22542538678277),(1354,1026940575633997924),(1355,7248412689),(1356,55528558764037),(1357,76170185763930494244798588),(1358,990909029164687517),(1359,972895727079120967),(1360,5152187656576683996151812799365246),(1361,572024229395554366),(1362,7181475908),(1363,69826370846779),(1364,8412683654554367066212),(1365,68723168157725),(1366,626466576767534610095530999953),(1367,1819512527466668073),(1369,309517955263777574485663825926),(1370,981902380337037398),(1371,3691380777),(1372,999917878962077831),(1373,180229),(1374,50583642480708),(1375,9335169515514481582200),(1376,314474552821487180410968842286),(1377,56631627382820),(1378,463901000940683272),(1379,1026939476591943827),(1380,13221019656),(1381,9408654724793481052317),(1382,68916889267328125742186644),(1383,14942434715138039472204),(1384,14610393321811267543116),(1385,8412548563055132721192),(1386,68726255386672),(1387,68725987065941),(1388,68725987065885),(1390,14462706768234515324934),(1391,9297978721614351212598),(1392,562979093835259945),(1393,83021651173429),(1394,1837537374558232670),(1395,66498484090639526938181777),(1396,7674638264415596716172),(1397,7859141737249185743005),(1398,15089670863666976956420),(1399,180231),(1400,29139474219027),(1401,56631627333679),(1402,68726255534157),(1403,12027736550504988786756),(1404,56631426293839),(1406,56628540227631),(1407,463901001544548359),(1408,2150190451166623604740542028726276),(1410,8412683654553561759844),(1411,88255311515560969450618884),(1412,123315045764145496264917068),(1413,8523317303),(1414,828762947890700311),(1415,69826236964944),(1416,68726255288373),(1417,55531042029576),(1418,3910957466896644096006),(1419,130298906689604),(1420,6913015887),(1421,69825901346878),(1422,6678478045741919027240),(1423,69827377815646),(1424,32040002613045330979684356),(1425,68726389776452),(1427,557073),(1428,573457),(1429,1031425481885589637),(1430,68725987041367),(1431,68725651382332),(1432,68725986926652),(1433,8389361709),(1434,52232909922324),(1435,47834259308599),(1436,1117016417612955768),(1437,3557007382),(1438,120960776315013),(1439,53332018757661),(1440,68726255427637),(1441,8302034753247350751377),(1442,1153061708313141438),(1443,123159329751237),(1444,1139540462392541341),(1445,222108462841911),(1446,3911124121526622322708),(1447,1139547610023633044),(1448,8389115957),(1449,69827176546359),(1450,8302007727800557535380),(1451,9445881507353825247377),(1452,8191327264457945694343),(1453,999917878962151559),(1455,69822679760918),(1456,69822679785494),(1457,1153060607526084765),(1458,180241),(1459,8191286718314249896071),(1460,1013428677709635732),(1461,47832447131668),(1462,1139534415481462938),(1463,69823015346224),(1464,68723033915421),(1465,5839044627),(1466,66498484090639526938230929),(1467,8302034751047790600349),(1468,69824827285557),(1469,901137),(1470,138554371571901),(1471,7382630441),(1472,68726725247029),(1473,68723033915428),(1474,1548350),(1475,91812442480648),(1476,34088551833622),(1477,1148557009039925468),(1478,1148557009039925461),(1479,491537),(1480,262474118076966323544475885574),(1481,846777347407683732),(1483,47834460512309),(1484,423386197419933718),(1485,981901280825409620),(1486,9999933495),(1487,8560320691076481851556),(1488,6912925715),(1489,314468809833471633321831620652),(1490,88859848212345678522023942),(1491,68727664648262),(1492,477415649053081622),(1494,959366236768223379),(1495,31133566475726492988112924),(1496,1139528367697477686),(1497,9408979013657022922912),(1498,10773132750418941878293),(1499,60480052543575),(1500,56630687997974),(1501,1139534415213011092),(1502,60480052568151),(1503,55531042127892),(1504,69827377725469),(1505,307042076882518952194490089516),(1506,68723637919792),(1507,631424381738385787204207050768),(1508,136903425572948),(1509,1237012),(1510,1139533859148005463),(1511,1139528365549494324),(1513,9445746396616225054880),(1514,69825498677335),(1515,2515281263158676100723159223992340),(1516,876641),(1517,8389115963),(1518,47832446959624),(1519,8302034751047588880529),(1520,51133398310982),(1521,38085074460002242498510924),(1522,76771438557433324471173196),(1523,14831853648),(1524,6778798157),(1525,6778675277),(1526,97927603565741934511702065),(1527,224853684822022),(1528,633900261816965561004399501397),(1529,10773348927599706152964),(1530,6510313489),(1531,8412706206641256824964),(1532,7010555477762455486575),(1534,5369094183),(1535,37480759142159166646894668),(1536,68727664771117),(1537,999917878961578119),(1538,69826371084375),(1539,8302034716959037333646),(1540,572017629976780822),(1541,382851053470777349),(1542,314468810017979606455237853228),(1543,269902968640626434002379194396),(1544,6510329933),(1545,69826370789398),(1546,16710942774),(1547,2190762711011701818879266796191788),(1548,30829305680793252013326340),(1549,1571814550109012044),(1551,50583239294995),(1552,56631425810439),(1553,32988905766917),(1554,136901412503606),(1555,16711139382),(1556,262460819745340580137078677510),(1557,572017631654699070),(1558,16711139430),(1559,1008926177124515936),(1560,262474421784309388377434669060),(1561,1819512527600934953),(1562,495452587550883862),(1563,262472305979671137239970709532),(1564,8191327264457878585478),(1565,247606143699950350403966746630),(1566,69827176529999),(1567,7248404528),(1568,140202765762656),(1569,7305698876042572267655),(1570,14610298741271156154444),(1571,32039855016569794759639046),(1572,47832917008437),(1573,855785096552456327),(1574,454892702644117512),(1575,21103969149531606475260609450459193388),(1576,69827377815614),(1577,572025879065829424),(1578,127005673586740),(1579,46732801130504),(1580,52232909922372),(1581,68726725271643),(1582,8389492795),(1583,4612176960270029504558),(1585,60480052453427),(1587,224855966539780),(1588,463901001410486280),(1589,56630687957060),(1590,9335047913926496256052),(1591,55531914371117),(1592,262470492037476330044412796974),(1593,51682885427219),(1594,9445746396616225063069),(1595,238717171281338376),(1596,76774980796214072717869191),(1597,262472003637495232341699772420),(1598,77379554490085665703985309),(1599,455617248938158368798257373254),(1600,47833453936695),(1601,32038821854768883340197892),(1602,1013428127954239645),(1603,11879309367),(1604,563000536660934676),(1605,69825901289534),(1606,8523620439),(1607,140204376522806),(1608,1237141),(1609,47832446976007),(1610,441403896880578610),(1611,572013783833829438),(1612,17614360175956980680733000241349042180),(1613,125907235610661),(1614,7248412713),(1615,68726725238869),(1616,572025878461669447),(1617,119688342092274054281510953),(1618,3221561380),(1619,11073355817),(1622,463924093772226582),(1623,69827377856572),(1624,572017632325853239),(1626,69827377815607),(1627,8389402709),(1628,31133455808758005400387588),(1629,69827176489015),(1631,69825901404247),(1632,69827176529967),(1633,46733808074805),(1634,4021845121114304888878),(1635,3691151379),(1636,262470492037476325643882905604),(1637,68723436593188),(1638,25389988096791959916683270),(1640,55531041947701),(1641,8302025743299115614368),(1642,2535563674272304291895293711007748),(1643,3689794720588882346055),(1644,68725584339012),(1645,68726255476821),(1646,69825901322327),(1648,55528357437448),(1649,563003285440184340),(1650,117110270566547),(1651,46730720731144),(1652,6510190600),(1653,55531914666061),(1654,8523726907),(1655,1144038011215790096),(1657,5369266217),(1658,222108462858293),(1659,283753167957860360),(1661,7382630445),(1662,110016824872912474828537900),(1663,68726724976693),(1664,68726389776469),(1665,454916894853079117),(1666,139650258681958),(1667,8389115949),(1668,876585),(1669,88859811120683203371794438),(1670,1787976885586771972),(1671,712711),(1672,5838807047),(1674,783720904035377307),(1675,441397847553171511),(1676,56631425949743),(1677,26391030702085),(1679,138550747054204),(1680,68726724984891),(1682,88255274414892394825711620),(1683,32038784961280735921094660),(1685,7181320242),(1686,100616589262888),(1687,100617394569268),(1688,1013431426018943123),(1690,47834460241940),(1692,7248404551),(1694,7305658333200229924999),(1695,76472675441733133644497041),(1697,77078171661973341225738360),(1698,16912310325),(1699,1783483730447704105),(1700,13429788191944442880044),(1701,14610384314611744284750),(1702,222109872504885),(1705,56630687998007),(1707,1008906931979452512),(1708,3557138452),(1709,6375989316),(1710,1040457421158785193),(1711,10773389486384832880644),(1712,69825901289527),(1713,981897982156111924),(1714,855785096552431751),(1715,136901278089268),(1716,1819512527802261548),(1717,2150173131189928839054456491794476),(1718,572024227046481959),(1720,1842020079101992969),(1721,136904231075936),(1722,8523710511),(1723,1035947774888738918),(1724,4612172457768235868181),(1725,633902377325933420680353079318),(1726,1476558855),(1728,1576329145255452749),(1729,1153060608197370013),(1730,307042379224654327991964663852),(1731,100615783956508),(1732,68725181440053),(1733,88859848212345678522023959),(1734,59243416400319521383055493),(1735,1819512527668027438),(1736,118478493705750165850341382),(1737,67623992074276),(1738,623991905946969001277527425181),(1739,9445872497402972487837),(1741,756690507694317608),(1742,76171071383307859187179668),(1744,47834259185671),(1745,13429788192494198587468),(1746,9445746397716005126301),(1747,3136216737647807332357),(1748,491565),(1749,6494042131851214160008),(1750,56631359103017),(1751,309517049787042102961060036652),(1754,139654687866934),(1755,837766848812695697),(1756,136354944974902),(1757,32038858757263130502414340),(1758,8117553768722064375948),(1759,8117288054694178029629),(1760,12684615735),(1761,307041169819187842249151594524),(1762,8523669521),(1763,136900472979496),(1764,9445872501804441968849),(1765,56631157776469),(1767,56628070391815),(1768,98967321214996),(1770,572009384847597616),(1771,136354945024120),(1772,9445872500151751557277),(1773,14026653737),(1774,8191210148874247422097),(1775,8523825199),(1776,122105418752059091603234853),(1777,1220649),(1778,16710983782),(1779,77379554490089513927573649),(1780,136900472389672),(1781,163857),(1782,16710983734),(1783,238718270792957957),(1784,1116978477548412981),(1785,756690505009790997),(1786,727939572700690847966047551493),(1787,66498779238544706290983045),(1788,8301967182756507205777),(1789,3557007368),(1790,1139536614101983396),(1791,5369077797),(1792,38085074311363111414013996),(1793,860289795288826018),(1795,125358352932996),(1798,1139534415614607388),(1799,4685950405420993527812),(1800,3763527634444456624148),(1802,7305671852795540676743),(1803,32989308690452),(1804,64381941429492603098791988),(1805,68010121088617062100770900),(1807,127004867739688),(1808,1031444175731146949),(1813,14315123807345938309124),(1814,4462655056205441681642625868808276),(1815,1139532766214004893),(1818,8191345273908451582099),(1822,136903425769556),(1824,51683154124822),(1825,69825095983126),(1826,11275468849),(1827,7674566190327542120583),(1828,463901001746030614),(1829,47832447229981),(1830,2751700997),(1836,56630687752233),(1840,1153060607929000124),(1841,1819512527265275933),(1842,8523210793),(1844,56630687858729),(1845,3557105669),(1848,140198202359836),(1849,1787944996394024964),(1850,69825901346903),(1851,56631627538511),(1852,38085258972461381534007340),(1853,6510329935),(1857,307041169856067816298952359964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739357 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110230ec0610731 0xd24617846910ca 0x84455a80850db2 0x2c1d983a9075e) (w 0x23d234ac60f0f7a 0x12ec00c830301aa 0xa0c49446e58902 0xa7c2e7818d1316)) (q (w 0x2eda141c2f90536 0x31c14146f78b3a 0x1b641a486e5088e 0x2ad44a186e3010a) (w 0xecc1d483af0422 0x1a5430787bd0016 0x1bc416182c08dcb 0x187c07d81bd063a))) (q (q (w 0x121c4ce855918a2 0x17dc1bb859d12d6 0x183c3de89430dc6 0xea41d78211156a) (w 0x197a37fc00b0766 0x123417983051982 0x111c4f287178942 0x23542be898b0902)) (q (w 0x1bfc3798d5d0dae 0xd2436985f707de 0x250c37180850db2 0xea41d78211156a) (w 0x183c3de800b0766 0x111c17f89e48dff 0x1b6446a898b0902 0x2ad44a186e3010a)))) (q (q (q (w 0xecc1d483af0422 0x357436b860f0f7a 0x73a3a6c00b0692 0xaec1248373024a) (w 0x41441b8da1166e 0x17e42f28af50de2 0x1d342e785cb0b9a 0x1b4c3798d5d0dae)) (q (w 0x2ad44a186e30692 0xecc1d483af0422 0x1ba430787bd0016 0x26a092c6d50dfe) (w 0x179437446d389fe 0x1bfc09286d30de2 0x2ad436a86e50e3e 0xecc1d483af0422))) (q (q (w 0x7d2092c6950016 0x2ad40fc81f580e2 0xecc1d483af0422 0x1c7a0fcc1250016) (w 0x111c06389e50506 0x1b641a481330976 0x2ad44a186e3010a 0xecc1d483af0422)) (q (w 0xa0e30787bd0016 0x378c22384811781 0x1b641a482830032 0x1ba40928695010a) (w 0x1ef44a186e303f2 0xebc1088ab50c1e 0x6600583b30752 0x4962128c5b08a1))))) (q (q (q (q (w 0x4820fcc5cd08a9 0x2dfa108c11f199a 0x1822141c5a3080a 0xd263418c5f060a) (w 0x229461e87171315 0x21c21d4c57d0bee 0x18fa070c93b01c2 0x203c1a143af8196)) (q (w 0x312432b43438a4a 0x203c579460f9432 0x39643d646958a4a 0x1b662ef885d185a) (w 0x1b8e20b84191495 0x1b964bb88e518e5 0x1eb2378c4911031 0x1bfe42e85df1066))) (q (q (w 0x1c5e07e87990659 0x6ac1e780c70dfd 0x20cc3f143cf835a 0xddc45c46ff88c2) (w 0x14945f48c308e9b 0x20043a6801f020a 0x11943f888110dfe 0x1f4c23087e30ffa)) (q (w 0x19c0308cb888c3 0x30b42308db48dff 0x1e5c3e981ad079e 0x1b643bf43cf902e) (w 0x1b6624a850888c3 0x11823a6ce59100d 0x23821e7c817079e 0x1ccc263881905f2)))) (q (q (q (w 0x29a230c4811bf6 0x115a3acc0b107ee 0x44c374475d89a6 0x191c5a54761821e) (w 0x1eb40c6888c901f 0x20ae40b83cf0bbe 0x2bf406580d91a4d 0x4141428aef053a)) (q (w 0x17743f18537100e 0x20442ef87ad1056 0xf3c1488817031a 0x38842c38a4a879f) (w 0x1dfa2c3c4e909c6 0x20ae06381ad11ae 0x93c435c5eb0f59 0x20ac0c680c70f2e))) (q (q (w 0x6b4038877e9057 0x111401c876090e3 0x140a460c7d31056 0xd342078395153e) (w 0x111422188c10902 0x1e5a470c7d31056 0x1eb4555839710e2 0x1ccc40c85eb06e2)) (q (w 0x161c25d89bb08ba 0xd3446088e10fe2 0x20ac3e984450886 0x21c60388ac48b0f) (w 0x20f415d82491601 0x32c17883011183 0xa14127888d0232 0x19c3bf81ad0f2e)))))) (q (q (q (q (q (w 0x201c0c6881100e2 0x20642f587ad13be 0x117c3f885e7069a 0x1e5a470c7d30b0e) (w 0x7a43bf81ad111a 0xba41a0811f056a 0x6342f586170f5a 0x1f4c2c384390a7e)) (q (w 0x2d2439948e591c2 0x93c44680d505d2 0x1dfc0d6879710d6 0x63447088e500e2) (w 0x47a435c7d30a7e 0x111a470c061008a 0x1fc4415886b10ca 0x161e3e9858708be))) (q (q (w 0x20ae26284b30019 0x1112230c07108c1 0x112c04f486b806a 0x1dfc07d892491cb) (w 0x250e04f81ba9277 0x250a4b6cac3100d 0x250e2c3877f0896 0x23943cb8461088d)) (q (w 0x6344a18039006a 0xd63e985870efe 0x2d6201cc45f10d5 0x3ac52586e909d2) (w 0x110422284b70956 0xe622f80390376 0x1ff40c685e712d9 0x1fc401c81bb869a)))) (q (q (q (w 0x1f4c2c3893b006a 0xe62f38806806b 0x6ea222c96d0ff9 0x266440c41bb8b0e) (w 0x259445787f088c3 0x110424084610902 0x1ff43e981bb031a 0x131c22344618b0e)) (q (w 0x1ccc0638b831032 0x1e5c53a824f050a 0x239643287f090d7 0x37ac37482030e25) (w 0x239422380c701d6 0x239611283468407 0x11cc284493b845a 0x10a408f85d70726))) (q (q (w 0x1ab4323828d01fa 0x1421588a888e7 0x35a41a08a1b1a2e 0xd6449d84730d02) (w 0x299457c8a7d06a2 0x201c22285250d2a 0x204443581ab0406 0x117c3f8844b031a)) (q (w 0xd40dd87fd08c2 0x17ac3d687d30b0e 0xd60308912800b 0x30e05f80c302a5) (w 0x1f8a0ddc6830e29 0x1ff2101c00503ea 0x22343cb81ad0afa 0x7440c818d0c0a))))) (q (q (q (q (w 0x6b4529442b8efe 0x223430487970b96 0xe3c08f4461831a 0x1ff4151853b08aa) (w 0x1e5c39981ad01e2 0x10ac23082f905fe 0x7440c818d0902 0x1e5a151c77f020a)) (q (w 0x276c5c087fd035a 0x195c5ee442b831a 0x286415e8049071e 0x25da230c1051902) (w 0xd4323866f1742 0x11841918d690cf2 0x15dc46e446186b2 0xae415d8da10646))) (q (q (w 0x14e42a585d30ba2 0x11163fe8811088a 0x239a230c2ff08c1 0x11542fc883706e6) (w 0x111423088fd0c16 0x6b43fe858b0b12 0x4140c688110522 0x1dfc151842b142e)) (q (w 0x1f8c00e88190406 0x80e1e787d3000a 0x1e5a151c2851705 0x7440c82a30406) (w 0xf3c00287e30fa6 0x324c46e4203831a 0xc7c15d86790cde 0xa8e08282b90646)))) (q (q (q (w 0xb0c3b280eb1541 0x742be88188857 0xf3c00287e30fa6 0xd1c7008340888b) (w 0x1e5c17c82871276 0x1ff435b877f035a 0x7440c8811088a 0xf3c00287e30fa6)) (q (w 0x2dc08d44458406 0x9a433e867b01fe 0x3c45c9877f194e 0xbbc17f87970e66) (w 0x182449482e905fa 0x206440885cf088a 0x143f187d3003a 0x9a610187ad079e))) (q (q (w 0x3c45c98ca50efd 0x1eb417482ff0e66 0x20640c68b830f2e 0x1f8c1348203003a) (w 0xd1c3e983cf000a 0x1bfc1bb8398888b 0x1ff44038525175e 0x1eb43bf81ad0bd2)) (q (w 0x9a45c187970406 0x1f4c00e8819031a 0x11861e780050fc6 0x23841088e691a09) (w 0x2e0c230807103d2 0x7440c818d04d2 0xf3c00287e30fa6 0x118609982030f5a))))))) (q (q (q (q (q (q (w 0x2eb2239c2790efd 0x13e43748b9305c6 0x6940d58c4b0856 0xd0418e84730586) (w 0x1114230873305fe 0x1eb41348b830f2e 0x7440c818d0406 0xf3c3e980050fc6)) (q (w 0x5544a0815a800b 0x9a61dc83608407 0x10d417485d10631 0x10146e142e39986) (w 0xf3e25984428633 0x34f2215c3671b19 0x2341fc847d04aa 0x138c060847e87f3))) (q (q (w 0x88414f44459072 0x13ac61c44618446 0x2cf422280f488e7 0x1116255845f0886) (w 0x22401983d90a91 0x22624c85088067 0x11ec1f983c91ac5 0x11f61b18b5487b3)) (q (w 0x14e620c84171ac5 0x36ba2bbc5f711a9 0x17743c345878b46 0x3d2045c08b0b17) (w 0xc943c046b7800e 0x1d9611183408dd3 0x20de29c8dc50df5 0x39d426688910a32)))) (q (q (q (w 0x1e1c49a84650972 0x1e5431985d90f2e 0x1472045c08b0f12 0x1774045483989d6) (w 0x138c29c408b9ace 0x358a435c51d0a46 0x21ac2578a27097e 0x884532486b82fa)) (q (w 0xe6a448c581135e 0xf1c28f48d580ce 0xa2c3a048dd897e 0x239e20785c08e83) (w 0x358a489c12d02e5 0x9cc2e44935825a 0x2506095815284e7 0x1c7a4a1c9cd068d))) (q (q (w 0x184468496d821e 0x1004284497980ce 0x23345e5498f8902 0x12e4260845d0f0a) (w 0xf644c787890a1e 0x1e22287cbcf07e2 0x143e2878951131e 0x202a4a1c27d1285)) (q (w 0x2d9407d8175063a 0x358c29c83f70df6 0xf241ec85150956 0x179c3c380850f0a) (w 0xf64457878887b3 0x273449343d98902 0x1456046816e87ef 0x1e5c2f586e918a1))))) (q (q (q (q (w 0x1e541ec878d0bc6 0x250c37d43d98a1e 0x1e2425d84ab0a72 0x1e142878795131e) (w 0xf661ec8787010a 0x1bec13e89a91acd 0x143e1ec87930a72 0x12bc3c288cd107d)) (q (w 0x162c240850f0956 0x1e2413883d90f26 0x106a138c3d90f26 0x263c13843d98762) (w 0x143e2be8c9c84e3 0x9bc33e869d080d 0x1e3c50b86ef0b8e 0x160c2c2846d0802))) (q (q (w 0x2f44e0483f8afa 0x1ab42f187970b3a 0x20fc3dc83750f0e 0x11b43c785850b06) (w 0x178c3c3483f8a96 0x30a24a8c7b91287 0x9bc2ab8a871066 0x172c0fc803f0046)) (q (w 0x32742e482ff05fa 0x285c3038c6b0732 0x25444a1878f0c1a 0x100458787970a96) (w 0x1ee41ca483f907e 0x152c20085dd0f0e 0x9c42328441069a 0xf661d583d89287)))) (q (q (q (w 0x9dc57649439286 0x143c2e48029074a 0x29945368af51632 0x1e3c3c585250afa) (w 0x21aa287c46d0802 0x117c22289510c6a 0xd341ca8c6b0f0e 0xec420e86030802)) (q (w 0x1e142a589430756 0x8c030869a90d7 0x31ac1048399080e 0x117c3c387b91742) (w 0x143c294886b0882 0x20fc2a582710802 0xeac1d8841b0f0a 0x7c62ce81f08a1f))) (q (q (w 0x2f3c5b680c11305 0x50c5268616907f 0x117c5b689bb107e 0x10043cb859d07b2) (w 0x178c3c98bcf04e2 0x1e540458793179e 0x2f3a0a1c7850a1e 0x17843c643d98bce)) (q (w 0x20fe0e2890a8a1f 0x358a435ca4315fd 0x1e024a1c4f309ee 0x17345a989518bd6) (w 0x460bb80109307 0x197a4c7c11302e9 0x224468c89f909c2 0x7c24ccc59d0a4a)))))) (q (q (q (q (q (w 0x1d9a4dcc78d06e2 0x20fc37d81bd1c2a 0x117426688c71216 0x1d9a41fc78d1372) (w 0x174039826718d2 0x2340bb8e47015a 0x1bec1e983c701ea 0x250c46384410886)) (q (w 0x3c089845d099a 0x231e2f58781000e 0x25b2485c0ef1c31 0x4c4503496d8226) (w 0x110c43287888263 0x26ec1fb87949373 0x110c4dc84810976 0x1e34627878087ef))) (q (q (w 0x29fc51085e70bd6 0x17dc49382f3060a 0x13143c487950e36 0x1e3c24084b70986) (w 0x1efc4e042f3876e 0x13445d185e7060b 0x1e3c4528947045a 0x179c192883e9373)) (q (w 0xfdc24c871b1216 0x20fc4dc8926907f 0x5dc0278e46907f 0x242c2f3878d118e) (w 0x48c61c48c787ee 0x1bec46380f5001e 0xd341e383d3141e 0xfdc3c48441167a)))) (q (q (q (w 0x11ca091c2f3074e 0xe9c01b80f5001e 0xbcc1fb84410266 0x14e464240f58246) (w 0x48c0638deb0df6 0xfdc07a871b0756 0x240207ac3f71922 0xe0c091cd630966)) (q (w 0x242c4a1811308ba 0x1ada179c0f507ee 0x27bc358400f801e 0xf74204806708e7) (w 0x20fa29cc78f1ac6 0x1e5426b88a5077a 0x120463685050a12 0x17ac3c085390762))) (q (q (w 0x31c08d812101f6 0xbcc38d8a2107ee 0xd2c23f46b781ea 0x1e0429c86b70882) (w 0x3d439d845d0bd6 0x46c07d81211442 0xbcc00780c70e36 0x3e07a894307ee)) (q (w 0xbce27184e91ac5 0x1bec0bd802f1299 0xfec1f8805d00da 0x245407d845d0242) (w 0xbcc1fb8d63018e 0x111407a800f0f12 0xbe00787890266 0x10041ca83711571))))) (q (q (q (q (w 0x242c220834d190a 0xbcc017871b0976 0xfdc07a800f0f12 0x310c68a816e801f) (w 0x5dc089808d14a2 0x111c6e0843c805f 0x17ac3c0800f0e76 0x1cec01780f59216)) (q (w 0x283c37d8be7005f 0xe541b8839b00ba 0x117c3c48cf30ece 0x2a2c23942f3801e) (w 0x1c6c510811b0812 0x19c2f5878105e6 0x117c3c4878f0736 0x27bc4a842f3801e))) (q (q (w 0x4842838ad100ce 0x1e243c7811b0812 0xea1a5c00f08be 0x242c38f83f7834e) (w 0x45449b8a510102 0x36f221ec73b0022 0xfc401744458966 0x358c04980a904e2)) (q (w 0x1bec0bb805d088a 0x9c61a5871b00da 0x51438f8383005d 0x174049816f0252) (w 0x1bec03e896d02ee 0x12cc223447380da 0xd3413884731ac6 0x9c61a5871b05e6)))) (q (q (q (w 0x2341c1893502dd 0x10ec485802f0226 0x1b437d817704e2 0xd2c38d800f00ba) (w 0x24ca017cdd10242 0x5bc0ba83ff0256 0x5dc2f5845b08b2 0x103c01742718126)) (q (w 0xbe007845f0f12 0x2ea458582230689 0x17ac3c082f3864a 0x24d21a5c78f01f6) (w 0x11660ba81710126 0x10e40408dbf0681 0x286c3c0843d0022 0x1d9c39d8459063a))) (q (q (w 0x195c38d805d124a 0x2aec08f8061085a 0x31c1a58b650df6 0x1c6c0bb802f001e) (w 0x29ba21ccb650df6 0x1024468843d95a2 0x47c03084390192 0x1e24017878f1576)) (q (w 0x22e221cc00f08be 0x1e3c56888d1008e 0x10e408c8ce9016a 0x3c22f8789005e) (w 0x11c564844688b7 0x1414537848111a2 0x3c22f87890f1e 0x31c069845b08e7)))))))) (q (q (q (q (q (q (q (w 0xbc21c8119016a 0xe64023821088b7 0x1ac229cc411141e 0x1164201831d10de) (w 0x3941cc865502ee 0x4643c78001008e 0x48a22cc71b016a 0x8441cd840104e2)) (q (w 0x1c6c29c86fb08b2 0x10e408c8ce908b6 0x186c216802f0696 0xbe007845f0f12) (w 0x1e341b18baf0f15 0x941cd85e7088e 0x31c2168a870422 0x464017871b098a))) (q (q (w 0xd3411e83da8247 0xe5c0bb80110802 0x40402387810732 0x31c39d81190246) (w 0xbc38d8083098a 0x87a108caef0247 0x234048871f07ee 0x36dc05880a7078e)) (q (w 0x1cec0bb81550256 0x195c3b380b30106 0x47c02e801f00e2 0x1c6c26281230422) (w 0x2ce063802f085a 0xf54452828f1439 0x130c22341238bee 0xd341b081230f2a)))) (q (q (q (w 0x2b3c1cc83970a02 0x47c23989ef008e 0x1a7435788d100c2 0x3240698a21087a) (w 0x112c3c780c70166 0x3c22f8789085a 0x482059c02f076e 0x1e3c56880d392f2)) (q (w 0xedc007845f0f12 0x25e45374123805e 0x1e24090878f0246 0x48e059800f08be) (w 0x48c08d80fd12a1 0x26645ff40b38166 0x1efc2078c51148e 0xc74437878d0f1e))) (q (q (w 0xedc089808d02ea 0x17ac3c080f502ee 0x1314007845f0f12 0x179c01780b30e36) (w 0x12044e98a0e805f 0x104409080c70a12 0x1e2401786fb00da 0x2b2017c00f08be)) (q (w 0x103c3c440b3811a 0x1334283800f08be 0x3c22f8789005e 0xbe1b38446801f) (w 0x212a07ac2231751 0x5f428d4123801e 0x121449f88a88423 0xf341eb851a84e3))))) (q (q (q (q (w 0xd2e06c83ae851f 0x8c617082311c05 0xebe06c8021049d 0x35439143cd9256) (w 0x11442e88d8a87ab 0x21440b43d788ae 0x133447943f78fa6 0x3b401d44118902)) (q (w 0x4b42738c068077 0x10f645b876e8873 0x116607380ed0031 0x1e1a22dce210a81) (w 0x11ce3c28793010a 0x14e63e780f70fbd 0x11e22a0c3550c99 0x197a255c4ab096e))) (q (q (w 0xd043068245077a 0x19365998a17068e 0x1c3235bc3910a11 0x10c15e82b903ca) (w 0xefc1cd8209089e 0x12430741e58776 0x320441982bd1576 0x1e44283460f820a)) (q (w 0x2efa37dcc110a0a 0x19ac31d821b0846 0x1c3603080670cce 0x1c6e21685eb08e5) (w 0x1e2a38fcc6912a1 0x153419f473b9936 0x16bc21083210c02 0x1ae429386870c8a)))) (q (q (q (w 0x68e3c781a30cce 0x9340d1822710f9 0x32944ad873b0b86 0xd3c1a68b1304f2) (w 0xe64202839706ae 0x26bc69741a380e2 0x15a43c085490af6 0xd340d1854b18d2)) (q (w 0x17b458983970f16 0x32940c6807103c2 0x179c3c641a384f2 0x152613c895b0aa2) (w 0x1a241ce84210869 0xe022a6c6a30d56 0x10141c6854d0e3e 0x1242a485c70816))) (q (q (w 0x1e3c13c895b0346 0x17b42168473010a 0x7942e441a380e2 0x2b0462f840b114a) (w 0x169445e81fb05de 0x21541f584d9064a 0x1e1c3c0878f0bee 0x18220f2cbcf0f2a)) (q (w 0x11ce17e833f044a 0x82445283bd0ead 0x153609581728a93 0x39822a8c17b1bf1) (w 0x119420a46018c66 0x1ae625889be882b 0x2f0a38fc4171401 0x3bc215473b8ade)))))) (q (q (q (q (q (w 0x1b160bb86c48857 0x21323abc3730eb9 0x5dc716475d86aa 0x1e461918b888f17) (w 0xb8a37fc0710dfd 0x8bc32642e381ba 0x1f8c5b7879c8c9b 0x60411e8202907f)) (q (w 0x12bc2738da4847b 0x9d617e82749097 0x4a4006c00d0031 0x1294452484d825a) (w 0xe942fb8c5f0692 0x317a1a4c6870d7a 0x136c26c8caf1bbe 0x11bc30548b78bee))) (q (q (w 0x3dc3e348b98bf2 0x4041ce48c78fae 0x46a485c121023e 0x19c03089ef14e6) (w 0x124435883a51216 0x331a49ac48f0906 0x19c030864b073a 0x88429a490b9216)) (q (w 0x1304189815a926f 0xb5c16a82b89287 0x253672c87e685af 0x16e625d84650b71) (w 0x4724a8c0e90885 0x35da4b6c06501b6 0x289c29189998832 0x118e0be84631312)))) (q (q (q (w 0x3dc3e489cf0be9 0x130431984630fb2 0x3dc00e87c888c7 0x148c4c4871e9373) (w 0x334a4c4c17d0982 0x1f24260817d0e3e 0x1f6444a89b90fb2 0x17ac3d149bf9372)) (q (w 0x266620b89989397 0x1fcc1a6858f07b5 0x168c36088cb0862 0x189c31488270bfa) (w 0x273e1db86030ffe 0x274e07b84eb0fb1 0x30404680370de5 0x5c40ba8d3f07b6))) (q (q (w 0x4408a820f0b2a 0x273c18e83250f46 0x3dc3ec81330eaa 0x1cec2e040378106) (w 0x9bc13b8ced0183 0x10144f085a306aa 0x250c3c6420f9ab6 0x21222cac0c701ba)) (q (w 0x274c01b820f166a 0x13fc3ff85e3100e 0x16541db84c10c06 0x3dc3ec817d0106) (w 0xffc13085b6806f 0x83e089838302ea 0x6422c807d1285 0x5d22dbc17d1412))))) (q (q (q (q (w 0x315c0ad80fb0462 0xac054805d005a 0x4a4603402b80fa 0xac379810f139f) (w 0x24c10785b70f1a 0x35dc274851f0c5e 0x13043aa8999006e 0x225407b87d902fa)) (q (w 0x146a015c0f70fb2 0x200a01bc41709d2 0x117c4c48633137e 0x7fa4c4c02b0f92) (w 0x14fc6db807303aa 0x1ae4308830d08c6 0x29241d986011bb2 0x110c4cc8dc901de))) (q (q (w 0x11942918a8112a2 0x1f6400e88030c66 0x5f401587c91312 0x1472015c4c10eaa) (w 0x11942608bd301be 0x1f244dc88030c66 0x180206fc7d901ee 0x61406f8b4f0292)) (q (w 0x1f244dc880308ca 0x18cc63a87d901ee 0x26e440184650982 0x37e3ec80f70f92) (w 0xc36443818589d6 0x45440583250f45 0x146c6bb83f108ba 0x1c242608179112a)))) (q (q (q (w 0x18bc40380df0056 0x138c6bb430d861a 0xc3606f830d09d2 0x1f2403685950241) (w 0x2ddc14783c712ca 0x1c24186818502f2 0x1a3a0c2c0df0056 0xc9c1a3812101ba)) (q (w 0x26c41a2893b0642 0x1ffc2f1827d100e 0x117c3e486030266 0x1c2406f818500da) (w 0xf94650402b8056 0x6161df818a81bf 0x62e1f183e1130d 0x4a40a9823102e5))) (q (q (w 0x743b6428f927a 0x9442ac430d8efa 0x9a41cb43b38492 0x21440a42698732) (w 0xdbe1b783da88c7 0x1eaa2cac4e7129d 0x1ae63f081050bbe 0x1f8473a84871339)) (q (w 0x20142ec88190b3a 0x1eaa35cc6b90bb6 0x177435c47558bd6 0x24f613e88928d73) (w 0x253e09684af08fd 0x82c103831f1751 0x5bc23d84ca8417 0x1ae423144cb82b2))))))) (q (q (q (q (q (q (w 0x1ee622807a88c7 0x254632b88d10c96 0x325c4be89ad08ad 0x311a4bec37709aa) (w 0x10dc21984210846 0x266651d8cc69313 0x26b67268e630c8e 0xc944378a470d2d)) (q (w 0x26c61e68d268d2f 0x21e43f085e71009 0x27d41048508937f 0x19dc34486a90702) (w 0x2a8c0e7866f0cea 0x21e434782d9056e 0x4044d8822310de 0x286c44989e705e6))) (q (q (w 0x152c34b8b0b064a 0x317c24a86068ceb 0x17dc1778aa30cbe 0x21bc4f3867513a7) (w 0x2c2c4498223064a 0x21bc4f389d28ceb 0x1c224e9c223064a 0x35dc13e83831c2a)) (q (w 0x19bc3798689076e 0x6f460c81cf0036 0x225416c82b71546 0x28244e989bf0d1e) (w 0x1f643c687290eea 0x3ec111886f10f2 0x279c17981011362 0x2c2c1928a1b1126)))) (q (q (q (w 0x2a7200dc6750d2e 0x93411942d9898e 0xbbc557867d12b6 0x1f6c10d88d1148a) (w 0x36c066807119c2 0x237c024843c819b 0x334038835503c2 0x1c8a066c0710242)) (q (w 0x235c06380d7066a 0x27c3ea80cd0fc2 0x336294864f0f0e 0xcd608d8d710241) (w 0x133c1d289f50db1 0x209221ecae509a6 0x9f44aa464f89aa 0xbfc35689f68ceb))) (q (q (w 0x22f2344c48d0942 0x68c3c946f38bee 0x1e5a412c08b0347 0x1e14007845f0e8a) (w 0x14a43208789104a 0x1e540458793179e 0x9440c885348c83 0x262c19f85cb0bf2)) (q (w 0x9e411983e31a42 0x6462be8c9d13a2 0xdc41c88b870ab5 0x3c3c381250ad6) (w 0x274432f8daf0f0a 0x8cc64e86630b36 0x1bcc62e8c3d0aee 0x17b428787970bee))))) (q (q (q (q (w 0x15f40f085290f1e 0x315413c86410f1a 0xe34228450f8f1a 0x16840e08554871b) (w 0x2ec05b811c8ab7 0x1e1c07f89968177 0x327c62d87850246 0x1bbc3c7895b13d6)) (q (w 0x9e42928a9915ea 0x143e320857d0a1e 0x646320878f0321 0x644177850f0465) (w 0x190413c807119c2 0x162424d86068323 0xd444e8839a8a1f 0x181e1b98a848b13))) (q (q (w 0x2f6c68386830879 0x19063c7808b0f66 0x41408f80411161 0x198e2a587b88083) (w 0x86c3c2846516d1 0xbf41a2826f0d02 0x46c0638bdb139a 0x19043c4878f0082)) (q (w 0xd043c081050116 0x1ba43cb40418bbe 0x162c02085d90bbe 0x22e10d86808083) (w 0x1dc45784950d59 0x162e48583a480ef 0x1906267842508a1 0x32ba1ebc66f07ad)))) (q (q (q (w 0x193c37d466f9276 0x2c1a327c4d514ee 0x2efc033870d0ba2 0x1040d146e98242) (w 0x2dc2eb41a38f0a 0x1bce020871a816f 0x5e428f8143106d 0x322a0a1c7850976)) (q (w 0x273473a88b70642 0x2f3c3ca87870286 0x1043c98785001e 0x50c266896a8287) (w 0x18d43ca85f70f1a 0x1e4c3c2800f179e 0x22020a1c61b0082 0x50c3c4470d8f7e))) (q (q (w 0x2f3c3ca87870e1a 0x1043c98785001e 0x14220a1c5e90de6 0x193624c82ff0c9a) (w 0x3112379c1230f0d 0x50c697470d92f2 0x90c12385588287 0x1d9a1d9c3b3068a)) (q (w 0x18c69241a38346 0x1e0433488d10386 0xa40f640638286 0x1614139471b8046) (w 0x101c1bb85ae84e7 0x3114356869d0dda 0xada3a2c4d3099e 0x1ab469086ed140a)))))) (q (q (q (q (q (w 0xdcc47647b38cbe 0x1d1428184850f66 0x1e3c2e485c1048e 0x1e042078273085a) (w 0x31cc34d47458286 0x134c20387eb00d2 0x2f72303c3730c0e 0x18c03489df004e)) (q (w 0x31cc28184850d62 0x1d9c20786070f1e 0xaf2031c1430f02 0x9ac0df876304a2) (w 0x335c22788eb18be 0x311434e8407089a 0x1d143038063099e 0x1d9c3c0842d0f1e))) (q (q (w 0x103c36c840f0286 0x1d9c3c481910de6 0x25243c340638346 0x1e243c08063001e) (w 0x2f3a031c1a30286 0x1a602087930246 0x68c03480630f29 0x115c1ef850680c7)) (q (w 0x50c3c084d3020a 0x1adc5b940698f12 0x47c3f58abb0c96 0x1a43c789f3020a) (w 0x50c3c08789165a 0x1e4c2258bcf0f2a 0x1a63c485090082 0x195c372866316e5)))) (q (q (q (w 0x47c08d8abb0fd6 0x1a424884950932 0x50c3c0878f020a 0x2f3c3ca806303c2) (w 0x1e2402087930896 0x109c4ce86e480c7 0x24d2034c1070c96 0x1e3c28285070806)) (q (w 0x1e12083c1430f02 0x1e1c3c481070246 0x18c379410780c6 0x1e2465b80638f0a) (w 0xd5413b8cfc8247 0x24d46ad89e107d6 0x28b437088af081e 0x1e3c03181231216))) (q (q (w 0x50c08387890f02 0x1e043c686d300c7 0x35f2083c1430f0e 0x12ec10841238202) (w 0x114c2058be28323 0x17e40fc85c91a72 0x22f42c282770b9a 0x1e5c2f081068347)) (q (w 0x182411185c2820f 0x1e5c2f181068423 0xf7e466811a820f 0x1b7420285a31b45) (w 0xd5c24589ef188e 0x2efc21a8433077e 0x1552201c0fd0202 0x1e343df8625056a))))) (q (q (q (q (w 0x100c2e685d10bce 0x3c3c2878f119a 0x50c3c08107179e 0x4cc02087930f2a) (w 0x3c3c2813307be 0x1e4c3ca8107179e 0x304c08343df8082 0x1efa201c1430f02)) (q (w 0x2f3c20184338bce 0x1e540208793020e 0x41c2198bce8807 0x10ce02087930f2a) (w 0x1043c983d90f29 0x2f5c1ce86d087b3 0xf643c68a6909ba 0x2d4c31485cb0bfa))) (q (q (w 0xc9408084331306 0x112c03184ff0f1e 0x41c5e7800f0f0a 0x1e4c3ca81430f02) (w 0x3e20183df0082 0x50c3c08325060a 0x179c0f24063820e 0xc94031854b1382)) (q (w 0x41c0a18781001e 0x10d2007c0410f26 0xfec029404193ba 0x18e06687c280a7) (w 0x2c02066c0eb1535 0x2344651410781fa 0x79654986568287 0xc1600e80850f8d)))) (q (q (q (w 0x2e3c04e82e900f1 0x9f40368121018e 0x339408886d680f3 0x9f627d8a94813b) (w 0x5445fb43d989ea 0x52e041807d0296 0xf7e27384ef1529 0x2a521fdc1131609)) (q (w 0xffa201c4f709e6 0x98402d80a38146 0x4c0ba838304ba 0x55c36b812d0226) (w 0x52c03e8177125e 0x10ce04184030122 0x10cc0a283fb02dd 0x1f404181770806))) (q (q (w 0x25243d043fb8122 0x26404e87fd0867 0x1fec54a87e502de 0x131c25984bb028a) (w 0x32c41338bf88133 0x105c12d444d9126 0x99405283fe84b7 0x1134052c7fd0b66)) (q (w 0x1543d0825b0fca 0x57c04e804b00ae 0x26449786d70026 0x1f40a581770122) (w 0x28a0afc12d0106 0xfc4057404f809e 0x98412b804f00b6 0x4c0af817504ba))))))))) (q (q (q (q (q (q (q (q (w 0x24bc0ab86d7025a 0x1f404181770132 0xfec3eb80910296 0x27422687a08133) (w 0x5dc12b825507f2 0x1ff43eb809100fa 0x12cc49c40a38fca 0x284026826482bf)) (q (w 0x2440b2816107f2 0x1344c9843282c3 0x28c057404d8142 0x55c26387fb009a) (w 0xfec3eb809102c2 0xf7c3f283d90ffa 0x57c54a83f307fa 0x26404181770296))) (q (q (w 0x131c4a487fa809b 0x1b5c672892f0f42 0xf7c3fe87e5009a 0xfec3eb809907b2) (w 0x52c03e808302ee 0xcc427d8172809b 0x1f5c0988aa88133 0x5bc19787a11292)) (q (w 0x28609587510a9a 0x28e3a8832f0865 0x28c0b6809d0865 0x1ff405084030fae) (w 0x12ec3fd87e50132 0x87c0958157098e 0x1f40408751009a 0x52c0af8a950126)))) (q (q (q (w 0x1e82026c08302ee 0x3ec04e87fd16c2 0x5dc0b9816d07b2 0x3c400781410106) (w 0x13407486d7011a 0x3ec41e409980fa 0x5040bb816f013b 0x1b5c04680f1001e)) (q (w 0xc7403e804d01d2 0x1d4404c832f0f42 0x2de43eb40a18102 0x1e843fe80a10806) (w 0x3c04c832f0662 0x2043a8804d01e2 0x133456b404d8106 0x100c3eb80f70ff6))) (q (q (w 0x1f1c04183df0fca 0x5444844099809a 0x2a5410f86d7025e 0x1d440498091011a) (w 0x26403e80830102 0x1f9434580a48143 0x15c02a87d704b6 0x2a5436b81130096)) (q (w 0x4b4094821f01f6 0x2840b9854d02ea 0x20c04081770ea2 0x26402687c700fa) (w 0x44c4f187d680ab 0xfc420b805b0fca 0x97412b804f015e 0xcbc3d0821f1266))))) (q (q (q (q (w 0x13e3a883310ffa 0x105c1ff859b0c49 0x278c3fd87e50bee 0xb9408987d701ee) (w 0xc74027821718f2 0xcc43fe832f0f42 0x26423f404f8ea2 0x278c3f284af025a)) (q (w 0xcbc3d0804d0f8e 0x20402a83310ffa 0x1f5c0418a950ea2 0x2a54096816f0226) (w 0x1f1c0418177009e 0x20402a8099009a 0x39640438772809f 0x176c3f940578fea))) (q (q (w 0x2143fc80dd00ae 0x1f5c69a87d70f42 0x4a40b780fb021e 0x1f1c0bb804f0dae) (w 0xcbc04c807d009a 0x1363a8808100aa 0x1b5c062814d08fd 0x24c0468163152a)) (q (w 0x26402a804d02ce 0x1fea026c08300fa 0x34c4027c7e511f2 0x1f1c073800f096a) (w 0x24c54a8e3501d2 0x8ec1b7405582d6 0x10640ac82e1043e 0x23e400740579a62)))) (q (q (q (w 0x1fec44d89f080b7 0x15402b87e500b6 0x1d4407480e70f8e 0x24c094804d02ee) (w 0x23e43e340558122 0x21e3f284c500af 0x1fdc44640999a62 0x2a5427a80568143)) (q (w 0x1f9449387fd0132 0x1204698800f0ff6 0x55417483091136 0x24c048805502a6) (w 0x4a402681770ea2 0xf241f98a9480ab 0x554118847b015a 0x1f5a02bc75102a6))) (q (q (w 0xf7c20184cb01ee 0x1f1c0bb816f009a 0x1f9402d87fa8133 0x53c04c84bf0992) (w 0x5dc026816f00ae 0x174090405b8f8e 0x16c0ac8231014e 0x15c06380e901ce)) (q (w 0x5dc3a8805502de 0x47a02ac129009a 0x5a414780a700ba 0x1d4402a80fb02ce) (w 0x9f202ac04d02ee 0x2e5c3e3405788f6 0x2a5418484f5001e 0x15c0b980930122)))))) (q (q (q (q (q (w 0xc2202bc1770ea2 0x141400784cd1bba 0x15c26287c7172e 0x1d445c283250ffa) (w 0x5ca02bc48102ee 0x1f94698809309de 0x1e840aa87d700ae 0x5dc08680bf021e)) (q (w 0x15e02a8129009a 0x11ec69880871529 0xc24007809302e2 0x5b4048889b0ff6) (w 0x16e3a881770252 0x251c3fc85df0f41 0x13c43eb87fd010a 0x1f1c47c87e509d6))) (q (q (w 0x1fec02d815501d2 0x244184889b001e 0x15c0b8816d099a 0x4a402681770ea2) (w 0x1324027405780aa 0x24c54a87c71a62 0x5b423d800f01d2 0x564420815302e2)) (q (w 0x4a402a80570186 0x3a027c04d02ee 0x1f405540558556 0x16e4c2896a80af) (w 0x1f42043c28d0e81 0x6204cc7e108c6 0x2b5a051c0ef01d2 0x4640f440a589aa)))) (q (q (q (w 0x3f408087b1049e 0x71444c8e490652 0x2fe273894e8157 0x16ac0e4889704a5) (w 0x27ba061c32b0496 0xa1446040c5879a 0xee40808c7a81d3 0x48421184210046)) (q (w 0x2cfc487811b0a12 0x8e24980d70c7a 0x32ba077ca3f14cd 0x2143e9410f8606) (w 0x214390412f8fc6 0x2143e441318e46 0x1c6c4f5414b8fb2 0x53e60884a8829b))) (q (q (w 0x1f520a8c9b90fb1 0xc143eb4161979a 0x59e06c8cc882cb 0x30ea0b4c2eb1051) (w 0x24a20b5c29b0196 0x3dc3ea416d8b9e 0x8ee0bc8202842f 0x92e6fb892f0031)) (q (w 0x46a129cacf1a99 0x1064291425585b6 0x97614882ca84b7 0xa6a13ec2fd0d05) (w 0x17ac3b7416d82da 0xaae181887c851f 0xb2e39080f70e45 0x3a16dc3350879))))) (q (q (q (q (w 0xa4447b409f813e 0xc16184815a85c3 0x197a194c2790465 0xa14455436f9422) (w 0xf6645c864c8793 0x21f21efc4cf1c81 0x24c52743f185fe 0x10f4441868287e7)) (q (w 0xfee18f8bda87f3 0x183450b85830a25 0x18fc56e43fd84ee 0x85e10b87c48807) (w 0x21e15c80870579 0x148a210cc6f182d 0x223a219c4b91b92 0x11362be88fb0a62))) (q (q (w 0x36ea23dc04f0031 0x42614280a10212 0x12a223fc3550ed9 0x5ca25ac50708de) (w 0xed2264c091066e 0x4a42648acb0612 0x366c3be40e781ce 0x132617f8722876b)) (q (w 0x1b02006c0130019 0x12bc006401397d6 0x1f5a265c4bf1a62 0x5c006406380c6) (w 0x5e0be825a801b 0x21340aa807d0839 0x17f44244007800e 0x96e1f5884882ab)))) (q (q (q (w 0x317a27dc4910aed 0x124c07745038b46 0x144e12181de81df 0x24aa298c3bf15ed) (w 0x16b4314454d80ce 0x2f6456886b10cfa 0x23242a6848f13de 0xbd4175886f105a)) (q (w 0xa1406e83250536 0x3f40808e0e8a9b 0x37414e819d105a 0x130c006429d850a) (w 0x1a1c71544b18962 0x2f4c272800c8987 0x19f2272c0170a3a 0xa1457087af10f6))) (q (q (w 0xb26164800e8b5b 0x181e4f4834d1039 0x158231ecb8f0df9 0x12fc00b437f86fe) (w 0x133427880b8802f 0x158671084408173 0x1a2331ca0b0f99 0x41455d811f0fd6)) (q (w 0x1a2e4ec800e80d3 0x1a6e03380d90239 0x22e0e481cb0115 0x121c61a854f0561) (w 0x4142ce896b0c3e 0x136c19583488563 0x261c4e084e10432 0x241a243c5f7180a))))))) (q (q (q (q (q (q (w 0x3742e985d10a5e 0x187e2f587688a5f 0x279c08089b1001d 0x286c58582f310ee) (w 0x1da4167862d1126 0x1ade30d85ed0eee 0x1b5e3b680850edd 0x3a337c66f0179)) (q (w 0x111456646d9946a 0x1f4223802f06ca 0xc32017c1771056 0x25e408f4445810a) (w 0x19f433889770dbb 0x176c23484ff0346 0x1dbc08287770a96 0x1b961918325063e))) (q (q (w 0x29a436980770ee1 0x267422b85d1084a 0x1ddc372877506ee 0x1de192876f020a) (w 0x3a0bfc17f001d 0xed417c86e581e2 0x134c73d46f38c06 0x1d0627b84788e37)) (q (w 0x37a23a2c4850a09 0x2e844bc4751928e 0x5cc11880a68ecf 0x1da41fd83f88f03) (w 0x1df43bb875f0bbe 0x21321fcc5dd0ede 0x5c40ba8bdf011a 0x3c418241718aa2)))) (q (q (q (w 0x178c2f5833881e3 0x26f42e3430588ce 0x297c0b543398b4a 0x17dc45f82f1050e) (w 0x1e1e6ea83448f0b 0x1e26406801d0f95 0x35623c6c22b135d 0x8846c9478f81aa)) (q (w 0xbd449d83471252 0x1e5631984668f27 0xc123cbc8951096 0x58c09580ad04ae) (w 0x3834007831302b2 0x18cc041817b0266 0x34fc01680f8860b 0x58c05680a904ae))) (q (q (w 0x9841ff42578252 0x6469f8b9b0706 0x95c03e81410106 0x5063a381630252) (w 0x24c3cd809d180d 0x20c0408b9b0022 0x8c4574409d8e8e 0x50404e81591136)) (q (w 0xc740bd874708ce 0x143428b81331c1a 0x83a04ec6330522 0x24c23385b70bce) (w 0x27400783051736 0x18bc31985170a1a 0x44c0ba809d82f6 0x1c7c2db851f011a))))) (q (q (q (q (w 0x38340bd84eb112a 0x106470d41418266 0x1f242ed846682c7 0x8c63e184cd1cea) (w 0x58c11887950a3d 0x1f4c0998e0d02f6 0x3c0a0831312f6 0x95e28b87968283)) (q (w 0x506007814116c6 0x1f4a130c4590f15 0x147c27882318462 0x4cc706817b0f2a) (w 0xc14275898e860b 0x8c2182c08d02f6 0x27428f84f109d6 0x38340bd83050f2e))) (q (q (w 0x24040b142318266 0x3834118850b060b 0x2443c042318266 0x1f4003889b005a) (w 0x38d43e780190306 0x142c0b1884d07da 0x1d1c20c8517082e 0x8c40998e0d02f6)) (q (w 0x383412b851e805b 0x60e016817b0266 0x24c44d8b750019 0x3212bc1730122) (w 0x24c69f821f113a 0x1e6a1ffc07d0122 0x3ec2338b61022a 0x4a400c83ff02ea)))) (q (q (q (w 0x60c04e82570256 0x18bc3e982310e8e 0x4cc706851f0c66 0xb60a0802d02f6) (w 0x1f0c29b8e750f91 0x133427884eb0fa6 0xb60a08291005a 0x1742f48bdd0f35)) (q (w 0x250c13080c71c8e 0x39d43e485370626 0x58c00687c30106 0x13c427384eb0fa6) (w 0x38340168851099a 0x146a04ec17b0266 0x3834016809d060a 0x1e6a016c13302f6))) (q (q (w 0x207c4cd85e9064a 0x614205839a813b 0x5d6187800e8283 0x3a0c1c1a5001d) (w 0xaa400741a5854a 0x95e153800e8463 0x3e2130c2ad001d 0x3b400740f98522)) (q (w 0x3ae075800e81db 0x3a150c2a1001d 0x6ac00740f381e6 0xa96161800e8357) (w 0x3a0d6c1ad001d 0x6d400741b38366 0xa9e189800e836b 0x3a154c311001d)))))) (q (q (q (q (q (w 0x228c00742ad90c2 0xc16184800e8587 0x3a184c889001d 0x28dc007430f934e) (w 0xc4e504800e8623 0x3a11cc239001d 0x6c400743ff953a 0x139e563800e8363)) (q (w 0x3a285caeb001d 0x2b4c007450d90ea 0x16de39c800e8a6f 0x3a38fcb1d001d) (w 0x2a0400747399656 0x1e0647f800e8e8f 0x3a3c5cd5d001d 0x1aec00747959596))) (q (q (w 0x1e5e5cf800e8d77 0x3a3d8c877001d 0x227c00742bf857e 0x194e329800e8f67) (w 0x3a101c2910405 0xec00747b990be 0x116622c800e8077 0x8f239fc73f001d)) (q (w 0xb64007423d8522 0x336066800e85b3 0x3a11dc2910475 0x3c400740e781ce) (w 0x224c4f382e6801f 0x2f243e740f1864a 0x189412d881e8523 0x369c14f425b8bee)))) (q (q (q (w 0x63c14f40e381c6 0x44408686ea85cf 0x1efe06c8dee821b 0x184e309857b133d) (w 0x3a0a3e6c26f1125 0x135c26888e70afe 0x15fe19288450c52 0xd543ea84c105c5)) (q (w 0x153642287230a9a 0x372428c84cd0c51 0x15fc26387d508ca 0x2114391854d0f86) (w 0xc942ce87db0a52 0x1a022a6ccb50fc2 0x11dc26e86cd0392 0x2d4c2708b1b0276))) (q (q (w 0xa143ed88991632 0x7c209dc3250b3a 0xc9409d88990a9e 0x19c1a989de8277) (w 0x286c2708b010cbe 0x18a426884d7050a 0x1f343b182770b3a 0x31c21a9c3250b3a)) (q (w 0x170c62d82d5137a 0x261c4e08caf187a 0x1f622bfc5f70432 0x197a3fbc29101ee) (w 0x15f464f8daf142a 0xc144b78794903b 0x158622f8560904b 0x357a13ec2ef04f9))))) (q (q (q (q (w 0x20a62be85850426 0x1fca415c59d1825 0x20b640288070aee 0x249c65788b9181d) (w 0x2e640c38456906f 0x61e082856d0c42 0x13643108a6b0841 0x29842be809d05ae)) (q (w 0x168c0c3855f0f8e 0x41430187cb0b4a 0x61e4408486813b 0x61c04e81f50ed9) (w 0x17dc15887c90f96 0x89449b409d8f86 0x1f242f3809c830f 0x152c4cd89c08843))) (q (q (w 0x1372210c3250842 0x189c23a86af0d92 0x1d543f044758bae 0x118e07b8462890f) (w 0x1bea2b6c1310e5d 0x29fc32f46af959e 0x1f8c07d81da8df7 0xcf64ee833c83b7)) (q (w 0x1c6428284d307b1 0xf663b78771076a 0x64c2e9855b0e85 0x156e14f829b031e) (w 0x582136c26b04d9 0x34445f748418972 0x212e21e8335866a 0x167c1be895d08a1)))) (q (q (q (w 0xf643be484d89a6 0x217e2ec877a87b3 0x1dbc30180f7061a 0x1df424c83d8861b) (w 0x188a1ecc4ff0266 0x182c65783c311ca 0x19e41eb46238bee 0x4ac10f82411582)) (q (w 0x1dc425d817902ae 0x35841bb85490c9e 0x180c1da87370eee 0x1540d982fd05de) (w 0x111417c82e90de6 0x4cc5de88370ee6 0x1db44c384db0eee 0xf5e2228881010a))) (q (q (w 0x182c657893b0375 0x17dc3018777076a 0x136c1eb8321064e 0x155a0ddc445130e) (w 0x109431182fd1852 0xddc4d084510ba2 0xc9c19081bb0c42 0x11142fb82b10eee)) (q (w 0x20dc2a48ac08377 0x136c2d580851302 0x207c4e0837709aa 0x6ee22287770376) (w 0x2d0a158c66f0681 0x2c9c1ca86f90802 0x11741b88441069a 0x117c275891501f6)))))))) (q (q (q (q (q (q (w 0x117c25584430956 0x182c2fc83fc87af 0x1df43bb83b512aa 0x120425d83fd8e32) (w 0xf5c1ee89bb0886 0x3ec2a8440188be 0x1c644c0811b063a 0x37ac37c84170322)) (q (w 0x31c1eb84e908be 0x5ec01b44018802 0x12e41a68b270df2 0xf5c200877d12ca) (w 0x5f4428403788be 0x12041fe43d78976 0x741eb817b10a2 0xf5e01b876f07ba))) (q (q (w 0x1dbc22286750e31 0xff61eb86f9006e 0x1bcc224834d164d 0xff425d8445171e) (w 0xdc3b783d70df2 0x1794419876887af 0x5ec00685950c6a 0x31c6f586f90832)) (q (w 0x12ac00e85ed0886 0xff601b876f07ae 0x6442f480b90ee9 0x37ac3d786f90ed2) (w 0x111406386f30dca 0x2e61fe80370ede 0x5f429184f10c69 0xd3459386f90322)))) (q (q (q (w 0x742f680b90892 0xdc3b783d70956 0x13c43bf40b987fa 0x26d4687879913ee) (w 0x1be45a18777099a 0x2e438c83b50cea 0x741eb84ab07fa 0x2e601b876f088a)) (q (w 0x1dfc1f78689124d 0x1ddc03b87690bca 0x1dbc22280b90682 0x7438c83b5006e) (w 0x22c21ebc0370ede 0x1da4316824103be 0x1b542f4821f007a 0x15401882370256))) (q (q (w 0xbe40ad8157125e 0x1ddc17482ef0de6 0x387a018c7750e6e 0x22f43ba803103f6) (w 0x12ec3bf85f70376 0x1dbc22283d702f2 0x1242894031806e 0x68c19f8c810516)) (q (w 0x1b4c03b82b9057a 0x1ddc2f28769020a 0x111430d876f09fe 0xc405c80370ede) (w 0xaf401e81de8347 0x90408286d300ee 0x24bc3ca87690daa 0x6c40da81b30bca))))) (q (q (q (q (w 0x1bcc17c82fd00aa 0x186c0d182e905de 0xf5c25d81790062 0x111405c87370eee) (w 0x1dc2018c0370ede 0x1dc201bc031191a 0x194203bc0310e36 0x10c32540b9820a)) (q (w 0x115c55d811f0347 0x304424283a50172 0x11143bb89b50a0a 0xc43b880370efe) (w 0x6cc02a41b580ee 0x1da401b8d2c8367 0x32c58081de8377 0x82c142891d0f26))) (q (q (w 0xddc151420b8f22 0x311403483a48547 0x2dcc1518b33092a 0x6ec1058657051a) (w 0x46c55d811f00c2 0xf64222842d0eee 0x133c03b801d0896 0x2e40188771036a)) (q (w 0x1dfa01bc0370efe 0xdc3b780698bc6 0x89454186fa80ef 0x8a41a38495090a) (w 0x17dc17c89271252 0x6d626887448173 0x2e20ddc4f30e81 0x1dc01887710eee)))) (q (q (q (w 0x2e62628ae680ef 0xac410f824104f9 0xe94356812b046e 0x120424a815702b6) (w 0x377c32f4157836a 0x22942848c01077a 0x17dc54181b502ae 0x1dc20abc7370eee)) (q (w 0x2d9a0dac031115e 0x8dc54483310226 0x6d4240815b07fe 0x1cdc02a81570efe) (w 0xc4c37280310ee2 0xdc3b781bb00ee 0xb320abc47907ba 0x17b439b83310b66))) (q (q (w 0xdc3b781bb0062 0x121435641b588f2 0x1dfc49382b1092a 0xba40ba8305036a) (w 0x1ddc23c83dd02ae 0x1dc403b86030e6e 0x283c37c41578062 0x25413380ad036b)) (q (w 0x1b5400782e9068e 0xd941e983c70362 0x13141ff834d06c6 0xc43b8873702ae) (w 0xdc3b780770626 0xffc1a68a0e801f 0x2fd2056c0310ee2 0x5dc37c80ad0902)))))) (q (q (q (q (w 0xc43b88077001e 0xc40da8770801f 0x1b540898514815b 0xd340568177005e) (w 0x12cc279812d088e 0x1dbc189800f0762 0x3e03b86e5006e 0x142432683e115b1)) (q (w 0xbe24c860b0bf2 0x1dc40078719076a 0x1dba007c6030062 0xa3a03bc0370bc6) (w 0x1adc3be40ad806e 0x2b403b877f001e 0x2b61a68d5a801f 0x1dfc3bb86970c3d))) (q (q (w 0x1dc401b876f00ee 0x3e00787190062 0xc600785dd0ef5 0x16742fb8b530ed1) (w 0x3c3bd85db0eea 0x3c2ef877a806f 0x12ec36c4037806e 0x4b633a86f880ef)) (q (w 0x18c428e815782f6 0x1dfc2dc871908ca 0x6d6007877b006e 0x1dfc2dc81570e31) (w 0x4b20abc00f0ef6 0x12ac0ab8521082e 0x18c42dc8719036a 0x1dec23280370efe)))) (q (q (q (w 0x26a46e34037801e 0x14740bd8e450df2 0xdc35c86330972 0x1dec23285db0eea) (w 0x3c42f4037801e 0x1dfc646876e825b 0xdc3b88031025a 0x39d4186877e806f)) (q (w 0x3c3bd85db0eea 0xc43b78037099a 0xdc26687508063 0x3c3bd80310efa) (w 0x1dc401b84f10efe 0x3c3bd803107f2 0x18a42f5862c801f 0xc63b7859d0c36))) (q (q (w 0x9dc14c822b0b85 0x118c018403785ea 0x4b658f800f0eda 0xcfa0abc0491851) (w 0x6d613b85c3045a 0x1e20ddc7650689 0x36bc29640798826 0x4b4034420b8cbe)) (w 0x25b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139649050722388),(3,544756791260619565993779429509),(5,163),(6,14631420108),(7,14295564328),(8,67103315912816914985099409),(9,2515281264670054772203525608423452),(11,9445746394416463192209),(12,9798992004),(13,4685950432364330410024),(14,139102516093015),(17,477434892519923741),(21,1139537164662710374),(22,9335065927771961303124),(23,68725986787357),(24,6198678022550243164200),(25,70126146921143557438939268),(26,450567),(27,60476696707117),(28,139652406165606),(29,59243416400315122732539956),(32,262468980880201815603684622340),(38,1026907036435193956),(39,8412422443576889213028),(41,15436669071),(42,103365100077108),(43,62870636581019528467644549),(44,999917878961823879),(45,69825901346886),(47,1139536064345866327),(49,1026938377012428841),(52,118208775307304),(53,2751643665),(55,15368265745),(59,1013428677709635636),(60,120957017759761),(61,123325043899433446439223325),(66,8120885333),(67,32038821863774984626946052),(68,68725986951197),(69,262474421304563426528397156373),(76,138552828133500),(77,567510184340676663),(78,7896161296496068296759),(79,1026874047126208553),(80,279256165937225769),(81,117108525670534),(82,572025878663061589),(85,4685950432911267635241),(86,13221224527),(89,7674638256168252833927),(91,549493036112060435),(92,64382863906313925882445969),(93,3422707720),(94,1819524075560099884),(95,15101288605),(96,307042378892522854974721736748),(97,572013781216280623),(98,218256749535255),(102,9298118361792853803060),(103,88255274419400942389723140),(105,26642382866),(111,69827377619015),(112,46733808017437),(113,46733271146501),(115,631416521395998294261552521268),(116,2150190451166623618250239922814980),(117,117107988783156),(118,86321663090740),(119,3911164660520807800852),(120,1819524075560034333),(121,117107988668468),(122,3910989000342117949462),(123,16979255381),(124,954845044417790005),(131,2150190451166623604740542028767236),(132,2150150837689829395888759013261316),(134,963870935705747542),(135,572025879400980509),(145,3691151367),(146,563009333156831302),(147,103907406004244),(150,968366285774372904),(151,1144031967324389497),(152,963886878959804444),(154,15502860341),(155,139653479907382),(156,222108462800925),(157,64682217286300927021998133),(158,55531847393350),(159,3911115110478942494749),(160,68727664648200),(161,2576128490155799539095554232467460),(165,1035945576267456614),(166,2150190454491280280136915548954642),(167,2515281263461055165612601662619676),(168,1139537163924217958),(170,314473948358581881094726598732),(171,262464748901864310168371920935),(174,68007870329103000978653317),(175,8080633274370245238932),(176,1139533865389334624),(177,8302016734450324480084),(178,1139536064412590180),(179,32039854985043496782700550),(180,5704736821),(181,30225359338372845508296710),(182,563009331076177940),(184,557140121031258947366996328593),(186,103915459944500),(191,1013428127953821748),(192,16913375373),(193,95119098552372),(194,68727664648261),(195,55531914272813),(196,7382474797),(197,69827377635407),(200,68010268680586249578455185),(205,486444291670253573),(207,10773132750418941878276),(208,10773348923201055662084),(209,1842011281465352196),(210,103366442385460),(213,92919806599220),(214,125905424130100),(216,68916889244796380622594100),(217,1031427680371900468),(218,7382482989),(219,1148557008301629481),(220,1026915284316102788),(221,507949),(230,10846928735012546469894),(231,10847144907794660253702),(232,9335174022963675234517),(237,626465669851691874997475393559),(239,262474118076930293647676858374),(241,572016533216993321),(242,207989644148403042586919583750),(247,311994441502579288907440308268),(248,69825901150270),(249,563017029469773901),(250,5838921769),(251,140203168415798),(252,67625804152854),(253,69827377463351),(257,623988277066311086771828523061),(258,3911164658871674519556),(260,6241755206),(261,2535563669437339004804614599327788),(262,38085074311363111413989420),(263,5152301558848911588035202412298375),(264,563017031013466157),(265,1319612968828518444),(266,8389304397),(267,1139533865390080096),(268,68727664918605),(269,222656809050118),(270,56629077106735),(271,102266259734690),(276,69827176136751),(279,8389484636),(280,101166076821556),(281,68726859538480),(282,69219120623130597913763988),(284,9445872501801958703156),(285,623989789994527079329942306869),(286,76171071383292465822990389),(293,66498779238544706290983046),(295,30240126828564),(297,4685950429615417294901),(298,32040260853936718946353172),(299,103366442254388),(300,68725651243067),(301,314474552821491685660534865982),(302,101717040758837),(303,8191183131675536392342),(304,846777896022474804),(305,9298172442926566744188),(308,11953940565910712549380),(310,56630217924649),(312,311998672742925430359631446092),(313,68724845813801),(314,8388976657),(318,1842040974185308206),(321,8523472937),(328,116556286443604),(329,55528894308360),(334,4685950431813769289781),(336,103916265185332),(338,101717107875892),(339,139100905775156),(340,139100905906228),(341,68723033841693),(342,1153060607592996916),(347,33539064520742),(351,1139538264442904628),(353,1139511871331672116),(354,1116993323036344440),(356,136901614182452),(357,1139528367697264668),(360,58279955193885),(363,33539064520726),(364,1139527816867717172),(365,4612163453320041930772),(366,463925743039709225),(367,55528894341140),(368,6198669009303070220328),(369,77380587498685013277835317),(370,76774980719648480066453646),(371,270245117720600596),(377,69826102353942),(386,851275997957562420),(387,12281954406),(388,1139514621251829812),(389,7181353014),(391,1031425479670800436),(392,1139529467276009524),(393,118208037281844),(395,572016533216534565),(396,37480611550193828399554588),(404,68726859538473),(406,1819512527265316893),(407,105015642783906),(408,140200551743650),(410,224855966785577),(412,69827176300591),(414,262473816841743702751833014276),(417,56631627317295),(420,21104029996758301810114578389641150510),(421,216057591799814),(425,4685950432914086223925),(430,1819524076835520565),(431,69827176153135),(436,125358554316997),(437,1013430876867567812),(438,125358017388676),(439,2535563670948754556267826742935596),(447,21103644623545471408499245237739520039),(452,126458200178887),(453,563006585048571945),(454,423386199232225349),(462,224855832305670),(466,1837526928123871308),(468,572025879267155997),(470,562996686692261908),(471,30240126607365),(473,6912786479),(480,972894630654484501),(482,623993416771931880021937856634),(484,68723168157716),(486,3691421701),(487,986407079945412756),(490,963856087936049173),(495,53332421566486),(500,38387453479846891496267846),(502,9445872500154771120212),(503,8523538511),(504,8388943901),(505,62568405198181712555810952),(506,1044962115666501687),(507,1144050659022061655),(509,8389091383),(511,990909029164490804),(513,30830781591473526803578884),(515,11953940565911384195142),(516,6510190621),(520,633900261816929527804703006813),(522,1121520016569172125),(528,954832948380205111),(533,69218862224589580804358277),(537,77380587534781988810170528),(540,8302021207809422663822),(542,1837537374558232663),(550,7969952787935406104636),(556,86321663098932),(557,8707908163813171175630),(560,29140346839060),(561,8322211925),(569,68727664525357),(570,21103969129722450078963269558885302290),(572,981897982156013608),(573,8412422442476639387748),(574,8449622214436684669076),(575,954855486757838888),(579,138546787303478),(596,307041169708493863709275947036),(600,139103053717710),(602,2515281263461018231586559636373532),(609,262473514794783262530454724612),(612,963856090553565245),(613,123709890871453),(624,69826370822199),(626,633902377437140877203553362065),(627,1026939476591665204),(630,9408956494009484279928),(634,140202431127709),(636,1144014920800567422),(637,572025878931578965),(638,127008626180150),(641,38388006958742391746936878),(645,7859141733400089698356),(646,1153060607928541236),(647,563017030409297997),(659,213861857525859),(661,68727664844845),(663,55531981676597),(664,98531217853265364201881677),(667,8412548518521824772136),(668,1139547059529613432),(672,59380406648917),(676,69827377602630),(678,5192913417356609034211071894151221),(680,1013423728363749521),(685,32040334519311974749339654),(686,572017632728301606),(688,69219305198682468769243342),(690,828762948495523990),(691,69825901084731),(694,1117010369560412188),(697,7181492294),(699,69827377799260),(700,68726255222843),(703,572025879535648874),(707,2576175538225186111841110199746604),(708,68726255362056),(709,3911115114327367581751),(710,13429788191944442740780),(715,4058747614811174461495),(716,138554371571884),(726,309517048569435384261571362857),(727,13503584176538181550126),(730,139654017630414),(731,7933059301438864654364),(732,1148554809278374045),(738,486432743375577096),(759,136904230830134),(762,1139547610023633080),(768,1139547610023633084),(771,70126146709430937800056852),(775,391859351230799900),(777,9445872479806021214293),(780,178676478173188),(782,5369282567),(790,1144014372185038888),(797,213856219611140),(798,100065222295606),(799,216055242866692),(800,53332421566534),(801,136349106503689),(802,1751958533056086060),(803,222652312633348),(804,3318039),(805,224851335888900),(809,9335079439120800653364),(810,3252501),(811,25389360799403214108672004),(813,3252503),(814,3173083187703512612868),(815,32039854985043497118449708),(816,55528894382125),(817,360322608497287190),(818,311993534808183059337116778572),(820,3252517),(822,3350821),(824,3252519),(825,162179911401478),(827,3350823),(828,1769972931565568044),(829,14646976032994075500562),(830,1783483730447679532),(831,68725584339004),(832,1819512527466643500),(833,1842030525603495980),(834,8456593494),(835,1751958535203831884),(837,103366442131508),(838,2515281262856555294755444435763204),(839,307041168527758110209454997532),(840,136353871282296),(841,161085299392611),(842,6913040431),(843,572015433302335517),(844,1044961020785573968),(845,3556950021),(846,3252549),(847,3318085),(850,3252551),(851,3285319),(852,3318087),(854,1824016129241759820),(855,8214690364031748017880198472384556),(856,1783483732595425356),(857,218259904036963),(858,224307217989731),(860,16913473660),(861,1031427681043161140),(864,307041169819187842248950251548),(865,3318109),(866,67102135271651103778979985),(870,3318111),(871,136351858475049),(874,756685010740740136),(875,963886879765110824),(878,26642399250),(879,8523276329),(881,9371959419221404950654),(882,117108525670452),(884,3726625146244541251604),(885,963850593599782998),(887,4095641104608263618604),(888,9372080965826292457557),(890,6778568709),(891,69825901379671),(895,463924643527835657),(902,32040113316027771239153673),(906,1837528577726980174),(907,3910957466896644104198),(909,6510272591),(911,6198813155830515793960),(918,67627347927078),(922,68726255427661),(924,1031425480274780212),(925,37480722248663321169739820),(926,8389484597),(927,1031441425005322292),(929,262461424171356899302904479748),(931,1153060607123234868),(932,110016271317446433922424869),(934,9371981886633818906665),(935,68726255132717),(937,1116978477548609557),(938,138552894521398),(939,53332153065494),(940,7637744768020833730696),(941,262461424171356899304313880582),(942,55531511914532),(943,1024045),(944,1144032512986611838),(945,7382769712),(947,218259971039241),(949,1117012568181407864),(956,2535563673064669874986708757757996),(960,6788964824610383765556),(961,140754468700333),(962,4686035977114797539334),(963,69825364361264),(964,558512881428783188),(965,1040457421158686772),(966,572013780746477605),(967,3557138461),(968,3691372566),(969,8389042221),(970,9408623198495906701364),(971,8560320691076481712180),(972,222653050929158),(979,8389402701),(983,32989040254996),(984,1139527816062410804),(985,1139511871331786804),(986,8389435409),(987,250093509938992619872183500836),(988,959370087072161844),(989,1040431),(990,1116972980930379896),(991,29140413915141),(992,1144039658134085701),(998,8523276335),(1006,1153061699252314167),(1013,47832446869511),(1019,9335088446873300566118),(1024,56630687752199),(1029,507921),(1031,3910979989841844944900),(1033,43984559145005),(1037,56631157776466),(1038,309517050082190008140412862508),(1039,69827377741886),(1040,76774980719650129333895310),(1041,563009333223923780),(1042,5172559195142712144406017662394420),(1043,69825297276990),(1044,309517956960900548364993863684),(1045,69825901027350),(1046,9372081023009688436828),(1047,1819512527667970077),(1048,463918594066391081),(1049,5838921748),(1050,69827176489022),(1052,9445746396616225120416),(1053,60478508638253),(1054,34088551882774),(1055,9371909859826039488560),(1056,9335047914476721348704),(1057,32988906012701),(1058,3691421725),(1059,60480052568134),(1060,32040076422541273759072332),(1061,4612163453320042029097),(1062,56631359103055),(1063,1044961021859758229),(1064,8302025743848468381841),(1065,224857241894961),(1066,69827176415287),(1067,335910),(1068,1148557008301686972),(1069,1139514066327961648),(1070,16711139414),(1073,1139529467276009619),(1074,1810529),(1075,138554371514557),(1076,60480052453383),(1077,463924641380319239),(1078,572010484829167636),(1079,69825498669118),(1080,56628540153892),(1081,1148557008301629628),(1086,491561),(1087,3394583752918373408805),(1089,450607),(1090,2150190450259744745562835697844228),(1091,9445872500154973225117),(1093,1117010915222388856),(1094,32989040255012),(1095,68726255222820),(1096,69825901404205),(1097,8523276336),(1098,139102919516317),(1099,56628540219439),(1100,34088551882790),(1101,1139514621251829917),(1104,55528894308390),(1106,69827377856604),(1107,69822679785510),(1108,794718),(1110,1026920778988101686),(1111,794716),(1113,507945),(1114,8389042224),(1116,68725852823612),(1117,51682885550135),(1118,8389607469),(1119,68727664451629),(1121,8389042217),(1122,5369282601),(1123,1139536064413335652),(1125,55531511914578),(1127,8560320664684242878556),(1128,218254266122244),(1129,68725651447861),(1130,5369266181),(1131,335892),(1132,68726255534148),(1133,136351723798648),(1134,77379554490081266919276701),(1135,4698177577),(1136,319495),(1137,1026920776303419446),(1139,7382859873),(1140,1044962114592628775),(1142,6510133289),(1143,46732935602212),(1144,88859848225856477404135430),(1145,633900261816965561004399952017),(1146,563000534983155732),(1148,68725986992181),(1149,563009333827764284),(1150,68725651431484),(1153,436895897662758932),(1154,140204376522854),(1158,722987208006830026910370938884),(1159,53332622876701),(1160,55531042119757),(1161,8191340761509778399374),(1162,1220630),(1163,6715317457704702353462),(1164,118211727753270),(1165,47283026960404),(1166,30240126844950),(1167,118761550749717),(1168,47833453879334),(1169,1044961021926867077),(1170,335894),(1171,69827377725500),(1172,68727664902197),(1174,55528894357545),(1175,8117526762517664342163),(1176,1144002826575265808),(1182,8523276305),(1183,38085074455495893823635532),(1184,6936818032816577216652),(1186,4161241129),(1187,69827377741879),(1188,572025878663061559),(1189,26642669588),(1190,8486511133005321789481),(1192,17614238553308646610013939407760965636),(1193,1144000075715485717),(1194,8389001245),(1195,56631426146372),(1196,562997787881807901),(1197,3221561382),(1199,495452589698629654),(1200,819740899793092629),(1201,68725315903517),(1202,1139534415213011140),(1203,4697759752),(1204,7674638264415596716168),(1206,46731995824133),(1208,125905088127045),(1209,60480052568102),(1210,69827377668125),(1211,10847144930335655264275),(1212,26642366473),(1213,1148557008301424797),(1214,6789226047682825166935),(1215,69825901404198),(1216,8389115933),(1219,69827377872990),(1220,3911124121526621863942),(1221,68727664844860),(1222,68726255288356),(1224,4685950429614880497685),(1225,8781474434586324025489),(1226,47831507435527),(1227,56631157776406),(1228,1823988087601127430),(1229,1035944471051493460),(1230,56630687973398),(1233,60480052453414),(1234,247614305093047989055162392584),(1237,30830560059390264262836228),(1238,477411799822737414),(1239,69826236964912),(1241,66497856797758229383905413),(1243,56631627538470),(1245,1139534415280119956),(1246,69827176046639),(1248,69827377872958),(1249,1135007172124975158),(1250,1135033560404377661),(1251,1135007721545826428),(1252,436899747228983351),(1253,126458266435638),(1255,68010268414839232853581966),(1256,68726255394893),(1258,69825297080375),(1259,1548336),(1261,563009333827960868),(1263,6510116872),(1264,6375989296),(1265,572010484829167671),(1267,69822679752751),(1269,262474420308376188456381071364),(1270,7181475876),(1271,218256749289476),(1274,1837526928593731665),(1275,222109872504892),(1277,1946222597),(1278,495452590638030889),(1279,30239791325192),(1281,876592),(1286,9150287691929185353813),(1287,6510116881),(1289,9150598490336890331256),(1291,8389361723),(1292,47832917008403),(1293,4161200147),(1295,53332421550148),(1296,69825498669085),(1297,69825498669141),(1298,391851654649405462),(1300,34638307655721),(1301,8191322747111268819079),(1302,6510256205),(1303,1139534415213011077),(1304,1153060607123488925),(1305,136353871233126),(1308,16979337264),(1309,222653050953734),(1310,69825901404230),(1312,15053020599040051159118),(1314,68726255427644),(1315,69825498570814),(1322,876624),(1324,16979337257),(1325,68725986992208),(1326,16912310332),(1327,69827377799228),(1329,5704589317),(1334,59380540940356),(1336,55531578957860),(1340,38085074455497543091077196),(1341,454917444675936324),(1342,56631627628551),(1343,69827176439887),(1345,8523849787),(1349,6510207044),(1350,450407795049955357),(1352,3691323399),(1355,7248412689),(1356,55528558764037),(1359,972895727079120967),(1362,7181475908),(1363,69826370846779),(1366,626466576767534610095530999953),(1369,309517955263777574485663825926),(1371,3691380777),(1373,180229),(1374,50583642480708),(1375,9335169515514481582200),(1376,314474552821487180410968842286),(1377,56631627382820),(1383,14942434715138039472204),(1384,14610393321811267543116),(1386,68726255386672),(1388,68725987065885),(1391,9297978721614351212598),(1393,83021651173429),(1396,7674638264415596716172),(1400,29139474219027),(1402,68726255534157),(1403,12027736550504988786756),(1404,56631426293839),(1406,56628540227631),(1408,2150190451166623604740542028726276),(1411,88255311515560969450618884),(1412,123315045764145496264917068),(1413,8523317303),(1414,828762947890700311),(1416,68726255288373),(1418,3910957466896644096006),(1419,130298906689604),(1420,6913015887),(1421,69825901346878),(1423,69827377815646),(1424,32040002613045330979684356),(1425,68726389776452),(1428,573457),(1430,68725987041367),(1431,68725651382332),(1432,68725986926652),(1434,52232909922324),(1435,47834259308599),(1436,1117016417612955768),(1437,3557007382),(1440,68726255427637),(1442,1153061708313141438),(1443,123159329751237),(1445,222108462841911),(1446,3911124121526622322708),(1447,1139547610023633044),(1448,8389115957),(1449,69827176546359),(1451,9445881507353825247377),(1453,999917878962151559),(1455,69822679760918),(1456,69822679785494),(1458,180241),(1460,1013428677709635732),(1461,47832447131668),(1463,69823015346224),(1464,68723033915421),(1468,69824827285557),(1469,901137),(1470,138554371571901),(1471,7382630441),(1472,68726725247029),(1473,68723033915428),(1474,1548350),(1477,1148557009039925468),(1478,1148557009039925461),(1479,491537),(1480,262474118076966323544475885574),(1486,9999933495),(1488,6912925715),(1490,88859848212345678522023942),(1491,68727664648262),(1496,1139528367697477686),(1497,9408979013657022922912),(1498,10773132750418941878293),(1500,56630687997974),(1501,1139534415213011092),(1502,60480052568151),(1503,55531042127892),(1506,68723637919792),(1507,631424381738385787204207050768),(1510,1139533859148005463),(1513,9445746396616225054880),(1514,69825498677335),(1516,876641),(1518,47832446959624),(1519,8302034751047588880529),(1520,51133398310982),(1521,38085074460002242498510924),(1522,76771438557433324471173196),(1526,97927603565741934511702065),(1527,224853684822022),(1528,633900261816965561004399501397),(1529,10773348927599706152964),(1534,5369094183),(1535,37480759142159166646894668),(1537,999917878961578119),(1538,69826371084375),(1540,572017629976780822),(1541,382851053470777349),(1542,314468810017979606455237853228),(1543,269902968640626434002379194396),(1544,6510329933),(1545,69826370789398),(1546,16710942774),(1548,30829305680793252013326340),(1549,1571814550109012044),(1551,50583239294995),(1552,56631425810439),(1553,32988905766917),(1554,136901412503606),(1555,16711139382),(1556,262460819745340580137078677510),(1557,572017631654699070),(1558,16711139430),(1561,1819512527600934953),(1563,262472305979671137239970709532),(1566,69827176529999),(1567,7248404528),(1568,140202765762656),(1570,14610298741271156154444),(1572,47832917008437),(1574,454892702644117512),(1576,69827377815614),(1577,572025879065829424),(1580,52232909922372),(1581,68726725271643),(1582,8389492795),(1583,4612176960270029504558),(1585,60480052453427),(1587,224855966539780),(1595,238717171281338376),(1598,77379554490085665703985309),(1599,455617248938158368798257373254),(1600,47833453936695),(1601,32038821854768883340197892),(1603,11879309367),(1604,563000536660934676),(1606,8523620439),(1607,140204376522806),(1610,441403896880578610),(1612,17614360175956980680733000241349042180),(1614,7248412713),(1615,68726725238869),(1618,3221561380),(1619,11073355817),(1622,463924093772226582),(1623,69827377856572),(1626,69827377815607),(1627,8389402709),(1629,69827176489015),(1631,69825901404247),(1632,69827176529967),(1634,4021845121114304888878),(1635,3691151379),(1637,68723436593188),(1638,25389988096791959916683270),(1640,55531041947701),(1641,8302025743299115614368),(1642,2535563674272304291895293711007748),(1644,68725584339012),(1645,68726255476821),(1646,69825901322327),(1648,55528357437448),(1649,563003285440184340),(1650,117110270566547),(1651,46730720731144),(1653,55531914666061),(1654,8523726907),(1655,1144038011215790096),(1657,5369266217),(1658,222108462858293),(1659,283753167957860360),(1661,7382630445),(1663,68726724976693),(1664,68726389776469),(1665,454916894853079117),(1667,8389115949),(1668,876585),(1669,88859811120683203371794438),(1670,1787976885586771972),(1672,5838807047),(1677,26391030702085),(1679,138550747054204),(1682,88255274414892394825711620),(1685,7181320242),(1694,7305658333200229924999),(1695,76472675441733133644497041),(1697,77078171661973341225738360),(1698,16912310325),(1699,1783483730447704105),(1700,13429788191944442880044),(1701,14610384314611744284750),(1702,222109872504885),(1705,56630687998007),(1707,1008906931979452512),(1708,3557138452),(1709,6375989316),(1712,69825901289527),(1714,855785096552431751),(1716,1819512527802261548),(1717,2150173131189928839054456491794476),(1718,572024227046481959),(1721,136904231075936),(1722,8523710511),(1724,4612172457768235868181),(1725,633902377325933420680353079318),(1728,1576329145255452749),(1729,1153060608197370013),(1730,307042379224654327991964663852),(1731,100615783956508),(1732,68725181440053),(1734,59243416400319521383055493),(1735,1819512527668027438),(1736,118478493705750165850341382),(1738,623991905946969001277527425181),(1739,9445872497402972487837),(1742,76171071383307859187179668),(1748,491565),(1749,6494042131851214160008),(1750,56631359103017),(1751,309517049787042102961060036652),(1756,136354944974902),(1760,12684615735),(1762,8523669521),(1764,9445872501804441968849),(1765,56631157776469),(1767,56628070391815),(1771,136354945024120),(1772,9445872500151751557277),(1773,14026653737),(1775,8523825199),(1776,122105418752059091603234853),(1778,16710983782),(1779,77379554490089513927573649),(1781,163857),(1782,16710983734),(1784,1116978477548412981),(1785,756690505009790997),(1786,727939572700690847966047551493),(1790,1139536614101983396),(1791,5369077797),(1795,125358352932996),(1798,1139534415614607388),(1800,3763527634444456624148),(1803,32989308690452),(1808,1031444175731146949),(1815,1139532766214004893),(1822,136903425769556),(1825,69825095983126),(1827,7674566190327542120583),(1829,47832447229981),(1830,2751700997),(1836,56630687752233),(1840,1153060607929000124),(1842,8523210793),(1844,56630687858729),(1845,3557105669),(1848,140198202359836),(1849,1787944996394024964),(1850,69825901346903),(1851,56631627538511),(1852,38085258972461381534007340),(1853,6510329935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739357 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181a147c0dd1bd5 0x1dba14cc2f901ba 0x3c3b6812d1b96 0x3c2f386d6825b) (w 0xa8e3ba85db0ef6 0xac665785850415 0x56a096c12d0545 0x1702151c07d01da)) (q (w 0x1e6407842b9880a 0x317c5168bfe81e3 0x103c26884d711ce 0x1dd42ce800f0eda) (w 0x17041128678859b 0x137420586c70b8e 0x167422587771092 0x8d4008862c861b))) (q (q (w 0x104c37c817b1be6 0x31c30d84cd0e6e 0x11bc55e834d166a 0x1db409684770c4a) (w 0x179c3ba859d001e 0x1cec19d820a8023 0x442e385c1044a 0xc341cf84770c4a)) (q (w 0xb343b8859d0eee 0x179c3ba8529025a 0x1a62105c00f0eda 0x82c6ad8405069a) (w 0x1dd42ce812d0ad2 0x1dd2105c5dd0bce 0x1d8a112c3210ace 0x1cb211ac59d04de)))) (q (q (q (w 0x1dd2166c33917fa 0x16741664235846a 0x102c0088848859b 0x112c3bb82cd07c2) (w 0x82c11a87710eea 0x4609685e7044a 0x4b64de82430e59 0x82e1f0883b13c1)) (q (w 0x1b5c008c01100d1 0x2cdc3b44225801e 0x8d620f83770bbe 0x1dd43b6830d8ede) (w 0x44112877b0bb6 0xbdc3d74011801e 0x1c6417f8c88844b 0x44240800f0eda))) (q (q (w 0xd96007876d1be6 0x46c090803f1311 0x1db424087771be6 0x12b423c83dd001e) (w 0x441b2877d097a 0x31c0a3825686cb 0x44c04b898902de 0x13a41ee8481007a)) (q (w 0xc3c36a41478a22 0xc4c0a3871f02df 0x12bc23c8777059e 0x13043be82e1097e) (w 0x2143b780110902 0x51e007876d0ef6 0x31c38f803d1311 0xc3e007876d0eee))))) (q (q (q (q (w 0x2143b785eb028d 0xd94007876d0ef6 0xb3c189816e828f 0x4424082e10bd6) (w 0x51c5ad800f0eda 0x2143b784e9061e 0x12bc23c83dd0ef6 0x13043be82e1097e)) (q (w 0x1db4008848106ca 0xc343ba4147801e 0x3c3b681470bb6 0x20f20a3c1470bba) (w 0x420b7c899008a 0x460a3877110ca 0x51e21b83b91699 0x10d2170c5e70ee9))) (q (q (w 0x4e21b8b350026 0x31746ba8c3d1039 0xc362be85f7117a 0x14bc0cf8025177d) (w 0xc3e299853b0ba2 0x11bc018c03105c1 0x1dcc23f844b157a 0xd96007876d0022)) (q (w 0xc3a1cfc7bb1989 0x84e1cf8d750426 0x17fc190883505c1 0x3c3b687770426) (w 0xc62109c0110ee6 0x9dc2a085c9081e 0x356c01842e18b02 0x4cc1b282e10426)))) (q (q (q (w 0x1dcc186847f0896 0x1ddc007876d0022 0x2c5c30b403180d2 0x21fc3ae40698b96) (w 0x176c11a87748427 0x3c3b680850ef6 0x118a018c0310ede 0x35c374423592c6)) (q (w 0x11fc070c0e105c3 0x3c3b680110ee6 0x379a007c0310e32 0x265c3ef401189de) (w 0x2a9453d833c8063 0xd54297819d0426 0x32041928e3c8427 0x1fda186c0f706ee))) (q (q (w 0x1f0c2ed85ed0c26 0xb242fa87f7061a 0x17d446385db0bda 0x286c078430f8592) (w 0x221a18cc325006a 0x1a40978855099a 0xb8409884c112f6 0x1f4a19ec7c306aa)) (q (w 0xd406480f116ae 0x12b470681631066 0x4145b287010c2a 0x119c19e80f70f12) (w 0xc3c73088c70a72 0xbca0b1c1e10c06 0x3dc3c482f3820a 0x14e4317812f0c06)))))) (q (q (q (q (q (w 0x31c556430f8c66 0x189442a85a30026 0x4c40bd84c100d2 0x13fc49e82e10e06) (w 0x1f6c29c83250c06 0xc3c46387c306aa 0x18bc0f08539025e 0x3c2009c1630c66)) (q (w 0x5ec3298723006a 0xc9450d893d0e06 0x2c52078c7db0fc6 0x224c13782bd11c2) (w 0x194c3978325020a 0x4145b2870f02f6 0x3c400e8809102e 0x58c319862f0026))) (q (q (w 0x3c658588168027 0x743c482d10595 0x58e07b82a70c06 0x2eca170c2c90be9) (w 0x3c45c7870f02f6 0xa42078c4b905c2 0x3dc0788539061a 0x3c600982e902c6)) (q (w 0x2c540b1c0fd0f31 0xc2412080351696 0x3c43ed874b0e46 0x4e00982a705d2) (w 0x3c62328b9d1375 0x2de440b81791765 0x41459d872f0972 0x13c43f140f181e2)))) (q (q (q (w 0x1f646e485190a9a 0x1f7c2ed863308ca 0x4c25c80f10fae 0x18cc2a6885c81e3) (w 0xc3429c85db0fee 0x231c29c85db0fee 0x84a078c01301e2 0xd5466888ef12ae)) (q (w 0x84e142852510d6 0x286c23a85ff1601 0x6745c687e3064a 0x29b456189570af6) (w 0x14943ed866109fe 0x84c3e1828515fa 0x1f6c50d8c828523 0x21cc065812685c3))) (q (q (w 0xc9418f87e31602 0x1f0c148835905c2 0x2bf43ed86610426 0x4c142852510d6) (w 0x2472093c0f102ca 0x76e3a588a703b6 0x4ba109c16f03bd 0xd54171862f053a)) (q (w 0x1c8c26087db0f86 0x15ec6ba429185ee 0x229c0b781df0c2e 0xa4443987e3064a) (w 0xbdc17587230982 0x1f6c142866105d2 0x90c0b782e08523 0x17843f1883f064a))))) (q (q (q (q (w 0xa6c06c83d503b6 0xabc09381510522 0x3c40b2828503c2 0xc7c07441278026) (w 0x41462480cb02a2 0x3dc3018789026a 0x19843d7888d033a 0x266c09740e9850a)) (q (w 0x4d40a88bbd10b2 0x3a417482f71c1a 0x59409380f7003a 0x1f7a009c01301e2) (w 0x17e25c805f03a2 0x18c2ed8e590fed 0x4c007805f0a72 0x3a612082e480bf))) (q (q (w 0x70c3d889ad0e45 0x1c43ed895b189a 0x3c0b2806304f2 0x4c02f85ed059e) (w 0x4c00781f5055e 0x17841fa87d28027 0x17e07b801d0abe 0x4bc2cd862f1689)) (q (w 0x7418e83250b2e 0x17c0a883771902 0x17e00981f5001e 0x18e1958d6d1131) (w 0x3c03a80730f79 0x99c13c80a701e3 0x33b41938c0c814f 0x16746288b1f0432)))) (q (q (q (w 0xfa2093c5f7117a 0x6760c585a909b6 0x3a0e8c59d0ab9 0x27ac61041db8d76) (w 0xa1c14481930ab6 0x64e14d829f0ba6 0xe6c1ca801f0345 0x68e56f879a803f)) (q (w 0x1f8a121c9170f35 0x1e72148c7d301ee 0x1f5214ec79b010a 0x17643f142cf810a) (w 0x176c0e887d885c3 0x1f640e2885d064a 0x177c3ce800f0bb6 0xb962ef879c85c7))) (q (q (w 0x8e4186c1ad0349 0xb242ec87e31b82 0x8e617185df0f3a 0xc32187c32505c9) (w 0x3314473430d8592 0x21bc5538a470f9a 0x176c3ec830f0b3a 0x1f8c172830d0fae)) (q (w 0x18cc3ea82e30bb2 0x17643f18dc10472 0x1f6c1a9423985ca 0x17643f185db0fb2) (w 0xb92171c2e50472 0x17643f182e30276 0x4ee11c85db0fb2 0x3a11cc413152d))))))) (q (q (q (q (q (q (w 0x80400741ad835a 0xb8e16a8aa68403 0x1cea186c9c30c79 0x9143a1430f877a) (w 0xd1c01f83410f1e 0x35417b81210236 0xcf606b83ac8657 0x1c321acc5db0fb1)) (q (w 0x22bc22783990412 0x1e9407f840f1152 0x2143804365820a 0x391a1cfc7030e1e) (w 0x7409843ad8106 0x17d416543b18e46 0x1ff459188068597 0x7414843b59032))) (q (q (w 0x1e7400e8bb08773 0x22a42bd8664878f 0x103c3d282a70c2e 0x3021e9c7a9010a) (w 0x2a2c1f5826f06aa 0x94c49f82eb13c2 0x103c2838d591236 0x12443d280dd010a)) (q (w 0x3492060c483091e 0x1c44768d0b0092 0xd5c3c58bf3001e 0x2bdc1a688e306aa) (w 0x1e8c33686770d4a 0x168c2ce8a410d62 0x103c3d288e70b92 0x15ec241848f010a)))) (q (q (q (w 0xf4c24087a90c2e 0x120c0d180c1054e 0x22bc2408243091e 0x1e22060c79b0f52) (w 0x13dc5ad41a388c6 0x43608a810c8487 0x118a08ac1510fed 0x2402740a5814a)) (q (w 0x13e0bd88508013 0xb2a008c17b0021 0x256423142cb8bba 0x7ce0f9846287a7) (w 0x118a0f7c57103dd 0x5dc12543d792ea 0xf660be84e48497 0x4b200ac01501cd))) (q (q (w 0x169428140e7848e 0x91e17c816c825b 0x8a21f0c56f1051 0x5dc41242298bee) (w 0x6761be819c87d3 0x83a1bec58317d9 0x149453e4097812e 0xf1630183c4841f)) (q (w 0x3a140c281001d 0x60c00741a7834e 0xfe62b1800e8307 0x3a1fec55f001d) (w 0x9fc00742c7858e 0x1d603a800e84ff 0x3a039c073001d 0xa9400741ab8356))))) (q (q (q (q (w 0x74e0e9800e854b 0x3a0eac1d5001d 0x77400741d783ae 0x6a60d4800e83bb) (w 0x3a0d7c1af001d 0xb2400741d983b2 0x7f60fe800e8593 0x6e2007c1ff001d)) (q (w 0x7842b541b983c2 0x10060f0856883ff 0x3ba0f0c1e104b9 0x3d41a040ef81ae) (w 0x6b42a240f5868a 0x332c0228cd484bb 0x654450892d189a 0xbe447a419580e2))) (q (q (w 0x1c9c00487068883 0x27604e87d08013 0x1116225805f02c1 0x1241bb869b1831) (w 0xa0403a80b08893 0x308c195407f80fe 0x1cba195c0d505ee 0x307c32344519676)) (q (w 0x379440444578436 0x140419c865e88eb 0xce62fb849509ae 0x11de387864312cd) (w 0xeac1d3840108b5 0x1a84134447988ca 0x200c4d788da88ff 0x1ea423c857b04f2)))) (q (q (q (w 0xdac3ef88031cb2 0x11e623284b706c6 0x354397808308ed 0x6340d682f9053e) (w 0x1f7c401854706ee 0x12dc1b1836b08f2 0x11da241c465102a 0x27ec39744779426)) (q (w 0x25e46e2870f0106 0xe9435880ff18ce 0xedc40484db09b2 0x205c2ce895f1cea) (w 0x11dc1ed84831716 0xdac3ef880306ee 0xeac23284b706c6 0xc6c0ed87a887b7))) (q (q (w 0x2054169831f19fe 0x197c37782b88637 0xd0413b826f0636 0x1cbc17f880912aa) (w 0x167c15c431b902a 0x1834246831a8573 0xc6e40a872f05fe 0x11de2fc892907fd)) (q (w 0x1ac43508405080d 0x19c03089790c96 0xba4372815a8907 0x30dc0be860d1702) (w 0x13fc11c82b90e1e 0x11dc0998809085a 0xc6e23288150636 0xc6a23bc27f15d1)))))) (q (q (q (q (q (w 0x15ec2c781810b26 0x11e440183b707b6 0xc6e25b836308ca 0xede0ec82c50581) (w 0x20cc22880c70475 0x6042c98db9020a 0xff422d825d0b1e 0x12dc1b587df074e)) (q (w 0xd8c232831b0756 0x1b941f8872e8303 0xba46fe8261102a 0x1b3c0f68347031a) (w 0x1c413c81350bd2 0xd8c1b587df0302 0x606232831b096e 0x41459b854f1239))) (q (q (w 0x21404e423b8ba2 0x1ff41e28546813b 0x39a41c581f9069a 0x976216800506ee) (w 0x112c09a801d0229 0xc6e01281a0822b 0x4721b5c0cb15e1 0x248a021c043008e)) (q (w 0x7c21d3c3fd035e 0x77a1d5cb1b153e 0xeec5f1424d849a 0xf166c289ae8777) (w 0x6b411843db8b3a 0xa4013824e88b7 0x93e1788e16804f 0x115622a83e508a5)))) (q (q (q (w 0x7be13981ef0b81 0xe00180cb0e85 0x2c82139c1c5114d 0x206c2ea84250f7e) (w 0x204140823e88f3 0x60c0d241a98352 0x17b4060879e8933 0x12ae3238cf48183)) (q (w 0x1262254c2090951 0x302154c2a50552 0x214c1d244998bca 0x12be1118812895b) (w 0x1cec30b831f1709 0x82c1aa85c10af6 0x120449f8a8b07d6 0x22a4441850908de))) (q (q (w 0x82e2078085145a 0x262255ca1b0955 0x2f6430d85e30416 0x6ac02a420b8932) (w 0xc4c08984590032 0x82e65b820a8967 0x21343c88b150951 0x1f0c1b2880106ee)) (q (w 0x22a423782af0bc6 0x181434f8b4a86cb 0x27841f282b906fa 0x125431c87dd127e) (w 0x22a423783650c06 0x2f6410587c9115e 0x82e2f684990c36 0xd9604285e30fa9))))) (q (q (q (q (w 0x2a603e80750151 0x82e10583650f89 0x2bf4083cd59020d 0x11c62388c9486cb) (w 0xf6224cc1871ad1 0xec21ecc62f0982 0xa3c1cf83d90656 0x178c23387db0132)) (q (w 0xf6610580850bda 0x101413785a70b8d 0x68433386870c8a 0x5a4123829f0456) (w 0x19fc522821501ba 0x1cf417c80e305f2 0xd40b140e387b2 0x58e08d8883065a))) (q (q (w 0x143414e83b101ae 0x1f6c04c862f0bca 0x38c10580850bc6 0x20c047800c81af) (w 0x32047c0b3015e 0x23c059c419082e 0x19f410d894a811f 0xcec01a8a031ad2)) (q (w 0x86c06941698646 0x220c01a86810cfa 0xbf417781691436 0x105c0a28e4681a7) (w 0x244c0b9800d009e 0x5c408b80510096 0x2f7c2f28341063a 0xe7c0bc84f1002a)))) (q (q (q (w 0x17b419e8b8f0262 0x34c0ed829c8097 0x1f5c233804b05d2 0x178c0a587db1a02) (w 0x82c04285ed01ae 0x17943cd404b81c6 0x13a028c05f009f 0x13e27f861b0136)) (q (w 0x268a028c0510f85 0x13c3e440d3837a 0x12c2f187c30416 0x9c1d789de8097) (w 0x13e062811a804f 0x1ebc18f82771931 0x220c1428341068e 0x16440d440c5879a))) (q (q (w 0x38e2de886881af 0x93c14d821d0419 0x51622a84de822f 0x327c61f836f0b91) (w 0x5ce2bd854282e3 0x352c33f8b2f0d61 0x124447e8ce28353 0x8fc1e5841a8417)) (q (w 0x87604080b10eb2 0x872025c5e10095 0x103c4d5423f8502 0xd34411433d804e) (w 0x6b42a185450af6 0x20414080b086df 0xff41b7408182ee 0x1cc0898d3c8163)))))))) (q (q (q (q (q (q (q (w 0xfca089c38703ba 0xd440741dd8502 0x93c2be831a86df 0x19b43418c5d1996) (w 0xd1c21e879304de 0x25dc468431b85f2 0x311445443878ce2 0x9fc13243af8f4e)) (q (w 0x16c40eb83370122 0x178c2f2829c83af 0x3460688c1e84cb 0x2e2a19bc5e90f55) (w 0x25c464f43cb8b1e 0x26cc02a43d999b2 0x181422b40ed81da 0xbf41778d6902e2))) (q (q (w 0x9e4441887d068a 0x6ca0b8ca631522 0x7fc474417582ea 0x1bc4ad88c50b8e) (w 0x1be2f6827b0826 0x19644ff844b0215 0x48405a80450c7e 0x215c13c8071023e)) (q (w 0x33ca0d9c04b14c6 0x103c45788d7085e 0x6cc02580850faa 0x9ee13c8ab683ff) (w 0x2141f9c5e50f39 0x8ac39d441b8366 0x170c4fe8871077a 0x17842cd814b0b8e)))) (q (q (q (w 0xc7418f8323168a 0x264317804b04f2 0xef60258279068a 0x10141cc83e716fd) (w 0x5c41de43e780e2 0x2143ed81ff0836 0x24640b8c1b30096 0x39e20d9c04b04f6)) (q (w 0x10342c641ff85d6 0x94434a826d0b86 0x1f44370820d022a 0x22d419a82f505d6) (w 0x1f2c13c8345068e 0x7be2e281ee84db 0x12c3e2861b04d9 0x9b60d981710f86))) (q (q (w 0x20c408a884b0fa1 0x1f0c02587cb04da 0x9b60d981710f8a 0x12c13c8a390fa1) (w 0x243219ac1710f8a 0x346c12882490652 0xb6c17e866d04fa 0x9e41a28347087a)) (q (w 0x1f2c3e2826d066a 0x5c40d987c30096 0x9440d9805084a3 0x1460b887d102e2) (w 0x30fc30683bb08a5 0x16142e685f9193a 0x9b613c82fd117a 0xb6e0328d1b17b9))))) (q (q (q (q (w 0xb6c04382791451 0x994082827904da 0x14427f87cb0c36 0x5c40d987c304a2) (w 0xbf443e404b8096 0x21e178825880a3 0x5c6323821b198d 0xc8c18f82f90b59)) (q (w 0x28617c80a08367 0xa1457e81070235 0x1cc03a8018820f 0x35a4001864680eb) (w 0x166c3b180370676 0x12ac441831d0c56 0xe45484cd050a 0x41a017c2ff005d))) (q (q (w 0xde1e687af05d6 0xa083c1af0855 0xcf2001c027006a 0x5be50d889902de) (w 0x35142f686390005 0x99c02e81fc8007 0x94625a85088437 0x220c12cc7171629)) (q (w 0x2b449f4265806a 0xbc64f7891c84db 0x282194c9990f31 0x31dc46b40a18366) (w 0xd419441b380e2 0x9244f58b90866b 0xd1468d82d5044e 0x9e443e895b194a)))) (q (q (q (w 0xf0c12942d591ae 0xe4c02043bb91ce 0x234405a80ce8083 0x15c45a9830a819f) (w 0xd2c35143bd8aea 0x17ac3d443818702 0x20244018353081b 0xd4e2ee86910bce)) (q (w 0x1ce03981d91a79 0x106e14384ad068d 0x3262215c3fd0a85 0xf2418f8277004a) (w 0x2d441a38afd111a 0x1f9a217c28505f2 0x178c3f8402b8056 0x129e23884a688af))) (q (q (w 0x12d61928ae30755 0x1fc206bc31501ad 0x12d43d443158bca 0x205c2f388030bd6) (w 0x1fb43e7845f0bc6 0x12f62ee84b786a6 0x9ce51982730819 0x273c00c440d8bba)) (q (w 0x25c054c0a91116 0x87a25fc17d0126 0x4a409580f900fe 0x11dc44d8d3f02b2) (w 0x284c25f800d0106 0x1fe005817d112a 0x1fa07cc07d0031 0x10b4147870f09d6)))))) (q (q (q (q (q (w 0x103424084bd0c36 0x11de2ee83530fda 0x2a60bc84eb0151 0x4ac03a8081043d) (w 0x3404181590252 0x2a404880931136 0x22540bc81131426 0xa3c38740838016)) (q (w 0x11dc041c0830123 0xd4c3f68481081a 0x284a054c5dd097a 0x147c5c7870f017e) (w 0x1fb424084eb02f2 0x18d440a82f906a6 0x1a4430d85dd0152 0x8943d440a98bba))) (q (q (w 0x4a639780d50bd6 0x36aa054c5dd0152 0xc04173412b84fe 0x8960e2880682b3) (w 0x59a147c6f10fa5 0xd820b3c37506f6 0x13a42b042e78052 0xd5c46a430189c6)) (q (w 0xd862d2858686a7 0xc945b081010955 0x2a445787ec881b 0x87e005821e88ef) (w 0xc1225ec00b1135 0x2c18443058016 0x12fe005850a8613 0x1e52197c00b065d)))) (q (q (q (w 0x2c6ec44c58016 0x138e0058d9689a3 0x34fa272c00b0d89 0x2c19844e98016) (w 0x2e00583e88663 0x13ac041807f0121 0x10b423b81290982 0x1f3a03fc4b70bc6)) (q (w 0x1ebc3d4408391a6 0xbe422185eb018e 0x20c23b84bb08be 0x2a4094807f102a) (w 0x178c139881680ff 0x250410f407f80fe 0x872041c12b097a 0x20c25e8281034e))) (q (q (w 0x1fa041c07d0256 0x39c0f5407f8bba 0x34c63f40918382 0x128a054c3770b3a) (w 0x82423784db1836 0x202464683771cea 0x4d440187df08c6 0x34e40b807f0fbe)) (q (w 0x39e17c841b16e1 0x39c3978bf1186d 0x1fb410484cd08de 0x200c64683771cea) (w 0x1fc3ef84811012 0x39e0738c368253 0x135407383c31251 0x205c2fb880908de))))) (q (q (q (q (w 0x36e2073c07f0fbe 0x4a40738817128e 0x205c06986030c6a 0x23cc00b8b3881cf) (w 0x2e3c3f6872f0e1e 0x10b447c83d308ce 0x180c31a848101ce 0x34c03f87df05f2)) (q (w 0x168c26d8986802f 0x205c069801701cf 0x353200bc07f0fbe 0x6bc6c640d38d5a) (w 0x44416280a306ce 0x1392094cce500ea 0x34a06bc12901ae 0x4d44018e7509b6))) (q (q (w 0x202440b807f0fbe 0x35c421872e8253 0x14e46b087a9099a 0x200c6e2870f1cea) (w 0x37c403f87df026a 0x154c2e98b7f01ae 0x16743fc81290816 0x35843d484cd06ee)) (q (w 0x37143878e750a72 0x205c40a81351006 0x16745de807f0fbe 0x1fc3ef81351006) (w 0x4d44018cdd102e 0x35e03f87df102e 0x35c17c8017124d 0x60423e4017902e)))) (q (q (q (w 0x1fc09a87de81af 0x22bc23184a88253 0x265c1bb8b3b099e 0x4144018cad1012) (w 0x4a403f87df0f52 0x1ea40948803085e 0x2fbc08d41299012 0x4a42f280168303)) (q (w 0x25e4633807a8253 0x125c07f812100ce 0x60203dc0d51676 0x1d5c1cc83a500c2) (w 0x4820c0c3770c82 0x31141d2897917de 0x69e1bb864109a6 0x1dac1ee88b917c5))) (q (q (w 0x1fb440487f901ae 0x1b7433e40d785f2 0x202406b8b830332 0x46c06580c707f6) (w 0x4145a88323050a 0x35e3d4807f0fbe 0x35a0ccc6cd1695 0x1ea417c81991b02)) (q (w 0x4d440140d79012 0x350a09ac07f0fbe 0x1cbc26883cb09ea 0x1f7c0828b3b0026) (w 0x1e0c1988b4500fe 0xc20ccc62f0972 0x1fc3ef810501ae 0xd2c1e440318f52))))))) (q (q (q (q (q (q (w 0xbe445c84df0d8e 0xc440a40d79002 0x41430d845109ea 0x1f7c3d481350332) (w 0x4a43f6801700fe 0x146a018c0170bca 0xbe42338b8f178e 0x5e400b84f10902)) (q (w 0x118c469849f0e5e 0x1fc3ef80310f9e 0x182200bc1290fda 0xc62fb8927181e) (w 0xb02094c4c709d1 0x323440c413583b2 0x323439941998fc2 0x1c4c6468704835f))) (q (q (w 0x2b6439141c18e06 0x9ce6b0879e843b 0x87426a802f0e45 0x4ea10ec7e30fc2) (w 0xa0600b807f191a 0x204403dc07b115d 0x1fc09d81af0502 0x392c2f74281802e)) (q (w 0x1c9400b807f0276 0xbc0cc42818502 0x1fc140821d035e 0x174c3398ba48333) (w 0x3fc081840b16fe 0x392c59d80d316e2 0x13641bb859d0fd2 0x176c3f38e7509b6)))) (q (q (q (w 0x1fc43ea87250d72 0x5c03f82810332 0x34c2ec801681a7 0x1ae465a82e081a7) (w 0x1fc09d87d90f3a 0x27da0ccc0170bb6 0x40c07f82f70f32 0x20cc3d28c251676)) (q (w 0x6660cc801701aa 0xf120d7c5df002d 0x87613c859d19ba 0x1cca0ccc1af0331) (w 0x1c8c6b081af8bb2 0xb1c38e85db0e52 0x782140c6b90596 0xa0416581e18bbe))) (q (q (w 0x34c00b807f0d72 0x32d40d740d38332 0x177c38e85db0e52 0x34e0cc80d3002e) (w 0xc61f78cdd0061 0x30b209dc13b0fc1 0x176c3f38199991a 0x32342ef8272835f)) (q (w 0x9fc0074273835e 0x110a140c3f909c6 0x131c2f982cb922a 0xbde13f84e285c3) (w 0xbdc0fe82e1001d 0x245427442e1898e 0xbde08284c704fe 0xbdc0fe85f1001d))))) (q (q (q (q (w 0x17403681c105c2 0x17641cc81bd000a 0x9cc23181051242 0x1fc09d81af06ee) (w 0x3094207801701a6 0x1fc00b813b04e6 0x9cc6b980170bbe 0x1ae403f80170276)) (q (w 0x36b40cc41af802e 0x6bc00b807f0276 0x1f9c72c85ee8333 0x5c03f813b0bb6) (w 0xa420ccc1af0332 0x1f4464681af8bb2 0x1fc00b813b08c6 0x4ec23181990f8a))) (q (q (w 0x10ca0ccc07f002e 0xa020e0ce610292 0x105420e853f00ea 0x18445e985231b06) (w 0x1804268814903aa 0x218c31984c10382 0x28e5a780a308ca 0x1ae405181e10be9)) (q (w 0x28e00b80d30332 0x177c3cd8d61035d 0x34c2ed84ff0056 0x118c05181990d72) (w 0x28e03f80170276 0xb92036c06d0731 0x176c3ec80a3196a 0x10ba0a4c07f002e)))) (q (q (q (w 0x17943f141998fb6 0x5240cc879d035f 0x1fc05185db0fb2 0xbe45a54149802e) (w 0x44608880188333 0x2cc4356819903ed 0x5c2ed87ff100e 0x134c26780a305f2)) (q (w 0x69a0ccc14909aa 0x1cf40c080ff0206 0x28c17c840f1662 0x60645481490332) (w 0x35c624859f0b2d 0x176c3f38377196a 0xb1c054831481af 0x1fc3ea80d70f3e))) (q (q (w 0x28c00b85db0fce 0x39d418a40d78302 0xddc06b88bb0f3e 0x1fc3ea85db0fce) (w 0x28a06bc0170302 0x1de206bc0d71186 0x16e43f14181892a 0x176c03f87d9196a)) (q (w 0x28c06980d7002e 0x12ec08282ca8333 0x34c06b819908ca 0x1fc1724199802e) (w 0x37b4018407f802e 0x305461384ff0266 0x34c21682f900fe 0x28c00b80d70332)))))) (q (q (q (q (q (w 0x13346ed851a8063 0x1e6a03fc59d1cea 0x35e44ed40d38bbe 0x364065880e81af) (w 0x66617c88010f5e 0x34c2ed87c90f96 0x5240518031002e 0x177c6c487a28063)) (q (w 0x318c14d40d38bb6 0x30920d3c2f90b3a 0x177c06e81a71aa6 0x28c00b803101a6) (w 0x12413440178292 0x19f40ef82f08063 0xc7c40880350147 0xd041108245064a))) (q (q (w 0x34e1e68347111a 0xef444989e70425 0x5265bc8325114e 0x204401a88830145) (w 0x34c17a82eb0292 0x363c0624149879a 0x36406580350c8e 0xa145ec803715fa)) (q (w 0x2c041158316806f 0x223414d80250196 0x28c42354025850a 0x12d431b87250fde) (w 0x941748845196a 0x30c6b084e10faa 0xdc3f887e90b3a 0x5c0a482850bda)))) (q (q (q (w 0x1840218398806f 0x135c35485308087 0x32344548d4d04a6 0x30e5ec840f115e) (w 0xdc0618137100d 0x4de1bd861c8187 0x167445783bb1151 0xee43f1414997b2)) (q (w 0x69e00b88190bd6 0x59c62e86a106f9 0x246c122820d17de 0x2d4418d88b51662) (w 0x69c17c879311f2 0x4dc45788a908de 0x2f640a487ad081e 0x13f2061c0370186))) (q (q (w 0x30c3f380c3006e 0x5c2f581608293 0x86406e84a4834f 0x49c58f891b1172) (w 0x1fbc17c89270bee 0xcac6a686c3034e 0x1fc40a4859d0fd2 0xde01b80c30f3e)) (q (w 0x6ca061c0470701 0xde01b814984f2 0x1164ad80450eb5 0x1a7c323803103d1) (w 0x21c3058681052e 0x9ac67b835e8063 0xf9c17c82b0834f 0x69c0a080dd049e))))) (q (q (q (q (w 0x5420d9c0710bee 0x70600b85e30bc2 0x198c19e84490c39 0x384408280cb0576) (w 0x1eac3f0828502de 0x179420785e30382 0xc3ce416f806e 0xc6c00b86030bc6)) (q (w 0xe01b816f17b2 0xe00185e5006d 0x1c8a0a8c1511009 0x22ba0b7c731003a) (w 0x21a0e0c8d70782 0x7020eac24f0782 0x12c0e0c9df069a 0x17b401b85e308d2))) (q (q (w 0xe00b800300e2 0x12ac174833b10b5 0x1e743f08027018a 0x9e20781370bc6) (w 0x213403d820904a1 0x1ee457840f06ee 0x10b403d85e5004d 0xc5ec80370096)) (q (w 0x18140b54027802e 0xae467d88470ba6 0x24fc1ba859f1632 0x1e9c45488af090a) (w 0x1ee207813717b2 0x103c1cc8767075d 0x186c013807b06ee 0xe0018bd9006e)))) (q (q (q (w 0x12c00180710381 0x17b401b85e308d2 0xd2c6c84003802e 0xa147088105006a) (w 0x2040ee8b46804f 0x1d416981d5043e 0x8340eb8ce502ee 0xd0439282450e0a)) (q (w 0xcac45a8793171e 0x186c013879f05f2 0x1fbc3ea87e90096 0x1f9c00b85e302c2) (w 0xdc2f185ed08d2 0xb5203dc003002e 0x344408f80cb020a 0x1c43ea87e911ae))) (q (q (w 0x101446240c58bc6 0x31403d413786e6 0x2aca03dc003006e 0x8341438c5d01c6) (w 0x22d43c983b30682 0x1fa430d819905f2 0xddc5d081610fde 0x38e00b85e30faa)) (q (w 0x109445f8ba71ad5 0x2cdc4cb81f91632 0xddc0828c490476 0x666039801882d7) (w 0xc01b80e300f5 0xe01b8003018a 0x47c06580610805 0x272a01bc69b0236))))))))) (q (q (q (q (q (q (q (q (w 0x30c090407b8bce 0xde2028391006e 0x1ec1e6840d0071 0x101420580408073) (w 0xbd40b487d28083 0x34c20684ab05d6 0x1c02061c035079a 0x38340bc802d00f2)) (q (w 0x1b0c25340c58e42 0x684333866b0a4e 0x34421a8bbf077e 0x1974144836b0846) (w 0x10e06e83530086 0x10c03080670081 0x37408d81211ab2 0xb438040418656))) (q (q (w 0xf34206402d8e42 0x2cc1d6800c8087 0x2340398439070a 0x246c07d82e90496) (w 0x1baa039c1790236 0x191c095803d00fa 0x31c06c80cb09d2 0x1e74672807500e6)) (q (w 0x5e403c87030086 0x12e46a6832b0e46 0x102039c7e10fb2 0x1f8c03987c30186) (w 0xe600184ff0072 0x15c41858b531021 0x52401c40418aea 0xc0c48d40398082)))) (q (q (q (w 0x1e14051407381aa 0x22fc01a83cd00c6 0x17ac38e40638bee 0x5e425d88388147) (w 0x34c22f80730146 0x5c2f6863505f2 0x1c544c340a38c06 0xdf42de868301be)) (q (w 0x2a0c11489270d3e 0xbe41ae8929116a 0x10b4061c5f7117e 0x175a051c0a30fc6) (w 0xdac21181a10d26 0x184033865d0512 0x3745a0811b0242 0x18c06185f7117e))) (q (q (w 0xff414c40638072 0x201c3e98b410ffa 0xc01c80a300c6 0x12ec2f3872880c7) (w 0x1f4a051c45f0886 0x37406a80a30186 0x11c2051c8d7018e 0x12425281e9052a)) (q (w 0x1acc46886c304d2 0x1c433e86810d3a 0x50445f80310196 0xa068c0cb00e2) (w 0x28e03180390146 0xd3446f803719e5 0x33fc0c6857b0a8e 0x6543eb80d11996))))) (q (q (q (q (w 0x235c08f80dd0196 0x11201bc0711cd6 0x1c408e827905f2 0x69c1558036808b) (w 0x28c3f180710bee 0xe400184ff00c6 0xde01c86031a8a 0x7341448973019d)) (q (w 0x19a4338804f12f2 0x18403382e30cfa 0x1674090811b1236 0x2eec25a84868073) (w 0x13e22f8039018e 0x246c24380c71775 0x13c1038189004a 0x55458d40258b3a))) (q (q (w 0xc9c6ef84050816 0xcac062404f859a 0x62401c40638fa2 0x9403180dd1236) (w 0x962ce84ff009e 0x18e230878d053d 0x264c07d85510b69 0x47c13f833303a6)) (q (w 0x31c065897909d2 0x13c2a580390cfa 0x36a201cc4c109fe 0x1e7438180390312) (w 0x10c6768b7b0e46 0xc01287e10656 0x1552012c0370b3a 0x18a01cc55302ae)))) (q (q (q (w 0xa141b240438312 0x19c17585eb0f5a 0x1f8c090811b1236 0x3745dd87d280c7) (w 0x1f8c03180a3818e 0xdc00180251032 0x18e17c891a804b 0x62c062c4830731)) (q (w 0x86458f884902ce 0x16742bf857d0bee 0x30a067c0cb01ba 0x2da2068c06301ba) (w 0x3743e980d388be 0x1cc3998063018e 0x34c39940638fc6 0x31c06e80d50fa6))) (q (q (w 0x94068806280e7 0x71c2ac40258006 0x1674021406386f6 0x26bc20587488087) (w 0x42c1b5827916fe 0x1a0434186490dc2 0x474021875b05c6 0x167403180ab00e2)) (q (w 0x3292055c4ff009e 0x191c13c8ced1bc2 0x13c05580d90196 0x18e2ce806309fe) (w 0x1f8c40c80a311ad 0x9401b800300c6 0x33c237803080c7 0x6cc02280d90196)))))) (q (q (q (q (q (w 0x2c7c2fb88bf034e 0x64a018c38b00e2 0x1cc022c15905f2 0x9403180310fc6) (w 0x10401b800309fe 0x178c3ed80a0804b 0x1784012403187e6 0x32c06c836e806f)) (q (w 0x1f4086406385f2 0x1d404084e50406 0x2cc031879d19ca 0x178c3ed80790e06) (w 0x178c01b87d880c7 0x1ebc1f94037804a 0x178c3f0887305d2 0x9bc2de803880e7))) (q (q (w 0x16142e98117178a 0xbe41e482470536 0x93c2f187db0c36 0x11400b804b00e6) (w 0x1f6c025800300e6 0x5c01b80250bc6 0x38bc0598c7c806f 0x1c0c0be862f09e2)) (q (w 0x1f845c6857b0472 0x31c03140458bc6 0x13c402286030976 0x5e400b804b09ea) (w 0x178c1ea80450062 0x9400b804b006e 0x384419b40258006 0x9408a844b02a2)))) (q (q (q (w 0x37d44684031802e 0x235c01840378ce2 0x17c6b088188063 0x7440c40458896) (w 0x30a202fc44b025e 0xa6c6ef82e3043a 0x268c43485d30b96 0x32fc1f786f70086)) (q (w 0xc4022805f0b3a 0x5c01280030346 0x25e42dd839a8087 0x19f417384a5180a) (w 0xd74114869f0d86 0x5c39e82f9010a 0x1162c1857d0b0a 0x114403842b0ff9))) (q (q (w 0x15f4144818d151a 0x110414d829f0af6 0x93c27f82f9048e 0x8bc08784a4808b) (w 0x15bc1d083a31022 0x256c1248bc480c7 0x1afc031867d1a8e 0x265408e80ff006e)) (q (w 0x114038815916d6 0x5c127808509fe 0xddc2b9816a806f 0x1bdc5f2881a808b) (w 0x2f842e985d51632 0x91c220829b0b06 0x10c01b837705f2 0xde012800309fe))))) (q (q (q (q (w 0x4540a88b79066d 0x5c012805f0896 0x1ce08c847e8087 0x32fc434895f17de) (w 0x17c02183770b3a 0x36400b8025010a 0x34341cb4043806e 0x50402fc4c30d62)) (q (w 0x30a050c017010a 0x18ea051c017010a 0x1af4385824b007a 0x1cac209848105d2) (w 0x1f2c1178a5d00c6 0x36404280a314aa 0x5c30180cb01aa 0xdcc2028398807b))) (q (q (w 0x18e0428589186e 0x17ec205858303dd 0x1c404280a100be 0x1afa02fc017026e) (w 0x17e4252806312f2 0x15f44c583511702 0xbe400b80851622 0x1ff443e842a80c7)) (q (w 0x1c4c0be823d00c6 0x1ccc25d82f9171e 0x20440978005100e 0x112c00184ff007a) (w 0x32c06a80c7010a 0x9401b80430c06 0x120c050403d802e 0xfbc65f8cdd0a92)))) (q (q (q (w 0xddc2b980850bee 0x13e40cc40a1802e 0x1d400881070712 0x1ff425d8ce50c6a) (w 0x4bc2a586030bda 0x13fc02287ad0896 0xddc59480a10e26 0x49461b4045802e)) (q (w 0x15f473b8af501ae 0xddc2b980850a4a 0x186413440a3802e 0x28c022807104ba) (w 0x1ccc38984bb02fa 0xddc59480a1025e 0x3540658043007a 0x13fc01b80c701b2))) (q (q (w 0x94042844b0006 0x271c2724037802e 0x2cc03a8081020e 0x1eac27884f519ca) (w 0x1fec546816f0136 0x7430d844b09fe 0x30a201ec0170096 0x1bfc175811d0206)) (q (w 0x168404d82df04aa 0xf42928bbd136e 0x1c440d1861b09fe 0x12c00e83771652) (w 0xc01888d7002e 0x7fa018c025006e 0x2e3c5bd880b05ea 0x80c03e89c6807b))))))) (q (q (q (q (q (q (w 0x2cc03a808109ca 0x12ec27884f519ca 0xf4388804382fa 0x7430d80270f56) (w 0x3540b780c70346 0x11600b844b0096 0xc743d589c70aa1 0x251408483671c42)) (q (w 0xa5c0c784f50a8e 0x8f413c8ca5031a 0x36406381a30ff6 0x1c440be84bb0196) (w 0x740a8804500de 0x112c01880d502de 0x5c01b804b004a 0x11403882930006))) (q (q (w 0xdc01280310006 0x26c02187aa808b 0x12c00e861b09fe 0x2ca43888149002e) (w 0x3540b7804506ee 0x112c0018031018e 0x9401b804b003a 0x10ac3d04031802e)) (q (w 0x2a3439440438f46 0x10ac5468726808b 0x262c304857b008a 0xa6c14f85cf031a) (w 0x37ac384404585f2 0x1c1c0c6842a80df 0x91c6f5829f0af6 0x15f412340a185f2)))) (q (q (q (w 0x1392037c06f0142 0x1d404081070222 0x13c427a8ce50166 0x91c2be80818fe6) (w 0x5c708804b0f46 0x15f40c680428143 0xbe4123829f0af6 0x11403780a10bd2)) (q (w 0xdc01280031c22 0x104c38540458062 0xf437e406f94aa 0x17a401e87088143) (w 0x186c39e80270142 0x9c2f087a2807b 0x12c0318080804f 0x13fc73880170e7a))) (q (q (w 0x32c01e80270bc2 0xdc001804501aa 0x1ad2013c031004a 0x22e422985d718ce) (w 0xa5402f85f9084a 0x1c46528c4d052e 0x1cf413c80cb01b2 0xdc30d802711ae)) (q (w 0x30da013c031004a 0x160c5f085d31632 0x21412384410536 0xbe400b83770ae6) (w 0x167c5d38c36807b 0x257c0fc88b911fa 0x15cc0428997133a 0x2a32022c01706ee))))) (q (q (q (q (w 0x17e06a816d0afa 0xf45f780d900e5 0x17c022810300c6 0x15cc5d0808505f2) (w 0xc27f801706ee 0x5e0138031004a 0x16fc043814d1345 0x4945f088bf0b76)) (q (w 0x102c23c8be30bf2 0x5c7348137118a 0x9c1bb8ba10ae6 0x9401b861b0062) (w 0x1b42001c00309fe 0x212426e840b003e 0x12b200bcd5b18b2 0x7e2e085c3080a))) (q (q (w 0x1f62012c04f0071 0x1eb2013c8070bc6 0xde3ce80318bc6 0xf640c85e30fc1) (w 0x1fba022c4570fa9 0x1c6c0a7405f979a 0x1eaa031c4d517aa 0x1841344073878e)) (q (w 0x199c335863b0d3e 0x2b3c73d86ac80c3 0x1ca2040c4091442 0x482015c8050056) (w 0x1f5a01fc11b007e 0xc2a043c7fd0bc6 0x68c3ed40a18346 0x2ae13f89688147)))) (q (q (q (w 0x2292061c04b0521 0x207c437812d0672 0x178c39140cb9382 0x12c3e940cf8e66) (w 0x34e24a8b0881a3 0x4ba06ac9cb0fb1 0x113c0f840d78096 0x122412d40d99636)) (q (w 0x2e400640dd8936 0x159c34740b982be 0xc9434b8b0b0036 0x9bc3aa80df8006) (w 0x22a43c3827904ee 0x20343f0803d081e 0x18c03889a481c7 0x33741528e691822))) (q (q (w 0xbcc03984d512fa 0xc2258151101a 0x14a417980730bd2 0x38c225880d085a) (w 0x22bc48f811a80c7 0x112c27f85ed08d2 0x1ca081c0e3020a 0x18c40c81030bca)) (q (w 0x121a031c0e30896 0xf40bf87310632 0x18c3f7880d0fc2 0xff41fa40e38006) (w 0x414225882b02a2 0x17840a8410381c6 0x18c08188190136 0x50a031c0e30896)))))) (q (q (q (q (q (w 0xaf42d182d70092 0x2dbc7218c811436 0xb6c08283251826 0x2494031410384f2) (w 0x2c32031c0e3020a 0x3341a0811b03b2 0x76c22d82e9018e 0x112c0318073054a)) (q (w 0x54416e800301c6 0x112c03180730bd2 0x18e216852901c6 0xc9460980fb0755) (w 0x10fc02a40cd8b3a 0x37a071c0030c2e 0x6c1a281bb112e 0x41e00e83bd064a))) (q (q (w 0xc31b87470e49 0x179c06687288213 0x41c084817f08be 0x742f683bd0632) (w 0xcb2083c0030bc6 0xf9413784070d3e 0x43e204813f13c2 0x18dc2378747019e)) (q (w 0x13fc457840f1152 0x7434285ed085a 0x5ec07441158006 0xca43898053065a) (w 0x33c0918deb08ba 0x179c27580c70ec2 0x2eec517817f08be 0x41c34281150fe2)))) (q (q (q (w 0xabc2f1801d0a52 0x27da029c00300c6 0x1c741378081105e 0x18dc28387470f0e) (w 0x20600184ff081e 0x356c205846d1091 0xe0c02d83951c42 0x3ec22e807b06e2)) (q (w 0xc041a6811b0032 0x117c4b280c701d6 0x1e7c5dd8a2f0972 0xdc2f185ed0102) (w 0x16e2f58003003a 0x14e03180530142 0x1c8a050c0030621 0x141c23780a1021e))) (q (q (w 0x13fc20788af08d2 0x3a600e85ed085a 0x145c13f8095015d 0x24bc12580a100ea) (w 0xa9c3a3812902f2 0x24f41d887030dca 0x256001801d0632 0x2e3c00680110e05)) (q (w 0x18bc1e582e907da 0x210404a87e310e6 0x10b429480e90faa 0x14c0518063003a) (w 0xd04586811a801b 0xc24063809583a6 0xa940ed845b05d2 0x18c029800d00e6))))) (q (q (q (q (w 0x10ec121400d8006 0x3ac07980190962 0x2f6402d40538006 0xf9434640a18dbe) (w 0x249445488af008e 0x33c726840911ae 0x23b44ef834d05b2 0x18c00e8bd90142)) (q (w 0x11e001800d00e2 0xc6436787b10e49 0x28600182af0bda 0x179c2db83ab0055) (w 0xc640508bbb08be 0x742f18041064a 0x11c00680630006 0x742f1804100b6))) (q (q (w 0x89401b404780c6 0x9e42f585e712b6 0x18c00e85e3008e 0x1b7c0064047801a) (w 0x18c52c800c80b7 0x16c0db87e28143 0x18c00e80a10faa 0x15202dc00d008e)) (q (w 0xc37282a7194e 0x3246e782d48143 0x284391827911ae 0x16c03985e902a2) (w 0x3402380a304f2 0x2052006c063003a 0x1852023c00d0bba 0x3704001805500a6)))) (q (q (q (w 0x1ea40d6861b0c6e 0x177402384ff0bd6 0x343488003001a 0x321c00740538bba) (w 0x3e00181ad0a7a 0xc940078b8501c5 0xc046018059102e 0x25942f180eb0f7a)) (q (w 0x2eec51784b908be 0x17743d480530fda 0x11c00681ad0bd6 0xc12b400f8006) (w 0x1ea436f8816808f 0x3c00685eb0bc6 0xb1412f400f8bba 0x76c0bd873f0612))) (q (q (w 0x1c3c26687a9054a 0x200c6e28e751ac2 0x6b402a40538006 0x1ea46e080598006) (w 0x234053405b8bd2 0x3ac1a280330f7a 0xe9c0d6805b0dca 0x1c3c0bd83fd057e)) (q (w 0x17a43d4832516ca 0x17a43d481050006 0x1f7c64687ed00a6 0xce0068815001e) (w 0x323a029c8650885 0x11a402980c71066 0x205c00787df09fe 0x35ea02dc00d0066)))))))) (q (q (q (q (q (q (w 0x1784082880306ee 0xf2c2f284ed0f52 0x16c3f684b90c5e 0x3c3ef8033102e) (w 0x2412019c00d102a 0x1f7c64688171b5a 0x16e019800d001e 0x170c1ed822d10f9)) (q (w 0x200c73a859d09b2 0xfbc13c85290bd2 0x28644987a880c7 0x9e400787df00c6) (w 0x205a031c00d0066 0x16c3f68063036e 0x3600688150066 0xe640de805d0401))) (q (q (w 0x1ae400640339242 0x17d4150860080b7 0x4ea02ec003169e 0x3402e800f04e6) (w 0x103c019406380b6 0x39640d682c907f2 0x18c613800306ee 0x35cc006800f0276)) (q (w 0x3402d806300ba 0x360068063185a 0xff421588670a89 0xc0d6800d0c06) (w 0xce0598190801f 0x5400580750155 0x5ec27886e50976 0x17e445e40158006)))) (q (q (q (w 0x8c202dc6b10cfa 0x33346f5405d81d6 0x18e0018a0f16ca 0x2f6400dccb50035) (w 0x179c3f340a3801a 0x28e00680a3196a 0x28c3ed801b0fa9 0x9b41ff40a3801a)) (q (w 0x22a43d38481090a 0x2240678685115e 0x28c0228003081e 0x9f45a54089801a) (w 0x34ac22a843d0d5a 0x1fac32b828d084e 0x220c3d3811f1576 0x4141ef802f0236))) (q (q (w 0x3421680a38006 0x26c62040a78112 0x2243f482f30fe2 0xde41264089814e) (w 0x11cc15e85710516 0xc945a98b5f144a 0x29e08285f71ac2 0x15421586e51389)) (q (w 0x1b4426e8c5b0af6 0xd7c174827d0b46 0x7ec4a38b5318a2 0x180c2fb83bd064a) (w 0x2ae001800d035a 0x1c0c057c0b30029 0x5e43f1807909ea 0x2ce001817f0976))))) (q (q (q (q (w 0xbfc071c3351695 0x2ac34280b3019e 0x3672055c4ff001a 0x34301842b001e) (w 0x3e00186e5035a 0x1c24074c4f5015d 0x12ec0bc800f100e 0x3ec738873281f7)) (q (w 0x29c04d810516ca 0x2ae27f80ab001a 0x2ac17f8a5d01c5 0x226044800d0c06) (w 0x98202ec00300b9 0x33c17486e5194e 0x9e44aa8893068e 0xabc3678003001a))) (q (q (w 0x22604481f50112 0x2ae2c184a11149 0x200a071c00303c9 0x121419c40fb9bae) (w 0x17dc45788a9117a 0xdc3cf87a51506 0x1c72087c00d0112 0x1b94029402f805e)) (q (w 0x11a401780030f3e 0x1e7c006810f0896 0x5ec28e402f8112 0x270c493848109d6) (w 0x186c301830d0c6a 0xbc3ce845f02fe 0xc0448037001a 0x49c00787a280a7)))) (q (q (q (w 0x12ec00687a502f2 0x2ca407486fc821f 0x8e437e40e986ee 0x10c007857b02fa) (w 0x43c3d680e90f46 0xc0d685290976 0x249c2468348801f 0x25544e1826f1506)) (q (w 0x1c7405587a50c06 0x43e006842d07de 0x2e9c24685bf0189 0x8342fd8a1718ba) (w 0x26043d283771742 0x3164aa826f04ee 0x10c2bd8c5d0419 0x260413b826f018a))) (q (q (w 0x1c743d2842d12aa 0x13fc294800f021e 0x14c001800d035a 0x8c2007c02f0112) (w 0x9e43678ca5031a 0xbe00186e5001e 0x22401783f10e39 0x3592007c00d001e)) (q (w 0x1f640d78c51063a 0x17400c81d90bd2 0xa942f5873f035a 0x361a017c003001a) (w 0xc15287290152 0x255410d81208087 0x10c029c003054a 0x116c37280c7005e)))))) (q (q (q (w 0x6400685e903b2 0x6b4152873f00ba 0x4085402f8006 0x2d432a865b01ca) (w 0x3994541811f0cfa 0x1c418588d700a2 0x4cc21680018006 0xbbc05a89ea8087)) (q (w 0x21f408f895b1a36 0x9c13c805111ae 0x17a400680710086 0x224185800f005e) (w 0x600080ce8087 0x23841bd80611a49 0x472680d50cba 0x1c446b811f016a))) (q (q (w 0x10b429480430006 0x3c01785e9001a 0x1ffc16a40018112 0x344408f82dd01fe) (w 0x10b4294800100e2 0x224007802f0bd2 0x2df2007c5dd0003 0x6942a2854306c6)) (w 0x180c0d682c907f2 0xbe0018001001a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644874453),(1,53),(2,139649050722388),(3,544756791260619565993779429509),(4,1026901535856230416),(5,77077138351537698848776244),(6,15369674876),(7,15369691349),(8,1153045214430617745),(9,1139536065151549495),(10,77077322994646859562229800),(11,262472306053440099685383708690),(12,9798992004),(13,4686036002956273705000),(14,139102516093015),(15,4058770143256014061626),(17,477434892519923741),(18,172881721430969245290041323959479391584296),(19,126452293746774),(21,1035896090862026780),(22,9335065927767061397520),(23,15369674792),(24,118209714831414),(25,68010268689595098436182161),(26,450567),(27,100064014549046),(28,2231327530823467925406092865404968),(29,59243416400315122732539956),(30,138546921832534),(31,163847),(32,17046528086),(34,123153758814294),(35,12617973908),(37,17114497145),(38,1026907036435193956),(39,4685950432914019369007),(40,8388976681),(41,55314481305060817364033556),(42,103365100077108),(43,62870636581019528467644549),(44,125906699059240),(45,119688268305291162239320110),(46,117110337732755),(47,1008874494372872279),(49,436895345222492166),(52,9335043396577402855492),(53,2751643665),(54,5369282577),(55,1179755),(57,963870384137904182),(58,80274080735272),(59,1013428677709635636),(60,120957017759761),(61,14429241398),(63,557139516568214013918021607465),(64,5152358511948662638909068168405046),(65,5132004275224298196458589742211112),(66,8120885333),(67,125352782102614),(69,262474421304563426528397156373),(71,557138910629564697202163515527),(72,572013780679335944),(74,6789226074068218085396),(75,628943061382923777836328419463),(76,138552828133500),(77,567510184340676663),(78,76170222797018133806374967),(79,1026874047126208553),(80,1116992771669819440),(81,563003285574418487),(82,69825498636373),(83,572025877991710760),(85,69827377602589),(86,13221224527),(87,77077323017167606478151720),(88,69823915254531130474790952),(89,8301994186210047344680),(91,549493036112060435),(92,64382900799802073301549201),(93,3422707720),(94,1819524075560099884),(95,15101288605),(96,1008922876978339894),(97,1139528367697019001),(101,38388006936217794661269548),(102,972895725535682615),(103,85770363387932),(104,116556689252436),(105,15053106172381042024526),(107,117661972283513),(108,572013783363862551),(110,314474552821491687309802381374),(111,314474250590041266358730457128),(112,454910296172331037),(113,25388955016073437264363526),(115,69827377684559),(116,5172571586330869595673859698638888),(117,117107988783156),(118,8117414157133615767604),(119,477437092348731421),(120,9150242665829321605160),(121,117107988668468),(122,58278277472278),(123,16979255381),(124,707145415577936006),(125,136347898544230),(129,572015432631246889),(131,626462647500091706147883900968),(132,76776124715046116812128284),(134,100615448461398),(136,100615448576132),(137,1040449721154461736),(147,572025879267172439),(149,6457081081462711713832),(152,963886878959804444),(154,7010591510956447162408),(156,222108462800925),(157,136903559970902),(158,55531847393350),(162,866596112205286806849086701590),(163,3911124121526823665684),(165,1035945576267456614),(168,1035945570361876582),(174,68007870329103000978653317),(176,1139533865389334624),(177,58277807497236),(178,1139536064412590180),(183,7896165816038547464220),(184,1824004582020268036),(185,127558718095469),(186,1031419432960950324),(191,1013428127953821748),(192,309517049934652084347755413548),(193,95118829191208),(194,68727664648261),(195,55531914272813),(196,7382474797),(205,486444291670253573),(206,572025879065714767),(207,10773132750418941878276),(209,68177841971287),(210,103366442385460),(211,572024226039799816),(212,14610384314611207356476),(213,90718635196456),(214,125905154768936),(215,117660026126422),(216,68916889244796380622594100),(218,7382482989),(220,1026915284114505769),(221,507949),(231,10847144907794660253702),(232,69825901084710),(233,100617059360808),(235,1148544910317723688),(236,100616522227752),(237,1031427681042202664),(238,62568294459168825069862952),(239,262474118076930293647676858374),(241,572016533216993321),(248,69825901150270),(249,67076048461901),(253,69827377463351),(254,6789194543930004275240),(258,3911164658871674519556),(261,563003285440004116),(262,38085074311363111413989420),(263,6913040391),(264,563017031013466157),(266,8389304397),(267,1139533865390080096),(268,68727664918605),(276,69827377463343),(280,101166076821556),(281,68726859538480),(282,5839167517),(287,4543725268964838428998696671707176),(289,118761685901447),(300,477411800158281734),(301,314474552821491685660534865982),(305,9298172442926566744188),(306,7113990173),(312,311998672742925430359631446092),(314,8388976657),(317,450601),(318,1842040974185308206),(321,8523472937),(327,9372081013107238641757),(334,963886880704634934),(336,103916265185332),(337,66497856775238581174181940),(338,101717106917416),(339,139100905775156),(340,1139511322648936488),(342,1153060607592996916),(347,33539064520742),(353,1139511871331672116),(356,136901613223976),(359,1008923972396122197),(360,58279955193885),(363,33539064520726),(370,136903559659574),(377,69826102616119),(386,103915527053364),(387,12281954406),(388,139100905914420),(389,7181353014),(391,37480722248666069948809260),(393,118208037281844),(396,69826102353949),(404,222654795849734),(407,12819292332),(410,27179540509),(417,56631627317295),(420,21104029996758301810114578389641150510),(425,5704908805),(428,136903559790678),(432,314474553006004164043104272428),(436,125358554316997),(438,125358017388676),(447,21103644623545471408499245237739520039),(451,119989651124386389173518340),(454,423386199232225349),(462,224855832305670),(463,1117010369560313872),(468,572025879267155997),(471,1783494179029786711),(474,9372081023009688633412),(475,614075690251206363318582181928),(478,8523702358),(487,986407079945412756),(491,69824827531293),(492,1031414483010674773),(496,37782953514402599168942084),(499,647209),(503,8523538511),(504,8388943901),(507,1144050659022061655),(508,136904835899432),(509,8389091383),(510,128108608659496),(512,136355080093737),(520,633900261816929527804703006813),(528,954832948380205111),(546,1139477232621379639),(550,7969952787935406104636),(554,47834259382294),(556,86321663098932),(557,1031425479670136872),(561,8322211925),(570,8053940326),(573,8412422442476639387748),(588,122105418945738615732756529),(598,3911115110478942519345),(599,5369208877),(601,7932946714746849493032),(607,959367887377899572),(610,1148513574035103796),(612,963856090553565245),(613,123709890871453),(624,69826370822199),(627,1026939476591665204),(634,140202431127709),(637,572025878931578965),(647,563017030409297997),(661,68727664844845),(667,8412548518521824772136),(668,1139547059529613432),(686,572017632728301606),(690,828762948495523990),(694,1117010369560412188),(699,69827377799260),(700,68726255222843),(703,572025879535648874),(709,3911115114327367581751),(716,138554371571884),(727,13503584176538181550126),(732,1148554809278374045),(759,136904230830134),(762,1139547610023633080),(775,391859351230799900),(799,216055242866692),(802,1751958533056086060),(803,222652312633348),(809,9335079439120800653364),(811,25389360799403214108672004),(814,3173083187703512612868),(815,32039854985043497118449708),(824,3252519),(829,14646976032994075500562),(830,1783483730447679532),(832,1819512527466643500),(834,8456593494),(837,103366442131508),(839,307041168527758110209454997532),(840,136353871282296),(842,6913040431),(843,572015433302335517),(851,3285319),(854,1824016129241759820),(855,8214690364031748017880198472384556),(860,16913473660),(864,307041169819187842248950251548),(871,136351858475049),(879,8523276329),(881,9371959419221404950654),(882,117108525670452),(890,6778568709),(909,6510272591),(922,68726255427661),(924,1031425480274780212),(925,37480722248663321169739820),(934,9371981886633818906665),(935,68726255132717),(937,1116978477548609557),(939,53332153065494),(940,7637744768020833730696),(943,1024045),(944,1144032512986611838),(960,6788964824610383765556),(963,69825364361264),(968,3691372566),(971,8560320691076481712180),(979,8389402701),(985,1139511871331786804),(986,8389435409),(987,250093509938992619872183500836),(988,959370087072161844),(992,1144039658134085701),(1013,47832446869511),(1024,56630687752199),(1029,507921),(1038,309517050082190008140412862508),(1039,69827377741886),(1040,76774980719650129333895310),(1043,69825297276990),(1046,9372081023009688436828),(1047,1819512527667970077),(1049,5838921748),(1050,69827176489022),(1060,32040076422541273759072332),(1063,1044961021859758229),(1066,69827176415287),(1067,335910),(1074,1810529),(1078,572010484829167636),(1079,69825498669118),(1080,56628540153892),(1086,491561),(1089,450607),(1090,2150190450259744745562835697844228),(1095,68726255222820),(1096,69825901404205),(1097,8523276336),(1098,139102919516317),(1106,69827377856604),(1108,794718),(1110,1026920778988101686),(1111,794716),(1113,507945),(1118,8389607469),(1125,55531511914578),(1127,8560320664684242878556),(1128,218254266122244),(1131,335892),(1132,68726255534148),(1133,136351723798648),(1134,77379554490081266919276701),(1144,88859848225856477404135430),(1149,563009333827764284),(1153,436895897662758932),(1159,53332622876701),(1160,55531042119757),(1168,47833453879334),(1170,335894),(1171,69827377725500),(1176,1144002826575265808),(1182,8523276305),(1187,69827377741879),(1188,572025878663061559),(1190,8486511133005321789481),(1192,17614238553308646610013939407760965636),(1193,1144000075715485717),(1194,8389001245),(1195,56631426146372),(1197,3221561382),(1200,819740899793092629),(1202,1139534415213011140),(1206,46731995824133),(1209,60480052568102),(1215,69825901404198),(1216,8389115933),(1219,69827377872990),(1221,68727664844860),(1222,68726255288356),(1224,4685950429614880497685),(1230,56630687973398),(1239,69826236964912),(1248,69827377872958),(1249,1135007172124975158),(1250,1135033560404377661),(1252,436899747228983351),(1256,68726255394893),(1258,69825297080375),(1259,1548336),(1265,572010484829167671),(1267,69822679752751),(1269,262474420308376188456381071364),(1270,7181475876),(1274,1837526928593731665),(1286,9150287691929185353813),(1292,47832917008403),(1293,4161200147),(1295,53332421550148),(1297,69825498669141),(1301,8191322747111268819079),(1303,1139534415213011077),(1305,136353871233126),(1309,222653050953734),(1310,69825901404230),(1325,68725986992208),(1327,69827377799228),(1329,5704589317),(1336,55531578957860),(1340,38085074455497543091077196),(1343,69827176439887),(1345,8523849787),(1352,3691323399),(1356,55528558764037),(1373,180229),(1375,9335169515514481582200),(1376,314474552821487180410968842286),(1384,14610393321811267543116),(1386,68726255386672),(1402,68726255534157),(1403,12027736550504988786756),(1404,56631426293839),(1411,88255311515560969450618884),(1413,8523317303),(1421,69825901346878),(1423,69827377815646),(1428,573457),(1430,68725987041367),(1435,47834259308599),(1447,1139547610023633044),(1449,69827176546359),(1455,69822679760918),(1458,180241),(1469,901137),(1471,7382630441),(1479,491537),(1480,262474118076966323544475885574),(1488,6912925715),(1496,1139528367697477686),(1498,10773132750418941878293),(1500,56630687997974),(1501,1139534415213011092),(1516,876641),(1540,572017629976780822),(1541,382851053470777349),(1545,69826370789398),(1548,30829305680793252013326340),(1551,50583239294995),(1554,136901412503606),(1557,572017631654699070),(1561,1819512527600934953),(1563,262472305979671137239970709532),(1566,69827176529999),(1576,69827377815614),(1577,572025879065829424),(1581,68726725271643),(1582,8389492795),(1583,4612176960270029504558),(1600,47833453936695),(1606,8523620439),(1623,69827377856572),(1626,69827377815607),(1627,8389402709),(1629,69827176489015),(1631,69825901404247),(1632,69827176529967),(1634,4021845121114304888878),(1641,8302025743299115614368),(1644,68725584339012),(1645,68726255476821),(1646,69825901322327),(1648,55528357437448),(1650,117110270566547),(1651,46730720731144),(1653,55531914666061),(1654,8523726907),(1655,1144038011215790096),(1661,7382630445),(1665,454916894853079117),(1667,8389115949),(1668,876585),(1672,5838807047),(1679,138550747054204),(1700,13429788191944442880044),(1707,1008906931979452512),(1712,69825901289527),(1716,1819512527802261548),(1734,59243416400319521383055493),(1738,623991905946969001277527425181),(1750,56631359103017),(1751,309517049787042102961060036652),(1781,163857),(1791,5369077797),(1795,125358352932996),(1825,69825095983126),(1836,56630687752233),(1840,1153060607929000124),(1842,8523210793),(1849,1787944996394024964),(1850,69825901346903),(1851,56631627538511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739357 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e7401781c510ad 0x42ed800f0fb2 0x10e0018076801f 0x1c2437283cf0065) (w 0xfc403584cd0e52 0x176c72c87e7128e 0x344a481050002 0x11944a640338006)) (q (w 0x176c00689490066 0xce017800f0002 0x1860078e59005d 0x6fc069827d068d) (w 0x1c4457875703d6 0x17b423a800f020a 0x4030802f04f2 0x16e4394406b801a))) (q (q (w 0x201c03587e707e2 0x176c030802f0066 0x3a019c00d0002 0x176c3d1802f1b5a) (w 0x1eb2030c0330002 0x12ec2dc817900fe 0x1e7c23283f10e3a 0xbc01987a300c2)) (q (w 0x3c00085db001a 0x342ef8000801b 0x360b988a48003 0x12c3e987cb05e5) (w 0x27244f1828e801f 0x3e025800f01ee 0x1e943d6899110d9 0x3e025800f0f36)))) (q (q (q (w 0x1c82017c0030559 0x13fc31b802f0d2e 0x1f4c21087d10f96 0xce43280010096) (w 0x2b44338859d039d 0x1a3c4ea84e1056e 0xc1118491091e 0x51c1ce89f480c3)) (q (w 0x184282850909ae 0xd0401189e70202 0xef44498a2301ea 0xbc1474061864a) (w 0x13fc31b80010902 0x204401180cf115e 0x4019804b00c2 0xf8c43885ae8047))) (q (q (w 0x35a40c484af044e 0x1b7c4418279068a 0x34240b886ed1866 0xcc0118a9114c6) (w 0x427f800f0182 0x8e0418018801f 0x1204248802f1029 0x1f3c27f861b0c6e)) (q (w 0x118c3ef86910002 0x3c45780010f9e 0x1cbc24985088067 0x103c00087cf0066) (w 0x3c3e78cb7001e 0xfe43cb400f8002 0x4019c1ad0592 0x118c09d406b8006))))) (q (q (q (q (w 0x4019800e80ef 0x1da019c27b0006 0x43cd807f8bba 0x103c52d8033001e) (w 0x3e00080330f36 0x8c2019c0030349 0xc02a40838006 0x22600186e480ab)) (q (w 0xa82054c00301d5 0xc07940b58006 0x34e001819e818b 0xb0a06ac003054d) (w 0xc18240e58006 0x3ce001830881d7 0x19ea07ac0030625 0xc0d8410b8006))) (q (q (w 0x45600184e6821f 0x195a08bc0030d1d 0xc04f41198006 0x47600184be813f) (w 0x1a2a091c0030a6d 0xc39c41258006 0x4b600187808253 0x1e5a097c0030989)) (q (w 0xc3d941378006 0x5060018652827f 0x1ee20a1c00302fd 0xc01d41478006) (w 0x5260018b068077 0x11620a6c00312a1 0xc151414f8006 0x2e001800a82ab)))) (q (q (q (w 0xb220abc00307c1 0xc0d641598006 0x59e00181aa82bf 0x60a0b4c0030549) (w 0xc0ed416b8006 0x5c6001845a82db 0xaa20b9c0030965 0xc5da417f8006)) (q (w 0x2c600180b08307 0x3b20bac00302e9 0x63402a40038006 0x17f4237862681db) (w 0x63e18c87308317 0x27042b880dd0019 0xc9400780010842 0x1f4418c802c801b))) (q (q (w 0x37618c802a805b 0x1f7a0c8c489119d 0x35402c41939cb2 0x1d4427802280b3) (w 0x3d40bb83fd0226 0x33438287250fce 0x17b4235880b0632 0x57c00787e90002)) (q (w 0x17743f64023864a 0x1b7c0078023032b 0x1f9a011c00f0fde 0x112c00680cd07fa) (w 0x11ac011800f02be 0x3c0ca80010bda 0x7b40c683d8819b 0x112c192827904b6)))))) (q (q (q (q (q (w 0x33410a87e900e2 0x8c00780010f8a 0x176c65d87e68047 0x2642fb80850fda) (w 0x1f1401182170faa 0x10c2011c00f0002 0xd3c36d85c11a92 0x72432f86450816)) (q (w 0x7442e685fd06ea 0xc940da883503e2 0xef4016859d09c2 0x8c2948cb5127a) (w 0xe7460540cd8002 0x137436386d10c7e 0x17f42a983e51092 0x2c6c08085cb0b9a))) (q (q (w 0x167460486251436 0x65622580cc8203 0xac10a83d904b5 0x112c00783250632) (w 0x6543e487ff02be 0x234410402b8002 0x5cc03a8019011e 0x35444a80f502aa)) (q (w 0x2360bd84eb0982 0x23e6d78c5f0421 0xae36f85e70055 0x339a0aac6b91029) (w 0x101404740fd81fa 0x36c1a9843719b2 0x1dc29c408f86ae 0xd643ef40778132)))) (q (q (q (w 0x3402c809881b7 0x52c09883fd109e 0xac3ed80cd0632 0x272006c00102be) (w 0x3c000800d088a 0x105c265400d8056 0x1334290851d073e 0x251c31a8b6502f2)) (q (w 0x414233861b141a 0x1f7c3e785390132 0x8c000800d00b3 0x56409b400d8056) (w 0x40af800d07f2 0x32d409d400d8dbe 0x1f3a011c5ed01b6 0x12c3f1402b81a2))) (q (q (w 0x58c067409d8fbe 0x1c4a066c68512a6 0x5e42608079011a 0x64410805680f3) (w 0x147c26580970126 0x3d427580bf0dc6 0x4ac075405782f2 0x15c3b0817300fa)) (q (w 0x3d4405871300ea 0xacc442409382f2 0x9d401a83530116 0xc7c2098deb16ca) (w 0x4ac07581528117 0x53c00c807d02ba 0x1c4c03a8a2b00ae 0x201c049831d0116))))) (q (q (q (q (w 0x15e0bc80f509d6 0x12041fe80011b29 0xf431a80570162 0x57c066817900f2) (w 0x11402587e30d0a 0x4006802b001e 0x1f634887de80af 0x200a02bc00d00ae)) (q (w 0x22e082841f133a 0x15141e881750b31 0x22c1fe8543109e 0x3dc0af82350ada) (w 0x3401580850896 0x15e03580570002 0xad40d4896d11a1 0xba406a833f007a))) (q (q (w 0x7b40e1818d0066 0x3341f386cf12b6 0x3f4225868504f2 0x34015804b00e2) (w 0x1a42035c0570002 0x200a035c06b001a 0x3400080d70326 0x205c2f0806b00ae)) (q (w 0x34000806b01ae 0x1f8a045c5dd00d7 0x1ac2ed800d0e9a 0x1ac2ec80570116) (w 0x151c05686ac801b 0x22f42bd80bd07b2 0x314458f82190afe 0x16740af87a50bee)))) (q (q (q (w 0x15e000800d0f36 0xe4c00f8cfb0e75 0x307c21a849d0916 0x484033865d0846) (w 0x1c744b0811b007e 0x15c3d5804f011a 0x16746768b7b0dfa 0x12c3cd87a50a52)) (q (w 0x1ea422580370002 0x34007879f0bba 0x642007c00d00f6 0x8ac32f873b0bfa) (w 0x7b44d7840b031a 0x9e4676828316fe 0x10042ce87a50a52 0x1c4048854b0bda))) (q (q (w 0x3400780010f36 0x26bc0478156801f 0x1c40f681a719da 0x7e2fb82790b3a) (w 0x3400785dd0f51 0x3403d800d0062 0x18240f98ac0801f 0x3144193832118be)) (q (w 0x17dc73a83ef09b2 0x1dc3d28c250063 0xa743d485db0f46 0x343cd800f0f3a) (w 0x3e2f5800d8002 0xba401fc09501e5 0x5a40b880c702da 0x49c015404f801a))))))) (q (q (q (q (q (q (w 0x1f2400787c30f96 0x13c3e8800d0bd2 0x13e00685df0002 0xba4000803f0131) (w 0x5a40b880c702da 0xb3a01fc00f001a 0x31c0b682e90416 0x3c006816902e2)) (q (w 0x236a02bc04f007e 0x15c3ef87ed014a 0x15e027800f001a 0x249c3818411130d) (w 0x35c31a8b8f0b3a 0x402580850296 0x340b682e90bd2 0xfc301804f001e))) (q (q (w 0xccc1db403f80ae 0x15b409480eb029e 0x5a40b8800107ae 0x1f7c006804f02da) (w 0xfc46d803f001e 0xfe00685df001a 0x171c4d78189061d 0x14a443e8e6519da)) (q (w 0x13e2ce803f04f2 0x1da02bc00107ed 0x32033c0990186 0x7c027406b8bbe) (w 0x1f0c18587d9013a 0x342f482af0002 0x13a007c03f001e 0x1f2c3e4802b024e)))) (q (q (q (w 0x3c00685e90002 0x202401884628003 0x3c00080851006 0x32000c00d0bd2) (w 0x3c00080570bca 0x1abc340400180d6 0x40a0400d8f4e 0x51c0928018801f)) (q (w 0x36541800c803f 0xc605480c50031 0xfe06281670105 0x74c0ec80f3003d) (w 0x5a40bf832f0582 0x341c62e80ca803f 0x6c06f404f8afa 0x20400687aa8037))) (q (q (w 0x9dc13783bd0036 0x27c20788a90f0e 0x6a006c0010c36 0xc9404f81bb1106) (w 0x400687cb0f36 0x1204174810e801b 0x5dc2fb85771316 0xc6408487250fde)) (q (w 0x1fa4192880b0e0a 0x343f2879f0f8a 0x17ac006c0010c36 0x29fc19381808037) (w 0x13c2bb88bd1506 0x43400f87e10bee 0x1f5404f8169007e 0xc2c00d87c30fae))))) (q (q (q (q (w 0x36000800d055e 0x6e66d873504b5 0x1b2c48886a715ed 0x2d4c1f584dd0d82) (w 0x12040c5806910aa 0x340a00fc355064a 0x184060404f891e 0x15e000842d013e)) (q (w 0x232c21b8017104d 0x1c943f780d5003e 0x40418c83550036 0x1f943cf83251436) (w 0x400683bd00ae 0x90c07c8758802f 0x3c40bb802f157e 0xd1440582670e1e))) (q (q (w 0x13ec31b881501ea 0xc943fc842d08d6 0x43f687a90c36 0x197c1ad89028037) (w 0xbb417d834513ce 0x1d4c48784d71616 0x27c437801b0e5e 0x20243fc87ed064a)) (q (w 0x400680170f52 0x4fc0728018802f 0x5e2f580168037 0x18200fc12d0131) (w 0x5c00687d5013e 0x43409a402f8002 0x5fc072801b065e 0x5a4391801f02d2)))) (q (q (q (w 0xbc3ce809f01de 0x5c3eb87db0faa 0x36000800d085a 0x342ee802305c9) (w 0x5a40e98564801b 0x6e03987a8802f 0x43fc81650ff5 0x8e646800c803f)) (q (w 0x1fb42ed8d610fcd 0x17bc011800d00be 0x8c006805f0fda 0x17a40ce87e6805f) (w 0x8a4250848d0cbe 0x47439282ff124e 0x5a401f8d57002e 0x1f942fb852b0fd2))) (q (q (w 0x34011802f1506 0x10943db40578002 0x42c0cb8a990bae 0x2dc08d40618c8e) (w 0x67403080ff084e 0x19f43408d110a4a 0x1f942fb852b1cca 0x340118a830fd2)) (q (w 0x3fc49240618002 0x23642e98b5e80d3 0x390c16b8349030a 0x30f43f4842d020a) (w 0x342be8cc114be 0xbc2fb80230fca 0x34445c8406b8002 0x14462e818d03ce)))))) (q (q (q (q (q (w 0x15c02a827900c2 0x224174806b0f3e 0xea43928a5f1982 0x15f42fb87e9001a) (w 0x401187e5005e 0x176c65f87e6805f 0xbc3e280850fda 0x401187e5001a)) (q (w 0x33940888016801b 0x1e84091803f023a 0x4c3d440178002 0x11c044872e8047) (w 0x482017c2e905fe 0x1a446880e300ca 0xfe688867d1722 0x6e2023c2e901d9))) (q (q (w 0x56c0018055046e 0x4a001c0010112 0x4c5d840558002 0x23c202bc6b90002) (w 0x2d473040618ce2 0x436f87a080cb 0x202c046870680d3 0x1fec19283190e4e)) (q (w 0x3430d87f50f42 0x23741b4406b8002 0x53c00c81671b1a 0x3d440280750226) (w 0x5f4016810109d6 0x18d4388818f0286 0xc9400684ff0c36 0x37200cc001127a)))) (q (q (q (w 0x104083802d0202 0xc9430d800d09fe 0x10400c85e7127a 0x33b401240198c36) (w 0x1042ce85251122 0x9630d800d09fe 0x94016c5e70f45 0x22cc00cc06b0032)) (q (w 0x2ec2eb4025864a 0x27ac66284290bfa 0xc84016852503c6 0x256c67088b3064e) (w 0x1e8454c80710506 0x6413c80250616 0x96439740198002 0x186c49e870f011a))) (q (q (w 0x72400681551012 0xc942ce855d0396 0xd5407040258f52 0x640128a32805b) (w 0x6600c87a90dbe 0xd3423d81670075 0x2bdc089804d00ea 0x20b438387270012)) (q (w 0x316c0c5857d0b76 0x9f435586d109ba 0x16942d181fb05fe 0x207c4e0880b0ae2) (w 0x13fc30d8325196a 0x400c8603001a 0x50c40e879a8013 0x1c742d282ef05fa))))) (q (q (q (q (w 0xea42bf8caf187a 0x3418587a1115a 0x22012c0010bee 0x2600c80250dbe) (w 0x1a544488ced0071 0x2200cc59d0a4a 0x1f82004c5dd0bd6 0x96004800d00aa)) (q (w 0x34c01081830241 0x197c3228a710cce 0x16942d182ef05fa 0x27044528caf08de) (w 0x15f419287db103e 0x400487d7004a 0x86004879d0dbe 0x64012c5e90fb1))) (q (q (w 0xabc00487db0fae 0x235a01cc0010042 0x12405e81171476 0x14942a9889112e6) (w 0x39941a387db0b3a 0x243eb83450642 0x94000803904f2 0x1f0a010c0090042)) (q (w 0x12041b081790006 0xd1c45282e90992 0x14ac3ed800d0afe 0x1f5c2be8c5d0bee) (w 0x8401c82790012 0x199c06940038002 0x8601480098c8a 0xc609832501b1)))) (q (q (q (w 0x33140f140258b3a 0x6473b8cdd19da 0x17b400f81a30d2a 0xc22580250b3a) (w 0xc2d18c2a8033 0x3064662819a804b 0x16942e9828b03be 0x304c5af82bd0092)) (q (w 0x68c0828c811c86 0x7c0128a190032 0xc942f680030896 0x9600181a30206) (w 0x54401285e900e5 0x66001844b0032 0x22cc00c80a70005 0x4405c4025864a))) (q (q (w 0x2240bc87b50dfa 0x32bc24082e91386 0x1e84456829d114a 0xc225800d004a) (w 0x17b400c86030c6a 0x12b2012c0010c36 0x25540558927091a 0x1c9c54180e705fe)) (q (w 0x2143fa87c7002e 0x9415780190006 0xe342e440178002 0x1744560881f0676) (w 0x26344f6853514e2 0x642be85f71982 0x63401940398006 0x229465782e90072)))))))) (q (q (q (q (q (q (w 0x640b480170afa 0x49c01f4017804a 0xbfc1778e651a12 0x5c13c8051068e) (w 0xc0428025055e 0x314435c40178032 0x1fcc03481590bea 0x1fe43d085db064a)) (q (w 0x660008017001a 0xc22581590045 0x96000800d002e 0x3401285f50045) (w 0x400b80030896 0x9665f80028047 0x1064223800706d9 0x1c3c26680110a3e))) (q (q (w 0x2240bc8b65128e 0x41400b800d0976 0x1cba003c0010006 0x18d419280071302) (w 0x8c0aa861b0f52 0x11940214007802e 0x27141a04039801a 0x314201dc325004a)) (q (w 0x25fc6298a3d06fe 0xe401d87a50f46 0x8c0aa80070bb6 0x1e00c80170006) (w 0x1b3c5a7863300c9 0x17d40504023801a 0x9e400680170046 0x26bc3d14023800e)))) (q (q (q (w 0x642be85db0dbe 0x9e400b802302aa 0xbc52f4039800e 0x8c0aa80390d9e) (w 0x1e00b8019000e 0x112c00680590f51 0x6600380170006 0xc22580570019)) (q (w 0x176c6b087f2801b 0x8ca011c0010006 0xbbc56084ad0b4a 0x136c00b802508ea) (w 0x297c001894709b2 0x8c01287c90a1e 0x1e8a011c5f70bb6 0xc01187a1197e))) (q (q (w 0x1c00c800d0bb6 0x32fc3fc40078002 0xe0008003002e 0xc40185e9000d) (w 0xe00385df002e 0x10b400f80a30135 0x1ff4043804b0bc6 0xc00087f90f42)) (q (w 0x3c0318930800f 0x36001842d0266 0x20bc1a384990681 0x83c00680cf0652) (w 0x178c34285250d2a 0x33bc669400d8006 0x25940638e071bd6 0x11425c8bbb145e))))) (q (q (q (q (w 0x400185e3001a 0x22a453c88ae801b 0x14940b08af919d6 0xc01b800d0d0a) (w 0xf401b800d00aa 0x53408d400d8006 0x26c5d086f5027a 0x6c400810506ee)) (q (w 0x10b4006844b0346 0x162a006c003000e 0x112007c04f143e 0x255c067800f00f2) (w 0x204440c87c1005a 0x19c02584630f5a 0x1c292800d0056 0x1f4006c0010006))) (q (q (w 0x28ec419400f8006 0x5dc0a040178272 0x5c39740198002 0x103c036870f0032) (w 0x4c1bb88010fda 0x2054007844b0a72 0x400688090f52 0x2bd413888ae801b)) (q (w 0x1a14006852515f2 0x2ca007c003000e 0x12644c040138006 0x162a00bc955066a) (w 0xac1aa8cdb12ae 0x2bd400b80cf0026 0xdc342800f008a 0xc00680070a4a)))) (q (q (q (w 0x5e04280a2801f 0x18342fc89d1186d 0x2417e88bd1bfe 0x26a004c57d18ba) (w 0xeba00bc003002e 0x1e94107837700c2 0x3a43d64019802e 0xc00b80190f3e)) (q (w 0x61c2bc820c8033 0x270c4aa89810686 0x5c3d280190e3a 0x180c29280850056) (w 0xc0078007001a 0x661bb8b28802f 0x2bd43ab875f0cbd 0x24840e48525165a))) (q (q (w 0x3440483fb06ee 0x5c3d48105000e 0x2bc3f6401f801e 0xac40b84f5003e) (w 0x41400c870f1772 0xc00b800f0f52 0x20cc0148e72803f 0x223c47d8af500b6)) (q (w 0x1cbc17f857d1cee 0x202429283fb003e 0xddc49081c91002 0x1c006800f0f52) (w 0xc0d74007802e 0x740018d1e801b 0x3600385eb001a 0xc439981d900a5)))))) (q (q (q (q (q (w 0x1404180c70112 0x1794001842d02d2 0x1f8a006c007001a 0xac02580850bd6) (w 0x360018007001a 0xc00688db000d 0x201c2f387e2800f 0x22006c003000e)) (q (w 0x9042e6802908aa 0x3ac4c5888f11f6 0x15f400880b905d2 0x7440c88110c6a) (w 0x12ec044817b0ffa 0xc01587f10e66 0x1c4c05182d10002 0x74082881916ca))) (q (q (w 0x204400680850056 0x2a004c0030f5a 0x5ac11f400b83ae 0x1d40eb812f01d6) (w 0xd4031870302ee 0x4c3ea8469022a 0x9c025842d019e 0xc00085e3000e)) (q (w 0x178c3ce868504ca 0x1c22006c0030012 0x28c5b287e7015e 0x178c0a8872909ea) (w 0x3e082804b085a 0x19f420785af19f5 0x2aec18f83870dce 0xd438d860f0f22)))) (q (q (q (w 0x46001810517b2 0x75c05c81dd025d 0x1c14174817700ea 0x2d9408a8089089a) (w 0x11a402f87250fca 0x24025800d0bc6 0x98c00a40138002 0x12c27a8b650e22)) (q (w 0x1b2462d8144802b 0x4641c38205084e 0x41401a88331576 0x1c1c00bc0030afa) (w 0x545b2800b00de 0x4408280890976 0x12c216801d001e 0x1cac00b40158002))) (q (q (w 0x4c00a816f0e4e 0x10b4003800f0022 0x414004804b0bc6 0x962007c001001a) (w 0x2cdc1c781490fea 0x19ac15d85d30baa 0x3243f58a3b1832 0x46c08f87911576)) (q (w 0x340038105001e 0x12b456a400f8002 0x2cb438d87a7081e 0x1e7c25d800a8023) (w 0x1ed462e86fd0022 0x3438e8089115a 0x1e8c3d087a50096 0x242f1801b000e))))) (q (q (q (w 0x23ea005c001001e 0x22b44478c5d0042 0xbfc4c0874f048a 0x1e8400d800b12aa) (w 0x242f1800f0f4a 0xc00380fb0002 0x2400383068013 0x262ee80078006)) (q (w 0x7f413389d70065 0x248438981bd00ea 0x243f183770032 0x201c3e9800500ba) (w 0x1c0ac85db0f5a 0x1600385d90006 0xed2004c00700fe 0xc2ed86030f82))) (q (w 0x2400385d90002 0x177c0034001800a 0x31c02340018002 0x1c446b834703da) (w 0x82790002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h12 h16 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4149,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1039,Z2011,(R u57 Z3124 57)⟩,⟨Z287,Z1220,Z2329,Z3524⟩,⟨(R u12 Z520 12),Z1518,Z2437,Z3907⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1791 u33 33),(R u56 Z2766 56),Z4034⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1077 21),(R u57 Z2070 57),Z3231⟩,⟨Z391,Z1326,Z2349,Z3641⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1557 32),Z2486,Z3950⟩,⟨Z906,(R u37 Z1876 37),(R u56 Z2813 56),Z4057⟩⟩,⟨⟨(R u1 Z91 1),Z1129,(R (R Z2164 u105 105) u122 122),Z3321⟩,⟨(R u65 Z437 65),(R Z1388 u89 89),Z2371,Z3746⟩,⟨Z702,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R Z2588 u113 113) u122 122),Z3990⟩,⟨Z943,(R u37 Z1911 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4102⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1170 85),Z2252,Z3445⟩,⟨Z478,(R u85 Z1475 85),(R Z2408 u15 15),Z3817⟩,⟨(R u79 Z763 79),(R Z1737 u33 33),Z2682,Z4014⟩,⟨Z989,(R u37 Z1960 37),(R u123 (R u121 Z3036 121) 123),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1050 21),(R u36 Z2022 36),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z298 u69 69),(R u57 Z1245 57),Z2335,Z3559⟩,⟨Z532,Z1532,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3911⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1812 u100 100),Z2770,Z4041⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1082 21),(R u57 Z2083 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z401,(R (R Z1338 u89 89) u122 122),Z2354,Z3649⟩,⟨(R u79 Z645 79),Z1566,Z2541,Z3954⟩,⟨Z922,(R u101 Z1890 101),Z2823,Z4062⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1140 21),(R Z2169 u122 122),Z3326⟩,⟨(R u12 Z460 12),Z1435,Z2375,Z3753⟩,⟨Z709,(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3997⟩,⟨Z954,(R u101 Z1933 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4117⟩⟩,⟨⟨(R u36 Z157 36),(R u32 Z1187 32),(R (R Z2274 u76 76) u100 100),Z3491⟩,⟨Z492,Z1500,Z2413,Z3822⟩,⟨(R u79 Z769 79),(R Z1759 u100 100),(R (R Z2698 u100 100) u120 120),Z4018⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1971 37),(R u123 (R u121 Z3040 121) 123),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u36 Z2029 36),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u79 Z334 79),Z1288,Z2341,Z3604⟩,⟨(R u79 Z555 79),Z1544,Z2474,Z3916⟩,⟨Z896,(R u36 Z1825 36),Z2797,Z4045⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1104 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3296⟩,⟨Z405,Z1352,Z2361,Z3665⟩,⟨(R u79 Z656 79),(R u79 Z1595 79),Z2560,Z3959⟩,⟨Z926,(R u101 Z1895 101),Z2850,Z4084⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3375⟩,⟨Z469,(R (R Z1446 u76 76) u96 96),Z2385,Z3757⟩,⟨Z717,(R u36 Z1724 36),Z2613,Z4002⟩,⟨Z962,(R u101 Z1937 101),(R u57 Z2926 57),Z4122⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1193 32),(R u37 Z2281 37),Z3501⟩,⟨Z504,Z1507,(R u79 Z2418 79),Z3854⟩,⟨(R u79 Z773 79),Z1765,(R u37 (R u21 Z2716 21) 37),Z4025⟩,⟨Z1022,(R u101 Z1985 101),Z3096,Z4140⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4167,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),Z2052,(R Z3210 u122 122)⟩,⟨(R u79 Z346 79),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2345,Z3613⟩,⟨(R u12 Z567 12),(R Z1548 u96 96),Z2482,Z3943⟩,⟨Z901,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2803 u120 120),Z4052⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),Z2154,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u1 Z417 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2367,Z3701⟩,⟨(R (R Z692 u16 16) u142 142),(R Z1601 u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3983⟩,⟨Z932,(R u37 Z1906 37),(R Z2855 u120 120),Z4093⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1158 85),(R u123 Z2204 123),Z3424⟩,⟨(R u12 Z473 12),(R u21 Z1456 21),Z2394,Z3774⟩,⟨Z721,(R u36 Z1728 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4007⟩,⟨Z970,(R u101 Z1941 101),(R u123 (R u121 Z3026 121) 123),Z4126⟩⟩,⟨⟨Z247,(R u56 (R u32 Z1200 32) 56),(R Z2299 u173 173),Z3517⟩,⟨(R Z509 u76 76),(R u32 Z1513 32),(R u79 Z2427 79),Z3900⟩,⟨(R u79 Z807 79),(R u36 Z1774 36),(R u101 (R u85 Z2742 85) 101),Z4029⟩,⟨Z1033,(R u101 Z1995 101),(R u57 Z3111 57),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4151,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1041,(R u36 Z2016 36),Z3158⟩,⟨Z288,(R (R Z1230 u96 96) u120 120),Z2330,Z3525⟩,⟨(R u12 Z521 12),Z1519,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,(R u56 Z2767 56),Z4037⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1078 21),(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z392,Z1331,Z2350,Z3644⟩,⟨Z618,(R u32 Z1558 32),Z2487,Z3951⟩,⟨Z908,(R u37 Z1885 37),(R u56 Z2814 56),Z4058⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),(R (R Z2166 u105 105) u122 122),Z3322⟩,⟨(R u65 Z443 65),Z1422,Z2372,Z3747⟩,⟨Z703,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R (R Z2589 u113 113) u122 122),Z3992⟩,⟨Z944,(R u37 Z1913 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1171 85),Z2255,Z3446⟩,⟨Z479,(R u85 Z1481 85),Z2409,Z3818⟩,⟨(R u79 Z764 79),Z1755,Z2688,Z4015⟩,⟨Z990,(R u37 Z1961 37),(R u123 (R u121 Z3037 121) 123),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4157,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1057 21),(R u56 (R u36 Z2023 36) 56),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z300,(R u57 Z1248 57),Z2336,Z3560⟩,⟨(R Z538 u15 15),Z1533,Z2466,Z3912⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1814 u100 100),Z2771,Z4042⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1083 21),(R Z2086 u33 33),(R Z3261 u125 125)⟩,⟨Z402,(R (R Z1339 u89 89) u122 122),Z2356,Z3651⟩,⟨(R u79 Z647 79),Z1571,Z2547,Z3955⟩,⟨Z923,(R u101 Z1891 101),Z2824,Z4063⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1141 21),Z2170,Z3327⟩,⟨(R u12 Z462 12),(R (R Z1441 u76 76) u96 96),Z2376,Z3754⟩,⟨Z714,(R u101 (R u65 Z1698 65) 101),Z2594,Z3998⟩,⟨Z956,(R u101 Z1934 101),(R u57 Z2923 57),Z4118⟩⟩,⟨⟨(R u12 Z158 12),(R u56 Z1189 56),(R (R Z2275 u76 76) u100 100),Z3495⟩,⟨Z495,(R u32 Z1501 32),(R u79 Z2415 79),Z3823⟩,⟨(R u79 Z770 79),(R Z1760 u100 100),(R (R Z2699 u100 100) u120 120),Z4021⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1972 37),(R u123 (R u121 Z3041 121) 123),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4161,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R u56 (R u36 Z2030 36) 56),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u79 Z335 79),Z1293,Z2342,Z3608⟩,⟨(R u79 Z556 79),Z1545,Z2475,Z3917⟩,⟨Z897,(R u36 Z1831 36),Z2798,Z4047⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1105 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3302⟩,⟨Z406,Z1353,Z2362,Z3666⟩,⟨Z671,(R u79 Z1596 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3960⟩,⟨Z927,(R u101 Z1898 101),Z2852,Z4086⟩⟩,⟨⟨(R u65 Z127 65),(R Z1154 u151 151),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3380⟩,⟨(R u12 Z470 12),Z1447,Z2387,Z3765⟩,⟨Z718,(R u36 Z1725 36),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4003⟩,⟨Z967,(R u101 Z1938 101),(R u57 Z2927 57),Z4123⟩⟩,⟨⟨Z173,(R u56 Z1195 56),(R u37 Z2284 37),Z3503⟩,⟨Z505,Z1510,(R u79 Z2421 79),Z3866⟩,⟨(R u79 Z774 79),(R u36 Z1770 36),(R u37 (R u21 Z2719 21) 37),Z4026⟩,⟨Z1026,(R u101 Z1986 101),Z3098,Z4141⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1069 85),(R (R Z2058 u100 100) u120 120),Z3211⟩,⟨(R (R Z378 u16 16) u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2346,Z3632⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R Z1550 u96 96),Z2483,Z3944⟩,⟨Z902,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2806,Z4054⟩⟩,⟨⟨Z87,(R u85 Z1111 85),Z2156,Z3317⟩,⟨(R u1 Z420 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2368,Z3703⟩,⟨(R (R Z693 u16 16) u142 142),(R u32 Z1608 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3984⟩,⟨Z933,(R u37 Z1907 37),(R u56 Z2862 56),Z4094⟩⟩,⟨⟨Z139,(R u85 Z1159 85),(R u123 Z2206 123),Z3425⟩,⟨(R u12 Z474 12),(R u21 Z1458 21),Z2399,Z3810⟩,⟨Z723,Z1729,(R Z2643 u113 113),Z4008⟩,⟨Z971,Z1957,(R u123 (R u121 Z3027 121) 123),Z4127⟩⟩,⟨⟨(R Z270 u5 5),(R u56 Z1201 56),(R u101 Z2304 101),Z3519⟩,⟨Z512,(R u32 Z1514 32),(R u79 Z2428 79),Z3901⟩,⟨(R u79 Z812 79),(R u36 Z1775 36),Z2753,Z4031⟩,⟨Z1035,(R u101 Z1997 101),(R u57 Z3112 57),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4152,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u21 Z1044 21),(R u56 (R u36 Z2017 36) 56),Z3178⟩,⟨Z291,(R u57 Z1239 57),Z2332,Z3555⟩,⟨(R u12 Z522 12),Z1520,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3909⟩,⟨(R u21 (R u1 Z847 1) 21),Z1810,(R u56 Z2768 56),Z4039⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1080 21),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z395,(R (R Z1336 u89 89) u122 122),Z2351,Z3645⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1560 32),(R u57 Z2490 57),Z3952⟩,⟨Z920,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2815 56),Z4059⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1131 21),(R (R Z2167 u105 105) u122 122),Z3323⟩,⟨(R (R Z455 u89 89) u105 105),Z1424,Z2373,Z3749⟩,⟨Z706,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R Z2591 u113 113) u122 122),Z3995⟩,⟨Z945,(R Z1931 u166 166),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4115⟩⟩,⟨⟨(R u12 Z155 12),Z1180,Z2261,Z3447⟩,⟨Z484,(R u85 Z1487 85),Z2411,Z3820⟩,⟨(R u79 Z766 79),Z1756,(R (R Z2694 u100 100) u120 120),Z4016⟩,⟨Z995,(R u37 Z1969 37),(R u123 (R u121 Z3038 121) 123),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4158,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2025 56),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z331 79),(R u57 Z1251 57),Z2339,Z3601⟩,⟨(R u79 Z550 79),Z1536,Z2467,Z3913⟩,⟨Z883,(R u36 Z1819 36),Z2778,Z4043⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1085 21),Z2117,Z3291⟩,⟨Z403,(R Z1340 u122 122),Z2358,Z3661⟩,⟨(R u79 Z648 79),(R Z1579 u15 15),Z2548,Z3956⟩,⟨Z924,(R u101 Z1892 101),Z2826,Z4064⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1142 21),Z2181,Z3328⟩,⟨(R u12 Z463 12),(R (R Z1443 u76 76) u96 96),Z2382,Z3755⟩,⟨Z715,Z1712,Z2607,Z4000⟩,⟨Z957,(R u101 Z1935 101),(R u57 Z2924 57),Z4119⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u32 Z1190 32),Z2276,Z3496⟩,⟨Z502,(R u32 Z1503 32),Z2416,Z3824⟩,⟨(R u79 Z771 79),(R Z1761 u100 100),Z2700,Z4023⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1974 37),Z3052,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4165,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u56 Z2031 56),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u79 Z343 79),Z1296,Z2343,Z3610⟩,⟨(R u79 Z557 79),Z1546,Z2476,Z3941⟩,⟨Z898,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2799,Z4048⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1107 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u1 Z408 1),Z1358,Z2365,Z3668⟩,⟨Z688,(R u79 Z1598 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3981⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),(R Z2853 u120 120),Z4088⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3415⟩,⟨(R u12 Z471 12),(R u21 Z1449 21),Z2388,Z3769⟩,⟨Z719,(R u36 Z1726 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4004⟩,⟨Z968,(R u101 Z1939 101),(R u57 Z2928 57),Z4124⟩⟩,⟨⟨Z179,(R u32 Z1196 32),(R u37 Z2287 37),Z3505⟩,⟨(R Z506 u76 76),(R u32 Z1511 32),(R u79 Z2424 79),Z3868⟩,⟨(R u79 Z775 79),(R u36 Z1771 36),(R u37 (R u21 Z2720 21) 37),Z4027⟩,⟨Z1029,(R u101 Z1987 101),(R Z3104 u122 122),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1073 85),(R (R Z2060 u100 100) u120 120),Z3225⟩,⟨(R (R Z379 u16 16) u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2347,Z3635⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1553,Z2484,Z3945⟩,⟨Z903,(R u37 Z1873 37),(R u56 Z2811 56),Z4055⟩⟩,⟨⟨Z88,(R u85 Z1112 85),Z2158,Z3318⟩,⟨(R u1 Z421 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2369,Z3742⟩,⟨(R (R Z694 u16 16) u142 142),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2579,Z3985⟩,⟨Z936,(R u37 Z1908 37),(R u56 Z2863 56),Z4098⟩⟩,⟨⟨Z141,(R u85 Z1166 85),(R Z2218 u105 105),Z3427⟩,⟨(R u12 Z475 12),(R u21 Z1461 21),(R Z2404 u15 15),Z3813⟩,⟨(R u79 Z761 79),Z1730,Z2675,Z4012⟩,⟨Z972,Z1958,(R u123 (R u121 Z3028 121) 123),Z4128⟩⟩,⟨⟨Z284,(R u56 (R u32 Z1202 32) 56),(R u101 Z2317 101),Z3521⟩,⟨(R u12 Z515 12),(R u32 Z1515 32),Z2429,Z3902⟩,⟨Z818,Z1782,(R u56 Z2764 56),Z4032⟩,⟨Z1036,(R u101 Z1998 101),(R u57 Z3117 57),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4153,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),(R u56 Z2019 56),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),Z2333,Z3557⟩,⟨Z528,Z1525,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3910⟩,⟨(R u21 (R u1 Z849 1) 21),Z1811,(R u56 Z2769 56),Z4040⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1081 21),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z400,(R (R Z1337 u89 89) u122 122),Z2353,Z3647⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1562 32),(R Z2511 u33 33),Z3953⟩,⟨Z921,(R u101 Z1889 101),(R u56 Z2816 56),Z4060⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1133 21),(R (R Z2168 u105 105) u122 122),Z3325⟩,⟨Z459,Z1429,Z2374,Z3752⟩,⟨Z707,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R Z2592 u113 113) u122 122),Z3996⟩,⟨Z946,(R u101 Z1932 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1182,(R (R Z2273 u76 76) u100 100),Z3488⟩,⟨Z491,(R (R Z1496 u89 89) u125 125),(R u79 Z2412 79),Z3821⟩,⟨(R u79 Z767 79),Z1758,(R (R Z2696 u100 100) u120 120),Z4017⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R u123 (R u121 Z3039 121) 123),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4159,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u56 (R u36 Z2028 36) 56),Z3198⟩,⟨Z333,Z1256,Z2340,Z3602⟩,⟨(R u79 Z551 79),Z1543,Z2472,Z3915⟩,⟨Z894,(R u36 Z1822 36),Z2796,Z4044⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1103 85),Z2135,Z3293⟩,⟨Z404,Z1341,Z2359,Z3663⟩,⟨Z651,(R u79 Z1591 79),Z2551,Z3958⟩,⟨Z925,(R u101 Z1894 101),Z2832,Z4082⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1143 21),Z2188,Z3372⟩,⟨Z466,(R (R Z1445 u76 76) u96 96),Z2383,Z3756⟩,⟨Z716,(R u36 Z1723 36),Z2610,Z4001⟩,⟨Z959,(R u101 Z1936 101),(R u57 Z2925 57),Z4121⟩⟩,⟨⟨(R u36 Z160 36),(R u56 (R u32 Z1191 32) 56),(R u37 Z2278 37),Z3500⟩,⟨Z503,(R u32 Z1504 32),(R u79 Z2417 79),Z3825⟩,⟨(R u79 Z772 79),(R Z1762 u100 100),(R u37 (R u21 Z2710 21) 37),Z4024⟩,⟨Z1016,(R Z1983 u167 167),(R u123 Z3088 123),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4166,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),Z2046,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u79 Z344 79),Z1305,Z2344,Z3612⟩,⟨(R Z562 u76 76),(R Z1547 u96 96),Z2478,Z3942⟩,⟨Z899,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2802 u120 120),Z4049⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1108 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u1 Z414 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2366,Z3670⟩,⟨Z690,(R u79 Z1599 79),(R (R Z2564 u52 52) u178 178),Z3982⟩,⟨Z930,Z1905,(R Z2854 u120 120),Z4090⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3417⟩,⟨(R u12 Z472 12),(R u21 Z1452 21),Z2390,Z3773⟩,⟨Z720,(R u36 Z1727 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4006⟩,⟨Z969,(R u101 Z1940 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4125⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u56 (R u32 Z1197 32) 56),(R u37 Z2290 37),Z3506⟩,⟨(R Z507 u76 76),(R u32 Z1512 32),(R u79 Z2426 79),Z3899⟩,⟨(R u79 Z805 79),(R u36 Z1773 36),(R u101 (R u85 Z2736 85) 101),Z4028⟩,⟨Z1030,(R u101 Z1988 101),(R u57 Z3106 57),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),Z3227⟩,⟨Z382,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2348,Z3639⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1554 32),Z2485,Z3948⟩,⟨Z904,(R u37 Z1875 37),(R u56 Z2812 56),Z4056⟩⟩,⟨⟨(R u1 Z90 1),Z1128,Z2161,Z3319⟩,⟨(R u65 Z434 65),(R u123 Z1387 123),Z2370,Z3745⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2586,Z3986⟩,⟨Z941,(R u37 Z1910 37),(R u56 Z2875 56),Z4100⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1167 85),Z2250,Z3428⟩,⟨Z477,(R u21 Z1464 21),(R Z2406 u15 15),Z3816⟩,⟨(R u79 Z762 79),Z1732,Z2677,Z4013⟩,⟨Z984,(R u37 Z1959 37),(R u123 (R u121 Z3029 121) 123),Z4130⟩⟩,⟨⟨Z285,Z1214,(R (R Z2325 u105 105) u125 125),Z3522⟩,⟨(R u12 Z516 12),(R u32 Z1516 32),Z2435,Z3905⟩,⟨Z830,Z1785,(R u56 Z2765 56),Z4033⟩,⟨Z1038,Z2009,(R u57 Z3118 57),Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
