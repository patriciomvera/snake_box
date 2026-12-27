import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 1196166) (lf 8523309111) (lf 13503584177088541540430) (lf 125358687682646)) (node (lf 87971266216078) (lf 4058707078566841466894) (lf 16577781975) (lf 87971266216078)) (node (lf 12684992653) (lf 6376104027) (lf 3162411) (lf 12684992653)) (node (lf 1098981675520925860) (lf 9445746396616225063072) (lf 139647641436176) (lf 1098981675520925860))) (node (node (lf 13691617421) (lf 9445602263833815416992) (lf 1144046262788145326) (lf 139654083887216)) (node (lf 125905692598437) (lf 16174948559) (lf 2072701) (lf 125905692598437)) (node (lf 1450033) (lf 12839492374438441861196) (lf 3277119) (lf 1450033)) (node (lf 106115288719513) (lf 9003074085041038983332) (lf 1572928) (lf 106115288719513))) (node (node (lf 696373) (lf 127007486173319) (lf 9445818464107209818288) (lf 696373)) (node (lf 127005338427527) (lf 14430134419) (lf 1153061709118619886) (lf 127005338427527)) (node (lf 132503030849705) (lf 69825364451415) (lf 3178845) (lf 132503030849705)) (node (lf 12685107355) (lf 16175145189) (lf 100067638165556) (lf 12685107355))) (node (node (lf 118209782145171) (lf 1679437) (lf 2056419) (lf 118209782145171)) (node (lf 483373) (lf 5839044630) (lf 1157564759124213952) (lf 483373)) (node (lf 3959857203) (lf 17114587351) (lf 3342703) (lf 3959857203)) (node (lf 106115557187765) (lf 132507057823949) (lf 138550679928886) (lf 106115557187765)))) (node (node (node (lf 11208351879) (lf 1432213954629124142) (lf 140203907735783) (lf 139652339056726)) (node (lf 53328528744465) (lf 13893165199) (lf 8523849851) (lf 53328528744465)) (node (lf 3288719399) (lf 14832853147) (lf 3309867) (lf 3288719399)) (node (lf 30239925518358) (lf 15504023779) (lf 100065759117336) (lf 30239925518358))) (node (node (lf 13892722831) (lf 1630279) (lf 62129856946225) (lf 13892722831)) (node (lf 125355869667493) (lf 15101206733) (lf 68727664771132) (lf 125355869667493)) (node (lf 35737416605737) (lf 139103053766869) (lf 3211591) (lf 35737416605737)) (node (lf 101716973658265) (lf 60480052543558) (lf 1867876) (lf 101716973658265))) (node (node (lf 152837888065559) (lf 1044953874766020804) (lf 1007667) (lf 152837888065559)) (node (lf 1035927981531652230) (lf 753749) (lf 1148555360443678942) (lf 1035927981531652230)) (node (lf 106114751766697) (lf 123710025195735) (lf 3318163) (lf 106114751766697)) (node (lf 1126003273486450842) (lf 1941613) (lf 125356405981236) (lf 1126003273486450842))) (node (node (lf 1253401) (lf 14027432133) (lf 1859763) (lf 1253401)) (node (lf 1532077) (lf 9076798002144061571222) (lf 3350935) (lf 1532077)) (node (lf 12550840499) (lf 53332690051105) (lf 3309947) (lf 12550840499)) (node (lf 139101174472885) (lf 132507057627309) (lf 123158187999296) (lf 139101174472885)))) (node (node (node (lf 9731907719) (lf 35738221944865) (lf 140203907735727) (lf 139653010145376)) (node (lf 12953329817) (lf 1712209) (lf 8523833403) (lf 12953329817)) (node (lf 909359) (lf 53332555817045) (lf 3244337) (lf 909359)) (node (lf 1107986675685277846) (lf 7248584802) (lf 125354526933016) (lf 1107986675685277846))) (node (node (lf 7674638256168252850312) (lf 179227241136199) (lf 508967238280806448) (lf 7674638256168252850312)) (node (lf 56628540203047) (lf 16175079633) (lf 9445872513900345000124) (lf 56628540203047)) (node (lf 62126769446957) (lf 139103053717709) (lf 3195211) (lf 62126769446957)) (node (lf 833265998702641304) (lf 9076870068535266394310) (lf 2080894) (lf 833265998702641304))) (node (node (lf 10268893319) (lf 1044953874766020744) (lf 2056437) (lf 10268893319)) (node (lf 3221561382) (lf 1098999269854716114) (lf 141304358904033) (lf 3221561382)) (node (lf 132503030833297) (lf 140202833862863) (lf 3309923) (lf 132503030833297)) (node (lf 68723570860085) (lf 68727060930637) (lf 139650057355316) (lf 68723570860085))) (node (node (lf 972865490711134344) (lf 15906480325) (lf 16980549845) (lf 972865490711134344)) (node (lf 4094042157) (lf 119311441764505) (lf 3227927) (lf 4094042157)) (node (lf 1482805) (lf 53332622934048) (lf 98965710602256) (lf 1482805)) (node (lf 1135012671898730676) (lf 1135039063399170220) (lf 138551351017536) (lf 1135012671898730676)))) (node (node (node (lf 92919001391241) (lf 1153027620096901296) (lf 131407143362735) (lf 131956831289446)) (node (lf 15101075617) (lf 53331750395921) (lf 16980598971) (lf 15101075617)) (node (lf 11745419407) (lf 68725987057749) (lf 3178813) (lf 11745419407)) (node (lf 106115288719541) (lf 9003074085041039229124) (lf 139648178307096) (lf 106115288719541))) (node (node (lf 945853788618670227) (lf 15503909063) (lf 132507192107217) (lf 945853788618670227)) (node (lf 100616656707719) (lf 14430150867) (lf 2089087) (lf 100616656707719)) (node (lf 62126769446929) (lf 69825498701915) (lf 3342667) (lf 62126769446929)) (node (lf 4094124083) (lf 132506789404901) (lf 117659019165736) (lf 4094124083))) (node (node (lf 118207768879239) (lf 181425459019852) (lf 2056439) (lf 118207768879239)) (node (lf 8560118005452542083208) (lf 1761367) (lf 141304224686273) (lf 8560118005452542083208)) (node (lf 132504104607889) (lf 14967070935) (lf 3342701) (lf 132504104607889)) (node (lf 68723570810925) (lf 13429734148748914294828) (lf 123157516910646) (lf 68723570810925))) (node (node (lf 972878685320454280) (lf 7449747535) (lf 16443416757) (lf 972878685320454280)) (node (lf 11879686285) (lf 15101272277) (lf 3227943) (lf 11879686285)) (node (lf 9002857885867424759972) (lf 8302034753247350751392) (lf 123154966773776) (lf 9002857885867424759972)) (node (lf 8523358267) (lf 62129856897071) (lf 131955623329876) (lf 8523358267))))) (node (node (node (node (lf 10134560903) (lf 8523276335) (lf 13503584177088541540398) (lf 126458199326806)) (node (lf 122056529330318) (lf 14966989007) (lf 16577781943) (lf 122056529330318)) (node (lf 15906349229) (lf 8255152219) (lf 3195179) (lf 15906349229)) (node (lf 1499191) (lf 1859683) (lf 1245208) (lf 1499191))) (node (node (lf 148437156888591) (lf 14295867589) (lf 1144045712428351662) (lf 139654889193596)) (node (lf 125906229469349) (lf 14027448465) (lf 68726792364093) (lf 125906229469349)) (node (lf 35737416622121) (lf 12839492372788973043788) (lf 3309887) (lf 35737416622121)) (node (lf 101717107875993) (lf 1892455) (lf 1736788) (lf 101717107875993))) (node (node (lf 1237015) (lf 127008023044231) (lf 9445818464106941382832) (lf 1237015)) (node (lf 127005875298439) (lf 14698569875) (lf 1153061709118619870) (lf 127005875298439)) (node (lf 106114751783057) (lf 69825364418639) (lf 3277149) (lf 106114751783057)) (node (lf 16845873339) (lf 132506789388457) (lf 105565196386356) (lf 16845873339))) (node (node (lf 12282159239) (lf 6241787981) (lf 2056403) (lf 12282159239)) (node (lf 483375) (lf 51682885550102) (lf 1157564758318907584) (lf 483375)) (node (lf 3959873587) (lf 17114587343) (lf 3252619) (lf 3959873587)) (node (lf 139101174472891) (lf 132507057823917) (lf 139650191573046) (lf 139101174472891)))) (node (node (node (lf 11208417415) (lf 1581121) (lf 132507192058063) (lf 125359358771296)) (node (lf 53330676293657) (lf 16040845519) (lf 8389615707) (lf 53330676293657)) (node (lf 401455) (lf 14698569883) (lf 3326251) (lf 401455)) (node (lf 101717107859607) (lf 15436906723) (lf 105563317338136) (lf 101717107859607))) (node (node (lf 13892968591) (lf 56630687948871) (lf 62129856716849) (lf 13892968591)) (node (lf 1368103) (lf 16174948557) (lf 68726725247036) (lf 1368103)) (node (lf 26941055115281) (lf 123709890928845) (lf 3227975) (lf 26941055115281)) (node (lf 106115288604825) (lf 60480052543526) (lf 1884262) (lf 106115288604825))) (node (node (lf 10268893331) (lf 972891882010476680) (lf 811059) (lf 10268893331)) (node (lf 1384489) (lf 121510599237843) (lf 141304359002353) (lf 1384489)) (node (lf 132503030833321) (lf 15101321435) (lf 3342687) (lf 132503030833321)) (node (lf 1548349) (lf 68727060930661) (lf 126455917625396) (lf 1548349))) (node (node (lf 2214797335) (lf 14832771277) (lf 1728691) (lf 2214797335)) (node (lf 1532079) (lf 9076770979996205891734) (lf 3162383) (lf 1532079)) (node (lf 12148170899) (lf 53332689952801) (lf 83572547584016) (lf 12148170899)) (node (lf 139101174472877) (lf 139104127590605) (lf 125357211287616) (lf 139101174472877)))) (node (node (node (lf 92919001325703) (lf 35738154827808) (lf 132507191861423) (lf 131956697071716)) (node (lf 15100813465) (lf 62128917192783) (lf 13946306041455445753914) (lf 15100813465)) (node (lf 11879702695) (lf 68725987057755) (lf 3309873) (lf 11879702695)) (node (lf 9076626847213796245654) (lf 827490) (lf 126454038577176) (lf 9076626847213796245654))) (node (node (lf 10403111059) (lf 14430101703) (lf 62129789599792) (lf 10403111059)) (node (lf 1324114369164197927) (lf 15101206673) (lf 9445872513899808129212) (lf 1324114369164197927)) (node (lf 35737416572945) (lf 1135030266232520908) (lf 3244363) (lf 35737416572945)) (node (lf 864792845495894168) (lf 9076870068535266394278) (lf 98967321215016) (lf 864792845495894168))) (node (node (lf 12282175639) (lf 1044953874766004360) (lf 2007267) (lf 12282175639)) (node (lf 393257) (lf 1098997070630109380) (lf 141304358904001) (lf 393257)) (node (lf 106114751733905) (lf 15101321423) (lf 3178861) (lf 106114751733905)) (node (lf 35738221977645) (lf 68727060930605) (lf 105565330604086) (lf 35738221977645))) (node (node (lf 972878685320454294) (lf 15906611405) (lf 16980549813) (lf 972878685320454294)) (node (lf 7315267629) (lf 15101272279) (lf 3277079) (lf 7315267629)) (node (lf 4026966066) (lf 53332622835744) (lf 100065222246416) (lf 4026966066)) (node (lf 1135012671898730668) (lf 1135037413527748780) (lf 139650862661696) (lf 1135012671898730668)))) (node (node (node (lf 10268844169) (lf 1153027620096901280) (lf 140203773255855) (lf 138553901154406)) (node (lf 106113677861009) (lf 62128917192721) (lf 17114816731) (lf 106113677861009)) (node (lf 16040452263) (lf 68725987057741) (lf 3277117) (lf 16040452263)) (node (lf 101717107974313) (lf 9003074085041039229092) (lf 1376296) (lf 101717107974313))) (node (node (lf 434201) (lf 14430036103) (lf 9445818464107210014928) (lf 434201)) (node (lf 127005875314855) (lf 14698586323) (lf 8523735135) (lf 127005875314855)) (node (lf 91882494649641645491191824) (lf 53332690001999) (lf 3211601) (lf 91882494649641645491191824)) (node (lf 8254890043) (lf 15638257893) (lf 123156577386536) (lf 8254890043))) (node (node (lf 118209782161559) (lf 1695949) (lf 2023651) (lf 118209782161559)) (node (lf 8560118009301034123400) (lf 52232641372183) (lf 141304224555201) (lf 8560118009301034123400)) (node (lf 8855301943827497320616) (lf 17114587355) (lf 3162479) (lf 8855301943827497320616)) (node (lf 11658630518499585720364) (lf 13429788193594314162220) (lf 125356540198966) (lf 11658630518499585720364))) (node (node (lf 12550627475) (lf 6375989319) (lf 17114783975) (lf 12550627475)) (node (lf 15906250925) (lf 123709622493337) (lf 3260711) (lf 15906250925)) (node (lf 1098981675520925874) (lf 9445746397716005191840) (lf 125353990062096) (lf 1098981675520925874)) (node (lf 4362526767) (lf 69826572574799) (lf 138552693194836) (lf 4362526767))))) (node (node (node (node (lf 11208302727) (lf 1432179869768663086) (lf 13503521126143398363182) (lf 131955757547606)) (node (lf 1318945) (lf 14966972615) (lf 16577650871) (lf 1318945)) (node (lf 15906218125) (lf 14967087323) (lf 3244331) (lf 15906218125)) (node (lf 3691405351) (lf 6913040483) (lf 92369177608216) (lf 3691405351))) (node (node (lf 9731956871) (lf 15369609413) (lf 1974385) (lf 9731956871)) (node (lf 125906229502117) (lf 132506252353743) (lf 68727664902236) (lf 125906229502117)) (node (lf 26941189333009) (lf 123709890978005) (lf 3326271) (lf 26941189333009)) (node (lf 106115288703145) (lf 61029808365639) (lf 1753174) (lf 106115288703145))) (node (node (lf 47832447000599) (lf 1035945575865442438) (lf 9445818463007429755056) (lf 47832447000599)) (node (lf 819750800968704134) (lf 981902380739747986) (lf 1153061709118554334) (lf 819750800968704134)) (node (lf 132504104607919) (lf 12913288357932669026382) (lf 3293533) (lf 132504104607919)) (node (lf 12550824091) (lf 15638241449) (lf 116560312827956) (lf 12550824091))) (node (node (lf 14429642887) (lf 7315529805) (lf 2056371) (lf 14429642887)) (node (lf 163831125229612) (lf 9076798002144061571270) (lf 1157563658807279808) (lf 163831125229612)) (node (lf 1378133375436881971) (lf 1843297) (lf 3187075) (lf 1378133375436881971)) (node (lf 139100906021045) (lf 139104396091597) (lf 116561118134336) (lf 139100906021045)))) (node (node (node (lf 13355901063) (lf 4362575921) (lf 132507192058031) (lf 131956428636256)) (node (lf 53330676293649) (lf 16040714383) (lf 8389615675) (lf 53330676293649)) (node (lf 385063) (lf 9224371956933029675162) (lf 3178801) (lf 385063)) (node (lf 828762948696850582) (lf 1876069) (lf 117657945423896) (lf 828762948696850582))) (node (node (lf 7674566190327676371080) (lf 179226167328839) (lf 62129789829200) (lf 7674566190327676371080)) (node (lf 30239724216359) (lf 14027432081) (lf 9445872513900345131228) (lf 30239724216359)) (node (lf 62125695672361) (lf 139103322218709) (lf 3293511) (lf 62125695672361)) (node (lf 864792845495992488) (lf 56631426072614) (lf 1966192) (lf 864792845495992488))) (node (node (lf 100615582834835) (lf 1044949476048404616) (lf 8188084274) (lf 100615582834835)) (node (lf 3221561382) (lf 9003002018649834406084) (lf 141304359002337) (lf 3221561382)) (node (lf 106114751766673) (lf 123710025162959) (lf 3195235) (lf 106114751766673)) (node (lf 35738222026805) (lf 62129722662989) (lf 131953475846196) (lf 35738222026805))) (node (node (lf 2147688470) (lf 15906513101) (lf 9224480056518695862450) (lf 2147688470)) (node (lf 12483674284) (lf 9076798002144061472918) (lf 3162391) (lf 12483674284)) (node (lf 12550856883) (lf 53332555735073) (lf 1179664) (lf 12550856883)) (node (lf 139100905971885) (lf 139104127590573) (lf 126456722931776) (lf 139100905971885)))) (node (node (node (lf 10268778631) (lf 141300197728417) (lf 140203773452495) (lf 138553766936676)) (node (lf 12953329809) (lf 53331750412305) (lf 17114833147) (lf 12953329809)) (node (lf 11879702671) (lf 68725718605909) (lf 3326257) (lf 11879702671)) (node (lf 1107986675685179542) (lf 884837) (lf 131951596797976) (lf 1107986675685179542))) (node (node (lf 14161207443) (lf 15503843527) (lf 62129655382064) (lf 14161207443)) (node (lf 100617059377319) (lf 16174948497) (lf 9335178535360133824700) (lf 100617059377319)) (node (lf 62126769446953) (lf 1826911) (lf 3260747) (lf 62126769446953)) (node (lf 864792845361676440) (lf 9076843046387410583718) (lf 100066832859176) (lf 864792845361676440))) (node (node (lf 14429659287) (lf 647245) (lf 2007251) (lf 14429659287)) (node (lf 101716168335525) (lf 1098999269653364932) (lf 141304358772929) (lf 101716168335525)) (node (lf 132504104607913) (lf 17114603743) (lf 3195245) (lf 132504104607913)) (node (lf 68723839311925) (lf 68726792429645) (lf 116560447045686) (lf 68723839311925))) (node (node (lf 972878684850667656) (lf 5436465223) (lf 16443547861) (lf 972878684850667656)) (node (lf 7315365933) (lf 123709622509721) (lf 3293463) (lf 7315365933)) (node (lf 103916265447589) (lf 53332488618016) (lf 105562780467216) (lf 103916265447589)) (node (lf 1135012671898681516) (lf 1957999) (lf 125358553464916) (lf 1135012671898681516)))) (node (node (node (lf 11342585993) (lf 1153027620096835744) (lf 1144046262788341966) (lf 139653412798566)) (node (lf 123708011454617) (lf 12396716465226540220432) (lf 17114816699) (lf 123708011454617)) (node (lf 16040452239) (lf 68725718556749) (lf 3211583) (lf 16040452239)) (node (lf 101717107974297) (lf 8707908163813707907236) (lf 1474612) (lf 101717107974297))) (node (node (lf 696345) (lf 15503777927) (lf 9445818464107210014896) (lf 696345)) (node (lf 127004935774343) (lf 14295916691) (lf 69827176546398) (lf 127004935774343)) (node (lf 106114751783081) (lf 69825498701911) (lf 3260753) (lf 106114751783081)) (node (lf 483379) (lf 16175145191) (lf 131952670539816) (lf 483379))) (node (node (lf 12282159251) (lf 1794255) (lf 2023635) (lf 12282159251)) (node (lf 8560118009301034107016) (lf 6308945990) (lf 141303419248833) (lf 8560118009301034107016)) (node (lf 1466419) (lf 140202699579599) (lf 3285391) (lf 1466419)) (node (lf 11658900736126696767532) (lf 13429788191944442740780) (lf 126456051843126) (lf 11658900736126696767532))) (node (node (lf 14698373275) (lf 7449731143) (lf 17114783959) (lf 14698373275)) (node (lf 12684992677) (lf 14564368537) (lf 3309863) (lf 12684992677)) (node (lf 1098979476296319140) (lf 9445746397716005126304) (lf 126453501706256) (lf 1098979476296319140)) (node (lf 8523358263) (lf 69826438291535) (lf 139652204838996) (lf 8523358263))))) (node (node (node (node (lf 13355786375) (lf 1432213955031810094) (lf 13503584176538181550126) (lf 138552827412566)) (node (lf 35736342700049) (lf 16040714439) (lf 2056315) (lf 35736342700049)) (node (lf 1433647) (lf 16846135515) (lf 3260715) (lf 1433647)) (node (lf 3691307031) (lf 194620404039779) (lf 98966247473176) (lf 3691307031))) (node (node (lf 11745239183) (lf 15369674949) (lf 62129856946257) (lf 11745239183)) (node (lf 98967590600869) (lf 132505178595473) (lf 68727664902204) (lf 98967590600869)) (node (lf 62125695688745) (lf 139103322218715) (lf 3350935) (lf 62125695688745)) (node (lf 106115288703129) (lf 61029808136231) (lf 1835104) (lf 106115288703129))) (node (node (lf 152835740336151) (lf 14564253833) (lf 1007715) (lf 152835740336151)) (node (lf 1035923583082487942) (lf 1744981) (lf 1153061708850118878) (lf 1035923583082487942)) (node (lf 132503030849681) (lf 12913288357382577635406) (lf 3211615) (lf 132503030849681)) (node (lf 16845856923) (lf 16175145129) (lf 123157382692916) (lf 16845856923))) (node (node (lf 14429905047) (lf 7315628109) (lf 1859795) (lf 14429905047)) (node (lf 1433773) (lf 8191327264458147414166) (lf 3318163) (lf 1433773)) (node (lf 12282405043) (lf 53332690051153) (lf 3219847) (lf 12282405043)) (node (lf 106115557138605) (lf 139104396091565) (lf 117660629778496) (lf 106115557138605)))) (node (node (node (lf 13356032135) (lf 4362477601) (lf 140203907735759) (lf 138553498501216)) (node (lf 10805780625) (lf 8781650092566125265038) (lf 8523833435) (lf 10805780625)) (node (lf 7449468967) (lf 1810525) (lf 3211569) (lf 7449468967)) (node (lf 1107986675685277862) (lf 7248584802) (lf 123155503644696) (lf 1107986675685277862))) (node (node (lf 7674638256168252850316) (lf 179227241070663) (lf 62129789829168) (lf 7674638256168252850316)) (node (lf 56628540153895) (lf 132506252353741) (lf 9445872513900345131196) (lf 56628540153895)) (node (lf 35737416605713) (lf 139103322218701) (lf 3162443) (lf 35737416605713)) (node (lf 864792845495992472) (lf 60480052314150) (lf 2064508) (lf 864792845495992472))) (node (node (lf 118207768879251) (lf 1044953874094915720) (lf 2023669) (lf 118207768879251)) (node (lf 335910) (lf 990910679573217476) (lf 141304359002305) (lf 335910)) (node (lf 132504104607917) (lf 15101321431) (lf 3228003) (lf 132504104607917)) (node (lf 68723839311931) (lf 62129722662957) (lf 138550545711156) (lf 68723839311931))) (node (node (lf 828750302635278472) (lf 14832738501) (lf 16980549861) (lf 828750302635278472)) (node (lf 1417261) (lf 14564384981) (lf 3211543) (lf 1417261)) (node (lf 12282388627) (lf 53332622934096) (lf 92368640737296) (lf 12282388627)) (node (lf 864795044787683500) (lf 1080994217999302828) (lf 131954281152576) (lf 864795044787683500)))) (node (node (node (lf 11342520455) (lf 869298094524989600) (lf 140203773452463) (lf 139653278580836)) (node (lf 15100813457) (lf 62128917192781) (lf 16980599003) (lf 15100813457)) (node (lf 16040468655) (lf 53332555767885) (lf 3227955) (lf 16040468655)) (node (lf 1107986125593821334) (lf 130307497681061) (lf 138548666662936) (lf 1107986125593821334))) (node (node (lf 14161240211) (lf 13893165191) (lf 141303419363565) (lf 14161240211)) (node (lf 127005338443943) (lf 132506252353681) (lf 9445872510601273245884) (lf 127005338443943)) (node (lf 62125695639569) (lf 53332690034775) (lf 3293515) (lf 62125695639569)) (node (lf 499771) (lf 9076870067985174806694) (lf 105564391079976) (lf 499771))) (node (node (lf 100615582834823) (lf 745551) (lf 2007219) (lf 100615582834823)) (node (lf 97318121808009) (lf 1098999269854716100) (lf 141304224686305) (lf 97318121808009)) (node (lf 132503030800529) (lf 140202699612375) (lf 3309933) (lf 132503030800529)) (node (lf 68723839311917) (lf 68726792429613) (lf 117659958689846) (lf 68723839311917))) (node (node (lf 7969822190145161576584) (lf 6376005711) (lf 16443547829) (lf 7969822190145161576584)) (node (lf 11879686309) (lf 14564384921) (lf 3211559) (lf 11879686309)) (node (lf 846777897163571364) (lf 9445746397716005191888) (lf 117657408552976) (lf 846777897163571364)) (node (lf 4362559543) (lf 69826572574823) (lf 126458065109076) (lf 4362559543)))) (node (node (node (lf 11342651529) (lf 1153027619828400288) (lf 1080995317645164718) (lf 138554572243056)) (node (lf 123708011454609) (lf 15101206735) (lf 16846119099) (lf 123708011454609)) (node (lf 1071953480082833550) (lf 12839366271999406669900) (lf 3244351) (lf 1071953480082833550)) (node (lf 106115288719529) (lf 9003056068993060733092) (lf 1490998) (lf 106115288719529))) (node (node (lf 5704687641) (lf 118211393151111) (lf 8892402629997261095088) (lf 5704687641)) (node (lf 127005875364007) (lf 14698602707) (lf 9445881521099734106334) (lf 127005875364007)) (node (lf 97318524493969) (lf 69825498701903) (lf 3293521) (lf 97318524493969)) (node (lf 1007675) (lf 15638257833) (lf 139649252048936) (lf 1007675))) (node (node (lf 14429642899) (lf 14631420108) (lf 2023603) (lf 14429642899)) (node (lf 385069) (lf 6308945942) (lf 1157564759124345056) (lf 385069)) (node (lf 3691421747) (lf 14967038159) (lf 3309935) (lf 3691421747)) (node (lf 11658900734477227950124) (lf 139104396091621) (lf 131953610063926) (lf 11658900734477227950124))) (node (node (lf 14966595735) (lf 7449862223) (lf 17114783927) (lf 14966595735)) (node (lf 15906218149) (lf 15101272217) (lf 3326247) (lf 15906218149)) (node (lf 1098981675319574692) (lf 9445746397715736690848) (lf 138548129792016) (lf 1098981675319574692)) (node (lf 8523358255) (lf 69826438291503) (lf 123159664394326) (lf 8523358255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ae115833b05b9 0x6360c6845f0329 0x5de0bb84570301 0x12ca0c0c1670321) (w 0x5ea0cac4b708a2 0xd741724457834e 0x114c1d044b388fa 0x11c4168439d873a)) (q (w 0xd2c12f43a18576 0xb5c22a82ce896f 0x11c424a84ac859f 0x189623e82e885af) (w 0x1224254462780aa 0x12c02880008c53 0xb9c22e82ec8c57 0x18b61a6823305cf))) (q (q (w 0x17c227dc55d09f5 0x16da317c60f0132 0x1da318c1a9034e 0xe141d446338122) (w 0x171617e85c48c6b 0x18de24a84cf0961 0x12c231cc5670a61 0x11cc31b463b892a)) (q (w 0x13541bd463d83d2 0x11fc0c8463f86aa 0x16dc1e285ea8c83 0x191617e85e48c87) (w 0x191e2db81a30ba5 0x191c0d081ab0b69 0x16140cf858a8b6b 0xbaa2c2c5b50b12)))) (q (q (q (w 0x122425e46478472 0x192e11182cc8c93 0x12ba326c2ff0bd1 0x8ec176464f892a) (w 0xb42176c47d06c2 0x8ec173465188f2 0x195617e85d48ca7 0x5ea32bc6330b41)) (q (w 0x524076465988be 0x196e0d5859a8293 0x88232ec223059d 0xac41c0465f82aa) (w 0x198e17f85a68cc3 0x199618783c90969 0x13d2333c3df0329 0x6ac2d944e789ce))) (q (q (w 0x14da27ac6310b86 0x39412c85090a92 0x18c620880ec8b67 0x2334c16b02f5) (w 0x7a4258423b8476 0x87a336c4730cd7 0x13a4285466f8122 0x7a410c44e981ca)) (q (w 0x19c622583928a17 0x189a339c49901d9 0x158c278462786c2 0x93c134825089e3) (w 0x19d605a818c84d3 0x19de2e3809d0b85 0x1ba33cc3850725 0x1424072467b8122))))) (q (q (q (q (w 0x24c1aa837e8a13 0x19fe0aa821e8cfb 0x1a0604c83550105 0x1a0e02b804d0001) (w 0x12a2342c01b00e1 0x89c1cf4687861e 0x1a2e24a84be8d13 0xe641cf80ff07e1)) (q (w 0x7940f680ec8d1b 0x1a460af81728d1f 0xb72349c4470721 0x5ac01c4695867a) (w 0x1a660b6846c8d2f 0x129234dc16d01d9 0xf2c2ef469d8912 0x3ec21d469f8bb6))) (q (q (w 0xfce21d83f30886 0x129a350c49d01d9 0xa6c1b946a387a6 0x1a9e14883748d4b) (w 0x6422b0c4e90ac1 0x1414072469b8d36 0x14ce29982588a0b 0x332354c1e101d9)) (q (w 0x3f40bd46ab826a 0x1abe04585a08d5b 0xdc2358c35b0991 0x5b40e446b3866a) (w 0x1ade24a84c08d6b 0x158235cc0950aed 0x12f4088840503f2 0x1aee0af81888ac3)))) (q (q (q (w 0x11b235ec30f05a1 0x16da35fc2bd02de 0x16b2360c5d30176 0x6401846c3826a) (w 0x71c0e2846c8033 0xf4c0ec84a6838b 0x96431c8546838f 0x12742644347868e)) (q (w 0x1b1600f80788c73 0x1aa2363c1330425 0x55c00c46a983ce 0x7c407481f48033) (w 0x7c6225839082af 0x7d6221826d0879 0x12bc23280f702f1 0xfdc25e443d81f6))) (q (q (w 0x1b2e1c283aa8d93 0x1b36006800f0325 0x16ca367c2870841 0xe02368c3fd07fe) (w 0x1b5619786d38552 0x129a36bc34f06fd 0xf2c1ca46d98796 0x12c4232817a8db7)) (q (w 0x1b7e05f818e8dbb 0x63a370c3f50751 0xf7c25746e388fe 0x1b9e1fb86488dcb) (w 0x1ba6229846902f9 0x602375c1450d51 0x120c36f46ed88b2 0x1bbe24181808dbf)))))) (q (q (q (q (q (w 0x632356c6ad02f9 0xfd426446f18156 0x63408c80828de7 0x1bde089818c8deb) (w 0x1be61e484870969 0x2a237dc47f0301 0x4dc2be46fd844e 0xef4128457d8c32)) (q (w 0x26410f46ff8562 0x1c0e19682d08e03 0x1c161f082250731 0x1c1e0f581e301d9) (w 0x1bfa37bc6f7043d 0x8a41254709847a 0x130c20886a08e17 0x14c320470d898e))) (q (q (w 0x1bac10d464182ce 0x1a84261470f843e 0x1c4e0f4821a8e23 0x11662628459098d) (w 0x1bea262c2f30c59 0x67432044c78332 0xbb603282ec8c5b 0xb4a320c4750d11)) (q (w 0x7b421e468988f2 0x1bee04a821a887b 0x392280c50101c9 0x141c07245038a06) (w 0x59628b816481cb 0x962283c52f04b1 0x14d412c45178a62 0x14c629b82588a5f)))) (q (q (q (w 0xe1a12cc53904b1 0x15341c345358a9e 0xe1e2a883868a6f 0x13aa249c5690925) (w 0x159427644eb8aca 0x14e62b2855a89db 0x141a280c5650a01 0x159c2aa45078aca)) (q (w 0x140e2b385028a9b 0x14da28bc5670a2d 0x158c27c45378ace 0x14ae2b1852a89f3) (w 0x14d20b2c56302c9 0x157429e45358ac6 0x3962ae80e48a7b 0x14b2297c55d0a5d))) (q (q (w 0x152429f452d8a92 0x15162a485448a7f 0x1492298c5490a61 0x149c27f45258a4e) (w 0x1456293851489ff 0x142a21ec4730879 0x19c40b9450b834a 0xb4415e80008a4f)) (q (w 0x16ba2a4c471065a 0x89c129454f83aa 0x2a22a8c2b10782 0x156e0be85558d5a) (w 0x12c22aec4830769 0x15961f785638206 0x127435681f302f5 0x12b22b3c45108ca))))) (q (q (q (q (w 0x4dc06945658aca 0x19c622481728ad3 0x1c561c884470949 0x16ca38bc29706e9) (w 0x3fc1f74719836e 0x12c407d86728e37 0x12542614673832a 0xf241fa842e8e3b)) (q (w 0x1c8605580cc8e3f 0x3b2391c16902f5 0xeaa392c14d0286 0x1c9e1c283f7015e) (w 0x962394c239076d 0x12f2395c293052e 0x10ac395872d891e 0xf34216472f86d6))) (q (q (w 0xce425d85310e63 0x1424397836f067e 0x1cb2397c20109d2 0x1cce215872b0672) (w 0xce425d873104b1 0x13a43998373067e 0x2bc36547318402 0xdd433284348e6b)) (q (w 0x140c28e82088ccb 0x1cde0c380d08a3b 0x2ac1c883830e51 0x84a214c3f50852) (w 0x6642cf4729826a 0x157c2034739842e 0x1cf626785b08e77 0xf76298855707b9)))) (q (q (q (w 0x59c0cc80670321 0x6640bd473f890a 0xc44164474182ce 0xc4419c83708e87) (w 0x1d1e05980cc8e8b 0x1c723a4c03d0b45 0x1c723a5c47d06c2 0x12542d8474d88fa)) (q (w 0xfba3a8c4b10e9f 0x12c23a9c4af04e6 0x17c00047558932 0x2a23acc0650eaf) (w 0x1504191475b81ee 0x7f42d0475d8a0e 0xe1405783ac8ebf 0x12ce11984b2875b))) (q (q (w 0x97a3b0c3310c95 0x1be425e435786ae 0x133c10e46f9885a 0x1d96267871c8ec7) (w 0x1d9e30e85ed08fa 0x21435787630b61 0x18741b087668ec7 0xeb61148239075a)) (q (w 0x85a3b3c3c90859 0x6640c847698332 0x1db639f859e8ed7 0x48439c476f8d5e) (w 0x25439f85728e73 0x1dce31b85b08ee3 0x1cba3bac1e90b41 0x4843b18127025a))))))) (q (q (q (q (q (q (w 0x1dde1e683948e5f 0x10a62408429019d 0x1ddc214872d0645 0xda410085010a82) (w 0x1d8c39385ab0e5e 0x16a42d287690b3e 0x48425080850d5e 0xb1c069812d024e)) (q (w 0xbbc17444298e92 0x6fc274472d8572 0xdcc2158733097a 0xcd4033872c8e5f) (w 0x121409681270e5e 0x19c1b0872c8e5f 0xbbc1684763890a 0xc3c3bbc2b90ed3))) (q (q (w 0x13a23bcc47306ea 0x1de4399c7330402 0x1da23bdc12d024e 0xeb41724769861e) (w 0x185a1d6c2b905de 0xdc21d6c3ad0eca 0x11cc1d683350ed2 0x1cd430e43ad8572)) (q (w 0xeb423e84810c2e 0x1dec1d6c7790856 0x17ca30bc1350e72 0x4d42e9872f0ec6) (w 0xae435e83748e5f 0x8e41ab82e48d7b 0x1af421587350bda 0xd5e2f9847d0966)))) (q (q (q (w 0xbbc3b0872f0ef6 0xae409a86170bd6 0x1d2406985a508e6 0x1dc439744b38852) (w 0x1ce63bd8617826e 0x17b21d6c1350759 0xd8439a82e50472 0xbbc23e86bd0856)) (q (w 0x185c1d685eb0be6 0x4d423982b90e72 0xeb435c85e6875b 0x4d409b84290966) (w 0x1af21d6c74901a6 0xd5c09681270e66 0xae439782ef0ec2 0x7a42f585e70d5e))) (q (q (w 0x4d42398749075a 0x194329435781a6 0x10a618c869c875b 0x12ce2ea85e10d3e) (w 0x87230bc3cb071d 0x137c0908653810a 0x1ae61b284250972 0x12cc0cc87710441)) (q (w 0x17d2259c121084a 0x1ae4259803d0e62 0x137c0968127026e 0x4de1b284250972) (w 0x17d4259c4890db1 0x4dc0e5803d0bf6 0x17941e58428826f 0x4d409b85f10bd6))))) (q (q (q (q (w 0x140428c81da826f 0x12ac25281bb0853 0x6ec274872a8d73 0x12ac25283750916) (w 0xf2c18c87148d7b 0x1cc60db84288e5f 0x1cbe2d7872f0b51 0x132424387310db1)) (q (w 0x1c541b6842d07ea 0x4b4093813506c2 0x1cc623e85f50796 0xdcc216827f0e31) (w 0x13a2399c12d024e 0x1b64399872b036e 0x1af418d83130d26 0x17d42fe83cb0e62))) (q (q (w 0x49c0b8803d0bf6 0x4de1ab8137025a 0x39610380e50a41 0xd5c3974521836e) (w 0x8e439083b68d7b 0xe0c1c285f70902 0xf2c21783f5071e 0xd5c35e85fb0bea)) (q (w 0xae43284137826e 0xf2c35c830f05de 0x5c409a8127025a 0x122c1a3438f8b5e) (w 0x16a21a3c6290952 0x4de09b8357071e 0xb9a1abc1630899 0x1234254438f86be)))) (q (q (q (w 0x169409b80d28beb 0x143c1008502826f 0x133c32746bd8276 0x13640f4821c8e43) (w 0x1cbe04285ad0d5e 0x14ea398c4d90e99 0x143a399c29d0a2e 0x1ce609d83db0a9a)) (q (w 0xf6a3a4c0f304ca 0x9943a6c5070aa6 0x1cbc2d7476381e6 0x1da6079874c8e5f) (w 0x14323b8c4d30439 0x1cba3bcc13b0a02 0xe52397c121026e 0x1d26105810b0e92))) (q (q (w 0xe521edc0f307b5 0x8cc12f477b84ca 0xce43a683948efb 0xf2439085b08e9b) (w 0x1d341ca81e908e6 0x9dc3a4812b0532 0x1cca3a4c37506e2 0xa643a6477f8ef6)) (q (w 0x9dc19c877f0256 0x1d36265871c8257 0x15343bfc3db0729 0x1dec29dc29d0a76) (w 0x11f4396478184ee 0x17942f980430f07 0x4ac3c0813300da 0xdd416481370e92)))))) (q (q (q (q (q (w 0x4ae3978371066a 0x1cc62f187310bbd 0x6f60de81650a09 0x9dc19c87630729) (w 0x8640f3870c8e93 0x1b20f3c4d30332 0x188c23e872d0086 0xcd409585fb0e92)) (q (w 0xb24397837506e2 0x145412c412b826e 0x42c07883d50276 0x18a419c833f094a) (w 0x3cc290447d8912 0x3cc3bc848d0952 0x11f438a810b0a2b 0x1c6223ec08b0112))) (q (q (w 0x18a42fdc0f10216 0x122425283d50672 0x113238cc37504ee 0xf5414e472f870a) (w 0x144c246853f094a 0x12aa289c13b0ef2 0x1d8e1eb874981e2 0x76c28d853d0539)) (q (w 0x14fc14e451b868e 0x17d23c0c5090a7b 0x1d8c28945f5839e 0x146a289c37504ee) (w 0x146e1ba827702e2 0x146a1eac3d50e29 0xf543b1851301c6 0x9dc3c040e388fa)))) (q (q (q (w 0x48c2fa837507aa 0x38e23e876301c6 0x1e0c30e84810e59 0x12a40dc872f0b46) (w 0x6e60218335091a 0x140428c81db068d 0x49403681710372 0xb241ea80e30266)) (q (w 0x11f41ba82770e32 0x38e0958763026e 0x18a408581b70ef1 0x1d8c28a86b8824b) (w 0x494044808b0216 0x38c1b8808b0112 0x4dc0b8812b0ec6 0x4961c2839081c7))) (q (q (w 0x4ae13d827f0751 0x11cc0dcc1e90e81 0x17c43a585f283b7 0x4ec0708206868f) (w 0xf56085851f0a22 0x110a23ec26507b5 0xd7412f45118812 0x193c398830504e6)) (q (w 0x178c23981e90c6e 0xe521aec5e10ba6 0x3cc39c451384ce 0x146e3b483948a2b) (w 0x147e180833f0a26 0x22428985150729 0x61c06745158216 0x145235cc06d0beb))))) (q (q (q (q (w 0xe5228ac0e3026e 0x7a438cc1950792 0x5fc23284b08e63 0x1d2e23981e90e73) (w 0x11f42a984ed0091 0x1b42fa806d072a 0x38c09b851f06e6 0x7e42d9447d8a2a)) (q (w 0xcfc28fc51309db 0x4a409180e30602 0x13a42ac476388fa 0x1da60fc855987b6) (w 0xe4409284470ac1 0x15641c847698ed2 0x9e425e81f9088e 0x1d8c1b982630ed2))) (q (q (w 0x48c04580e3026e 0x17ba23ec47d0252 0x18822acc4cb099e 0x15662ac85f309b2) (w 0x187c2f884d30c45 0x1cfc1a345598ab2 0x1ce21a3c55906ba 0x1ae41a3435d88e6)) (q (w 0xd1e09b847d0a2a 0xec223ec4cb0b59 0x14ec1b945158472 0x151419182570602) (w 0xf41ca83db0aae 0x22c07181370a26 0x1221a3c3470266 0xe1405984fd09ce)))) (q (q (q (w 0x126067806d0726 0x9e425e43db8216 0x129a29dc33f06e6 0x1dba39cc3d701e2) (w 0x1af608580890d7a 0x33c036818707b5 0xf6e24487390d7a 0xf6c045853b0a3d)) (q (w 0x122439c810b0626 0x8c6118828087b7 0x1daa140c693094d 0x22c024451f82ce) (w 0x12604581230d72 0x1ce235ec76d0b41 0x8c239cc3d70d26 0x14e405780230806))) (q (q (w 0x14340c4851709d6 0x4ec29581630a1e 0x1ac08583d50ef2 0x2241b683690e72) (w 0xf6c02486bd0d72 0x38c1a3831b0626 0x1d22011c5a9026e 0x1024272404981e6)) (q (w 0x191a035c4c30992 0x34a071c2b905de 0x54422040238046 0x7b41f3864e826f) (w 0xfd409b413b88e6 0x18941768756826f 0x132c31d423185de 0xf621a3c47305db)))))))) (q (q (q (q (q (q (q (w 0x14221eac5310aae 0xeca1edc1230252 0x1692201c40d017e 0x132c09d40238046) (w 0x79c0a7870c8277 0x8620f3c4d308fe 0x1184264440d8332 0x13ae269870c89cb)) (q (w 0xb9a202c55f0809 0x974199450d8452 0x143e24c84ae84bb 0x14e619f83390a61) (w 0x18961ac835f04bd 0x3b214cc29906e9 0xb220a2c14f028a 0x122c252414f8632))) (q (q (w 0x1ae60eb82128c77 0xfca35ec23905cd 0xcc416b43f3881e 0x1044260473987ca) (w 0x52c0a080ec8e93 0x4ae09583728ec7 0x4ac13c82750751 0x4be09782128257)) (q (w 0xba13cc0b5031d 0x10c0c643a98042 0xd4c14f837e8ed3 0x1db600a80008ed7) (w 0x12b23b7c4db0e25 0xcb4167477989ae 0x1e0e1ef84ac8f03 0x14c37b87070435)))) (q (q (q (w 0x78c0a2821e8f0b 0x72c34347878436 0x1e261f084448d0f 0x1e1a3c5c04305bd) (w 0xa6c21a478789b2 0x1e3e02580008f1b 0x1aca058c0b10d95 0xc03c46b3810a)) (q (w 0x2141b846cb80e6 0x1e4e23c817a8f23 0x23cac1cb0c51 0xb3a3cbc05d00c6) (w 0x2c06347998dfa 0x1e76090842e8f37 0xb323cfc2b90599 0x1e623d0c2f9044e))) (q (q (w 0x1e8e0be879985f2 0x1260eb80490425 0xb823d2c2b106fd 0x69432f47a7808a) (w 0x1ea620884588cbf 0x1eae22c811d0105 0xdf23d6c2fb0ca1 0x8d41d842b7856e)) (q (w 0x105623d84150f5f 0x12fe23d8409097d 0x97a0ddc1bb06ad 0xd4422c47b1854a) (w 0x134433e4351881e 0x1ece24082ea8cfb 0x1e23dac0ff014d 0x120432347b78122))))) (q (q (q (q (w 0x1ee611382d28c8f 0x103c3ddc36308b1 0x12540f584ae8f7b 0x19020f5c3ed08de) (w 0x89c1ce47bf8712 0x1c0e23887028f83 0x1a123e1c08b06e1 0x341744685811e)) (q (w 0x8fc17347c585ca 0x114036423f80ca 0x1ee623a87b88f8f 0xbbc3b0c4710ec1) (w 0x69c38947c98572 0x1e4618787908f97 0xdea3c1c46f0f05 0xeb23e6c4db013a))) (q (q (w 0x55422247cf869e 0x1f4e11382ce8fa3 0x1ee2287c3df0a1d 0x136c33547d5857a) (w 0x1b9623786e48cd7 0x1a8a3ebc09d06fd 0x4d421946a383ae 0x1f6e0ea81728fb3)) (q (w 0x156a323c2c10c8d 0xa8422147dd803e 0x1f8611a82508fbf 0x1e7a3e9c2fd0fa5) (w 0xafc174479f844e 0xafc1ac82e88fc7 0x1f9e23383988fcb 0x119c1cf87b50731)))) (q (q (q (w 0x135c333445588aa 0x1e1e0d087868ccf 0x12541ef84cb0959 0x11fc26447b588de) (w 0x1fae23c817c8fd3 0x5f60b3847702f9 0x1d23f6c01f00ed 0x13e405947dd8fba)) (q (w 0x1fc623f81968fdf 0x5f23f9c19b02f5 0xfca3fac19b0146 0xfce268825b054a) (w 0x5e6051816902f1 0x63a0a4c13d0291 0x120407147f78906 0x1a66241869881c7))) (q (q (w 0x1fe610082030b65 0x41607d8105005d 0x1fee14f82a904bd 0x1e7a3fec0530319) (w 0xbf403c479f88ea 0x6c03747ff803e 0x192e195864a9003 0x47608e828d083d)) (q (w 0x8ba146c1d902e5 0xfbc257441f84ea 0xbbc3dc432f865e 0x11ec35b48038572) (w 0x72c25a46b78812 0x10d4109830f0792 0xa6c046880586ea 0xe2428a41398272)))))) (q (q (q (q (q (w 0x87e04e821e8a2b 0x201e244833d0979 0x130a1ecc3d9094d 0x24410b480988f6) (w 0x11dc0f081789017 0x89c16a4179834a 0x1f7a407c475101b 0x8f41da47df881e)) (q (w 0x9b41cc40bd817a 0x198617f86609023 0x1ba362c2ff0d89 0x72c10c4813803e) (w 0xe603d8038902b 0xe0203dc01f00e1 0xcf41b842838506 0x20661318322902f))) (q (q (w 0xe023e1c33d0f85 0x1a5240dc2b105f2 0x1e2c0c6481d84ea 0xfba410c33d103f) (w 0x13c323482381f6 0x191e17987ce809f 0x1ada0f5c4cf03d5 0xbbc3cf46b78996)) (q (w 0x1f3e17e87d48f3f 0x1542027c2f7009d 0x11d43d0455185f2 0x143e237850e8f43) (w 0xe82335c4730cd5 0xbe42a443a18652 0x159e24a8566904b 0x142a413c31d0591)))) (q (q (q (w 0x664387450b899e 0x1d3623f874c9053 0x1b7232cc44f0cb1 0x134c38746dd88e6) (w 0x96e12d825c8e1f 0x1e8a035c47b00d5 0x96212ec4790d5a 0x33a3d1c311062e)) (q (w 0x1334345482b815e 0xade26882b68d17 0x652416c0af0311 0xac41be482f84e2) (w 0x20ce23f871c9063 0x202624a84cf1011 0x7b61f381ed0329 0xf9e15882f906ed))) (q (q (w 0x165c2f0862d0c45 0x151c1a248358b9e 0x43c20345478a2e 0x20e60d48812906f) (w 0x1faa41dc04505bd 0x1e22aac4790aaa 0xd6c12f47eb813a 0x19ea41fc363107b)) (q (w 0x144037467b834e 0x1a4e34986d89083 0x5ac00080910d95 0xbf40d3847902f6) (w 0xa0e141837a8db3 0x210e084810f0865 0x10b421980f307b9 0x1fce0b387f2908b))))) (q (q (q (q (w 0x211e1a7805f0d79 0x212624783410979 0x212e1a083430b65 0x114e229846705a9) (w 0x21361b9826306e1 0x206640c852f0a85 0x180630087bf0c05 0x10fa28ac3bb0a29)) (q (w 0xf6a3dfc0ff01ee 0xeaa427c21303ee 0x2bc428c1890896 0x121403082e890a7) (w 0x9bc41740618582 0xba60ce818084df 0x20be08180fb0439 0xfec25e82770859))) (q (q (w 0x215e1dc83b290ab 0x14ae299852b045d 0x34242cc05b0325 0x2241ba485b815e) (w 0x143628683ae90bb 0x64242fc3d30b65 0x1e323cdc18f0f36 0x6742aa478d8796)) (q (w 0x3d41c8455582ce 0x218602a82e68723 0x129a431c3cb0249 0xc4c36848658912) (w 0xf3c1e685b28da3 0x21a602a807290cf 0x12f20b0c16102e5 0x34a19fc33f07fa)))) (q (q (q (w 0x11c43bb486b8252 0x122c18084a48eef 0xdcc189872a90db 0x744253486f86e2) (w 0x150c19041d1891a 0x98c21a452f8a5e 0x1294131842c8a87 0x7e4284442d87a2)) (q (w 0x1354337487183fe 0x1b2422383aa90e7 0x14640ee487587ee 0xc4c2d941dd8a02) (w 0x21de19b85b28a03 0xeaa14cc31b0531 0x10ca43cc10d0222 0x31a219c27f04ee))) (q (q (w 0x16c2063c0090232 0x192208cc59f0fe2 0x9412247f184fa 0x9612680310512) (w 0xada144c10d0199 0xc4429942b786aa 0xb74426837104ea 0xf5c253427586e6)) (q (w 0x167c26385a08623 0x1d9c2f7487b8b62 0x17cc24a8347096a 0x120c28f476788e6) (w 0x186c2f085f110fb 0x34c08480b290ff 0x76c2cf40b3819e 0x7a426d86dc8213))))))) (q (q (q (q (q (q (w 0xc862a083208dbb 0x220625a84870979 0x154c441c48d07b1 0x154e18a85070b66) (w 0x22162f081990319 0x9f412c84ff0165 0x154c19044ff874e 0x82c43d43218a0e)) (q (w 0x21ee0e788828aa7 0x16ba441c1f907b5 0x1d3c3c141098212 0x221e08882068e9f) (w 0x7721d3c3a70199 0x75c18840f181e2 0x24c17f807283bb 0x222601e85828623))) (q (q (w 0x18fa445c7d90b99 0x169c04e85b10cc6 0x12543c1463f8b06 0x223e2788046911b) (w 0xc82448c4e7008d 0xc8618a85b3039e 0x15362a6887b0a05 0x88243dc1a10319)) (q (w 0x188a449c1e909b6 0x69c04e889310e6 0x183c31e861090e7 0x154c2ce487390e6) (w 0x1fbe3f785048aa7 0x1d9e2f887750ecd 0x22562d7863d0b61 0x1682378c6f110e9)))) (q (q (q (w 0x30c1da4897912a 0x165c0ce85e08187 0x34c44883da9133 0xf42d081f903fa) (w 0x24c15b489185be 0x16c42d3856d0b5a 0x4cc09a82b78b06 0x168444dc30f01a6)) (q (w 0x167a448c03d1122 0x192244ec1db030e 0x16bc18e831509fe 0x22740c382dd019e) (w 0x13fe44882df019e 0x17640d3809d0edd 0x224a3b7c1db0b12 0xb22448c1a7013a))) (q (q (w 0xc9c12f44ff89fe 0x10427f859c913b 0x13ec11580b289ff 0x11c27784f30a2e) (w 0xb7c1648743062e 0x8ae16f803d0bea 0x43c21844ff89fe 0x97a068c12701a2)) (q (w 0x684039410f855e 0xc7418a85328863 0xf7c1e0839c862b 0x154e2a985a08a67) (w 0x12920dfc1bf0899 0x18fc2d044498892 0xb24187803d1136 0x22342f744ff89fe))))) (q (q (q (q (w 0x173231fc5f10bd6 0x17442e485cf0f6a 0x19b431f85f28b93 0x5da31fc5590b92) (w 0x8ac27f4743834e 0x1e0c41985de8457 0x134433044ff892a 0x176c3a686128cc3)) (q (w 0x176c23e84fe8bb7 0x3f422d870c88fb 0x11bc1e085330732 0x132c24a86e507be) (w 0x11be17f87a481fb 0x13642f444ff8126 0x6843c245db89ae 0x99c2a1470d89b6))) (q (q (w 0x10ce21983010a5e 0x11fc3b245438592 0x1e1626d86108e9b 0x1e9626784cd0bd1) (w 0x1e163d287850be5 0x16aa0b7c16f0001 0x125426187a588f6 0xe242048856911b)) (q (w 0x11fc261485788f6 0x9ec02382e09137 0x228605783ae913f 0x1bb227dc4fb0165) (w 0x4d421946ed80a6 0x171c26b85cc8867 0x201609a88049147 0x1702452c13501a5)))) (q (q (q (w 0x11ba453c5d11066 0x24c19a85cd1146 0x150a237c5c70b0e 0x11be2378543826a) (w 0xc4227fc4ff0b59 0x4cc2b5431180a6 0x21404b81cb0426 0x16442ca88310cce)) (q (w 0x13fe164830f09fe 0x18340ce86ed0f05 0xcd427f858f0c16 0x13fe2cf82c9061e) (w 0x13fc2d384d70b59 0x10c2237c54308de 0x170c33b805305fe 0x13fe2e385870b82))) (q (q (w 0x14c049864d00e5 0x174c2c585e9033a 0x11be23784ff0ede 0x178430788990621) (w 0x11bc2a1c5cf0b2e 0x11be020822b007a 0x17343ec83670591 0x132426585c307ea)) (q (w 0x125423f88330eca 0xcf419a85d10b82 0x1254402847c8ad7 0xc3c1b383690b62) (w 0x11cc19e83350592 0x18b42f9447d8ad6 0x86a0edc1db0b16 0x69c0f48091099e)))))) (q (q (q (q (q (w 0x76c2c485d30bc6 0x76e19e856b08fa 0x17442e184cf114d 0xcf40ed883488fb) (w 0x104115803d08de 0x11be1dc839883b7 0x12b42f583df0bdd 0x17ba2b5c4730cda)) (q (w 0x176c2ca860d1122 0x454354456b8ad6 0x21cc0d386810436 0x187c3ec85f109aa) (w 0x9fc17086610086 0x188c2a3827b04ee 0x1f2a08ac60f0126 0x166430885f3013a))) (q (q (w 0x215c30f45918f0a 0x176e09a84348b2b 0x17ae45083f508b1 0x10cc0698133056d) (w 0xf411582c9061e 0x174215bc1db03fa 0xcd444644338b22 0x11ba2c8c4330f0a)) (q (w 0x1644115446f8712 0x10425082b7007a 0x149406882068b23 0x99c131854b02c6) (w 0xb6c2a383450312 0x164405785eb04f6 0xb2418783010c7e 0xcd43c28433092a)))) (q (q (q (w 0x10425081db056e 0x1f32068c03d0456 0x161c2e1820785fe 0x17d417042638b8e) (w 0xd1625081db04cf 0x142429b849106ad 0x42c09685290a5a 0x11321abc0d3045e)) (q (w 0x14dc2438185830a 0x33c09085290ad6 0xd0c1ab80d3045e 0xd14164830f01a2) (w 0x8ac25081db056e 0xb241878263007a 0xadc01e8041066a 0x76c415822b0942))) (q (q (w 0x58c0df40d18942 0x174440485ca837f 0x1d3c310422f8b86 0x21142d4863d0ab2) (w 0x20dc11784a10ece 0x14c42af80cf015e 0xb241878367062e 0x12840ed83350082)) (q (w 0x34419b833d0676 0x124c0c242638456 0xe1c42780cf0376 0xb241b483170a62) (w 0xcf413183370676 0x8ac25081db01a2 0x34625081db1056 0x6ee068814f0b5d))))) (q (q (q (q (w 0x98e0cc81a70b11 0x13f428b84e7113d 0xc0418e80b309ee 0x8ac01e81db0592) (w 0x86c20b86a8868b 0x1ca1abc4d508b2 0xd5a1c3c6cb0f1e 0x183c3178623034e)) (q (w 0x160c2e785f10c36 0xc0419a8547063a 0x33c29a818486af 0xd5c2d78489062a) (w 0x344020822b007a 0x6161a282c90376 0x8ac0c2827b04cd 0x20ac0ed4185868a))) (q (q (w 0x163a0ddc185029e 0x20a2133c0910132 0x1bd21a2c5ad09ba 0x167c3a086a900a6) (w 0x99c2c185a908ee 0xf427f85a104c6 0x6ec11583350082 0x6ec41581848377)) (q (w 0x11c2a684ee830b 0x4d4190827b05c2 0xc7406981230252 0x61401e822b0592) (w 0x61c17041bb829e 0x4d4190826384f6 0x34c06781230252 0x61411582c9063a)))) (q (q (q (w 0x1422091c1bb029e 0x21142ca414f83f6 0x2ac05788370c36 0x14c42af86230c2a) (w 0xb241b38317019e 0xadc19d833d066e 0x3440c2812303b6 0x128c1ca40d18456)) (q (w 0xe4c1c280b28247 0x13ec27940b389f2 0x9fc1708635008e 0xf4059831504f6) (w 0x2ce11582c901a2 0x209c11587f90a8d 0xf5c06782630166 0x8ac1808319072a))) (q (q (w 0x2ce06880b30592 0x173a0c2c0530861 0x6fc44341bb845e 0x11f20dfc3850e6a) (w 0xcd419e8835112e 0x24c03941db861e 0xe8c063422f80a6 0x14c43f88850106)) (q (w 0x99c3b785970bc2 0x173c38685c0818f 0x99c06385c70b0e 0x59c0ce855a818f) (w 0x17c42e9847304c7 0x76c06385c30b16 0x8ac19a8041007a 0x2cc068838d0196))))))))) (q (q (q (q (q (q (q (q (w 0x49c33240c78592 0x1dd424a84070802 0x17c42f9876708e6 0x157c0df81bb112a) (w 0xc5c3d185310a4a 0xcec19e836706d2 0xc3c05983350082 0x31c11582c90602)) (q (w 0x81c2e740c781a2 0x6ee33c80d0824f 0x169a0dfc0b30b5d 0xa7c12f41db818e) (w 0xdf40ca849704da 0x7a40ed84db0cd6 0xb241878335037e 0xf4063822b04ce))) (q (q (w 0x171c0938586837f 0xcd401e8041037e 0x31c164830f0166 0x34a063c5a10456) (w 0x33c41b87d90efe 0xc5c29885570abe 0xcdc0dd82c906ce 0x344115833b067a)) (q (w 0x1f72093c0c70166 0x59c0ce866300a6 0x150c1c684730b3e 0x104059812701a2) (w 0x1042ce8889007a 0x344289852e837f 0x8ac18081270166 0x76c12a811483b7)))) (q (q (q (w 0x165c164830f0602 0xf4020822b0b9e 0x164a059c1270166 0x116423d83f50e6a) (w 0x4562cc84cd0e3a 0x9b42b2843908b1 0x1334256809306fa 0x4542d8849508e6)) (q (w 0xc3c01e81270b4e 0xe340df80b30592 0x76e115833501a2 0xa441fa84091115) (w 0x24c23d837d0d16 0x76c2e885cb099a 0xc3c0dd85a7022a 0x10401e80b30592))) (q (q (w 0x31c068822b066a 0x6fc0fe81bf024e 0x17400040b3818e 0x346059859a818f) (w 0x45626e81550e01 0xf0c05083e30739 0xfe01f85828143 0x5ec28581690291)) (q (w 0x522093c47303d2 0x244337821b03c6 0xcba0ddc1ab099e 0x52433981790932) (w 0x224c32f813d087a 0x1c4209ec47303d2 0x1ea434741bf8e92 0x6fc22f817b03b7))))) (q (q (q (q (w 0x4ee23984950276 0x11940b486310991 0x6fe0ea84aa82d3 0x1b12103c19d1111) (w 0xbfc03d422b8126 0x7340e9850880f7 0x74e33884a8839b 0x169a09dc4cb0275)) (q (w 0x20a115c1a90456 0x1c4423d8459023a 0xdec36a889c823b 0x1eac08e42678ed6) (w 0x9b604985a6823b 0x168213fc08f0ad9 0x4ec2d642b78c7a 0x166c0d4827f0272))) (q (q (w 0x4ee15b8473092a 0x4ec2cd862b1071 0xcd405988890b5e 0x4ee1648319061e) (w 0x76e26581db068d 0x4ec059822b0b35 0x20e42dd413b9112 0x7c17f80748457)) (q (w 0x10409d859c856f 0xc060dd85a08277 0x160a09dc13b0b61 0x21440943179076) (w 0x6ac16f804306e2 0xc640dd85ae863b 0x4ec44480d1063a 0x1d8c2088440863b)))) (q (q (q (w 0x12bc13581e50d1e 0x11cc24a83e5095a 0xc7618e85a08643 0x132c190883f03b5) (w 0x4e413f88388643 0x167423983210b5a 0x2cc2d784950b36 0xc6418782df0086)) (q (w 0x4ec444831d0592 0x10c15b431d8082 0x6a42cd42b781a2 0xb7c05985a7056e) (w 0xc74444859d056f 0xc742d343218276 0xfe01f8320865f 0x2cc136807b0b35))) (q (q (w 0xfc09d82df0086 0xfe2d8831d065e 0x4f203dc0990bb1 0x1e5c0c6413b89b6) (w 0x11cc3f9868f016a 0xc7633a868e827b 0x59c32c80530321 0x16a41e583448643)) (q (w 0xc840e584a70b4e 0x122419e80910fea 0x8ae315822a8643 0x202c06b862b0cf5) (w 0xf4c3fc40d782ee 0x129c2d381150b5a 0x122441380d70396 0xc842cf83430682)))))) (q (q (q (q (q (w 0x16ba06bc03f067a 0x244059822b0276 0x34406b803f067a 0x35e059888909ea) (w 0x168208ac0131081 0x222206bc59d01ae 0x10c409413b8122 0x13d406b813b05be)) (q (w 0x168406888890166 0x35e0fe803e8167 0x81c01e813d0b2d 0x176209dc59f01a2) (w 0x14c41c413d8d8a 0xfc19e826d027a 0x35c06888890352 0xc54164413d8166))) (q (q (w 0x11e16f804709e2 0x9d20bbc13d056d 0x5dc4098085111e 0x1a409e82df0086) (w 0x11a068c0d10352 0xb74324827d007a 0x34409d403f807e 0x2cc06b813d007e)) (q (w 0x97a01fc0410b3a 0x3d4214404786a6 0x104c22040b38222 0x35e1e8885e81a3) (w 0xe7209dc41b0991 0xe7a09ec3e1044a 0xa720bbc44f08b6 0x1b340004207811a)))) (q (q (q (w 0x36408980c88457 0x72c10b40c981ba 0x376086852081b3 0xabc1c042758312) (w 0x136026819284fb 0x920a7c1f7029d 0x4840694025803a 0xb7c02186f08327)) (q (w 0x1c1c20b84c0853b 0x1c72157c4950b56 0xade24a84c10516 0x19ca164c08900d9) (w 0x50c0a684990ea6 0x99a0a6c21d0e4a 0x1ec3b5426780f6 0x1ec25b826680f7))) (q (q (w 0x99e048821a80f7 0x1bda037c01500dd 0x51218ac09100a6 0x102c3d743218a1e) (w 0xd061a98376865f 0x1da1a2c29506e5 0x1a142bd407780a6 0xd5e41f8832868f)) (q (w 0xd9e24180bf032d 0x72401b830b0589 0x145201bc16d0d32 0xf0409e41c98902) (w 0x49e0d28126827b 0xcba162c4830805 0x134c33f430b877a 0xabe26782ae865f))))) (q (q (q (q (w 0x1ea0b4c45f02d1 0x67c197407b86ca 0x1ee26d807a865f 0xc9e1a5832706ed) (w 0x8821bec2370499 0x1162110c4af1046 0x22c2c14393881e 0x4ee1b1813a87a3)) (q (w 0x97a193c32704bd 0x132c2d8430b8616 0x116c23481908803 0x100e11e80008323) (w 0x10c1da8469032d 0x120c34a82df0452 0x1a9c2224407867a 0x3b2205c2130242))) (q (q (w 0x104e239868f0eaa 0x107e296841f05b9 0x10a611382f90f01 0x10c6194833104bd) (w 0x50e10e81430ce5 0x11c424a856305ad 0xf2421388808867 0x10f601f85a2884f)) (q (w 0x11f61c483bb0c81 0x1246109813110e1 0xf943b084630ef1 0x124e159825287cb) (w 0x101a24bc33d1075 0xec2ce44078176 0x128e44182128933 0x160a256c1c103dd)))) (q (q (q (w 0xbec2a444998932 0x24c17d8071002a 0x12be24c862b0932 0x169a08ac1ab0229) (w 0x72c29344af895e 0xa0c1d0810e896f 0x135c17d832d0702 0x7c40b9410f8126)) (q (w 0xa0e048878683e3 0xada133c1a104cd 0x1f9c3dc438188fe 0x11c41ef82270782) (w 0x117c054817e8743 0xca415d82cc8153 0xca431b44c188e2 0x1044207870704be))) (q (q (w 0x20fc22c44cd88e2 0x133639c84cd09cf 0x7ba277c32904bd 0xc3421984b100fa) (w 0x130c12f845d0652 0x1ce441f84710f7a 0x13c60b884cd092a 0x11ec30c83c90249)) (q (w 0x474048858289e7 0x2bc4288043008a 0x7ac07681790b7a 0x106c30c84f30c26) (w 0x177c22c847b07ea 0x97c1ab8363056e 0x18f439083290662 0x11c426685cd03d2))))))) (q (q (q (q (q (q (w 0x7ae02282c882f3 0x97a1abc1790b61 0x118c16644cd8f7a 0x1c1c0a280d089e7) (w 0x11ac12e40d183c6 0xc320f1c32d0e06 0xfd43dd44ad895a 0x30412083b689eb)) (q (w 0xaa41bb40c18832 0xa941a0424185f2 0xaa60f68412854b 0x13321a0c6b70b55) (w 0x76e41f81db0652 0x34a1bbc7390b96 0x3c610181b701e2 0xd5e2f9842506ad))) (q (q (w 0x69c39887910e25 0x39c0a383a8876f 0x1c415e876c8827 0xc3c38c441985a2) (w 0x13c42d844cd86e2 0x72c1e481f089e3 0x125423884b105ae 0x12de25b84cc83e3)) (q (w 0x13c41ab81790b85 0x1ce40ed44cd884a 0x76e266817106ae 0x3c60af80f102e5) (w 0xbf420c43578942 0x1264141859e8833 0xa0e1ab85a102e2 0x16721abc62b0831)))) (q (q (q (w 0x168419e8317076e 0x167a1dbc59b0506 0x11c42ce81b98372 0x16841db859b0506) (w 0xa0e2d385a903b6 0x166a1dbc2bb04bd 0xd062d883411056 0x167a0f8c1f10b61)) (q (w 0xd8c266c5b11066 0xd040f884310b62 0x1adc092837683e3 0x13c61ab85828683) (w 0x16c416b83c90681 0x16c43de84308683 0x7c60f8834109ef 0x12dc06982110a4d))) (q (q (w 0x6f2108c33d0b36 0xe14226834190d6 0xaa40b383670b56 0x7fc021859d0b3e) (w 0x207440c848f05be 0xdcc1b8884d061e 0x166c19e803f0942 0x160a154c1fd0422)) (q (w 0x12de2ce859f0aaa 0x13e62cf82630b05 0x844154808b0b3a 0xa0c23881f103fa) (w 0x20320f8c5a70b52 0x846238878308c6 0x1102068c0d10861 0x121c25e83f50642))))) (q (q (q (q (w 0xcf41ef80d10dca 0xbc08083a881a3 0x2060e080808203 0x121c07681370979) (w 0x168209bc6e50a1e 0xc3c1b7829101a2 0x7c40ed833d0422 0x70627b821081a3)) (q (w 0x167c0f780530101 0x72c080869102a2 0xa4209813702e2 0x23421885830ada) (w 0xdbc1b88291010a 0xf7c0e0833d0f86 0x844198830f0416 0xa9c0a381008103))) (q (q (w 0x10c42b6868f0056 0x205c042808d0b3a 0x3b2080c331061e 0xa9c01480a50826) (w 0x1674218856d02fe 0x119440b8085011a 0x70408086e50a1e 0x84418783310102)) (q (w 0x169c0f8847101a2 0x3460d083148103 0x16740e585270b51 0x106c22c41018eea) (w 0x139a09bc3630e0e 0x26c0a141478836 0x50e23887728137 0x11c4327882f07dd)))) (q (q (q (w 0x5461b885b1010a 0x8620e0c0910439 0x3ec0edc1c10362 0xcd4327874d07de) (w 0x160404a814c83df 0x7be0f786210536 0xfbc0d880fb0381 0x1254327874d0442)) (q (w 0x7bc1ba85b1010a 0xc3c2388151066a 0x15b207dc1430662 0x69c2c18089029a) (w 0x11c41b880850e26 0x117c0bf414d861e 0x193c1f780ff0eca 0x53419a833108e2))) (q (q (w 0x3ee2d8814301f6 0xbc04787c70b15 0xa4414d85750052 0x3ec2d0402f86ea) (w 0x15ec04d8498811f 0xe5419e86130d4a 0x26e23881950792 0x3ee1f7826f05a9)) (q (w 0x65404d8085105e 0x26e23884b108c6 0x1d2c16a80ff0df9 0x118c04d814388e2) (w 0x23c23881950962 0x87204dc0810202 0xcf41b880850326 0x160c044856c829b)))))) (q (q (q (q (q (w 0x26c187814c82a3 0x204080808f0b36 0x1b0c2cd408f8b42 0x20404781cb0426) (w 0x22c23884f08137 0x26e047809b010a 0x11ec1fa87350b55 0xd8c26682b708b2)) (q (w 0x10c42cd85a90b62 0x2124298409b8136 0x16b410984910856 0xcf41b9884d103a) (w 0x53623884f88203 0x5342d485270b39 0x26c080808b03fa 0x26e040808f0396))) (q (q (w 0x11c41b8830f0ea1 0x16cc088842e829b 0x1c7c22c41b187ba 0x53419a85b10c9e) (w 0x166c23885ad026a 0xa41488104829b 0x15b421885db07de 0x193c25883c904e6)) (q (w 0x2342d685b1092a 0x166c238814d010a 0x107c27e8746820b 0x7f410685ad0d92) (w 0xdcc18784b1090e 0x11c408081ff06e2 0x406082833d0b36 0x14c0a6c1fd0b3d)))) (q (q (q (w 0x160c17e801b00e2 0x214045808d0ada 0x23c04d81050202 0x2042d6408f8102) (w 0x16843d282ae8137 0x4163ba859c8203 0x20f2080c82b0201 0x12542cf889b0702)) (q (w 0x16c416b83eb0202 0x168409b84308203 0x166c04781010b62 0xfd43ce821c8203) (w 0xcd42b78459012a 0x4de1ba83710536 0x70609084f5085d 0xc3c21881370ca6))) (q (q (w 0x16fc32786370792 0x4de23885bd0b6e 0xfd4217812103b5 0xcd40b881db88b2) (w 0x226c2d685a106e2 0x7be24a8371066a 0x57c30c80431059 0x177c23d8363023a)) (q (w 0x21412f8381056e 0x10c40e0821c83e3 0x1254258864f0792 0x16840e0c08508e2) (w 0x20409b81ef03e2 0x193c1f583ed0792 0x12c4194830f011e 0x7be0808471092a))))) (q (q (q (q (w 0x7bc04081790bdd 0x2bc022885082f3 0x87404a857d0ae6 0x115c21785830242) (w 0x116422f847b07ea 0xa6c44d81db0e3a 0xf241b88375066a 0x1254258830f0c9e)) (q (w 0x40409b817908e2 0x8401741378102 0xe042e9814702b6 0xfac1f6813704be) (w 0x12c4194830f0c9e 0x4040bc8471092a 0x5e2010c081011e 0xbe01081010382))) (q (q (w 0x160c41f862b0239 0x84042802f0d5e 0x11c432783ed07d6 0x16c4080808f0102) (w 0x167c06884988043 0x1c1c0e5869103d2 0x2fe05f8820805f 0xbe2d0802f0209)) (q (w 0x118c11382fd0599 0x1262068c4710962 0x12c423180d10286 0x11c41b8830f032a) (w 0xbc010833d011e 0x11c427984b081a3 0x92c11486948203 0x15bc09bc01b023b)))) (q (q (q (w 0xc3c1b782910536 0xcf411382fd0202 0xa6c09b8572828f 0x404187836f0522) (w 0xcf401f8655044e 0x12840a380f104ce 0x17141138100828f 0x5e601f821b034e)) (q (w 0x17142b88227026d 0xa44042803f0f96 0xcf4187836f0536 0x4de042814702f2) (w 0x50a060c0c104bd 0x11c40ca84b108c6 0x2042d681370932 0x3440478021005e))) (q (q (w 0x51e05788748287 0x11f405281930751 0x51c2d5825f0052 0x6642cf8085067a) (w 0x5441b786fb0522 0x50c18783290662 0x16b409b859b0932 0x8419e808f0102)) (q (w 0x162a010c0d1005e 0x842d0402f8d5e 0x21c440e853c8043 0x4a40998373109a) (w 0x166a040c33d0426 0x8404d808f914a 0x26e3c580708043 0x1c1a010c0210b4d)))))))) (q (q (q (q (q (q (q (w 0x4c40a740bf817e 0x144c3ae40d18426 0x8426c85a08263 0x1e2c20c413786ca) (w 0xc3c21383948287 0x51e238837106e6 0x1e20a8c4710285 0xa6c2b682fd0036)) (q (w 0x2140a8830f06de 0xa742d580bf028e 0x1284078859f0342 0x167205fc4cf0b62) (w 0x16b405f81050db2 0x166c1b280210b42 0x1cf42d040bf826e 0x2fc082c33d01e3))) (q (q (w 0x2fe1b280210b52 0x51e393852b0d29 0xc3c37c417987f6 0x5e40a3829306de) (w 0xd9439e8020828f 0xdbc044873282f3 0xdca0c9c75d06e2 0x4dc2d641c1903a)) (q (w 0x1dd40a381b883b7 0x11c40bc81db0932 0x167a0a3c59b017e 0x11424c85ab10fa) (w 0x123c16f86c90086 0x2fc0bc81db0b06 0xa5c098836e817f 0x76c05f814704aa)))) (q (q (q (w 0x16a42d0803f0942 0x2fe1b28021020a 0x51e2ce82630b3d 0xdc41b7808d0e65) (w 0x2fc01f84a10eba 0x21ac2b041b9884a 0x7be16e820f074e 0x73410683a7083d)) (q (w 0x2061b981ff0102 0x21240fe81ef096e 0x6e416e8401091e 0x166c05f83650042) (w 0xdba0dcc42500d2 0x6e60dc85130ef6 0xc8c2a283db01a5 0x166c01f84a106de))) (q (q (w 0x16c40fc825704aa 0x6e41b280210996 0x6e42d8881d017e 0x6e61b280210996) (w 0xc3c1b9808502a1 0x107c39d41f186de 0xf242178111024a 0xdb439481cb096a)) (q (w 0x1a12106c135061e 0xa6c2b682fd0f16 0x6e60dc81f10b5a 0x10020f8c2970b59) (w 0x7340b04211867a 0x176c355884310ce 0x51c298814e82c3 0x16b42ed83cf02c2))))) (q (q (q (q (w 0xcdc19d84710a62 0xd9401081b90422 0x176a0a3c59b017e 0x51c2d68161879a) (w 0x2fc2cd81b90422 0x7320a3c3650042 0x10ba086c6ab021a 0xf3c2ce80a90de6)) (q (w 0x6dc08681df01de 0x16b409a87290396 0x128428385310a32 0xcdc19d833508e2) (w 0x166c10884e3092a 0xd9401080bf0416 0x7c40dc814706d6 0x840dc8211028e))) (q (q (w 0x64c2c140a986ca 0x1094054803f0942 0x16640f784bc81df 0xdcc1b7808b0606) (w 0x51e0548582821b 0x11341c2841f0809 0x21240ff80810682 0xc0c0a380450b62)) (q (w 0x43416e82df06e2 0xd9401084cb01de 0x166c05f80a9084a 0x123c0f788488103) (w 0x3bc040808b0b32 0x1094054859b017e 0x2061b280210996 0x132c1b9881d0b61)))) (q (q (q (w 0xf4404083650042 0x2132040c0a9017e 0x2a405f808107a2 0x3be28d80d28103) (w 0x204086c33d0b61 0x2061b280210996 0x8341b941478b5a 0x11c40a383d106e2)) (q (w 0x125425c859b0152 0x2fc105808109c6 0xdca0a3c3650042 0x64e2d6829307a2) (w 0x51a0b0c29702c1 0x20405480bf0326 0xcec45280ee8153 0x2a419b859b017e))) (q (q (w 0x5842d640a98942 0x2fc2cd80810152 0x10ac06940818b52 0x70440c88490b5a) (w 0x12841b8837301e2 0x842cd8137007e 0xd94010810506ca 0x2a4082884c8153)) (q (w 0x472054c3650042 0x15b4218801b0546 0x2fe17e82270fa6 0xa6c1b7830f0fa5) (w 0x133c2d881db017e 0xcf404083650042 0xd9401084cf0b62 0x125c08440bf8b42)))))) (q (q (q (q (q (w 0x5e425085830932 0x2a405f802f017e 0x2a616d806c805f 0x89c1e084530731) (w 0xdc4187847107be 0xbc04780810b5a 0x2fe10885ac811f 0x33421780af106d)) (q (w 0x3d4292855f0412 0x6c4395853101be 0x12543328297036e 0x4d439484e30396) (w 0xcdc2cd80bf084a 0x1284047833d0676 0xe341b2802108e2 0x23e017820b0102))) (q (q (w 0x16b404082fd0741 0x37e3e98080817f 0x3e40ad845d0275 0xbf4018802d0f72) (w 0x15b401482a30036 0x138c24a80df0862 0xd9401080bf084a 0x234042820b0102)) (q (w 0x22c2c1802f011e 0x1ffa010c02f011e 0xb601081ab0122 0xbe25881cb02e5) (w 0xf1c128822905b9 0xa4401082fd003e 0x11c4017403186e6 0x62017c49502be)))) (q (q (q (w 0x10c42b682a10052 0x660428021005e 0xa62ce81a90ffd 0x21420084f70285) (w 0xb43af84710062 0xbe0298074805b 0x20632285d3003e 0x68c02982fd0fd9)) (q (w 0xc4042808f8b3e 0x542016c021005a 0xb42d6829b04fe 0xb61b8830f06e6) (w 0x8417e801f0135 0x1f42016c02d010a 0xf14129403189b2 0x26e11382fd003e))) (q (q (w 0xab426082a304bd 0x15b411382fd0136 0x97c22e84ac817f 0xbb421987bd0e3a) (w 0x11c424a84cb0e72 0x102a06fc1710416 0x132c372830f0396 0xf0c1ef84950f6a)) (q (w 0x3c6180802081df 0x16a207cc2a30fc1 0xcec01f84a10262 0x4161ba802d066e) (w 0x3bc2d68139017d 0x12540108471020a 0xe4c21840ef81e2 0xb419a84cb01be))))) (q (q (q (q (w 0x73406840df81e2 0x16b414b81fb0a62 0xcdc19d80ef01be 0x6206fc0f1005a) (w 0x3c406f84cb011a 0x7dc43384348033 0x16b42d4820f03f6 0xdac0468019017e)) (q (w 0xcdc19d802101be 0x172200cc0f1005a 0x94432882290c6a 0x1c741fa843908ba) (w 0x109425082d708b2 0x97a05fc2fd0996 0x2fc19484cb0726 0x1ce41bb801f078e))) (q (q (w 0x2fe24a84cb097e 0x17340d4862b00e9 0x3be0d4859c81bf 0x37c09c827f0051) (w 0x11c405f82fd003e 0xb419e83350042 0x16c400c80f1092a 0x20200cc02d067a)) (q (w 0xa606585b50376 0xc3403e843301d9 0xe4c12f83290576 0x125426587390f52) (w 0x4e413f808e80fb 0x1254238807d0b5a 0xb419a80190052 0xcf42d8803f0042)))) (q (q (q (w 0x1f1c2c14019805a 0x6418b40298032 0x2060b88498805b 0x49c2ce408f8032) (w 0x23e010808f0b42 0x6404783d10051 0xa4086802c8053 0xf14113824c8053)) (q (w 0x66c13c868e805b 0x1262047c47f02ce 0x20fc03e40198032 0x167a03ec4cb0e72) (w 0x23c0bd40bf8052 0xc72047c19b02ce 0x11c406fc7f30336 0x8416f8043017e))) (q (q (w 0x23c05f40f18032 0x23e010801908e2 0x23c2f1879701bd 0x8423880f1067a) (w 0x93a00cc0190052 0x7c3e782270806 0x3540cb402185fa 0xa6234845b0322)) (q (w 0x11f401080a30931 0x23e00c85a68043 0xbe4196847107c9 0x2fc1528326817f) (w 0xcb426b82f90562 0x1c12440bf811e 0x26440d40d584a6 0x3c60fe85b081bf))))))) (q (q (q (q (q (q (w 0x23a082c6790b51 0x16ac082c1050852 0x6600c84ae8213 0x119c22e83bf0179) (w 0x12d438d817e817b 0x2094060868e823b 0x88c08780c1823a 0x118c23584670576)) (q (w 0xbec3d6878108ba 0x64196810908e2 0x118c07d410f811e 0x1d2c335819501fe) (w 0xcb423884db03d2 0x11ac0d9825c81f7 0xbe4196870301f6 0x30207dc08f0306))) (q (q (w 0x11ac23382bb0446 0x1c0c3c0845d08c6 0x30617c832d08e2 0x404137819900f5) (w 0xcb426d81e90dba 0x2fc07d85a105f2 0x1ee047810f0032 0x6cc1ae82c50d1d)) (q (w 0x1c0c0f1879908ce 0xcb40f683bd05f2 0x43c00c810909ae 0x30403d820b011e) (w 0x6604780190212 0xbe438180bd1049 0x6604781090032 0xfb4047832d0f31)))) (q (q (q (w 0x89c1dd83990042 0x42400c838908fa 0x2342b6401988e2 0x1ee04686c68043) (w 0x23e1a5832506f1 0xecc1d8800f0189 0x86c3758700817b 0xfc00c85a2817f)) (q (w 0x31632380008183 0x65a07dc03f0b49 0x8cc17240ff801e 0x962080c34d05e6) (w 0xfc2ea41098626 0xfc2f3410f8bae 0x123424580d6823b 0x49407980cc824f))) (q (q (w 0x4c619586d2824b 0x18ea09bc76905c1 0x26436b41398626 0x50e192837a8277) (w 0x51e0e381d90ce1 0x1f120a8c34d0f89 0x2044346415b8692 0x131c00586e282c3)) (q (w 0x21e2005c1670332 0xc6c1ba4179870a 0x1ee411384548323 0x6560af87da8327) (w 0x84a0d4c32b04f9 0x1a22079c0f501e6 0x4412641b1857a 0x1df41754011847a))))) (q (q (q (q (w 0xae43e4872d06b2 0x1d6435e41b380ce 0x6ee15587888373 0x11ba0e0c22304bd) (w 0x48421f41c787c2 0x77e23f84ea83b7 0x9ac12f829f0665 0x7b61f1846e83c7)) (q (w 0xed20f7c0550d09 0x8e41c483bb0236 0x46e20e84210902 0x6dc25280b30c91) (w 0x1eca059c4890c52 0x22c05941f18486 0x5c11b802c8413 0x3840db83d8805b))) (q (q (w 0x8241b840e18912 0x16cc0eb82048413 0x148c3248111036e 0x132c39c41b78a62) (w 0x84631887e8841b 0x6ae0d580911025 0x30a10ec0550c65 0x5fa061c483047a)) (q (w 0x296052839b0206 0x59c0bd818b0d2d 0x9c418583f08207 0x7940ba839f0736) (w 0xe2424180370dde 0xaf423180e908ee 0xd616180350582 0xa1c367870504bd)))) (q (q (q (w 0x1a8424f855d0766 0xe240b3803508da 0x3a407584770906 0x11b40e281c30206) (w 0x59c1c48483006a 0x11dc052403588ee 0x3b402e8366806f 0x59c1c48035006e)) (q (w 0x41c480c2806b 0xfc2fe4035806a 0x13411540378c12 0x168a026c167033a) (w 0xeec01a405d81f6 0x5cc2a785a0806b 0x30e15d82d2814b 0x65c0c681670369))) (q (q (w 0x11d411381ec81d3 0x40e049808e81d7 0x5d611182ab04a5 0x121c22386e10991) (w 0x446088864882ff 0x4520c5c4790cd1 0xcac12041158122 0x71617c864a8387)) (q (w 0x6ea0adc2bf02b5 0x137405f41bb8782 0x71e11281c6817f 0x7962cc87df04bd) (w 0x1a720f6c1d90d21 0x141c2a080d7063e 0x8860cc818e81af 0x33208ec11d0bc9)))))) (q (q (q (q (q (w 0x642fb410b8216 0x12142ee4223807e 0x88e11186028457 0x16ba11ec27b0fe1) (w 0x50a082c5a3020a 0xc943d041438696 0x2242bf42418576 0x7be17b81ee8113)) (q (w 0x90e24d835b0985 0x1ae2127c4d30a21 0x1cac0c841298252 0x21bc19d833704b2) (w 0x946158867c8323 0x137415882f30275 0xf5c1c888648277 0x44619e811084ab))) (q (q (w 0x219212bc4d107cd 0x137406f40f381e6 0xdbc13284a481bf 0xaf4407425d8636) (w 0x12a40a4881484c7 0x99e44d8487093a 0x9ae149833b06dd 0x7a423987230289)) (q (w 0x2b6056810a84df 0x42e2ce81a70e1d 0x10241c483b90179 0x1aa42ce40bd88f6) (w 0x9e60f4859c84e3 0x16ba13ec3250f61 0x54412f42838032 0x159c2ce415182b6)))) (q (q (q (w 0x7b412e87f882b7 0xcac32e42878912 0x131214bc2ff0527 0x8dc124405f80be) (w 0x6ac08a878e8537 0x6ae0488868822b 0x6ca14ec1a705ee 0x6642ce41b385de)) (q (w 0x3c002824a853f 0xa8e09d805c801f 0xa8e151832b01bd 0xa9617c84dd0ed5) (w 0xa9e00280030319 0x17412f80990549 0xa9419280de854b 0x16b409d85ad00ba))) (q (q (w 0x4ee17c829281bf 0x37e2d682a301bd 0x134c19786b304cd 0x1cfc2d24267833e) (w 0x82c0594293867a 0x167414982088167 0x16ac0de872e8527 0x1aa425386df07ae)) (q (w 0x11e408887410396 0x60c2d285a90b46 0xc6424481670332 0x6f62ce873f0526) (w 0x148c2ab80e10409 0x16ac088833f0a62 0x6f41c680350b4a 0xc6c24481830416))))) (q (q (q (q (w 0x1674149873f0626 0x6f619e85a481c3 0x168a070c0e10b5d 0x36431442058632) (w 0xc3c1ab820481b3 0x147c22780b30122 0x1cfc0de859d0b06 0x16bc2c180530b3a)) (q (w 0xc3c40740b381c2 0x37c05985a681c3 0x79c03f84c68167 0x2cc2d881990e1e) (w 0x1032059c59d0b5a 0x2cc26c81e904de 0x2ce2d6859d0332 0x169206fc4850365))) (q (q (w 0xc6c36841998182 0x7fc0e684a28367 0x48e0918714837b 0x13a2032c06503e1) (w 0x8c2ce41cd83ae 0x75e1e586928047 0xe3a0f3c33705bd 0x1e342b641e980aa)) (q (w 0x1aaa0f8c5ad0b52 0xa3406e426f815e 0x5ee0bd859c81bb 0x7a611982f703d1) (w 0x35a119c75705cd 0x80421683430406 0x35e24488490c92 0x1672079c0f310e1)))) (q (q (q (w 0xc4c1b8416b82d6 0x69e0d3859c851b 0x167202cc05901c5 0x7842ce40e38302) (w 0x78623c859c8303 0x1672149c4770b39 0x66c2ce41a5834a 0x6760ce859c8337)) (q (w 0x16720b3c1670b39 0x5c40da40a38146 0x6be0b881ae836b 0x29a0d6c1710359) (w 0x5c40ab40a782e2 0xa8e316859c82af 0x1672152c6ad0b39 0x1f742ce42a98dd2))) (q (q (w 0xabe0b88454855b 0x167215bc7f50b39 0xba42ce417d82fa 0x5a60b4859c857f) (w 0x1672161c6590b39 0x1d0c2ce40bf817e 0xb363c9859c858b 0x16720d8c1b10b39)) (q (w 0x2c2ce418b8316 0x136026859c8017 0x167201ac0350b39 0xa742ce42218442) (w 0x5c60b88192853b 0x2154217886d0bf5 0x1224216864910ca 0x75e0e581d68327)))))))))) (q (q (q (w 0x92412980070001 0xaa41cf40078362 0x7360e781cc8493 0x2154c36110c1) (w 0xae4168844f02a2 0xc320a8c2f30276 0x97c1a487e30066 0x113c228810102a2)) (q (w 0xae4179813b05a2 0xc9402f825e8067 0xce06280330656 0x72202fc80701ad) (w 0xf041cc40c58236 0x5ea06bc22507c2 0x26405f410182d6 0x46e00c85a4817f))) (q (q (w 0xbf412582370001 0x54611387cf0eda 0x16b42d5826f0b3d 0x10ac06641c98b36) (w 0x174c05788a106ea 0x190c2f685e90bde 0x1d404281a70392 0x1f4c14b830f00e2)) (q (w 0x26c22e838d009a 0xaec12f82290782 0x544122800d001e 0x92c12983bb0572) (w 0x1f3c3b682fd044e 0x9b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8560262144832692584500),(5,1148524020133584948),(7,972891881876021383),(8,8560329696077518348423),(12,16980287575),(16,79171347292193),(17,8412152194057900466201),(18,4706088545150464891001835246321809),(20,1022417732069793942),(22,8449568166842706763911),(23,972878686863958152),(24,76473450484245892672528553),(25,15101255893),(26,127008962437172),(27,139652339761278),(28,945858738031607955),(31,712789),(35,123710025187532),(36,563000535318634528),(38,8449568168492041183284),(39,127008022667411),(44,1040449725718012039),(46,1753300),(47,38388006967750140556378167),(48,999917878961954963),(50,1040450275608510599),(53,77078319285472674971369664),(55,828750302635278471),(59,7969822202790015082632),(61,436884902009708561),(62,140204713058517),(64,1245237),(68,9297807599672186118169),(71,8302021240249244057760),(77,1031441426616230041),(80,1085493417432424617),(81,125905424130100),(82,138551350435890),(83,94569275629621),(84,427889798120996889),(86,3691372585),(88,495452590638030895),(89,106115153920052),(94,77077913371533558110601384),(95,1085491218207932468),(96,2072663),(97,1098998720098902212),(98,9372026980363983839438),(99,12282159238),(100,574473698252265855907775185030),(104,14905478154053365456928),(106,1044953874766004359),(107,1099010815599329485),(108,58337459990946486665846876),(110,38085775292143161204686887),(111,139102651064503),(112,125908377288797),(113,1107986675685048372),(114,567488741313462316),(116,74356022280275100639101078),(117,1085494519158972589),(119,101716168220724),(120,17046183991),(121,14905541237433833062432),(124,8560329700476303057032),(125,1753173),(126,9408979020804116955332),(127,9076694401208206672007),(128,1098981675520647220),(129,8302021240249244057753),(130,68176633847892),(132,15053106167432971141196),(133,9408924951215678365748),(134,139644487065687),(135,117661972742198),(136,572025878663061551),(138,12953395353),(140,801732003204415542),(141,16980295893),(142,117661972824128),(145,68726725320765),(146,463926289976598566),(147,4612240023311276949550),(148,562985690569449504),(149,463924644199129120),(151,292766964148076561),(152,9445746394417000456352),(155,828762947890896966),(156,68726725288027),(157,15101239501),(158,132506520756388),(161,9445746396066469290144),(162,132504104681649),(163,68727060471853),(164,106115355779241),(166,12214853697),(167,222105711337516),(168,1031441426616541337),(171,138551351550005),(173,1148555906575171636),(176,623995533130310267332200112324),(178,1787960941527597107),(179,12282388532),(180,9408924967159872192564),(181,12013690932),(183,12282388614),(184,8560320693277451157557),(186,8892375597403105501320),(187,1112516666678870180),(188,6913040431),(189,1098981675520901172),(190,1031425482019864628),(191,9408947485154250383430),(192,106115557187636),(194,972883634666340505),(197,959370087072161844),(198,101167352037526),(200,15053106176229332672544),(201,572025879736991852),(202,68723839262773),(204,2072790),(205,101717107875892),(206,101717107744820),(210,106115288604724),(211,106115288473652),(212,77380144799408472895103136),(213,972895729965531289),(214,864792845495894069),(215,864792845495762997),(216,972894630654926900),(217,314474553005990655443782287404),(218,864792844556238901),(219,314474552378742799696000426038),(220,127008492945623),(221,1153054011127603376),(222,14905541204447678767136),(223,563009333223759925),(224,119861063303365),(225,1153045214564884685),(226,1099002018432434381),(227,1099010815733571789),(230,1842040971433844782),(232,68726724976693),(233,68725651243061),(235,103912238358629),(237,8892402629997261094961),(238,563017030409134125),(239,9408924967160811806892),(240,16443416628),(241,138553297944785),(242,5192893615759504418718718412963864),(243,53332421566486),(244,14430101657),(245,436896996301938705),(246,68723168157741),(247,14429659281),(248,8855464055268851851312),(250,9445818464106941358256),(258,116556621946973),(259,831929559901757939104627564577),(260,38388006895683750760710169),(262,1148557009375371469),(264,77078245457959033134047404),(270,7969961819877632319624),(271,9445746381770670342297),(272,9076667379610442580020),(273,139103657705574),(277,1112515566226948150),(279,1013428675763691673),(280,1148539965200310482),(281,999917878962077830),(285,14430036114),(286,69827377619015),(287,999917878962151559),(288,125909182669013),(289,140754603131099),(292,73753035317174660045766708),(295,77077913376038258994585776),(296,1148550411231887513),(298,572025878931587117),(299,9408924968812025708757),(300,224306412503116),(301,138553499295951),(302,563017030140936269),(305,125908847075475),(307,631422264937443185707147075676),(308,1044953874564694152),(309,508960090381541455),(310,10805780576),(312,106115557081140),(314,38083524775852071021019158),(316,139101174472756),(318,8892344074954493010124),(319,10805780496),(320,68726725320764),(321,14295203927),(323,314474552489441285133971152949),(324,3221610537),(326,563003286044237856),(329,16443547700),(332,563003284902903825),(333,8560262142083846406279),(334,118210453250100),(335,106115288719412),(337,140200014716980),(338,1098979476094951476),(339,101167351799943),(340,1148536666665304217),(342,604183655912805808054497099828),(343,8560320690527531237429),(347,125906363686964),(351,1107986123915968564),(353,135802304004148),(354,869298093182623796),(356,53327991848977),(358,959370087072415796),(359,120960776315076),(392,123707407655065),(415,572024229798355023),(418,436900846203306001),(419,8412688159253774237712),(424,1153061708514468047),(427,1098999269652955289),(446,8560226112736332939399),(451,118759605141657),(462,1062977070777794724),(464,1139543212245582037),(470,122060287959175),(475,117112150016204),(488,83569393803297),(490,33853944789827131569438764),(505,77078319244940828349309135),(515,70126220757662195010773079),(522,1148545463832297679),(534,563017031214809165),(536,139103053717710),(542,1736791),(548,68726725247027),(553,124809335447748),(567,9003096605238333579460),(574,127008962683044),(585,8560302678877800636552),(587,572010484828921881),(601,572025879736918076),(626,1148553160883462366),(629,9408947495606255362220),(630,38386715538020300755419180),(631,1139532216055480524),(640,309514329703916443748513726508),(641,216057927548972),(642,217707194990636),(646,67103352950408152362049574),(654,567485442510143532),(659,6778486837),(664,222657145061452),(665,1139543212245418148),(668,1824027674583752780),(669,572024229395554336),(671,3318097),(679,138542827675701),(680,1085493419378909320),(681,675609217633534004),(692,7583637521),(706,833201119059836952),(729,3320765255823988736044),(768,70125593703468927250366550),(779,68727060865122),(786,14967038156),(787,1148536666665402521),(789,1253527),(796,1148553160883421371),(800,1044961022799683748),(802,977386682524008512),(804,69827377872990),(811,7969822186296669438016),(813,106115288473640),(823,1153027619828400281),(833,12282175639),(834,118757524684945),(835,121508719468666),(838,623995533130310267332200071364),(840,4026982453),(845,9076626847213527859350),(846,69827377856604),(847,8855464076159572877366),(849,563017031214440493),(855,105559626096665),(856,1148555360443678939),(858,1126003273486491802),(861,30240126844950),(863,75566940623001156706558099),(864,8523260544995784310824),(877,8389533797),(881,1148519072331612326),(883,572025879736934494),(888,55617339886213690410459230),(895,8892371098751481725064),(900,8892371098751481217159),(901,972891881875767367),(907,508960090381459488),(914,106115355779217),(916,508942496047636512),(921,4132476041012858945552),(923,30239791325207),(930,572010485097603104),(941,125356205211813),(943,12885942327),(950,10268852361),(952,9408924951217557602464),(955,139102986625237),(958,119861197504711),(970,103912372674652),(971,1499287),(973,74357424237336549335089320),(975,125908847091925),(979,47833453879321),(980,1153061708514443439),(986,1148557009375502556),(987,972883634733392008),(988,125908578640082),(991,8892402627796626940069),(992,1062977070777933988),(993,4685909894469454929945),(995,47832447057945),(996,139102651064525),(999,125908376821907),(1001,125908847075481),(1002,125908578640019),(1003,77379554490087314971697305),(1005,68723839246386),(1007,9445881516150992003248),(1010,1108005919353659542),(1012,1148555359906676919),(1013,8302007716804031619208),(1015,3763397029505037336615),(1019,1040432681274720422),(1021,15101280465),(1022,101167352037529),(1024,828750302635278481),(1025,15369691349),(1027,572025879535558743),(1031,125908847075538),(1039,828762947890954327),(1045,6912663593),(1053,51682885427225),(1054,140202699505868),(1059,1040455223477985427),(1061,38386900045993434027507756),(1065,495452587550908438),(1066,572024230469533775),(1067,1148550411634647206),(1068,74356870835014338048475289),(1069,56628540211241),(1070,436899746758729745),(1073,68727060881509),(1074,69827377856572),(1080,222109872169004),(1083,240189082819664412155060797484),(1084,6913015855),(1085,869295344537772182),(1092,1245269),(1106,7583834153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1d403880910359 0x6842d041c985fa 0x68617e80750392 0x68410581970359) (w 0x3c235845d00ea 0xeec15c8245001a 0xbf4113824b04a6 0x1f3c0a8804d0eda)) (q (w 0x1f4c15d81e30136 0x13415c811a809b 0x13417e87b8809b 0x160c42e856c809b) (w 0x54615d87b88137 0x20d0c8030b49 0x154419941c98faa 0x5c4233801701ae))) (q (q (w 0x72406187b90742 0xb3c1e0822708ea 0xa8401640c3844e 0xaf412f82af0002) (w 0xa6a016c3c1044e 0x20b8c25f0542 0x30e11380c30362 0x30c0b882ab01a9)) (q (w 0x30e0a883c1044e 0x26a06ac04d0b05 0xaec407409b809a 0xa4415a809b061e) (w 0x26e15082ab04be 0x3860ea80e103a5 0x165a086c10d0b49 0x26c2d340898112)))) (q (q (q (w 0x169a04dc0c305f2 0xdf20a8c0c305f2 0x6bc0644171802e 0x93414284eb0fd2) (w 0x6ea064c40f02e2 0x1ac20b8c15509a6 0x65a0d7c243086e 0xe12680050006)) (q (w 0xa3c31c802b01d9 0x3fa002c40f06c6 0xbbc2d2400d801a 0x125c2c1402b8186) (w 0x3fe0a8802b009a 0x65e2cd882b0b55 0x11243d383690151 0x6ee022883b0312))) (q (q (w 0x121c182816908d9 0x12942c5825f0fb6 0xc3c12781bb0892 0xedc40780ab0226) (w 0x105405e847b10ae 0x3ac2d785b10792 0x65c1c481c708de 0x26c1e0822708ea)) (q (w 0x1340c180ff02a2 0xa2c27740bd8032 0x3f426587b50876 0xf0411383df041a) (w 0x44e22d84e481fb 0x28a05ec0bd0055 0xd8c0894169832a 0x6bc12f4197881e))))) (q (q (q (q (w 0xf0409e839d032e 0x65e113846108b6 0x57c0b9816901b9 0x41430d40dd8146) (w 0x28c1c486bb01ba 0xb1c0cb8583008a 0x6405e80ff009a 0x3fc2d8402b8056)) (q (w 0xaec016402b8056 0x190401d80a2805b 0x160c01580bd0782 0x55c35a402b809a) (w 0xc1418481df0422 0xb2c070403b8936 0xbbc2c680190b2e 0x79205ec04d0186))) (q (q (w 0x12e401d84d302e2 0x89c05083c1009a 0x21406c40dd82aa 0x3742cc833d06e2) (w 0x2f42c5858502aa 0x16342c480190b2e 0x54406182ef009a 0x2f6065830f0056)) (q (w 0x10fc1fa88070b49 0x3660aa869d0792 0xdc404280250111 0x181c2f0833d080e) (w 0x1342d8815501b2 0x26c06182ef0782 0x96113802b02a2 0x97a044c2670b3d)))) (q (q (q (w 0x1f7c04485e10076 0xf0401284d302e2 0x284187802b02a2 0xc2012c155044e) (w 0x26c1e0802507be 0x30c177811a804b 0x178407085d28063 0x10c357806c8113)) (q (w 0xe641ce80890052 0xb2c01583c108ea 0x54401880bd044e 0xcca014c0c3004a) (w 0x57405240d9860e 0x3641cb847508da 0x9401483e10596 0x29606182f90062))) (q (q (w 0x36630387c30be1 0x29423f85b10d3a 0xc3c01582ef0112 0xc405e80c30596) (w 0xa41e4802502a2 0x32412380048113 0x16230803b04be 0x14357810d06e1)) (q (w 0x174a002c30f05de 0x190400285e1037e 0xf84044817708fa 0x9401880290792) (w 0x13411380a1017a 0x54404d80c30782 0x1fa2002c30f0056 0xec12f840f06c6)))))) (q (q (q (q (q (w 0xc3c34e85b108c2 0xf241f1859f0b5e 0x4f42998641073a 0x9601583c1044e) (w 0x1e6a014c005014e 0x108a018c4d3036a 0x11a4018803b84b6 0x1efc1cc844508b6)) (q (w 0x39c07583e301ee 0xf0411384750052 0x30c026809b05f2 0xbbc08d8005004a) (w 0x9740db40058186 0xac002859e804b 0xcf410485e0800b 0x175c2c485e30032))) (q (q (w 0xac0a882ef009a 0xa600280c3061e 0x111421d81170075 0xc6187869d0792) (w 0xc3c01880d90b2d 0x76a018c4e10b62 0x2ac1d580cd07ea 0x116c1c1879701d2)) (q (w 0x6411183990b72 0x2cc15b803107be 0x13423a8029006a 0x26c17c82ef084a) (w 0xf0400280c302a2 0x2a40bf4029844e 0x1abc2d58371066a 0xc618784a50b06)))) (q (q (q (w 0x9dc132833707a9 0xf441ba83710092 0x109401885a1061e 0x11fc1c685a50b5e) (w 0x2cc02682ef006a 0x3f40a88005084a 0x167c061809b0052 0xac2cf40058056)) (q (w 0x400680028053 0x203c06b802c8007 0x14113847508a6 0x117415e8002801b) (w 0xf04002809b101e 0xa40068167044e 0x1619e86e68007 0x4ba006c4d106a1))) (q (q (w 0xce41464029839a 0xb607a83948057 0xc60b3819d0559 0x10b40fc81ff1095) (w 0x122435183f70dce 0x22617f82508077 0x96407981ff0399 0x23414c802b0a62)) (q (w 0x28617881aa8137 0x16b2051c0a30b35 0x13c00040a58216 0x2a617b821c814f) (w 0xafa05ec29d0b49 0x14403740c380b6 0x1460d380910002 0x404149875b042d))))) (q (q (q (q (w 0x69c162809100a2 0x10f405e4051822a 0x69c04e838680df 0xfc05e40c985fe) (w 0x35e0d3866e819b 0x3660288181028a 0x7c206ec5690af1 0x16bc2d680dd009a)) (q (w 0x48402880c904f2 0x52439280d90b36 0x168c02880d70302 0x7841ab40cd819a) (w 0x16bc3ca830f040a 0x144066821504f2 0x12ac135812681af 0xc3c1ab40d98952))) (q (q (w 0x7840e5810701b2 0x9e42d785b1014a 0x2f406b80cd042a 0x169c028806f04e2) (w 0x4c2cd40518192 0xec411487a68027 0x1be23d84090226 0xc42052c3d10b4d)) (q (w 0x8205ec5a7033a 0x67404280531002 0x71412f4053817a 0x20c1a9834b00ba) (w 0x113c22e84850012 0x21403180e3031a 0x7ca004c053014a 0xa9416180010072)))) (q (q (q (w 0x31c071844f08ba 0x2410584a102ce 0x121403380e28013 0x2600485af0332) (w 0x66c2cd820f01a5 0x6408740098012 0xac27640398bae 0xf1c2cd402b8a76)) (q (w 0x18e028858280a7 0x90a041c35f047d 0xfc08240a588fe 0x32617c8130817b) (w 0x922066c1670441 0xffc05840d78526 0xc602680308163 0x166a06cc1230a4d))) (q (q (w 0x54c2cd40dd8296 0x39e0aa859a81c3 0x166a074c3c50b35 0x67c2cd40eb877e) (w 0x3d60d2859a81e7 0x166a07bc1410b35 0x742cd40fd827e 0x7e00f859a803b)) (q (w 0x166a00bc0170b35 0x66c2cd40ff8346 0x2d605a859a8203 0x166a05bc0b70b35) (w 0x2e42cd40bb8176 0x3be077859a8173 0x6b206dc0db0b35 0xfc02f40cb8196))))))) (q (q (q (q (q (q (w 0x121407f885880bf 0x41e07a8218820b 0x3b606e80f701d9 0x1cc03880cb003d) (w 0x2ec07986e281ef 0x42e05d881e81e7 0x362009c0130001 0x75429340d98796)) (q (w 0x1ae03f806a821b 0x15e02b80b910f5 0x784168868702f5 0xcd4055850c80ff) (w 0x44e1fb86f1031a 0x41406d816d01d9 0xb0411d40ed81fe 0x456051817c820b))) (q (q (w 0x15e079805702dd 0xf2c0a381d101c9 0xb8413d82de81e7 0x9c405a80cc822f) (w 0x2a600f80a8819b 0x4cc42d41238cb6 0x4be32d821e824f 0xdea098c2fb0fad)) (q (w 0x27409881a904fa 0x50c023413185f6 0xbec09881a9008f 0xc943fd409d813a) (w 0x4c617c837f06f6 0x1042d1413d86aa 0xaa408286268083 0x3ee07d888905ee)))) (q (q (q (w 0xc6c38b41058b46 0x196c17f87ea827f 0x7d441e4141803e 0x1f7c13884110f52) (w 0x12c009414389a6 0x1fda039c07300f2 0x5c00041458176 0x9c07e811e802f)) (q (w 0x1b2013c417016e 0x1472043c045010e 0x58c07240b78512 0xcec1a240e58312) (w 0x53c39b81e70a62 0x23409481330532 0x9c138821681fb 0x9e07a80e1012a))) (q (q (w 0xd8408282b90461 0x14c00f8174812b 0x47e04a85b081c3 0x10fa099c7e504bd) (w 0x1a6c21183e901ba 0x7c07f80ed016a 0x12140f4805500a6 0x37600e8492816b)) (q (w 0x3b602a81130b61 0x44e07f80bb0319 0x8ba0a3c4d50279 0x14020a4c2fb01fe) (w 0x81c1b7414b8636 0x546111861a829f 0x8aa08dc11b0b5d 0x47c2d241538902))))) (q (q (q (q (w 0x175c04a85e282ab 0x17cc04a85e682af 0x17fc04a861082bb 0xe601c85e082c7) (w 0x47c08d8105006d 0x5b601985a282d3 0x11a0b7c1050b61 0x11e17c81310192)) (q (w 0x1f02064c1050bf9 0xc6c084413181d2 0x11e04c80468213 0x12ec02f409989aa) (w 0xc9412b405f9076 0x16c41f9835504be 0x4ec2d680530006 0x5c601985a48277))) (q (q (w 0x2940e1800d04bd 0x16b2006c4d106aa 0x27c0a340a58006 0x27e2d085b10ada) (w 0x1df41af80830465 0xbbc3bb83290862 0x5c38480008107 0x1f24041401785f2)) (q (w 0x44e34181128107 0x24c423801300e1 0x4e04082f500aa 0x169204ec4dd0139) (w 0x4e2d385ab0026 0x40a091c1230101 0x38411a825f05f6 0xbec00f82b10dfe)))) (q (q (q (w 0x1782070c5a70102 0x5242ef41038292 0x38604085a701c2 0xb640708113021d) (w 0x3da070c0130102 0x24c17d80170096 0x169c04081410102 0x5e2d680e10306)) (q (w 0x47407384dd025d 0x38400b85f903fa 0x2042d3803f05b2 0x52434f40178026) (w 0x2042d381d510ca 0x169c00c8103084a 0x12e0fe80810026 0x24c2d0865b070d))) (q (q (w 0x12c04085a705f6 0x4c16c805d002e 0x24c3158070802f 0x169c01f80c905f6) (w 0x5c040801f0026 0x20200bc081009a 0x17f2025c10f0226 0x5c025810503fa)) (q (w 0x12e00982d9007e 0x5c02581410239 0x4c04085a705b2 0x44c2eb40138b56) (w 0x16405340178102 0x84a00bc081002e 0x36c04281210a9e 0x167c07f80bb00ee)))))) (q (q (q (q (q (w 0x7c17e80170032 0x7f400bc0eb0102 0x640ca85ae8097 0x5e025801702aa) (w 0x10c32b404b8b42 0x196c0af808104ea 0xbf434881d90b42 0x642d78081003e)) (q (w 0x174a02cc01702aa 0x1642c286c10ffa 0x1de0408069002e 0x1dc2cf80570b61) (w 0x137a02bc08100b2 0x72c10b821b01ce 0x12e41b286910122 0x6400980810cb6))) (q (q (w 0xe8c00b80570b42 0xcf4085859e80b3 0x16141d1801300ae 0x204034801700b2) (w 0x4c05085a48027 0x4e040804b0cb6 0xda00bc2fd0f6d 0x4c082811d03fa)) (q (w 0xbdc31281b8806f 0x3ac11c82690102 0x20401b82f7003e 0x4e009805c806f) (w 0x20401b865b0152 0x1540f48132806f 0x8e4134804b85ee 0x54c17b801f01d6)))) (q (q (q (w 0x2041d180370026 0xde0ca85a08027 0x5a02bc0190b5e 0x20400f80570cb6) (w 0xba00bc59f0b4a 0x3fc00f808105fa 0x16ba00bc0170102 0x5c02e402f8182)) (q (w 0x167c3af811f002f 0x16602685a880af 0x15e02b8123002d 0x12c2d682ab0169) (w 0x25400985ab01da 0x20417b848501fe 0x167a009c01700ae 0x32c03a40178ebe))) (q (q (w 0x20402a80810026 0x574093858080af 0x13c00b861d02ae 0x15c00d80150002) (w 0x4c04a82d90102 0x15fa00ac08105ee 0x153c03d857b021a 0x4c02680df03de)) (q (w 0x6e2d080150102 0xdcc29882950ad9 0x6f429c85a30e8a 0x4c02d86850042) (w 0x204242804b04c2 0x169c2d0801b002a 0xbdc040401b823e 0x1db4038401b8036))))) (q (q (q (q (w 0xbd402a80610126 0x6c00a8081069e 0x16ac4158012802b 0x244038401b8b3e) (w 0x13c02a876d002a 0x61400d808105ee 0x5404082f70122 0x169200dc11b002b)) (q (w 0xdc00d4015802a 0x8f414340218b3e 0x33c0c381e705c6 0x20201bc013067a) (w 0x16c2025c5a9009a 0x72c06981210ee2 0x4c04080910d22 0x13e2d68015006e))) (q (q (w 0x15a417e804d068d 0x7b40af82750086 0x20401b8013009e 0x136348820b002a) (w 0x132009c0ad0025 0x82c027801301e6 0x16b2009c015006e 0x4c2d38081013a)) (q (w 0x20406c80588027 0x167c00d80210026 0x43402540138082 0xbf40c2401b8036) (w 0x168404080130122 0x5401f85a30036 0x5613f83868027 0x1a00dc4850185)))) (q (q (q (w 0x89c17c83bb02c2 0x8600983890526 0xcc3cf825b0189 0x4c08081148067) (w 0x16bc00c81a0806f 0x12e00980be8083 0x90417c87fb000d 0x1e009822701d2)) (q (w 0x1682026c01300c5 0x1812027c01300a2 0x64a028c0031006 0x1041fb81310792) (w 0x180202ac0130146 0xe3402a880301d2 0x55400980510146 0x14c40e680d080a3))) (q (q (w 0x7ec09f81170322 0x168402281e70116 0x3a406b40558082 0x4c05180f5044e) (w 0x29406a805100aa 0x169a003c0070b4e 0x22942d640218042 0x8b2028c0070006)) (q (w 0xf4c11e85030a52 0x8041018193075e 0x200c30180af07ee 0x1560aa8041014a) (w 0x29421284b90065 0x169402084a100aa 0x98c0004033800e 0x9cc2bb801100af)))))))) (q (q (q (q (q (q (w 0xe640b08569012a 0x89c1dd85b10d1a 0xa4c02a83890066 0x10405284250942) (w 0x292019c013000e 0x354019804100be 0x216c09680e480ab 0x114057885307f2)) (q (w 0x44139805680b3 0xeec0b083990d1a 0x16ac1c4856d044e 0x128414981eb00b2) (w 0x3540198051000e 0x29421280550082 0x842d540118026 0x109402084a11056))) (q (q (w 0x1e00380a50022 0x160c008c0130035 0x86003859e8037 0x16ac0e7803b016d) (w 0x4a405281350e52 0x10401b80350012 0x2c06340338026 0x168400285b10aa6)) (q (w 0x16b401a80410b56 0xe01980130006 0x3c153870b026d 0xa7c0d887fb0002) (w 0x168411382f90482 0xcc00180130b4e 0xe01081a1000e 0x1600980ef0b05)))) (q (q (q (w 0x1e001810501e1 0x167a007c0030b45 0x1e2c1804f000e 0x3a001c0030879) (w 0x1e003800f807a 0x5aa010c013053d 0x4c0f040338026 0xde0098166806b)) (q (w 0xa8a01dc01301c5 0x4c0ad40418026 0x156009816480a3 0xb32011c0130045) (w 0x4c0c540578026 0x2e009800a80b3 0x2ca02dc0130411 0x4c077405d8026))) (q (q (w 0x18600980f480bf 0x402004c0130011 0x4c01840638026 0x1a600981068063) (w 0x1fa038c0130285 0x4c06640778026 0x4e009802680f7 0x3c2c18011000d)) (q (w 0xea001c0030b4a 0x121400d802300c6 0x169400b800300ce 0xc2d440078b4e) (w 0x121403d8056801f 0x16ba00bc061006e 0x52a00dc5a30106 0x2c419f805b04aa))))) (q (q (q (q (w 0xcd42d58201070a 0x16a424483ad00ca 0xcc03b40278006 0x122417780270002) (w 0x16400040278572 0x184013859e8067 0x13400d85a3002e 0x13200bc5a7000e)) (q (w 0x5c00180070046 0x13400340178b4e 0x1e2d28017007a 0x53c1b84017805e) (w 0x97443881b30a7e 0x19240fc83fd04aa 0x16a4244833d070a 0xdc0a2401b8006))) (q (q (w 0x160c02f859f0b56 0x1a0c018401b8036 0xfc08e8645006a 0x6c2c585d305b2) (w 0x6e3af8007002e 0xdcc04d83130e65 0x22c12e853b0f86 0x16842448007067a)) (q (w 0x1a00dc0170036 0x4a401540278506 0xcf4244825d0222 0xac004859e8057) (w 0x6c2d0800703fa 0x125c0264009802e 0xae00480070037 0x24015805d0b3d)))) (q (q (q (w 0x12cc09c80248013 0xf2c244833d10aa 0x1c3af8025801e 0x1c00d80170012) (w 0x9c0048007004a 0x1e2d38007087a 0x1ca004c0550899 0x5e17d805f0126)) (q (w 0x16940fe80110b3d 0x462c1804f0b06 0x4401e816d000d 0x18c0a240118b4a) (w 0x7f401c401b806e 0x18c0a6402585b2 0x542013c0610b42 0xb64012801b017a))) (q (q (w 0x2428240258022 0x7740fe838503fe 0x16ac00781f90912 0x96012814d0036) (w 0x94003804b0b41 0xbc0084025804e 0x3c1c28008804f 0x33a004c5050912)) (q (w 0x7fc0fc80090fde 0x7f4007848903ba 0x160a004c025004e 0x13740234025809e) (w 0x242d180070b42 0x1e2d68011007e 0x3c00386db004d 0x2603d8032800f)))))) (q (q (q (q (q (w 0x5a2008c00702a9 0xa42d94027800e 0x21da014c3130212 0xa6401483710092) (w 0xe140fb81790256 0x17c17e8015011a 0x5c2c140158b06 0x32401380150b4e)) (q (w 0x1c0078011007e 0x22c03640158b3e 0x1c09d4017808a 0x128400b85a710c6) (w 0xfc06480150b3e 0x1c008800f004e 0x402886be802b 0x9e00385b08003))) (q (q (w 0x623f80350001 0x600080b9031d 0xe2c105802708fe 0x5403180370746) (w 0x56003816f0006 0x11fc03180370001 0x82c1b2806a8003 0x1d413681050032)) (q (w 0x7c17e805100f2 0x82c00285ab0b06 0x9c0088105002a 0x1bc19a883a800b) (w 0x37404781c0803f 0x7415980f9012e 0x169c17c80870ada 0x4142d580eb002e)))) (q (q (q (w 0x9c00880150b3e 0x40824005800a 0xc003838b0c3a 0xdc00a820b028a) (w 0x162d0800500c6 0x134c029807100d1 0x16b4013800501ce 0x4c164856c802b)) (q (w 0x167c02288630b56 0x642d7804d001e 0x32401380050022 0x2642d38007002a) (w 0x1c01380c9000a 0xb42258274800b 0x1c1e582810c2e 0x400580088027))) (q (q (w 0x18c23f801b0716 0xc01380c9000a 0x601380fb000e 0x25400c807d0c09) (w 0x322002c0270b5e 0x21e40724009800e 0x2e0008007015e 0x3f42b6862b0d09)) (q (w 0x169c2d0800105fa 0x142c180110012 0x162cf804d0012 0x160c0028041004d) (w 0x1404485ac800b 0x8a002c583004e 0x260018001002e 0xe942d481250015))))) (q (q (q (q (w 0x16ac05787a710a6 0x40118045077a 0xfd4429400b8006 0x56400f84430b56) (w 0x1142b6800b056a 0x8c2d084d303d6 0x9c00480030002 0x16b42d3859f000a)) (q (w 0x46405580ce8013 0x401b81830086 0x14045806d000e 0x2402e85a10012) (w 0x1f1c2cf40098b4e 0x134409e808502e2 0x16b40048027000a 0x16b40138009001a))) (q (q (w 0x2002c0070192 0x58a004c005114a 0x1c00080030046 0x2e00480248007) (w 0x2c00182830191 0x242d0400d800e 0x11400480128023 0x12009c00b000a)) (q (w 0xa000c0010ad2 0x34007800b0026 0x75c02b40038b3e 0x3c00880370042) (w 0x3400380c9000a 0x404f40038006 0x1c00180c90012 0x4140134001858e)))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h10 h14 h15 h28 h31 h36 h41 h44 h52 h58 h59 h60 h64 h78 h79 h188
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R u31 Z1566 31),(R Z2827 u53 53),Z4125⟩,⟨(R (R u79 Z771 79) u95 95),(R Z1983 u167 167),(R u121 Z3039 121),(R (R u79 Z771 79) u95 95)⟩,⟨(R u85 Z1110 85),(R u37 Z2278 37),Z3517,(R u85 Z1110 85)⟩,⟨(R Z1340 u74 74),Z2487,Z3917,(R Z1340 u74 74)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1658,(R Z2856 u117 117),Z4164⟩,⟨Z922,(R u100 Z2043 100),Z3158,Z922⟩,⟨Z1182,(R Z2353 u14 14),Z3610,Z1182⟩,⟨Z1426,Z2593,(R (R Z3946 u14 14) u78 78),Z1426⟩⟩,⟨⟨(R u10 (R u2 Z479 2) 10),Z1810,Z2909,(R u10 (R u2 Z479 2) 10)⟩,⟨Z981,(R u121 Z2106 121),(R Z3259 u95 95),Z981⟩,⟨Z1215,Z2394,Z3742,Z1215⟩,⟨(R u85 Z1481 85),(R u100 Z2685 100),Z4034,(R u85 Z1481 85)⟩⟩,⟨⟨Z554,Z1905,(R u121 Z2939 121),Z554⟩,⟨(R u21 Z1046 21),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R Z3313 u124 124),(R u21 Z1046 21)⟩,⟨(R u57 Z1242 57),(R u79 Z2427 79),Z3825,(R u57 Z1242 57)⟩,⟨Z1527,Z2791,Z4063,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u31 (R Z1579 u15 15) 31),Z2837,Z4132⟩,⟨Z795,(R u101 Z1997 101),(R u57 Z3106 57),Z795⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),Z3524,(R u21 Z1130 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3924,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z335 79),Z1765,Z2863,(R u79 Z335 79)⟩,⟨(R (R Z932 u66 66) u81 81),(R u100 Z2048 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z932 u66 66) u81 81)⟩,⟨Z1193,Z2361,Z3644,Z1193⟩,⟨Z1434,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3953 u14 14) u78 78),Z1434⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u15 15),(R u100 Z1865 100),(R u57 Z2925 57),(R (R (R Z538 u3 3) u9 9) u15 15)⟩,⟨(R Z988 u81 81),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),(R Z3263 u95 95),(R Z988 u81 81)⟩,⟨Z1219,Z2409,Z3756,Z1219⟩,⟨(R Z1496 u95 95),Z2753,Z4042,(R Z1496 u95 95)⟩⟩,⟨⟨Z565,(R u101 Z1932 101),(R u121 Z2943 121),Z565⟩,⟨(R u85 Z1062 85),Z2219,Z3328,(R u85 Z1062 85)⟩,⟨(R u121 Z1268 121),Z2439,Z3871,(R u121 Z1268 121)⟩,⟨Z1539,Z2795,Z4070,Z1539⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z1620,Z2841,Z4140⟩,⟨(R u79 Z809 79),Z2011,(R u57 Z3118 57),(R u79 Z809 79)⟩,⟨(R u31 (R u21 Z1144 21) 31),Z2330,Z3547,(R u31 (R u21 Z1144 21) 31)⟩,⟨(R Z1390 u95 95),(R (R (R (R Z2563 u18 18) u52 52) u58 58) u178 178),Z3932,(R Z1390 u95 95)⟩⟩,⟨⟨Z404,(R (R (R Z1789 u3 3) u33 33) u36 36),(R (R Z2882 u52 52) u184 184),Z404⟩,⟨Z954,(R u100 Z2054 100),Z3207,Z954⟩,⟨Z1197,Z2372,Z3663,Z1197⟩,⟨(R Z1444 u124 124),Z2641,(R (R Z3960 u14 14) u78 78),(R Z1444 u124 124)⟩⟩,⟨⟨(R u79 Z543 79),(R u100 Z1869 100),(R u121 Z2931 121),(R u79 Z543 79)⟩,⟨(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148),(R Z2166 u74 74),Z3298,(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148)⟩,⟨Z1224,Z2416,Z3773,Z1224⟩,⟨Z1507,Z2767,Z4049,Z1507⟩⟩,⟨⟨(R Z613 u74 74),(R u101 Z1937 101),(R u121 Z2978 121),(R Z613 u74 74)⟩,⟨(R u21 Z1078 21),Z2253,Z3425,(R u21 Z1078 21)⟩,⟨Z1288,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901,Z1288⟩,⟨(R Z1549 u78 78),(R Z2803 u117 117),Z4077,(R Z1549 u78 78)⟩⟩⟩,⟨⟨⟨Z184,(R Z1654 u95 95),Z2851,Z4150⟩,⟨(R u79 Z813 79),Z2026,(R u121 Z3138 121),(R u79 Z813 79)⟩,⟨(R u85 Z1167 85),Z2341,Z3598,(R u85 Z1167 85)⟩,⟨Z1421,Z2588,Z3939,Z1421⟩⟩,⟨⟨(R Z455 u74 74),(R u100 Z1799 100),Z2888,(R Z455 u74 74)⟩,⟨Z970,(R u121 Z2093 121),Z3211,Z970⟩,⟨Z1202,Z2385,Z3670,Z1202⟩,⟨(R u21 Z1452 21),Z2674,Z4024,(R u21 Z1452 21)⟩⟩,⟨⟨Z547,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2935 121),Z547⟩,⟨Z1039,Z2170,Z3305,Z1039⟩,⟨Z1228,(R u79 Z2421 79),Z3817,Z1228⟩,⟨Z1518,(R Z2776 u53 53),Z4056,Z1518⟩⟩,⟨⟨(R Z617 u74 74),(R u37 Z1961 37),(R u121 Z2982 121),(R Z617 u74 74)⟩,⟨(R u85 Z1105 85),(R u100 Z2260 100),Z3501,(R u85 Z1105 85)⟩,⟨Z1336,Z2483,Z3909,Z1336⟩,⟨(R u31 Z1557 31),Z2813,Z4120,(R u31 Z1557 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R u31 Z1571 31),(R Z2828 u53 53),Z4126⟩,⟨(R (R u79 Z775 79) u95 95),(R u101 Z1986 101),(R u121 Z3040 121),(R (R u79 Z775 79) u95 95)⟩,⟨(R u85 Z1111 85),(R u37 Z2284 37),Z3519,(R u85 Z1111 85)⟩,⟨Z1341,Z2488,(R (R Z3918 u14 14) u78 78),Z1341⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u15 15),(R u100 Z1749 100),(R Z2858 u117 117),Z4167⟩,⟨Z924,(R u100 Z2044 100),Z3178,Z924⟩,⟨Z1187,(R Z2354 u14 14),Z3611,Z1187⟩,⟨Z1428,Z2594,(R (R Z3950 u14 14) u78 78),Z1428⟩⟩,⟨⟨Z512,Z1811,Z2910,Z512⟩,⟨Z982,(R u121 Z2109 121),(R Z3260 u95 95),Z982⟩,⟨Z1216,Z2399,Z3746,Z1216⟩,⟨(R u85 Z1482 85),Z2686,Z4035,(R u85 Z1482 85)⟩⟩,⟨⟨(R u79 Z555 79),(R u37 Z1907 37),(R u121 Z2940 121),(R u79 Z555 79)⟩,⟨(R u21 Z1050 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3315 u124 124),(R u21 Z1050 21)⟩,⟨(R u57 Z1248 57),(R u79 Z2428 79),Z3854,(R u57 Z1248 57)⟩,⟨Z1530,Z2792,Z4064,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1606,Z2838,Z4133⟩,⟨Z796,(R u101 Z1998 101),(R u57 Z3111 57),Z796⟩,⟨(R u31 (R u21 Z1131 21) 31),(R u101 Z2320 101),Z3525,(R u31 (R u21 Z1131 21) 31)⟩,⟨Z1375,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3925,Z1375⟩⟩,⟨⟨(R u79 Z346 79),Z1782,Z2869,(R u79 Z346 79)⟩,⟨Z936,(R u100 Z2049 100),(R (R (R Z3184 u58 58) u64 64) u190 190),Z936⟩,⟨Z1194,Z2366,Z3645,Z1194⟩,⟨Z1437,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3954 u14 14) u78 78),Z1437⟩⟩,⟨⟨(R u79 Z539 79),(R u100 Z1866 100),(R u57 Z2927 57),(R u79 Z539 79)⟩,⟨Z989,Z2144,Z3292,Z989⟩,⟨Z1221,(R u79 Z2412 79),Z3757,Z1221⟩,⟨Z1500,Z2764,Z4043,Z1500⟩⟩,⟨⟨(R u10 Z566 10),(R u101 Z1933 101),(R u121 Z2944 121),(R u10 Z566 10)⟩,⟨(R u85 Z1066 85),Z2220,Z3382,(R u85 Z1066 85)⟩,⟨(R u121 Z1271 121),Z2444,Z3895,(R u121 Z1271 121)⟩,⟨Z1541,Z2796,Z4071,Z1541⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2842,Z4144⟩,⟨(R u79 Z810 79),Z2019,(R Z3129 u53 53),(R u79 Z810 79)⟩,⟨(R u85 Z1156 85),Z2332,Z3550,(R u85 Z1156 85)⟩,⟨Z1391,(R (R (R (R (R Z2565 u18 18) u34 34) u52 52) u58 58) u178 178),Z3933,Z1391⟩⟩,⟨⟨(R u65 Z443 65),(R u100 Z1796 100),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z443 65)⟩,⟨(R (R Z962 u3 3) u17 17),(R u100 Z2055 100),Z3208,(R (R Z962 u3 3) u17 17)⟩,⟨Z1199,(R Z2379 u78 78),Z3665,Z1199⟩,⟨(R Z1445 u124 124),Z2642,Z4017,(R Z1445 u124 124)⟩⟩,⟨⟨(R u79 Z544 79),(R u100 Z1870 100),(R u121 Z2932 121),(R u79 Z544 79)⟩,⟨(R (R (R (R (R Z1015 u4 4) u18 18) u28 28) u52 52) u148 148),(R Z2167 u74 74),Z3299,(R (R (R (R (R Z1015 u4 4) u18 18) u28 28) u52 52) u148 148)⟩,⟨Z1225,(R u79 Z2417 79),Z3810,Z1225⟩,⟨Z1511,Z2768,Z4050,Z1511⟩⟩,⟨⟨(R Z614 u74 74),(R u101 Z1939 101),(R u121 Z2979 121),(R Z614 u74 74)⟩,⟨(R u21 Z1080 21),(R u100 Z2254 100),Z3427,(R u21 Z1080 21)⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3902,(R (R (R (R Z1310 u18 18) u28 28) u58 58) u154 154)⟩,⟨(R Z1550 u78 78),(R Z2804 u117 117),Z4078,(R Z1550 u78 78)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z1655 u95 95),Z2852,Z4152⟩,⟨Z820,Z2031,(R u121 Z3143 121),Z820⟩,⟨(R u85 Z1168 85),Z2343,Z3602,(R u85 Z1168 85)⟩,⟨Z1422,Z2589,(R (R Z3943 u14 14) u78 78),Z1422⟩⟩,⟨⟨(R u10 (R u2 Z473 2) 10),(R u100 Z1800 100),Z2906,(R u10 (R u2 Z473 2) 10)⟩,⟨Z971,(R u121 Z2096 121),(R u31 Z3231 31),Z971⟩,⟨Z1206,Z2387,Z3690,Z1206⟩,⟨(R u21 Z1456 21),(R u100 Z2676 100),Z4025,(R u21 Z1456 21)⟩⟩,⟨⟨Z548,(R u101 Z1889 101),(R u121 Z2936 121),Z548⟩,⟨Z1040,Z2188,Z3306,Z1040⟩,⟨Z1230,(R u79 Z2424 79),Z3818,Z1230⟩,⟨(R Z1521 u14 14),(R Z2777 u53 53),Z4057,(R Z1521 u14 14)⟩⟩,⟨⟨(R u79 Z656 79),(R u37 Z1969 37),(R u121 Z3036 121),(R u79 Z656 79)⟩,⟨(R u85 Z1106 85),Z2262,Z3503,(R u85 Z1106 85)⟩,⟨(R Z1337 u74 74),Z2484,Z3910,(R Z1337 u74 74)⟩,⟨(R u31 Z1558 31),Z2814,Z4122,(R u31 Z1558 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R u31 (R Z1574 u15 15) 31),(R Z2829 u53 53),Z4129⟩,⟨Z777,(R u101 Z1995 101),(R u121 Z3041 121),Z777⟩,⟨(R u85 Z1112 85),(R u101 Z2304 101),Z3521,(R u85 Z1112 85)⟩,⟨(R u31 Z1352 31),(R u57 Z2490 57),Z3922,(R u31 Z1352 31)⟩⟩,⟨⟨(R u79 Z331 79),(R u100 Z1750 100),Z2859,(R u79 Z331 79)⟩,⟨Z927,Z2045,(R (R (R Z3179 u58 58) u64 64) u190 190),Z927⟩,⟨Z1188,Z2356,Z3612,Z1188⟩,⟨Z1431,Z2606,(R (R Z3951 u14 14) u78 78),Z1431⟩⟩,⟨⟨Z522,(R Z1817 u97 97),Z2911,Z522⟩,⟨(R Z983 u81 81),(R Z2112 u97 97),(R Z3261 u95 95),(R Z983 u81 81)⟩,⟨Z1217,(R Z2406 u15 15),Z3747,Z1217⟩,⟨(R u85 Z1490 85),(R u100 Z2689 100),Z4039,(R u85 Z1490 85)⟩⟩,⟨⟨(R u79 Z556 79),(R u37 Z1908 37),(R u121 Z2941 121),(R u79 Z556 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2217,(R Z3316 u124 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1256 u9 9) u17 17),Z2435,Z3866,(R (R Z1256 u9 9) u17 17)⟩,⟨Z1533,Z2793,Z4068,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u31 Z1608 31),Z2839,Z4137⟩,⟨Z797,(R u101 Z2000 101),(R u57 Z3112 57),Z797⟩,⟨(R u31 (R u21 Z1140 21) 31),Z2325,Z3545,(R u31 (R u21 Z1140 21) 31)⟩,⟨(R Z1388 u95 95),Z2541,Z3930,(R Z1388 u95 95)⟩⟩,⟨⟨Z401,(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z401⟩,⟨Z941,(R u100 Z2050 100),Z3205,Z941⟩,⟨Z1195,Z2367,Z3649,Z1195⟩,⟨(R Z1442 u124 124),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3957 u14 14) u78 78),(R Z1442 u124 124)⟩⟩,⟨⟨Z541,(R u100 Z1867 100),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z541⟩,⟨(R (R (R (R Z1011 u18 18) u28 28) u52 52) u148 148),Z2164,Z3293,(R (R (R (R Z1011 u18 18) u28 28) u52 52) u148 148)⟩,⟨Z1222,Z2413,Z3767,Z1222⟩,⟨Z1501,Z2765,Z4046,Z1501⟩⟩,⟨⟨(R (R (R (R Z590 u4 4) u28 28) u44 44) u140 140),(R u101 Z1934 101),(R u121 Z2945 121),(R (R (R (R Z590 u4 4) u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2221,Z3422,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1274 121),Z2450,(R (R Z3896 u14 14) u78 78),(R u121 Z1274 121)⟩,⟨Z1544,Z2797,Z4072,Z1544⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z1648,Z2849,Z4146⟩,⟨(R u79 Z811 79),Z2020,(R u121 Z3132 121),(R u79 Z811 79)⟩,⟨(R u85 Z1158 85),Z2335,Z3551,(R u85 Z1158 85)⟩,⟨(R Z1392 u95 95),(R (R (R (R (R Z2567 u18 18) u34 34) u52 52) u58 58) u178 178),Z3936,(R Z1392 u95 95)⟩⟩,⟨⟨(R u65 Z447 65),(R u100 Z1797 100),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z447 65)⟩,⟨Z967,(R u100 Z2056 100),Z3209,Z967⟩,⟨Z1200,Z2382,Z3666,Z1200⟩,⟨(R Z1446 u124 124),Z2644,Z4018,(R Z1446 u124 124)⟩⟩,⟨⟨(R u79 Z545 79),(R u37 Z1873 37),(R u121 Z2933 121),(R u79 Z545 79)⟩,⟨Z1017,(R Z2168 u74 74),Z3300,Z1017⟩,⟨Z1226,(R u79 Z2418 79),Z3811,Z1226⟩,⟨Z1513,Z2770,Z4054,Z1513⟩⟩,⟨⟨(R Z615 u74 74),(R u37 Z1959 37),(R u121 Z2980 121),(R Z615 u74 74)⟩,⟨(R u21 Z1085 21),Z2256,Z3428,(R u21 Z1085 21)⟩,⟨Z1325,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3903,Z1325⟩,⟨(R Z1552 u78 78),Z2806,Z4116,(R Z1552 u78 78)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z1656 u95 95),(R Z2853 u117 117),Z4153⟩,⟨Z822,(R Z2034 u36 36),(R u121 Z3144 121),Z822⟩,⟨(R u85 Z1171 85),Z2346,Z3608,(R u85 Z1171 85)⟩,⟨Z1423,Z2590,(R (R Z3944 u14 14) u78 78),Z1423⟩⟩,⟨⟨(R u10 (R u2 Z474 2) 10),(R u100 Z1801 100),Z2907,(R u10 (R u2 Z474 2) 10)⟩,⟨Z972,(R u121 Z2100 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z972⟩,⟨Z1213,Z2388,Z3692,Z1213⟩,⟨(R u31 (R u21 Z1458 21) 31),(R u100 Z2679 100),Z4030,(R u31 (R u21 Z1458 21) 31)⟩⟩,⟨⟨(R u79 Z550 79),(R u101 Z1895 101),(R u121 Z2937 121),(R u79 Z550 79)⟩,⟨Z1041,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3310,Z1041⟩,⟨Z1235,Z2425,Z3823,Z1235⟩,⟨(R Z1524 u14 14),(R Z2778 u53 53),Z4058,(R Z1524 u14 14)⟩⟩,⟨⟨(R u79 Z660 79),(R u37 Z1970 37),(R u121 Z3037 121),(R u79 Z660 79)⟩,⟨(R u85 Z1107 85),(R u100 Z2264 100),Z3505,(R u85 Z1107 85)⟩,⟨(R Z1338 u74 74),Z2485,Z3911,(R Z1338 u74 74)⟩,⟨(R u31 Z1560 31),Z2823,Z4123,(R u31 Z1560 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R u31 (R Z1577 u15 15) 31),(R Z2832 u53 53),Z4131⟩,⟨Z794,(R u101 Z1996 101),Z3105,Z794⟩,⟨Z1129,(R u101 Z2310 101),Z3522,Z1129⟩,⟨(R u31 Z1358 31),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3923,(R u31 Z1358 31)⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1752 100),Z2862,(R u79 Z334 79)⟩,⟨(R (R Z930 u66 66) u81 81),Z2047,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z930 u66 66) u81 81)⟩,⟨Z1189,Z2358,Z3613,Z1189⟩,⟨Z1432,Z2613,(R (R Z3952 u14 14) u78 78),Z1432⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u15 15),(R u100 Z1853 100),(R u57 Z2923 57),(R (R (R Z533 u3 3) u9 9) u15 15)⟩,⟨(R Z985 u81 81),Z2117,(R Z3262 u95 95),(R Z985 u81 81)⟩,⟨Z1218,(R Z2408 u15 15),Z3752,Z1218⟩,⟨(R u85 Z1493 85),(R u100 Z2692 100),Z4041,(R u85 Z1493 85)⟩⟩,⟨⟨(R u79 Z557 79),(R u37 Z1913 37),(R u121 Z2942 121),(R u79 Z557 79)⟩,⟨(R u85 Z1060 85),Z2218,Z3326,(R u85 Z1060 85)⟩,⟨(R u121 Z1265 121),Z2437,Z3868,(R u121 Z1265 121)⟩,⟨Z1537,Z2794,Z4069,Z1537⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u31 Z1614 31),Z2840,Z4139⟩,⟨(R u79 Z808 79),Z2009,(R u57 Z3117 57),(R u79 Z808 79)⟩,⟨(R u21 Z1142 21),Z2329,Z3546,(R u21 Z1142 21)⟩,⟨(R Z1389 u95 95),(R (R (R (R Z2562 u34 34) u52 52) u58 58) u178 178),Z3931,(R Z1389 u95 95)⟩⟩,⟨⟨Z403,(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z403⟩,⟨Z945,Z2051,Z3206,Z945⟩,⟨Z1196,Z2369,Z3661,Z1196⟩,⟨(R Z1443 u124 124),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3959 u14 14) u78 78),(R Z1443 u124 124)⟩⟩,⟨⟨Z542,(R u100 Z1868 100),(R u121 Z2930 121),Z542⟩,⟨(R (R (R (R (R Z1013 u4 4) u18 18) u28 28) u52 52) u148 148),(R Z2165 u74 74),Z3294,(R (R (R (R (R Z1013 u4 4) u18 18) u28 28) u52 52) u148 148)⟩,⟨Z1223,(R u79 Z2415 79),Z3769,Z1223⟩,⟨Z1504,Z2766,Z4048,Z1504⟩⟩,⟨⟨(R Z612 u74 74),(R u101 Z1936 101),(R u121 Z2977 121),(R Z612 u74 74)⟩,⟨Z1076,(R u100 Z2251 100),Z3424,Z1076⟩,⟨(R u121 Z1277 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3900,(R u121 Z1277 121)⟩,⟨(R Z1547 u78 78),(R Z2802 u117 117),Z4075,(R Z1547 u78 78)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z1653 u95 95),Z2850,Z4147⟩,⟨(R u79 Z812 79),Z2025,(R u121 Z3137 121),(R u79 Z812 79)⟩,⟨(R u85 Z1159 85),Z2340,Z3557,(R u85 Z1159 85)⟩,⟨(R Z1393 u95 95),Z2574,Z3938,(R Z1393 u95 95)⟩⟩,⟨⟨(R u65 Z450 65),(R u100 Z1798 100),Z2887,(R u65 Z450 65)⟩,⟨Z969,Z2057,Z3210,Z969⟩,⟨Z1201,Z2383,Z3668,Z1201⟩,⟨(R u31 (R u21 Z1449 21) 31),Z2646,Z4019,(R u31 (R u21 Z1449 21) 31)⟩⟩,⟨⟨Z546,(R u37 Z1879 37),(R u121 Z2934 121),Z546⟩,⟨Z1027,(R Z2169 u74 74),Z3304,Z1027⟩,⟨Z1227,Z2420,Z3816,Z1227⟩,⟨Z1515,Z2771,Z4055,Z1515⟩⟩,⟨⟨Z616,(R u37 Z1960 37),(R u121 Z2981 121),Z616⟩,⟨(R u85 Z1103 85),(R u100 Z2258 100),Z3500,(R u85 Z1103 85)⟩,⟨(R Z1335 u74 74),Z2482,Z3908,(R Z1335 u74 74)⟩,⟨(R u31 Z1554 31),Z2811,Z4117,(R u31 Z1554 31)⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z1657 u95 95),(R Z2855 u117 117),Z4163⟩,⟨Z823,(R u100 Z2042 100),(R u121 Z3150 121),Z823⟩,⟨(R Z1180 u95 95),(R Z2351 u14 14),Z3609,(R Z1180 u95 95)⟩,⟨Z1425,Z2591,(R (R Z3945 u14 14) u78 78),Z1425⟩⟩,⟨⟨(R u10 Z475 10),Z1809,Z2908,(R u10 Z475 10)⟩,⟨Z980,(R u121 Z2102 121),Z3258,Z980⟩,⟨Z1214,Z2390,Z3694,Z1214⟩,⟨(R u31 (R u21 Z1462 21) 31),(R u100 Z2683 100),Z4033,(R u31 (R u21 Z1462 21) 31)⟩⟩,⟨⟨(R u79 Z551 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2938 121),(R u79 Z551 79)⟩,⟨(R u21 Z1044 21),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R Z3311 u124 124),(R u21 Z1044 21)⟩,⟨(R u57 Z1239 57),(R u79 Z2426 79),Z3824,(R u57 Z1239 57)⟩,⟨(R Z1525 u14 14),Z2790,Z4061,(R Z1525 u14 14)⟩⟩,⟨⟨(R u79 Z757 79),(R u37 Z1972 37),(R u121 Z3038 121),(R u79 Z757 79)⟩,⟨(R u85 Z1109 85),(R u100 Z2267 100),Z3506,(R u85 Z1109 85)⟩,⟨(R Z1339 u74 74),Z2486,Z3916,(R Z1339 u74 74)⟩,⟨(R u31 Z1562 31),Z2824,Z4124,(R u31 Z1562 31)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
