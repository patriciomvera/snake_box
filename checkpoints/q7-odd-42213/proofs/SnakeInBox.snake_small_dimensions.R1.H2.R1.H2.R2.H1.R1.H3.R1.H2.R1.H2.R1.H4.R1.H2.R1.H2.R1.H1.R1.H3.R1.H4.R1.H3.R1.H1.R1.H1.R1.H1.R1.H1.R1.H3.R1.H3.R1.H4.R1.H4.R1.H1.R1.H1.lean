import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2731451 : Store4 := (node (node (node (node (node (lf 57349) (lf 26391030841352) (lf 132505178579089) (lf 140203706269886)) (node (lf 92368641532036) (lf 26941055115281) (lf 123709890863261) (lf 3277139)) (node (lf 14429642899) (lf 1564735) (lf 61029808136231) (lf 1335403)) (node (lf 794657) (lf 1679555) (lf 140203773452495) (lf 136353804124246))) (node (node (lf 4630585349) (lf 483373) (lf 52232641470535) (lf 3326211)) (node (lf 11745222791) (lf 1080961229026328744) (lf 123710025162959) (lf 3211631)) (node (lf 1270064574820999186) (lf 1144019321196298414) (lf 136905372803303) (lf 136350717116456)) (node (lf 29139809902597) (lf 14832771277) (lf 141303419363561) (lf 131956831289446))) (node (node (lf 1543577607) (lf 12685025453) (lf 122060220711062) (lf 3211559)) (node (lf 5570207763) (lf 1499191) (lf 53332690051105) (lf 123154966773776)) (node (lf 8117288054694580748428) (lf 125908377182341) (lf 1958123) (lf 123157516910646)) (node (lf 125906229436549) (lf 7449731087) (lf 679987) (lf 125906229436549))) (node (node (lf 1122313) (lf 11879702695) (lf 14967070875) (lf 3277119)) (node (lf 117110136283283) (lf 136901614297269) (lf 9445746397715736690848) (lf 126454307012636)) (node (lf 14966841495) (lf 1035945575865442498) (lf 69826572574823) (lf 17047249022)) (node (lf 100617059377319) (lf 5436465169) (lf 8255283293) (lf 100617059377319)))) (node (node (node (lf 1106053) (lf 128104984289447) (lf 1080978823360118928) (lf 141303956250849)) (node (lf 112709673787525) (lf 3288670225) (lf 69825498701915) (lf 3293533)) (node (lf 14429905047) (lf 8523341879) (lf 60480052314150) (lf 17046986878)) (node (lf 15100813457) (lf 1794255) (lf 9372026984762365821102) (lf 15033262176))) (node (node (lf 9463472261) (lf 1433773) (lf 51682885648454) (lf 3277077)) (node (lf 97316510998665) (lf 3959873587) (lf 15101321423) (lf 3342703)) (node (lf 12550627475) (lf 4161142816) (lf 132506789388457) (lf 14228553780)) (node (lf 55528894275589) (lf 13758931085) (lf 141303419314353) (lf 16108052592))) (node (node (lf 4764917767) (lf 11611185293) (lf 136904298930389) (lf 3326247)) (node (lf 10403094675) (lf 34088551858198) (lf 53332622934048) (lf 131951059927056)) (node (lf 8117414157133615890572) (lf 1630279) (lf 62129722662957) (lf 15772074038)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 2039989) (lf 8412526040113556504708))) (node (node (lf 73735) (lf 12819226791) (lf 53332555816989) (lf 3293509)) (node (lf 117110136283269) (lf 136351858458792) (lf 1876069) (lf 139648446742556)) (node (lf 999903581619568790) (lf 4765294601) (lf 69826572574767) (lf 15436775526)) (node (lf 127005875314855) (lf 7583965261) (lf 884828) (lf 127005875314855)))) (node (node (node (lf 1335431) (lf 128105521225897) (lf 121510599237829) (lf 3162371)) (node (lf 95118293049477) (lf 97318524493969) (lf 69825364451415) (lf 3293535)) (node (lf 1543675913) (lf 11732696719070832541742) (lf 130857454854342) (lf 14228455464)) (node (lf 417827) (lf 1679437) (lf 62129856946225) (lf 139653010145376))) (node (node (lf 10000375941) (lf 1532067) (lf 122610110881991) (lf 3293463)) (node (lf 7674566190327676371080) (lf 29140480991253) (lf 17114587355) (lf 85771570872336)) (node (lf 144131132739452940) (lf 1613893) (lf 1117024664621465768) (lf 126455917625396)) (node (lf 95119098552453) (lf 1695823) (lf 9445818464107209818288) (lf 17047576702))) (node (node (lf 13355786375) (lf 8707709976289488437388) (lf 136354476007636) (lf 3260715)) (node (lf 1946329107) (lf 101717107859607) (lf 141302345474265) (lf 92369446043676)) (node (lf 14966595727) (lf 5839052807) (lf 7315693613) (lf 1736899)) (node (lf 30239321546759) (lf 13893165199) (lf 2039929) (lf 30239321546759))) (node (node (lf 2751602697) (lf 16040583343) (lf 6510321693) (lf 3244363)) (node (lf 5838659603) (lf 549473243359494170) (lf 59380406698052) (lf 12215148598)) (node (lf 1318945) (lf 4698177544) (lf 110621361578709332567638062) (lf 16644735096)) (node (lf 6715398561535624495238) (lf 6510223377) (lf 69827176546366) (lf 6715398561535624495238)))) (node (node (node (lf 873787397950718084) (lf 8560081976655523119240) (lf 14564368533) (lf 3252619)) (node (lf 96216999387271) (lf 132503030833321) (lf 12913288357382577635406) (lf 3244397)) (node (lf 2147663892) (lf 12819292335) (lf 1071984270166769830) (lf 126455112319016)) (node (lf 1351717) (lf 6241755205) (lf 62129789829168) (lf 136354743648356))) (node (node (lf 13221666949) (lf 3288703013) (lf 122060287959238) (lf 3195173)) (node (lf 7674638256168252833928) (lf 3557064724) (lf 17114587343) (lf 100065222246416)) (node (lf 121506572230797) (lf 1459221259950268420) (lf 909419) (lf 139650057355316)) (node (lf 125905424130181) (lf 6375989319) (lf 1007699) (lf 125905424130181))) (node (node (lf 11208417415) (lf 7449485359) (lf 6376087635) (lf 3211569)) (node (lf 3556941829) (lf 104465954168982) (lf 9445746397716005191888) (lf 14228357148)) (node (lf 12819062927) (lf 127008023109831) (lf 1080994218402152620) (lf 15436636262)) (node (lf 56628540137479) (lf 8781650092566125265038) (lf 1007707) (lf 56628540137479))) (node (node (lf 92918464454789) (lf 3288719401) (lf 123709890977949) (lf 3178833)) (node (lf 47832446984211) (lf 104466222637210) (lf 1062977070777794724) (lf 14362632278)) (node (lf 2214830097) (lf 745549) (lf 132507192058031) (lf 126458199326806)) (node (lf 1384489) (lf 123709085573265) (lf 140754603065566) (lf 1384489))))) (node (node (node (node (lf 155653) (lf 26391030824968) (lf 132506252353681) (lf 141304358969585)) (node (lf 1155085) (lf 62125695672361) (lf 121510330736797) (lf 3178845)) (node (lf 118209782145171) (lf 4228341815) (lf 60480052543558) (lf 1925283)) (node (lf 6509830161) (lf 1794253) (lf 140203773452463) (lf 139652339056726))) (node (node (lf 2483200005) (lf 483375) (lf 52232641470487) (lf 3350935)) (node (lf 13892968591) (lf 3691421747) (lf 140202833862871) (lf 3244399)) (node (lf 10537361555) (lf 4228259873) (lf 132506789404841) (lf 139649252048936)) (node (lf 55528894308389) (lf 15906513101) (lf 141303419363505) (lf 136354877866086))) (node (node (lf 2617319431) (lf 11879686285) (lf 123709622509781) (lf 3227943)) (node (lf 1812127763) (lf 30239992635415) (lf 53332689952801) (lf 125353990062096)) (node (lf 8117414157133615939732) (lf 954875284410613892) (lf 1941613) (lf 125356540198966)) (node (lf 8412526040113757855906) (lf 4058707078566841466894) (lf 67076786634802) (lf 8412526040113757855906))) (node (node (lf 1140924423) (lf 12819243183) (lf 122060556427418) (lf 3350935)) (node (lf 99516339626117) (lf 136901614297257) (lf 9445746396616225063072) (lf 10469859356)) (node (lf 14966841487) (lf 963883583311200390) (lf 62129856897103) (lf 14363033686)) (node (lf 96218610196615) (lf 62128917192783) (lf 8188166236) (lf 96218610196615)))) (node (node (node (lf 1335429) (lf 128105521160359) (lf 6107619411) (lf 141304291852528)) (node (lf 95118293082253) (lf 7583703081) (lf 53332690001999) (lf 3342685)) (node (lf 118209782145159) (lf 8523341871) (lf 131407277777095) (lf 98967321215016)) (node (lf 123705863938193) (lf 1925327) (lf 9372022478413690945710) (lf 15772418144))) (node (node (lf 10000343173) (lf 1417379) (lf 51682885648406) (lf 3293461)) (node (lf 114908697043081) (lf 3691405331) (lf 17114603743) (lf 3252619)) (node (lf 14698111123) (lf 393248) (lf 136904835899561) (lf 117659824472116)) (node (lf 88253503491431971867082756) (lf 14832738445) (lf 9445818464107210014928) (lf 16643981419))) (node (node (lf 4765048839) (lf 15906218149) (lf 123159866687700) (lf 3162411)) (node (lf 10403111059) (lf 30239925518358) (lf 53332622835744) (lf 136349106503696)) (node (lf 10805797007) (lf 5839118407) (lf 7584194637) (lf 131953610063926)) (node (lf 1368103) (lf 14027448463) (lf 1876181) (lf 1368103))) (node (node (lf 2751537159) (lf 11745419407) (lf 6241869853) (lf 3342661)) (node (lf 810733704834072708) (lf 1531963) (lf 59930162520133) (lf 11275624488)) (node (lf 999903581619568782) (lf 5436399625) (lf 69826438291535) (lf 1736811)) (node (lf 127004935774343) (lf 62128917192781) (lf 2089087) (lf 127004935774343)))) (node (node (node (lf 1597575) (lf 128105521160329) (lf 14832836821) (lf 3187075)) (node (lf 112710479093893) (lf 132503030849705) (lf 69825364418639) (lf 3318163)) (node (lf 2214780937) (lf 12819325111) (lf 130857454854310) (lf 117659019165736)) (node (lf 811043) (lf 5436448837) (lf 62129856716849) (lf 126459138850916))) (node (node (lf 11074117765) (lf 1925307) (lf 122610110881943) (lf 3195163)) (node (lf 7674638247921714299016) (lf 3557179428) (lf 140202699579599) (lf 10939924496)) (node (lf 414348759850450956) (lf 6778626117) (lf 1117024664621449384) (lf 12080472116)) (node (lf 125905692598437) (lf 5436465223) (lf 9445818464106941382832) (lf 136355548954736))) (node (node (lf 10134610055) (lf 1433647) (lf 1794139) (lf 3309867)) (node (lf 3556941843) (lf 105015642742935) (lf 123709890896033) (lf 98966515908636)) (node (lf 10403111055) (lf 6912794631) (lf 7315497005) (lf 14362894422)) (node (lf 56628540153895) (lf 16040845519) (lf 17249018041) (lf 56628540153895))) (node (node (lf 139273) (lf 16040452239) (lf 6241755165) (lf 3260747)) (node (lf 3691175943) (lf 12819341499) (lf 59380406698020) (lf 1597603)) (node (lf 2214830097) (lf 5369282568) (lf 110621361574202983892762670) (lf 17047388286)) (node (lf 8486322024707362447522) (lf 7583965201) (lf 69827176415294) (lf 8486322024707362447522)))) (node (node (node (lf 1089541) (lf 8560118005452542083208) (lf 14832804037) (lf 3260675)) (node (lf 113809185431687) (lf 132503030833297) (lf 123710025195735) (lf 3309933)) (node (lf 1476558856) (lf 140200551833775) (lf 130857387475110) (lf 11275165736)) (node (lf 29140078370853) (lf 7315497029) (lf 508967238280806448) (lf 139653278580836))) (node (node (lf 13221798021) (lf 7315267629) (lf 999917878962077846) (lf 3227941)) (node (lf 1204243) (lf 103916265447589) (lf 9371954918371161194702) (lf 13087408144)) (node (lf 103914386137229) (lf 125908377247941) (lf 876643) (lf 13087719478)) (node (lf 99517413499013) (lf 7449731143) (lf 1007667) (lf 99517413499013))) (node (node (lf 13355901063) (lf 4228243495) (lf 8255168603) (lf 3227955)) (node (lf 10182836931262867980292) (lf 101167352037526) (lf 8302034753247350751392) (lf 117658213859356)) (node (lf 14966841499) (lf 118211393151111) (lf 1080994218401956012) (lf 1597547)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 1007675) (lf 88858040197222780681601030))) (node (node (lf 79174032212100) (lf 62125695688745) (lf 121510733455517) (lf 3244369)) (node (lf 47832446984199) (lf 103916399665309) (lf 1892455) (lf 15033720928)) (node (lf 6509830173) (lf 745551) (lf 140203907735759) (lf 14362173526)) (node (lf 26940786663461) (lf 132505178595473) (lf 140754603065534) (lf 26940786663461))))) (node (node (node (node (lf 155655) (lf 92919941079177) (lf 1080987069898670284) (lf 141304358969569)) (node (lf 86321394720901) (lf 3288702993) (lf 1826911) (lf 3244381)) (node (lf 12282159239) (lf 8523341883) (lf 60480052543526) (lf 16107462768)) (node (lf 10805813393) (lf 1925325) (lf 140203773255855) (lf 125359358771296))) (node (node (lf 4630683653) (lf 876603) (lf 47834326425623) (lf 3178773)) (node (lf 927837190414786694) (lf 3959857203) (lf 15101321431) (lf 3285391)) (node (lf 12550643867) (lf 507952) (lf 136904835915945) (lf 100067638165556)) (node (lf 55528088969221) (lf 14832738501) (lf 141303419347153) (lf 139653412798566))) (node (node (lf 4764803079) (lf 15906250925) (lf 136903762043093) (lf 3260711)) (node (lf 5570224147) (lf 34638307581975) (lf 53332555735073) (lf 126453501706256)) (node (lf 8117414157133615939724) (lf 1026932878448541828) (lf 7584194661) (lf 126456051843126)) (node (lf 8412490009117514285188) (lf 14027448519) (lf 2040037) (lf 8412490009117514285188))) (node (node (lf 1140924423) (lf 11879702671) (lf 1810525) (lf 3178821)) (node (lf 117108525670533) (lf 136351858475188) (lf 6913040483) (lf 131951865233436)) (node (lf 855771900466610318) (lf 1035941177349128326) (lf 62129856897071) (lf 15034122336)) (node (lf 127005338443943) (lf 53331750412305) (lf 999532) (lf 127005338443943)))) (node (node (node (lf 1597573) (lf 128104984289445) (lf 5839151123) (lf 141304291852512)) (node (lf 112710479126669) (lf 7583703057) (lf 69825498701911) (lf 3211615)) (node (lf 963870385950048390) (lf 69823216705591) (lf 128108608413863) (lf 100066832859176)) (node (lf 303139) (lf 1794243) (lf 1974385) (lf 131956428636256))) (node (node (lf 11074084997) (lf 1925293) (lf 47834259308566) (lf 3227927)) (node (lf 114910844559501) (lf 92484965266054652776169490) (lf 140202699612375) (lf 3187075)) (node (lf 981886983818403986) (lf 1614019) (lf 136905372803241) (lf 123157382692916)) (node (lf 88255274378863047984037892) (lf 15906480269) (lf 9445818464107210014896) (lf 16644923512))) (node (node (lf 10134560903) (lf 15906349229) (lf 136354006221012) (lf 3195179)) (node (lf 84672462880915) (lf 34088551759894) (lf 53332488618016) (lf 139647641436176)) (node (lf 14966595739) (lf 6912860231) (lf 7584194605) (lf 136351656640566)) (node (lf 30239724216359) (lf 14966972615) (lf 1876149) (lf 30239724216359))) (node (node (lf 2751537157) (lf 16040452263) (lf 6510321741) (lf 3162443)) (node (lf 1237015) (lf 4228341811) (lf 59930162520101) (lf 12080021539)) (node (lf 999903581619536014) (lf 5436383241) (lf 69826438291503) (lf 1925332)) (node (lf 127005875364007) (lf 53331750395921) (lf 69826438225983) (lf 127005875364007)))) (node (node (node (lf 1335443) (lf 6789194545579406164104) (lf 14564368581) (lf 3195139)) (node (lf 918828892453707908) (lf 132503030849681) (lf 12913153249393756520526) (lf 3342691)) (node (lf 2214764553) (lf 140200551866551) (lf 1071984270166769830) (lf 123156577386536)) (node (lf 1351843) (lf 6241787981) (lf 62129722499121) (lf 15772450916))) (node (node (lf 13221601413) (lf 1053944579064430754) (lf 119311441649815) (lf 3326235)) (node (lf 7674638256168252850316) (lf 3557179412) (lf 14967038159) (lf 92368640737296)) (node (lf 86322065875085) (lf 5167947781) (lf 1925227) (lf 15772057652)) (node (lf 99517145063557) (lf 6376005711) (lf 9445818463007429755056) (lf 139654083887216))) (node (node (lf 11208351879) (lf 3288719399) (lf 6376104027) (lf 3326251)) (node (lf 1946329093) (lf 855785096552431766) (lf 141302345441489) (lf 100066027552796)) (node (lf 12819062935) (lf 56630687948871) (lf 110016382146554406048989228) (lf 15033983072)) (node (lf 56627600613383) (lf 14966972559) (lf 1153058409375531192) (lf 56627600613383))) (node (node (lf 335881) (lf 8781505959783715618958) (lf 12839366271999406604316) (lf 3293515)) (node (lf 5838659591) (lf 12685107355) (lf 55531914428452) (lf 1736739)) (node (lf 270365) (lf 5369266184) (lf 140203907735783) (lf 123159664394326)) (node (lf 8486285992611741450374) (lf 101553901350691461298487312) (lf 69826371108926) (lf 8486285992611741450374)))) (node (node (node (lf 1409359877) (lf 8560118009301034123400) (lf 990910679573102740) (lf 3293443)) (node (lf 11745239183) (lf 132503030800529) (lf 140202833862875) (lf 3342701)) (node (lf 2147663880) (lf 17114325175) (lf 132506789404901) (lf 15771959336)) (node (lf 24741763391493) (lf 7315628109) (lf 62129789599792) (lf 15435915366))) (node (node (lf 7231862348606289805445) (lf 7315234853) (lf 122060287959190) (lf 3309861)) (node (lf 1543675923) (lf 12685090997) (lf 1843297) (lf 14228258832)) (node (lf 121506572181645) (lf 117111747289221) (lf 1007723) (lf 14228570166)) (node (lf 125906229502117) (lf 5302181903) (lf 811091) (lf 125906229502117))) (node (node (lf 13356032135) (lf 7449468967) (lf 6376087579) (lf 3309875)) (node (lf 99516339626131) (lf 104465886920854) (lf 9445746397716005191840) (lf 123155772080156)) (node (lf 12819030159) (lf 127007486173319) (lf 1067481769849749676) (lf 16107724912)) (node (lf 88859811084653856798556166) (lf 6510223439) (lf 8523833435) (lf 88859811084653856798556166))) (node (node (lf 92368171745412) (lf 7583703087) (lf 123709890928845) (lf 3293521)) (node (lf 10256777044238822162438) (lf 103915996946589) (lf 61029808365607) (lf 15302156388)) (node (lf 270353) (lf 1486246157188972620) (lf 140203907735727) (lf 15772336214)) (node (lf 26940786647049) (lf 132506252353741) (lf 140754602934462) (lf 26940786647049))))) (node (node (node (node (lf 1161947396767268868) (lf 101716705222823) (lf 1008921229322190992) (lf 141304358904033)) (node (lf 95117487743109) (lf 7583703085) (lf 53332690034775) (lf 3277149)) (node (lf 14429642887) (lf 4228309039) (lf 56631426072614) (lf 16644333688)) (node (lf 15100813469) (lf 1695939) (lf 8855513644349823500462) (lf 126458870415456))) (node (node (lf 4630814725) (lf 10994736881380318609442) (lf 52232641372183) (lf 3227925)) (node (lf 1187857) (lf 3557187603) (lf 140202833862863) (lf 3309935)) (node (lf 14698127515) (lf 507936) (lf 136905372803301) (lf 13087703092)) (node (lf 55528894341157) (lf 15906480325) (lf 141303419314385) (lf 16107044971))) (node (node (lf 2617434119) (lf 12684992677) (lf 136904298930391) (lf 3309863)) (node (lf 10134659219) (lf 34088551858214) (lf 53332622934096) (lf 15771762704)) (node (lf 8117414155484147122316) (lf 1026937276495052932) (lf 62129722662989) (lf 12214689846)) (node (lf 8412526037914533249156) (lf 14966989007) (lf 2040021) (lf 8412526037914533249156))) (node (node (lf 2751537159) (lf 16040468655) (lf 6510321755) (lf 3227973)) (node (lf 117110136348821) (lf 136351858475176) (lf 13060772241828668530722) (lf 136349911810076)) (node (lf 999887088542466190) (lf 5436399685) (lf 69826572574799) (lf 15302557796)) (node (lf 100616656707719) (lf 6510223437) (lf 999516) (lf 100616656707719)))) (node (node (node (lf 1204359) (lf 128104447385737) (lf 1522266157846519826) (lf 141303889133792)) (node (lf 112711552868493) (lf 91882494582086001678942224) (lf 69825498701903) (lf 3277151)) (node (lf 2214780949) (lf 69823216672815) (lf 131407143297191) (lf 13087604776)) (node (lf 319523) (lf 1053962173398220994) (lf 62129856946257) (lf 136354475212896))) (node (node (lf 13221568645) (lf 1925295) (lf 51682885550102) (lf 3277079)) (node (lf 6493974569610265067656) (lf 1482805) (lf 14967070935) (lf 3219847)) (node (lf 1286173) (lf 1630403) (lf 1117020816129425576) (lf 125356405981236)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 8892402629997261095088) (lf 17046683755))) (node (node (lf 11208302727) (lf 15906218125) (lf 136354476007638) (lf 3244331)) (node (lf 1220629) (lf 105015777091735) (lf 141302345490641) (lf 10940022812)) (node (lf 14966595735) (lf 6912925767) (lf 7315693645) (lf 139650191573046)) (node (lf 56628003282983) (lf 16040714439) (lf 1745077) (lf 56628003282983))) (node (node (lf 73733) (lf 12819226767) (lf 53332555702301) (lf 3195211)) (node (lf 3691175955) (lf 8254906427) (lf 59930162274341) (lf 12080930868)) (node (lf 999903581216882830) (lf 5369282628) (lf 110620845065368920025317422) (lf 16107864176)) (node (lf 127005875298439) (lf 7584096337) (lf 69827176546398) (lf 127005875298439)))) (node (node (node (lf 1597587) (lf 8560118009301034123428) (lf 119311307415701) (lf 3227907)) (node (lf 9731956871) (lf 97318390276241) (lf 12913288357932669026382) (lf 3178861)) (node (lf 17593662603272) (lf 17114325179) (lf 127558852591782) (lf 125355600674856)) (node (lf 1368227) (lf 7315529805) (lf 62129789829200) (lf 131956697071716))) (node (node (lf 11074183301) (lf 1417261) (lf 122609976533143) (lf 3178789)) (node (lf 7674638256168252850312) (lf 29140413874196) (lf 17114587351) (lf 98965710602256)) (node (lf 103914386186381) (lf 6778560517) (lf 893035) (lf 131953475846196)) (node (lf 125906229469349) (lf 7449747535) (lf 1007715) (lf 139654620758136))) (node (node (lf 13355835527) (lf 4228259887) (lf 6241869907) (lf 3178801)) (node (lf 3557007381) (lf 104465954168998) (lf 141302345375905) (lf 13087506460)) (node (lf 14966546583) (lf 56630687883271) (lf 132507057627309) (lf 15302418532)) (node (lf 56628540203047) (lf 16040714383) (lf 1040507) (lf 56628540203047))) (node (node (lf 92918464454791) (lf 1450033) (lf 123709890978005) (lf 3342667)) (node (lf 5838921751) (lf 12819325083) (lf 59380406452260) (lf 1736867)) (node (lf 6509830173) (lf 647245) (lf 132507192058063) (lf 125358687682646)) (node (lf 8486322024707295297670) (lf 132506252353743) (lf 141304358887615) (lf 8486322024707295297670)))) (node (node (node (lf 2483101701) (lf 8560118009301034107016) (lf 1761367) (lf 3318163)) (node (lf 13892722831) (lf 797232803100295312) (lf 15101321435) (lf 3162479)) (node (lf 2147647496) (lf 17114325167) (lf 128108608659625) (lf 131952670539816)) (node (lf 55528357437477) (lf 14027432133) (lf 62129655382064) (lf 15772467302))) (node (node (lf 1105927) (lf 11879686309) (lf 118761685827734) (lf 3326245)) (node (lf 3422724115) (lf 846777897163456660) (lf 53332690051153) (lf 117657408552976)) (node (lf 6936696433977169445004) (lf 125907840311429) (lf 1941739) (lf 117659958689846)) (node (lf 125905692565637) (lf 7449862223) (lf 811059) (lf 125905692565637))) (node (node (lf 7305658333200028598407) (lf 7449600047) (lf 14967087323) (lf 3211583)) (node (lf 117108525670547) (lf 101717107974313) (lf 9445746397716005126304) (lf 125354795368476)) (node (lf 14966513807) (lf 127008023044231) (lf 1957999) (lf 16644595832)) (node (lf 88859811120685952352403462) (lf 7583965263) (lf 8523833403) (lf 88859811120685952352403462))) (node (node (lf 92368641532038) (lf 3288703017) (lf 123709890928797) (lf 3227987)) (node (lf 12282159251) (lf 103916332548268) (lf 56631493189671) (lf 15436374118)) (node (lf 6509830161) (lf 1695949) (lf 132507191861423) (lf 131955757547606)) (node (lf 22542538801160) (lf 123709085556881) (lf 1153061708313116862) (lf 22542538801160))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xafa3dcc34f0851 0x6ee07181bb05fa 0x1eee07181b5057d 0x17ca3dec5d70be5) (w 0x16c1ec47bf8b72 0x98c13384a902da 0x1f06259843884cf 0xb1a3e1c46d0991)) (q (w 0x6b4113830f039a 0x184c30c86370c9e 0x1f1600386110c2e 0x17c23e3c0f70231) (w 0x16ec16447c98ac2 0x1f362e0842a8f97 0x4fa3e7c2a30591 0xad23e8c12301ba))) (q (q (w 0x1a9432247d381ae 0x1f5627285028c8b 0x10f23ebc6af0cdd 0x1f663958739096e) (w 0xb623edc31d05a9 0x129421e47dd863a 0x1f862dc85ee8fbf 0xc242f947e38852)) (q (w 0x1f9e0f5805e8fcb 0x1a34319c6af0c65 0x1fae15182b68fd3 0x19d230fc61f0c61) (w 0x89c1be86530d26 0xef41e087e28c63 0xf0618082d8877b 0x195611386230ca9)))) (q (q (q (w 0x18b23f1c5bf09e9 0x8fc11a462d8d56 0x1c1c3af80188fdb 0x1fbe18a82348ebf) (w 0x89a3f8c5dd0be5 0xf3c2c546538ca6 0x1fd63df842a8fe7 0x1fde0cb82db0de1)) (q (w 0x68c3fcc2a30565 0x1ff62eb85e68ff7 0x12ea3ffc1a30565 0x5941e6846188c2) (w 0x170415a44bb82da 0xdf43eb86a09003 0x185a402c56f1007 0x201e003864f0d56))) (q (q (w 0x10a2404c5b709e5 0xc24194480b891a 0x203e15182c6901b 0xc82408c1a309e9) (w 0xc860b6816705ee 0x178a310c6230c41 0xc2440746238bae 0x20561f784ca9027)) (q (w 0x132240bc4b70bf1 0xfbc26648198302 0xe3a40ec1811037 0x16cc2d683c50aae) (w 0x9142d54557865e 0x171c3b1481f8b66 0x157240bc8171043 0xd8a2aec5ab103e))))) (q (q (q (q (w 0xcbc2fc881f879a 0x205c287841f00ba 0xfbc1b948178a1e 0x3dc217482380ea) (w 0x209e2a685e4904b 0xcaa414c5910bc9 0x9dc195482b8516 0x1d41b9482d8b5a)) (q (w 0x20c62a185e4905f 0x20b6415876f105a 0x1c440f488130e79 0x14340e58181105a) (w 0x472416c5d70a1e 0x20b4394483381da 0x171c3b985c70b92 0x604406482d902e))) (q (q (w 0x186430b8006901b 0x18660c0811e8c2f 0xdc241ac12502d1 0x1954354483780ea) (w 0x20ee1cd85e29073 0xad2403c807044d 0x193c113483d8b76 0x20fe2db84f08c9f)) (q (w 0x8d2338c67106f9 0x179a17dc2fd05f6 0x49c23148418b72 0x10f2422c4b11087) (w 0x61405c484781da 0xbe609282f89093 0x212e03a80730d69 0x17ca426c2e105b1)))) (q (q (q (w 0x1844003484f8b76 0x60408e46118c26 0x214603a811e8c27 0x10b2429c1770991) (w 0x3b4217485581ee 0x216618e860090af 0x3cc08e485b890a 0x208e1a4882290bb)) (q (w 0x20e21b1c32f06c5 0x17cc12f856f060a 0x1bc08f48398bde 0x218615182ca90bf) (w 0x522431c1a303fd 0x164c2654865830a 0x10b42e082ca8b27 0x21a603a811c90cf))) (q (q (w 0x219a435c5c50ecd 0x208c388486d81ee 0x72c436873d03d2 0x174c16c48238692) (w 0x21be06c811e8ba7 0x1dcc3de83010ba5 0x10bc076876f0c06 0x1dbc3018773091a)) (q (w 0xd24436873d1046 0x1d9a2e9c82d0396 0x72c03a85c510c6 0x203a411c5c90e52) (w 0x1dcc25b86010602 0x7a439e88130ec6 0x1ca42e988230e22 0x174e2e4850f0396)))))) (q (q (q (q (q (w 0x2d2409c1230285 0x16ec2f348238116 0x2d2438c2b5105b 0xd0420e48738536) (w 0x21de03a886290eb 0x37c43cc1230199 0x21f618b860090f7 0x50a2e9c5c70ba5)) (q (w 0x3240b3487f824e 0x22062a285e28193 0x10de1978437103d 0x1f5e1be87d70d19) (w 0xbd417f44998932 0x207e1f884cc85eb 0x1ca2441c28d0655 0x175c3f248858b8e))) (q (q (w 0x17e2443c48d0fcb 0x128c2fc48898956 0x22362e387729117 0xcc420e4817902e) (w 0x22461e284da911f 0x1d92449c1750655 0x223430288958b8e 0x16b240bc5d3102e)) (q (w 0x8021d1c5b30746 0x16f4281489780ea 0xfcc1b94899885a 0x2276051816a9137) (w 0x17ba44fc09d016d 0x22c0a448a18ac2 0x22962c182349147 0x10e2453c4a10871)))) (q (q (q (w 0x12ac2fe48a98936 0x22b627285049157 0x22be02d805d05b5 0x18c2458c3cf0b11) (w 0x141a459c56b0ada 0x16dc28148b58b7a 0x22e62eb85ee916f 0x138245dc3f709c1)) (q (w 0x120427148bd894a 0x126c23c84dc917f 0x230e2a285e49183 0xb6a462c55f0bf1) (w 0xb6a286c43f0a1a 0x1072463c1cb01da 0x14842ea48c988ca 0xfcc1ba48cb8c12))) (q (q (w 0x233e04e8274919b 0x10b2468c3490a2d 0xd3c21748b5916a 0x23561a4850691a7) (w 0xafa46bc4430879 0x1da246cc02b005a 0x10b246dc76f0ac2 0x98c3f648dd869e)) (q (w 0x237e02885168fdb 0xb6a310c621000d 0x7bc16d48e1809e 0x23961a7850891c7) (w 0x1fba473c09d02d9 0x9b416b431b8636 0x23a6251843c8fdf 0x23ae0e5830105a9))))) (q (q (q (q (w 0x1802476c5610b31 0xa2436448ef8abe 0xfcc2cf48f18516 0x23ce20180b887e7) (w 0xd3c47ac4e50a0d 0x23e62eb85f091ef 0xb2447dc3010bf9 0xc5c2fe48fd8b76)) (q (w 0x9240e248ff846a 0x7ca019c1950066 0x15042c541c5832e 0x9262a0858683e7) (w 0xd921b0c32f06c1 0xcb41a14365865e 0xd1619683448687 0x7c21a3c32d068d))) (q (q (w 0x65c0fb41f1832e 0x7d60cb81f483ef 0x156a2c3c5410b11 0x14fc2ac455b8a7e) (w 0x71e0ca81c68ab3 0x70a0e4c1950391 0x15043f941c3832a 0x162e0ca87ec8b13)) (q (w 0x15523f6c5411161 0x63c0ed45558a6e 0x77e0c781de83b7 0xab20eec18f03b9) (w 0x6340d542ad8322 0x15c629c85708357 0x15ba2b9c5390ae5 0x14ec273456f8a72)))) (q (q (q (w 0x6b60c681ac89cf 0xef22abc22d0aad 0x14e445943bd8926 0x99613282668fe7) (w 0x1a133c18d0f89 0x1854003461d8c3a 0x1e30d80068c2b 0x89a30dc64b044d)) (q (w 0x1944113464b8c9a 0x193632d82ac844f 0xdf2156c65d0559 0x19bc1be46518cda) (w 0x1976339837c8cb7 0xdf2336c67506f9 0x19fc207437d8cee 0x103e340840e8cdf))) (q (q (w 0x1a7a273c69509cd 0x1ab430d46738d5a 0x194635686508c37 0x185231cc6af0c71) (w 0x1abc32546158d5e 0x196e357865a8c97 0x18ea313c6ab0c4d 0x1aac321463b8d56)) (q (w 0x199e35586668c87 0x19ba326c6ab0c99 0x1a94003466f8d56 0x89e3528226800f) (w 0x18aa32ec6a50cb9 0x1a4c334462b8d26 0x19d6349867c8cd3 0x1a4233bc6930d11))))))) (q (q (q (q (q (q (w 0x1a4c30e467d8d26 0x19b6349866c8c3b 0x18d231fc6630c7d 0x198c32446358cc6) (w 0xe1e1c380188c93 0x62196c32d0031 0xcbc00c46638eb6 0xe061c08018865f)) (q (w 0x621c6c38d0031 0x1d5c00c467f8e1e 0x1a263a880188d03 0x62348c7610031) (w 0x1d4c00c46938eba 0x1a7e39d80188d2b 0x62352c7590031 0x1c9c00c46ab8eaa))) (q (q (w 0x1abe35d80188d5b 0xe3a00cc6d70031 0x1bcc1c74017802e 0x36006838e8d77) (w 0x1aea009c013071d 0x1c04331438f8e06 0x64e0c984e68cc7 0x1a02273c6eb0cfd)) (q (w 0x1bdc344467f8dfa 0x1a2638486908d03 0x1a52348c7050d25 0x1bc434f46938df2) (w 0x1a7e37f86a48d2b 0x1ab2352c6fb0d55 0x1acc35746ab8dde 0x6636780188d5b)))) (q (q (q (w 0x1abe0d187e30565 0x1ace15382a5100d 0x1aee15c82b50342 0x3400980170ebd) (w 0x7a428b46d78f5a 0x127425380128de7 0x1bfe15182b48df3 0xa341f9c54507e5)) (q (w 0x8ec1cd86308e1f 0x1c9e27984f50a6e 0x185a39dc34f0e61 0x10ac217840d06a2) (w 0x1cdc2b087308ea3 0x1d5614683288ea7 0x1d5e25383f709b1 0x86c16b83150b15))) (q (q (w 0x162e0f48523043a 0x15d43acc1e90a25 0x230c2dd87fe8eb7 0x1d861f783748ebb) (w 0x1f160e781d5100d 0x1fc2403c0ef0c2d 0xfac1be47f18912 0x37434043e387c6)) (q (w 0x22c6061812087d7 0x3f2459c0d5023d 0x332317c0070c5e 0x37409189018202) (w 0x241615582c89207 0x13ac2e1490781de 0x242e24484c89213 0xb22486c4b70bf9))))) (q (q (q (q (w 0x12dc300490f8b82 0x18a600386289223 0x10e2485c4691215 0x74c2834913896e) (w 0x12d425786d6922b 0x2466068861c922f 0x246e27285610a05 0xb2a48ec0850171)) (q (w 0x4c344491f83a2 0x2ba490c7b1001a 0x249604b89238116 0x1a22403c0f3100d) (w 0x151427849278216 0x14dc29e85e49253 0x24b62eb88c29257 0x54c09f492f8ece))) (q (q (w 0x24ce2a285e89263 0xa2c49ac1810655 0xea401a8344926f 0x24e629e85e2806b) (w 0x179a49dc2a90b85 0x41c3af493d8bb6 0x9642f8493f8202 0x11c0ff494184ae)) (q (w 0xdca4a1c067023a 0x194433c49458692 0x233e18c88ce928f 0xc742fe494983da) (w 0x2536012811e9297 0xb324a7c53b09e5 0x7fa4a8c25704aa 0x14dc49c4953834a)))) (q (q (q (w 0x63c0c681fe9273 0x25562a885e8831f 0x178a0c7c075031d 0x255e2a78393107e) (w 0x24e431885d90bcd 0x24f42668957076a 0x6044aa8279031e 0x18a631480da831f)) (q (w 0x141a0c7c18f1031 0x95445649558092 0x1394279495984b2 0xee41df850292b7) (w 0x257e314885092bb 0x25524a6c06d1299 0xc744864955808e 0x258627284f0921b))) (q (q (w 0x13da4b1c3dd0ce1 0x17ba4b2c399073a 0xdd24b3c53d0a72 0x177c2f949698732) (w 0x13944aa496b860a 0x132c1db85ee92db 0x14dc4a7496f891e 0x25c62a885e4929f)) (q (w 0x1bd24b9c305064d 0x13bc1ba46f58b9e 0x178427685c292eb 0x20fe41f85e492ef) (w 0x1daa4bcc3dd06e5 0xdcc1ee86510b9e 0x36c31486250092 0x60408e811f017a)))))) (q (q (q (q (q (w 0x11b415781fd034a 0x7f623886f508ce 0xcb2312c0bd0c51 0x187c07e497b8076) (w 0x13d427281df0c8e 0xc036894d03fe 0xc31288508007 0x250c23886f5055e)) (q (w 0xe0c088690302 0xc9a30fc0ef12bd 0x187c03681ff058a 0x9e44a1800310d2) (w 0x11c437a82af0302 0xdd2001c18f03fa 0x20244b8418f87e2 0x173c3b341fd8aa2))) (q (q (w 0x8c0ff40038006 0x5c009867e8c3f 0x8ec2f44943801a 0x18042ba860e929b) (w 0x1b4101495f8bfa 0xc195497d834a 0x6544bd40038302 0x25ee08482dc832b)) (q (w 0x17c24bfc6a30add 0x15ec2fc49818bbe 0x27c1fd80b49307 0x261e083867e930b) (w 0x15524c4c1cb05b9 0x15ba4c5c66d0d36 0x9fc329498d8d52 0xc2c194498f84f2)))) (q (q (q (w 0x3400986929323 0xc424c9c77d002e 0xc6c2fe49958cc2 0x26664b58630932f) (w 0x10ea4cdc33706e1 0x267e076899d8692 0x19b24d0c5750bf1 0x19c24d1c48f0912)) (q (w 0x24824d2c48f0912 0x1dca490c7b1002e 0x4243ee49a7896e 0x26ae1e786009353) (w 0x13221f6c3ed0999 0xfc426549ad88e2 0x15042fc87b0935f 0x26ce1a484409363))) (q (q (w 0xd7c21f49b581da 0x39c0748018936f 0x26ee14a80b49373 0x178a4dec0e1065d) (w 0x3844dc49bf8bb2 0x17e413882489373 0x2340a449c18bfa 0xa5404e80b49387)) (q (w 0x271e04b80ae938b 0x63a4e4c3c90b0d 0xee4265418f80e6 0x18fc0d549cb86de) (w 0x272e1ee89ca939b 0x13c24e7c9590651 0xd124e8c3330a9e 0x13944ae43a7874e))))) (q (q (q (q (w 0x27564ae84ca93a7 0x275e18381d7058d 0x201c4ecc1d90595 0x276e329864f0c3a) (w 0x27761db83b30a05 0x1a842b849d593aa 0x2dc01480b493bf 0x148c2ba85ae8053)) (q (w 0x278e142832a93c3 0x19fa4f2c4ad0871 0x8f40d549e78202 0x1d6e291875a8357) (w 0x17ac28888170a25 0x142c1e78364902f 0x10de02d84368a17 0x165a4f4c17f135d))) (q (q (w 0x9bc05249eb8ac2 0xe2424f816902ce 0x27b62b088b884df 0xc41d5813d0129) (w 0xc605880b70486 0x20fa04ac5450b31 0x13c46f413d8a8a 0xeae30185d48487)) (q (w 0x237e2b1834d0a05 0x144a4f7c08b0171 0x1fba2e9c5110ba6 0x41427347ef84e2) (w 0x72c47b49f181fe 0x27d602c81f493e7 0x1d4407880f50c41 0xf0a4fbc67106fa)))) (q (q (q (w 0x159c1a583bd877a 0x27e627289288787 0x226a466c0731199 0x42c21f49fb80e6) (w 0x53c0ab814093fb 0x119c24384c8829f 0x27fe236881a82af 0x4624a6c94d0655)) (q (w 0x35c08c4a0182ea 0x28160c081189407 0x136a414c8290be1 0x100c26f4a078312) (w 0x282e20083ae9413 0x2242506c0a302d9 0x129c2ff48918942 0x12a45064a0f8af6))) (q (q (w 0x284625585fe941b 0x284e2bd84b90bfd 0x138250ac6071155 0x111c3ef4a1787f2) (w 0x286e0c084cc9433 0x138250ec3090be1 0x16c21e4a1f8312 0xa7410c4a218872)) (q (w 0xc243e44a2380c2 0x289e0838440944b 0x1372514c059087d 0xc241644a2b830e) (w 0x2892517c2a3145b 0x1cc08e4a258bae 0x99613280b69463 0x47a519c175064d)))))))) (q (q (q (q (q (q (q (w 0x128c26c407180e2 0x28de0bc832a946b 0xc922adc24f0ab5 0x12742314a398612) (w 0x12040c384da9477 0x28fe07b8a2e947b 0x167250fc4ab143d 0x3b41644a418516)) (q (w 0x100404680b89487 0x291e03a8612948b 0x10e2524c4850995 0x7a410d4a4b86ca) (w 0x293e18e82dc949b 0x15c2528c3010649 0x157c42c4a5384ba 0x295e02e836494ab))) (q (q (w 0xb6a52cc2890405 0x190c0ef4a5b83d2 0x3400b868094bb 0xbe252fc76d0026) (w 0x8d417d82f9862e 0x1f9a530c29b052a 0x5023f3c35f012e 0xdf2531c481011a)) (q (w 0x1462532c39d08aa 0xc3c31845198aea 0x9740ed430f861a 0xdba533c5030a0e) (w 0x152c1f485e30732 0xdcc08984ca94d3 0x38607080cc8227 0x4b2064c0c70191)))) (q (q (q (w 0x1f34164412d85ee 0x1acc15a42f781ee 0x4b609681668d67 0x1e40d882970431) (w 0x29b628f86f294d7 0x18ec07d891f0359 0x29be329864f0c3a 0x922538c23d0bd1)) (q (w 0xaca124c27307ae 0x12c2164a7194e2 0x1fd2539c0fb0596 0xaca3fac309091a) (w 0x13ca0c6c18d0322 0x11943fe41918a8a 0x19ce339857094eb 0xb9a3f0c7e10855))) (q (q (w 0x1dc3f342e783f2 0x29de1cd836e8fcf 0x17fa207c65d081d 0x167232ec55f090a) (w 0x12342f74a7987de 0x181c2fe4a7b8bae 0x144c1e7836294fb 0x1bd40c686ec94ff)) (q (w 0x1bb62af8596831b 0x205a37aca7f0de5 0xc044554a818aea 0x223e067888e9507) (w 0x2062542c3c709c5 0x16e44054a87891a 0x2a02544c96f0766 0x172c01a4a818a42))))) (q (q (q (q (w 0x2a2e0a48035883a 0x1d5a1d6c3ad0ab5 0x41c3f3455b8c0e 0x1f9e0c58a628eaf) (w 0x7f2531c53714c9 0x124c1e141fd8472 0x1fc00480808787 0x2061ca895680ff)) (q (w 0x20421e1c3df0785 0x35448c481189ca 0x6a415b4919831a 0x75403381fe92af) (w 0x28263038a0894cb 0x10b2546c1d30595 0xd3c547c40d01e2 0x2a4e22684dc9523))) (q (q (w 0x139454ac34f0a05 0x2a6607b811a952f 0x76a4a1c7951285 0x3c42154a9b8086) (w 0x196c3468496953b 0x13c2550c7af153f 0x151e2de83330a8e 0xb2a074c0e91379)) (q (w 0x17a4dec0f90556 0x15fe139857f06c2 0x230a551c5830c01 0x9d2404c5451012) (w 0x15044524aa58abe 0x2a1426e48a58a36 0x2a9e2518440950b 0x2aa61fe848109bd)))) (q (q (q (w 0x22724f1c17d13c5 0x17421d489d863e 0x12442f74aab80b2 0x1f2c2f84aad8bba) (w 0x12442498630955f 0xfe40064ab1831a 0x63441c4ab387fe 0x1fce0c687f29073)) (q (w 0x1f1235dc18d0d75 0x63439347c5831a 0x18460c686108e4f 0x1852003c18d000d) (w 0x6343104615831a 0x185e0c686168c43 0x194a30ec18d0c39 0x63432a4653831a))) (q (q (w 0x193e0c6864e8cab 0x192a30dc18d0c35 0x634113464b831a 0x1d460c68750844f) (w 0x2662317c18d0c5d 0x6343184999831a 0x263e0c6898e8c63 0x1892314c18d0c51)) (q (w 0x6344034625831a 0x276e0c689da900f 0xc3a4fbc18d13ed 0x634359430f831a) (w 0x6360c68a6e8d67 0x139a537c3dd0c61 0x191c0ee4ab581be 0x18743294ab78c3a)))))) (q (q (q (q (q (w 0x2aee1a985069573 0xd442b786170d45 0x2af63dc880b0776 0x2afe0f4851f0a25) (w 0x2b060d6861d0c79 0x2b0e327864303b5 0x1a92562c48d0991 0x1e2c00b800d0026)) (q (w 0x2b26310837c958f 0x14124d6c17b1359 0x522565c2cb0b7e 0xada0a3c147029a) (w 0x153c318414d8346 0x179c2f485db0bb2 0x8740168216959b 0x2b4606b86d8959f))) (q (q (w 0x936127824d0291 0x93e328868308e9 0xacc15a80231581 0x6fe0df84f895a7) (w 0x124c56ac34b0851 0x2656113899495af 0x145a56cc1a70565 0x19c256dc1eb06be)) (q (w 0x15ba56ec48b090e 0xc6c3004adf84b2 0xa8c07b82c895c3 0x2b960f4851a95c7) (w 0x144a573c1cb0a35 0x68c1014ae98a3a 0x144c02e851095d7 0x22bc28d4aed8a82)))) (q (q (q (w 0x289a577c54103de 0x175c3e44af186be 0x2bd62b0809495e7 0x2bde26f84650bcd) (w 0x80257cc54d0c61 0x27d416c4afb83a6 0x225c38e49f585ae 0x144c0e581e915fb)) (q (w 0xd2442b4aff8a82 0x2c0628d885785ba 0x1db2581c0f90855 0x9dc57f4b058b9e) (w 0x144c1178aed03e2 0x150442d4aff8a82 0x2c1e0e5889690b7 0x1cd2584c4430ed9))) (q (q (w 0x80c0d18b0b960a 0x1e5438e827700ea 0x8b41508aff0a3a 0x173c39a4aff845e) (w 0x2c3e23f84de961b 0x1d62588c2770651 0x294430047598a82 0x1ec2589c2770a82)) (q (w 0x2c4e13b8b131472 0x3dc58ac90f10a9 0x2c6630087b0962f 0x2c6e2a083010612) (w 0x1d2258ec44706c5 0x84452d8b130212 0x2bfc58987490eb2 0x2c7c5778362963f))))) (q (q (q (q (w 0x7a43ac851b0422 0xe2c2a08b130e92 0x296c57f4aef95fe 0x2c4c07b87489627) (w 0x121457f8211085e 0x1df457784370692 0x150402e851306be 0x2c7e13b8a389627)) (q (w 0x2bbc58f84b70f61 0x1d64108850c9643 0xd8c2188b210e92 0x2bfc1c584371626) (w 0x1504572443195de 0x229458f87b0886f 0x1d241198703045a 0x1442119caff086e))) (q (q (w 0x2bfc2a082330412 0x16dc54a42338862 0x2262218c5610f92 0x8cc3cf8561069e) (w 0x1c0e2e5876c8a1b 0x22961a689dd06dd 0x2b9618489110f61 0x2bbe2a084a30c01)) (q (w 0x1ec451c897b0e91 0xc040c0878b15de 0x2bfe13b83250656 0x3d445685491585) (w 0x1ea4286856111da 0xcac0be86c7053a 0x14d418283090616 0x8cc3cf81f904ee)))) (q (q (q (w 0x152625586008a1b 0x1504180850d0f62 0x1e2a286c277064a 0x1df428688ed926a) (w 0x9dc381879515fe 0x2bfe16f82d68a1b 0x2b962a0830115c9 0x1db2589c5411115)) (q (w 0x172439a4b218b8e 0xa9415387c49647 0x2c9e24684ca964b 0x1e541fa84e513b9) (w 0xe4c30b84f90cf6 0x7540cc80270662 0x20bc100820306e2 0x9dc29f80751522))) (q (q (w 0x19ee119879f069e 0x1e2c33d8b090ef9 0x2ca65108a4a9613 0x2cae119838b094a) (w 0x1df21a1c5cb0685 0x1e2c5848b2b0cf6 0xa7c05382a10b1a 0x143438e822f045a)) (q (w 0x2f4011862e8cf7 0x80c08e811f03aa 0x60403a8afb0402 0x8cc3cf871d083e) (w 0x2c2613b867b0a1a 0x47c101802313ed 0x15ac0c080750f86 0x1ee42dc840b0bde))))))) (q (q (q (q (q (q (w 0x19ec584877d091a 0x8cc3cf82770a6a 0xb7233dc50d0e3a 0x474584c30101da) (w 0x9dc0c080750652 0x16aa595c50d0e3a 0x14fc2a084030c0e 0x1d240e98896965b)) (q (w 0x1e7c38e82771656 0x1ec4596878b0466 0x143414f82a10cf6 0x22d214fc22f045a) (w 0x17ea286c35701f6 0x604194467b8a82 0x9dc33d83011657 0x2cb624288148cf7))) (q (q (w 0xc043d485410c02 0x19ec2d481811622 0x18ec32745a9853e 0xc042a085488cf7) (w 0x1e2c13b83251623 0xc7445545a98b52 0x2cbe1808a109157 0x149c3ca827715d5)) (q (w 0x8b4150871d00ea 0x8b6591829f045e 0x14ac3ca827715e9 0xa7c116852d0f52) (w 0x8cc3cf85a90f62 0xa860848440845b 0x25ea293c0750405 0x664293452b8602)))) (q (q (q (w 0x2c8e10882e895eb 0x9dc5918a5105ad 0x8b614f822d160a 0x1ec41168b1f0e91) (w 0x1744fe422d8b52 0x28a20e2c1f5038a 0xb4c0fb429f80ba 0x2bbc22188e91556)) (q (w 0x8b4119822f0946 0x1e52169c27711da 0x72c47b85a98b96 0x23b6119879f045a) (w 0x10e2169c2d30efa 0xe2c0f38365094a 0x8cc1168443038a 0xa7c0fb41c5845e))) (q (q (w 0x8b41178443038a 0x716476877d0466 0xa74203860d0b55 0x1e5445685610f52) (w 0xe142a082090b96 0x8b40e5853f0716 0x8cc3cf81c50ba2 0x9dc57e82d30f62)) (q (w 0x1aa20e2c22d0396 0x7143b642098caa 0x8b61a7877c838b 0x1eb2119c5650c61) (w 0x17920e2c1c51642 0x44c217429f8bae 0x17d2169c3ef069e 0x191a2d5c48d0612))))) (q (q (q (q (w 0x2a523d6ca670c3a 0xd92476c7b90b7a 0x68c0c849fd80ae 0x94314419189ca) (w 0x2c4c11683729453 0xe14363840700e6 0x276a116c3db0716 0x101e06c838581a6)) (q (w 0x170a528c43b0ef9 0x34c153811b018a 0x3161ba83370c2e 0x6ae27a81ab09e1) (w 0xaca555c0d31591 0xaa41634afd854a 0x123c2b585ee960b 0x2c7e18086009627))) (q (q (w 0x1214591c541064e 0x12f43068b318996 0x1892599cb210302 0xf6c5994625804a) (w 0x71429f85410b5e 0x27a41474b338f52 0x2c8c32d84850cb2 0x27444ea8acd08ce)) (q (w 0x14a43ca84e503fa 0x95c3d4853503f2 0x2b360c0832b064e 0x2442591c1811661) (w 0xce2488c3010a82 0x3d41b886210cd6 0xf9c488877d069e 0x47408f80bd1646)))) (q (q (q (w 0x14bc03a84e910de 0x6041938acd0e3a 0x2ccc5858b2109f6 0x244659084bd0c1a) (w 0x72c572880f1615 0x2bb4289874906c6 0x150429187590a22 0xd244174acd8716)) (q (w 0x15042d7851107b6 0x2652576c1c50a7e 0xb14159827f054a 0x68c195832704aa) (w 0x1d408e853510c6 0x72c4a986289647 0xc7442d8b01135a 0xc07b80f50e92))) (q (q (w 0x14743ca8b230e6a 0x47408f80bd15da 0x1e7c566871d00ea 0x60430685eb1222) (w 0x2c843d48541097a 0xd241a78a508e6b 0x294190485b86e6 0x1d2407b877d15b6)) (q (w 0x3b442d879f0eb2 0x1b1c039817d023a 0x133c26b84d50806 0x8bc2a085af07b6) (w 0x181c0e2853f0716 0x4744b680c4814b 0x192c32c828f00e6 0x25cc19589410c9e)))))) (q (q (q (q (q (w 0x17942a884e50a6a 0x110c26d40c58bae 0x454359422f894a 0xdcc2b6806f00d2) (w 0x8bc3be834f152e 0x119429a80c502e2 0x175c2f285510ffa 0x25b430e43218eda)) (q (w 0x1cc08e886f0717 0x19d42e183f5054e 0x2504318865308ae 0x139429a89730656) (w 0x133e2eb85e50aa2 0x1df422a84570f71 0x5c40ba822f049e 0x1db419089dd099e))) (q (q (w 0x1e2c29a87fd08ca 0x2ae2190c4e513a2 0x11fc11741fd83fa 0x102c248842888af) (w 0x2c2a26bc34f099f 0x14a43cf87950642 0x7e405285a70a46 0x1ea43c586070f62)) (q (w 0xa240be832a814b 0x169e20186c70643 0x18ba3acc61b0d2d 0x1c0c297485b854e) (w 0x169c2d78b2109f6 0x1ea40e2878b0e3a 0x263a381c53f0a82 0x21bc19580470c3a)))) (q (q (q (w 0x47405e853510c6 0xcaa488c075023e 0x9fc1014953931e 0x24445854a51833e) (w 0x1e7c28e879512e6 0x1ea40e285a70b5e 0x1df2488c53f0a82 0x250411787bd1562)) (q (w 0x11943b682a50646 0x1ff4159820312ca 0x29442eb85350346 0x2444585817100ea) (w 0x16bc3cf851d0f2a 0x169c29f8541038a 0xfd2488c78b0f52 0x1c0c4884947928e))) (q (q (w 0x181c3d880a50e3a 0x2963d487350f16 0x23d2381c0ff10f5 0x1b1a39ac1d506ae) (w 0x6040be878b0806 0x15042d385b08d8f 0x19c22d3c1c50a7e 0x132c233846d0772)) (q (w 0x185c2d3878b099a 0x47c02480bd004a 0x20bc03a8375023a 0x16c436383db0a6a) (w 0x169e0e2853f0a82 0x1ec4062c0c51615 0x1b1c1ed8403045a 0x14a43ca85230f3e))))) (q (q (q (q (w 0x16b42d885a70e3a 0x1ea429f8541038a 0x121406289b0845b 0x1e54116878b0996) (w 0x1c7429185290f3e 0x16c41ed86c70b4e 0x14fc2a080a50b5a 0x1332052c7a9038a)) (q (w 0x3161f383750732 0x1bc03486150cb1 0xc144c041c5851e 0x14fe12e8654845b) (w 0xf6c2d3ca7509bd 0x2942a285a88b5b 0x1b1e03a83748b53 0x185a3d4c25b0401))) (q (q (w 0x1db243dc64f03a2 0x16a62eb85e50b52 0xc92488c28b0b3d 0xc742a449658516) (w 0x260658887b08a93 0xa2c192878b0b52 0x178a4d8c0a50e3a 0x17ea566c5d908aa)) (q (w 0x1ec42c685410c1e 0x2c844d884bd0b52 0xf8a56dc301014a 0x2bb626484cb08ce) (w 0x2c0607880f50c41 0x26c64d88adb1655 0x26c256dc5db0bc9 0x1c76052871d0516)))) (q (q (q (w 0x10a43cf8349086d 0x2942ee840b1142 0x2b0c28249b18e3a 0x22843f085b701ea) (w 0x151c3184b118ac2 0xd243ca84290786 0x2c443cf8437157e 0x14d42a083051362)) (q (w 0xb0438e81f9014a 0x26c616f82d8886f 0xc2c3a48827086d 0x260405287e50bae) (w 0x15042a444378f16 0xbdc3d887490a93 0x10de3c584370f7a 0x1e524c0c05b06c5))) (q (q (w 0x22843cf8abf1186 0x175c052871d0a82 0x1e2c1808aef0f62 0x1ec238ec4370efa) (w 0x1c743c587bd0a92 0x10dc572877c8e3b 0x2c323cac71d0e92 0x235c07682c90546)) (q (w 0x1d243b6c4a30eda 0x1ef43b687b08f3f 0x1d2421b877d0f16 0x205221bc7950e3a) (w 0x10de05284370302 0x1c762ce823b0b2d 0x16723b6c181064d 0x5d4191824f072a))))))))) (q (q (q (q (q (q (q (q (w 0x165a3cac0a50a6a 0xa1c5588395073a 0xc2c18287950656 0x124c05285350bda) (w 0x185a3cac4370922 0x10c4334ae586a2 0x1902586c0f7008a 0xc041934b118c96)) (q (w 0x2c6e2428b1a9647 0x1ff42f2854b049d 0x1ec42eb84930922 0x1e2c21b85350a92) (w 0x2cae0ba80a50efa 0x2cac3a48b1b15c5 0x1d26585877d086e 0x152c2f183950b2d))) (q (q (w 0x2c643ca87fc9617 0x12142a083270602 0x1d263a4877d086e 0x235a3becb1103b9) (w 0x15243cf47958212 0x16a43d88aef0602 0x17fa2a4c78b0e92 0x194a2d4c7b10c1e)) (q (w 0x268c3a4c30b060a 0x175c2f688271616 0x16a405284370a6a 0x12142c685410602) (w 0x2942a484bd086e 0x2962a4876d1642 0x254a21bc8b70f91 0x39443a453592e6)))) (q (q (q (w 0x15262db85048a83 0x29ba2d4c17b0999 0xf9c266478b88ce 0x11b41f6479f88da) (w 0x1ec607d861687db 0x1412286c1d90a19 0xaca3e4c25b04be 0xa8c192880f03f6)) (q (w 0x21d61b2844083f7 0x67e336819f0ca5 0x22de03380f50235 0x16761df83b50b39) (w 0x10b24a9c17d0ea9 0x29be580862106ae 0x5b402a826b03e9 0x2bbe0c38a4f063a))) (q (q (w 0x2c4636a8a4f0dd1 0x22e2577c4ab15dd 0x12ac5044b198776 0x2c8630387229637) (w 0x2cae18e86070bfd 0x77a598c5750956 0x77e0ff820304aa 0x19c216804b03fd)) (q (w 0x165c3d34b3381ea 0x2abc28082cc966b 0xdf41a88620955f 0x2ce630e82ac966f) (w 0x115422dc45b0bcd 0xae259ec4971677 0x9c15c4b3f834e 0x297652e864e9683))))) (q (q (q (q (w 0x80a30fc01d0c3d 0x170a5a1c01d0046 0x77a29ec53d0a76 0xeec2cb4b458c82) (w 0x66c15c4b478766 0x2d2e2ee837c9693 0x99a5a6c23b0405 0x99e0d182a30336)) (q (w 0x166a5a7c09700bd 0x166e13d820104ba 0x147628e85750a21 0x2d46141827b0c9d) (w 0x7d2177c2ef0b85 0x1041b94b5380aa 0x5b41eb860096ab 0x2d66303894a96af))) (q (q (w 0xb5a5adc8ef0b31 0x15d45744b5d832e 0xd44035837095d3 0x2d860e9850896bf) (w 0x24125b1c23d0405 0x29411a490581f2 0xbee05282fa846b 0xc6a2aec0a50ab9)) (q (w 0x29447f431b814a 0x162e052858a91ff 0x4a006c0a50019 0x29400b4013814a) (w 0x1be605286f8802f 0x29824cbc0a5132d 0x2945594a61814a 0x2960528ae09567)))) (q (q (q (w 0x1aaa49dc5db1275 0x41416a4ae1801a 0x2d9e1dc8a9e96cb 0x23e25b4c3070ca5) (w 0x2a7a5b5c25d04b6 0x95c329430f861e 0xc0c113868e96db 0x23fa5b7c497060e)) (q (w 0x14625b8c5fd063e 0xd2421645198a46 0x29ce1518a7296e7 0x2dd600b801315c1) (w 0xdde1bb8379092d 0x139e006801709cd 0x5b25bbc31f0469 0x2554533412d825a))) (q (q (w 0x2dee042803c96f3 0x2b4a5bec5bb0565 0x8e41924b7f89de 0xb725c0c2b315a6) (w 0x2e1618e8b8383d2 0x1ac25c3cb7d0bcd 0xd4421646b182fa 0x139427a4b8981f6)) (q (w 0x2a8e18f8aa29717 0x2a7a5c6c55f0bfd 0x18c08e4b8f88aa 0xd24536873a80c7) (w 0x2e4e31b81ac9723 0xc4e18c83130469 0x19045cac4e514cd 0x2e661e785f8972f)))))) (q (q (q (q (q (w 0x2e6e25884b9158d 0xca2273c01309cd 0x7725cec30704fa 0x26f44828b9f84b6) (w 0x3fc08286a49743 0x2e9611c832a9747 0x17c25d3c39506dd 0x1041b845698ad2)) (q (w 0x2afa5d4c351085a 0xaca5d5ca6d0fda 0x16441924bad847a 0x179441387490be2) (w 0x2b7c1924baf8bae 0xfdc26f4adf8be2 0xc4c41a82349763 0x2ece4a08324906b))) (q (q (w 0x1c1a5dac0ed149d 0x1cb25dbc6ef0b92 0x1d7a5dcc78f0b92 0xb625ddc10501fe) (w 0x29fc28b4bbd8626 0x1f525dfc52514ff 0x145a5e0c7310e76 0x2f0e2928bbf115e)) (q (w 0x252a5e2c24902d5 0x1cc3654bc7890a 0x2f2e2bc85129793 0x17a25e6c4790dad) (w 0xffc36b4bcf88ca 0xbe411a4bd187f2 0x207e0c1881e85f3 0x1b5a43cc0dd10f1)))) (q (q (q (w 0xe5c1b74bd38952 0x249603b892497ab 0x2b7217cc2fb05f1 0xc2c3de4bd78c2e) (w 0x249614b892497b3 0x72257cc54b15f1 0x87411f8bbf0012 0x120400b421b8436)) (q (w 0xedc2cc4bdb88f2 0x84405b4bdd8b3e 0x16143004bdf8426 0x2f8e0be8a3097c3) (w 0x1b5a5e6c4811799 0x1ada5f2c49d094e 0x62c08e8be780e6 0xc2c5d94be982e2))) (q (q (w 0x2fae41e85e49767 0x2fb607a80690235 0x2efa5f7c561152d 0x7a45e14bf1820a) (w 0x2fce0be86ca9787 0x18025fac58106c5 0x2a7a124c16d0492 0x7a45df4bf78b3a)) (q (w 0x22be457832e977f 0x1552526c51f1499 0x5f444147598eb2 0xb725fcc6cb1107) (w 0xff42714bfb8632 0x2fc60f48bf097fb 0x4625e1c2e31785 0x90c10d4bff82e2))))) (q (q (q (q (w 0x149417181e9177e 0x28ae2558a2a8437 0x86a5dfc1270281 0x190c56e421b8b8a) (w 0xd5c1aa8ac89803 0x30160ec8ab89807 0x1d52521c2a31485 0xc1c0ee47558306)) (q (w 0x301e16482cb0c82 0x302614b82910469 0x146a33dc67b0359 0xc0c5b44c0b86c6) (w 0x303618982dc96d3 0xdca607c01f0571 0xb8c52d4c1187e2 0x99e0d082669827))) (q (q (w 0x305627281a309e5 0x227a60bc0a10469 0xc24193489f852a 0x306e0ba86dc9833) (w 0x17cc2f783050fe5 0x2dde18b8b76983b 0x132a60fc31302d9 0x19b43a443e587ca)) (q (w 0x19e033811c9843 0x2fea611c18110a1 0x158c1194bfb83da 0x30960cd82b28467) (w 0x302a035c06b0401 0x28e05180a104e6 0x2272139c2df14b5 0x62458d489d8972)))) (q (q (q (w 0x115e0c384569637 0x8ca57cc53715f1 0x9ac05142338a72 0x15e62bc857e8147) (w 0x20e22bfc0051741 0x614492483992ce 0x15e61368578924b 0x47a5d0c0751531)) (q (w 0x309e0be8c0b80e6 0x2f4a614c0851775 0x2dcc3794bd3893e 0xc4c473883496e7) (w 0x30ae2af8ae691cf 0x5a2104c2090ae5 0x68415b4573824e 0x12e418f8be0985b))) (q (q (w 0x30be1fc84de97c3 0x127437c801715c1 0x9f432a46f9894e 0x23444054ae1850e) (w 0x30c6082868891a3 0x1c24619c5750a25 0xc6c16b4c35832e 0x9c45d54c3783d2)) (q (w 0x30ee1108ad29873 0xada61ec88d0f6d 0x3c408c4c3f854e 0xae40d486b29883) (w 0x3d42154b3f967e 0x31163a483269887 0x136a623c0ff0d55 0xdc20e4c4987f2))))))) (q (q (q (q (q (q (w 0x31360cb82da9897 0x15a24c8c2791321 0x6840ef4c4f8616 0x2ef66268bbc98a3) (w 0x314e04280e50291 0x49c0a98ab30161 0x315e04f816c98ab 0xf1c05b4c598952)) (q (w 0x8d262dc09f02da 0x3b45024c5d84c6 0x1bd60f486f498bf 0xc9a630c5c70e79) (w 0x2c260ba8a011612 0x1452631c2870e91 0x17bc180855f10ae 0x123446885b90f7e))) (q (q (w 0x215e61c8abe8a2b 0x2346042818718a9 0x30e61938c630655 0x6a44ab83370fc5) (w 0x102c2a386708fc7 0xd122a3c42b0ea2 0x8427a4957873e 0x318e15282b498ab)) (q (w 0x204a632c0df0d55 0xfe452f481381be 0x2e965d282b898cf 0xdd41b98333166d) (w 0x1d441dd897e966f 0x4721ddc42f0fc2 0xc2c55e497f80d2 0x27dc2058aad0fe2)))) (q (q (q (w 0x2d1255ec48d07ba 0x5c408e4b458c2a 0x31ae332833898d3 0x19a636c39306e1) (w 0x3d44bf406781ea 0x10ac12f87be92ff 0x6321ddc3bb0fc2 0x63615181a30336)) (q (w 0x12443dfc40b0855 0x2c0e2068b028fc3 0x1f0c265890b12c5 0x31be04b80b092c7) (w 0xae248fc0fb123d 0x2632447c6af111e 0xa8c546498d8caa 0x594230816c951b))) (q (q (w 0xdf2230c09d18b6 0x35c08f4c5b8816 0x31ce24e89a098e3 0x13d263ac1d311ed) (w 0x23da63bc1a5066e 0x231e1a7842f118e 0x1bfa63cc1731461 0x35c6134c7b81ae)) (q (w 0x197632e889898fb 0x21b60e9834f10d9 0x2c5c44c83011719 0x31c0754c7f81ee) (w 0x23c6478852681d7 0x10ba640c0cf0235 0x31fe07b8c7f090a 0x944c78b330c39))))) (q (q (q (q (w 0xae42e082a5054e 0x68c4a787ff0d5e 0x320e2af8a96929f 0x11be1f3846f0999) (w 0x8d2642c4e513a9 0x16e43dc4295852a 0xe7c2024c879142 0xc9c1438b689913)) (q (w 0x1b45804c8b8656 0x22ce03688b2991b 0x132a647c06d10dd 0xf742654a899512) (w 0x17bc12f856e9923 0x324e30886648adf 0x11a624384690991 0x151a64ac3e706f9))) (q (q (w 0x3e43d845478696 0x14e454b879c81f3 0x14dc29c8b348f3b 0x196c12e89de8f63) (w 0x1e763ce8a9711ee 0xdcc1b780210671 0x2cd6181864a93bf 0x188264bc34f18fd)) (q (w 0x140a64cc0d901a6 0x315264dc5bd0842 0x141a62ac86f0352 0x140a64dcc9b14a6) (w 0x3fc61848ef91de 0x2c2606b8b089863 0xae415380f51581 0x35c15a8119174a)))) (q (q (q (w 0x303e607811e9583 0x20da560c0d71582 0x310430e4c9d869e 0xcac182898f1232) (w 0xb7264fc175064e 0x243c46e4ca1820a 0x2abe5578b16921f 0x10ba4cdc06f1335)) (q (w 0x2a72651c0f506ae 0x24646454a9d881a 0x1eb2652c1751402 0x2b023d6c34f1522) (w 0xd5c44c4ac182ea 0xb14284435781ea 0x17b421742c59132 0x329e07b8b171132))) (q (q (w 0x2a6a61dc2a51875 0xfa434783730c8a 0x102c2838a9f092e 0xd3c46988dd0b7a) (w 0xcd403783708c8b 0x125c54f868d0c2a 0x10bc2058539077e 0x3dc28688551132)) (q (w 0x1912347ca91069e 0x226429c85650ac6 0x246442f4645869e 0x32a632086470c2a) (w 0x18722a3c547085d 0x328242fc91910be 0x7a457f4ca183de 0x32ae0ba87c695ff)))))) (q (q (q (q (q (w 0x321a656cc870e45 0x31dc55e4caf891a 0x31de57e898e957b 0x3ec55b81a90565) (w 0xa8c40789050592 0x155e2ab82348353 0x1ec63d383ef0f61 0x142a658c349087d)) (q (w 0x17542fc84391442 0x142e22384a30c0a 0x10e2659c349154d 0x14e42814cb58886) (w 0x14e43ea453b8a76 0x32e657c85e4996f 0x312243dc1cd10f5 0x16f42144c498952))) (q (q (w 0x8d24eec9dd076a 0x14b41d54cbb8536 0x21ec40382ca8757 0x32f615180d301b2) (w 0xdca65fca2106c9 0x216a4dac11d136a 0xad4020806f0546 0x80a42dc119023e)) (q (w 0x68c03a886304aa 0x330e25284de9983 0x211250bc4a1142d 0xd642884cc588f6) (w 0x40c1964cc78b02 0x15145694cc98216 0x7408c4ccb8a9a 0x9fc1954ccd823a)))) (q (q (q (w 0x193a668c181199f 0x2ba2669c94d127a 0xdf266ac51d00ba 0x2a1c3e18cd788ce) (w 0xc442eb896f091a 0x60432a864b0cbe 0x10c02285068cbf 0xca24b6c96d023a)) (q (w 0x10c55c495192a2 0xb34666811d0552 0x336648389510592 0x16d266dc32f0871) (w 0x278629189e10c1a 0x1ca266ec75d0edd 0x2be266fc5c90eba 0x1ca2670c5db0bb2))) (q (q (w 0x18144554ce38b92 0x1ca45408cdc99cb 0x107c5e187110b92 0x1a45334cdd8ed2) (w 0x190c1a784e506e6 0x13c4265833315ba 0x6042a283ef19be 0xb043b586030ede)) (q (w 0x2f1c26544f189ca 0xeac3b783ef0302 0x112c3b2871105c6 0x20cc16e43ab883e) (w 0x23dc0e5831d0302 0x337427883ab00ea 0xeae3b38ce50eca 0xf9c65784e51579))))) (q (q (q (q (w 0x1d408e80f10996 0xb8c3888181091a 0x1d9c246876b118e 0xca2225c3ab0ee6) (w 0xf743368c770e92 0x1f0c2648b2708ce 0x1c440d1818119a2 0x1dac2e487290436)) (q (w 0x1dcc3b4848d083e 0x86e1d587670896 0x1af420188310b69 0x68c10182770512) (w 0x18243ae876f0bae 0x1ca43ae876f0a42 0x1d41d587730b92 0x112e3b3821b0eca))) (q (q (w 0x30542a18c830b61 0x9dc14486bd0806 0x2fbc3b786090406 0x1da467180750346) (w 0xeac3b987670896 0x1dba10dc21b0eca 0x13c63b4844b97de 0xb5c56782990625)) (q (w 0x1bdc27888f70396 0x112a2d8c76905c6 0x112e3b485b10a5a 0x1d9c22581050d01) (w 0x86c38883ab0ee6 0x86c388841f1786 0x79c2d886808897 0xb8c278852d05b6)))) (q (q (q (w 0x16c64f982da89e3 0x1d9c2258c1309e1 0x86c38883ab0ee6 0xb8c07f85b08757) (w 0xeac10d87110ece 0x13c607f8c128897 0xeac278844b0ed1 0x13e210dc21b0e22)) (q (w 0xad40cc85bb1062 0x12b45ba43ab8572 0x11e41c7444b8966 0x13c62e386808967) (w 0x12ca27cc3ff1479 0x4453f44b38902 0x115421445b1832e 0xe645d345b58816))) (q (q (w 0x15142ca89de9063 0x27ce1ce824e918f 0x10723ebc7d70929 0x172c37e4a7f979e) (w 0x29fa567c681157b 0xdba53fc33109de 0x15ac3eb4b27869a 0x2f0e1dc8630974f)) (q (w 0xd925e3c3651969 0x18043844bcf878a 0xc04242855f0bda 0x165c2a28ace97df) (w 0x60440a83ef17de 0x2b3e00880150016 0x54184897b0d29 0xc040cb80110016)))))))) (q (q (q (q (q (q (q (w 0x2b3e567876c97df 0x1db24dfc467137d 0x128c46b4c138602 0x31de25584d8982b) (w 0x1372641c5c70ded 0x126c5e34caf88ee 0x4245274bc78712 0x1c266ec19719a3)) (q (w 0x173c37b407182fa 0xc244148a3899bf 0x2341c748298bae 0x61c23f8c590292) (w 0x33c34086cf198a 0x1bfc63d87090602 0x1a540868a3f15c6 0x2c00a8011083e))) (q (q (w 0x16c4322869e821b 0x33141c783f917be 0xba4076815303f2 0xb0420f8b5d05ba) (w 0x52404681430bd6 0x2c24367847f0316 0x220c356810d032e 0x1bec118822b05fe)) (q (w 0x320c66f86ab159e 0x54e00880150016 0x10b422a854b16cd 0x17043e685e70bca) (w 0x3b42f587010b76 0x1ab4086831d05ba 0x8c411582ff1106 0x1bec0058cdf0d56)))) (q (q (q (w 0x4400a8197159e 0x33c0a98680871f 0x43418e838f056a 0x8ac17f88830d5a) (w 0x2c66f86ab0462 0x2b3c37d8011002a 0x102c2488c42821b 0x35c06984750c3a)) (q (w 0x2af20a9c67701b2 0x43438485d71186 0x337434a410d8dee 0x4400580150dfe) (w 0x11fc0c58a8a871f 0x1ab406780d70d9e 0x1bec2218883071e 0x8c411582ff159e))) (q (q (w 0x1aac08686930dee 0x54005801119be 0x215c579869e8457 0x1fdc16e8bef05d2) (w 0x20a437e86950212 0x1a4c0cb85d71186 0x8ac2c68709021a 0x540058c8319be)) (q (w 0x424473410d8022 0x10e422186808457 0x1294086832f0463 0xe3c0c08ac6871f) (w 0x4341c08387071a 0x16c625b8440871f 0x43419784a30461 0xcbc59684408463))))) (q (q (q (q (w 0x2b1c1c78645821a 0xe341c083870462 0xe3c19346cf821a 0x1fde22286808e03) (w 0x215e086832f1225 0x183c36784330bf9 0x163411888570fee 0x2b1a118c7010602)) (q (w 0x121425285f50b26 0xa1c66c80ed0882 0xe3433183090652 0x4341c08387065e) (w 0x8c61188689071e 0x11042528645158d 0xe1c197838d0212 0x1a541c7810d0702))) (q (q (w 0x9b42c342318462 0x4fa1c7c5170a22 0x33c46444338116 0x209c0d38b7c8b27) (w 0x1b3e3028a2a8c8b 0x64380c0d710e1 0x2a523fbc46508fe 0x316c53948578ac2)) (q (w 0x165c0ee83e907be 0x146c299855f03f2 0x198c2c6869f0a2e 0x15142e786ab065e) (w 0x13c434085cb0cfe 0xe041c382311326 0x7760e5810d071a 0xd3c548899b13b5)))) (q (q (q (w 0x193c32a864303ba 0xa8c57182cb04b6 0x2b6c322866301ee 0x1aac2e5867f0a8a) (w 0x8c44c986810b9e 0x4341c68381070e 0x8cc5668ca283bb 0x13944cd83330f5a)) (q (w 0xd3c0c88961152e 0x14ca0c8c54515b6 0x8ce28d851103d2 0x23262058acd0851) (w 0x9f431885d90bc9 0x165c2cc83e907be 0x64434f82330abe 0x191456d81dd0d2a))) (q (q (w 0x172c355867f0a8a 0xcbc331858d0b9e 0xe1c11889930d02 0x13c4086838d0702) (w 0x77630389a08323 0x47a119c5b90859 0x22e21c3c11d0c4a 0x1792278c59d0ace)) (q (w 0xca2140c28116c6 0x34c30a456796d2 0x13943e489ce8c4b 0x264e41687fe9227) (w 0x273e2bf8c011605 0x1eb603780690f59 0x1ba2515c46d0999 0x29e2432c6cd10ca)))))) (q (q (q (q (q (w 0xec6254a398516 0x2e41e580ae9517 0x2b3e245842e957b 0x2cb608081070d11) (w 0x2d8e3da88090f35 0x10e25b3c5cb0ee5 0x1c8a5efc51107a6 0x2fbe13b829d0a4e)) (q (w 0x300603480470239 0x249a621c0751369 0x11ec00649278206 0x24c43744c4b8906) (w 0x24c60b88177015e 0x47252cc07514b1 0x1d452c86cd1262 0xdc498c23f048e))) (q (q (w 0xc0e381c3005a 0xcc391841f0332 0x2e1c39c4a5981da 0x229a62dc4650b9e) (w 0x11dc00648a786b2 0x2cb4641ca8b08fa 0x29643c88443114e 0x16bc3ae87b494b3)) (q (w 0xf3c297823f0496 0x10e439c81c3078a 0x2cb464184a10b9e 0x1c8c3cd85d10886) (w 0x24c40e1452f94b2 0x66401680370b9e 0x1e4439180ed0066 0xc0e340378a5e)))) (q (q (q (w 0x107c2978791006e 0x2e2c3d240378e46 0x71e2e781c68a5f 0x2e1a498c77316ce) (w 0x29660cc8a8b08ca 0x24841d7840116c5 0xf541e380b29517 0x27a436684af1516)) (q (w 0x52c23143d5890a 0x2cc05c83d11242 0xf6c1f883af0d9a 0xf542208349105e) (w 0x8fc1258a590826 0xec2e787390386 0x1c8c0cc8931005a 0x30f45b380370066))) (q (q (w 0x128421e402d8ee6 0x1e440e384431906 0x1dcc61e8037005a 0x126c21e402d96ce) (w 0x51c4d686e88067 0x10f40e48485048e 0xd142e7841b0752 0x2cb401d87df0f22)) (q (w 0x38417240378076 0x2e4287814b043a 0x148c5f785af0166 0xdbc03083ef0f6a) (w 0x63c366834906e2 0x2cc0a880b881c3 0x83414e838e828f 0x83c10285168297))))) (q (q (q (q (w 0x384220814b028e 0x1b343d287570d12 0xb0427a818f09ca 0xec19885d10332) (w 0x63c43240e18f22 0x1ce40e482471612 0x66429781e904e6 0x1d3c01d83310f36)) (q (w 0xea41cf8b2d01c2 0xd141d3879106fe 0x1e6c01b84430822 0x14bc3cd40378076) (w 0x54660982dc8297 0x1e44070874f03d2 0x129425a83a9073e 0x52c21e8345074e))) (q (q (w 0xec198879b0332 0x2d9c0168037082e 0xec5968773187a 0xee06782b8806f) (w 0xec070c5cf0e71 0x107201dc7730332 0xdc0cc803b18b6 0x11f45fe40378ee6)) (q (w 0x299c3248a628077 0xdb41b484cd0996 0x2f431741c393aa 0xcdc0e1811f023a) (w 0x52c272895b12da 0x52e0c0879b0f4a 0xda41b38a491369 0x1ed45f789e08387)))) (q (q (q (w 0xf6c1f883ef0d9a 0x71e3c885d106e6 0x44413982b90e71 0x7e4160814b01da) (w 0x2d9c0168199083e 0x1dcc01b84430f22 0xa945b6832a8393 0xacc3b685510c3a)) (q (w 0x4642e7873901a6 0x150c0e380690392 0x7e4160814b0f5e 0x70c19b8199083e) (w 0x110c3c8879b0302 0x30f45b3802d006e 0x249c13941c38ee6 0x70c27a41c7836a))) (q (q (w 0x1ce415985bf09e6 0x664160814b038e 0x110c3c881f9083e 0x2d9c016879b006e) (w 0x1fe439c402d8ee6 0x52e11d832a806f 0x1dcc0cc85cf006d 0xb6016874f006f)) (q (w 0x298a0e1c06910b9 0xd2c55041c78caa 0x36a0e4c42d08aa 0x47454c81750afe) (w 0x19045cf8001161a 0xb2c5b4864b0c56 0x3dc16483070606 0x3d4031828e840b))))))) (q (q (q (q (q (q (w 0x194c325861d0cb2 0x18e195832704ae 0x60408781c90f99 0x2e1c06c80630393) (w 0x38415382a50572 0x17043c181990f5e 0x3844a78526841b 0x66401687830ee6)) (q (w 0x15142a8854f041a 0x2482106c02d0ee6 0x114c4e28c59011a 0x11d420183191862) (w 0x5d43c882350dd2 0x1db40de81c102e2 0x24f41768739064e 0x186c33b82eb054a))) (q (q (w 0x1c242aa86970d36 0x1e6c01b874f0f5e 0x1b1a0dec7b5041a 0x1b340de839b072e) (w 0x2bd4144828b04f2 0x70613f8526837b 0x7220dec199037a 0x95c4ca41c98b82)) (q (w 0x7240a5832b064e 0xa9415c8b87073a 0x6f439181b70e72 0x6643d7820d0f36) (w 0x179401b802d0f06 0xacc070402d8b76 0xb63b98199005a 0x26b449e83b50c61)))) (q (q (q (w 0x11c4266846f08d2 0x3862e782fe806f 0x6de0a082f50291 0x13620dec3930671) (w 0x2dea0e4c3f70c12 0x9845a7420d8682 0x83e04b84bb08c2 0x16a211fc2cf0879)) (q (w 0xe845ba424788e2 0x2dd2125c45f078e 0x252139c3ff07f2 0xa3451b42f58516) (w 0xda6376851a8683 0x2dd21b6c31d0e49 0x42452d439b87f6 0x41c0808cda874f))) (q (q (w 0x1d4c51c43d5887a 0x1046385858d0e6e 0x104e1fb83fd16e9 0x21ea20dc4a509b9) (w 0x49c5ba44618552 0xa0e141859e88d3 0x279227ac5cb0e51 0x404355450f997e)) (q (w 0x1bc03486168203 0x147466a83628a5f 0x5b418089528b53 0xf2c35b8c7901da) (w 0x11dc3698b7504e6 0xe8412584d308fe 0xf2e3fe87388497 0x134e23283db1435))))) (q (q (q (q (w 0x1cb2315cbc50c01 0x92e39484d30496 0x1adc3698cc50735 0xf6c266818302f6) (w 0x1cdc39483a108ca 0x11dc20941838496 0xe6c0c1872c8737 0xf2c394824b0e6e)) (q (w 0x3dc1b6418388ca 0xdb61e287c08497 0x1cba1cdc5451221 0x199c4ef43cb8b96) (w 0x1a6e2a283ca89a7 0x9c1be82871399 0x274446f839b0b3e 0x13942a2895b12c2))) (q (q (w 0x10de2b084368737 0x33c0728a010da5 0x1d5e66287288ea7 0x18042af869b0b2d) (w 0x1b4c0ba83270602 0x1a6e39483db0eae 0x26823abc95513b1 0x12d45ba444b8896)) (q (w 0x12dc39c485d895e 0x248604983ae90cb 0x13622b7c56f0be5 0x61411544138826) (w 0x247603c891c8457 0x60e270818309b9 0x1cc01f8387031d 0x15c0298440924f)))) (q (q (q (w 0x24c608182da80a7 0xcc421f834906e1 0x394632494f883a 0x120c42986d292a7) (w 0x214e242885d08ca 0x12844e6c47d16e9 0x214e22f88530e5a 0x2402080c1070201)) (q (w 0xa7439b41298252 0xdbc0a3870b07de 0x253c1a4806100ea 0x63c35b8101087e) (w 0xcc41cf83a9067a 0x129442e872d083a 0x12fc3f2414790a6 0x424392836f0ffa))) (q (q (w 0xcc421c843d0692 0x10721d4c1470e5a 0x1ada1d4c3a914ea 0xdbc03983db140e) (w 0x10e4198834906e2 0x51c1d48a75083a 0x6040a58748828f 0x2064233866d0bca)) (q (w 0x1ccc21e84850be6 0xea639685d70722 0x1cc436989b712a5 0xea44b78b1302ee) (w 0x1f7c39681470bae 0x10fe08389528753 0x24b439b83fd045d 0x2ffc2e5872f14ea)))))) (q (q (q (q (q (w 0x51c1d480ed019e 0x5dc21f86d28fbf 0x3b43ef872d0232 0xea60a380cf0752) (w 0x2dd421fc47b1085 0x41c21d835b0fbf 0xea40a3895310ba 0x5dc42381189087)) (q (w 0x51c42180cf0da6 0x2dd2421c3a910ba 0x8ba429c49b0942 0x1adc139809f0062) (w 0x46c0b8817300c2 0x22424a7c0cf0232 0x1cc35b81890062 0xc61e883c500c2))) (q (q (w 0x47c0b880c90259 0x3b421d83d10062 0x2dd409780cf129e 0x210c3968853028e) (w 0x267c1b940318752 0x1adc0b98073022e 0x1ada08bc3db0806 0x45c26d8c270312)) (q (w 0x172c397892d0e6e 0x51c067803108ee 0xea4421872d10a6 0x1b4c51089528063) (w 0x210c39688530062 0x1db2018c1470752 0x317c22041178612 0x4b601884430e5a)))) (q (q (q (w 0xc422182470e59 0x91e0d8803c828f 0x4b21d4c47b177d 0x2dd404f80b1078a) (w 0x1adc0c280610752 0xea60a386d300e6 0x48c355835b0259 0x4040c2809f02ce)) (q (w 0x1f7c03986b7010a 0xea60a386d30752 0x25c1ad846902cd 0xea44a9812d020e) (w 0x1b4c03986b7030a 0x110c3968619028e 0x18405841478062 0x3b4080811b010a))) (q (q (w 0x271465d40b1830a 0xd6c35580850052 0x59c2208123024a 0x614377809f0162) (w 0xfbc39b83db0fbe 0x1cb40a383f10d6e 0x3032058c0310886 0xea60f4852314d6)) (q (w 0x25c04f86ab06ca 0x20c09847df8dde 0x1c9415087df0166 0x185c40380bb0186) (w 0x104030806f053a 0x47c338870b01da 0x5dc48588510232 0xf6c39980b10da6))))) (q (q (q (q (w 0xfbc39b83dd07ce 0x1cb40a383f10d6e 0x28c2058c0310886 0x45c39240c382fe) (w 0x1cb421a82a10263 0x11a20a3c0310886 0x11a60b68169013e 0x30c35b86d31826)) (q (w 0xc4221872d028e 0x30c35b86d3030a 0x1f7e01884430e5a 0x185c421c9a512c5) (w 0x1a43ef80d108de 0x1ccc0c08ccd023a 0xc4221872d0162 0x4ae095890088df))) (q (q (w 0x1c2c0ff84ef0c45 0x2dd409586ab0752 0x1cdc47a873106b2 0xa841f784bf037a) (w 0x124392837306e2 0x185c403803f1802 0x1bbc39989a50cce 0x31405e8147019e)) (q (w 0x2c4237810f0222 0x4ae01884430e5a 0xc422189ad0e59 0x1adc0248c108fbf) (w 0x1f7c4d2812b0c2e 0x31405e873301aa 0x2c4237810f0222 0x4ae01884430e5a)))) (q (q (q (w 0x63c1b98049070d 0x1fc4338485387e2 0x61423483dd0602 0x12406d83730c4e) (w 0x2f408887330002 0x26cc1b844698da6 0x1adc23487f1870e 0x43c062812b10a6)) (q (w 0x2c40a3846f0222 0x2c601884430e5a 0x43c08880ed0fe1 0xcc412683ae8257) (w 0xdc40c2822b07b6 0x3cc024872506e6 0x33c37781110256 0x2c4369808d0906))) (q (q (w 0x1cb403486128257 0x51e09580310886 0x27435582470469 0x2e4057839f012e) (w 0x6140a081251812 0x1c2c05d808d0dde 0x18400e80750c52 0x120c09581470c26)) (q (w 0x1cb406780b10da6 0x242200ec0310886 0x175c49e8623055a 0xdcc1b884bf0672) (w 0x1f7c40380491346 0x19bc30b8069023a 0x35448588430cce 0x1ccc00e817701a2)))))))))) (q (q (q (q (q (w 0xc4221872d083e 0x47a00ec0b10722 0x1cb439989a50a5e 0x2c41c880310886) (w 0x354297896281ab 0x1cb40bb811f0e66 0x35600e80310886 0x2c41c887331085)) (q (w 0xc4221872d02ee 0x1cc45ca83ca8257 0x24b439b41478692 0xd7c39786ab0752) (w 0x1c9415081470b96 0x190c08c80ed01de 0x1a406a80bb0256 0x5dc428870b023e))) (q (q (w 0xc4221872d0dde 0x282c39b40d5803a 0x175c2f288c30a86 0x50409186ab067a) (w 0x254c0468483030a 0x1b4c2e5835f0e5e 0x1042095c0b101aa 0x100409287371812)) (q (w 0x61463780af02ce 0x4ac1b2805700a2 0x110c39686ef086a 0x1b4c046837f0062) (w 0x4b2058c0b101aa 0x26d200ec0b1003a 0x1adc0bf807307e2 0xc4221872d003a)))) (q (q (q (w 0x2c604b80b4803b 0x356195823b053d 0x1ef418584c51332 0x121442e839107ba) (w 0xc4221872d003a 0x110c39684670e66 0x110c39688190062 0x4ae00e84850062)) (q (w 0x4ac096c1810995 0x110c396801d090a 0x1bb4300401d8062 0x4ae00e88648063) (w 0x1ce422186070825 0x51e0958465003a 0x20dc059829d0e15 0x289c1a4805100ae))) (q (q (w 0x15e095818f0d6e 0x11041b28c1312bd 0x171c1bf801d0e72 0xe0c0a3872d0256) (w 0x23414e8848848f 0x47435b870b00c2 0x91c07680c310d2 0xe0c0a3872d0302)) (q (w 0x10045f389b4848f 0x1cb40c0824707b6 0x91e0958383028e 0xffc2cb860f1189) (w 0x1bb42fc42ad87b6 0x1cdc396860f07de 0xea60c584da86cb 0x1adc15683650886))))) (q (q (q (q (w 0x91c39b85450e1e 0x4ac2e3801d0e72 0x91e2e5872f08ca 0xcc420e875301d5) (w 0x3b439b8545107e 0x1cb422188e9028e 0x7439c86d308e2 0x172c39784650706)) (q (w 0x1cdc2a2836481d7 0xa7402980b2855b 0xe1c03080750e16 0x234156840100ae) (w 0x1cb40c089270d6e 0x91c01f8a210886 0x172c39780eb025e 0x4ac2e3801d0e72))) (q (q (w 0xd6c6628b74807f 0x289c01f801d0e72 0x6140db40538256 0x1aac042803d0362) (w 0x18403486290176 0x333408e86b70e16 0x3b408c80c310d2 0x15e3968181025e)) (q (w 0x2dd41e78c130c01 0x105402b8441198a 0xfc00e87390832 0x1cb402984650256) (w 0xa740c2891c80af 0x20dc1b7870b07b6 0xd140c786b70692 0x15c20e84390662)))) (w 0x1cb401f805312a6 0xf2c27484650256 0xa7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,968391029953650740),(20,7674638256168252850309),(22,17047003262),(24,9408839381170336399440),(25,1013430327178879126),(26,990910679572709517),(27,32040113279976432084451357),(29,77380144799408472895103136),(31,7933059331127759314996),(41,596754806714511029117481885748),(49,2271892345193592185211481600704516),(51,47831507533831),(53,26391030841351),(56,2751627281),(63,11275468937),(64,6778658893),(74,62129789771824),(81,127007955738767),(82,9408911456361258516642),(88,7674638256168252833927),(97,6509740049),(98,53331481591816),(100,999887088206897294),(106,8523194400),(112,117110673457324),(116,7859209291242790887558),(124,1787976884513071108),(128,968372886065676340),(134,1335409),(137,436900846270726167),(139,8523620407),(148,118210050556051),(149,1004420928699269172),(150,6510329936),(152,819754096751550516),(158,7584129092),(163,596755109056655422559772975156),(165,7315234848),(166,454892702778335252),(167,8228238735114278961292),(168,100616455241825),(169,1002769818758124531896023425045),(171,53332421566496),(193,77379554490087313092378676),(198,17614035657403322253988199937570127876),(199,6510116881),(200,80273342496881),(201,224307217989731),(202,108312969494662),(207,2150185509078721687464053985058853),(212,252570296601175567708568535080),(213,88255311515560969450618884),(214,10773348923201055662084),(219,66497561681378247422673036),(221,828761848849604741),(222,1459221260285812740),(223,8707908163811694452869),(224,3020234788),(225,3691249671),(226,277313379838514095941117673481),(227,269902968603732939256145231916),(228,75264524615086170844102863),(237,10846928735012546469894),(238,1148550411634614494),(239,88859811120683203371794438),(248,819750800968704134),(249,1144045712428351662),(250,1035923583082487942),(251,1035927981531652230),(253,34088551882793),(254,262473815845488901887300255748),(258,262474119146881986718194827304),(260,311994441502579288907440308268),(262,567040919343837847599174451333),(263,42207532655818064186526375102639046791),(269,1121521665769398359),(275,1806001728584532012),(277,67103315912816914985099409),(278,8523726907),(279,8302025743299115614368),(280,968354193227153521),(281,67625804152854),(282,102266259734690),(287,8191327264456872239287),(289,127558852092039),(292,77077876473537963310186646),(293,9408699764082584485911),(294,8744747577974843482260),(295,32040076413534073967443996),(306,4564057206446336809721012212007047),(307,2576128480483544409433133333757958),(311,68010157747887788702957702),(313,8302016732799110881332),(320,549463896302428168),(321,508966136889843753),(330,8892168410377017901201),(335,1040492),(336,122060220711095),(342,631424382291806130962372010036),(354,4058747614811174461495),(361,508963389252026455),(371,136351858475049),(375,441397847687389234),(378,62129789771817),(379,51682885484599),(380,9408654724793481052317),(381,851279847053607069),(391,2150173131189928839054456491794476),(393,105015642783906),(397,1148522920622260386),(400,335889),(406,887298196832829572),(407,896305396087570564),(416,7583539217),(417,125907773202564),(418,125358017388676),(419,125358554259588),(427,60480052453383),(432,126458200178887),(433,117661570228358),(436,8523287566047081496656),(438,1148536666665394383),(443,1576329145255452749),(446,1837526928123871308),(448,923326993851793540),(450,17614360175956980680733000241349042180),(453,14942326625993236824068),(454,986377388634980484),(455,9372026980913873797318),(461,34156065577783193607209012),(465,9445818464106941358256),(467,1040449723772100777),(468,68010268698602297355378833),(469,1044961020785106964),(470,16108069005),(477,38387527302855832113430532),(478,38387453479846891496267846),(480,101167351906367),(481,69826572378191),(485,117110068772916),(490,999917878961782916),(497,15053052129185513554001),(498,436900846203306001),(501,7822234725107067043972),(502,53331481591825),(505,62129185357841),(515,2150190451166623618253540068524053),(519,32039855021076143770533906),(525,9445746396616225120416),(536,572019281995948094),(537,56825896815999337094086801),(539,572019281995808830),(543,122060489269405),(549,633902378027486226611357253684),(555,1013428127954239645),(557,6376095835),(560,262459912940286395874350874628),(588,38085074455495893823635532),(601,1013431426018992285),(605,628941247698974383220416757902),(615,69825095983174),(617,1787984033016807494),(619,69825901322327),(627,981897982156013608),(632,69826572312624),(634,15369404468),(636,8302034751047588880529),(645,1148554809278390456),(646,56630687752199),(647,77077507502626044578029774),(650,70126220757660545743331415),(652,9408924972108949561510),(654,1148550411634647238),(659,3221561380),(661,118209782267967),(663,26642366473),(666,1819524075559919648),(669,7181492294),(670,7181320242),(671,15089936610131060293671),(672,8449599696438547423365),(675,34156065568772145859969028),(676,67627347927078),(682,13429734148748914294828),(683,42540184515161372426549391290252247202),(684,131957302001836),(685,9408924968811891458255),(686,77380144857964065150599372),(691,14905446623357610328096),(692,572024230469156911),(695,110621398517234025747955790),(696,13503584177088541343790),(697,8191340761509778399382),(700,72846599139315178533879943),(703,10847144930335655264275),(707,1144046262788145326),(708,1144045712428294318),(709,77077913371508819166044296),(713,972894630654484501),(717,4169450593401734242312),(718,62128782958640),(723,9445746397715199426687),(724,9408924972111030304974),(725,572017632325853239),(726,9445746397711977930833),(728,140202162569366),(730,51133398310982),(745,1121527164670107745),(776,213856219611140),(777,6509740040),(778,216055242866692),(779,218254266122244),(780,6509723656),(781,1751958533056086060),(782,222652312633348),(783,22542538678277),(784,224851335888900),(785,8523710556),(786,1769943792024076292),(787,3252501),(788,1918587496001439842308),(789,77077876473537963310186650),(790,3252503),(791,3173083187703512612868),(792,32039854985043497118449708),(793,3219739),(794,3350811),(796,3219749),(797,3252517),(799,3350821),(801,3252519),(802,62129185398829),(804,3350823),(805,1769972931565568044),(806,14646976032994075500562),(807,1783483730447679532),(808,1751958535203831884),(809,1819512527466643500),(810,1842030525603495980),(813,1769972933713313868),(814,633902376145341804362129260566),(815,262472607989643500527548743724),(817,80273342496875),(819,3252549),(820,3318085),(822,1824016129241759820),(824,1783483732595425356),(825,14352134404479180718126),(826,3318097),(827,3318109),(829,262473513614020486333089488900),(830,3318111),(831,1026900988382969956),(832,116558031536260),(836,1143994578694602878),(839,567510184340676663),(840,1080944183911415920),(841,963850593599782998),(842,819735405523927094),(845,77077212341204566368198708),(847,1035908187637710950),(850,1008886589873487968),(853,810728206269186100),(854,657604719426961424),(855,55529901039657),(856,85771570913308),(857,32038489781849259799265284),(861,32038489781849261208666118),(867,5369266217),(871,9408960997608910422173),(875,1117012568181407864),(889,1044962120432017577),(890,8560329699375181013126),(892,9408852910117267865652),(895,3691421716),(896,6174449693),(897,117110270566547),(903,7584129041),(910,62129789599789),(915,250093509938992619872183500836),(922,463926292795170823),(925,1035926876180766772),(932,1819524075560099884),(936,1787980734951243780),(937,7859123705255737851926),(938,62128917037073),(939,463924641380319239),(940,277331515939669825596911108140),(941,1148550411634270377),(942,62129185398825),(943,1116972980930379896),(944,62128917086216),(950,794686),(958,262474118076930293647676858374),(965,262472608211085504101229117484),(970,1013431976379195575),(974,4665266203583507546738989661274188),(975,6510190624),(980,283753167957860360),(982,3800470679780029956105),(984,16107004001),(988,56631157776466),(989,6936804533563372576901),(990,8523595838),(991,51683154124822),(992,1148536666665377990),(993,53332622811168),(994,262474420308376188456381071364),(995,47832447057940),(996,56631426015279),(997,67624126308374),(998,51682885394454),(999,34088551882774),(1000,6936791011218812985484),(1001,3557179421),(1002,60480052568134),(1003,32040076422541273759072332),(1004,7969804170247281492020),(1005,1148519072331514006),(1006,140200082071702),(1008,69825095983126),(1009,55528894136325),(1010,8523595831),(1011,8301958157414907936913),(1012,2875675),(1013,30240126828564),(1014,1144046262788087982),(1015,131403989049519),(1017,38387490413869084560539692),(1018,572010484828921878),(1019,68010231773550464671449141),(1020,3691421732),(1021,55529028624425),(1022,1040476),(1023,55528894382121),(1024,5570469908),(1025,1652879343401680972),(1026,277332120402588647808677019694),(1027,218256749289476),(1028,7584129060),(1029,572010484829143110),(1030,69825498374192),(1031,34088551882790),(1032,463926291520200745),(1033,8117526762517664342163),(1034,62128917299232),(1035,1148554810150944999),(1036,6510329948),(1037,62128917282848),(1038,7584096348),(1039,6510313489),(1040,16711860310),(1041,62870636653085369849487502),(1042,51682885550135),(1043,8188207149),(1044,8523751479),(1045,7583637536),(1046,753715),(1047,5369282601),(1048,6241755206),(1049,10133700616),(1050,549700692219197857197966205078),(1051,4698177577),(1052,38387896282777701094899756),(1053,67076383940677),(1054,8254824468),(1055,7248584772),(1056,753747),(1058,140202498285725),(1059,122060287959063),(1060,7674638254518985392264),(1061,11275468809),(1062,1121500773102297238),(1063,69825297104947),(1064,2751725588),(1066,47834259308599),(1067,572019281996038231),(1068,140203706269879),(1069,47282557026324),(1071,1823975443217399814),(1072,30240126844950),(1073,454892702174330888),(1075,391851654179504150),(1076,2751725590),(1077,16711843940),(1078,56630687752233),(1079,29139205685253),(1080,6174449684),(1081,72845455256526777146785932),(1082,8486502191234995634310),(1083,55528894308390),(1084,99516339634323),(1085,262460819782225059435908317188),(1086,140203706269883),(1087,8117553784115428565140),(1088,67077793423452),(1089,925713),(1090,16711581748),(1091,69825498636343),(1092,140754603065569),(1093,1153061708313141463),(1094,17047691390),(1095,66498890031566696659361828),(1096,68010194893611054185111712),(1097,393245),(1098,16711942240),(1099,3221561382),(1100,495452589698629654),(1101,62127104729096),(1102,1148531716178313370),(1103,8892267488468502978696),(1104,572024230469492830),(1105,66497856833787026402869393),(1106,56631426146372),(1107,1040455223477985487),(1108,1013430327178879174),(1109,140754602959031),(1110,60480052568102),(1111,7342632904284024488068),(1112,1270064574820999191),(1113,22542136090629),(1114,463918595072901142),(1115,47831507435527),(1116,8523726942),(1117,77380144799411771631329440),(1118,9445746394417134698656),(1119,77379554463061318959366301),(1120,77379554476576516559077533),(1121,8188207205),(1122,140754602934383),(1123,11953999126450166874161),(1124,59379735519302),(1125,9187564043226247266488),(1126,7583858705),(1127,8781474434586324025489),(1128,68007870329103000978653317),(1129,56631157776406),(1130,109408319979558),(1131,1013431976379195542),(1132,846777897163235461),(1133,1080990368634232943),(1134,56630687973398),(1135,62129319985231),(1136,828762946817564807),(1137,1040432681274491015),(1138,60480052453414),(1139,549700692145365843807141281937),(1140,1148541614534877334),(1141,828762946816958503),(1142,60480052510807),(1143,9408839381169665228870),(1144,131951059345444),(1145,72846082459336082153635976),(1146,56631627399206),(1147,56631627538470),(1148,8523726910),(1149,140754602934335),(1150,9445881505698315427862),(1151,9445881505701738938530),(1153,118209647976595),(1154,47832917008403),(1155,4161200147),(1158,140754602877111),(1159,463918594536169494),(1160,62129655382057),(1161,56631627210784),(1162,463924642386993193),(1163,1117015317564457080),(1164,222653050953734),(1165,572019281996062790),(1167,391843407506776071),(1168,71334740861516989099909253),(1169,53199119357155448965939336),(1170,779215654804922503),(1172,62129185767492),(1173,107),(1174,8523751525),(1175,125358553686129),(1176,968375087236694163),(1177,7584129116),(1178,794672),(1179,7584096297),(1180,876636),(1181,53881573171255),(1182,753723),(1183,1117010915222388856),(1184,69827176046639),(1185,1026940575633997924),(1186,13355319304),(1187,277330608876325199904686833680),(1188,8781690611216795689105),(1189,140754602934455),(1190,6174384160),(1192,279253416621113366),(1194,56631425687559),(1195,125358352932996),(1196,56631627227183),(1197,59380540940324),(1198,56631426277455),(1199,9408956497308086419646),(1200,59380540940356),(1202,7583809577),(1203,8523702366),(1204,51132660031496),(1205,8523595835),(1206,463926293533294599),(1207,572024229395554336),(1208,8188108845),(1209,8523309088),(1210,490947890089598984),(1211,4021845122763840700453),(1212,53331616120840),(1213,118210252169382),(1214,55528558764037),(1215,5838733319),(1216,117661570228375),(1217,1153061708514443471),(1218,8892262985418631422092),(1219,8412683654554367066212),(1220,104465886789671),(1221,277331515939669833294834925612),(1222,277332120402588641210264829996),(1223,1819512527466668073),(1224,69822142816288),(1225,55531511652393),(1226,38085074311363111413989420),(1227,9445881505702342918306),(1228,314468809981099630207420448812),(1229,6778568709),(1230,999917878961684551),(1232,1153061708514517214),(1233,14942434715138039472204),(1235,122609976639614),(1236,140202162454711),(1237,1148539964663324862),(1238,6510329885),(1239,53332622442513),(1240,855784546662424726),(1242,999917320145207304),(1244,959366236432547868),(1245,72845455265533976401526924),(1246,47832447107091),(1247,7248552027),(1248,9445881515601102094542),(1249,66498484090639526938181777),(1250,8892267488468502978700),(1251,6493974569610130817159),(1252,1144046262788169902),(1253,53331616104480),(1254,68010231796105301280063540),(1255,262474119515960996574936760339),(1256,6778798157),(1257,56631627604047),(1258,463924644199129120),(1259,56628540227631),(1261,2150190451166623604740542028726276),(1262,463918595811434566),(1263,1459221260218761286),(1265,368657),(1267,8412683654553561759844),(1268,6510329873),(1269,572019282331623504),(1270,69826572509278),(1271,62870636653085369849487496),(1272,824251100920053800),(1273,32947139726638968994381852),(1274,8486358059002946240680),(1275,32040002613045330979684356),(1276,62129320009796),(1277,7583875089),(1278,126457663250575),(1279,62128917159968),(1280,1946337300),(1281,29139205857302),(1282,6509740052),(1283,8302034753247350751377),(1284,77077913344508114605703313),(1286,8301967182757513920662),(1287,9445881516150522241214),(1288,1153061708313141438),(1289,1153061708514320574),(1290,140203907621054),(1291,77379554463065167384281233),(1292,136904298913942),(1293,6510313552),(1294,69827176546359),(1295,9445881507353825247377),(1296,122060287959175),(1297,72846340682231216505757705),(1298,69826572509239),(1300,2545884884747113611270),(1301,53331683287072),(1302,69822679760918),(1303,69822679785494),(1305,507933),(1306,77380661308244735987212496),(1307,3221463057),(1309,1148541614803345562),(1310,8302034751047790600349),(1311,69824827285557),(1312,62129789599785),(1313,83017289097269),(1314,72845344589573134576918664),(1315,6509895702),(1317,8486502191785355886726),(1318,69823915520293541906776200),(1319,140200014823574),(1320,55528357437448),(1321,13503584177088541343783),(1322,140202632208495),(1323,126457663250599),(1325,1040432681274646678),(1326,262474118076966323544475885574),(1327,119860996194508),(1328,77077913146324988097437841),(1329,1837528577726980174),(1330,56627600588807),(1332,67077793226822),(1334,1040457421293019305),(1335,15089900570890291265540),(1336,50581092057133),(1337,391858251249393671),(1339,59928753053766),(1340,62129789739056),(1341,69826371133527),(1342,1148550411231936702),(1343,7969952787933795229733),(1344,140204444623079),(1345,140754602958911),(1346,9445746396616225054880),(1347,69825498677335),(1348,4685909895568966672416),(1350,463901001746030614),(1351,5839044627),(1352,6912925715),(1353,633900261816965561004399952032),(1354,60480052543575),(1355,60480052568151),(1356,47832446959624),(1357,10846928735012546469897),(1358,6308945939),(1359,38085074460002242498510924),(1360,76771438557433324471173196),(1361,140203236507823),(1362,7010555477762455486575),(1363,1148541614467629206),(1364,77380144799411770892746909),(1365,262470492037476325643882905604),(1366,69826371084375),(1367,4685936913316762279958),(1368,314468810017979606455237853228),(1369,1013429776952729733),(1370,64381498707634834069553192),(1371,30829305680793252013326340),(1372,32038674249289996760563716),(1373,56631425810439),(1374,7637744768020833730696),(1375,1071983720276615337),(1376,450407795049955357),(1377,262460819745340580137078677510),(1378,572010485164728352),(1379,1008926177124515936),(1380,32039854985043494433767428),(1381,495452587550883862),(1382,7248535643),(1383,436896997912920086),(1384,116558701961237),(1385,30225101070441715888963590),(1386,51682885648463),(1387,69824827506767),(1388,55528894382125),(1389,884795),(1390,14610298741271156154444),(1391,110621398517234025747824702),(1392,1842034377115516977),(1393,47832917008437),(1394,1787976885586771972),(1395,130857387474983),(1396,1148550411634647206),(1397,454892702644117512),(1398,15053052129185513586720),(1399,77077507516117049029140630),(1400,127008492937351),(1401,69826572509246),(1403,9445746397715199426682),(1404,4169455102501000265774),(1405,463901001410486280),(1406,3959857188),(1407,1040435979809628329),(1408,224855966539780),(1409,51682885427219),(1410,34088820334630),(1411,11207573545),(1412,100616454447133),(1413,67077793497165),(1414,47832446869511),(1415,77379554490085665703985309),(1416,6125021676485269176348),(1417,572024229798355023),(1418,391851654649405462),(1419,47833453936695),(1420,69825297244231),(1421,1148550411231920273),(1422,9187491977934352736390),(1423,140203706269759),(1424,9482711945103239266344),(1425,1564704),(1426,262474420123940274566078980100),(1427,56630218186820),(1428,1035949974583173326),(1429,9408924975959052632247),(1431,1153061708313141311),(1432,1148550411634614455),(1433,391858250309730311),(1434,14499618258134516482092),(1435,2150185509079053746882772503429124),(1436,17531416866987303042596868),(1437,778331),(1438,1576329145255452750),(1439,3911164636328934670342),(1440,37936708091909),(1441,26391030702085),(1442,252556090025577527100190015492),(1443,62129655373895),(1444,29140078370836),(1445,15053115188926749458508),(1446,490917101146767368),(1447,7305658333200229924999),(1448,14610330271413866733609),(1449,1035923583082487951),(1450,43985162919943),(1451,9408839390521353044118),(1452,1148550411231936695),(1453,9408839381170336399408),(1454,104465954168995),(1455,47833319546887),(1456,495452588557656105),(1458,855785096552431751),(1460,1819512527802261548),(1461,8523210791),(1463,2555846082366163931527588929265708),(1464,1153061707238965410),(1465,70126220757662192326295574),(1466,981897982156111924),(1467,140200551743650),(1468,88859848212345678522023959),(1470,8254824484),(1471,2210953498543565441169770309369862),(1472,30225433125349140077887494),(1473,1040435979809530006),(1474,1148544910854791318),(1476,47834259185671),(1477,56631627382820),(1478,1153061707239112815),(1479,38085074460002242699837516),(1480,69217755492009345446109236),(1481,14315123785353289572356),(1483,118478530806414892184436742),(1484,1153061707239252167),(1485,1148541065248735328),(1486,62126098341920),(1487,10847144917140509089798),(1488,47832447131668),(1489,1008906931979452512),(1490,29140078297108),(1491,2576140874392818179726982886637644),(1492,47834259292167),(1493,76775645023141753464930473),(1494,59926940893229),(1495,222109872562282),(1496,77380144799411771899764896),(1497,8523825199),(1498,140200014823447),(1499,10939727924),(1500,123153356161076),(1501,1116993323036344440),(1502,101167352086678),(1504,8486312982319238668340),(1505,262472003637472711597468532780),(1507,8486515704233505497222),(1508,136349106503689),(1509,1085495069048692902),(1510,9150598491985956544632),(1511,126457864577158),(1512,9150598490336890331256),(1513,1117016417612955768),(1514,59928551669828),(1515,262472608284899501991146864644),(1516,8523595823),(1517,1013431426018943123),(1518,62129655373872),(1519,8560329700476840435910),(1520,17114456239),(1521,180241),(1522,9408956494009484279928),(1524,8301845569623447470102),(1525,7248191508),(1526,5838635015),(1528,9187518997881305768087),(1529,136349106503713),(1530,9408915964910768808070),(1531,311995045965462083972260003888),(1532,136349106503793),(1533,127005875363990),(1536,2617507847),(1537,262474421489161483201370275844),(1538,2150190451166623586725043672072196),(1539,118478493705750165850341382),(1541,2147647505),(1542,824253300950188182),(1543,29139205783557),(1544,53331011706888),(1545,1564769),(1546,1148541614467752086),(1547,837764099563708551),(1548,8523276320),(1549,123155772080161),(1550,38387896242240906133602348),(1551,67102135271651103980306574),(1552,38387305887874955239481388),(1553,6509895700),(1554,29140413947945),(1555,163857),(1556,74960153031586150884679800),(1557,127006881472551),(1558,238718270792957957),(1559,77379554490089513927573649),(1561,1148550411701772454),(1562,1085495069048594558),(1563,77077544224957611994587298),(1564,1819524076030214176),(1565,3689614556259667820550),(1567,29139474219027),(1568,47830903455763),(1569,999917320145281056),(1570,1819524075559944224),(1571,6752319061932744146996),(1572,8302025743848468381841),(1573,995412629462950021),(1574,101167352012950),(1575,69827176570927),(1576,727939572700690847966047551493),(1577,66498779238544706290983045),(1578,454917441991213061),(1579,8191286718314249896081),(1580,8301967182756507205777),(1582,860289795288826018),(1584,16711598134),(1585,3959857172),(1587,8302016734450324963473),(1588,10804707336),(1589,1747451636101980164),(1590,44535388880904),(1591,7674566190327542120583),(1592,29139205857288),(1593,9445881516150925041883),(1594,463926292795285545),(1595,9445881507354093748432),(1596,1946337297),(1597,3691421725),(1598,3557007377),(1599,9445881440274957778999),(1600,9999400968),(1602,463926293466570784),(1603,572019281996005463),(1604,1080987069898670277),(1605,1819516378978639904),(1606,1842020079101992969),(1607,29139809861637),(1608,53332622827552),(1609,178671847522308),(1610,15053020599039849799758),(1611,1153061699252314167),(1612,224853684822022),(1613,60814736668099663551592576886139109446),(1614,56630687858729),(1615,38387305874343812237672452),(1616,127006345191559),(1617,56631157776391),(1618,4169441572457376038918),(1619,572013783363928119),(1620,1328579484206645254),(1621,47832447033364),(1622,76772988160501108053827624),(1623,77379554490088964776173728),(1624,118761685434439),(1625,1148541614467235911),(1626,1013431976379195590),(1627,58830785126470),(1628,4501514510226281676846),(1630,982956429866881765612858974229),(1632,55528894357545),(1633,9445746396616157954208),(1634,140202431127709),(1635,1148545463832207567),(1636,7932987261437885997188),(1637,34156176033039613593534470),(1638,2147663877),(1639,3020234784),(1640,140202162446502),(1641,1783483732729380896),(1642,1148550411634647175),(1643,15053020599040051101772),(1644,3910988997042844729366),(1648,554004883889045550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731451,get4 s2731451 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731451 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181c510844b178d 0x1ce40298443028e 0x14e095803f003a 0x15e00e8cc50e71) (w 0x14c2e582ad0e5d 0x4ac2e3801d0e72 0x22440768be880a7 0x14c22188e9196a)) (q (w 0x7439c805716ea 0x14e232812b007e 0x14c36984710e59 0x224c2ca873680af) (w 0xcc4303836f107e 0x1d4c180841d0bfa 0x1cbc06586ab064e 0x5d423285cb08c6))) (q (q (w 0x3b451080530da6 0x32d41a4844311d2 0x7439c812b00ae 0x34429786708167) (w 0x46408e847308d6 0x1ccc0598b750762 0x14c3698175007e 0x7439c88e901da)) (q (w 0x273201fc0570886 0x9c42c3405388ee 0x25644b68ab880af 0x36431240b389ca) (w 0x32e1d989dc8177 0x3172075c48d1511 0x3092095c2f30482 0x1faa0a3c8270b76)))) (q (q (q (w 0x21bc00fc0d9003e 0x18540ce8526848f 0x15bc41c86a104fe 0x1d41b88b5f0696) (w 0x29046158200833b 0x212c08d42ad8516 0xe0e06b86da86cb 0xe1e06b8c790d6d)) (q (w 0x10f2208c4fb0f39 0x16f45bc44138212 0x26aa20ac42f0852 0xeba1e6c363079a) (w 0x472044c33d0112 0x10660788a9d0982 0x1c1221ec1910d21 0x38c01e444b821a))) (q (q (w 0x11be145889288d3 0x1944580840b0859 0xfa41ef86650cd6 0x149c4178027037a) (w 0x10f2274c28b106e 0x2012312c0dd01c6 0x9642c883bf08aa 0x24ac19285f30be2)) (q (w 0x1ff42eb85e5073a 0x11dc23e84e68be7 0x95c1cb863088ef 0x24f419583270bd2) (w 0xdac50d466f929a 0x1cbc49487368d23 0x2b7c1ce88028d57 0x11542eb87fd0bca))))) (q (q (q (q (w 0x1ef41df85d70bce 0x17045c446ed91f2 0xd241b383688ea7 0x13dc27985bd085a) (w 0x23d452987d486d3 0x1e760c58a0889ef 0x643568403161d 0x5d40be86070956)) (q (w 0x1db419386fb02e2 0x4408687050dee 0x43618080150016 0x132a382c10f064d) (w 0x1e2e3e184c90f16 0x1f7e1648b9f0595 0x23ba0edc1db0a11 0x20a437647f18b6e))) (q (q (w 0x1bb639283090e66 0x1874311833517a9 0x15b43f986531062 0xc9411d85e49007) (w 0x24ec27e82c69053 0x124440184230552 0x14e43de8905121e 0x200a211c50d069e)) (q (w 0x17b458187b90816 0xd3c2868423061a 0xcdc1b744238a72 0x19b41e183b70aaa) (w 0xe5c53b44fd8a72 0x185a401c8310c46 0x18c427e83b716aa 0x10bc214840b081a)))) (q (q (q (w 0x193c558869d1172 0x5aa27ec6530caa 0x30d42254843824a 0x21762558b9a90a7) (w 0x31623cac4a50f29 0x110c01948658312 0x242625c8b569203 0x2f7a106c0e50419)) (q (w 0x14e44c6490b86b2 0x239e0c288e6921f 0x30fa48ec34b159d 0xc1c4a8492781a6) (w 0x1eb603a87ac9253 0x19ba49dc93919a5 0x9340db466f9272 0x181c63943ad875a))) (q (q (w 0x2ce429e837c9273 0x3d407880f71602 0x253e25581dc8a7b 0x48c4a8c00d0879) (w 0x12442b74953824e 0x25665a586a906fa 0x124414f8c4f15f1 0x179a4b1c5d70926)) (q (w 0x8e4279498d88aa 0x11fc22486ce933f 0x26962518a208d9f 0x2a1426d83f70c15) (w 0x26ce20189ba9357 0x19b24dbc3b91631 0xeec353840b066a 0x22e219ac56f0856)))))) (q (q (q (q (q (w 0x5aa2b7c3b7076a 0x324091813f0256 0x96c12f85088193 0xdcc0de83708d4f) (w 0x26ee24f8cae837b 0x241a4e6c36d09c1 0x184415480c105de 0x8f40d586370c36)) (q (w 0x13945c589610046 0x49c23c84628183 0x8841818cd88357 0x16c25d4225844a) (w 0xf3c051827106c6 0x3dc43440a38fda 0x18aa231c18105df 0x15d42e944bb824e))) (q (q (w 0x18ae25885fc8ba7 0x225a3f6c1a10c41 0x1db24ecc98f10f6 0x7e417489dd8782) (w 0x18744ec49e181da 0x2f44f0872501e6 0xd2441b8851004a 0x24f426484850882)) (q (w 0x3b40c08733129a 0x1ca42e38729007e 0x464646811e93b3 0xdf41f18a2a93c3) (w 0xf8e576848b090e 0x2f624f2c551053d 0x14fc3544a09891a 0x282e2de8c9a8a7f)))) (q (q (q (w 0x3b42af89890a11 0x2154392831d11ba 0x21642468739069e 0x12141a788550e4a) (w 0xdca4c4c48d0e72 0x1a8c32d852f07ce 0x121c4c48a0b0d42 0xd3c399848d0916)) (q (w 0x131440c49899522 0x190c012841510a2 0x1eb433889f706e2 0x44c07b80cb07ce) (w 0x1ee421785bd0816 0x44e1a787331312 0xa7c4a382811315 0x185c20a83731336))) (q (q (w 0x19c407a86430a5e 0x200c653856b11a6 0x103420585b90e66 0xa062de834f0a06) (w 0x196c2978c6d06e5 0x13162b886a10d46 0x18543208c7f1535 0xdcc417802100d2)) (q (w 0x181c26283b7114a 0x1cdc39982810e72 0x974206840b0e5a 0x16f41a785070a06) (w 0xec37c81828503 0x19b461c41838c0e 0x13ca2b8c46b08e6 0x16dc2ec825f033e))))) (q (q (q (q (w 0xedc56d88c3064a 0x2444040828b012a 0x10aa0cfc7330a8a 0x16e42ec85db0a7a) (w 0x15940e7850489e7 0x159601f87288a7b 0x23a40c180ed18d1 0x60e00e84430e72)) (q (w 0x18562af85751781 0x1cac30a86071111 0x67c39b80750306 0x1f12350c7390c2b) (w 0x2a4447b899b13ca 0x1a8e39987310e76 0x25641bc8081166d 0x2041ba43798c42))) (q (q (w 0x13ac31140818666 0x34405f824f0b86 0x2a74206811b0922 0xd4419b83791602) (w 0x25642eb882f0d8e 0x251a05fc0750102 0x4741dd849102fa 0x1ccc04089591602)) (q (w 0x25044b8865486f3 0x256405f837912fa 0x1a842eb86a309f6 0x1cac04084bd0e66) (w 0x67c39b87290306 0x2c6c39c40bf80ea 0xdcc1f0856f0d6e 0x2fc1d8834b00a6)))) (q (q (q (w 0x1cdc39481830e56 0x25e205fc075033e 0x13b40ef43798696 0x13cc32385c3137e) (w 0x1ccc30e8b3913ee 0xde4040819f0226 0x77e03a80bf0e5a 0xeee0d28ae703fd)) (q (w 0x3dc213842503bd 0xd441dd8a4701e2 0x1cdc2ba80750692 0x2fc39681130e62) (w 0x14c58d40bf833e 0x15bc39686b70e72 0x19c41d883dd07c2 0x77e39984290816))) (q (q (w 0x19c439684910d41 0x1ccc0ef83b515ba 0xdcc394819f0e6e 0x77e41b833300ea) (w 0x5cc1da840b128d 0x36c217842d02ee 0x185c45b806701ea 0xdcc19981df0c4e)) (q (w 0x1ccc54788371336 0x1cea0b9c075033e 0xcf420e417789f6 0xf863f789f483bf) (w 0x22fa14ac29b0529 0x743944425830e 0x1cb2275c739084f 0x159440c44f38302))))))) (q (q (q (q (q (q (w 0x11b433645658e5a 0x188e0c08c8b103a 0x191e07b891d02ae 0x22e2350c5bf1229) (w 0x14bc08e46a38abe 0x1fbe4bf86208df3 0x197a40cc48b1921 0x25cc50487bd01aa)) (q (w 0xb04399848d0302 0x1c2a444c7390cbf 0x10bc0768b83105e 0x1ef44db856f0602) (w 0x328437a48bf8926 0x144c2af85f10602 0x23a60f48523083e 0x23a24acca330da5))) (q (q (w 0x2ef2474c7370bae 0x67411b833501da 0x67627d8a9d1072 0x5d44598067193d) (w 0x21ca19ac7330da6 0x27cc14f48738116 0xcd409789798ffa 0x175c399819d0922)) (q (w 0x22fc47482e90e16 0x8b4318419d910a 0x157c1298803155a 0x1cbc55f8bab1722) (w 0x175c3998827125a 0x22240ce83c30b1a 0x121458742538e72 0xab42af83db1172)))) (q (q (q (w 0x225c1a481cb0a36 0xa2c274860b030e 0x16343948733066a 0x67c03a88850e72) (w 0x67439682530e16 0x1caa0cec7391112 0x67639c819d084e 0x251a129c40309b5)) (q (w 0x1f6c0ce42ad8ade 0xbc0df433583d2 0x293414b824500f6 0x16c61b81b3042e) (w 0x1ee0f48a6d0a3e 0x1e40dfcbe30d6d 0x1ada122c33501da 0x1cdc13b829707e6))) (q (q (w 0x1cbc0f4858b042a 0x1bbc0ce833500f6 0x1341228c4687e7 0x311a122c33507e6) (w 0x15141b443f3809a 0x42c11843698e56 0x1cdc07683691262 0x6640d883f30b16)) (q (w 0x1ec39781e9048a 0x30dc377819d066a 0x67203dc19d0dde 0xa1c1954231970a) (w 0x8c60848230848b 0x864125819906d1 0x1bcc02d824305ba 0x1adc14b872b0dea))))) (q (q (q (q (w 0x8c427a872f1106 0x2a7a121c19d03d2 0x257c01884bd07be 0xcdc2a38485159a) (w 0x17ac39989d10d56 0x1cbc39b8545110a 0x92c2de8b728497 0x90c18d82dd01da)) (q (w 0x7a4118872b0dde 0x90e39b84f5033a 0x3b412585b71185 0x7a4118872b05ba) (w 0xc6c27a872f0e6e 0x2122118c19d0dde 0xc445ba8959011e 0x89c318866108a6))) (q (q (w 0xf6c1ef83e904fa 0x157c2c085970b32 0x89e11b85eb0e66 0x18042fd84ab0c1d) (w 0x8441098231044e 0x220c35b8adb0486 0x1cdc27a872f0a8a 0xb040ce807b110a)) (q (w 0x6743ad819d063a 0x1064314885080f7 0x18543968181006e 0xd441dd8223127a) (w 0x5cc5288349017e 0x15d4394873300ea 0xde395819f0e6e 0x2fe03d870b033a)))) (q (q (q (w 0x2fe05f84f50e5d 0x1cb40c089d910d1 0x1cdc0b9c0750306 0x1c2c2e5872f033e) (w 0x1ee03d80bf0e52 0x321c4b183050861 0x1cc4394801d0e56 0x28dc1fa40bf8e6e)) (q (w 0x19e411d824f13be 0x194414f85e70cca 0x1cec54b88031562 0x2ab42f884930616) (w 0x1cc4399822d1172 0x1ca400e85d70e56 0x1ec05f84bd0b1a 0x67614087b88307))) (q (q (w 0x1ff4127812f12b1 0x200c0ce84910bda 0x12f42c687330e76 0x15ac394801d0e56) (w 0x2fc0c1807b0e62 0x197c39540bf80f6 0x1cb20c1c729003a 0x133205fc183017e)) (q (w 0x67623881838cde 0x205401f81130e55 0x116c24c42118992 0xf9c10880bf0e66) (w 0x1cac01f84cd07ba 0x60403d87310e52 0x14bc56e42138e5a 0x20741f7846d06e6)))))) (q (q (q (q (q (w 0xd3c08982279522 0x1cb40c082110426 0x1ca403d87310e66 0x1a464989de8227) (w 0x1ccc1b9839b00de 0x1cdc58d86b68423 0x32c1b9821100e6 0x1ce43998a91171e)) (q (w 0x119408984bd017e 0x1cac1a7883108aa 0x1ec3988729007e 0xd3c3f885e68423) (w 0x1ca43ca831d0e56 0x1cc408980bf0e72 0x846108848500f6 0xd2439d8cb50e55))) (q (q (w 0x95412c85088427 0x1ca2118c6a70652 0x2a52121c1130f2a 0x1cc43dc85bd14aa) (w 0x84405f873900f6 0x1ce425582430e56 0x178a03dc113017e 0x2fe23684c7072e)) (q (w 0x80a089c3070c35 0xa0a101c021004e 0xdc39842118a9a 0x5cc395873918ea) (w 0x1ec392870b0e52 0xf2a01bc7290796 0x1c2c01b8737033e 0x221c39540378e52)))) (q (q (q (w 0x1cb43928037003a 0x4c201bc72900f6 0x4b2098c72d00f6 0x122c07b842f0766) (w 0x4b6396807b0e4a 0x33343108691151d 0x325407b811d161a 0x1cb40ab812d0e66)) (q (w 0x1cb40c0807b0e4a 0x2a3a096c72d1436 0x2c3431489cf02ee 0x13cc08e8119199a) (w 0x3dc096846d08e2 0x7e403d87250e66 0x273a01bc72d006e 0x3e4310840d11ba))) (q (q (w 0xdc2b2872a81f3 0xf9c24c8b3b025b 0x286c1da81310e66 0xdc395803f025a) (w 0x1bb201bc7290e5a 0x175c4148a1d0846 0x1c94184801d0e56 0x1caa00ec72900f6)) (q (w 0x1c9424284a305ee 0xdc0ee803700f6 0xda01fc01d0e72 0x15d401f812d965e) (w 0xfe00e87390c0e 0x32cc3954131806e 0x3b407b891502e7 0x4b416382cd0b7e))))) (q (q (q (q (w 0xdc03d872503a6 0x3b407b8172825b 0x4b42af8acb0a12 0x1ec39281d3006e) (w 0x1ce430381310e62 0x4b601b870b003a 0x128c3ea82130e51 0x23fa098c731006e)) (q (w 0xdc25186070dde 0x87c02781f682e7 0xa6429481b3042e 0x5dc098872e82ef) (w 0x1ec44282e502e6 0x4b62be855f025a 0xdc098c4bd0d1d 0x1ec39587250e62))) (q (q (w 0x4b62f5812d02e7 0x4b444585eb02e5 0x13ac096c0370c0e 0x1cac07b8aae82e7) (w 0xc240b9807b0e4a 0x1c94398812d0e72 0xfe01b803f00f6 0xe1a096c47f0751)) (q (w 0x2fa408c86d30312 0x8120b9c03702e2 0x329431482ab048a 0x47466681c300ea) (w 0xfc39b87330232 0x5de03d872501ee 0x2d1c21583e9153d 0x16e42ec82330b3e)))) (q (q (q (w 0x67e413854d050e 0x6ce2ec8b6f0f95 0xf2a0eec54b0bc9 0x77454f84551102) (w 0x3dc0cf834b0366 0xfc39b872b0e52 0x1ec3928037097a 0x102c5fb41b38e66)) (q (w 0x8cc216832303ba 0x1ccc07b81b3162e 0x1c9425e868f02ee 0xfc39b803700f6) (w 0x102c65c41778e56 0xc0c183834b0b72 0x5dc17b842f0856 0xfc39b872b01ee))) (q (q (w 0x9ca0bbc07b0e4a 0x1cdc5f186b70d36 0x1ce401f81770946 0xe244e0403f806e) (w 0xfc0b98af68367 0x128c03d872511fa 0x1ee39c803702ee 0x27c44982770051)) (q (w 0x4b402981010da6 0x107c26887290fb2 0x1ec0c481770946 0x14e39c803f006e) (w 0x624029822f0e51 0x6fc01f803702ee 0x3b460a8728807f 0xdc39c8177007e)))))))) (q (q (q (q (q (q (q (w 0xf444fe401d803a 0xfe2538bb0806f 0x276a029c3991075 0x187c314407b81de) (w 0xaa418682f08203 0x1d4c48f41738bbe 0x6fe2ba8b2a82ef 0x7de22b8cc51565)) (q (w 0x59404b80cd0cfd 0x57c21f8942819b 0x19fa0afc08d013e 0x250a109c703020a) (w 0x8be662821f8972 0x84c3a180ed0fe9 0x8bc122c79b0487 0x4ec066815f02d6))) (q (q (w 0x23409b8185010a 0x127c25489428497 0xa0608389e684e7 0x9cc3c2824b0eee) (w 0x614066815f02d6 0x4dc09d8085011a 0x12d42578942819b 0xbcc04580e0826f)) (q (w 0x2ac1ec40cd819a 0x9a4138805f0157 0x41c009816d06b6 0x204c0a1867f024e) (w 0x2740668085030a 0x59a070c08d026e 0x4dc07081390502 0x274042808d030a)))) (q (q (q (w 0x4ee443874281c3 0x1e140b3889d0489 0x11ec23f81391286 0x16ac13b8aa48273) (w 0xfe4132415f901a 0x9d405683d8848b 0x1e140af879b0b0a 0x16c02c8743048a)) (q (w 0x4c0aa8213009a 0x27409c88130cfe 0x23404280cd030a 0x1440554059824e) (w 0x17c1e280b68157 0x9a413882630156 0x49c009805902da 0x4e440981430cfe))) (q (q (w 0x334042808d030a 0x1660708777013a 0x83c109815f0e85 0x2140c2826304c2) (w 0x1e143cd8777013a 0x2ae23d887e80bf 0x2a402788cf0275 0x2a402f80b68153)) (q (w 0x1e6c0708777013a 0xf4c1398785045e 0x3340558943078e 0x17e02c808d030a) (w 0x17c33f87030275 0x8bc139879b0f0a 0x234070877700b2 0x12e40b54059810a))))) (q (q (q (q (w 0x4a44c3405f96ee 0xc4c3a188870eee 0x49437e884302ce 0x1bf4189813a8153) (w 0x2b41218164815b 0x1e6c05481370eee 0x50c23f878500be 0x1bf402c8235024a)) (q (w 0x250c04f80850116 0x2340c280cd0156 0x1e6c517874280b3 0x59411780ed0426) (w 0x4d4046818502d6 0x19fc04b80e7003a 0x17e042805901be 0x4d40c28a4302cd))) (q (q (w 0x19fc04b80e7003a 0xc04042805901be 0x1bf402f83130e86 0x28fc3bb40a98116) (w 0x1d0c3cd80a9026e 0x7402f831316ee 0x22c37e805901ce 0x262a02cc767011a)) (q (w 0x1d9a02fc63104fa 0x120c3b340a981be 0x250c66287668157 0x1ff43cd80ab015b) (w 0x27c054814108ca 0x3360918059030a 0x2d41d083c71285 0x4fc0a0812b08be)))) (q (q (q (w 0x3340b380a90dfa 0x3360918059030a 0x1e12070c3f917b5 0x2d403080e10c26) (w 0x31c0648141015e 0x334076815d02c2 0x48c02c81850dfa 0x33622f821e8193)) (q (w 0x3340b5809f0159 0xc243cd80ab030a 0x12a40b540ad8eda 0x2b43c28bdb013e) (w 0x3fc06387430282 0x3240918059030a 0x117c0558942815b 0x48c0b2809f02d2))) (q (q (w 0x2a40a040ab830a 0x1640c280ad0156 0x77a054c0c90246 0xaac23040ab88fa) (w 0x31e25681b2815b 0x32607280df0879 0x99c3f5811103fd 0x2a3418680ef01e6)) (q (w 0x6aa066c1d3101e 0x96c60240e1893e 0x3be15187cf0596 0x3ce3e984711059) (w 0x4a61be8add07c9 0x4de08581030879 0x136027804d05a9 0xae2027c2030f89)))))) (q (q (q (q (q (w 0x4ee14f8139847a 0x208a0aac4710db1 0x8a44e4858707ae 0x57e06c8aaa82bb) (w 0x58615a80d315a5 0x320d5c4b10ae5 0xf3c58e41b3867e 0x80e004836283ff)) (q (w 0x1752107c187036d 0x2fc402b84350bee 0x1bcc2898a5b079e 0x7a4171852505ae) (w 0x314c409819080af 0x36406987ee8427 0x15e02b8c60843f 0x1f02114cbed167d))) (q (q (w 0xffc271422f86b2 0x9162e4801c8487 0x1d74125c5c70e21 0x9962e3876684c7) (w 0x91402b85c504c6 0x98e3ae86de80af 0x264a138c1a3111d 0x1dba138c27108ca)) (q (w 0x15e02b82738b8e 0xdf410fc21f13c1 0x132c3e1846707ba 0xc00e42818992) (w 0xdfc1fb855c8507 0x86c3b142f3963a 0xc46465844705ef 0x7fe30481ff05e5)))) (q (q (q (w 0xbce2e285c705ed 0xcd624084790019 0x145c2bb81090405 0x15c29082d10a26) (w 0x15c2e385c50622 0x7fa101c5c70e7a 0x40c34041ff80b6 0x144c02d85771302)) (q (w 0x148410185c70a2e 0x19fa02dc2d100ae 0x7bc07f89f110ee 0x111c5f885170396) (w 0x7402d88cb03fe 0x17141018c610b92 0x15e44a80570a42 0xbca02dc5c505ed))) (q (q (w 0x1cf444a80571432 0xbec0a440578b8e 0x546084815083ff 0x218c101cc011689) (w 0xd2c27e42d180ea 0xc464b882f79072 0x47c06980d905a1 0x99403a81810346)) (q (w 0x171427d8003003a 0x3182001c24b00ae 0x318417183a705e6 0x171c10d40038006) (w 0xe0018c610b8a 0x15e36c80e307d5 0x1efa0cecb3b0339 0x3dc08e421b890e))))) (q (q (q (q (w 0x3462581de85a3 0x2adc021811c83bf 0x7e406c80d301ee 0xb2c0c08ae3060e) (w 0xc27d82a301ee 0xcfe04f89228087 0xc07b80431409 0xd4618183268087)) (q (w 0x17a021c0430489 0x17a449e85450a96 0x9540d4405f850e 0xd6e25b83d48353) (w 0x2da407d80230c39 0x26f415982b515b2 0x3ee151880f0596 0xda618483070411))) (q (q (w 0x2b616480ad0599 0x20221c3c5cf0039 0xe5e2a2883f14fe 0x5aa1ccc30903f5) (w 0x10ca1cdc09d063e 0x48c1cd82f905f6 0x22c17c43a181ba 0x25421d3c39b027e)) (q (w 0x2f6c23c83a98026 0x5c1d443b38902 0x90e0c582428753 0x90c4608a170751) (w 0x2acc45e43bb8316 0x21420443c79182 0x2600489530282 0x28e28b80a30a25)))) (q (q (q (w 0x21ba1e5c2550ef9 0x12bc56343d180de 0x91463d800287a7 0xfbc2a2803087af) (w 0x22344d385d30ede 0x149400183010612 0x1d9c3fd87110eda 0x17142e382450006)) (q (w 0xf962e386d88063 0xc9c232817109b9 0x182425283090ffa 0x1dba1f5c4470006) (w 0xc9a1f5c3eb125e 0x17f426e830102e2 0x128c1178a810766 0x111c1f5888d0c0a))) (q (q (w 0x171444a85c707ca 0x171c3b183d70062 0x1a405d8c068063 0x3dc151811d0232) (w 0xc427d82ef045f 0x2e82177c2450006 0xb2c0e6864f197a 0x93a0e6c2a301ee)) (q (w 0x194463543d78696 0x9962e2826487cb 0x1a9419e80790079 0x6dc0a089250246) (w 0x120c04686ff019e 0x331440b85810752 0x1b740cc86c1111a 0x5d4159817d147e))))))) (q (q (q (q (q (q (w 0xc12282a3055e 0xc417781710b1a 0x10e021803087d7 0x165a1f5c3eb0ec9) (w 0x157c1d984df07b6 0x12ac40b85810c0a 0x5d451f86d9111a 0x9142c680310006)) (q (w 0x9942a282ef02e2 0x92c02185c707d6 0x1c44367888c8087 0x5d451f87150da2) (w 0xc400182450302 0x1d74021852505de 0x1792021c24504ca 0x30940e6424b975a))) (q (q (w 0x32f432741cd8546 0x9961518c250dfe 0x22340018a3f0489 0x10c1398a810062) (w 0x10e45cc8b288007 0x12943bb40318946 0x1d2c44186b88087 0xfae0ba86b085df)) (q (w 0x1502089c3030225 0x12ac65643f388ca 0x27e2206c71f090a 0x3e220cc7170662) (w 0x3dc666811d161a 0x108e25c8c5681f3 0x109e03780d90235 0x138427184a708ed)))) (q (q (q (w 0x139c24e84dc8863 0xec21883f708ee 0x2dc014807c8863 0x2bc0288bce8867) (w 0x10d601b808b1046 0x2ad206ac0d50e91 0x77423a445b81ca 0x117e2dc840b1082)) (q (w 0x10b4215834b1679 0x14bc08e817508be 0x19dc33e86430afe 0x12f40cf8b690c9e) (w 0x1c6c27d8003089e 0xc0c38980f70e3e 0x1c52216c3070612 0x102c4ae81310c46))) (q (q (w 0xd3c46e842f0b7a 0x1c7c38d842d0e32 0x10b6184871301ee 0x7220ac34f0829) (w 0x12840e4445f81ce 0x120625b8b7088c3 0x143a250c84d0039 0x1322253c389095a)) (q (w 0x180c50944ad88ce 0x13e404b8952898f 0x1346432816902da 0x2e92073c0e703fd) (w 0x2df20ffc17501ae 0x52c19585e50472 0x51409580b489d3 0x58c0ad83a9011a))))) (q (q (q (q (w 0x62462484db093e 0x56e1ff8c668257 0xdd20b1c5cd0039 0x72275c05307d2) (w 0x6bc00e42fd85fa 0x6ee0dd801c835f 0x72170c2e10039 0x1f4400e42bf857e)) (q (w 0x13d63dd801c89e7 0x72071c0e30039 0xaf400e40dd81ba 0x6d60da801c857b) (w 0xba216fc2df0039 0xabc17242e9855e 0xbfe15782fe85cb 0x7215dc2bb0039))) (q (q (w 0x236400e42fb85f6 0x146e481801c8a1f 0x72290c9b90039 0x3a400e452594c2) (w 0x15064d8801c81d3 0x7217cc2f90039 0x2bfc00e455d90f2 0x6de15781b68acb)) (q (w 0x72234c4690039 0xabc1d645738c4a 0x15e02b801c875b 0x72107c2af041d) (w 0xe9c00e42af8742 0x76073801c8743 0x1da2073c4010171 0xdca1d3c7710006)))) (q (q (q (w 0x46a2bbc56f136e 0x3fc3494585900e 0x172c3bb4587820a 0x99a2d5c92d0b17) (w 0x3646164267861a 0xbec45182f8861b 0x25c09183808b93 0x108c0b681690dae)) (q (w 0x112c18e8bbb0976 0x21642af80948703 0xe6c17d45cd8516 0x1ac30e439b8742) (w 0x11e43ce406b90f6 0x34462043a1893a 0x173e06b8bea893b 0x1a5c30e899b0aa9))) (q (q (w 0x1fcc30d8653159a 0x14040ec82a91006 0x23e42b682cd0592 0x1b622e9c7bd120e) (w 0x11ac5d345d59466 0x17de3fe88f90f7a 0x17de2fb84730ff9 0x1ff414f8b3b13e5)) (q (w 0x188e0c38aa88c2b 0x267a163c6a1058d 0x4bc30a46258476 0x23e41df85d50cbf) (w 0x1dac18487bd022e 0x185c3e186708cc3 0xa0a337c0d9021e 0x128c4e6467982c6)))))) (q (q (q (q (q (w 0xb1e0e982c68d23 0xb1c1808b8d16c1 0x10ce2018432858f 0x187234bc19b1699) (w 0x364069853514ca 0x1a8603a869b823e 0x1794355c39d0aa9 0x268c3c546b18bce)) (q (w 0x195434e86b08d6f 0x1a840cd899112e6 0x18c2350c5d70302 0x44c5c946cf92de) (w 0x1bb61468a788da7 0x97e12e825f101d 0x17a42ed85450cf5 0x1aaa33dc5e714e2))) (q (q (w 0x88457e8adb0346 0x1324245819c8d57 0x67638987150da2 0x6842df853d0d65) (w 0x14f615c82b50336 0x1c54368817b0339 0x67625e812f08e2 0x76e1ab8ca903b5)) (q (w 0x1c54377c4ab16b1 0x58c38b46f3833a 0x176c17688c30fa6 0xa1c13e8327132a) (w 0xb0438d81750656 0xb62176c71f0bd6 0x24400e86f585d2 0x9ac02a8835087a)))) (q (q (q (w 0x1c0c18e82dd02da 0xccc1eb82328dfb 0x2b3441f88c30bd2 0x1c7c17685450a8e) (w 0x1c6c5f186b51636 0x1c5c3ca8713097a 0x6e4f8801b01da 0xbb63ca86f305d9)) (q (w 0x1540fa81bf0df9 0x6c16e816d04d6 0x11fc255831d0dd6 0x172c17686d1030e) (w 0x24d4449824e8037 0xe7438d8c1d0476 0x15ac2eb85e7053e 0x1c6c32f40559172))) (q (q (w 0x29ec45c81f58926 0xa7c0a581c684d7 0x1c6c36881750bce 0x71e182830b0bae) (w 0x9ae45c849304d6 0xd3c214840b00a9 0x185202ac26b0bda 0x1ef424684931466)) (q (w 0x7d202ac71b00aa 0x71c51941f5891a 0x71e24981f50da2 0x1ad206ac0d5064d) (w 0x1c320fac9e31636 0x7d45b4826b8036 0x1c8c3038a0f08ee 0x25fc180885f01aa))))) (q (q (q (q (w 0x174438d8175064e 0x1b444d68715153a 0xd940b8825281ab 0x1cc15641f58232) (w 0x1074198837106de 0xd2440181f5019e 0x24e424d88a90e46 0x163425e871b08a6)) (q (w 0x94e22188a708ee 0xe1c6648a2f0e19 0x181c20e80ab0e46 0x1bac0fa84d9019e) (w 0x2ae1fe80ed0886 0x11dc12984e7094a 0x7d60768443114e 0x100c0968a010da1))) (q (q (w 0xe1a129c44306ca 0x115c36842ad81ae 0x3b412983f7055a 0x11dc05584e684a7) (w 0x2ca2055c4a504a6 0x2ac1c482538936 0x129446b844303ea 0xa8c3e986d08157)) (q (w 0x32d451080e908b6 0x1c3425284430dd6 0x3b446b40e98f2a 0xcc409e871683eb) (w 0x3a4156c41d0b96 0x2ac38f844308ee 0x10742e5841885db 0x179c2ec805e86cb)))) (q (q (q (w 0x17e368871b1126 0x1c7c1b2846508fe 0x229c38c83b10156 0x2ae074844305da) (w 0x3a623f818b1891 0x17c3fe8b210e3d 0x12a462484e108ca 0xec41fc80e90312)) (q (w 0x3a63038a0e80bf 0x1ff4239846b1841 0xa1418080e90e46 0x5e451b83270e3e) (w 0x1b441d8871b0682 0x26aa0bcc05f0d6a 0xa162f584a9030e 0x1c8c2ad88830e3d))) (q (q (w 0x1ad40bc847f050a 0x1c5a02fc5d100be 0x15414f85cb0622 0x2f641c8858d0e36) (w 0xff451e848512d6 0x1c4c2eb805f09ce 0x3520bcc0e10156 0x2ac3898179038e)) (q (w 0x33c27486b282f3 0x84032841d070e 0xdbc1b982310662 0x1ad449c8719069e) (w 0xf6c1fe840309ce 0x5c402f84770e36 0x5e439186070862 0x11dc63b80ab0e26))))))))) (q (q (q (q (q (q (q (q (w 0x5e4391860700be 0x5e62e5871680cb 0x6c3688cab0e19 0xea44dd860b108a) (w 0x309c35a83ff0312 0x11dc2e882ad019e 0x1c4c032871f00be 0x103438c42858156)) (q (w 0x1c34096812b1942 0x116c61386ff0d6a 0x11dc37580cf08be 0x2ac389806500be) (w 0x12ac305412b850a 0x1ad4096818b09c6 0x4ac20e8331119a 0x1c7c02f84770ba2))) (q (q (w 0x1c8a095c28500ca 0x25fc42f8c390956 0x5d438d8485153a 0x1b441a086b5140e) (w 0x19438f82850256 0x2ac389805f08ee 0xf0c2b887fc80bf 0x10b4386801b0e46)) (q (w 0xc9c2e8871b0e3e 0x2ac389805f02ea 0xb1454881da80cb 0x157c2ba8719069e) (w 0x71c39186070bfe 0x95c03280d5090a 0x224c0ba83270602 0x19605587130da2)))) (q (q (q (w 0xe840c58a4509cd 0x9aa06ac0611096 0x3a406a811d01ee 0xe740a582f681ab) (w 0x1ff414f8305038e 0x35439185d700aa 0x1c6c13b832304ae 0x19405587130ba2)) (q (w 0xbda06ac3010b1a 0x15440bc412b8bae 0xc140e3839d0256 0x2ecc02a87fd053e) (w 0x1ad458d87230bae 0x1c6c06a832b02fa 0x19423f80ab0e26 0x71c3de40d58b1a))) (q (q (w 0x5f435a8b1b0e46 0x2ac38980d5064e 0x5e2032c06508fe 0x19438f8723125a) (w 0xaa402583ca81ab 0xb340cf8325162e 0x3dc098842d0592 0x12f438d801b0e1a)) (q (w 0x17442f5871f0e26 0x35402f80650156 0x18c441388048037 0x2a1c02a896b08ce) (w 0x282453d871b136e 0x6c38a848d017e 0xfbc402405f8bae 0x60402a80eb0996))))) (q (q (q (q (w 0x2fc5048a7b0e36 0x202c20585d7091a 0x15600d871500be 0x6c38a81811031) (w 0xc7437a838680bf 0x19607680f70e1a 0x333408e80450c41 0x119c1be8065085e)) (q (w 0x1c6c54e84c90f86 0x1540c087230ba2 0x2ae02f801b0e2a 0x265449d8a6315b5) (w 0x34c12b86170c42 0xe1c3b684e90656 0x464055805f0e36 0x60408e8069199a))) (q (q (w 0x35600d871500aa 0x13a406989db0ef9 0x24a411282a310c2 0x4c61a7820481d7) (w 0x11b456e80f906f9 0xaac5478131129a 0x1a406a80eb0c52 0x1c6c08c8ccd023a)) (q (w 0x17c0c0841f033a 0x6c38a80ab090e 0x174402a872300ca 0xa3c4038be280ab) (w 0xee44ca88c7048e 0x17942f3846d14c6 0x199c32a81810f16 0x95c30d86570c9e)))) (q (q (q (w 0x1c6405981ac80bf 0xad44af80d901a6 0x18ec02f85bb0566 0x1c6c3c5864f090a) (w 0x95c18087230ba2 0x604274876d0656 0x26a4386405f8e2a 0xba43b6805f0606)) (q (w 0x6c38a85d10e46 0x1b3a02ac0550e26 0x11b4233823b12e6 0x17940c08bb30656) (w 0x12b202fc5d70ffa 0x1c6c02f40658912 0xe1c02a801b0e2a 0x15624189c28037))) (q (q (w 0x2ae4f484851369 0x6e00d85c70e41 0xa1c159823d0b31 0x3ae0258ac281ab) (w 0x15341438b7716b5 0x38c0a440f9846e 0xf7c2cb4131810a 0x676223825282f3)) (q (w 0x67e2b6830b11f1 0x71e4a082550a91 0x67600183890339 0x1f3a081c1030881) (w 0x1c420edc80f008e 0x12a4617401b8036 0x8964698780840b 0x2cd2035c06b0ca5)))))) (q (q (q (q (q (w 0x1f7c3e78641060e 0x9561518005017a 0x1ae183830300d5 0x323c135c61d0a69) (w 0x1e403b875e850b 0xa2c05782ab8036 0x24d43c640af84ee 0x8b41858ab0855b)) (q (w 0x158457989ed1616 0x134a162c5d7104e 0xef2176c671128e 0xbde2b7856b0926) (w 0x68429e87c51575 0xae42df82a5054e 0x128c11f4311856a 0x17ca11fc4470a16))) (q (q (w 0x2fd428b43418612 0x12431743658a26 0xe86036811e86df 0x227c29289ef05f1) (w 0xd240e58866877b 0x15d407b85110a26 0x6a60d4880e8797 0x243a1e9c4b507a5)) (q (w 0x16ec4278a1d077e 0x7fc12b86b287af 0x4641958041064e 0x27aa020c0d7023e) (w 0xbea0ffc3ef0a8a 0xb7c5ae82d703c2 0x17ec200860e881b 0x2741368261016a)))) (q (q (q (w 0x53a05ac483003a 0x2d4a0a7c4b91896 0xc740b68541013a 0xb041f58b110956) (w 0x9b60ba85eb02e2 0xfae0a4879d0ae5 0x1f72136caef04d9 0x1d92136c26d05be)) (q (w 0x108c563808d016a 0xc7452781ab0942 0x9b436e86fb0d82 0x5d40c0817d02e2) (w 0x9b61c38764816b 0x103427a8a150879 0xef2200c31d05be 0x2c6c20184b300fa))) (q (q (w 0xc74356843d01d2 0x18ac00643bd8802 0x12ac30380e90c46 0x1da454b8766881b) (w 0x52423f81630ec6 0xbe417d855f0122 0x38c0058be10c02 0x156220cc1710956)) (q (w 0x113419e83af02c6 0xf2214c093147a 0x10a41ff839f00fe 0xbf415d809301c6) (w 0x3419a80930292 0x38c20082e10832 0x3fc1de840d0976 0x9b42558109020a))))) (q (q (q (q (w 0x5c40be8181016a 0xf8442c407f863a 0x41407f840100fe 0x2d413684ab063a) (w 0xe1c36c407f8302 0x1fe0ba807f016b 0x2f74104825d112d 0xa2c07c8adb05ea)) (q (w 0x1b8c36f86e50a8a 0x58c27d85eb02ea 0x6c25581bf0896 0x3e603f831d0aca) (w 0xd9215dc5cd0035 0x11fc00e853303da 0xaec3618767010a 0x1594001844b02c6))) (q (q (w 0xc7465084ab037e 0x11fc551801c83db 0x12ac36480850ede 0x12ac0df81ed0896) (w 0x6fc21e80f902fa 0xc74650810901fe 0x7603f81710956 0x38c3b2814f12bd)) (q (w 0x6043608ba3010a 0x7418e800302fa 0x60460d414f80fe 0x7600e814f03db) (w 0xcd207cc0f903d9 0x10f404881491212 0x20d417d85730246 0x12ac0cb81bf02d2)))) (q (q (q (w 0xc746508bfb149e 0x3e403f801d02e2 0x38c02a8764829f 0x22c56384f30d4a) (w 0x5f40c086c10846 0x6ac0cb82f905f6 0xc746508bfb149e 0x740b880f9029e)) (q (w 0x41402b401d80fe 0x4144708c6e80ab 0xbf404584f30d02 0x234409f40f98376) (w 0x1dba09fc0850a1e 0x4fc17d88c3138a 0x1a040b180850ece 0xb6408280ff00ae))) (q (q (w 0x1bdc2eb80f90626 0x182c26e40f9825e 0xea41d9844d093e 0x3e41fc83ff0806) (w 0x17440b887730d7a 0x3e61c3801d02fa 0xc4c0dd88af0541 0x129428d8c4d05b2)) (q (w 0x1b0207cc0f90212 0x604136414f8302 0x6045dc40f981f2 0xecc00441ab81f2) (w 0xa44d983f907fe 0xa604e80e3010a 0x98401484330879 0x27407f810503c2))))))) (q (q (q (q (q (q (w 0x4fa014c31905ae 0x9145dd413f81c6 0xa45db82fb027e 0xa60d580f902e2) (w 0x4fe0be82450d95 0x4fa014c0f90052 0x234637413f81f2 0xc4c473804d17a6)) (q (w 0x100c383809710e6 0x6ec2ae875e809b 0x13416c81bf8626 0x1c1c0df42618e0e) (w 0x2bc04a41bf85b2 0xc4c0b1808b0f32 0x25c3d1856105b2 0x1ecc0df800f11c6))) (q (q (w 0x91438387b704c2 0x3e40d58029027e 0x1b9a007c01d02e2 0x5d405a402982ea) (w 0x1e5436c400f801e 0xa7a04ac17503da 0x2be5ec896b0256 0x2bc05ac4930c29)) (q (w 0x1b8c0c080750102 0x1b7c4b882df0036 0x3c04a86db02c6 0x740ba86e90bae) (w 0x175c0b186df1186 0x2be00e81750dd2 0x14e2a7805312c1 0x17c43de856b0c29)))) (q (q (q (w 0x2a7430b40f98bae 0xc14558864f12fa 0x14c07c830b0646 0x175c0ba873512e2) (w 0xbdc26782ec827f 0xb1409f834f1006 0x6c04a86db015e 0x1b8c0be818105be)) (q (w 0x3c00e81750dd2 0x8ac0458140812b 0x49c1c6826f01c6 0x129428d810908f2) (w 0x38e583897a815f 0x37609180dd0285 0x15c02a809702c9 0x156097814308be))) (q (q (w 0x117c02b81350161 0x21940094135825e 0xe1c340413f820a 0x524046813f0287) (w 0x49c0928295026a 0x374098840300aa 0x52409a814480ab 0x154189808b0536)) (q (w 0xb3c0b340558806 0x1ff43b940dd82d6 0x154232847f0263 0x5c40078095057a) (w 0xe1c35e4055803a 0x1bda02ac17d00aa 0x1e9202ac055070e 0x4d63da879b13f2))))) (q (q (q (q (w 0x2a4c06e8097015d 0x2be1708127093e 0x90c1ff8cc30899 0xb841d980af0752) (w 0x236c47c40af8896 0xc0415083590ee6 0x1384226810910ca 0x5c405784a907f2)) (q (w 0x15400e860b012a 0x2be1c3800f05c2 0x13bc06ec1630d85 0xa7a09fc6c71222) (w 0x137c24288b90b1e 0xecc478813f07b6 0x6c305809502e2 0x1b3402a86c905be))) (q (q (w 0xb840be80af003a 0x5c42d64095801e 0x24442a280dc827f 0x1b3404a84a9027e) (w 0x15430580af0d92 0xb7c00d82e1003a 0x38a007c17d001e 0x3c136401d8602)) (q (w 0x172c37b400f8302 0x19fc3fd838680ab 0xcb400d86f700aa 0xd0c19d868080ab) (w 0x2be3038a34812b 0x1a5400c83091465 0x2bc344879508ae 0xd1c221834508fa)))) (q (q (q (w 0x25621e809512ae 0x25ac27e834f0255 0x2ac40ba897281bb 0x2ecc06e84930c2a) (w 0x175c25e8971053e 0x19fc1c886630322 0x38e04a86930676 0x3b45f18b1b0d59)) (q (w 0xe940cb810d05ba 0xcb40718709087a 0x146464b869e821b 0x65c086869500aa) (w 0x254349837f06c6 0xcb407187090c0e 0x1a042e58345087a 0x256408828280ab))) (q (q (w 0x20dc00d8a2306e1 0x145c0c783490d5a 0x65c0ca8331087a 0x38e02a86a5065a) (w 0x148c00d86af0505 0x19fc198843d01c6 0x12b2071c0550d4a 0x196432d810d9676)) (q (w 0x604489832b051e 0x198c0c888a5031e 0x153c5c5823d09ca 0xcc402a86a512c2) (w 0x1a7c04a867f0d3e 0x154352833101c6 0x1944cc40958cfe 0x175c246806592de)))))) (q (q (q (q (q (w 0xcc4357838681c7 0x1bc2095c3470cfe 0x65c07680f705ba 0x13944528410827f) (w 0x18410c85230d3e 0x38c09f821b023a 0x9dc11d82570a9e 0x1db449a883f0602)) (q (w 0x198c0c8843d0302 0xcb40cb81950662 0x25402a86a50cfe 0x1a0202ac12b0036) (w 0x15a02ac0550b96 0x4242c340578a42 0x38e25283d2812b 0xfa095c17d029d))) (q (q (w 0x3940ef403f8c0e 0x5160c48c48827f 0x27020a4c1890409 0x14e4104414f8006) (w 0x59e29b875882cb 0x20120cac00312bd 0x14dc4c541978a72 0x6fe0c282128357)) (q (w 0xf1a0efc53906d1 0x5415742058312 0x71e12c81c68413 0x2eca109c4b10975) (w 0x6141cd421b8bae 0x90e0c285c88477 0x63212cc35505ed 0x152c463418d8342)))) (q (q (q (w 0x986272896c8343 0x6a136c52d0035 0xa6400d426f852e 0x6c60d8801a852b) (w 0x6a0d7c1af0035 0x147c00d42978a52 0xabe291801a8533 0x6a15dc2e30035)) (q (w 0xa4c00d429d853a 0xa46148801a8527 0x6a103c2070035 0x1dc00d407980f2) (w 0x6d60da801a80ef 0x6a15ec2df0035 0x78400d420b8416 0x78e0f1801a83c3))) (q (q (w 0x6a0f2c1e50035 0x7a400d41eb83d6 0x6e60dc801a83d3 0x6a0f3c1e70035) (w 0x85400d4217842e 0x87610e801a842b 0x7c200dc2190035 0x7e429941f183f2)) (q (w 0xb3e0fc85308433 0xba203ec1f900f9 0x14e426241f983f2 0xb8634b829e85bf) (w 0x7c2171c5cb0cfd 0x9143af41f184d2 0x214c197851084d3 0xba6344843d0aea))))) (q (q (q (q (w 0x2bac57e804703f9 0x1d40d188771982 0x21a406982e303fb 0x1a04647866310a2) (w 0x10f415782e885db 0x34c2368ac885d3 0x275462a8b3f0306 0xba434f84e504c2)) (q (w 0xcac3b68257021a 0xbb402f85cb0cfe 0xbb634086630302 0xbd622186070061) (w 0x1bfc17bc7950d29 0x1ff4232841d019e 0x15421e82f50d12 0x1a0417686a50886))) (q (q (w 0xba41a082f680ab 0x13ec2e5867f04e2 0xbb4352844300aa 0x8a40b340558d02) (w 0xa9458d86890436 0xae411e839d0d5a 0x21c45f58c27056a 0x1a4c21e81910cc6)) (q (w 0xe7406e423d80aa 0x1ff410d829f12e2 0x19fc25586890bae 0x198c26f84850b96) (w 0x37602a86930322 0x18c56d897515f9 0x5f44f183210cfe 0x100c35685cb00e6)))) (q (q (q (w 0x10f40c8866307b6 0x1a4c11e80d301b2 0x278c62242ed80aa 0x3e42f942f782fa) (w 0x25c417140f98e92 0xa7c1ce815301f2 0x181c34485d70ffa 0x640c382ed01ba)) (q (w 0x10f4331823d01ae 0x1fdc02a8693097a 0x11b42a985e88033 0x18741be8b6901bb) (w 0x34c0e1891d0c42 0x1aac49d40f981b2 0x34c30e8617131e 0x19c647869d0d76))) (q (q (w 0x11b4094423d843e 0x188432c893b051e 0x36406980bb0c2e 0x95c0c0810d167e) (w 0xba434f41298eda 0x172c33f812904c2 0x1db42748257047a 0x198c0c0805f0656)) (q (w 0x1a4c00c86a50322 0x9a400cc68100aa 0xaa412e83d680ab 0x50a0c8c2c9059a) (w 0x2cec0c141438032 0x1324134c4cd076a 0x102c53786a885c7 0x2a441a7841109ee)))))))) (q (q (q (q (q (q (w 0x28744b8819085db 0x1b0a0c8c5d70612 0x23ca054c6df0152 0x21414e832d8316) (w 0xd3c2138ab6865f 0xabc00d404b8096 0xcd614e801b83d2 0x21c13780790171)) (q (w 0xd0e5998b448677 0x10606b8c0f0081 0xa74073434782ea 0x1b9c0148a0281cf) (w 0xa5e14b85ae86ab 0x8d21acc56b0fa9 0x11821b2c2950526 0x12943b14369888e))) (q (q (w 0x1b2c5e4889a86ff 0xe6e33581bc871b 0x277a0bcc56302f1 0x1884338866b07be) (w 0xe9603780690a5e 0x3dc42a84ff10c1 0xac03e43b58b7a 0xef62e5879a8057)) (q (w 0xad41e3c0230359 0x18e432582a515fa 0x2c940238b4487a7 0x5343f1811b054e) (w 0x53643b80750346 0x11602280490235 0xe5a024c3010329 0x1521ebc6ff019e)))) (q (q (q (w 0x5b40918125182e 0xe5454f416982d2 0x10061c9894687c3 0x2e02206c5cb0ec9) (w 0xc9448289d70352 0xc1c15181fb03b6 0x7a4157821c8353 0x9c01287ea83b7)) (q (w 0x2bf43f6837c804b 0x165a20ccaf90a96 0xce20b2c21102ca 0x45af82118cce) (w 0x15142a584190ce2 0x263c5b48b048833 0x167456a442984fe 0x21042f485e719c2))) (q (q (w 0x7a414c8516885b 0x10ce1f4824e8863 0x22c22dc077138d 0x1c0c473805504de) (w 0x34c359445f830a 0x2a442974005800a 0x22e43e48bc288c3 0x13943f985f10faa)) (q (w 0x1234651446b8bae 0x8560cc821488ef 0x2f2a243c1af042d 0x292a244c2af03ca) (w 0xbb224dc4a3134a 0x27444cd83730196 0x1286272834f0f5a 0x23d43ea853f09ed))))) (q (q (q (q (w 0x12c60768aa6895b 0x74c16382cd0692 0x340a142cd8946 0x27da006c0170026) (w 0x1ee42e0840b061a 0x26ec254800c8027 0x12a60e58860802f 0xaf40f3810b05b5)) (q (w 0x12ce2e8860e8217 0x131639e84bb921a 0x89e1a7822705a5 0x1ec43b787630ed2) (w 0xdf2169c4c50eca 0xaf44d444c595c2 0x134e0e588b4899f 0x5e40d086691915))) (q (q (w 0x325c24c859d0772 0x205422a846d0c1e 0x1da43b7881d0302 0x174416985eb0f62) (w 0x18ec34c41798eca 0x274c31842d3835a 0x43418186d30f16 0x275c19384e90f3e)) (q (w 0x1bfc3fc80230546 0x5560aa82e28773 0xcac193862516d1 0x267460842e38cda) (w 0x30c039848501da 0x32141e940c393d2 0x95c14786590cb6 0x1db419584e9021a)))) (q (q (q (w 0x30408f44df8302 0x2534256836b06ce 0xb8c233893d099a 0x1d9c272891313aa) (w 0x133c39e81c302c6 0x17ac3cf80c309be 0x11443b581790b1a 0x3063b481810ba2)) (q (w 0x23b40c184bf13bd 0x104433882df0cce 0x2064118879f02ae 0x3043b1834f1522) (w 0x17ac3b587690302 0x3ba060c1790b1a 0xc0c5b486d30716 0x5e63fc84e9064e))) (q (q (w 0xea2060c0c10ec9 0x2c405b808d0136 0xffc1fc83a88137 0x128c124409b8136) (w 0x22c04c82348493 0x94c26a80b1016e 0x1dc04d8389018e 0x1e446840998896)) (q (w 0x128c08381430476 0x41c12440c78a36 0x92211dc573030e 0x2acc19d40c7818e) (w 0x8ec06342e388f2 0xcea063c1870896 0xfac0a183b307f2 0x26211dc08b0946)))))) (q (q (q (q (q (w 0x2ddc18b823b04de 0x112c0c3851b018e 0x31c17e8b768133 0x42412440998132) (w 0x1af4180818905fb 0xbf21b3c76f1106 0xd9c1938171063a 0x166428087f085fb)) (q (w 0xc041918ccb0bca 0x43c43087cf03b2 0x1bfc06980d902f2 0x1dac17e873d0546) (w 0xbf63b484a30ede 0x1b640ba81c31949 0x92406380ed06cf 0xbf43b7876b0602))) (q (q (w 0x1752063c6bd0312 0x133c39e80c70132 0x1dbc22588830d7a 0x56a04cc0c105fa) (w 0x119436c84db0426 0x1fc446185e71582 0x1af4255831d0312 0x1a3c441844d0e7a)) (q (w 0xd3c25e85eb0ba2 0x31e3b787690ec6 0xb6416b80ed09a5 0xaf400783270602) (w 0x1a3c39e4213869e 0x1da425e85eb0426 0x2643b180c1018e 0x31e16986b08133)))) (q (q (q (w 0x3209cc13917d5 0x3a630380e90c56 0x29f2109c09f0019 0x260c00642498946) (w 0x128c303862301c2 0x264377873c85a7 0x309c14742fd8182 0x44c0e186571232)) (q (w 0x5d4449830716d2 0x8dc16986d90baa 0x181c2c682fd0902 0x1dac37b80c10132) (w 0xb4e12e8ac28227 0xd3c63f88ab0e79 0x181c3b481130ec6 0x1d8204cc0c10132))) (q (q (w 0x1b1200fc025003e 0xa1c1c24025830a 0x1db449a86ff0606 0x3061238b9d0546) (w 0x59c5f541138302 0x31c57e42fd98c6 0x3644ca85db070b 0x196414783ed05fa)) (q (w 0x24d4193825707a6 0x55217ec18109d2 0xd5a0aac6d902f6 0x195c14743578b22) (w 0x78c05082748713 0x2ddc0a1857d0526 0x2860d781b505f2 0x6d62ce830303bd))))) (q (q (q (q (w 0x144a0efc1e905b9 0x7a466841e383d2 0xe2e1fe800c8527 0xea630384a31341) (w 0xf4e157857503c5 0x614045826f0171 0x7a418e82d687db 0x41c5a74479857a)) (q (w 0x41e1af81eb00ee 0x2620f5caa305f5 0x6d4376447988f2 0x6d6146875513d2) (w 0x322a19fc26f067d 0x12fe0e184ad8c3a 0x23fc11b82550302 0x1bdc2f589a71546))) (q (q (w 0x1dbc3b5809909f6 0x1cf43fc86ff0046 0x1d942e8860f121a 0x318c2a283c684ab) (w 0x18fc32a8adb15fa 0x24d41f184e904fa 0x9543b183c78302 0x9563b787650ed6)) (q (w 0xf8e321857f0c2d 0x133e3cf8add1029 0x12a2269c2930131 0x9dc3278217100e) (w 0x24d427483070606 0x8c17281810eda 0x1cf43fc86ff0332 0x1d943b585d109a6)))) (q (q (w 0x12a604c8255055e 0xf4e04c83d304a9 0x1d8c1e983cb0e79 0x26412a82af0952) (w 0xecc51d8a5e84ab 0x1e4468816b013e 0x134408280ff05d2 0x17ac2e8844d09f2)) (w 0x1b6444186bd0316 0xc7412a84ab1612 0x2643b781e909a6 0x2d7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2040039),(2,3910948459698395963396),(3,220453289377796),(4,4868323061667661521313334088073349),(6,14631420108),(7,12281348129),(9,262474421636735436890894147625),(11,77379554494590914934702240),(12,80273342496821),(13,72846303851798961427906600),(14,968374529426849833),(15,508960087898234885),(18,1035916435518177296),(20,136349911810081),(21,81922811281449),(22,17047003262),(24,9445881510103208362199),(25,1013430327178879126),(26,990910679572709517),(27,15436669071),(29,77380144799408472895103136),(31,9408924968811891384480),(32,58277673304093),(33,1026944425064693846),(34,4764893191),(36,1148544913606688831),(37,215423027224516386889220145170),(38,337600155542941754416681615709785828679800),(39,2150190454491280280136915548954642),(41,67077122334797),(42,80273342496888),(43,81922609283100),(44,1026907036435193956),(45,136903560691895),(47,8523694177),(49,2271892345193592185211481600704516),(50,2576168109073461088146498584412192),(51,47831507533831),(53,262462330939517593770287841284),(56,2751627281),(59,79723788034088),(60,79723788017704),(61,2150190451166623604740542028767236),(62,75325540171817),(63,1148544361098018849),(64,6778626056),(68,71334740884036637108084869),(74,100615448461398),(76,1148544363044741160),(77,4868335443787030466444542472159367),(80,631422263904330935391576555560),(81,628946084066479762274056978592),(82,9408911456361258516642),(84,1026901535856230416),(85,7932536844841574866952),(86,32038821863774984626946052),(87,77077913344507014826090704),(88,7674638256168252833927),(89,2150190464162686841557547969822724),(90,4685950429065661571100),(93,216057591799814),(95,67076719624269),(96,34156065577780992234922016),(97,118761685000209),(98,53331481591816),(99,36876370019302855445618692),(100,1080981019094589574),(101,56630687965263),(102,4685950432911267635241),(106,508967234589573165),(110,6510190637),(112,15101288605),(113,122609976574048),(115,72845344517507293060857896),(116,1148550411231789246),(117,262464748901864310168371920935),(119,2150190451166623618250239922814980),(121,6509994013),(124,17614238560737193060489114504596209685),(125,3911164655021236592678),(128,15717548459156403866714118),(129,999917328065290387),(131,1040449721154461736),(133,968374534258720808),(134,6510305312),(137,4169441598850218778677),(139,8523620407),(148,18611342126500016894462894086371475462),(149,15033565217),(150,68010268680586249578455185),(152,17047388252),(154,9372026979814160187460),(155,1080982120351064196),(156,3557138452),(157,69822545502228),(158,7584129092),(159,8043753310768690602117),(161,9798992004),(162,1013430876934627473),(163,62125964107817),(164,1153045214430617745),(165,7315234848),(166,32040260705314082348408852),(167,9445881520549575508174),(168,118209782268001),(169,1002769818758124531896023425045),(170,14228357217),(171,53332421566496),(173,1013429777154580625),(174,628946084324486453285314863249),(175,32039854985043496782700550),(176,3689587533012904771590),(177,1876020),(178,2555863417153749595076360365522985),(179,33853944789819433645621292),(180,4503165401215386987791949969260664),(181,77077876392451724909387816),(185,69822948237338),(187,47832447131655),(188,262474420197736255860544520196),(193,436899747430252576),(198,2150150837085366486082543937691666),(199,6510116881),(200,4685977453962363068438),(201,224307217989731),(202,1148544913606688958),(203,33854018585810625662386222),(206,136904298946775),(207,8523669551),(208,1459228408990449713),(212,47832447229999),(213,33853944789827131569438764),(214,10773348923201055662084),(215,95118829191208),(216,95118829854760),(217,1031444175261311109),(218,4169423581150355750929),(219,66497266479428222669914165),(220,125905155432488),(221,828757449729155124),(222,1459221259547115524),(223,66498779238543056218144881),(224,3020234788),(225,3691249671),(226,277313379838514095941117673481),(227,69825900978223),(228,75264524615086170844102863),(230,3911101588683534802985),(237,72846303856306410151280680),(238,8188207181),(239,1040435979809374248),(240,100617059360808),(241,1071984270166646824),(242,127005338427432),(243,100616522227752),(244,127005875298344),(245,77077544396097695698362420),(246,15033663521),(248,860287595594170409),(249,1144045712428351662),(250,1013431976379195415),(251,77077323003656807596040325),(252,136351857418281),(253,34088551882793),(254,32040260700803884241797124),(255,572019281996062817),(257,2068939489489641863547187101761540),(258,77379554463065164028715141),(259,101716705206312),(260,77077212075463598836686900),(261,128105521143848),(262,69218862224589580804358277),(263,68010194695420780783697973),(264,1787984032748314628),(265,119860458823823),(266,6789194543928124440613),(267,8560118009300832780328),(268,1117024664621449257),(269,1040431),(270,8560118009300832550952),(271,1842020079907446816),(274,9150548896857805537302),(275,508965038922145879),(276,3911164655021102317588),(277,67103315912816914985099409),(278,8523726907),(279,3763527634444456624160),(280,56629546836000),(281,67625804152854),(282,102266259734690),(285,23295358740674945978400929141662416039262875451432),(286,2271892345193407740292041982418976),(287,9408960997608574673079),(289,631415917375819351915316256820),(290,2039860),(291,30240126795781),(292,1148550411231879358),(293,67073766473773),(294,8744747577974843482260),(295,32040076413534073967443996),(297,8486515704233572622542),(298,9408848400464755466280),(300,69825901289551),(303,61026586763311),(304,56631627087879),(305,8412417921279389409308),(306,3910970982644939341865),(307,2576128481994701683951419802140678),(308,53332690042912),(309,38387305667173280838107140),(310,136905372803112),(311,97318390079528),(312,972894624278814761),(313,16712073328),(320,32040113311524170068467744),(321,1026874047126208553),(322,38387305721221425108500486),(328,97318524297256),(329,1148544913002389544),(330,132503030833192),(331,72846562344935913623519272),(332,128108608659496),(334,132503030603816),(335,1040492),(336,122060220711095),(341,9150242665829321605160),(342,131956428636208),(343,132506789404712),(349,136901614297128),(350,101717106917416),(351,846777896022474804),(354,572019282197405783),(355,77380661294669605875671081),(358,633902377437118297076432035881),(359,1117024664621465641),(360,47832447057928),(361,274854727395639739822861770758),(367,311994743918447590107106361362),(368,571986292754423816),(369,557139817213248943731787210792),(370,136351858475061),(371,136351858475049),(372,8523053361275547402280),(374,311994743623349229471994052612),(375,131953610326070),(377,16711860407),(378,9408924971561006063829),(379,222109872504849),(380,9408623198495906701364),(381,851275997957562420),(382,311994743734025195810571329576),(383,103916332482613),(390,29140413915141),(391,2150173131189928839054456491794476),(392,34156065577756802240815124),(393,105015642783906),(397,1148522920622260386),(400,335889),(406,72846082459334432886194312),(407,72846082373759442292351016),(410,72846303851792363083071528),(413,7674624745369370665000),(415,62568294459168825069862952),(416,8523661367),(417,2069021205924277774537687931355140),(418,125358017388676),(419,7113973789),(424,3959873568),(426,1116978477548347414),(427,4169455109648429752327),(428,572013784303525958),(429,1148536666665009284),(432,126458200178887),(433,117661570228358),(434,1085469776657268776),(435,7822122110924240642070),(436,9187564039927376830671),(438,1148536666665394383),(439,3173159765939943784452),(443,1576329145255452749),(444,53332153065480),(446,1837526928123871308),(447,123710025138262),(448,347129225195574389521309511878224838164600),(449,963856087936049173),(450,302091223198196552952214519812),(451,1744948),(452,117269936793993214347771920),(453,1085491219885859022),(454,1116971880479072326),(455,9372026980913873797318),(459,972894627433422949),(460,69822679785513),(461,1837523628246237188),(464,22542136016901),(465,9445818464106941358256),(466,279806489102469910294845079561),(467,14228062310),(468,1148550411634614487),(469,1044961020785106964),(470,72544293924448578298871861),(473,1080987620459790493),(474,463925193283657781),(476,32040334685946261279146016),(477,633897843965317322347839201425),(478,139652271947876),(480,101167351906367),(481,69826572378191),(483,4169441595551012790312),(485,9408924972660919296055),(486,1148535566079869062),(488,3557031941),(490,999917878961782916),(491,7969952768692341628981),(496,311992929976338372197874278478),(497,119989651124386389173518340),(498,32040223973969267557703684),(501,347125403299978365944941107727243114758196),(502,7674624743720103247912),(505,8449581680387012206685),(512,277330608876325199904686776336),(515,2150190451166623618253540068524053),(518,15369764960),(519,32039855021076143770533906),(520,311994743623349231121865490508),(521,122060287959223),(522,10847149437785720930344),(524,18777556485579227106369211148437626898),(525,9445746396616225120416),(529,9408771827179080302737),(530,9445746394416664912029),(531,3556950021),(532,14905446623357677412390),(534,508957341266608174),(536,1040457421293019176),(537,279806488954909476201370861596),(538,69520577224711166858862737),(539,572019281995808830),(542,131951194325124),(543,122060489269405),(549,1966243),(555,1013428127954239645),(557,6493974569610130808872),(559,36890397489412014945977778594315698216),(560,218259971039241),(561,53332152868905),(564,59243416400315122732539956),(565,314468810313190569727163318316),(567,7583637533),(571,572013784035155975),(572,9408794341326308409384),(576,1153061706769203362),(579,70124486732196270561460264),(580,132506654728232),(588,38085074455495893823635532),(589,9408875429215721939150),(590,47830903529491),(592,4649083966364700041270),(595,1148544363515281623),(598,34156065361572473509822468),(600,1148541614467629079),(601,141303352131705),(605,9408920464662172459129),(607,4169441572457577332740),(610,34156065519223753127968817),(611,1148554810352066750),(615,14610330271416484290592),(616,4868335444997432160694707304972433),(619,69825901322327),(623,277330609134611139383555063824),(628,3557138464),(629,67077793226760),(632,69826572312624),(636,8302034751047588880529),(646,56630687752199),(650,70126220757660545743331415),(653,118208037281844),(654,1148550411634647238),(658,77077913128302342915104820),(659,3221561380),(661,118209782267967),(663,26642366473),(666,1819524075559919648),(669,7181492294),(676,67627347927078),(682,13429734148748914294828),(683,42540184515161372426549391290252247202),(684,131957302001836),(685,9408924968811891458255),(691,14905446623357610328096),(692,572024230469156911),(695,8523489359),(697,1080950232232017972),(699,8523472904),(700,72846599139315178533879943),(706,1787959289978093572),(708,1144045712428294318),(709,117662039179350),(713,972894630654484501),(717,4169450593401734242312),(718,62128782958640),(723,9445746397715199426687),(724,9408924972111030304974),(725,963887426769395798),(728,140202162569366),(730,51133398310982),(743,7248191517),(745,314470623812609447917865238550),(746,14228357182),(761,8523661374),(763,38387305946431646671028253),(776,213856219611140),(777,6509740040),(779,218254266122244),(780,6509723656),(781,1751958533056086060),(782,222652312633348),(783,22542538678277),(785,9445818456959444689053),(787,3252501),(788,1918587496001439842308),(789,140754602909886),(790,3252503),(791,3173083187703512612868),(792,32039854985043497118449708),(793,3219739),(794,3350811),(801,3252519),(802,62129185398829),(803,4169441595551012806688),(804,3350823),(805,1769972931565568044),(806,14646976032994075500562),(807,1783483730447679532),(808,1751958535203831884),(809,1819512527466643500),(810,1842030525603495980),(814,633902376145341804362129260566),(816,14228119607),(819,3252549),(820,3318085),(823,17614238570641620622530166194289393670),(824,1783483732595425356),(825,14352134404479180718126),(826,3318097),(827,3318109),(828,53332085735465),(829,2292174756308216689737875060989956),(830,3318111),(839,567510184340676663),(840,77380661308242536896782496),(845,314468810312974370004330086408),(848,314470623812609468811404812329),(849,16040058974),(851,56629546967087),(853,13429734139950069620777),(859,8214690358289018238731894535847968),(861,32038489781849261208666118),(873,262473513798528459466831339524),(875,1117012568181407864),(886,62129789739025),(887,140203907621047),(892,218255205777426),(895,3691421716),(896,6174449693),(897,117110270566547),(898,4160938005),(903,7584129041),(910,62129789599789),(915,250093509938992619872183500836),(932,1819524075560099884),(936,1787980734951243780),(939,463924641380319239),(942,62129185398825),(944,62128917086216),(950,794686),(958,262474118076930293647676858374),(970,123709488275639),(975,6510190624),(980,283753167957860360),(984,16107004001),(988,56631157776466),(990,8523595838),(994,262474420308376188456381071364),(995,47832447057940),(998,51682885394454),(999,34088551882774),(1002,60480052568134),(1003,32040076422541273759072332),(1008,69825095983126),(1009,55528894136325),(1010,8523595831),(1011,8301958157414907936913),(1012,2875675),(1016,9408839381171007447110),(1017,38387490413869084560539692),(1020,3691421732),(1021,55529028624425),(1022,1040476),(1023,55528894382121),(1024,5570469908),(1025,8523456582),(1027,218256749289476),(1031,34088551882790),(1032,463926291520200745),(1034,62128917299232),(1036,53332153065504),(1037,62128917282848),(1038,7584096348),(1039,6510313489),(1040,16711860310),(1041,62870636653085369849487502),(1042,51682885550135),(1043,8188207149),(1044,8187789357),(1045,7583637536),(1047,5369282601),(1049,10133700616),(1050,549700692219197857197966205078),(1051,4698177577),(1052,38387896282777701094899756),(1054,8254824468),(1055,7248584772),(1056,753747),(1059,122060287959063),(1064,2751725588),(1066,47834259308599),(1067,572019281996038231),(1068,140203706269879),(1069,47282557026324),(1070,140202699489376),(1072,30240126844950),(1076,2751725590),(1077,16711843940),(1078,56630687752233),(1079,29139205685253),(1080,6174449684),(1081,72845455256526777952116878),(1082,8486502191234995634310),(1083,55528894308390),(1085,262460819782225059435908317188),(1086,140203706269883),(1089,925713),(1091,69825498636343),(1094,17047691390),(1096,68010194893611054185111712),(1097,393245),(1099,3221561382),(1100,495452589698629654),(1103,8892267488468502978696),(1104,572024230469492830),(1107,1040455223477985487),(1109,140754602959031),(1110,60480052568102),(1112,1270064574820999191),(1113,22542136090629),(1115,47831507435527),(1116,8523726942),(1117,77380144799411771631329440),(1121,8188207205),(1122,140754602934383),(1124,59379735519302),(1129,56631157776406),(1130,109408319979558),(1131,1013431976379195542),(1134,56630687973398),(1135,62129319985231),(1138,60480052453414),(1139,67102135271651103778979985),(1141,828762946816958503),(1142,60480052510807),(1143,9408839381169665228870),(1147,56631627538470),(1148,8523726910),(1149,140754602934335),(1152,1013430327111753878),(1157,1044962121640239311),(1160,62129655382057),(1161,56631627210784),(1163,1117015317564457080),(1165,572019281996062790),(1166,53332153065494),(1168,71334740861516989099909253),(1171,3557064723),(1173,107),(1174,8523751525),(1177,7584129116),(1178,794672),(1179,7584096297),(1180,1148550411634614491),(1182,753723),(1183,1117010915222388856),(1184,69827176046639),(1186,13355319304),(1187,277330608876325199904686833680),(1188,8781690611216795689105),(1189,140754602934455),(1191,140203907670241),(1194,56631425687559),(1195,125358352932996),(1197,59380540940324),(1198,56631426277455),(1202,7583809577),(1203,8523702366),(1204,51132660031496),(1205,8523595835),(1208,8188108845),(1209,8523309088),(1211,4021845122763840700453),(1212,4685950429065325953052),(1213,118210252169382),(1214,55528558764037),(1215,5838733319),(1218,8892262985418631422092),(1222,8188059739),(1224,69822142816288),(1226,38085074311363111413989420),(1227,9445881505702342918306),(1232,1153061708514517214),(1234,1148541614534877319),(1235,122609976639614),(1236,140202162454711),(1238,6510329885),(1239,53332622442513),(1242,999917320145207304),(1243,8523472967),(1245,9445746396066469290144),(1246,47832447107091),(1248,9445881515601102094542),(1250,8892267488468502978700),(1253,53331616104480),(1259,56628540227631),(1261,2150190451166623604740542028726276),(1262,101167351906401),(1263,1459221260218761286),(1265,368657),(1268,6510329873),(1270,69826572509278),(1275,32040002613045330979684356),(1277,7583875089),(1279,62128917159968),(1282,6509740052),(1284,69825498636335),(1286,8301967182757513920662),(1288,1153061708313141438),(1294,69827176546359),(1295,9445881507353825247377),(1298,69826572509239),(1300,2545884884747113611270),(1302,69822679760918),(1305,507933),(1311,69824827285557),(1314,72845344589573134576918664),(1315,6509895702),(1319,140200014823574),(1320,55528357437448),(1323,126457663250599),(1326,262474118076966323544475885574),(1329,1837528577726980174),(1332,67077793226822),(1335,15089900570890291265540),(1336,50581092057133),(1337,391858251249393671),(1340,62129789739056),(1341,69826371133527),(1343,7969952787933795229733),(1345,140754602958911),(1352,6912925715),(1354,60480052543575),(1356,47832446959624),(1358,6308945939),(1359,38085074460002242498510924),(1360,76771438557433324471173196),(1361,140203236507823),(1366,69826371084375),(1367,4685936913316762279958),(1368,314468810017979606455237853228),(1371,30829305680793252013326340),(1374,7637744768020833730696),(1376,450407795049955357),(1378,572010485164728352),(1384,116558701961237),(1387,69824827506767),(1389,884795),(1390,14610298741271156154444),(1393,47832917008437),(1394,1787976885586771972),(1396,1148550411634647206),(1397,454892702644117512),(1400,127008492937351),(1401,69826572509246),(1405,463901001410486280),(1406,3959857188),(1408,224855966539780),(1409,51682885427219),(1412,100616454447133),(1413,67077793497165),(1414,47832446869511),(1415,77379554490085665703985309),(1417,572024229798355023),(1418,391851654649405462),(1423,140203706269759),(1425,1564704),(1426,262474420123940274566078980100),(1427,56630218186820),(1432,1148550411634614455),(1437,778331),(1438,1576329145255452750),(1439,3911164636328934670342),(1440,37936708091909),(1441,26391030702085),(1442,252556090025577527100190015492),(1444,29140078370836),(1447,7305658333200229924999),(1448,14610330271413866733609),(1458,855785096552431751),(1460,1819512527802261548),(1461,8523210791),(1467,140200551743650),(1471,2210953498543565441169770309369862),(1483,118478530806414892184436742),(1486,62126098341920),(1488,47832447131668),(1489,1008906931979452512),(1490,29140078297108),(1492,47834259292167),(1495,222109872562282),(1498,140200014823447),(1501,1116993323036344440),(1502,101167352086678),(1508,136349106503689),(1510,9150598491985956544632),(1512,9150598490336890331256),(1513,1117016417612955768),(1515,262472608284899501991146864644),(1517,1013431426018943123),(1518,62129655373872),(1521,180241),(1522,9408956494009484279928),(1525,7248191508),(1529,136349106503713),(1532,136349106503793),(1536,2617507847),(1537,262474421489161483201370275844),(1541,2147647505),(1542,824253300950188182),(1545,1564769),(1546,1148541614467752086),(1548,8523276320),(1551,67102135271651103980306574),(1553,6509895700),(1554,29140413947945),(1555,163857),(1556,74960153031586150884679800),(1561,1148550411701772454),(1564,1819524076030214176),(1565,3689614556259667820550),(1569,999917320145281056),(1570,1819524075559944224),(1576,727939572700690847966047551493),(1577,66498779238544706290983045),(1584,16711598134),(1585,3959857172),(1591,7674566190327542120583),(1592,29139205857288),(1597,3691421725),(1598,3557007377),(1600,9999400968),(1604,1080987069898670277),(1607,29139809861637),(1612,224853684822022),(1614,56630687858729),(1615,38387305874343812237672452),(1616,127006345191559),(1618,4169441572457376038918),(1624,118761685434439),(1626,1013431976379195590),(1627,58830785126470),(1634,140202431127709),(1635,1148545463832207567),(1637,34156176033039613593534470),(1638,2147663877),(1639,3020234784),(1640,140202162446502),(1642,1148550411634647175),(1643,15053020599040051101772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2731451 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b6c2dc8a730ef9 0x151432288c301f6 0x48c0d982e881f7 0xeb43f3808d075e) (w 0xa6466383b3001a 0x6ce08380e10bd6 0x2f74341827d0c35 0x17a42ec824f08ea)) (q (w 0x1914461833315b6 0x6cc3b3813d0a8a 0x1af40c380e102b6 0x1dac37f8883019e) (w 0x26436c876f097a 0x5ac39e8c7b04aa 0xacc07d86d28367 0x29cc2dc824b0546))) (q (q (w 0x34c430825b156e 0x2b8c37f80f701b2 0x1cf415181b30ec6 0x1dac04c84fb02d6) (w 0x26412a894f0ede 0x4dc0dd815481f7 0x7a416b82db0636 0x3ec04c86f7057a)) (q (w 0x11a401c8242826f 0x119435e8079010a 0x114440e81b507aa 0x1d9404c84fb0ba2) (w 0x1bdc17c81af046e 0x5544d38aa301f6 0x2642f581370e7a 0x11e201cc7650ede)))) (q (q (q (w 0xf8c267413781f6 0x3dc0c08ccd0386 0x1d943b1876f0ed6 0x274148827482d7) (w 0x2762c181e5063e 0xe404c84fb02d5 0x8ea01cc1370e7a 0x62428d82f905f6)) (q (w 0x193c4038ca482d7 0xc1c0e18287066e 0x17540ba8893107e 0x41c04e816b0db2) (w 0x1af42a28adb0ed6 0x58c3b3876f0e1e 0xe437b81370e7a 0xba2083c09901f6))) (q (q (w 0x22c22d83eb05c6 0x82417c82fb04de 0x2740c484ab0bd6 0x3dc5f186bd06ce) (w 0x3ec3b580990dee 0x41c3b180390ede 0xfb201cc1370e7a 0x94435e85a500f2)) (q (w 0x24417d80c31342 0x12241b282350142 0x269c43e851b06b6 0x17ac0aa85d108a2) (w 0xe42ba83a90eca 0x24637b809901f6 0xc5418d8365090d 0xabc15e81e905ae))))) (q (q (q (q (w 0x30e15783ca8143 0x28439e80910ec6 0x1bdc04c80fb0072 0x2460fc89a88073) (w 0x231453c40998ba2 0x3ee453800c8143 0x15cc640835f0961 0x19e401c4107857e)) (q (w 0x128c0f58106826f 0x5ae007882a820f 0x26601c80990e79 0x264007801d0651) (w 0xe43b7873d0516 0x269c050876e803b 0xe43b785eb0516 0x2663b285d10c1e))) (q (q (w 0x259437f80d300d5 0xa8c612876b0516 0x74151876f061a 0x41c3b4406b8072) (w 0x149c57d86d90332 0x1744145889305ce 0x1ac04c82c10dee 0xe403a876f003a)) (q (w 0x1ae2cd8164803b 0xe43b789370ec9 0x2cec2ce830e8133 0x63433e8b0306ee) (w 0x1fe40d4830316d2 0x2861518c2512ca 0x33c0a2800909b5 0x3fc6318465087a)))) (q (q (q (w 0x13e44ca842d020a 0x225c226825b09a2 0xcac0b881470ba2 0x1af425589650602) (w 0xcac449817d0db2 0x1d8c04c876b0bd6 0x1cf401c876f003a 0x12f43b585eb0142)) (q (w 0x1dbc00e87630132 0xe43b7828b0072 0x17a41f0842a8143 0x16e42ec891117ba) (w 0x41e14588270a9a 0x1dba0a3c59d1679 0x28439e803902d6 0x1b45a18a988143))) (q (q (w 0x21ec0a38b0280db 0x2da433e83030516 0x18720a3c0f7020e 0x51c4de8201161a) (w 0x1b407b810716d2 0x41c03680ad0516 0x17ac05080f70516 0x1d8c04c84bd0ed6)) (q (w 0x7601c876f003a 0x7c2036c3010492 0x2663a18ae919aa 0x211a050c5850c9d) (w 0xe42e8886908a2 0x17ac4d387650302 0xc1c1818264815b 0x51e13c823c820f)))))) (q (q (q (q (q (w 0x16340c08935199e 0x1d943b1876b003a 0x21420b2c039015a 0x19c64e8a911452) (w 0x554097816500fe 0x2b43b187690eca 0x1f1a03fc73d0072 0x159a0b5c1d30c3e)) (q (w 0x5ac30e418d8852 0x26f43b58ccf031a 0x60401c850d03a6 0x1d8c3b2807f0ed2) (w 0x15d442c407f815a 0x269a056c01d00fe 0x51c195416b8bd6 0x1dac00e858d09d2))) (q (q (w 0x5ac3b181810072 0x51e39e80ad0eca 0xa24038897d0c51 0x90c292894880e3) (w 0x19c54e80710d7a 0x4dc18e8ca100ae 0x3c3b384c908ca 0x2b4242814702c6)) (q (w 0xe437b8155025e 0x7403f85750eca 0x59433c40578e7a 0xe423180390eca) (w 0x1bbc02bc0570eca 0xb32038c73d003a 0x7402b860700da 0x1d8a036c03900e2)))) (q (q (q (w 0x12ac163806d069e 0xe400e80570c0e 0x253c3b4403980e2 0xe600e80570072) (w 0x15e03a83790025 0xd241b588330881 0x1c603981c480db 0x208a03fc3870071)) (q (w 0x27c1e48b7704de 0x112c4e085fd0bf2 0x1dc03c843c815b 0x2da4002861c826f) (w 0xc042ff855f01aa 0x12141518327173a 0x1db206ac181102a 0x2054242814791f6))) (q (q (w 0xee20aac1810966 0x1d2c3d081810f62 0x120aac07f02aa 0x91c5ce817909d2) (w 0x1d043c3878d0f12 0x1f3a0aac07f02aa 0x230c08780d90da6 0x59641386ff0ff2)) (q (w 0x5c40f680ad0255 0x12ec25984b702aa 0x5040918018815b 0x120c046807700f2) (w 0x9a200cc29d148a 0x1c20aac9ad08e2 0x272c4da8021000a 0x63c26f400587ba))))) (q (q (q (q (w 0x1e7c57e8adb09de 0x13a43a2899505fa 0x604195876d04ae 0x34c0e1861c8043) (w 0x8437f824716d2 0x17ac0c0876d09d2 0x1802010c92b0b1a 0x1f3c00683010af6)) (q (w 0x5c4095810f0032 0x34c06c8cc502f2 0x31ec37f86dd019e 0x24ac01087870e82) (w 0x8603f80ad0072 0x50a0b5c5cb0dbd 0x2e00a800b0022 0x1f3a008c5cb0e85))) (q (q (w 0x1c0436a4015963e 0xbbc0a2812d08ca 0xf3c60a80ed002a 0x110c24d8cb5078a) (w 0xe43ca8039015a 0x5601c8387015a 0x1b52056c1b90419 0x5ec0aa41458082)) (q (w 0x54024876c82ab 0x6040e180d482f7 0x24ac2e8860f003e 0xc9c08787ce803f) (w 0x1d0437f804901ab 0xe20bdc01502f6 0x5d40a2418d8b96 0xd6c0fb81458daa)))) (q (q (q (w 0x30540768be30d72 0x2c01c84431256 0x7dc20441af82f6 0x107426d839f12ae) (w 0x110c453847f031a 0x63600a803902f6 0xe437283d702d5 0x5ac0c3818c82d7)) (q (w 0x110c63d86ff019e 0x5ae0d7803902f6 0xe1c0b582930029 0x27a41c440158072) (w 0x95c00284990ca2 0x1db449a810d0f3e 0x16342f5841f0302 0x8d411b80151256))) (q (q (w 0x54244857510fa 0x2182002c00b0042 0x72c327816b900e 0x35410b83070606) (w 0x1fe437f81990046 0x8dc00287890e82 0x21f41728365046a 0x842ba82af0912)) (q (w 0x1fc00580150ba2 0x8840d58ada800b 0x1b840c780248043 0x31c27684ef11de) (w 0x318c2ed8adb0046 0x95c274899515fa 0x17ac0aa832b064e 0x16340b8831d0582))))))) (q (q (q (q (q (q (w 0x5b41a4892b002a 0x42418e82a1006e 0x265427283848047 0x36427487f111de) (w 0x1e1c118832710b6 0xdc0b681710046 0xc7408482a10692 0x24ac00a858d0bd6)) (q (w 0xa4c20f80050582 0x15ec52b4005800a 0xe400283868047 0x961d482f4800b) (w 0x1601c8015000a 0x84200ac10703f5 0xf7441b867103fa 0x1b43cf810d01a6))) (q (q (w 0x21a44288c8f1886 0x1b649580050302 0x61403fc4350541 0x1e2400a40c78456) (w 0x41c0488740820f 0xe1c03680050ba2 0x98c372406d8072 0x1074270847f0c0e)) (q (w 0x33c06b83db0b96 0x47408d882f02e2 0x1441b80750662 0xd2460a80ed0886) (w 0xe1c01c806d196a 0x2da002c4b70072 0x1dac02f406d8426 0x1b2048c0050ee6)))) (q (q (q (w 0x32036c185148a 0xa74522806d07f6 0x41e41e85ee816f 0x27c43984b5183d) (w 0x2c0c2810907f6 0x5560f4897a821b 0x2140458b7702d1 0x61405b41698016)) (q (w 0x9dc06386ca816f 0x17d453c86ed090a 0x31e00587a30ac2 0x5ee03b81e7169d) (w 0x1845e4818501cd 0x852049c09306e6 0x2c18b82b306ca 0x16842d1821c81cf))) (q (q (w 0x14407385fd0c02 0x24fc2d8887500ba 0xf741a686d70126 0xf4430b86710762) (w 0x12dc0e182e50f56 0x1e8c66286ff01a6 0x11b40c0874d0546 0x11c4373877108ce)) (q (w 0x21640118cd080a3 0x1edc25b82a1096e 0x203a011c7b700a2 0xacc0cc82170396) (w 0x1d3417280490546 0xd9414982af097a 0x8c2ba84b710fa 0xe8a011c00b0f6e))))) (q (q (q (q (w 0x784105820703e6 0x1db418082dd05b2 0x4242f58917096a 0x82c2c485568093) (w 0xd9416e82d903c2 0x5bc09281270016 0x12422080371826 0x17ac08b874d0212)) (q (w 0x1d340f481508093 0x17ac3068049022e 0x11c437384bd0046 0x172c1cb87988047) (w 0x14659185fc8093 0x1e6202ec4b7028d 0x2c8c0aa40938b96 0xc1424784c481cf))) (q (q (w 0x1e8c06389351142 0x175c08b874d01ce 0x1eac0c0805d0f6e 0x1b9c011860f0f66) (w 0x12f4238846d08ce 0x17615d89a88047 0x1dcc02e80c10e79 0x1dbc0c0876b074e)) (q (w 0x21aa02ec0230b8e 0x1dbc1d3805d03fe 0x14202ec0230b8e 0x1dcc3018181134e) (w 0x146011805d0b8e 0x1cf415d810913b9 0x8c02885c7022e 0x1d343fd80928047)))) (q (q (q (w 0x1760fc80519352 0x14d44c8827f0d6d 0x1743db89730656 0x1763b887ab0302) (w 0x21aa060c6031295 0x269c060873d0ff6 0x171c49b876f0ee6 0x1a840d1869a818f)) (q (w 0x1dac03a8937018e 0x11b402e85c7074e 0x302011c1810046 0xff4212405d896e) (w 0xda4304819d001a 0x3062e38765088e 0x104a063c19d0715 0x2894073c73d06fe))) (q (q (w 0x53a0a3c447083e 0x181425184d906da 0x111c0a38773029f 0x171c1d3876f0eca) (w 0x30601184650182 0x614257807f0455 0xffc006407f8016 0x111c0a7414787f2)) (q (w 0x107c37f80e6829f 0x171c3b28ad1088e 0x13640e480c681cf 0x111c30284a3029e) (w 0x30401180e6818f 0x39e2e387688183 0x126a0a7c7950e99 0x5462ad86071342)))))) (q (q (q (q (q (w 0xff41fb82530dad 0x1dc422184fb08ae 0x5be06080230f1e 0x12941ea843f027d) (w 0x110c0b787a3114e 0x304011878f0ee2 0xeec5fc416f8016 0x17ac0b787b30c16)) (q (w 0x1e3c3b8844308ca 0x1eca0b7c0c10046 0x269401280c90092 0x1dc4221816f0f6e) (w 0x12606080230f1e 0xfb421a8103026d 0x40e005822b04de 0x2af404d808500a9))) (q (q (w 0x3202ac1370316 0x2f4402a80b9011a 0x50a02ac1370316 0x188c006409b80ee) (w 0xfe0c3803f0c0e 0x1e3c60c814f0ee1 0x1dc20b7c0c10046 0x8c3c7818d8886)) (q (w 0xa40b7418f8182 0x1eda0b7c0c10092 0x12940c7816f02a2 0x119406080230f1e) (w 0x136c5e88bf882a3 0x5bc0c48bf882df 0x1bfc3a681090066 0x12425286e701ae)))) (q (q (q (w 0x1ecc23280230f1e 0x1e3c0c680c102a2 0x2faa011c0c10046 0x24e425340338a8a) (w 0x2bc2ad83fd001a 0x2be0bf8c0a8093 0x3061a6835302bd 0x1b2a013c0270671)) (q (w 0x36415b4151935e 0x10e20afc339004e 0x136c07280091122 0xd3424a40098886) (w 0x120c23d800c82df 0x1ecc011881c831b 0x3cc373418f8f1e 0x8c3fe41998f1e))) (q (q (w 0x24fc0b48984833b 0x1b400c8079001a 0xf6c14e8cc5030a 0x132426686cb090a) (w 0x33c0c08023103e 0x8c0ce87b710e2 0x63c0cc87710f1e 0x1ff402887b682d3)) (q (w 0x1dc40b481f90046 0xde01b82a080a3 0x2920b4c00b0469 0x2c18940a58016) (w 0x6660058834831f 0x239a0cec00b1819 0x2c11541ab8016 0x6ce00583d4835f))))) (q (q (q (q (w 0x12020dac00b132d 0x2c22f41b98016 0x71625281ae8017 0x7262e589330f31) (w 0x74e01187b30ee2 0xa40288c19029d 0x53c01287b6829f 0x960e9877100a2)) (q (w 0x11fc02487fd0f6d 0x1dc402880230886 0x2142012c1d3004a 0x126373802901ae) (w 0x2c9a01bc03702d9 0x20743b7405187ba 0x1d9401284450046 0x53e0128447088a))) (q (q (w 0x80201bc109006d 0x920b6c1cf038e 0x207413941c78b8e 0x4c20e7c0250046) (w 0x1a42011c1c70046 0x1bfc56883b3030e 0x18142fe823f0e7a 0x8c3b280c70946)) (q (w 0x73c0a78025038e 0x1fc14d81aa818f 0x2f8c3664131895e 0x18745b4876c829f) (w 0x1dac1e886ff01a6 0x6e20e3c1810386 0x17439e81c7046e 0x31c01185c70c06)))) (q (q (q (w 0x111c018405d804a 0x171c3b286030006 0x94063802300ba 0x37c09187e68047) (w 0x1e62012c0550dae 0x1edc3d985cb125a 0x1be456e40318ee2 0x11841b9405d8982)) (q (w 0x1b2c0bf8150818f 0x1ecc3d5864681bf 0x8c3c0874d0302 0x54664c81188247) (w 0x6e64bf891d06fa 0x119c49b81e9176a 0x27fc01187810f56 0x1ecc0e481810f66))) (q (q (w 0x1e8c3b881230062 0xdf403481508247 0x6040ab891d06e6 0x326430c4151869e) (w 0x122c56e837d0a5e 0x132c0e3c18102ae 0x27fc0a880f501e2 0x8c3c087ab07de)) (q (w 0x48e09187b30302 0xacc0d386f90c9d 0x34c1a887ab0126 0xc9c18382a30232) (w 0x1d34011878101ee 0x34c4bf84ac82a3 0x3dc3d5811901b2 0x72601187810e9a)))))))) (q (q (q (q (q (q (q (w 0x83c2ac8417075d 0x1e643fd802504de 0x11fc36b808d0b96 0x9044114025828e) (w 0xd740df82ff039f 0x160404f887d07b2 0x1b2c0a3812d004a 0x1e8c3d981c902fa)) (q (w 0x1e3c23f81870956 0xc41aa874d198a 0x1e043a680f70246 0x2ec37f412d8046) (w 0x143459d84970d1a 0x941d88225037f 0x5f4365814709b6 0x61c23f80f702a2))) (q (q (w 0x1e3c01187810e9a 0x3dc2f58355198a 0x1e043a6812d0956 0x48c3c780310046) (w 0xa3402a86ca804b 0x1d7419587b304ee 0x1c0c66285cb0f32 0x4b608c80d70dce)) (q (w 0x16045dd80890dad 0x9bc2ac80a50356 0x172c3cc875d00aa 0x1c0c66286cb028e) (w 0x1ecc014817d08fe 0x1e3c01884ab004a 0xc43d9812d0246 0x15601281230f1e)))) (q (q (q (w 0x2960f482990a25 0x77a02ac0550f45 0xc742e587990eba 0xc43d9805501da) (w 0x6da02ac7a3004a 0x51c07280850676 0x12ac23f8cc50702 0x173c37340e58312)) (q (w 0x1e643ae854501ca 0x1e041a7838d0b96 0x1ecc02a84fb0046 0x48c3c78031004a) (w 0xf4458040258ee2 0x11b4018c37d0372 0x6042eb8ac51626 0x3dc07c832680ab))) (q (q (w 0x1e040c081570dfe 0x2162072c7ab0046 0x2f2207cc6d70af6 0x184c091c061016e) (w 0x1b9c3b887b7198a 0x4b6012878f01e6 0x12140e3839101f1 0x8c01287810f56)) (q (w 0x3cc3738771198a 0x54615580b681f3 0x3d407880f901be 0x3943a68703025a) (w 0x55c02a87b7198a 0x1eac07986e70ee2 0x1e8c3c78181004a 0x145206fc0230f02))))) (q (q (q (q (w 0xabc443874d03d2 0x3960118781004a 0x8c3c082d10e99 0x15d415781e30302) (w 0x1edc6628123004a 0x1b9c3b8802501ca 0x37e3c780df01e6 0xf9c1be8c9910a1)) (q (w 0x12344bf84cb09ae 0x24a072c1811032 0x37c227877104e2 0x11cc09940938046) (w 0x37e24884930ce2 0x6d418e808f01d1 0x20c06f87b70c0e 0x100c14e852f0172))) (q (q (w 0x1b2c07880610312 0x1eac63e8119023e 0x1d342428093004a 0x1e0437380d70f8e) (w 0xfa041c0230052 0x1edc01fc47f198a 0x943a68c190ee2 0xc64506408f8126)) (q (w 0x66411b8c448173 0xe4421f86d70172 0x2c043b8861d06fa 0x21bc06980ed01ea) (w 0x61c3d5811f023a 0x1244242808f0126 0x2e601187810926 0x181c18e862301d1)))) (q (q (q (w 0x227c5dd819881bf 0x2f24197840307da 0x37c3db80b900c2 0x61c2428025011e) (w 0x542074c0930106 0x943b88703087e 0x2f6c22684da81f3 0xcec155809f0016)) (q (w 0x2e0d583ed1046 0x1e0451f80f90e99 0x1b2c04184850046 0x113208cc0e902fa) (w 0x181c50f8123961e 0x1eda096c403030e 0x5f4365812d0232 0x24c012802301d2))) (q (q (w 0x1382041c083090a 0xa463840e98246 0x12404141198dce 0x6dc61481aa8093) (w 0x1b5c044807c8247 0x934036809f012e 0x10fc091829b1046 0x1214067877108fe)) (q (w 0x5f43658403030e 0x24c03a80490172 0x9404183990e9a 0x49c49086d6812f) (w 0x1f41268141005e 0x27c1968bcd0056 0xbe14d88230116 0x46c07681ab009a)))))) (q (q (q (q (q (w 0x100c1cc874d012e 0x61c05c817d0d96 0x121404980250092 0x1f604181f900ea) (w 0x35c3e388ab0e99 0x8c3c086e70052 0x23a041c7b70c0e 0x23e06f812d17e6)) (q (w 0x8c03e87b70092 0x1262428093004a 0x1b2c07c801917a5 0x34c3b8861d05ee) (w 0x25fc08f80cf01b2 0x4640c380250f56 0x1243f2874d0126 0xcba03ec0230f02))) (q (q (w 0x25e07f8bbb0556 0x1dc2005c1870015 0x2f4c52282ab0e06 0x100c14e80970016) (w 0x1d3403e817d0d96 0x12401180250fca 0x2e0498119030e 0x1edc03ec4ab011d)) (q (w 0x24c01280230016 0x34c135400b8232 0x23e4bf811f01b2 0xbe2018187005d) (w 0x1360c3804d177a 0x33c0a0847f0ee1 0x27140b481250236 0x4145dd802f010a)))) (q (q (q (w 0x1b2c201804d01da 0x4640c3808f02fa 0x1e043d587e50e9a 0x1240498023004a) (w 0x1f2005c00b03f2 0x1edc04980250046 0x1d22005c1190016 0x1274193861d174a)) (q (w 0x1eac373802901ae 0x1e04005806f00d2 0x127c0d540298046 0xa405b83ed012e) (w 0x18402487e50e9a 0x2c5e4840300ea 0x20c014c0250126 0x3a2017c093004a))) (q (q (w 0xbc0c58a4517ca 0xa7401487b70c0e 0x1845e480750806 0x9401180930016) (w 0x960f4819c8017 0x2af401e833d0809 0x9bc19d80870362 0xbe25580de8053)) (q (w 0xf600580231041 0xbca024c00301cd 0x171c005404d8046 0x20e082814280fb) (w 0x3dc0df85631131 0x2092043c34f144a 0x374327408f869e 0x3640698617038e))))) (q (q (q (q (w 0x1f1c0e189d706a2 0x1e5a049c1810546 0xfb410740978b96 0x16e02d873c8173) (w 0x1da43b587650226 0x8c03e800b0006 0x37e2e2879281bb 0x374073c07d0edd)) (q (w 0x12f4043808e81bb 0x8c02d80030ed2 0xf406e807d0016 0x2c00180de80b7) (w 0x16e02d80e6810f 0xdf2047c6091155 0x3dc48e81570f3e 0x1e603c809a81bb))) (q (q (w 0x17f204dca3f0079 0x24c41240df890a 0x1e943d78791069e 0x326449580dc8127) (w 0x37601e81810386 0x18403980b70d81 0x1b7407b8cc5023a 0xfec2d940e781ae)) (q (w 0xa7400c800d0af6 0x39c0b8812b198a 0x33c06b80dd0dba 0x16c13680930dfe) (w 0x3760058003007a 0xe4460180df1049 0xc04263862b001a 0xc9c0ab80d901a6)))) (q (q (q (w 0x1d943b98181140a 0x16c06e87690ed6 0xc01e809b01ee 0x3184005409b8016) (w 0x2a0c58a409b8136 0x28fc3b9834f01ee 0x2c001807d0ed2 0x2c630803d0136)) (q (w 0x8e005802305e6 0xf40018a3f0e89 0x55c02a409b8016 0x182460c87470e82) (w 0x2c01e805b0046 0x28fc3a040558136 0x8c30480550302 0x156005803d00b6))) (q (q (w 0xc02a80930e9d 0x2c01186090c06 0x2c026803d00b6 0x5c45d800c8047) (w 0x5e224803b1376 0x318201dc0490015 0xf4005803b10da 0x35c61140498046)) (q (w 0x12344b380e4809b 0x5e00b878480ab 0x21a407880f50509 0x43c40087b88127) (w 0xc02a87688137 0x1f4011803d0016 0x2d404d88d280ab 0x1da43b5809302ea))))))) (q (q (q (q (q (q (w 0x15403e800b0006 0x2d12001c023007a 0x68c4938c8f00ce 0x124160803d010e) (w 0x1560c0802300ea 0x323c03ecb010735 0xd3c0c08075148e 0x21e01e802300aa)) (q (w 0x3645288b250ffd 0x21c47b8cb710a2 0xd3c011818100ea 0x1b0a02ac03d00aa) (w 0xbc0c486df18fa 0x180c2e28785002e 0x16c0248003111a 0x141a00bc00b00aa))) (q (q (w 0x23c446408784ba 0x2c024805b0006 0xe02a80170eca 0xcdc13f8b250565) (w 0x23dc0d1881115d6 0xec1a78003196e 0xe01e802300ea 0x70c327877d02d5)) (q (w 0xc2418187af0017 0x1fe4193823904ae 0x60400bc2470656 0x28b438282b48047) (w 0x8c3c8803b8612 0x45c3da40238546 0x1e4201ec7b10226 0x8c01e878d144a)))) (q (q (q (w 0xf63d8805e8047 0x4dc0a180c90051 0x2bc43818185035e 0x1dcc44187830d9a) (w 0x20543748485078e 0x1d3c0f481811612 0xf43da87a50f5e 0x1a41b940298046)) (q (w 0x19ac0d0404986a6 0x265464c80c115b6 0xcac4ff885b04ae 0x1154274876d078e) (w 0x1240c0881d102a 0x1ec401e87b507de 0x6ba014c0230052 0x294051848502ba))) (q (q (w 0x1e140c288b90532 0x24b413b86c10b22 0x1e441958883053e 0x1e340f48b090dba) (w 0xf601480230e82 0x13c40528a630d45 0xc1419187850caa 0xa7c496821b104e)) (q (w 0xf43fe85d70be6 0x1e2401187410f0e 0x8e014878d0f22 0x27b459d8b0b08e9) (w 0x30e433b87fd0bae 0x1e342b087890082 0x19f42788494807b 0x27b45d78b3b0646))))) (q (q (q (q (w 0x8c01e8af3058a 0xa43c687910f12 0xa2c02f87b48047 0x8c3d881810656) (w 0x7f420687848053 0x323c3c4885101a6 0x1aea01ec075023a 0x86c02ac897008e)) (q (w 0x209c03a811b0516 0x16e3c687890bae 0x17cc047c8eb112d 0x174408481f90516) (w 0x1e3400183410e82 0x9ec3d485688127 0x179c3f0824e8137 0x1dd41e1805b021e))) (q (q (w 0x11bc275803d0126 0x1d43c685d70f12 0x93c2b7882e807b 0x21442f384550182) (w 0x135c20c405b8bae 0xdc3ba83c31522 0xc04242805b02e2 0x2bcc4f68741053e)) (q (w 0x26c01e84fb019a 0x1e242eb84eb08de 0x1d4014878d0f22 0x7c39f40238046) (w 0x1ec41e38003000a 0x254527401f8046 0x7a466283b1027e 0x17ac3bc86db0932)))) (q (q (q (w 0x741e38003000a 0x17440118005089e 0x1e7c00f80f30f62 0xc40d8467102a) (w 0x604600401f8302 0x364069825b156e 0x1bfc07b8ae30596 0x25fc09440298546)) (q (w 0x17ac15684e905fa 0x8c002877f0f4e 0x1dfc01481810006 0xc0118005003e) (w 0x21442c9881a803f 0x318c2c9893c8053 0xcc40c08028807b 0x113c00e80298ec2))) (q (q (w 0x1d42e88023000a 0x2f5a02dc003003e 0x1e7c033828101a6 0x322049cc8f10a2) (w 0x24a051c41d1942 0x16c3bf80a58302 0x8c002801f0f62 0x16fc0b0401f8006)) (q (w 0x158c46f871d0faa 0x206c2338499069a 0x1243d8879f102a 0x16e3bf818107de) (w 0x199c230886f0379 0x20640ab86710822 0x604113834f0f3e 0x8c00285eb00b6)))))) (q (q (q (q (q (w 0x16e001801f0f62 0xa603a80290efd 0x20bc1f384c300ad 0x16c014834f0126) (w 0x113c00e801f0f62 0xc2e88023000a 0xfb419f8c88803f 0x4dc175803d02d2)) (q (w 0x265404e8703030a 0xc9c36e82570d82 0x10419584e91106 0x742f5822f0e82) (w 0x1e3400287750f12 0x2a7a014c7870006 0x10bc1ef83e90816 0x96c025837310aa))) (q (q (w 0x2b8c069811510c2 0x31ba01ec6ff01ee 0x2340518143073e 0x12e442e818d027e) (w 0x1c0c18e8137032a 0x1d040f6812b198a 0x17ac0148171007a 0x1e342e8844f003a)) (q (w 0x8c00287750f12 0xa600f87870006 0xf61a583df105d 0xb5421683f31745) (w 0x225c18081cb04b6 0x25940f681f90e82 0x1e1441580150516 0x113c00e802904e2)))) (q (q (q (w 0x143ba87890ba2 0xc00f878d0046 0x102c534837c8053 0x215464c823311be) (w 0x70c07b87c7076a 0xd5c6654041869e 0xc9c4ca82a515b6 0x10419584e90462)) (q (w 0xd3c54887890bd6 0xc3c680050eea 0x209c534830e8083 0x234c11988df0816) (w 0x3dc57183b510aa 0x19744694057869e 0x5ec0a1405b869e 0x3b42118361027e))) (q (q (w 0x3314381831d00b6 0x1040b881ed0c1e 0x13ec2e8844f003a 0x1d041a789fb0d82) (w 0x143ba802900ae 0xc3c687890046 0x102c1f24041803e 0xeaa02bc42711ba)) (q (w 0x1e141f48057021e 0x9c401e882f0662 0x10441582cf193a 0x1dd401484fb069e) (w 0x7400f878d0f12 0x17440118005089e 0x35c42d401f8006 0xa63ca86d48047))))) (q (q (q (q (w 0xa40c3847f0835 0x182c00b84430046 0x6ca00bc0030ba2 0x1b3437484a5040a) (w 0x1ff4232841a8083 0x5d40be860b0082 0x5c422180030ba2 0x298c45c4017802e)) (q (w 0x6842c88655136e 0x25cc10d87fd0cd2 0x209c5d785e50656 0x16ac3c140418bae) (w 0x1043b94017802e 0x16e00f801700af 0x1af4229815b0b4d 0xc8c278897906fe))) (q (q (w 0x5d40be85f30c16 0x7c00b84bd0ba2 0x1dcc02d81710006 0x20da00bc01f002e) (w 0x16e20e83311962 0x11fc23e80fb0dc1 0x15c221890100b6 0x47406780d701da)) (q (w 0x28202bc07510a2 0x744133405b98c6 0x43c43082c90ff2 0xa8c186805b01a6) (w 0xd24485838e80b7 0x172c41b82190f26 0x179c232841d0662 0xc2e8811b019e)))) (q (q (q (w 0x172c021408d80ea 0x175c04680ed11ae 0x5c00f844304e2 0x5c2218271077a) (w 0x7e40474043803e 0x1744084828b12ca 0x26c413805b0e7a 0x1dcc00180750bae)) (q (w 0x5c00f80570086 0x46c14580548087 0x1d742c5405580ea 0x5c021876300af) (w 0x17740b740179256 0x15841848a1d086e 0x140c07585048087 0x16c2df82b480b7))) (q (q (w 0x41c329867d0086 0x6f2021c561045a 0x45430e83531236 0x19a402180d901a6) (w 0x10e2b0822d0ca6 0x3042b783a506e5 0x175c58589ed0fae 0x34c2b0829f0a8a)) (q (w 0x236317811c80b7 0x175c413819f0085 0x241a240418082 0x11fc20e839f0b96) (w 0x33c3b9844308ae 0x1294374818710b6 0x4d2004c7830046 0x11fc20e83310b96))))))))) (q (q (q (q (q (q (q (q (w 0x35c3b986e90886 0x1040044023819e 0xf6c4a24009897a 0x129422184570876) (w 0x40c07081468087 0x1bfc37486cd0e9e 0x8c252817502fa 0x1e0c004817109f6)) (q (w 0x5c00f84bd0082 0xd4c0ea85088013 0x1544c6805a8083 0x27b42eb88270136) (w 0x2d24188405580ea 0x2402a87830046 0x5c27d801f097a 0x15142c540099256))) (q (q (w 0x74001800517d6 0x12fa00bc0090006 0x167a011c0d301b2 0x17642f08bdd0866) (w 0x19ec01181650646 0xa8c06a87f9060e 0x252011c0d701b2 0xfb40d581b7010a)) (q (w 0x8c39f8703026e 0x12f444186bf028e 0x33c25580050ef6 0x74662847f030e) (w 0x5c1c180570006 0x24001801d000a 0x314430b4009803e 0x163c1ba40178c86)))) (q (q (q (w 0x9c23a8aad0a5e 0x86c33486770c9e 0x15142a6892b175e 0xef43b940238a96) (w 0xa9c5608023004f 0x21c415a82b90a8a 0x8e63184bd17d6 0x15629b829f0f5d)) (q (w 0x2d4444b825b0649 0x5c02a80578c9e 0x2e8445b811b01e2 0x318c01180751692) (w 0x215c55087b88047 0x16d42df85c111be 0x2fac43882b50a96 0x7c25e8023069e))) (q (q (w 0x4441cd40238012 0x19c4572837080ab 0x23e275805b87ca 0x2ebc0ee81530ff9) (w 0xdca049c92b0bae 0x204127834b07be 0xfa42a5806a8137 0x1d4047805b0bb6)) (q (w 0x14bc342406b807a 0x17a42ec84750136 0x4f42a288c30666 0x1ebc3b983bd011f) (w 0x35c00f84bd0126 0x8e004802301a6 0x230c2e58ac10dbd 0x1b0a049c2b50b76))))) (q (q (q (q (w 0xcc613809b8b96 0x2b404181aa8143 0x1c0c0a3813707da 0x15143c984ab198a) (w 0x1bfc00e874517d6 0x151400840a38006 0x324107401197d6 0x4dc0a38ca107da)) (q (w 0x2a4662831d00b2 0xc00e847f025e 0x442e58033014e 0x1bfc04980a10146) (w 0x8c00e8009003e 0x23c04d40118006 0xc495801d1106 0x23c36f4033897a))) (q (q (w 0xc495801d0b96 0x4dc0a380b88127 0x23c0548cc500b2 0x29c049847f0b96) (w 0x35c069892b0066 0x7c25e8011019e 0xc0048023003a 0x5c49580568023)) (q (w 0x2e8445b811b01e2 0x7603a8c631692 0x10ac2e18b010325 0x1ac2ec840b1676) (w 0x1d42938aeb0562 0x24ac14580d301b2 0x8c2f58011003a 0x237c12740118012)))) (q (q (q (w 0xad42a585b50b7e 0xd3c29d8beb10e2 0x158c534824e803b 0x22641198b3b1082) (w 0xd3c29d88d311ba 0x15e088807c8067 0x35c5f585451581 0x326406c805480b3)) (q (w 0xcc07a808f003a 0xd3c29d8a9100b2 0x44004801f097a 0x24f402788e4803b) (w 0x16d4413858f0b2a 0x4c54f85d91192 0x327401e882f07d2 0xd3c548853b003a))) (q (q (w 0x2401185eb0022 0x1dba004c01f097a 0x7c1a0874b0f2a 0xc00480050f6a) (w 0x11d459d87cc8023 0x1c527868701da 0x13bc10d8ba90f6a 0x172c3cb87e30452)) (q (w 0xe742e082a703d2 0x2fac15a82b90e96 0x1dbc3d086ff10e2 0xdc2003c7a7068e) (w 0x172c2f2879709de 0x12c55b823300d2 0x3dc3fc88610352 0x1c06980d90ede)))))) (q (q (q (q (q (w 0x12f400480110efe 0x32841b1401d803e 0x1b243cb81490862 0x54c3a482f70aa2) (w 0xa7c3058301073a 0x17442f585f30ffa 0x1b9423f87a1097a 0x1dfc3b787a7068e)) (q (w 0x102c23a40238006 0x2b6c49e868b12ee 0x20458082a515fa 0x5f40398be300c6) (w 0x2140414033868e 0x51c1f681b70332 0x12ac0c3809d026e 0x1b244f18032807b))) (q (q (w 0x25c3818cc5007a 0x743a580230f6a 0x1c06780d901a6 0x12f41a386e508fe) (w 0x7c3b787a10f4e 0x1e00480110efe 0x326449e869d0d55 0x765d08177039a)) (q (w 0x155407880170d31 0x2fac08d814d073a 0x1d445b88711692 0xe740a94017803a) (w 0x1ff4170829f0e92 0x7bc5b240238be6 0x83c04f81ce807b 0x2246298085001a)))) (q (q (q (w 0xc740a3803d0286 0xeb401187b5198a 0x11fc3648017019e 0x1b9419081870e06) (w 0x743a581f9068e 0x1dfc3b7800700ea 0x12f42e887a10022 0x243d38003003e)) (q (w 0x1374221876e800f 0x1ff423284a5030e 0x1ed41a386e50c16 0x7c2e8877f000a) (w 0x4600180090f4e 0x1fcc31886a711f1 0x96426b88030276 0x11aa011cc63069e))) (q (q (w 0x16c2e0893d14e2 0x35c2308a6f049e 0x8c338837d01b2 0xd3c12c84d71006) (w 0x32c063404b9522 0x16d423a824f0d0a 0x1fc42f285e7073a 0xd1c3a5831d0956)) (q (w 0xd3c02587b50d1e 0x1e9c00f84bd0022 0x2aa003c0070012 0x1d8a004c17f07e2) (w 0x4600187650122 0x1de200fc29d042d 0x1dca025c7a5000a 0x156001804f8072))))) (q (q (q (q (w 0x16639f80050e9d 0x16e08e836f06e1 0x47c36680610669 0x323c101406b815e) (w 0x68c493887700ea 0x2062e0834280fb 0x25da005c2470015 0x17c3a04083881e)) (q (w 0x17a044c3411256 0x14ac2f9408f9256 0x23c3c3877503d2 0x2dac100408f8112) (w 0xf02048c5d71282 0x174408485f303f2 0x24ac02f87750006 0x1ae2044c08f0112))) (q (q (w 0x235c20180ed17c6 0x51439e84a508ae 0xd04495873f000e 0x5543b4408f8112) (w 0x24e3ca85f30602 0x14bc59f804506e1 0x193c0b382a709de 0x86c09d82b50572)) (q (w 0x1ff42eb85e5073a 0xdec59d8838808b 0x25c432a868b08ea 0xd1c18285cb0eee) (w 0xe7404987630be6 0x24ac2f287fd0436 0x175c003858d011e 0x1f2044c089097a)))) (q (q (q (w 0xc140b38aeb0646 0x17942f987fd073a 0xb84048808f0582 0x1c2c6808900ea) (w 0x29ec3c440898bae 0x318c022408f8a72 0x1f8456b89788123 0x13a4125810f0b82)) (q (w 0xc1402281530e92 0xe7449585f3068e 0x17c2eb85e50ffa 0x1c2c680891256) (w 0x260398008808b 0x24ac18183070015 0x1fe449a82390eda 0x1e4366400b8302))) (q (q (w 0x1c0c14a80090036 0x424374802d004a 0x30cc3c14009800a 0x2c02c81e90012) (w 0x12c15780f30022 0x143c840098006 0x2600180090eea 0x115c0768403029d)) (q (w 0xd1c3b986e911ae 0x1dca00dc4a50f5e 0x6c3c140258f2a 0xc0258009129e) (w 0x60403e83bc8013 0x5400280550f22 0x1401280031256 0x24495801500b2))))))) (q (q (q (q (q (q (w 0x3b4211401b8006 0x1b6c43485a9030a 0x9c402681810eee 0x2cc418e844f0eea) (w 0x6c3c186bf0072 0x16419085d10096 0x1c004892b002a 0x1d42004c003008a)) (q (w 0x3640698b0100ba 0x6e1be81830ce2 0x55c40c879f0061 0x9649587870302) (w 0x1e7c3a7801b00d5 0x2c0ab802d1032 0x9449587910302 0x1c421083708037))) (q (q (w 0x34c53f897713ee 0x2b6c49e83d1019e 0x26541528c6315fa 0x13a43cf82fd04ae) (w 0x1db449a81571032 0x2e49581810016 0x2c06181e30e81 0xabc00d80390aea)) (q (w 0x16342e8844f004a 0x107c0228003000e 0xfc370400b8012 0x1e943b483470956) (w 0x72c00f86cc8037 0x3dc43082e517c6 0x11400385d10582 0xcd200fc0030012)))) (q (q (q (w 0xcc61d403180f2 0x21bc06980f500c6 0x309c0be8be313c6 0x1c0c01886cd00e6) (w 0xd1c374801f0e9e 0x12f42c68773005a 0x24ac005801b055e 0x253c00380450012)) (q (w 0x114003800b0036 0x6c012400b9256 0x24ac052401b9256 0x1e141e6851c803f) (w 0x1d0418e8271007a 0x1c22787910eca 0x9600185d103f2 0xb60d180810ffd))) (q (q (w 0x15d459880991421 0x9401680270c0e 0x364069801b003e 0x1d4495801d002e) (w 0x114004841f0016 0x101a004c0070b1a 0x20c010400b8546 0x2bf456d893d08ce)) (q (w 0x119c2f14017854a 0x1e7c34c80c10aaa 0x201c2a48509115a 0x3bc0eb825f021e) (w 0xa8c06980d913b6 0x1440248b7e8037 0x24f41ce801707ba 0x34c00d8afd15b6))))) (q (q (q (q (w 0xedc4ef40178546 0x3264281866b06fa 0x11b40d387570182 0x29c43fc85b70bb2) (w 0x5e15180170496 0x14bc1a982610379 0x6e32786690c3a 0x6f200ec2a30075)) (q (w 0x7e334861d06a6 0xc143a480710166 0x86193832b0616 0x177c178845d0241) (w 0x18cc32582a512d6 0x96192828f0cb2 0x6f4199835907e9 0x18741a9804906e2))) (q (q (w 0x194a016c6690cea 0x67c4b9801b8036 0x9401687488063 0x67c018817d022a) (w 0x24406980d701b2 0x64071402580be 0x1d0436e8011035e 0x460b880070d82)) (q (w 0xd200cc02915a1 0x71435e40298886 0x640db80290e7a 0x460b880cf0022) (w 0x1dc0bd85790b11 0x2140a18297012a 0x1c0c0db829d0806 0x1cfc35f87630eee)))) (q (q (q (w 0x5c400887750db6 0x8dc274897113c6 0x13ec02f801d004a 0x1ff423285d70bd6) (w 0x35c067829f0a86 0x1634004892b0122 0x1fc05b4011800e 0x1436686e9053a)) (q (w 0xa8c4eb807a8033 0x1dec00287ae803b 0x1dcc0308042804b 0x6408486e90f22) (w 0xbc36d4019800a 0x64014c7830eea 0x21c402c839d09be 0x16341a386ff17d6))) (q (q (w 0x4401284fb000e 0xb60018009184e 0x244c13080710119 0x5c17e893509d2) (w 0x9406980d90302 0xe544b440178006 0x176464c868b08ea 0x21841258a7103b2)) (q (w 0xc0c08781150016 0xa8c4eb80d502f2 0x2e06980d9068e 0x1e443b980730085) (w 0x1408480190dd2 0x5c00580590052 0x440128347005a 0x2427d80070b1a)))))) (q (q (q (q (q (w 0x15ac337400b8006 0x123423b88ed11a6 0x135c1a7853b1522 0xd3c29d80228023) (w 0x170402b88dc802f 0xcac11c82b312b6 0x36454880210296 0x100200cc34f0a76)) (q (w 0x234c1b883730926 0x640be810f022a 0x163426b80170022 0x6f2008c34f0a76) (w 0x18f4308866900d2 0x11c16940178c6e 0x170454a850711ba 0x14ec0d682b70b7e))) (q (q (w 0x2d041b84019869e 0x62010c34f00de 0x128401080170272 0x2a441a78c630dfe) (w 0xb7a00bc0110b1a 0x2264353840b12ba 0x2b8c1da885511a6 0x66548834f01ee)) (q (w 0x102c1df808705bd 0x234c46e88990b7a 0x2e5a010ca91069e 0x8407a80570176) (w 0x4400b80d90032 0x1c005834f0b1a 0x16fc4aa400b8012 0x24ac0b686bb056a)))) (q (q (q (w 0x465a480750236 0x5e151830d0039 0x2c40ac802b0fcd 0x208c036800d006e) (w 0x4c4252829b0116 0x1e4420181c5021a 0xa400286e90d9a 0x318c0c0801700b2)) (q (w 0x440128347184e 0x46c0b880ed1692 0x2427d800710a2 0x3600580750006) (w 0x1f143298877003d 0x4606980d900ea 0x117424a87e90241 0x8b43b682f10ad6))) (q (q (w 0xa944b583050bbe 0x660cd81c0802f 0x5b449580170022 0x5e06980d700ea) (w 0x5600180250029 0x443e282790401 0x4606980d900ea 0x10433283dd0ce5)) (q (w 0x16c317815f0092 0x1d40c08869018a 0xa40028026803b 0x88c15287ff003a) (w 0x163400a80590022 0x9406980d701b2 0x3400c8003002e 0xe0058009000e))))) (q (q (q (q (w 0xdf44a3817d043d 0x4c2c684d7091a 0x20bc0658c9d0726 0x21c2002c34f0a76) (w 0x21442618a9f0b6a 0x32c64e83930026 0x141a7853b105e 0x3641768056801b)) (q (w 0xe4c0028021001a 0xd3c64e882f0196 0x1634004800b0006 0x11b466b4003800e) (w 0x1e0018386800b 0x58a004c0030489 0xc080400b8006 0x192420a8196801b))) (q (q (w 0x2824047800508ce 0x29ec05f84c91032 0x20542eb84bd091a 0xc045194005891a) (w 0x36c00080fc8023 0x193c05e86270c5a 0x333c4c88973023a 0x1d4495800f10a2)) (q (w 0xc0dd40018006 0x56001851a8027 0xa0a00bc0030c99 0xc00740198006) (w 0x7600182bc801f 0x28b2001c0030215 0xaa40b986351162 0x1dc200fc63106fa)))) (q (q (q (w 0x1c3b14021809e 0x1c330873c8047 0x9e0038764804b 0x6400e8b2305b1) (w 0x94005800f0212 0x298c41c40198046 0x6600c8026804b 0xb640a18013031d)) (q (w 0xc00e8109002a 0x4e44380188007 0x4c00c81810009 0x28246678064800b) (w 0x23c24685d7017e 0x3c39e40138032 0x1c00c88870026 0x102c3934005800a))) (q (q (w 0x5c0d2897d0b86 0x3c443440138c3a 0x160028026802b 0x2e00580070ecd) (w 0x170c21d82c311a9 0x7c2e9845901da 0x13942fb819f00a6 0x1ef41df8485097a)) (q (w 0x175c41488f90a72 0x1984221800b0612 0x7d40c84019800a 0x1ef424286610032) (w 0x16184800b000a 0x1b6200cc0070e79 0x42400182d90022 0x1400c801d000e)))))))) (q (q (q (q (w 0xa7c00d80248007 0x15dc45980d10ffa 0x195403a800110a2 0x6400789731322) (w 0x24ac00585d712e2 0x601180050006 0xca4030827703b5 0xb6c076800f023a)) (q (w 0x740f482d70602 0xc2455781908007 0x16005800101ee 0x102c54e80170b85) (w 0x67c2358ab10c9e 0x25cc3b484e500a6 0x1dac39e800f0006 0x175c0028971000e))) (q (q (w 0x4a001c00b0002 0x14c12c8ab1153a 0x42eb800b09ca 0x327a008c6530c9e) (w 0x4e03388b31256 0x5430b800d0741 0x36033864f14ba 0x32009c1750025)) (q (w 0x19c4c889730022 0x1c3b5873d001e 0x175c4b880050026 0x6000800b0006) (w 0x600080070edd 0x6000892d0015 0x1c00080090041 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h30 h32 h33 h36 h42 h44 h52 h58 h59 h62 h64 h79 h100 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2731451 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1014 u28 28) u52 52) u148 148),Z2053,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z193 u76 76) u100 100),Z1194,Z2370,Z3703⟩,⟨(R u79 Z551 79),Z1553,Z2613,Z4007⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 Z1890 101),Z2849,Z4130⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1046 21),Z2181,Z3327⟩,⟨(R u79 Z343 79),(R Z1230 u96 96),Z2413,Z3820⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1601 u96 96),Z2678,Z4031⟩,⟨Z897,(R u101 Z1933 101),Z2890,Z4150⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1104 85),(R (R Z2222 u105 105) u123 123),Z3500⟩,⟨(R u1 Z415 1),Z1341,Z2439,Z3909⟩,⟨Z719,Z1758,(R u101 (R u85 Z2742 85) 101),Z4056⟩,⟨Z929,(R u37 Z1974 37),(R u57 Z2928 57),Z929⟩⟩,⟨⟨Z141,(R u85 Z1156 85),(R u101 Z2317 101),Z3610⟩,⟨Z495,Z1424,Z2486,Z3954⟩,⟨(R u79 Z769 79),(R Z1812 u100 100),Z2811,Z4102⟩,⟨Z967,(R u36 Z2018 36),(R u62 Z3166 62),Z967⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1022,(R Z2060 u100 100),Z3307⟩,⟨Z286,(R u32 Z1199 32),Z2385,Z3747⟩,⟨(R u79 Z557 79),(R u32 Z1560 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4016⟩,⟨(R u79 Z812 79),(R u101 Z1895 101),Z2856,Z4135⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1060 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3417⟩,⟨Z391,(R u57 Z1248 57),(R u79 Z2417 79),Z3825⟩,⟨(R u79 Z656 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2686,(R Z4039 u42 42)⟩,⟨Z903,(R u101 Z1938 101),Z2903,Z4155⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1108 85),Z2261,Z3506⟩,⟨(R u65 Z437 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3914⟩,⟨Z723,Z1765,Z2766,Z4060⟩,⟨Z934,(R u101 Z1987 101),(R u122 (R u121 Z2976 121) 122),Z934⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1166 85),Z2333,Z3639⟩,⟨Z505,(R (R Z1446 u76 76) u96 96),Z2541,Z3960⟩,⟨(R u79 Z773 79),(R u36 Z1822 36),Z2815,(R Z4117 u42 42)⟩,⟨Z971,(R u36 Z2023 36),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z971⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1033,Z2154,Z3317⟩,⟨Z290,Z1214,Z2394,Z3755⟩,⟨(R u12 Z567 12),(R Z1579 u15 15),(R (R Z2641 u113 113) u123 123),(R Z4023 u42 42)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,Z2863,Z4140⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1069 85),Z2201,Z3428⟩,⟨Z401,Z1296,(R u79 Z2424 79),Z3896⟩,⟨(R (R Z692 u30 30) u142 142),Z1712,(R Z2698 u100 100),Z4043⟩,⟨Z921,Z1958,Z2909,Z4161⟩⟩,⟨⟨(R u65 Z118 65),Z1128,(R (R Z2275 u76 76) u100 100),Z3522⟩,⟨(R u12 Z460 12),Z1375,Z2473,Z3943⟩,⟨(R u79 Z759 79),(R u36 Z1774 36),(R u62 Z2771 62),(R Z4082 u42 42)⟩,⟨Z944,(R u101 Z1997 101),Z3052,Z944⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1170 85),(R u62 Z2345 62),Z3665⟩,⟨(R u12 Z516 12),(R (R Z1470 u30 30) u157 157),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3986⟩,⟨Z777,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2830,(R Z4121 u42 42)⟩,⟨Z983,(R u36 Z2029 36),(R (R (R Z3233 u59 59) u64 64) u191 191),Z983⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1038,(R u122 Z2159 122),Z3322⟩,⟨Z332,Z1221,(R Z2408 u15 15),Z3813⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z1596 79),(R Z2645 u123 123),Z4027⟩,⟨Z883,(R u37 Z1910 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4145⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1077 21),(R (R Z2217 u105 105) u123 123),Z3489⟩,⟨Z405,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u79 Z2428 79),Z3902⟩,⟨Z706,(R (R Z1737 u33 33) u42 42),(R u37 (R u21 Z2716 21) 37),Z4049⟩,⟨Z925,(R u37 Z1969 37),(R u57 Z2924 57),Z925⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1133 21),(R u37 Z2287 37),Z3546⟩,⟨(R u12 Z473 12),(R (R Z1390 u89 89) u123 123),Z2482,(R Z3950 u42 42)⟩,⟨(R u79 Z764 79),Z1808,(R Z2801 u126 126),Z4090⟩,⟨Z956,Z2009,(R u62 (R u57 Z3111 57) 62),Z956⟩⟩,⟨⟨Z179,(R u32 Z1187 32),Z2359,Z3689⟩,⟨Z528,(R (R Z1496 u89 89) u125 125),(R Z2590 u113 113),Z3998⟩,⟨(R u32 Z791 32),(R u37 Z1875 37),Z2839,Z4126⟩,⟨Z989,Z2046,(R (R Z3258 u123 123) u125 125),Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1015 u28 28) u52 52) u148 148),Z2057,Z3295⟩,⟨Z247,Z1195,Z2373,Z3742⟩,⟨Z554,(R u32 Z1554 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4008⟩,⟨(R u32 Z797 32),(R u101 Z1891 101),Z2850,Z4132⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1050 21),Z2183,Z3328⟩,⟨(R u79 Z346 79),(R u57 Z1239 57),Z2414,Z3821⟩,⟨(R u79 Z645 79),(R u32 Z1614 32),Z2680,Z4033⟩,⟨Z898,(R u101 Z1934 101),Z2894,Z4151⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1105 85),Z2250,Z3501⟩,⟨(R u1 Z417 1),Z1355,Z2444,Z3910⟩,⟨Z720,(R Z1760 u100 100),Z2753,Z4057⟩,⟨Z931,(R Z1983 u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z931⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1157 85),(R (R Z2325 u105 105) u125 125),Z3613⟩,⟨Z502,Z1429,Z2487,Z3955⟩,⟨(R u79 Z770 79),(R Z1813 u100 100),Z2812,(R Z4114 u42 42)⟩,⟨Z968,Z2019,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z968⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1024,(R u57 Z2076 57),(R (R Z3312 u96 96) u126 126)⟩,⟨Z287,(R u32 Z1200 32),Z2387,Z3749⟩,⟨Z558,(R u32 Z1562 32),Z2626,Z4017⟩,⟨Z818,(R u101 Z1896 101),Z2858,Z4136⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1061 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3418⟩,⟨Z392,(R u57 Z1251 57),(R u79 Z2418 79),Z3854⟩,⟨(R u79 Z657 79),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z2688,Z4040⟩,⟨Z904,(R u101 Z1940 101),Z2906,Z4156⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1109 85),(R (R Z2271 u76 76) u100 100),Z3517⟩,⟨(R u65 Z443 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3915⟩,⟨(R u79 Z752 79),(R u36 Z1770 36),(R u62 Z2767 62),Z4061⟩,⟨Z936,(R u101 Z1988 101),(R u122 (R u121 Z2980 121) 122),Z936⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1167 85),(R u62 Z2339 62),Z3641⟩,⟨(R Z506 u76 76),Z1447,Z2547,Z3982⟩,⟨(R u79 Z774 79),(R u36 Z1825 36),Z2823,(R Z4118 u42 42)⟩,⟨Z972,Z2025,Z3211,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1035,(R u122 Z2155 122),Z3318⟩,⟨Z291,Z1215,Z2399,Z3756⟩,⟨(R u12 Z570 12),(R u79 Z1591 79),(R (R Z2642 u113 113) u123 123),Z4024⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),Z2869,Z4141⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1073 85),Z2203,Z3443⟩,⟨Z402,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2425,Z3899⟩,⟨(R (R Z697 u30 30) u142 142),(R u36 Z1724 36),(R Z2699 u100 100),Z4044⟩,⟨Z922,(R u37 Z1959 37),Z2910,Z4162⟩⟩,⟨⟨(R u65 Z125 65),Z1129,Z2276,Z3524⟩,⟨(R u12 Z462 12),Z1384,Z2476,Z3944⟩,⟨(R u79 Z761 79),(R u36 Z1775 36),(R u62 Z2773 62),Z4084⟩,⟨Z945,(R u101 Z1998 101),(R u122 Z3091 122),Z945⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u85 Z1171 85),(R u62 Z2349 62),Z3666⟩,⟨(R u12 Z520 12),(R u85 Z1475 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3992⟩,⟨(R u12 Z788 12),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2832,(R Z4123 u42 42)⟩,⟨Z984,(R u36 Z2030 36),(R (R (R Z3234 u59 59) u64 64) u191 191),Z984⟩⟩⟩,⟨⟨⟨Z35,Z1039,(R u122 Z2160 122),Z3323⟩,⟨Z333,Z1224,Z2409,Z3816⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1597,(R (R Z2646 u113 113) u123 123),Z4028⟩,⟨Z894,(R u37 Z1911 37),(R (R Z2882 u52 52) u184 184),Z4147⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1080 21),(R Z2218 u105 105),Z3491⟩,⟨Z406,Z1325,Z2429,Z3905⟩,⟨Z714,Z1755,(R u37 (R u21 Z2719 21) 37),Z4052⟩,⟨Z926,(R u37 Z1970 37),(R u57 Z2925 57),Z926⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1140 21),(R u37 Z2290 37),Z3557⟩,⟨(R Z484 u42 42),(R (R Z1391 u89 89) u123 123),Z2483,Z3951⟩,⟨(R u79 Z766 79),Z1809,(R Z2803 u126 126),Z4093⟩,⟨Z957,Z2011,(R u62 (R u57 Z3112 57) 62),Z957⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1189,Z2362,Z3691⟩,⟨Z532,Z1532,Z2594,Z4000⟩,⟨(R u32 Z793 32),(R u37 Z1879 37),Z2840,Z4127⟩,⟨Z990,Z2047,(R (R Z3259 u123 123) u125 125),Z990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1018,(R Z2058 u100 100),Z3296⟩,⟨Z284,(R u32 Z1196 32),Z2382,Z3745⟩,⟨(R u79 Z555 79),(R u32 Z1557 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4010⟩,⟨(R u79 Z805 79),(R u101 Z1892 101),Z2852,Z4133⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1057 21),Z2185,Z3412⟩,⟨(R Z349 u69 69),(R u57 Z1242 57),(R u79 Z2415 79),Z3823⟩,⟨(R u79 Z647 79),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2682,Z4034⟩,⟨Z899,(R u101 Z1936 101),Z2899,Z4153⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1106 85),Z2252,Z3503⟩,⟨(R u1 Z421 1),Z1358,Z2450,Z3911⟩,⟨Z721,(R Z1761 u100 100),(R u62 Z2764 62),Z4058⟩,⟨Z932,(R u101 Z1985 101),(R u122 (R u121 Z2974 121) 122),Z932⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1158 85),Z2329,Z3632⟩,⟨Z503,(R (R Z1443 u76 76) u96 96),(R u57 Z2490 57),Z3957⟩,⟨(R u79 Z771 79),(R Z1814 u100 100),Z2813,(R Z4115 u42 42)⟩,⟨Z969,Z2020,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z969⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1028,(R u57 Z2080 57),(R (R Z3313 u96 96) u126 126)⟩,⟨Z288,(R u32 Z1202 32),Z2388,Z3752⟩,⟨(R Z562 u76 76),Z1566,Z2630,Z4018⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2859,Z4137⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1064 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3425⟩,⟨Z395,Z1256,Z2420,Z3866⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1692 65) 101),Z2691,Z4041⟩,⟨Z906,(R u101 Z1941 101),Z2907,Z4157⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1111 85),(R (R Z2273 u76 76) u100 100),Z3519⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3917⟩,⟨(R u79 Z754 79),(R u36 Z1771 36),(R u62 Z2768 62),Z4062⟩,⟨Z941,(R u101 Z1995 101),(R u122 (R u121 Z2981 121) 122),Z941⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1168 85),(R u62 Z2343 62),Z3661⟩,⟨Z512,(R u21 Z1458 21),Z2548,Z3983⟩,⟨(R u79 Z775 79),(R u36 Z1831 36),Z2824,(R Z4119 u42 42)⟩,⟨Z980,Z2026,Z3231,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1036,(R u122 Z2157 122),Z3319⟩,⟨(R Z298 u69 69),Z1218,(R Z2404 u15 15),Z3774⟩,⟨(R u12 Z576 12),Z1592,(R Z2643 u113 113),Z4025⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),Z2875,Z4143⟩⟩,⟨⟨(R u65 Z68 65),(R u85 (R Z1075 u69 69) 85),Z2205,Z3449⟩,⟨Z403,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u79 Z2426 79),Z3900⟩,⟨Z702,(R u36 Z1725 36),Z2700,Z4045⟩,⟨Z923,(R u37 Z1960 37),Z2911,Z4164⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1130 21),(R u37 Z2278 37),Z3525⟩,⟨(R u12 Z470 12),(R Z1388 u89 89),Z2478,Z3945⟩,⟨(R u79 Z762 79),Z1782,Z2776,Z4086⟩,⟨Z946,(R u101 Z1999 101),(R Z3103 u123 123),Z946⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1180,(R Z2351 u42 42),Z3668⟩,⟨(R u12 Z521 12),(R u85 Z1481 85),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3995 u42 42)⟩,⟨(R u32 (R u12 Z789 12) 32),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2837,Z4124⟩,⟨Z985,Z2035,(R (R (R Z3236 u59 59) u64 64) u191 191),Z985⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1040,(R Z2165 u105 105),Z3325⟩,⟨(R u79 Z334 79),Z1227,Z2411,Z3817⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u79 Z1598 79),Z2674,Z4029⟩,⟨Z895,(R u37 Z1913 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4148⟩⟩,⟨⟨Z87,(R u21 Z1083 21),(R (R Z2219 u105 105) u123 123),Z3495⟩,⟨(R u1 Z408 1),(R u122 Z1327 122),Z2435,(R Z3907 u42 42)⟩,⟨Z715,Z1756,(R u37 (R u21 Z2720 21) 37),(R Z4054 u42 42)⟩,⟨Z927,(R u37 Z1971 37),(R u57 Z2926 57),Z927⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1142 21),(R u37 Z2291 37),Z3560⟩,⟨Z491,(R (R Z1393 u89 89) u123 123),Z2484,Z3952⟩,⟨(R u79 Z767 79),Z1810,(R Z2804 u126 126),Z4096⟩,⟨Z959,(R u36 Z2016 36),(R u57 Z3117 57),Z959⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u32 Z1191 32),Z2366,Z3694⟩,⟨(R Z538 u15 15),Z1543,Z2607,Z4002⟩,⟨(R u32 (R u12 Z794 12) 32),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2841,Z4128⟩,⟨Z1001,Z2051,(R (R Z3260 u123 123) u125 125),Z1001⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1020,(R Z2059 u100 100),Z3298⟩,⟨Z285,(R u32 Z1197 32),Z2383,Z3746⟩,⟨(R u79 Z556 79),(R u32 Z1558 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4012⟩,⟨(R u79 Z807 79),(R u101 Z1894 101),Z2855,Z4134⟩⟩,⟨⟨(R u1 Z45 1),(R u21 (R Z1059 u5 5) 21),Z2188,Z3415⟩,⟨Z353,(R u57 Z1245 57),Z2416,Z3824⟩,⟨(R u79 Z648 79),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2684,Z4037⟩,⟨Z901,(R u101 Z1937 101),Z2902,Z4154⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1107 85),Z2255,Z3505⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3913⟩,⟨Z722,(R Z1762 u100 100),Z2765,Z4059⟩,⟨Z933,(R u101 Z1986 101),(R u122 (R u121 Z2975 121) 122),Z933⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1159 85),(R u62 Z2332 62),Z3635⟩,⟨Z504,(R (R Z1445 u76 76) u96 96),(R Z2511 u33 33),Z3958⟩,⟨(R u79 Z772 79),(R u36 Z1819 36),Z2814,(R Z4116 u42 42)⟩,⟨Z970,(R u36 Z2022 36),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1031,(R (R Z2086 u33 33) u42 42),(R (R Z3316 u96 96) u126 126)⟩,⟨Z289,Z1205,Z2390,Z3754⟩,⟨(R u12 Z566 12),Z1571,Z2639,Z4021⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),Z2862,Z4138⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1068 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427⟩,⟨Z400,Z1288,(R u79 Z2421 79),Z3868⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),(R Z2697 u100 100),Z4042⟩,⟨Z920,Z1957,Z2908,Z4160⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1112 85),(R (R Z2274 u76 76) u100 100),Z3521⟩,⟨Z459,Z1373,Z2469,Z3942⟩,⟨(R u79 Z757 79),(R u36 Z1773 36),(R u62 Z2770 62),Z4064⟩,⟨Z943,(R u101 Z1996 101),(R u122 (R u121 Z2982 121) 122),Z943⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1169 85),Z2344,Z3663⟩,⟨(R u12 Z515 12),(R u21 Z1462 21),Z2560,Z3984⟩,⟨(R u79 Z776 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2829,(R Z4120 u42 42)⟩,⟨Z982,(R u36 Z2028 36),(R (R (R Z3232 u59 59) u64 64) u191 191),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1037,Z2158,Z3321⟩,⟨(R u79 Z331 79),Z1220,(R Z2406 u15 15),Z3810⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u79 Z1595 79),(R (R Z2644 u113 113) u123 123),Z4026⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4144⟩⟩,⟨⟨(R u65 Z69 65),Z1076,Z2214,Z3488⟩,⟨Z404,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z3901⟩,⟨Z705,(R u36 Z1728 36),(R u37 (R u21 Z2710 21) 37),Z4046⟩,⟨Z924,(R u37 Z1961 37),(R u57 Z2923 57),Z4166⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1131 21),(R u37 Z2281 37),Z3545⟩,⟨(R u12 Z471 12),(R (R Z1389 u89 89) u123 123),Z2481,Z3948⟩,⟨(R u79 Z763 79),Z1785,Z2795,Z4088⟩,⟨Z954,(R u101 Z2000 101),(R u62 (R u57 Z3106 57) 62),Z954⟩⟩,⟨⟨Z173,Z1182,Z2356,Z3670⟩,⟨(R u12 Z522 12),(R u85 Z1487 85),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3996 u42 42)⟩,⟨(R u12 Z790 12),(R u37 Z1873 37),Z2838,Z4125⟩,⟨Z988,Z2045,Z3246,Z988⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1041,Z2170,Z3326⟩,⟨(R u79 Z335 79),(R Z1229 u96 96),(R u79 Z2412 79),Z3818⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2677,Z4030⟩,⟨Z896,(R u101 Z1932 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4149⟩⟩,⟨⟨Z88,(R u85 Z1103 85),(R (R Z2220 u105 105) u123 123),Z3496⟩,⟨(R u1 Z414 1),(R Z1335 u89 89),Z2437,Z3908⟩,⟨Z718,Z1757,(R u101 (R u85 Z2736 85) 101),Z4055⟩,⟨Z928,(R u37 Z1972 37),(R u57 Z2927 57),Z928⟩⟩,⟨⟨Z139,(R u21 Z1144 21),(R u101 Z2304 101),Z3608⟩,⟨Z492,Z1422,Z2485,Z3953⟩,⟨(R u79 Z768 79),Z1811,Z2806,Z4098⟩,⟨Z962,(R u36 Z2017 36),(R u57 Z3118 57),Z962⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u32 Z1193 32),Z2368,Z3701⟩,⟨(R u79 Z550 79),(R (R Z1548 u96 96) u126 126),Z2610,Z4004⟩,⟨(R u12 Z795 12),(R u101 Z1889 101),Z2842,Z4129⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2052,(R Z3261 u125 125),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
